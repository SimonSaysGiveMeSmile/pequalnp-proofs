"""Mock the desk and GitHub at publication boundaries. No test contacts either service."""
import io
import hashlib
import json
from datetime import datetime, timedelta, timezone
from pathlib import Path
from subprocess import CompletedProcess
import sys
import tempfile
import unittest
from unittest.mock import patch
from urllib.error import HTTPError
from urllib.parse import urlencode
from uuid import UUID

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fork_submitter as relay
import racemon
try:
    import hosted_check
except ModuleNotFoundError:  # The original pre-fix checkout has only the lookup regression.
    hosted_check = None

STEP = "L-meta-123"
LEASE = str(UUID(int=1))
NEXT_LEASE = str(UUID(int=2))


def example_pr(number=7, state="OPEN", author="someone", title=STEP, filename="L_meta_123.lean"):
    return {"number": number, "state": state, "title": title, "author": {"login": author},
            "files": [{"path": "lean/PEqualNP/Outside/" + filename}]}


class LookupRegression(unittest.TestCase):
    def test_failed_search_is_unknown(self):
        with patch.object(racemon.subprocess, "run", return_value=CompletedProcess([], 1, "", "network error")):
            self.assertIsNone(racemon.prs(STEP))


class Submissions(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.patch(relay, "LOG", self.root / "events")
        self.patch(relay, "STOP", self.root / "stop")
        self.patch(racemon, "DESK_PAUSE", self.root / "pause")
        self.patch(racemon, "PUBLICATIONS", self.root / "receipts")

    def patch(self, obj, attr, *args, **kwargs):
        manager = patch.object(obj, attr, *args, **kwargs)
        self.addCleanup(manager.stop)
        return manager.start()

    def previous_race(self, pulls, status=("open", None)):
        markers = self.root / "raced"
        markers.mkdir()
        marker = markers / STEP
        marker.write_text("PR #7 by someone (OPEN)\n")
        self.patch(racemon, "RACED", str(markers))
        self.patch(racemon.ledger, "LEDGER", str(self.root / "ledger"))
        racemon.ledger.append({"step": STEP, "ts": "2026-11-30T10:00:00+0000", "actor": "racemon",
                               "action": "lost", "verdict": "lost", "reason": "raced: PR #7 by someone (OPEN)"})
        self.patch(racemon.ledger, "gaps", return_value={STEP: {"offerable_now": True}})
        self.patch(racemon, "live_leases", return_value={})
        self.patch(racemon, "ledger_active", return_value=set())
        self.patch(racemon, "desk", return_value=status)
        self.patch(racemon, "prs", return_value=pulls)
        self.patch(racemon, "log")
        return marker

    def test_reopened_step_is_available_after_foreign_pr_closes_unmerged(self):
        marker = self.previous_race([example_pr(state="CLOSED")])
        racemon.cycle()
        self.assertFalse(marker.exists())
        correction, = [r for r in racemon.ledger.rows() if r["action"] == "race_retracted"]
        self.assertEqual(correction["evidence"]["prior_ts"], "2026-11-30T10:00:00+0000")
        self.assertEqual(correction["evidence"]["pr"], 7)
        racemon.cycle()
        self.assertEqual(len(racemon.ledger.rows()), 2)

    def test_reopened_step_keeps_marker_until_desk_and_exact_pr_agree(self):
        marker = self.previous_race([example_pr(state="CLOSED")])
        for pulls, status in [
            (None, ("open", None)),
            ([], ("open", None)),
            ([example_pr(number=8, state="CLOSED")], ("open", None)),
            ([example_pr(state="CLOSED"), example_pr(number=8)], ("open", None)),
            ([example_pr(state="MERGED")], ("open", None)),
            ([example_pr(state="CLOSED", author=racemon.ME)], ("open", None)),
            ([example_pr(state="CLOSED")], ("open", "resting_after_submit")),
            ([example_pr(state="CLOSED")], ("not_open", "checked")),
            ([example_pr(state="CLOSED")], (None, None)),
        ]:
            with self.subTest(pulls=pulls, status=status):
                racemon.prs.return_value = pulls
                racemon.desk.return_value = status
                racemon.cycle()
                self.assertTrue(marker.exists())
                self.assertEqual(len(racemon.ledger.rows()), 1)

    def test_lookup_uses_exact_step_and_filters_closed(self):
        entries = [example_pr(title=STEP + "4"), example_pr(title="Proof of " + STEP),
                   example_pr(8, "CLOSED", racemon.ME)]
        reply = CompletedProcess([], 0, json.dumps(entries), "")
        self.patch(racemon.subprocess, "run", return_value=reply)
        self.assertEqual(racemon.prs(STEP), [entries[1]])
        self.assertEqual(racemon.prs(STEP, include_closed=True), entries[1:])

    def test_merged_reduction_does_not_decide_its_parent(self):
        reduction = example_pr(18581, "MERGED", title="Reduce L-meta-7971 to the two cases of its last gate",
                               filename="R_meta_7971_1.lean")
        proof = example_pr(42, title="Prove L-meta-7971", filename="L_meta_7971.lean")
        reply = CompletedProcess([], 0, json.dumps([reduction, proof]), "")
        self.patch(racemon.subprocess, "run", return_value=reply)
        self.assertEqual(racemon.prs("L-meta-7971"), [proof])
        self.assertEqual(racemon.ledger.open_prs("L-meta-7971"), [proof])

    def test_missing_changed_files_leave_race_unknown(self):
        pull = example_pr()
        del pull["files"]
        self.patch(racemon.subprocess, "run", return_value=CompletedProcess([], 0, json.dumps([pull]), ""))
        self.assertIsNone(racemon.prs(STEP))

    def test_closed_own_or_any_live_pr_blocks_renewal(self):
        search = self.patch(racemon, "prs")
        renew = self.patch(racemon, "renew_before_pr")
        for state, author in [("CLOSED", racemon.ME.lower()), ("MERGED", "other"), ("OPEN", "other")]:
            search.return_value = [example_pr(state=state, author=author)]
            self.assertIn("existing", racemon.before_pr(STEP, LEASE))
        renew.assert_not_called()

    def test_closed_foreign_pr_allows_new_live_assignment(self):
        self.patch(racemon, "prs", return_value=[example_pr(state="CLOSED")])
        self.patch(racemon, "desk", return_value=("leased", None))
        renew = self.patch(racemon, "renew_before_pr", return_value=None)
        self.assertIsNone(racemon.before_pr(STEP, LEASE))
        renew.assert_called_once_with(LEASE)

    def test_missing_search_and_withdrawn_step_fail_closed(self):
        lookup = self.patch(racemon, "prs", return_value=None)
        renew = self.patch(racemon, "renew_before_pr")
        self.assertIn("unavailable", racemon.before_pr(STEP, LEASE))
        lookup.return_value = []
        self.patch(racemon, "desk", return_value=("not_open", "checked"))
        self.assertIn("checked", racemon.before_pr(STEP, LEASE))
        renew.assert_not_called()

    def test_missing_or_misfiled_assignment(self):
        before = self.patch(racemon, "before_pr")
        self.assertIn("unavailable", racemon.before_worktree_pr(self.root, STEP))
        receipts = self.root / ".pnp"
        receipts.mkdir()
        (receipts / (STEP + ".json")).write_text(json.dumps({"gap": {"id": STEP + "4"}, "lease": {"id": LEASE}}))
        self.assertIn("different", racemon.before_worktree_pr(self.root, STEP))
        before.assert_not_called()

    def test_beat_must_confirm_matching_future_lease(self):
        web = self.patch(racemon, "urlopen")
        self.assertIn("invalid", racemon.renew_before_pr("garbage"))
        web.assert_not_called()
        now = datetime.now(timezone.utc)
        for lease, seconds, allowed in [(NEXT_LEASE, 20, False), (LEASE, -20, False), (LEASE, 100, True)]:
            stamp = (now + timedelta(seconds=seconds)).isoformat()
            web.return_value = io.BytesIO(json.dumps({"lease": {"id": lease, "expires_at": stamp}}).encode())
            self.assertEqual(racemon.renew_before_pr(LEASE) is None, allowed)
        self.assertEqual(web.call_args.args[0].get_method(), "POST")

    def test_native_submit_sees_the_renewed_expiry(self):
        folder = self.root / ".pnp"
        folder.mkdir()
        path = folder / (STEP + ".json")
        expired = {"id": LEASE, "expires_at": "2000-01-01T00:00:00Z"}
        path.write_text(json.dumps({"gap": {"id": STEP}, "lease": expired, "note": "preserve"}))
        self.patch(racemon, "prs", return_value=[])
        self.patch(racemon, "desk", return_value=("leased", None))
        stamp = (datetime.now(timezone.utc) + timedelta(minutes=20)).isoformat()
        body = json.dumps({"lease": {"id": LEASE, "expires_at": stamp}}).encode()
        self.patch(racemon, "urlopen", return_value=io.BytesIO(body))
        self.assertIsNone(racemon.before_worktree_pr(self.root, STEP))
        self.assertEqual(json.loads(path.read_bytes()), {"gap": {"id": STEP}, "lease": dict(expired, expires_at=stamp), "note": "preserve"})

    def test_desk_pause_survives_other_workers_and_shorter_retries(self):
        body = io.BytesIO(b'{"retry_after_s":180,"error":"account paused"}')
        self.patch(racemon, "urlopen", side_effect=HTTPError("desk", 429, "throttled", {}, body))
        self.patch(racemon.time, "time", return_value=1000)
        self.assertEqual(racemon.renew_before_pr(LEASE), "lease renewal HTTP 429")
        self.assertEqual(racemon.pause_left(), 180)
        racemon.pause_until(1060)
        gh = self.patch(relay, "gh")
        self.assertIn("paused", relay.publish(STEP, set()))
        self.assertEqual(racemon.pause_left(), 180)
        gh.assert_not_called()

    def test_form_requires_github_compare_exact_step_and_unique_lease(self):
        base = "https://github.com/" + relay.UP + "/compare/main..." + relay.ME + ":pequalnp-proofs:submit/" + STEP
        path = self.root / "open-pr.html"
        self.patch(relay.Path, "glob", return_value=[path])
        body = "Lease: " + LEASE + "\n\nAgent used: Codex"
        for url, title, text in [(base, STEP, body), (base + "4", STEP, body),
                                 (base, STEP + "4", body), (base, STEP, body + "\nLease: " + NEXT_LEASE)]:
            path.write_text('<a href="' + url + "?" + urlencode({"title": title, "body": text}) + '">open</a>')
            result = relay.prepared(STEP)
            self.assertEqual(result, (body, LEASE) if (url, title, text) == (base, STEP, body) else None)

    def test_no_receipt_or_unconfirmed_branch_never_creates(self):
        form = self.patch(relay, "prepared", return_value=None)
        github = self.patch(relay, "gh")
        gate = self.patch(racemon, "before_pr")
        self.assertIn("waiting", relay.publish(STEP, set()))
        github.assert_not_called()
        form.return_value = ("Lease: " + LEASE, LEASE)
        for reply, expected in [((1, "offline"), "unavailable"), ((0, "77"), "already"), ((0, "bad"), "unexpected")]:
            github.return_value = reply
            self.assertIn(expected, relay.publish(STEP, set()))
        self.assertTrue(all(c.args[0] == "api" for c in github.call_args_list))
        gate.assert_not_called()

    def test_withdrawn_lease_stays_retired_and_new_lease_can_publish(self):
        form = self.patch(relay, "prepared", return_value=("Lease: " + LEASE, LEASE))
        github = self.patch(relay, "gh", return_value=(0, ""))
        gate = self.patch(racemon, "before_pr", return_value="lease renewal HTTP 410")
        _, retired = relay.history()
        self.assertIn("410", relay.publish(STEP, retired))
        _, after_restart = relay.history()
        self.assertIn("withdrew", relay.publish(STEP, after_restart))
        github.assert_called_once()
        self.assertNotIn(LEASE, relay.LOG.read_text())
        gate.return_value = None
        form.return_value = ("Lease: " + NEXT_LEASE, NEXT_LEASE)
        def send(*args):
            if args[:2] == ("pr", "create"):
                self.assertEqual(Path(args[args.index("--body-file") + 1]).read_text(), form.return_value[0])
                return 0, "https://github.com/" + relay.UP + "/pull/888"
            return 0, ""
        github.side_effect = send
        self.assertEqual(relay.publish(STEP, after_restart), "published")
        self.assertIn(STEP, relay.history()[0])
        self.assertIn("already", relay.publish(STEP, set()))
        self.assertEqual(sum(c.args[:2] == ("pr", "create") for c in github.call_args_list), 1)

    def test_native_worker_and_relay_share_one_publication(self):
        prepared = self.patch(relay, "prepared")
        self.patch(racemon, "before_worktree_pr", return_value=None)
        url = "https://github.com/open-goat/pequalnp-proofs/pull/555"
        with racemon.publication(STEP) as in_flight:
            self.assertIsNotNone(in_flight)
            self.assertIn("already", relay.publish(STEP, set()))
        self.assertEqual(racemon.submit_from_worktree(self.root, STEP, lambda: (0, url)), (0, url))
        self.assertIn("already", relay.publish(STEP, set()))
        self.assertEqual((racemon.PUBLICATIONS / STEP).read_text().strip(), url)
        prepared.assert_not_called()

    def test_failed_command_with_existing_pr_url_is_not_a_receipt(self):
        self.patch(racemon, "before_worktree_pr", return_value=None)
        url = "https://github.com/open-goat/pequalnp-proofs/pull/234"
        rc, output = racemon.submit_from_worktree(self.root, STEP, lambda: (1, "existing pull request " + url))
        self.assertEqual(rc, 1)
        self.assertIn(url, output)
        self.assertEqual((racemon.PUBLICATIONS / STEP).read_text(), "")

    def test_empty_creation_response_is_resolved_by_exact_head(self):
        self.patch(relay, "prepared", return_value=("Lease: " + LEASE, LEASE))
        self.patch(racemon, "before_pr", return_value=None)
        gh = self.patch(relay, "gh", side_effect=[(0, ""), (0, ""), (0, "444")])
        self.assertIn("unconfirmed", relay.publish(STEP, set()))
        self.assertNotIn(STEP, relay.history()[0])
        self.assertEqual(relay.publish(STEP, set()), "already published")
        self.assertEqual(sum(c.args[:2] == ("pr", "create") for c in gh.call_args_list), 1)


class HostedReceipts(unittest.TestCase):
    def test_native_artifact_is_bound_to_the_unit_commit_and_both_source_hashes(self):
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            original, clean = b"-- comment\nproof", b"proof"
            gap = dict(id=STEP, file="lean/PEqualNP/Outside/L_meta_123.lean")
            marker = (hashlib.sha256(clean).hexdigest() + " " + gap["file"] + "\n").encode()
            (folder / "checked.json").write_text(json.dumps(dict(original_sha256=hashlib.sha256(original).hexdigest(), commit="123a", unit=STEP)))
            (folder / "proof.lean").write_bytes(clean)
            (folder / "native-receipt.txt").write_bytes(marker)
            self.assertEqual(hosted_check.read_receipt(folder, gap, "123a", original), (clean, marker))
            for bad_gap, commit, data in [(dict(gap, id=STEP + "4"), "123a", original),
                                          (gap, "other", original), (gap, "123a", b"edited")]:
                with self.assertRaises(ValueError):
                    hosted_check.read_receipt(folder, bad_gap, commit, data)
            (folder / "proof.lean").write_bytes(b"different")
            with self.assertRaises(ValueError):
                hosted_check.read_receipt(folder, gap, "123a", original)

    def test_exact_value_statement_and_only_public_metadata(self):
        row = dict(id=STEP, module="PEqualNP.Outside.V_meta_123__k7", kind="value",
                   file="lean/PEqualNP/Outside/V_meta_123__k7.lean", template="@@VALUE@@ = @@VALUE@@",
                   value=7, lease={"id": LEASE}, holders=["private"])
        result = hosted_check.metadata(row)
        self.assertEqual(result["statement"], "7 = 7")
        self.assertEqual(set(result), {"id", "file", "module", "statement", "imports"})
        for change in [dict(file="../file"), dict(module="Other.V_meta_123__k7"), dict(value=8)]:
            with self.assertRaises(ValueError):
                hosted_check.metadata(dict(row, **change))


if __name__ == "__main__":
    unittest.main()
