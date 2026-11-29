"""Write the finite certificate and its Lean soundness argument for common incident choices."""

from itertools import combinations
from pathlib import Path


HERE = Path(__file__).resolve().parent
HEADER = """import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Research.Quadrangle17742

open PEqualNP.HeptadCover

abbrev Point := Fin 13
abbrev Site := Point × Point
private abbrev Row := Finset Point × ℕ

def admissible (q : Finset Point) (s : Site) : Prop :=
  s.1 ∈ singerLines3 s.2 ∧ s.1 ∉ q ∧ s.2 ∉ missLines singerLines3 q

instance (q : Finset Point) (s : Site) : Decidable (admissible q s) := by
  unfold admissible
  infer_instance

def common (q r : Finset Point) : Finset Site :=
  Finset.univ.filter fun s => admissible q s ∧ admissible r s

private def site (i : ℕ) : Site :=
  let l := i / 4
  let d := ([0, 1, 3, 9] : List ℕ).getD (i % 4) 0
  (⟨(l + d) % 13, Nat.mod_lt _ (by decide)⟩, ⟨l % 13, Nat.mod_lt _ (by decide)⟩)

private theorem distinctSites : ∀ i j : Fin 52, site i.val = site j.val → i = j := by
  decide +kernel

private def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + ones k (n / 2)

private theorem ones_le (k n : ℕ) : ones k n ≤ n.bitIndices.length := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := ih (n / 2)
    have rem := Nat.mod_lt n (by decide : 0 < 2)
    have division := Nat.div_add_mod n 2
    by_cases h0 : n % 2 = 0
    · have e : 2 * (n / 2) = n := by omega
      have len : n.bitIndices.length = (n / 2).bitIndices.length := calc
        n.bitIndices.length = (2 * (n / 2)).bitIndices.length :=
          congrArg (fun t : ℕ => t.bitIndices.length) e.symm
        _ = _ := by simp
      simpa only [ones, h0, Nat.zero_add, len] using h
    · have h1 : n % 2 = 1 := by omega
      have e : 2 * (n / 2) + 1 = n := by omega
      have len : n.bitIndices.length = (n / 2).bitIndices.length + 1 := calc
        n.bitIndices.length = (2 * (n / 2) + 1).bitIndices.length :=
          congrArg (fun t : ℕ => t.bitIndices.length) e.symm
        _ = _ := by simp
      simp only [ones, h1, len]
      omega

"""

FOOTER = """
set_option maxRecDepth 12000 in
private theorem covers : quadrangles singerLines3 ⊆ (rows.map Prod.fst).toFinset := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem decode : ∀ a ∈ rows, ∀ i ∈ a.2.bitIndices,
    i < 52 ∧ admissible a.1 (site i) := by
  decide +kernel

theorem common_card (q r : Finset Point) (hq : q ∈ quadrangles singerLines3)
    (hr : r ∈ quadrangles singerLines3) : 6 ≤ (common q r).card := by
  have qa := covers hq
  have rb := covers hr
  simp only [List.mem_toFinset, List.mem_map] at qa rb
  obtain ⟨a, ha, eqa⟩ := qa
  obtain ⟨b, hb, erb⟩ := rb
  let ns := (a.2 &&& b.2).bitIndices.toFinset
  have info (i : ℕ) (hi : i ∈ ns) :
      i < 52 ∧ admissible q (site i) ∧ admissible r (site i) := by
    have mem : i ∈ (a.2 &&& b.2).bitIndices := List.mem_toFinset.mp hi
    have bits : a.2.testBit i = true ∧ b.2.testBit i = true := by
      simpa only [Nat.mem_bitIndices, Nat.testBit_land, Bool.and_eq_true] using mem
    have ia := decode a ha i (Nat.mem_bitIndices.mpr bits.1)
    have ib := decode b hb i (Nat.mem_bitIndices.mpr bits.2)
    exact ⟨ia.1, eqa ▸ ia.2, erb ▸ ib.2⟩
  have imageSize : (ns.image site).card = ns.card := Finset.card_image_iff.mpr (by
    intro i hi j hj eq
    have same := distinctSites ⟨i, (info i hi).1⟩ ⟨j, (info j hj).1⟩ eq
    exact congrArg Fin.val same)
  have subset : ns.image site ⊆ common q r := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (info i hi).2⟩
  calc
    6 ≤ ones 52 (a.2 &&& b.2) := allRows a ha b hb
    _ ≤ (a.2 &&& b.2).bitIndices.length := ones_le _ _
    _ = ns.card := (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
    _ = (ns.image site).card := imageSize.symm
    _ ≤ (common q r).card := Finset.card_le_card subset

theorem good_outside (q r : Finset Point) (hq : q ∈ quadrangles singerLines3)
    (hr : r ∈ quadrangles singerLines3) (bad : Finset Site) (hb : bad.card ≤ 5) :
    ∃ s : Site, admissible q s ∧ admissible r s ∧ s ∉ bad := by
  have six := common_card q r hq hr
  have lt : bad.card < (common q r).card := by omega
  obtain ⟨s, hs, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hqs, hrs⟩ := (Finset.mem_filter.mp hs).2
  exact ⟨s, hqs, hrs, hb'⟩

set_option maxRecDepth 12000 in
theorem sharp : ∃ q ∈ quadrangles singerLines3, ∃ r ∈ quadrangles singerLines3,
    q ≠ r ∧ (common q r).card = 6 := by
  refine ⟨{0, 1, 2, 5}, ?_, {3, 6, 7, 11}, ?_, ?_, ?_⟩ <;> decide +kernel

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.CircuitMoves

def supportsSeven (c d : Circuit) (s : Site) : Prop :=
  ∃ (gate : (i : Fin 7) → Fin (c.size - i.val)) (wire : Fin 7 → ℕ),
    ∀ a ∈ [c, d], ∀ u v : Finset Point, s.1 ∉ u → s.2 ∉ v →
      ((List.finRange 7).foldl (fun b i => eraseGate 26 b (gate i).val (wire i)) a).eval
        (incidenceInput u v) = a.eval (incidenceInput u v)

noncomputable def badSites (c d : Circuit) : Finset Site := by
  classical
  exact Finset.univ.filter fun s => s.1 ∈ singerLines3 s.2 ∧ ¬ supportsSeven c d s

theorem seven_of_five_bad (c d : Circuit) (q r : Finset Point) (hq : q ∈ quadrangles singerLines3)
    (hr : r ∈ quadrangles singerLines3) (hb : (badSites c d).card ≤ 5) :
    ∃ p l : Point, p ∈ singerLines3 l ∧
      (∀ t ∈ [q, r], p ∉ t ∧ l ∉ missLines singerLines3 t) ∧ supportsSeven c d (p, l) := by
  classical
  obtain ⟨s, sq, sr, hn⟩ := good_outside q r hq hr (badSites c d) hb
  have good : supportsSeven c d s := by
    by_contra bad
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sq.1, bad⟩)
  refine ⟨s.1, s.2, sq.1, ?_, good⟩
  intro t ht
  simp only [List.mem_cons, List.mem_singleton] at ht
  rcases ht with h | h
  · simpa only [h] using sq.2
  · simpa only [h] using sr.2

end PEqualNP.Research.Quadrangle17742
"""


def make():
    offsets = (0, 1, 3, 9)
    lines = [{(l + d) % 13 for d in offsets} for l in range(13)]
    rows = []
    for q in combinations(range(13), 4):
        points = set(q)
        if any(len(points & line) > 2 for line in lines):
            continue
        mask = sum(1 << (4 * l + j) for l, line in enumerate(lines) for j, d in enumerate(offsets)
                   if points & line and (l + d) % 13 not in points)
        rows.append("  ({" + ", ".join(map(str, q)) + "}, " + str(mask) + ")")
    groups = [rows[i:i + 13] for i in range(0, len(rows), 13)]
    names = [f"rows{i}" for i in range(len(groups))]
    chunks = [HEADER]
    for name, group in zip(names, groups):
        chunks.append("private def " + name + " : List Row := [\n" + ",\n".join(group) + "]\n\n")
    chunks.append("private def rows : List Row := " + " ++ ".join(names) + "\n\n")
    for i, name in enumerate(names):
        chunks.append(f"set_option maxRecDepth 12000 in\nprivate theorem prices{i} : "
                      f"∀ a ∈ {name}, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by\n"
                      "  decide +kernel\n\n")
    chunks.append("private theorem allRows : ∀ a ∈ rows, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by\n"
                  "  intro a ha\n  simp only [rows, List.mem_append] at ha\n  rcases ha with "
                  + " | ".join(f"h{i}" for i in range(len(groups))) + "\n")
    chunks.extend(f"  · exact prices{i} a h{i}\n" for i in range(len(groups)))
    (HERE / "Quadrangle17742.lean").write_text("".join(chunks) + FOOTER)


if __name__ == "__main__":
    make()
