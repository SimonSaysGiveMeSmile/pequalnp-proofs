"""Export the constructed gates for the official Lean checker and the research handoff."""
from pathlib import Path
import json
import os

gates = [line.split() for line in Path("best.gates").read_text().splitlines()]
size = len(gates)
wire_data = [[op, int(a), int(b)] for op, a, b in gates]
print(f"::notice title=Crown witness with {size} gates::{json.dumps(wire_data, separators=(',', ':'))}")
with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a") as summary:
    summary.write(f"The eight-by-eight crown construction uses {size} gates. The source is the published L-meta-18822 circuit.\n")
# A research upper bound is given its own name when it is larger than the posted bound.
match = size <= 25
name = "L_meta_18830" if match else "L_crown_eight_upper"
bound = 25 if match else size
statement = f"PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => decide (u ≠ v)) {bound}"
outside = Path("lean/PEqualNP/Outside")
outside.mkdir(parents=True, exist_ok=True)
qual = "PEqualNP.CircuitLowerBounds.GateOp."
pretty = ",\n      ".join("{ op := " + qual + ("or" if op=="|" else "and") +
                        f", inputs := [{a}, {b}]" + " }" for op,a,b in gates)
file = outside / f"{name}.lean"
aux = f"PEqualNP.Outside.{name}_aux"
file.write_text("import Mathlib\nimport PEqualNP.Defs\n\n"
                f"namespace {aux}\n\n"
                "open PEqualNP.CircuitLowerBounds\n\n"
                "/-- Restriction of the circuit in L-meta-18822, followed by gate resynthesis. -/\n"
                f"def gates : List Gate := [\n      {pretty}\n    ]\n\n"
                f"def witness : Circuit := ⟨gates, {15 + size}⟩\n\n"
                "theorem basis : PEqualNP.MetaComplexity.Monotone2 witness := by\n"
                "  intro g hg\n"
                "  change (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2\n"
                "  change g ∈ gates at hg\n"
                "  simp only [gates, List.mem_cons, List.not_mem_nil, or_false] at hg\n"
                "  rcases hg with " + " | ".join(["rfl"] * size) + " <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩\n\n"
                f"end {aux}\n\nopen {aux}\n\n"
                "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n"
                f"theorem PEqualNP.Outside.{name} : {statement} := by\n"
                "  refine ⟨witness, basis, by decide, ?_⟩\n  decide +kernel\n")
Path(os.environ["RUNNER_TEMP"],"crown-statement").write_text(statement+"\n")
with Path(os.environ["GITHUB_ENV"]).open("a") as env:
    env.write(f"PROOF_NAME={name}\n")
