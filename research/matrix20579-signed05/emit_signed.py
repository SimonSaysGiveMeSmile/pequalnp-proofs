"""Generate a Lean replay for the published gate list and its six diagonal readings."""

import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
data = json.loads((HERE / "signed-best.json").read_bytes())
spec = json.loads((HERE / "statement.json").read_bytes())
words = [int(s, 16) for s in re.findall(r"0x[0-9a-f]+", spec["statement"])]
gates = data["gates"]
root = data["output"]
size = len(gates)
first = next(i for i, (op, _, _) in enumerate(gates) if op == "!")
probes = [(0, 9), (4, 30), (1, 20), (9, 0), (10, 4), (24, 28)]


def observations(bypass):
    full = (1 << 1024) - 1
    values = [((1 << 32) - 1) << (32 * r) for r in range(32)]
    values += [sum(1 << (32 * r + c) for r in range(32)) for c in range(32)]
    for i, (op, a, b) in enumerate(gates):
        if op == "|":
            values.append(values[a] | values[b])
        elif op == "&":
            values.append(values[a] & values[b])
        else:
            values.append(values[a] if bypass and i == first else full ^ values[a])
    return values


def literal(items, width):
    return "[\n  " + ",\n  ".join(", ".join(items[i:i+width]) for i in range(0, len(items), width)) + "]"


def table_literal(word):
    return literal([hex((word >> (32*r)) & 0xffffffff) for r in range(32)], 8)


def lemma(name, instance, table):
    return f"""set_option maxRecDepth 8192 in
theorem {name} :
    PEqualNP.Represents.Represents (fun u v : Fin 32 => ({table}.getD u.val 0).testBit v.val)
      {instance} := by
  apply PEqualNP.Library.Helpers.PromiseColTree.represents_of_tcols (N := 10) (D := 8)
    (by decide) {instance}
  · intro r hr
    simp only [{table}, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
"""


observed = observations(False)
bypassed = observations(True)
target = sum(w << (32 * i) for i, w in enumerate(words))
assert len(words) == 32 and observed[root] == target and root < 64 + size <= 256
assert sum(((observed[64 + first] >> (32*r+c)) & 1) << i for i,(r,c) in enumerate(probes)) == 5
difference = target ^ bypassed[root]
assert difference and sum(op == "!" for op, _, _ in gates) == 1
row, col = divmod((difference & -difference).bit_length()-1, 32)
ops = {"&": 0, "|": 1, "!": 2}
codes = literal([f"({ops[op]},{a},{b})" for op, a, b in gates], 8)
source = f"""import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.PromiseColTree

namespace PEqualNP.Research.Matrix20579

open PEqualNP.CircuitLowerBounds

def codes : List (ℕ × ℕ × ℕ) := {codes}

def build (bypass : Bool) (wire : ℕ) : Circuit :=
  ⟨codes.map (fun (o,a,b) =>
    if o = 2 then ⟨if bypass then .or else .not, [a]⟩
    else ⟨if o = 0 then .and else .or, [a,b]⟩), wire⟩

def circuit := build false {root}
def firstInverter := build false {64 + first}
def bypassCircuit := build true {root}

def table : List ℕ := {table_literal(target)}

def inverterTable : List ℕ := {table_literal(observed[64 + first])}

def bypassTable : List ℕ := {table_literal(bypassed[root])}

set_option maxRecDepth 8192 in
theorem gateCount :
    PEqualNP.MetaComplexity.FanInTwo circuit ∧ circuit.size = {size} := by
  exact ⟨PEqualNP.Library.Helpers.Replay.fanInTwoB_sound (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
theorem singleNot :
    (codes.map Prod.fst).count 2 = 1 ∧ (codes.getD {first} (0,0,0)).1 = 2 := by
  decide +kernel

"""
source += lemma("tableValues", "circuit", "table") + "\n"
source += lemma("inverterValues", "firstInverter", "inverterTable") + "\n"
source += lemma("bypassValues", "bypassCircuit", "bypassTable") + "\n"
source += f"""def probes : List (Fin 32 × Fin 32) := {str(probes).replace(" ", "")}

theorem firstNotReadings :
    probes.map (fun p => firstInverter.eval (PEqualNP.Represents.oneEach p.1 p.2)) =
      [true, false, true, false, false, false] := by
  have h (u v : Fin 32) : firstInverter.eval (PEqualNP.Represents.oneEach u v) =
      (inverterTable.getD u.val 0).testBit v.val := inverterValues u v
  simp only [probes, List.map_cons, List.map_nil, h] <;> decide +kernel

theorem inverterAffectsOutput :
    circuit.eval (PEqualNP.Represents.oneEach ({row} : Fin 32) ({col} : Fin 32)) ≠
      bypassCircuit.eval (PEqualNP.Represents.oneEach ({row} : Fin 32) ({col} : Fin 32)) := by
  rw [tableValues ({row} : Fin 32) ({col} : Fin 32), bypassValues ({row} : Fin 32) ({col} : Fin 32)]
  decide +kernel

end PEqualNP.Research.Matrix20579
"""
(HERE / "Matrix20579.lean").write_text(source)
print(f"{size} gates, inverter at wire {64 + first}, sensitive on {difference.bit_count()} cells")
