"""Render the actual 34-slot certificate or the independent 35-slot research result."""

import argparse
import json
from pathlib import Path

from synthesis import GOAL, HERE, sources


def chunks(value):
    words=[]
    while value:
        value,part=divmod(value,10**19)
        words.append(part)
    return list(reversed(words))


def emit(program, research):
    given=json.loads((HERE/"statement.json").read_bytes())
    goal=given["statement"]
    budget=35 if research else 34
    if research:
        goal=goal.replace("x1 (88 : ℕ)","x1 (89 : ℕ)").replace("Fin (34 : ℕ)","Fin (35 : ℕ)")
    native=given["module"] if not research else "PEqualNP.Research.Bitset18968.suffix35"
    ops=[tuple(row) for row in program["gates"]]
    output=program["output_wire"]
    if len(ops)>budget:
        raise ValueError("The program exceeds the requested gate bound")
    values=sources()
    for i,(operator,a,b) in enumerate(ops,55):
        if a>=i or b>=i or operator not in ("and","or"):
            raise ValueError("Invalid operand or gate")
        values[i]=values[a]&values[b] if operator=="and" else values[a]|values[b]
    if values[output]!=GOAL:
        raise ValueError("The circuit computes a different registered word")
    while len(ops)<budget:
        ops.append(("or",output,output))
        output=54+len(ops)
        values[output]=GOAL
    if output!=54+budget:
        raise ValueError("The designated output must be last")
    rows=",\n    ".join(str(chunks(values.get(i,0))) for i in range(55+budget))
    left=", ".join(str(a) for _,a,_ in ops)
    right=", ".join(str(b) for _,_,b in ops)
    return f"""import Mathlib
import PEqualNP.Defs

-- The base-10^19 witness encoding follows ItsMeSamey's L-meta-18966 (PR 23692).
theorem {native} : ({goal}) := by
  let w (i : ℕ) := (([{rows}] : List (List ℕ)).getD i []).foldl (fun x y => 10^19*x+y) 0
  let a : Fin {budget} → ℕ := ![{left}]
  let b : Fin {budget} → ℕ := ![{right}]
  have bound : ∀ j : Fin {budget}, a j < 55+j.val ∧ b j < 55+j.val := by decide +kernel
  have allowed : ∀ j : Fin {budget}, (a j < 44 ∨ 54 ≤ a j) ∧ (b j < 44 ∨ 54 ≤ b j) := by decide +kernel
  have step : ∀ j : Fin {budget}, w (55+j.val) = w (a j) &&& w (b j) ∨
      w (55+j.val) = w (a j) ||| w (b j) := by decide +kernel
  refine ⟨w, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro j
  exact ⟨⟨a j,(bound j).1⟩, ⟨b j,(bound j).2⟩, (allowed j).1, (allowed j).2, step j⟩
"""


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("program",type=Path)
    parser.add_argument("--research",action="store_true")
    args=parser.parse_args()
    given=json.loads((HERE/"statement.json").read_bytes())
    out=HERE/"Bitset18968.lean" if args.research else HERE/given["file"]
    out.write_text(emit(json.loads(args.program.read_bytes()),args.research))
