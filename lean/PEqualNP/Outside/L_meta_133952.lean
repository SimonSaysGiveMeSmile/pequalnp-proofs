import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133952.Replay

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def isAONB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g => isAONB g.op && decide (g.inputs.length ≤ 2)

theorem fanInTwoB_sound {C : Circuit} (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [isAONB]

end PEqualNP.Outside.L_meta_133952.Replay

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_133952 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561189 (5 * i.val + j.val)) C) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [8, 1]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [6, 14]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_meta_133952.Replay.fanInTwoB_sound (C := c) (by dsimp only [c] <;> decide)
  · have h : ∀ j : Fin c.gates.length,
        (PEqualNP.MetaComplexity.NestedCover.gateAt c j.val).inputs.all
          (fun i => decide (i < 10 + j.val)) = true := by dsimp only [c] <;> decide
    intro j hj i hi
    exact of_decide_eq_true ((List.all_eq_true.mp (h ⟨j, hj⟩)) i hi)
  · dsimp only [c] <;> decide
  · dsimp only [c] <;> decide
