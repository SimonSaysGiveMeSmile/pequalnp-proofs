import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120160.Replay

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

end PEqualNP.Outside.L_meta_120160.Replay

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_120160 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290725 (5 * i.val + j.val)) C) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 5]⟩], 20⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_meta_120160.Replay.fanInTwoB_sound (C := c) (by dsimp only [c] <;> decide)
  · have h : ∀ j : Fin c.gates.length,
        (PEqualNP.MetaComplexity.NestedCover.gateAt c j.val).inputs.all
          (fun i => decide (i < 10 + j.val)) = true := by dsimp only [c] <;> decide
    intro j hj i hi
    exact of_decide_eq_true ((List.all_eq_true.mp (h ⟨j, hj⟩)) i hi)
  · dsimp only [c] <;> decide
  · dsimp only [c] <;> decide
