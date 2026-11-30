import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66028.Replay

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def isAOB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

def monotone2B (C : Circuit) : Bool :=
  C.gates.all fun g => isAOB g.op && decide (g.inputs.length ≤ 2)

theorem monotone2B_sound {C : Circuit} (h : monotone2B C = true) : Monotone2 C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [isAOB]

end PEqualNP.Outside.L_meta_66028.Replay

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_66028 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428070 (5 * i.val + j.val)) C) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [17, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.and, [20, 6]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [16, 22]⟩, ⟨.or, [13, 23]⟩, ⟨.or, [10, 24]⟩], 25⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_meta_66028.Replay.monotone2B_sound (C := c) (by dsimp only [c] <;> decide)
  · have h : ∀ j : Fin c.gates.length,
        (PEqualNP.MetaComplexity.NestedCover.gateAt c j.val).inputs.all
          (fun i => decide (i < 10 + j.val)) = true := by dsimp only [c] <;> decide
    intro j hj i hi
    exact of_decide_eq_true ((List.all_eq_true.mp (h ⟨j, hj⟩)) i hi)
  · dsimp only [c] <;> decide
  · dsimp only [c] <;> decide
