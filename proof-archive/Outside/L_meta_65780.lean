import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65780.Replay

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

end PEqualNP.Outside.L_meta_65780.Replay

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_65780 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395367 (5 * i.val + j.val)) C) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [17, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [19, 0]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [21, 1]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [18, 23]⟩, ⟨.or, [15, 24]⟩, ⟨.or, [12, 25]⟩], 26⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_meta_65780.Replay.monotone2B_sound (C := c) (by dsimp only [c] <;> decide)
  · have h : ∀ j : Fin c.gates.length,
        (PEqualNP.MetaComplexity.NestedCover.gateAt c j.val).inputs.all
          (fun i => decide (i < 10 + j.val)) = true := by dsimp only [c] <;> decide
    intro j hj i hi
    exact of_decide_eq_true ((List.all_eq_true.mp (h ⟨j, hj⟩)) i hi)
  · dsimp only [c] <;> decide
  · dsimp only [c] <;> decide
