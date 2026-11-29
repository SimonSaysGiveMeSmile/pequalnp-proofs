import PEqualNP.Defs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

theorem PEqualNP.Outside.L_meta_61772 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 1082401 (5 * i.val + j.val)) C) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[], 5⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · simp [c, PEqualNP.MetaComplexity.FanInTwo]
  · simp [c, PEqualNP.MetaComplexity.NestedCover.ReadsBack]
  · decide
  · decide
