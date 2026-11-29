import PEqualNP.Defs
import Mathlib.Data.List.GetD

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_61565 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 0 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 1048576 (5 * i.val + j.val)) C)) := by
  rintro ⟨⟨gs, o⟩, _, _, sz, rep⟩
  change gs.length ≤ 0 at sz
  have empty : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  by_cases h : o < 10
  · have finite : ∀ t : Fin 10, ¬ PEqualNP.Represents.Represents
        (fun (i j : Fin 5) => Nat.testBit 1048576 (5 * i.val + j.val))
        (⟨[], t.val⟩ : PEqualNP.CircuitLowerBounds.Circuit) := by decide
    exact finite ⟨o, h⟩ rep
  · have atCell := rep (4 : Fin 5) (0 : Fin 5)
    let x := PEqualNP.Represents.oneEach (4 : Fin 5) (0 : Fin 5)
    change x.getD o false = true at atCell
    have len : x.length = 10 := by dsimp only [x] <;> decide
    rw [List.getD_eq_default x false (by omega)] at atCell
    cases atCell
