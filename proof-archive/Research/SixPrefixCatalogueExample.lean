import PEqualNP.Defs

namespace PEqualNP.Research.SixPrefixCatalogueExample

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩], 0⟩

theorem boundedFanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate member
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

end PEqualNP.Research.SixPrefixCatalogueExample

theorem PEqualNP.Research.SixPrefixCatalogueExample : ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (8+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 8 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 7,
    let xs := (List.ofFn (fun i : Fin 6 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (34 : Nat).testBit t.val ∧
    w.getD q.val false = (48 : Nat).testBit t.val ∧
    w.getD r.val false = (56 : Nat).testBit t.val := by
  refine ⟨PEqualNP.Research.SixPrefixCatalogueExample.circuit, ⟨14, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, PEqualNP.Research.SixPrefixCatalogueExample.boundedFanIn, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide +kernel
