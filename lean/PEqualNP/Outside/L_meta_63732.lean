import PEqualNP.Defs

-- Structure adapted from PEqualNP.Outside.L_meta_61572 (repository proof).

namespace PEqualNP.Outside.L_meta_63732_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.and, [7, 12]⟩,
    ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228515 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_63732_aux

theorem PEqualNP.Outside.L_meta_63732 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228515 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63732_aux.witness, PEqualNP.Outside.L_meta_63732_aux.witness_gates,
    by decide +kernel, by decide +kernel, PEqualNP.Outside.L_meta_63732_aux.witness_represents⟩
