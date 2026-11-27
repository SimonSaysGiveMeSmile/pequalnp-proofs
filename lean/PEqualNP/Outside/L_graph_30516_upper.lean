import PEqualNP.Defs

namespace PEqualNP.Outside.L_graph_30516_upper_aux

open PEqualNP.CircuitLowerBounds

/-- Four complete bipartite subgraphs cover precisely the thirteen target edges. -/
def witness : List Gate :=
  [ { op := GateOp.or, inputs := [1, 7] },
    { op := GateOp.or, inputs := [5, 6] },
    { op := GateOp.or, inputs := [1, 5] },
    { op := GateOp.or, inputs := [3, 10] },
    { op := GateOp.or, inputs := [5, 7] },
    { op := GateOp.or, inputs := [0, 8] },
    { op := GateOp.or, inputs := [6, 7] },
    { op := GateOp.and, inputs := [4, 13] },
    { op := GateOp.and, inputs := [0, 9] },
    { op := GateOp.and, inputs := [2, 12] },
    { op := GateOp.and, inputs := [11, 14] },
    { op := GateOp.or, inputs := [15, 16] },
    { op := GateOp.or, inputs := [19, 17] },
    { op := GateOp.or, inputs := [20, 18] } ]

end PEqualNP.Outside.L_graph_30516_upper_aux

open PEqualNP.Outside.L_graph_30516_upper_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_graph_30516_upper : ∃ (gs : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gs, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 14 ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 0, 6, 1, 6, 3, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 0, 6, 1, 6, 3, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 0, 6, 1, 6, 3, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  refine ⟨witness, 21, ?_, rfl, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
