import PEqualNP.MetaComplexity.Helpers.RepReads

namespace PEqualNP.Research.PairSelector

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/- When the two members of the supplied pair coincide, their membership vector is
   one-hot. The restricted circuit represents the identity matrix. We use the
   project's RepReads.reads_le bound on the two sets of forced vertices. -/

theorem selector_size {n : ℕ} (hn : 2 ≤ n) (C : Circuit) (hm : Monotone2 C)
    (hsel : ∀ u a b : Fin n,
      C.eval (List.ofFn (fun i : Fin n => decide (i = u)) ++
        List.ofFn (fun i : Fin n => decide (i = a ∨ i = b))) = decide (u = a ∨ u = b)) :
    2 * n - 1 ≤ C.size := by
  let eqGraph : Fin n → Fin n → Bool := fun u v => decide (u = v)
  have hrep : RepSizeAtMost eqGraph C.size := by
    refine ⟨C, hm, le_rfl, ?_⟩
    intro u a
    simpa [oneEach, eqGraph] using hsel u a a
  have other (u : Fin n) : ∃ v : Fin n, v ≠ u := by
    by_cases hzero : u.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hv : (1 : ℕ) = u.val := congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro heq
      have hv : (0 : ℕ) = u.val := congrArg Fin.val heq
      exact hzero hv.symm
  have hleft : RepReads.forcedL eqGraph = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro u
    obtain ⟨v, hv⟩ := other u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by simp [eqGraph], v, by simp [eqGraph, hv]⟩
  have hright : RepReads.forcedR eqGraph = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨w, hw⟩ := other v
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, by simp [eqGraph], w, by simp [eqGraph, Ne.symm hw]⟩
  have bound := RepReads.reads_le eqGraph hrep
  rw [hleft, hright] at bound
  simp only [Finset.card_univ, Fintype.card_fin] at bound
  omega

end PEqualNP.Research.PairSelector

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Research.PairSelector :
    ¬ ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 8 ∧
      ∀ u a b : Fin 5,
        C.eval (List.ofFn (fun i : Fin 5 => decide (i = u)) ++
          List.ofFn (fun i : Fin 5 => decide (i = a ∨ i = b))) = decide (u = a ∨ u = b) := by
  rintro ⟨C, hm, hsize, hsel⟩
  have hlower := PEqualNP.Research.PairSelector.selector_size (n := 5) (by decide) C hm hsel
  omega
