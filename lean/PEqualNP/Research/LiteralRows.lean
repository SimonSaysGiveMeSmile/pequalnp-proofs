import PEqualNP.Outside.L_meta_25500
import PEqualNP.Outside.L_meta_25489

namespace PEqualNP.Research.LiteralRows

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_25500_aux

/- We use the column encoding and row separation proved by rca-umb in PR 38693.
   The final circuit bound uses ArtSabintsev's theorem from PR 38583. -/

private theorem column_cases {h : ℕ} (c : Fin (2 * h)) :
    ∃ (j : Fin h) (e : Bool), col j e = c := by
  let j : Fin h := ⟨c.val / 2, by have := c.isLt; omega⟩
  by_cases he : c.val % 2 = 1
  · refine ⟨j, true, Fin.ext ?_⟩
    change 2 * (c.val / 2) + 1 = c.val
    omega
  · refine ⟨j, false, Fin.ext ?_⟩
    change 2 * (c.val / 2) + 0 = c.val
    omega

theorem row_weight {r h : ℕ} (b : Fin r → Fin h → Bool) (x : Fin r) :
    (Finset.univ.filter (fun c => lit b x c = true)).card = h := by
  classical
  let f : Fin h → Fin (2 * h) := fun j => col j (b x j)
  have hi : Function.Injective f := fun _ _ e => (col_inj e).1
  have hs : Finset.univ.filter (fun c => lit b x c = true) = Finset.univ.image f := by
    ext c
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hc⟩
      obtain ⟨j, e, rfl⟩ := column_cases c
      rw [lit_col] at hc
      have hval : b x j = e := by simpa using hc
      exact ⟨j, Finset.mem_univ _, by simp [f, hval]⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨Finset.mem_univ _, by simp [f, lit_col]⟩
  rw [hs, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

theorem unique_read_bound {r h : ℕ} (b : Fin r → Fin h → Bool) (C : Circuit)
    (hh : 2 ≤ h) (hb : Function.Injective b)
    (hvar : ∀ j, ∃ u v, b u j = false ∧ b v j = true)
    (hm : Monotone2 C) (hback : NestedCover.ReadsBack (r + 2 * h) C)
    (hrep : Represents (lit b) C)
    (hread : ∀ x : Fin r,
      NestedCover.readsIn C (Finset.range C.size) x.val = 1 ∧
      ∃ (j : Fin C.gates.length) (s : ℕ),
        (C.gates.get j).op = GateOp.or ∧
        ((C.gates.get j).inputs = [x.val, s] ∨ (C.gates.get j).inputs = [s, x.val])) :
    2 * r ≤ C.size := by
  have hinj : Function.Injective (lit b) := by
    intro u v heq
    by_contra hne
    obtain ⟨c, hu, hv⟩ := lit_sep b hb u v hne
    have hc := congrFun heq c
    simp [hu, hv] at hc
  have hzero : ∀ c, ∃ v, lit b v c = false := by
    intro c
    obtain ⟨j, e, rfl⟩ := column_cases c
    obtain ⟨u, v, hu, hv⟩ := hvar j
    cases e
    · exact ⟨v, by simp [lit_col, hv]⟩
    · exact ⟨u, by simp [lit_col, hu]⟩
  exact PEqualNP.Outside.L_meta_25489 r h (lit b) C hh hinj (row_weight b) hzero hm hback hrep hread

end PEqualNP.Research.LiteralRows
