import Mathlib

namespace PEqualNP.Outside.L_lib_382

private theorem coefficientChoice {ι : Type} [Fintype ι] (s : ι → Bool → ℕ) (N : ℕ) :
    0 < (∏ i, ((Polynomial.X : Polynomial ℕ) ^ s i false + Polynomial.X ^ s i true)).coeff N ↔
    ∃ f : ι → Bool, (∑ i, s i (f i)) = N := by
  classical
  let X : Polynomial ℕ := Polynomial.X
  have expand : (∏ i, (X ^ s i false + X ^ s i true)) =
      ∑ f : ι → Bool, X ^ (∑ i, s i (f i)) := by
    have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool)) (fun i b => X ^ s i b)
    simpa only [Fintype.sum_bool, add_comm, Fintype.piFinset_univ, Finset.prod_pow_eq_pow_sum] using h
  change 0 < (∏ i, (X ^ s i false + X ^ s i true)).coeff N ↔ _
  rw [expand, Polynomial.finsetSum_coeff]
  simp only [X, Polynomial.coeff_X_pow]
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro v
  split_ifs with h
  · simp [h.symm]
  · simp [Ne.symm h]

private theorem permMembership {α : Type} [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : Fintype.card {x // P x} = Fintype.card {x // Q x}) :
    ∃ π : Equiv.Perm α, ∀ x, P x ↔ Q (π x) := by
  classical
  let pos := Fintype.equivOfCardEq h
  let neg := Fintype.equivOfCardEq (α := {x // ¬P x}) (β := {x // ¬Q x}) (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h])
  let π := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr pos neg).trans (Equiv.sumCompl Q))
  refine ⟨π,fun x => ?_⟩
  by_cases hx : P x
  · have e : π x = (pos ⟨x,hx⟩).val := by simp [π, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [e]
    exact ⟨fun _ => (pos _).property, fun _ => hx⟩
  · have e : π x = (neg ⟨x,hx⟩).val := by simp [π, Equiv.sumCompl_symm_apply_of_neg hx]
    rw [e]
    exact ⟨fun t => (hx t).elim, fun t => ((neg _).property t).elim⟩

private theorem halfSize (N : ℕ) : Fintype.card {v : Fin (2*N) // v.val < N} = N := by
  let e : {v : Fin (2*N) // v.val < N} ≃ Fin N :=
    { toFun := fun x => ⟨x.1.val,x.2⟩
      invFun := fun x => ⟨⟨x.val,by omega⟩,x.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

private theorem sumSides {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (c : α → ι) (b : α → Bool) (side : ι → Bool) :
    (∑ i, (Finset.univ.filter fun v => c v = i ∧ b v = side i).card) =
      (Finset.univ.filter fun v => b v = side (c v)).card := by
  classical
  let U := Finset.univ.filter fun v => b v = side (c v)
  have h (i : ι) : Finset.univ.filter (fun v => c v = i ∧ b v = side i) = U.filter (fun v => c v = i) := by
    ext v
    by_cases hv : c v = i <;> simp [U,hv]
  simp_rw [h]
  simpa only [Finset.card_eq_sum_ones] using Finset.sum_fiberwise U c (fun _ => (1:ℕ))

private theorem componentFlip {α E ι : Type} (l r : E → α) (b f : α → Bool) (c : α → ι)
    (hb : ∀ z, b (l z) ≠ b (r z)) (hf : ∀ z, f (l z) ≠ f (r z))
    (sur : Function.Surjective c)
    (rel : ∀ x y, c x = c y ↔ Relation.EqvGen (fun u v => ∃ z, l z = u ∧ r z = v) x y) :
    ∃ side : ι → Bool, ∀ v, f v = true ↔ b v = side (c v) := by
  classical
  let label (x : α) := if f x then b x else !b x
  have same : ∀ x y, Relation.EqvGen (fun u v => ∃ z, l z = u ∧ r z = v) x y → label x = label y := by
    intro x y h
    induction h with
    | rel x y e =>
      obtain ⟨z,rfl,rfl⟩ := e
      specialize hb z
      specialize hf z
      cases h₁ : b (l z) <;> cases h₂ : b (r z) <;> cases h₃ : f (l z) <;> cases h₄ : f (r z) <;> simp_all [label]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  let repr := fun i => Classical.choose (sur i)
  have crepr (i : ι) : c (repr i) = i := Classical.choose_spec (sur i)
  refine ⟨fun i => label (repr i), fun v => ?_⟩
  have h : label v = label (repr (c v)) := same _ _ ((rel _ _).mp (crepr _).symm)
  change f v = true ↔ b v = label (repr (c v))
  rw [← h]
  cases hbv : b v <;> cases hfv : f v <;> simp [label,hbv,hfv]

end PEqualNP.Outside.L_lib_382

open PEqualNP.Outside.L_lib_382

theorem PEqualNP.Outside.L_lib_382 :
∀ (n N t : ℕ) (left right : Fin n → Fin (2 * N))
  (base : Fin (2 * N) → Bool) (comp : Fin (2 * N) → Fin t),
  (∀ z, base (left z) ≠ base (right z)) →
  Function.Surjective comp →
  (∀ x y, comp x = comp y ↔
    Relation.EqvGen (fun u v => ∃ z, left z = u ∧ right z = v) x y) →
  let sides := fun (c : Fin t) (b : Bool) =>
    (Finset.univ.filter (fun v => comp v = c ∧ base v = b)).card
  let orientations : Polynomial ℕ :=
    ∏ c : Fin t, (Polynomial.X ^ (sides c false) + Polynomial.X ^ (sides c true))
  (∃ π : Equiv.Perm (Fin (2 * N)), ∀ z,
    decide ((π (left z)).val < N) ≠ decide ((π (right z)).val < N)) ↔
    0 < orientations.coeff N := by
  classical
  intro n N t l r b c hb sur rel
  let sides (i : Fin t) (a : Bool) := (Finset.univ.filter (fun v => c v = i ∧ b v = a)).card
  change _ ↔ 0 < (∏ i, ((Polynomial.X : Polynomial ℕ) ^ sides i false + Polynomial.X ^ sides i true)).coeff N
  rw [coefficientChoice]
  constructor
  · rintro ⟨π,diff⟩
    let f (x : Fin (2*N)) := decide ((π x).val < N)
    obtain ⟨s,hs⟩ := componentFlip l r b f c hb diff sur rel
    refine ⟨s,?_⟩
    change (∑ i, (Finset.univ.filter fun v => c v = i ∧ b v = s i).card) = N
    rw [sumSides]
    let e := π.subtypeEquiv (p := fun v => b v = s (c v)) (q := fun v => v.val < N)
      (fun v => (hs v).symm.trans (by simp [f]))
    calc
      _ = Fintype.card {v // b v = s (c v)} := (Fintype.card_subtype _).symm
      _ = Fintype.card {v : Fin (2*N) // v.val < N} := Fintype.card_congr e
      _ = N := halfSize N
  · rintro ⟨s,hs⟩
    let P (v : Fin (2*N)) := b v = s (c v)
    have cardP : Fintype.card {v // P v} = Fintype.card {v : Fin (2*N) // v.val < N} := by
      rw [halfSize, Fintype.card_subtype]
      exact (sumSides c b s).symm.trans hs
    obtain ⟨π,hπ⟩ := permMembership P (fun v => v.val < N) cardP
    refine ⟨π,fun z eq => ?_⟩
    have eqc : c (l z) = c (r z) := (rel _ _).mpr (Relation.EqvGen.rel _ _ ⟨z,rfl,rfl⟩)
    have heq : (π (l z)).val < N ↔ (π (r z)).val < N := by
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp eq
    have h := (hπ (l z)).trans (heq.trans (hπ (r z)).symm)
    change (b (l z) = s (c (l z)) ↔ b (r z) = s (c (r z))) at h
    rw [eqc] at h
    have hn := hb z
    cases hl : b (l z) <;> cases hr : b (r z) <;> cases hv : s (c (r z)) <;> simp_all
