import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_matrix_32033_energy_aux

private theorem kernel_count {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [DecidableEq W] {n : ℕ} (L : (Fin n → K) →ₗ[K] W) :
    (∑ x : Fin n → K, if L x = 0 then 1 else 0) =
      (Fintype.card K) ^ (n - Module.finrank K (LinearMap.range L)) := by
  classical
  have dim := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at dim
  have fiber : (Finset.univ.filter (fun x => L x = 0)).card = Fintype.card (LinearMap.ker L) := by
    exact (Fintype.card_subtype (fun x => L x = 0)).symm
  rw [← Finset.card_filter, fiber, Module.card_eq_pow_finrank (K := K)]
  congr 1
  omega

private theorem dot_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {c : ℕ} (v : Fin c → K) :
    (∑ b : Fin c → K, if dotProduct v b = 0 then 1 else 0) =
      if v = 0 then (Fintype.card K)^c else (Fintype.card K)^(c-1) := by
  classical
  by_cases hv : v = 0
  · subst v
    simp
  · rw [if_neg hv]
    let L : (Fin c → K) →ₗ[K] K := dotProductBilin K K v
    change (∑ b : Fin c → K, if L b = 0 then 1 else 0) = _
    rw [kernel_count]
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    have onto : Function.Surjective L := by
      intro y
      refine ⟨Pi.single j (y / v j), ?_⟩
      change dotProduct v (Pi.single j (y / v j)) = y
      rw [dotProduct_single]
      field_simp
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self]

private theorem eval_dot {K : Type*} [Field K] {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) K) (a : Fin r → K) (b : Fin c → K) :
    (∑ i, ∑ j, a i * A i j * b j) = dotProduct (A.transpose.mulVecLin a) b := by
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem eval_collision {K : Type*} [Field K] [Fintype K] [DecidableEq K] {r c : ℕ}
    (A B : Matrix (Fin r) (Fin c) K) :
    (∑ a : Fin r → K, ∑ b : Fin c → K,
      if (∑ i, ∑ j, a i * A i j * b j) = (∑ i, ∑ j, a i * B i j * b j) then 1 else 0) =
      let Q := Fintype.card K
      let h := (A-B).rank
      Q^(r-h)*Q^c + (Q^r-Q^(r-h))*Q^(c-1) := by
  classical
  let M := A-B
  let L := M.transpose.mulVecLin
  let Q := Fintype.card K
  have diff (a : Fin r → K) (b : Fin c → K) :
      (∑ i, ∑ j, a i * A i j * b j) = (∑ i, ∑ j, a i * B i j * b j) ↔ dotProduct (L a) b = 0 := by
    rw [← eval_dot M, ← sub_eq_zero]
    simp only [M, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have lhs : (∑ a : Fin r → K, ∑ b : Fin c → K,
      if (∑ i, ∑ j, a i * A i j * b j) = (∑ i, ∑ j, a i * B i j * b j) then 1 else 0) =
        ∑ a : Fin r → K, if L a = 0 then Q^c else Q^(c-1) := by
    simp only [diff, dot_count, Q]
  have kerCard : (Finset.univ.filter (fun a => L a = 0)).card = Q^(r-M.rank) := by
    rw [Finset.card_filter, kernel_count]
    change Q^(r-M.transpose.rank) = _
    rw [Matrix.rank_transpose]
  have compl : (Finset.univ.filter (fun a => ¬ L a = 0)).card = Q^r-Q^(r-M.rank) := by
    rw [Finset.card_filter_not, kerCard]
    simp [Q]
  rw [lhs]
  simpa only [Finset.sum_ite, Finset.sum_const, Nat.nsmul_eq_mul, kerCard, compl]

private theorem collision_cs {ι K : Type*} [DecidableEq ι] [DecidableEq K]
    (D : Finset ι) (f : ι → K) :
    D.card^2 ≤ (D.image f).card * ∑ v ∈ D ×ˢ D, if f v.1 = f v.2 then 1 else 0 := by
  classical
  let r := fun z => (D.filter (fun a => f a = z)).card
  have h1 : D.card = ∑ s ∈ D.image f, r s := Finset.card_eq_sum_card_image f D
  have h2 : ∑ s ∈ D.image f, r s ^ 2 = ∑ p ∈ D, r (f p) := by
    calc
      _ = ∑ s ∈ D.image f, ∑ p ∈ D with f p = s, r s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_const, Nat.nsmul_eq_mul, sq]
      _ = _ := Finset.sum_fiberwise_of_maps_to' (fun p hp => Finset.mem_image_of_mem _ hp) _
  have h3 : ∑ p ∈ D, r (f p) = ∑ v ∈ D ×ˢ D, if f v.1 = f v.2 then 1 else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [r, Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : f a = f b <;> simp [e, eq_comm]
  rw [←h3,←h2]
  conv_lhs => rw [h1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (D.image f) (fun s => r s) (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, Nat.nsmul_eq_mul] at hcs
  exact le_of_le_of_eq hcs (mul_comm _ _)


end PEqualNP.Outside.L_matrix_32033_energy_aux

open PEqualNP.Outside.L_matrix_32033_energy_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_matrix_32033_energy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {r c : ℕ} (D : Finset (Matrix (Fin r) (Fin c) K)) :
    let Q := Fintype.card K
    let eval := fun (a : Fin r → K) (b : Fin c → K) (M : Matrix (Fin r) (Fin c) K) =>
      ∑ i, ∑ j, a i * M i j * b j
    let mass := ∑ M ∈ D, ∑ N ∈ D,
      let h := (M-N).rank
      Q^(r-h)*Q^c+(Q^r-Q^(r-h))*Q^(c-1)
    ∃ a b, Q^(r+c)*D.card^2 ≤ (D.image (eval a b)).card * mass := by
  classical
  intro Q eval mass
  let I := (Fin r → K) × (Fin c → K)
  let E := fun (i : I) => ∑ v ∈ D ×ˢ D, if eval i.1 i.2 v.1 = eval i.1 i.2 v.2 then 1 else 0
  have cardI : Fintype.card I = Q^(r+c) := by
    simp [I, Q, Fintype.card_fun, pow_add]
  have average : ∑ i : I, E i = mass := by
    dsimp only [E]
    rw [Finset.sum_comm, Finset.sum_product]
    refine Finset.sum_congr rfl fun A _ => ?_
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Fintype.sum_prod_type]
    exact eval_collision A B
  obtain ⟨w,_,hw⟩ := Finset.exists_min_image (Finset.univ : Finset I) E Finset.univ_nonempty
  have small : Fintype.card I * E w ≤ mass := calc
    _ = ∑ _i : I, E w := by simp [Nat.nsmul_eq_mul]
    _ ≤ ∑ i : I, E i := Finset.sum_le_sum fun i hi => hw i hi
    _ = _ := average
  refine ⟨w.1,w.2,?_⟩
  rw [←cardI]
  have cs := collision_cs D (eval w.1 w.2)
  calc
    _ ≤ Fintype.card I * ((D.image (eval w.1 w.2)).card * E w) := Nat.mul_le_mul_left _ cs
    _ = (D.image (eval w.1 w.2)).card * (Fintype.card I * E w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ small
