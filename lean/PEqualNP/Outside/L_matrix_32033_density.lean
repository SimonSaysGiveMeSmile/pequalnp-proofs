import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_matrix_32033_density_aux

/-- The number of scalar collisions from a matrix difference of rank h. -/
def weight (Q r c h : ℕ) : ℕ :=
  Q^(r-h) * Q^c + (Q^r - Q^(r-h)) * Q^(c-1)

theorem weight_normal (p r c h : ℕ) :
    weight (p+1) r (c+1) h = (p+1)^c * ((p+1)^r + p*(p+1)^(r-h)) := by
  have lePow : (p+1)^(r-h) ≤ (p+1)^r :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have splitPow := Nat.sub_add_cancel lePow
  unfold weight
  rw [Nat.add_sub_cancel, pow_succ]
  calc
    _ = (p+1)^c * (((p+1)^r-(p+1)^(r-h)) + (p+1)^(r-h) + p*(p+1)^(r-h)) := by ring
    _ = _ := by rw [splitPow]

/-- Distinguish zero, one, and larger ranks before averaging. -/
theorem weight_bound (p r c h : ℕ) (rankBound : h ≤ r) :
    weight (p+1) r (c+1) h * (p+1)^3 ≤
      (p+1)^(r+(c+1)) *
        ((p^2+3*p+1) + (if h = 0 then (p+2)*p^2 else 0) +
          (if h = 1 then p^2 else 0)) := by
  rw [weight_normal]
  cases h with
  | zero =>
    simp only [Nat.sub_zero, if_true, Nat.zero_ne_one, if_false, Nat.add_zero]
    apply le_of_eq
    rw [pow_add (p+1) r (c+1), pow_succ (p+1) c]
    ring
  | succ h =>
    cases h with
    | zero =>
      obtain ⟨a, ha⟩ : ∃ a, r = a+1 := ⟨r-1, by omega⟩
      subst r
      change (p+1)^c * ((p+1)^(a+1) + p*(p+1)^((a+1)-1)) * (p+1)^3 ≤
        (p+1)^((a+1)+(c+1)) * (((p^2+3*p+1)+0)+p^2)
      rw [Nat.add_sub_cancel]
      apply le_of_eq
      rw [pow_add (p+1) (a+1) (c+1), pow_succ (p+1) a, pow_succ (p+1) c]
      ring
    | succ h =>
      obtain ⟨a, ha⟩ : ∃ a, r = a+2 := ⟨r-2, by omega⟩
      subst r
      have subPow : (p+1)^(a+2-(h+2)) ≤ (p+1)^a := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Nat.succ_ne_zero, Nat.succ.injEq, if_false, Nat.add_zero]
      calc
        _ ≤ (p+1)^c * ((p+1)^(a+2) + p*(p+1)^a) * (p+1)^3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ subPow) _))
        _ = _ := by
          rw [pow_add (p+1) (a+2) (c+1), pow_add (p+1) a 2, pow_succ (p+1) c]
          ring

set_option maxHeartbeats 900000 in
theorem total_weight {ι : Type*} [DecidableEq ι] (D : Finset ι)
    (rankOf : ι → ι → ℕ) (p r c : ℕ)
    (rankBound : ∀ a ∈ D, ∀ b ∈ D, rankOf a b ≤ r)
    (rankZero : ∀ a b, rankOf a b = 0 ↔ a = b) :
    (∑ a ∈ D, ∑ b ∈ D, weight (p+1) r (c+1) (rankOf a b)) * (p+1)^3 ≤
      (p+1)^(r+(c+1)) *
        (D.card^2*(p^2+3*p+1) +
          (((D.product D).filter (fun v => rankOf v.1 v.2 = 1)).card + D.card*(p+2))*p^2) := by
  classical
  let pairs := D ×ˢ D
  have diag : pairs.filter (fun v => rankOf v.1 v.2 = 0) = D.diag := by
    apply Finset.ext
    rintro ⟨a,b⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_diag, rankZero]
    constructor
    · rintro ⟨⟨ha, _⟩, hab⟩
      exact ⟨ha, hab⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨⟨ha, ha⟩, rfl⟩
  have sumOne (P : ι × ι → Prop) [DecidablePred P] (u : ℕ) :
      (∑ v ∈ pairs, if P v then u else 0) = (pairs.filter P).card * u := by
    simp [Finset.sum_ite]
  let coef := fun (v : ι × ι) => (p^2+3*p+1) +
    (if rankOf v.1 v.2 = 0 then (p+2)*p^2 else 0) + (if rankOf v.1 v.2 = 1 then p^2 else 0)
  have counts : (∑ v ∈ pairs, coef v) = D.card^2*(p^2+3*p+1) +
      ((pairs.filter (fun v => rankOf v.1 v.2 = 1)).card + D.card*(p+2))*p^2 := by
    simp only [coef, Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul]
    rw [sumOne, sumOne, diag, Finset.diag_card]
    simp only [pairs, Finset.card_product]
    ring
  calc
    _ = ∑ v ∈ pairs, weight (p+1) r (c+1) (rankOf v.1 v.2) * (p+1)^3 := by
      rw [← Finset.sum_mul]
      exact congrArg (fun n : ℕ => n * (p+1)^3) (Finset.sum_product D D (fun v => weight (p+1) r (c+1) (rankOf v.1 v.2))).symm
    _ ≤ ∑ v ∈ pairs, (p+1)^(r+(c+1)) * coef v := by
      refine Finset.sum_le_sum (fun v hv => ?_)
      have hmem := Finset.mem_product.mp (show v ∈ D.product D from hv)
      exact weight_bound p r c (rankOf v.1 v.2) (rankBound v.1 hmem.1 v.2 hmem.2)
    _ = _ := by
      rw [← Finset.mul_sum, counts]
      rfl

/-- The collision bound forces more than half of the field to occur. The field has p+1 elements. -/
theorem density (p m e H mass imageSize : ℕ) (positive : 0 < H)
    (weighted : (e + m*(p+2))*p^2 < m^2*(p^2+p+1))
    (upper : mass*(p+1)^3 ≤ H * (m^2*(p^2+3*p+1) + (e+m*(p+2))*p^2))
    (energy : H*m^2 ≤ imageSize*mass) : p+1 < 2*imageSize := by
  have small : m^2*(p^2+3*p+1) + (e+m*(p+2))*p^2 < 2*m^2*(p+1)^2 := calc
    _ < m^2*(p^2+3*p+1) + m^2*(p^2+p+1) := Nat.add_lt_add_left weighted _
    _ = 2*m^2*(p+1)^2 := by ring
  have strict := lt_of_le_of_lt upper (Nat.mul_lt_mul_of_pos_left small positive)
  have hm : 0 < m := by
    by_contra! hz
    have hz' : m = 0 := by omega
    subst m
    simp at weighted
  have hi : 0 < imageSize := by
    by_contra! hz
    have hz' : imageSize = 0 := by omega
    subst imageSize
    have hpos : 0 < H*m^2 := by positivity
    simpa using (not_le_of_gt hpos (by simpa using energy))
  by_contra! hn
  have impossible : (H*m^2)*(p+1)^3 < (H*m^2)*(p+1)^3 := calc
    _ ≤ (imageSize*mass)*(p+1)^3 := Nat.mul_le_mul_right _ energy
    _ = imageSize*(mass*(p+1)^3) := by ring
    _ < imageSize*(H*(2*m^2*(p+1)^2)) := Nat.mul_lt_mul_of_pos_left strict hi
    _ = (2*imageSize)*((H*m^2)*(p+1)^2) := by ring
    _ ≤ (p+1)*((H*m^2)*(p+1)^2) := Nat.mul_le_mul_right _ hn
    _ = (H*m^2)*(p+1)^3 := by ring
  exact (Nat.lt_irrefl _ impossible)

/-- A set larger than half a finite group meets each of its reflected translates. -/
theorem covers {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (S : Finset K) (large : Fintype.card K < 2*S.card) (z : K) :
    ∃ a ∈ S, ∃ b ∈ S, z = a+b := by
  classical
  let reflect : K ↪ K := ⟨fun b => z-b, fun a b h => by
    change z-a = z-b at h
    exact sub_right_inj.mp h⟩
  by_contra noPair
  have hd : Disjoint S (S.map reflect) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hmap
    obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hmap
    change z-b = a at hba
    exact noPair ⟨a, ha, b, hb, sub_eq_iff_eq_add.mp hba⟩
  have hc := Finset.card_le_univ (S ∪ S.map reflect)
  rw [Finset.card_union_of_disjoint hd, Finset.card_map] at hc
  omega

end PEqualNP.Outside.L_matrix_32033_density_aux

theorem PEqualNP.Outside.L_matrix_32033_density
    {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (S : Finset K) (p m e H mass : ℕ) (fieldSize : Fintype.card K = p+1)
    (positive : 0 < H) (weighted : (e+m*(p+2))*p^2 < m^2*(p^2+p+1))
    (upper : mass*(p+1)^3 ≤ H*(m^2*(p^2+3*p+1) + (e+m*(p+2))*p^2))
    (energy : H*m^2 ≤ S.card*mass) : ∀ z : K, ∃ a ∈ S, ∃ b ∈ S, z = a+b := by
  apply PEqualNP.Outside.L_matrix_32033_density_aux.covers S
  rw [fieldSize]
  exact PEqualNP.Outside.L_matrix_32033_density_aux.density p m e H mass S.card positive weighted upper energy
