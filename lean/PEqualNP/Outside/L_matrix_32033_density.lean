import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_matrix_32033_density_aux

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
