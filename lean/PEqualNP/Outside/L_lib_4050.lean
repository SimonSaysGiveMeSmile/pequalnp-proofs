import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4050

abbrev Pt (n : ℕ) := Fin n → Bool

def bitval (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

noncomputable def Hull (k : ℕ) {n : ℕ} (R : Finset (Pt n)) : Finset (Pt n) :=
  @Finset.filter (Pt n) (fun x => ∃ c : Pt n → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitval k (p i)) = bitval k (x i))
    (fun p => Classical.propDecidable _) Finset.univ

theorem outside (k : ℕ) {n : ℕ} (R : Finset (Pt n)) (a b d x : Pt n)
    (ha : a ∈ R) (hb : b ∈ R) (hd : d ∈ R) (hx : x ∉ R)
    (aff : ∀ i, bitval k (a i) + bitval k (b i) - bitval k (d i) = bitval k (x i)) :
    Hull k R ≠ R := by
  classical
  intro eq
  apply hx
  rw [← eq]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  let w (t p : Pt n) : ZMod k := if p = t then 1 else 0
  have sumw (t : Pt n) (ht : t ∈ R) : (∑ p ∈ R, w t p) = 1 := by
    simp [w, ht]
  have moment (t : Pt n) (ht : t ∈ R) (i : Fin n) :
      (∑ p ∈ R, w t p * bitval k (p i)) = bitval k (t i) := by
    simp [w, ite_mul, ht]
  refine ⟨fun p => w a p + w b p - w d p, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sumw a ha, sumw b hb, sumw d hd]
    ring
  · intro i
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, moment a ha i, moment b hb i, moment d hd i]
    exact aff i

def givenRelation : Finset (Pt 7) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 6, 7, 9, 10, 11, 17, 18, 21, 22, 29, 30, 33, 34, 35, 42, 43, 49, 50, 77, 78, 84, 85, 92, 93, 94, 97, 98, 105, 106, 109, 110, 116, 117, 118, 120, 121, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

def pointA : Pt 7 := ![true, false, false, false, false, false, false]
def pointB : Pt 7 := ![false, true, false, false, false, false, false]
def pointD : Pt 7 := ![true, true, false, false, false, false, false]
def pointX : Pt 7 := ![false, false, false, false, false, false, false]

end PEqualNP.Outside.L_lib_4050

open PEqualNP.Outside.L_lib_4050 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_4050 : (¬ (
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 6, 7, 9, 10, 11, 17, 18, 21, 22, 29, 30, 33, 34, 35, 42, 43, 49, 50, 77, 78, 84, 85, 92, 93, 94, 97, 98, 105, 106, 109, 110, 116, 117, 118, 120, 121, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel
  )) := by
  exact outside 4 givenRelation pointA pointB pointD pointX (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
