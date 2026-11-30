import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116400

def masks : List ℕ := [6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295]

def corner (t s : Fin 27) : Fin 6 :=
  let union := masks.getD t.val 0 ||| masks.getD s.val 0
  if union &&& 56 = 56 then 3 else if union &&& 448 = 448 then 4 else 5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairWitness : (∀ t t' : Fin 27, t ≠ t' → (0 : Fin 6) < 1 ∧ (1 : Fin 6) < 2 ∧ (2 : Fin 6) < corner t t' ∧
      ∀ e : Fin 15, (e.val = (1 : Fin 6).val * ((1 : Fin 6).val - 1) / 2 + (0 : Fin 6).val ∨ e.val = (2 : Fin 6).val * ((2 : Fin 6).val - 1) / 2 + (0 : Fin 6).val ∨
        e.val = (corner t t').val * ((corner t t').val - 1) / 2 + (0 : Fin 6).val ∨ e.val = (2 : Fin 6).val * ((2 : Fin 6).val - 1) / 2 + (1 : Fin 6).val ∨
        e.val = (corner t t').val * ((corner t t').val - 1) / 2 + (1 : Fin 6).val ∨ e.val = (corner t t').val * ((corner t t').val - 1) / 2 + (2 : Fin 6).val) → (Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t.val 0) e.val || Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t'.val 0) e.val) = true) := by decide +kernel

end PEqualNP.Outside.L_meta_116400

open PEqualNP.Outside.L_meta_116400 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_116400 : ((∀ t : Fin 27, (List.ofFn fun e : Fin 15 => Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t.val 0) e.val).count true = 9) ∧
(∀ t : Fin 27, ¬ ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
      ∀ e : Fin 15, (e.val = b.val * (b.val - 1) / 2 + a.val ∨ e.val = c.val * (c.val - 1) / 2 + a.val ∨
        e.val = d.val * (d.val - 1) / 2 + a.val ∨ e.val = c.val * (c.val - 1) / 2 + b.val ∨
        e.val = d.val * (d.val - 1) / 2 + b.val ∨ e.val = d.val * (d.val - 1) / 2 + c.val) → Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t.val 0) e.val = true) ∧
(∀ t t' : Fin 27, t ≠ t' → ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
      ∀ e : Fin 15, (e.val = b.val * (b.val - 1) / 2 + a.val ∨ e.val = c.val * (c.val - 1) / 2 + a.val ∨
        e.val = d.val * (d.val - 1) / 2 + a.val ∨ e.val = c.val * (c.val - 1) / 2 + b.val ∨
        e.val = d.val * (d.val - 1) / 2 + b.val ∨ e.val = d.val * (d.val - 1) / 2 + c.val) → (Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t.val 0) e.val || Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t'.val 0) e.val) = true)) := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro t s ne
    exact ⟨0,1,2,corner t s,pairWitness t s ne⟩
