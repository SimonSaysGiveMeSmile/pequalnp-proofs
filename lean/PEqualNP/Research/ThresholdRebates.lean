import Mathlib

namespace PEqualNP.Research.ThresholdRebates

abbrev Ports (k : ℕ) := Finset (Fin k)

def Covers {k l r : ℕ} (E : Finset (Fin l × (Fin k ⊕ Fin r))) (X : Ports k)
    (A : Finset (Fin l)) (B : Finset (Fin r)) : Prop :=
  ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)

def Host {k : ℕ} (l r : ℕ) (g : Ports k → ℕ) : Prop :=
  ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
    ∀ X : Ports k,
      (∃ A B, Covers E X A B ∧ A.sum u + B.sum w + g X = c) ∧
      ∀ A B, Covers E X A B → c ≤ A.sum u + B.sum w + g X

/-- If each port alone strictly increases the rebate, each needs a left vertex
whose only port neighbor is that port. This holds for arbitrary rebates. -/
theorem leftBound {k l r : ℕ} {g : Ports k → ℕ}
    (gain : ∀ i : Fin k, g ∅ < g {i}) (host : Host l r g) : k ≤ l := by
  classical
  obtain ⟨E, u, w, c, h⟩ := host
  have mates : ∀ i : Fin k, ∃ a : Fin l, (a, Sum.inl i) ∈ E ∧
      ∀ j : Fin k, (a, Sum.inl j) ∈ E → j = i := by
    intro i
    obtain ⟨A, B, legal, paid⟩ := (h {i}).1
    have bad : ¬ Covers E ∅ A B := by
      intro hz
      have low := (h ∅).2 A B hz
      have strict := gain i
      omega
    have missed : ∃ e ∈ E, e.1 ∉ A ∧
        ¬ e.2.elim (fun j => j ∈ (∅ : Ports k)) (fun h => h ∈ B) := by
      by_contra noneMissed
      apply bad
      intro e he
      by_cases ha : e.1 ∈ A
      · exact Or.inl ha
      · right
        by_contra hb
        exact noneMissed ⟨e, he, ha, hb⟩
    obtain ⟨⟨a, b⟩, he, ha, hb⟩ := missed
    cases b with
    | inl j =>
      have ji : j = i := by simpa using (legal _ he).resolve_left ha
      subst j
      refine ⟨a, he, ?_⟩
      intro j hj
      simpa using (legal (a, Sum.inl j) hj).resolve_left ha
    | inr b => exact (hb ((legal _ he).resolve_left ha)).elim
  choose f edge onlyPort using mates
  have injective : Function.Injective f := by
    intro i j eq
    exact onlyPort j i (eq ▸ edge i)
  simpa using Fintype.card_le_of_injective f injective

def atom {k : ℕ} (T X : Ports k) : ℕ :=
  if T.card = 1 then (T ∩ X).card else (T ∩ X).card - 1

def rebate {k m : ℕ} (T : Fin m → Ports k) (B : ℕ) (X : Ports k) : ℕ :=
  ∑ j : Fin m, B ^ j.val * atom (T j) X

theorem rebateLeftBound {k m l r B : ℕ} (T : Fin m → Ports k)
    (singletons : ∀ i : Fin k, ∃ j, T j = {i}) (base : 0 < B)
    (host : Host l r (rebate T B)) : k ≤ l := by
  classical
  apply leftBound (g := rebate T B) _ host
  intro i
  obtain ⟨j, hj⟩ := singletons i
  have hz : rebate T B ∅ = 0 := by simp [rebate, atom]
  rw [hz]
  have pos : 0 < B ^ j.val * atom (T j) {i} := by
    simpa [hj, atom] using (pow_pos base j.val)
  exact pos.trans_le (Finset.single_le_sum (f := fun z : Fin m => B ^ z.val * atom (T z) {i})
    (fun z _ => Nat.zero_le _) (Finset.mem_univ j))

end PEqualNP.Research.ThresholdRebates
