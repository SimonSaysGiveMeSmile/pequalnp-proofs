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

/-- Each hidden right vertex charges once when any member of its support is
omitted on the left. All further members of that support earn a rebate. -/
def groupRebate {k r : ℕ} (T : Fin r → Ports k) (w : Fin r → ℕ)
    (single : Fin k → ℕ) (X : Ports k) : ℕ :=
  X.sum single + ∑ j : Fin r, w j * ((T j ∩ X).card - 1)

private theorem sumIncidences {k r : ℕ} (Z : Ports k)
    (T : Fin r → Ports k) (w : Fin r → ℕ) :
    (∑ i ∈ Z, ∑ j : Fin r, if i ∈ T j then w j else 0) =
      ∑ j : Fin r, w j * (T j ∩ Z).card := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm, Nat.mul_comm]

theorem groupHost {k r : ℕ} (T : Fin r → Ports k) (w : Fin r → ℕ)
    (single : Fin k → ℕ) : Host k r (groupRebate T w single) := by
  classical
  let E : Finset (Fin k × (Fin k ⊕ Fin r)) :=
    Finset.univ.filter fun e => e.2.elim (fun i => e.1 = i) (fun j => e.1 ∈ T j)
  let u : Fin k → ℕ := fun i => single i + ∑ j : Fin r, if i ∈ T j then w j else 0
  let hidden : Ports k → Finset (Fin r) := fun X =>
    Finset.univ.filter fun j => 0 < (T j ∩ X).card
  have split (X : Ports k) :
      X.sum u = groupRebate T w single X + (hidden X).sum w := by
    change (∑ i ∈ X, single i + ∑ j : Fin r, if i ∈ T j then w j else 0) = _
    rw [Finset.sum_add_distrib, sumIncidences X T w]
    change _ = (X.sum single + _) +
      ((Finset.univ : Finset (Fin r)).filter (fun j => 0 < (T j ∩ X).card)).sum w
    rw [Finset.sum_filter, Nat.add_assoc, ← Finset.sum_add_distrib]
    apply congrArg (X.sum single + ·)
    apply Finset.sum_congr rfl
    intro j _
    cases hn : (T j ∩ X).card <;> simp [Nat.mul_succ]
  have mono {Z X : Ports k} (h : Z ⊆ X) :
      groupRebate T w single Z ≤ groupRebate T w single X := by
    apply Nat.add_le_add
    · exact Finset.sum_le_sum_of_subset_of_nonneg h (by intros; omega)
    · apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Finset.card_le_card (Finset.inter_subset_inter_left h)) 1)
  have full (X : Ports k) :
      (Finset.univ \ X).sum u + X.sum u = ∑ i, u i :=
    Finset.sum_sdiff (Finset.subset_univ X)
  refine ⟨E, u, w, ∑ i, u i, ?_⟩
  intro X
  constructor
  · refine ⟨Finset.univ \ X, hidden X, ?_, ?_⟩
    · rintro ⟨i, p | j⟩ he
      · have e : i = p := by simpa [E] using he
        subst p
        by_cases hi : i ∈ X <;> simp [hi]
      · have hiT : i ∈ T j := by simpa [E] using he
        by_cases hi : i ∈ X
        · right
          have pos := Finset.card_pos.mpr
            (show (T j ∩ X).Nonempty from ⟨i, Finset.mem_inter.mpr ⟨hiT, hi⟩⟩)
          simpa [hidden] using pos
        · left; simpa using hi
    · have h := full X
      have e := split X
      omega
  · intro A B legal
    let Z : Ports k := Finset.univ \ A
    have zx : Z ⊆ X := by
      intro i hi
      have ha := (Finset.mem_sdiff.mp hi).2
      have ed : (i, Sum.inl i) ∈ E := by simp [E]
      exact (legal _ ed).resolve_left ha
    have hb : hidden Z ⊆ B := by
      intro j hj
      have hp : 0 < (T j ∩ Z).card := (Finset.mem_filter.mp hj).2
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
      obtain ⟨ht, hz⟩ := Finset.mem_inter.mp hi
      have ed : (i, Sum.inr j) ∈ E := by simpa [E] using ht
      exact (legal _ ed).resolve_left (Finset.mem_sdiff.mp hz).2
    have hb' : (hidden Z).sum w ≤ B.sum w :=
      Finset.sum_le_sum_of_subset_of_nonneg hb (by intros; omega)
    have hz : Z.sum u + A.sum u = ∑ i, u i := full A
    have e := split Z
    have z := mono zx
    omega

/-- The hypotheses on the listed supports identify exactly (k) singleton
supports. The remaining supports are precisely the hidden right vertices. -/
theorem rebateHost {k m : ℕ} (T : Fin m → Ports k) (injective : Function.Injective T)
    (singletons : ∀ i : Fin k, ∃ j, T j = {i}) (B : ℕ) :
    Host k (m-k) (rebate T B) := by
  classical
  choose f hf using singletons
  have fi : Function.Injective f := by
    intro i j h
    have e := congrArg T h
    simpa [hf] using e
  let singles : Finset (Fin m) := Finset.univ.image f
  let hidden : Finset (Fin m) := Finset.univ \ singles
  have scard : singles.card = k := by
    simp [singles, Finset.card_image_of_injective _ fi]
  have hcard : hidden.card = m-k := by
    rw [show hidden = Finset.univ \ singles from rfl, Finset.card_sdiff_of_subset
      (Finset.subset_univ _), scard]
    simp
  let e : (↑hidden : Type) ≃ Fin (m-k) := hidden.equivFinOfCardEq hcard
  let family : Fin (m-k) → Ports k := fun j => T (e.symm j).val
  let price : Fin (m-k) → ℕ := fun j => B ^ (e.symm j).val.val
  let sprice : Fin k → ℕ := fun i => B ^ (f i).val
  have large {j : Fin m} (hj : j ∈ hidden) : (T j).card ≠ 1 := by
    intro one
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp one
    have ident : f i = j := injective ((hf i).trans hi.symm)
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ident⟩)
  suffices agree : rebate T B = groupRebate family price sprice by
    rw [agree]
    exact groupHost family price sprice
  funext X
  let term : Fin m → ℕ := fun j => B ^ j.val * atom (T j) X
  have hsingle : singles.sum term = X.sum sprice := by
    change (Finset.univ.image f).sum term = _
    rw [Finset.sum_image (fun i _ j _ hij => fi hij)]
    calc
      (∑ i : Fin k, term (f i)) = ∑ i : Fin k, if i ∈ X then sprice i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ X
        · simp [term, hf, atom, sprice, hi, Finset.singleton_inter_of_mem hi]
        · simp [term, hf, atom, sprice, hi, Finset.singleton_inter_of_notMem hi]
      _ = X.sum sprice := by rw [← Finset.sum_filter]; simp
  have hh : hidden.sum term = ∑ j : Fin (m-k), price j * ((family j ∩ X).card-1) := by
    calc
      hidden.sum term = ∑ j : (↑hidden : Type), term j.val :=
        Finset.sum_subtype hidden (fun _ => Iff.rfl) term
      _ = ∑ j : (↑hidden : Type), price (e j) * ((family (e j) ∩ X).card-1) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [term, family, price, atom, large j.property]
      _ = ∑ j : Fin (m-k), price j * ((family j ∩ X).card-1) :=
        e.sum_comp (fun j => price j * ((family j ∩ X).card-1))
  have split : hidden.sum term + singles.sum term = ∑ j, term j :=
    Finset.sum_sdiff (Finset.subset_univ singles)
  change (∑ j, term j) = X.sum sprice + _
  rw [← split, hsingle, hh, Nat.add_comm]

end PEqualNP.Research.ThresholdRebates
