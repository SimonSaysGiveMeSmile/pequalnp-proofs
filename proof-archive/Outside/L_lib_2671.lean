import PEqualNP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_2671_aux

abbrev Ports (k : ℕ) := Finset (Fin k)

def Covers {k l r : ℕ} (E : Finset (Fin l × (Fin k ⊕ Fin r))) (X : Ports k)
    (A : Finset (Fin l)) (B : Finset (Fin r)) : Prop :=
  ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)

def Host {k : ℕ} (l r : ℕ) (g : Ports k → ℕ) : Prop :=
  ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
    ∀ X : Ports k,
      (∃ A B, Covers E X A B ∧ A.sum u + B.sum w + g X = c) ∧
      ∀ A B, Covers E X A B → c ≤ A.sum u + B.sum w + g X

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

set_option maxHeartbeats 1500000 in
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

set_option maxHeartbeats 1500000 in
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
  let e : (↑hidden : Type) ≃ Fin (m-k) := Finset.equivFinOfCardEq hcard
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

private theorem atomProbeOne {k : ℕ} (U : Ports k) (i : Fin k) :
    atom U {i} = if U = {i} then 1 else 0 := by
  classical
  by_cases h : U.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    by_cases e : a = i
    · subst a; simp [atom]
    · have absent : a ∉ ({i} : Ports k) := by simpa using e
      simp [atom, e, Finset.singleton_inter_of_notMem absent]
  · have c : (U ∩ {i}).card ≤ 1 := by
      have hsub : U ∩ ({i} : Ports k) ⊆ {i} := Finset.inter_subset_right
      simpa using Finset.card_le_card hsub
    have ne : U ≠ {i} := by rintro rfl; simp at h
    simp [atom, h, ne, Nat.sub_eq_zero_of_le c]

private theorem cardInterInsert {k : ℕ} (U X : Ports k) (a : Fin k) (ha : a ∉ X) :
    (U ∩ insert a X).card = (U ∩ X).card + if a ∈ U then 1 else 0 := by
  classical
  by_cases u : a ∈ U
  · have e : U ∩ insert a X = insert a (U ∩ X) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      aesop
    rw [e, Finset.card_insert_of_notMem (by simp [ha]), if_pos u]
  · have e : U ∩ insert a X = U ∩ X := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      aesop
    simp [e, u]

set_option maxHeartbeats 1500000 in
theorem atomMixed {k : ℕ} (U X : Ports k) (a b : Fin k)
    (ab : a ≠ b) (ha : a ∉ X) (hb : b ∉ X) :
    (atom U (insert a (insert b X)) : ℤ) - atom U (insert a X) - atom U (insert b X) + atom U X =
      (if a ∈ U ∧ b ∈ U ∧ Disjoint U X then 1 else 0) := by
  classical
  have bad : U.card = 1 → a ∈ U → b ∈ U → False := by
    intro hc
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.mem_singleton]
    exact fun e f => ab (e.trans f.symm)
  have dis : Disjoint U X ↔ (U ∩ X).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.card_eq_zero]
  have ha' : a ∉ insert b X := by simp [ab, ha]
  unfold atom
  simp only [cardInterInsert U (insert b X) a ha', cardInterInsert U X b hb,
    cardInterInsert U X a ha]
  by_cases c : U.card = 1 <;> by_cases u : a ∈ U <;> by_cases v : b ∈ U <;>
    by_cases z : (U ∩ X).card = 0 <;> simp [c, u, v, dis, z] at * <;> omega

set_option maxHeartbeats 1500000 in
theorem probeSeparates {k m : ℕ} (T : Fin m → Ports k) (inj : Function.Injective T)
    (ne : ∀ j, (T j).Nonempty) (v : Fin m → ℤ)
    (zero : ∀ X : Ports k, (∑ j : Fin m, (atom (T j) X : ℤ) * v j) = 0) :
    ∀ j, v j = 0 := by
  classical
  by_contra! someNonzero
  let nz := Finset.univ.filter (fun j : Fin m => v j ≠ 0)
  have existsNz : nz.Nonempty := by
    obtain ⟨j, hj⟩ := someNonzero
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j, hj, minimal⟩ := Finset.exists_min_image nz (fun j => (T j).card) existsNz
  have valne : v j ≠ 0 := (Finset.mem_filter.mp hj).2
  by_cases singleton : (T j).card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp singleton
    have own : (atom (T j) {i} : ℤ) * v j = v j := by simp [atomProbeOne, hi]
    have isolated : (∑ q : Fin m, (atom (T q) {i} : ℤ) * v q) =
        (atom (T j) {i} : ℤ) * v j := by
      apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      intro q _ qj
      have nq : T q ≠ {i} := fun h => qj (inj (h.trans hi.symm))
      simp [atomProbeOne, nq]
    exact valne (own.symm.trans (isolated.symm.trans (zero {i})))
  · have gt : 1 < (T j).card := by
      have := Finset.card_pos.mpr (ne j)
      omega
    obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp gt
    let X : Ports k := Finset.univ \ T j
    have ax : a ∉ X := by simp [X, ha]
    have bx : b ∉ X := by simp [X, hb]
    let signal : Fin m → ℤ := fun q =>
      if a ∈ T q ∧ b ∈ T q ∧ Disjoint (T q) X then 1 else 0
    have mixed : (∑ q : Fin m, signal q * v q) = 0 := by
      calc
        _ = ∑ q : Fin m,
            ((atom (T q) (insert a (insert b X)) : ℤ) * v q -
              atom (T q) (insert a X) * v q - atom (T q) (insert b X) * v q +
              atom (T q) X * v q) := by
          apply Finset.sum_congr rfl
          intro q _
          change (if a ∈ T q ∧ b ∈ T q ∧ Disjoint (T q) X then (1 : ℤ) else 0) * _ = _
          rw [← atomMixed (T q) X a b ab ax bx]
          ring
        _ = 0 := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, zero]; ring
    have disj : Disjoint (T j) X := by
      apply Finset.disjoint_left.mpr
      intro z hz hx
      exact (Finset.mem_sdiff.mp hx).2 hz
    have own : signal j * v j = v j := by simp [signal, ha, hb, disj]
    have isolate : (∑ q : Fin m, signal q * v q) = signal j * v j := by
      apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      intro q _ diff
      by_cases hq : v q = 0
      · simp [hq]
      by_cases hd : Disjoint (T q) X
      · have sub : T q ⊆ T j := by
          intro p hp
          by_contra h
          exact Finset.disjoint_left.mp hd hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        have cm := minimal q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
        exact (diff (inj (Finset.eq_of_subset_of_card_le sub cm))).elim
      · simp [signal, hd]
    exact valne (own.symm.trans (isolate.symm.trans mixed))

theorem radixZero {B : ℤ} (positive : 0 < B) (m : ℕ) (d : Fin m → ℤ)
    (small : ∀ i, |d i| < B) (vanish : (∑ i, B ^ i.val * d i) = 0) :
    ∀ i, d i = 0 := by
  induction m with
  | zero => exact Fin.elim0
  | succ n ih =>
    let rest : ℤ := ∑ i : Fin n, B ^ i.val * d i.succ
    have split : d 0 + B * rest = 0 := by
      rw [Fin.sum_univ_succ] at vanish
      simpa [rest, Fin.val_succ, pow_succ, Finset.mul_sum, mul_left_comm,
        mul_assoc, mul_comm] using vanish
    have divides : B ∣ d 0 := ⟨-rest, by linarith⟩
    have first := Int.eq_zero_of_abs_lt_dvd divides (small 0)
    have tail : rest = 0 := by
      rw [first, zero_add] at split
      exact (mul_eq_zero.mp split).resolve_left positive.ne'
    intro i
    exact Fin.cases first (ih (fun t => d t.succ) (fun t => small t.succ) tail) i

set_option maxHeartbeats 1500000 in
theorem columnsOrCofactor {α : Type} [Fintype α] (n : ℕ) (U : α → Fin (n+1) → ℤ) :
    (∃ f : Fin (n+1) → α,
      (Matrix.of (fun i j : Fin (n+1) => U (f j) i)).det ≠ 0) ∨
    (∃ v : Fin (n+1) → ℤ, (∃ i, v i ≠ 0) ∧
      (∀ a, (∑ i, v i * U a i) = 0) ∧
      ((∀ a i, |U a i| ≤ 1) → ∀ i, |v i| ≤ (n.factorial : ℤ))) := by
  classical
  let I := Fin (n+1)
  let M (c : I → α ⊕ I) : Matrix I I ℤ :=
    Matrix.of fun i j => (c j).elim (fun a => U a i) (fun b => if i = b then 1 else 0)
  let good := Finset.univ.filter (fun c : I → α ⊕ I => (M c).det ≠ 0)
  let orig (c : I → α ⊕ I) := Finset.univ.filter (fun j => ∃ a, c j = Sum.inl a)
  have idMat : M (fun j => Sum.inr j) = 1 := by
    ext i j
    simp [M, Matrix.one_apply]
  have nonempty : good.Nonempty := by
    refine ⟨fun j => Sum.inr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [idMat, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨c, hc, maximal⟩ := Finset.exists_max_image good (fun d => (orig d).card) nonempty
  have detC : (M c).det ≠ 0 := (Finset.mem_filter.mp hc).2
  by_cases all : ∀ j, ∃ a, c j = Sum.inl a
  · choose f hf using all
    left
    refine ⟨f, ?_⟩
    have mc : M c = Matrix.of (fun i j : I => U (f j) i) := by
      ext i j
      simp [M, hf j]
    rwa [← mc]
  · right
    push_neg at all
    obtain ⟨t, ht⟩ := all
    have unused : t ∉ orig c := by simpa [orig] using ht
    let v (i : I) : ℤ :=
      (-1) ^ (i.val+t.val) * ((M c).submatrix i.succAbove t.succAbove).det
    have expansion : (M c).det = ∑ i, v i * M c i t := by
      rw [Matrix.det_succ_column (M c) t]
      apply Finset.sum_congr rfl
      intro i _
      simp only [v]
      ring
    have nz : ∃ i, v i ≠ 0 := by
      by_contra! hv
      exact detC (by simpa [hv] using expansion)
    refine ⟨v, nz, ?_, ?_⟩
    · intro a
      let d := Function.update c t (Sum.inl a)
      have increase : orig d = insert t (orig c) := by
        ext j
        by_cases h : j = t
        · subst j; simp [d, orig]
        · simp [d, orig, Function.update_of_ne h, h]
      have singular : (M d).det = 0 := by
        by_contra hd
        have cap := maximal d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
        rw [increase, Finset.card_insert_of_notMem unused] at cap
        omega
      have expansion' := Matrix.det_succ_column (M d) t
      rw [singular] at expansion'
      rw [expansion']
      apply Finset.sum_congr rfl
      intro i _
      have minor : (M d).submatrix i.succAbove t.succAbove =
          (M c).submatrix i.succAbove t.succAbove := by
        ext p q
        simp [M, d, Matrix.submatrix_apply, Function.update_of_ne (Fin.succAbove_ne t q)]
      simp only [minor, v]
      have entry : M d i t = U a i := by simp [M, d]
      rw [entry]
      ring
    · intro bounded i
      have bound (p q : Fin n) : |((M c).submatrix i.succAbove t.succAbove) p q| ≤ 1 := by
        change |(c (t.succAbove q)).elim _ _| ≤ 1
        cases e : c (t.succAbove q) with
        | inl a => exact bounded a _
        | inr b =>
          change |(if i.succAbove p = b then (1 : ℤ) else 0)| ≤ 1
          split <;> norm_num
      have detB := Matrix.det_le (A := (M c).submatrix i.succAbove t.succAbove)
        (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (x := (1 : ℤ)) bound
      simpa [v, abs_mul, abs_pow, nsmul_eq_mul] using detB

private def flag {α : Type} [DecidableEq α] (S : Finset α) (i : α) : ℤ :=
  if i ∈ S then 1 else 0

private theorem flagSum {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (w : α → ℕ) :
    (∑ i, flag S i * (w i : ℤ)) = (S.sum w : ℤ) := by
  classical
  simp only [flag, ite_mul, one_mul, zero_mul, Nat.cast_sum]
  rw [← Finset.sum_filter]
  simp

theorem hostFeatures {k l r : ℕ} {g : Ports k → ℕ} (zero : g ∅ = 0)
    (h : Host l r g) {s : ℕ} (Q : Fin s → Ports k) :
    ∃ (Z : (Fin l ⊕ Fin r) → Fin s → ℤ) (w : (Fin l ⊕ Fin r) → ℤ),
      (∀ a i, |Z a i| ≤ 1) ∧ ∀ i, (g (Q i) : ℤ) = ∑ a, Z a i * w a := by
  classical
  obtain ⟨E, u, w, c, h⟩ := h
  choose A H legal paid using (fun X => (h X).1)
  let selected (X : Ports k) : (Fin l ⊕ Fin r) → ℤ := Sum.elim (flag (A X)) (flag (H X))
  let price : (Fin l ⊕ Fin r) → ℤ := Sum.elim (fun a => (u a : ℤ)) (fun b => (w b : ℤ))
  have cost (X : Ports k) : (∑ a, selected X a * price a) + (g X : ℤ) = c := by
    have hx : (((A X).sum u : ℕ) : ℤ) + (((H X).sum w : ℕ) : ℤ) + (g X : ℤ) = c := by
      exact_mod_cast paid X
    simpa [selected, price, Fintype.sum_sum_type, flagSum] using hx
  refine ⟨fun a i => selected ∅ a - selected (Q i) a, price, ?_, ?_⟩
  · intro a i
    cases a with
    | inl a =>
      change |flag (A ∅) a - flag (A (Q i)) a| ≤ 1
      by_cases h0 : a ∈ A ∅ <;> by_cases hi : a ∈ A (Q i) <;> norm_num [flag, h0, hi]
    | inr b =>
      change |flag (H ∅) b - flag (H (Q i)) b| ≤ 1
      by_cases h0 : b ∈ H ∅ <;> by_cases hi : b ∈ H (Q i) <;> norm_num [flag, h0, hi]
  · intro i
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h0 := cost ∅
    rw [zero, Nat.cast_zero, add_zero] at h0
    linarith [cost (Q i)]

private theorem atomBound {k : ℕ} (U X : Ports k) : atom U X ≤ k := by
  have hc : (U ∩ X).card ≤ k := by
    simpa using Finset.card_le_card (Finset.subset_univ (U ∩ X))
  unfold atom
  split <;> omega

set_option maxHeartbeats 1500000 in
theorem rebateTotalBound {k m l r B : ℕ} (T : Fin m → Ports k)
    (inj : Function.Injective T) (ne : ∀ j, (T j).Nonempty)
    (base : k * m.factorial < B) (h : Host l r (rebate T B)) : m ≤ l+r := by
  classical
  cases m with
  | zero => exact Nat.zero_le _
  | succ n =>
    by_contra tooFew
    let P (X : Ports k) (j : Fin (n+1)) : ℤ := atom (T j) X
    obtain ⟨Q, nonsingular⟩ : ∃ Q : Fin (n+1) → Ports k,
        (Matrix.of (fun i j : Fin (n+1) => P (Q j) i)).det ≠ 0 := by
      rcases columnsOrCofactor n P with ok | ⟨v, ⟨i, hi⟩, ann, _⟩
      · exact ok
      · exfalso
        apply hi
        apply probeSeparates T inj ne v _ i
        intro X
        simpa [P, mul_comm] using ann X
    have rz : rebate T B ∅ = 0 := by simp [rebate, atom]
    obtain ⟨Z, w, bounded, value⟩ := hostFeatures rz h Q
    have impossible : ¬ ∃ f : Fin (n+1) → (Fin l ⊕ Fin r),
        (Matrix.of (fun i j : Fin (n+1) => Z (f j) i)).det ≠ 0 := by
      rintro ⟨f, detF⟩
      have fi : Function.Injective f := by
        intro a b eq
        by_contra ab
        apply detF
        apply Matrix.det_zero_of_column_eq ab
        intro i
        simp [eq]
      have count := Fintype.card_le_of_injective f fi
      exact tooFew (by simpa [Fintype.card_sum] using count)
    obtain ⟨v, ⟨t, ht⟩, ann, small⟩ := (columnsOrCofactor n Z).resolve_left impossible
    have boundV := small bounded
    have valueZero : (∑ i, v i * (rebate T B (Q i) : ℤ)) = 0 := by
      calc
        _ = ∑ i, ∑ a, (v i * Z a i) * w a := by
          apply Finset.sum_congr rfl
          intro i _
          rw [value i, Finset.mul_sum]
          simp only [mul_assoc]
        _ = ∑ a, (∑ i, v i * Z a i) * w a := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
        _ = 0 := by simp [ann]
    let digit (j : Fin (n+1)) : ℤ := ∑ i, P (Q i) j * v i
    have weighted : (∑ j, (B : ℤ) ^ j.val * digit j) = 0 := by
      calc
        _ = ∑ j, ∑ i, (B : ℤ) ^ j.val * (P (Q i) j * v i) := by
          simp only [digit, Finset.mul_sum]
        _ = ∑ i, v i * (rebate T B (Q i) : ℤ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          simp only [rebate, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [P]
          ring
        _ = 0 := valueZero
    have digitSmall (j : Fin (n+1)) : |digit j| < (B : ℤ) := by
      calc
        _ ≤ ∑ i, |P (Q i) j * v i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n+1), (k : ℤ) * (n.factorial : ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          have hp : 0 ≤ P (Q i) j := by dsimp [P]; positivity
          have up : P (Q i) j ≤ (k : ℤ) := by
            change (atom (T j) (Q i) : ℤ) ≤ (k : ℤ)
            exact_mod_cast atomBound (T j) (Q i)
          rw [abs_mul, abs_of_nonneg hp]
          exact mul_le_mul up (boundV i) (abs_nonneg _) (by positivity)
        _ = ((k * (n+1).factorial : ℕ) : ℤ) := by
          simp [Nat.factorial_succ, nsmul_eq_mul] <;> ring
        _ < B := by exact_mod_cast base
    have bp : 0 < B := lt_of_le_of_lt (Nat.zero_le _) base
    have zeros := radixZero (by exact_mod_cast bp : 0 < (B : ℤ))
      (n+1) digit digitSmall weighted
    let D := Matrix.of (fun i j : Fin (n+1) => P (Q j) i)
    have kernel : D.mulVec v = 0 := by
      funext i
      exact zeros i
    have all := Matrix.eq_zero_of_mulVec_eq_zero nonsingular kernel
    exact ht (congrFun all t)

theorem optimalHost {k m : ℕ} (T : Fin m → Ports k) (inj : Function.Injective T)
    (ne : ∀ j, (T j).Nonempty) (singles : ∀ i : Fin k, ∃ j, T j = {i})
    (B : ℕ) (base : k * m.factorial < B) :
    Host k (m-k) (rebate T B) ∧ ∀ l r, Host l r (rebate T B) → k ≤ l ∧ m ≤ l+r := by
  refine ⟨rebateHost T inj singles B, ?_⟩
  intro l r h
  exact ⟨rebateLeftBound T singles (lt_of_le_of_lt (Nat.zero_le _) base) h,
    rebateTotalBound T inj ne base h⟩

end PEqualNP.Outside.L_lib_2671_aux

open PEqualNP.Outside.L_lib_2671_aux in
theorem PEqualNP.Outside.L_lib_2671 : (
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : ℕ,
  let S := Finset (Fin k)
  let host := fun (l r : ℕ) (g : S → ℕ) =>
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : S,
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
        (∃ A B, legal A B ∧ cost A B + g X = c) ∧
          ∀ A B, legal A B → c ≤ cost A B + g X
  ∀ (m : ℕ) (T : Fin m → S), Function.Injective T →
    (∀ j, (T j).Nonempty) → (∀ i : Fin k, ∃ j, T j = {i}) →
    let atom := fun (j : Fin m) (X : S) =>
      if (T j).card = 1 then ((T j) ∩ X).card else ((T j) ∩ X).card - 1
    ∀ B : ℕ, k * Nat.factorial m < B →
      let g := fun X : S => ∑ j : Fin m, B ^ j.val * atom j X
      host k (m-k) g ∧ ∀ l r : ℕ, host l r g → k ≤ l ∧ m ≤ l+r
) := by
  classical
  refine fun k m T inj ne singles B base => ?_
  first
  | exact optimalHost T inj ne singles B base
  | convert (optimalHost T inj ne singles B base) using 2 <;>
      congr! <;> first | rfl | exact Subsingleton.elim _ _
