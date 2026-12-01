import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115848
abbrev E (v : ℕ) := Fin (v * (v - 1) / 2)
abbrev Config (v : ℕ) := E v → Bool

def support {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => x i = true
def point {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ s)

theorem cnt {n : ℕ} (x : Fin n → Bool) : (List.ofFn x).count true = (support x).card :=
  List.count_ofFn x true

@[simp] theorem suppPoint {n : ℕ} (s : Finset (Fin n)) : support (point s) = s := by
  ext i
  simp [point, support]

theorem nextLayer (b : ℕ) : (b+1).choose 2 = b.choose 2 + b := by
  rw [Nat.choose_succ_succ b 1, Nat.choose_one_right, Nat.add_comm]

theorem edgeSpan {a b v : ℕ} (hab : a < b) (hbv : b < v) :
    b.choose 2 + a < v.choose 2 := by
  have h := Nat.choose_le_choose 2 (show b + 1 ≤ v by omega)
  rw [nextLayer] at h
  omega

def edge {v : ℕ} (a b : Fin v) (h : a < b) : E v :=
  ⟨b.val.choose 2 + a.val, by rw [← Nat.choose_two_right]; exact edgeSpan h b.isLt⟩

theorem edgeInj {v : ℕ} {a b c d : Fin v} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have eqv : b.val.choose 2 + a.val = d.val.choose 2 + c.val := congrArg Fin.val h
  have hbd : b.val = d.val := by
    rcases lt_trichotomy b.val d.val with lt | e | gt
    · have := edgeSpan (a := a.val) (b := b.val) (v := d.val) hab lt
      omega
    · exact e
    · have := edgeSpan (a := c.val) (b := d.val) (v := b.val) hcd gt
      omega
  rw [hbd] at eqv
  exact ⟨Fin.ext (by omega), Fin.ext hbd⟩

def Shape {v : ℕ} (s : Finset (E v)) : Prop :=
  ∃ (i j k : Fin v) (h : i < j) (g : j < k), s = {edge i j h, edge i k (lt_trans h g), edge j k g}

def lit {n : ℕ} (i : Fin n) : Finset (Fin n → Bool) := Finset.univ.filter fun x => x i = true
def threshold {n : ℕ} (j : Fin n) : Finset (Fin n → Bool) := Finset.univ.filter fun x => j.val + 1 ≤ (List.ofFn x).count true
def Gen {n : ℕ} (y : Fin n → Bool) (S : Finset (Fin n → Bool)) : Prop :=
  (∃ i, y i = true ∧ S = lit i) ∨ (∃ j, j.val + 1 ≤ (List.ofFn y).count true ∧ S = threshold j)

def Slice (v : ℕ) (A : Finset (Config v)) : Prop :=
  ∀ x : Fin (v * (v - 1) / 2) → Bool, x ∈ A ↔
    (3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧
        ∃ i j k : Fin v, i < j ∧ j < k ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = j.val * (j.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + j.val → x e = true)))

theorem shapeOf {v : ℕ} {A : Finset (Config v)} (hp : Slice v A) {y : Config v}
    (hy : y ∈ A) (w : (List.ofFn y).count true = 3) : Shape (support y) := by
  have mem := (hp y).mp hy
  rcases mem with big | ⟨_, i, j, k, hij, hjk, h₁, h₂, h₃⟩
  · omega
  let a := edge i j hij
  let b := edge i k (lt_trans hij hjk)
  let c := edge j k hjk
  have ha : y a = true := h₁ a (by simp [a, edge, Nat.choose_two_right])
  have hb : y b = true := h₂ b (by simp [b, edge, Nat.choose_two_right])
  have hc : y c = true := h₃ c (by simp [c, edge, Nat.choose_two_right])
  have hab : a ≠ b := fun e => (ne_of_lt hjk) (edgeInj e).2
  have hac : a ≠ c := fun e => (ne_of_lt hij) (edgeInj e).1
  have hbc : b ≠ c := fun e => (ne_of_lt hij) (edgeInj e).1
  have sc : ({a,b,c} : Finset (E v)).card = 3 := by simp [hab,hac,hbc]
  have sub : ({a,b,c} : Finset (E v)) ⊆ support y := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [support, ha, hb, hc]
  refine ⟨i,j,k,hij,hjk,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  rw [← cnt, w, sc]

set_option maxHeartbeats 1200000 in
theorem twoEdges {v : ℕ} {s t : Finset (E v)} (hs : Shape s) (ht : Shape t)
    {a b : E v} (hne : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) (hc : a ∈ t) (hd : b ∈ t) : s = t := by
  obtain ⟨i,j,k,hij,hjk,rfl⟩ := hs
  obtain ⟨p,q,r,hpq,hqr,rfl⟩ := ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  have triples : i = p ∧ j = q ∧ k = r := by
    rcases ha with h₁ | h₁ | h₁ <;> rcases hb with h₂ | h₂ | h₂ <;>
      rcases hc with h₃ | h₃ | h₃ <;> rcases hd with h₄ | h₄ | h₄ <;>
      obtain ⟨e₁,e₂⟩ := edgeInj (h₁.symm.trans h₃) <;>
      obtain ⟨e₃,e₄⟩ := edgeInj (h₂.symm.trans h₄) <;>
      first | exact ⟨by omega, by omega, by omega⟩ | grind
  obtain ⟨rfl,rfl,rfl⟩ := triples
  rfl

theorem extendTwo {v : ℕ} {A : Finset (Config v)} (hp : Slice v A) (hn : 4 ≤ v * (v-1)/2)
    (p : Finset (E v)) (hc : p.card ≤ 2) :
    ∃ w : Config v, p ⊆ support w ∧ (List.ofFn w).count true = 3 ∧ w ∉ A := by
  have hu : (Finset.univ : Finset (E v)).card = v*(v-1)/2 := by simp [E]
  obtain ⟨s, hps, _, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ p) hc (show 2 ≤ (Finset.univ : Finset (E v)).card by omega)
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (show s.card < (Finset.univ : Finset (E v)).card by omega)
  have hsx : (insert x s).card = 3 := by simp [hx, hs]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (insert x s).card < (Finset.univ : Finset (E v)).card by omega)
  have hys : y ∉ s := fun h => hy (Finset.mem_insert_of_mem h)
  have hsy : (insert y s).card = 3 := by simp [hys, hs]
  have hcx : (List.ofFn (point (insert x s))).count true = 3 := by rw [cnt,suppPoint,hsx]
  have hcy : (List.ofFn (point (insert y s))).count true = 3 := by rw [cnt,suppPoint,hsy]
  by_cases mx : point (insert x s) ∈ A
  · refine ⟨point (insert y s), by simpa only [suppPoint] using hps.trans (Finset.subset_insert y s), hcy, ?_⟩
    intro my
    have su := shapeOf hp mx hcx
    have sv := shapeOf hp my hcy
    rw [suppPoint] at su sv
    obtain ⟨a,b,hab,habset⟩ := Finset.card_eq_two.mp hs
    have ha : a ∈ s := by simp [habset]
    have hb : b ∈ s := by simp [habset]
    have eqs := twoEdges su sv hab (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    have yy : y ∈ insert y s := Finset.mem_insert_self y s
    rw [← eqs] at yy
    exact hy yy
  · exact ⟨point (insert x s), by simpa only [suppPoint] using hps.trans (Finset.subset_insert x s), hcx, mx⟩

theorem request {n : ℕ} {y : Fin n → Bool} {S : Finset (Fin n → Bool)}
    (weight : (List.ofFn y).count true = 3) (g : Gen y S) :
    ∃ p : Finset (Fin n), p.card ≤ 1 ∧
      (∀ w, p ⊆ support w → (List.ofFn w).count true = 3 → w ∈ S) ∧
      (p.Nonempty → ∃ a, p = {a} ∧ S = lit a) := by
  rcases g with ⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩
  · refine ⟨{i}, by simp, ?_, fun _ => ⟨i,rfl,rfl⟩⟩
    intro w hw _
    have hi := hw (Finset.mem_singleton_self i)
    simpa [support,lit] using hi
  · refine ⟨∅, by simp, ?_, by simp⟩
    intro w _ h
    simp only [threshold, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

end PEqualNP.Outside.L_meta_115848

open PEqualNP.Outside.L_meta_115848 in
theorem PEqualNP.Outside.L_meta_115848 : (∀ v : ℕ, ∀ A : Finset (Fin (v * (v - 1) / 2) → Bool),
  (∀ x : Fin (v * (v - 1) / 2) → Bool, x ∈ A ↔
    (3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧
        ∃ i j k : Fin v, i < j ∧ j < k ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = j.val * (j.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + j.val → x e = true)))) →
  ∀ y₁ ∈ A, ∀ y₂ ∈ A, (List.ofFn y₁).count true = 3 → (List.ofFn y₂).count true = 3 → y₁ ≠ y₂ →
    ∀ S₁ S₂ G : Finset (Fin (v * (v - 1) / 2) → Bool),
      ((∃ i : Fin (v * (v - 1) / 2), y₁ i = true ∧ S₁ = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y₁).count true ∧
         S₁ = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) →
      ((∃ i : Fin (v * (v - 1) / 2), y₂ i = true ∧ S₂ = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y₂).count true ∧
         S₂ = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) →
      (((∃ i : Fin (v * (v - 1) / 2), y₁ i = true ∧ G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y₁).count true ∧
         G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) ∨
       ((∃ i : Fin (v * (v - 1) / 2), y₂ i = true ∧ G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y₂).count true ∧
         G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true))) →
      ¬ (∃ a b c : Fin (v * (v - 1) / 2), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          S₁ = (Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x a = true) ∧
          S₂ = (Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x b = true) ∧
          G = (Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x c = true) ∧
          ∃ z ∈ A, (List.ofFn z).count true = 3 ∧ z a = true ∧ z b = true ∧ z c = true) →
      ((S₁ \ A) ∩ (S₂ \ A) ∩ (G \ A)).Nonempty) := by
  classical
  intro v A hyp y₁ _ y₂ _ h₁ h₂ diff S₁ S₂ G g₁ g₂ g excluded
  have slice : Slice v A := hyp
  have en : 4 ≤ v*(v-1)/2 := by
    by_contra! hn
    have nu : (Finset.univ : Finset (E v)).card = v*(v-1)/2 := by simp [E]
    have all₁ := Finset.eq_of_subset_of_card_le (Finset.subset_univ (support y₁)) (show (Finset.univ : Finset (E v)).card ≤ (support y₁).card by rw [← cnt, h₁]; omega)
    have all₂ := Finset.eq_of_subset_of_card_le (Finset.subset_univ (support y₂)) (show (Finset.univ : Finset (E v)).card ≤ (support y₂).card by rw [← cnt, h₂]; omega)
    apply diff
    funext i
    have m₁ : i ∈ support y₁ := by rw [all₁]; exact Finset.mem_univ i
    have m₂ : i ∈ support y₂ := by rw [all₂]; exact Finset.mem_univ i
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and] at m₁ m₂
    exact m₁.trans m₂.symm
  obtain ⟨p, pc, pS, infoP⟩ := request h₁ (show Gen y₁ S₁ from g₁)
  obtain ⟨q, qc, qS, infoQ⟩ := request h₂ (show Gen y₂ S₂ from g₂)
  obtain ⟨source, wg, gg⟩ : ∃ z : Config v, (List.ofFn z).count true = 3 ∧ Gen z G := by
    rcases g with a | b
    · exact ⟨y₁,h₁,a⟩
    · exact ⟨y₂,h₂,b⟩
  obtain ⟨r, rc, rS, infoR⟩ := request wg gg
  have finish : ∀ w : Config v, (p ∪ q ∪ r) ⊆ support w →
      (List.ofFn w).count true = 3 → w ∉ A → ((S₁ \ A) ∩ (S₂ \ A) ∩ (G \ A)).Nonempty := by
    intro w inc wt out
    have pq := Finset.union_subset_left inc
    refine ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_,?_⟩,?_⟩⟩
    · exact Finset.mem_sdiff.mpr ⟨pS w (Finset.union_subset_left pq) wt,out⟩
    · exact Finset.mem_sdiff.mpr ⟨qS w (Finset.union_subset_right pq) wt,out⟩
    · exact Finset.mem_sdiff.mpr ⟨rS w (Finset.union_subset_right inc) wt,out⟩
  by_cases small : (p ∪ q ∪ r).card ≤ 2
  · obtain ⟨w,sub,wt,out⟩ := extendTwo slice en _ small
    exact finish w sub wt out
  have pqBound : (p ∪ q).card ≤ 2 := (Finset.card_union_le p q).trans (by omega)
  have prBound : (p ∪ r).card ≤ 2 := (Finset.card_union_le p r).trans (by omega)
  have qrBound : (q ∪ r).card ≤ 2 := (Finset.card_union_le q r).trans (by omega)
  have three : (p ∪ q ∪ r).card = 3 := by have := Finset.card_union_le (p ∪ q) r; omega
  obtain ⟨a,pa,sa⟩ := infoP (by
    by_contra h
    have e := Finset.not_nonempty_iff_eq_empty.mp h
    exact small (by simpa [e] using qrBound))
  obtain ⟨b,qb,sb⟩ := infoQ (by
    by_contra h
    have e := Finset.not_nonempty_iff_eq_empty.mp h
    exact small (by simpa [e] using prBound))
  obtain ⟨c,rcs,sc⟩ := infoR (by
    by_contra h
    have e := Finset.not_nonempty_iff_eq_empty.mp h
    exact small (by simpa [e] using pqBound))
  have ab : a ≠ b := by
    intro e
    have eq : p = q := by rw [pa,qb,e]
    exact small (by simpa [eq] using qrBound)
  have ac : a ≠ c := by
    intro e
    have eq : p = r := by rw [pa,rcs,e]
    exact small (by simpa [eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using qrBound)
  have bc : b ≠ c := by
    intro e
    have eq : q = r := by rw [qb,rcs,e]
    exact small (by simpa [eq,Finset.union_assoc] using prBound)
  let w := point (p ∪ q ∪ r)
  have weight : (List.ofFn w).count true = 3 := by
    change (List.ofFn (point (p ∪ q ∪ r))).count true = 3
    rw [cnt, suppPoint]
    exact three
  apply finish w (by simp [w]) weight
  intro yes
  apply excluded
  refine ⟨a,b,c,ab,ac,bc,sa,sb,sc,w,yes,weight,?_,?_,?_⟩ <;>
    simp [w,point,pa,qb,rcs]
