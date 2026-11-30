import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116399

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

abbrev Label (m q : ℕ) := Fin m → Fin q

def core {q v : ℕ} (bound : q ≤ v) (a : Fin q) : Fin v :=
  ⟨a.val, lt_of_lt_of_le a.isLt bound⟩

def extra {q m v : ℕ} (bound : q + m ≤ v) (i : Fin m) : Fin v :=
  ⟨q + i.val, by have := i.isLt; omega⟩

def Link {m q v : ℕ} (c : Label m q) (a b : Fin v) : Prop :=
  b.val < q ∨ (a.val < q ∧ ∃ i : Fin m, b.val = q + i.val ∧ (c i).val ≠ a.val)

def Describes {v q m : ℕ} (c : Label m q) (f : E v → Bool) : Prop :=
  ∀ e, f e = true ↔ ∃ (a b : Fin v) (h : a < b), e = edge a b h ∧ Link c a b

def Clique {v : ℕ} (k : ℕ) (f : E v → Bool) : Prop :=
  ∃ K : Finset (Fin v), K.card = k ∧
    ∀ a ∈ K, ∀ b ∈ K, (h : a < b) → f (edge a b h) = true

theorem exactLink {v q m : ℕ} {c : Label m q} {f : E v → Bool}
    (hf : Describes c f) (a b : Fin v) (h : a < b) :
    f (edge a b h) = true ↔ Link c a b := by
  constructor
  · intro yes
    obtain ⟨u,w,lt,eq,link⟩ := (hf _).mp yes
    obtain ⟨rfl,rfl⟩ := edgeInj eq
    exact link
  · exact fun link => (hf _).mpr ⟨a,b,h,rfl,link⟩

theorem indexPair (n j : ℕ) (hj : j < n.choose 2) :
    ∃ a b : ℕ, a < b ∧ b < n ∧ j = b.choose 2 + a := by
  induction n with
  | zero => simp at hj
  | succ n ih =>
    by_cases old : j < n.choose 2
    · obtain ⟨a,b,h₁,h₂,h₃⟩ := ih old
      exact ⟨a,b,h₁,by omega,h₃⟩
    · rw [nextLayer] at hj
      exact ⟨j-n.choose 2,n,by omega,by omega,by omega⟩

abbrev Codes {m q : ℕ} (c : Label m q) :=
  Fin (q.choose 2) ⊕ (Σ i : Fin m, {a : Fin q // a ≠ c i})

def code {v q m : ℕ} {c : Label m q} (bound : q+m ≤ v) (s : Codes c) : E v :=
  match s with
  | .inl x => ⟨x.val, by rw [← Nat.choose_two_right]; exact x.isLt.trans_le (Nat.choose_le_choose 2 (by omega))⟩
  | .inr ⟨i,a⟩ =>
    edge (core (by omega) a.val) (extra bound i)
      (by change a.val.val < q + i.val; have := a.val.isLt; omega)

theorem validCode {v q m : ℕ} {c : Label m q} {f : E v → Bool}
    (bound : q+m ≤ v) (hf : Describes c f) (s : Codes c) : f (code bound s) = true := by
  apply (hf _).mpr
  cases s with
  | inl x =>
    obtain ⟨a,b,lt,small,e⟩ := indexPair q x.val x.isLt
    let u : Fin v := ⟨a,by omega⟩
    let w : Fin v := ⟨b,by omega⟩
    exact ⟨u,w,lt,Fin.ext e,Or.inl small⟩
  | inr s =>
    rcases s with ⟨i,t⟩
    have hlt : (core (v := v) (by omega) t.val) < extra bound i := by
      change t.val.val < q+i.val
      have := t.val.isLt
      omega
    exact ⟨_,_,hlt,rfl,Or.inr ⟨t.val.isLt,i,rfl,fun h => t.property (Fin.ext h.symm)⟩⟩

theorem codeInj {v q m : ℕ} {c : Label m q} (bound : q+m ≤ v) :
    Function.Injective (@code v q m c bound) := by
  intro x y eq
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have hxy := congrArg (fun e : E v => e.val) eq
      exact congrArg Sum.inl (Fin.ext hxy)
    | inr y =>
      obtain ⟨i,t⟩ := y
      have he : x.val = (q+i.val).choose 2 + t.val.val := congrArg Fin.val eq
      have h := Nat.choose_le_choose 2 (show q ≤ q+i.val by omega)
      have := x.isLt
      omega
  | inr x =>
    obtain ⟨i,s⟩ := x
    cases y with
    | inl y =>
      have he : (q+i.val).choose 2 + s.val.val = y.val := congrArg Fin.val eq
      have h := Nat.choose_le_choose 2 (show q ≤ q+i.val by omega)
      have := y.isLt
      omega
    | inr y =>
      obtain ⟨j,t⟩ := y
      have sep (a : Fin q) (l : Fin m) : core (v := v) (by omega) a < extra bound l := by
        change a.val < q+l.val
        have := a.isLt
        omega
      obtain ⟨ha,hb⟩ := edgeInj (hab := sep s.val i) (hcd := sep t.val j) eq
      have eij : i = j := by
        apply Fin.ext
        have e : q+i.val = q+j.val := congrArg Fin.val hb
        omega
      subst j
      have est : s = t := Subtype.ext (Fin.ext (congrArg (fun a : Fin v => a.val) ha))
      cases est
      rfl

theorem hasCode {v q m : ℕ} {c : Label m q} {f : E v → Bool}
    (bound : q+m ≤ v) (hf : Describes c f) {e : E v} (yes : f e = true) :
    ∃ s : Codes c, code bound s = e := by
  obtain ⟨a,b,lt,rfl,link⟩ := (hf _).mp yes
  rcases link with small | ⟨small,i,hi,ne⟩
  · exact ⟨.inl ⟨b.val.choose 2 + a.val,edgeSpan lt small⟩,rfl⟩
  · let t : Fin q := ⟨a.val,small⟩
    refine ⟨.inr ⟨i,⟨t,fun h => ne (congrArg Fin.val h.symm)⟩⟩,?_⟩
    apply Fin.ext
    change (q+i.val).choose 2 + a.val = b.val.choose 2 + a.val
    rw [hi]

theorem codeCount {v q m : ℕ} {c : Label m q} {f : E v → Bool}
    (bound : q+m ≤ v) (hf : Describes c f) :
    (List.ofFn f).count true = q.choose 2 + (q-1)*m := by
  classical
  have eq : support f = Finset.univ.image (@code v q m c bound) := by
    ext e
    constructor
    · intro h
      obtain ⟨s,hs⟩ := hasCode bound hf (Finset.mem_filter.mp h).2
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩
    · intro h
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,validCode bound hf s⟩
  have size (i : Fin m) : Fintype.card {a : Fin q // a ≠ c i} = q-1 := by
    rw [Fintype.card_subtype_compl (fun a : Fin q => a = c i)]
    simp
  rw [cnt, eq, Finset.card_image_of_injective _ (codeInj bound)]
  simp [Codes, Fintype.card_sigma, size, Nat.mul_comm]

def colour {q m v : ℕ} (pos : 0 < q) (c : Label m q) (a : Fin v) : Fin q :=
  if h : a.val < q then ⟨a.val,h⟩ else if h' : a.val-q < m then c ⟨a.val-q,h'⟩ else ⟨0,pos⟩

theorem proper {q m v : ℕ} (pos : 0 < q) (c : Label m q)
    {a b : Fin v} (h : a < b) (l : Link c a b) : colour pos c a ≠ colour pos c b := by
  have ha : a.val < b.val := h
  rcases l with lo | ⟨small,i,hi,ne⟩
  · have small : a.val < q := by omega
    simpa only [colour, dif_pos small, dif_pos lo, ne_eq, Fin.mk.injEq] using Nat.ne_of_lt ha
  · have big : ¬ b.val < q := by omega
    have within : b.val-q < m := by have := i.isLt; omega
    have idx : (⟨b.val-q,within⟩ : Fin m) = i := by
      apply Fin.ext
      change b.val-q = i.val
      omega
    simp only [colour,dif_pos small,dif_neg big,dif_pos within,idx]
    exact fun e => ne (congrArg Fin.val e.symm)

theorem noClique {v q m : ℕ} {c : Label m q} {f : E v → Bool}
    (pos : 0 < q) (hf : Describes c f) : ¬ Clique (q+1) f := by
  classical
  rintro ⟨K,card,edges⟩
  have inj : Set.InjOn (colour pos c) (↑K : Set (Fin v)) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((proper pos c h ((exactLink hf _ _ h).mp (edges _ ha _ hb h))) eq)
    · exact h
    · exact False.elim ((proper pos c h ((exactLink hf _ _ h).mp (edges _ hb _ ha h))) eq.symm)
  have le := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin q))) (colour pos c)
    (fun _ _ => Finset.mem_univ _) inj
  simp only [Finset.card_univ,Fintype.card_fin,card] at le
  omega

theorem differentClique {v q m : ℕ} {c d : Label m q} {f g : E v → Bool}
    (bound : q+m ≤ v) (hf : Describes c f) (hg : Describes d g) (ne : c ≠ d) :
    Clique (q+1) (fun e => f e || g e) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ d i := by
    by_contra! h
    exact ne (funext h)
  have bnd : q ≤ v := by omega
  let K := Finset.univ.image (@core q v bnd)
  have hk (a : Fin v) : a ∈ K ↔ a.val < q := by
    constructor
    · intro h
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
      exact t.isLt
    · intro h
      exact Finset.mem_image.mpr ⟨⟨a.val,h⟩,Finset.mem_univ _, Fin.ext rfl⟩
  let t : Fin v := extra bound i
  have tv : t.val = q+i.val := rfl
  have ht : t ∉ K := fun h => by have := (hk t).mp h; omega
  have size : K.card = q := by
    dsimp [K]
    rw [Finset.card_image_of_injective _ (by intro a b he; exact Fin.ext (congrArg (fun a : Fin v => a.val) he))]
    simp
  refine ⟨insert t K,by rw [Finset.card_insert_of_notMem ht,size],?_⟩
  intro a ha b hb h
  have ab : a.val < b.val := h
  rcases Finset.mem_insert.mp hb with rfl | hb
  · have small : a.val < q := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · omega
      · exact (hk _).mp ha
    by_cases test : (c i).val ≠ a.val
    · have yes := (exactLink hf a t h).mpr (Or.inr ⟨small,i,tv,test⟩)
      simp [yes]
    · have test' : (d i).val ≠ a.val := by
        intro eq
        apply hi
        apply Fin.ext
        push_neg at test
        omega
      have yes := (exactLink hg a t h).mpr (Or.inr ⟨small,i,tv,test'⟩)
      simp [yes]
  · have yes := (exactLink hf a b h).mpr (Or.inl ((hk b).mp hb))
    simp [yes]

def RawClique {v : ℕ} (k : ℕ) (f : E v → Bool) : Prop :=
  ∃ K : Finset (Fin v), K.card = k ∧ ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : E v,
    e.val = b.val * (b.val-1) / 2 + a.val → f e = true

theorem raw_iff {v k : ℕ} {f : E v → Bool} : RawClique k f ↔ Clique k f := by
  constructor
  · rintro ⟨K,n,h⟩
    exact ⟨K,n,fun a ha b hb ab => h a ha b hb ab _ (by simp [edge,Nat.choose_two_right])⟩
  · rintro ⟨K,n,h⟩
    refine ⟨K,n,?_⟩
    intro a ha b hb ab e he
    have ee : e = edge a b ab := Fin.ext (by simpa [edge,Nat.choose_two_right] using he)
    rw [ee]
    exact h a ha b hb ab

end PEqualNP.Outside.L_meta_116399

open PEqualNP.Outside.L_meta_116399 in
theorem PEqualNP.Outside.L_meta_116399 : (∀ v k m : ℕ, 3 ≤ k → m + k ≤ v + 1 →
  ∀ G : (Fin m → Fin (k - 1)) → Fin (v * (v - 1) / 2) → Bool,
    (∀ (c : Fin m → Fin (k - 1)) (e : Fin (v * (v - 1) / 2)), G c e = true ↔
      ∃ a b : Fin v, a < b ∧ e.val = b.val * (b.val - 1) / 2 + a.val ∧
        (b.val < k - 1 ∨ (a.val < k - 1 ∧ ∃ i : Fin m, b.val = k - 1 + i.val ∧ (c i).val ≠ a.val))) →
  (∀ c : Fin m → Fin (k - 1), (List.ofFn (G c)).count true = (k - 1).choose 2 + (k - 2) * m) ∧
  (∀ c : Fin m → Fin (k - 1), ¬ ∃ K : Finset (Fin v), K.card = k ∧
    ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : Fin (v * (v - 1) / 2),
      e.val = b.val * (b.val - 1) / 2 + a.val → G c e = true) ∧
  (∀ c c' : Fin m → Fin (k - 1), c ≠ c' → ∃ K : Finset (Fin v), K.card = k ∧
    ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : Fin (v * (v - 1) / 2),
      e.val = b.val * (b.val - 1) / 2 + a.val → (G c e || G c' e) = true) ∧
  (∀ H : Fin (v * (v - 1) / 2) → Bool,
    (¬ ∃ K : Finset (Fin v), K.card = k ∧
      ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : Fin (v * (v - 1) / 2),
        e.val = b.val * (b.val - 1) / 2 + a.val → H e = true) →
    ∀ c c' : Fin m → Fin (k - 1), (∀ e, G c e = true → H e = true) →
      (∀ e, G c' e = true → H e = true) → c = c')) := by
  classical
  intro v k m hk hm G desc
  have bound : (k-1)+m ≤ v := by omega
  have pos : 0 < k-1 := by omega
  have succ : k-1+1 = k := by omega
  have ds (c : Fin m → Fin (k-1)) : Describes c (G c) := by
    intro e
    constructor
    · intro yes
      obtain ⟨a,b,h,idx,link⟩ := (desc c e).mp yes
      exact ⟨a,b,h,Fin.ext (by simpa [edge,Nat.choose_two_right] using idx),link⟩
    · rintro ⟨a,b,h,rfl,link⟩
      exact (desc c _).mpr ⟨a,b,h,by simp [edge,Nat.choose_two_right],link⟩
  have joined (c d : Fin m → Fin (k-1)) (ne : c ≠ d) :
      RawClique k (fun e => G c e || G d e) := by
    have h := raw_iff.mpr (differentClique bound (ds c) (ds d) ne)
    simpa only [succ] using h
  refine ⟨?_,?_,joined,?_⟩
  · intro c
    have neg : (k-1)-1 = k-2 := by omega
    simpa only [neg] using codeCount bound (ds c)
  · intro c bad
    have h := raw_iff.mp (show RawClique k (G c) from bad)
    exact noClique pos (ds c) (by simpa only [succ] using h)
  · intro H no c d hc hd
    by_contra ne
    obtain ⟨K,n,edges⟩ := joined c d ne
    apply no
    refine ⟨K,n,?_⟩
    intro a ha b hb lt e idx
    have either := edges a ha b hb lt e idx
    cases first : G c e with
    | true => exact hc e first
    | false =>
      apply hd e
      simpa only [first, Bool.false_or] using either
