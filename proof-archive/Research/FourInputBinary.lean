import PEqualNP.Defs

-- TSGut (#56494) supplied the projection and signed-gate search.
-- The essential-input argument below removes one binary gate before applying the majority bound.
namespace PEqualNP.Research.FourInputBinary

def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))

namespace InversionFree
def bitsAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i :: is, x => Nat.bit (x.testBit i) (bitsAt is x)

lemma bitsAt_zero (is : List ℕ) : bitsAt is 0 = 0 := by
  induction is with
  | nil => simp [bitsAt,op]
  | cons i is ih => simp [bitsAt, ih, Nat.bit]

lemma bitsAt_xor (is : List ℕ) (a b : ℕ) : bitsAt is (a ^^^ b) = bitsAt is a ^^^ bitsAt is b := by
  induction is with
  | nil => simp [bitsAt,op]
  | cons i is ih => simp only [bitsAt, Nat.testBit_xor, Nat.xor_bit, ih]

lemma bitsAt_op (is : List ℕ) (d : Bool) (a b : ℕ) : bitsAt is (op d a b) = op d (bitsAt is a) (bitsAt is b) := by
  cases d <;> induction is with
  | nil => simp [bitsAt,op]
  | cons i is ih =>
      simp only [op, Bool.cond_false, Bool.cond_true, bitsAt, Nat.land_bit, Nat.lor_bit,
        Nat.testBit_and, Nat.testBit_or] at ih ⊢
      rw [ih]

-- The signed AND/OR basis, verifier and reusable lower-bound certificates are from
-- underzark, L-meta-48514, https://github.com/open-goat/pequalnp-proofs/pull/56517.
namespace PublishedSigned
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

abbrev ReplayState := Nat × List Nat × List (Nat × Nat × Nat)

def RefTransfers (mask goal count : Nat) (states : Nat → Option ReplayState)
    (reference : Nat → Nat → ReplayState → Bool) : Prop :=
  ∀ parent token current, reference parent token current = true →
    ∃ dest saved, dest < count ∧ states dest = some saved ∧ saved.1 = current.1 ∧
      ∀ k, LiveBin mask goal k current.2.1.toFinset → LiveBin mask goal k saved.2.1.toFinset

theorem plainRefTransfers (mask goal count : Nat) (states : Nat → Option ReplayState)
    (links : Nat → Nat → Option Nat) :
    RefTransfers mask goal count states (dagRef count states links) := by
  intro parent token current h
  unfold dagRef at h
  cases he : links parent token with
  | none => simp [he] at h
  | some dest =>
    simp only [he, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hlt, hmatch⟩ := h
    cases hs : states dest with
    | none => simp [hs] at hmatch
    | some saved =>
      simp only [hs, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hmatch
      exact ⟨dest, saved, hlt, hs, hmatch.1, fun _ hLive => hmatch.2 ▸ hLive⟩

def dagCheckNodeWith (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option ReplayState) (reference : Nat → Nat → ReplayState → Bool)
    (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (reference (i + 1)) st

theorem dagAllNodesWith {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {reference : Nat → Nat → ReplayState → Bool}
    (hrefs : RefTransfers mask goal count (dagTrace mask stock fuel forest) reference)
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeWith mask goal bounds
      (dagTrace mask stock fuel forest) reference i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNodeWith at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · obtain ⟨dest, saved, hdest, htr2, hfEq, hMove⟩ :=
              hrefs (i + 1) (makeToken a b op keep) _ href
            have hbelow : rem - 1 < cap := by omega
            exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hMove k' hlive')

theorem lowerDagWith {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {reference : Nat → Nat → ReplayState → Bool}
    (hrefs : RefTransfers mask goal count (dagTrace mask stock fuel forest) reference)
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (reference 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeWith mask goal bounds
      (dagTrace mask stock fuel forest) reference i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · obtain ⟨dest, saved, hdest, htr, hfEq, hMove⟩ := hrefs 0 tok _ href
    exact dagAllNodesWith hrefs hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k
      (by omega) (hMove k hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) :=
  lowerDagWith (plainRefTransfers mask goal count (dagTrace mask stock fuel forest) links)
    hgm hgnz hcs snd hknown hsub hroots hnodes

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

theorem certBlock {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ i, lo ≤ i → i < hi → f i = true :=
  fun _ hi₁ hi₂ => treeBlockF_at h hi₁ hi₂

theorem joinChecks {lo mid hi : Nat} {f : Nat → Bool}
    (left : ∀ i, lo ≤ i → i < mid → f i = true)
    (right : ∀ i, mid ≤ i → i < hi → f i = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := by
  intro i h₁ h₂
  by_cases hl : i < mid
  · exact left i h₁ hl
  · exact right i (Nat.le_of_not_gt hl) h₂

def selectRows (w : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => 2 * selectRows w ps + (w.testBit p).toNat

theorem selectRows_testBit (w : Nat) (rows : List Nat) (i : Nat) :
    (selectRows w rows).testBit i = (rows[i]?).any w.testBit := by
  induction rows generalizing i with
  | nil => simp [selectRows]
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [selectRows, Nat.testBit_zero, List.getElem?_cons_zero, Option.any_some]
      cases w.testBit p
      · change decide ((2 * selectRows w ps + 0) % 2 = 1) = false
        simp
      · change decide ((2 * selectRows w ps + 1) % 2 = 1) = true
        have ht : (2 * selectRows w ps + 1) % 2 = 1 := by omega
        simp [ht]
    | succ i =>
      simp only [selectRows, Nat.testBit_succ, List.getElem?_cons_succ]
      have hd : (2 * selectRows w ps + (w.testBit p).toNat) / 2 = selectRows w ps := by
        cases w.testBit p
        · change (2 * selectRows w ps + 0) / 2 = selectRows w ps
          omega
        · change (2 * selectRows w ps + 1) / 2 = selectRows w ps
          omega
      rw [hd, ih]

theorem selectRows_zero (rows : List Nat) : selectRows 0 rows = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [selectRows_testBit, Nat.zero_testBit]
  cases rows[i]? <;> simp [Nat.zero_testBit]

theorem selectRows_and (rows : List Nat) (x y : Nat) :
    selectRows (x &&& y) rows = selectRows x rows &&& selectRows y rows := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, selectRows_testBit]
  cases rows[i]? <;> simp [Nat.testBit_and]

theorem selectRows_or (rows : List Nat) (x y : Nat) :
    selectRows (x ||| y) rows = selectRows x rows ||| selectRows y rows := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, selectRows_testBit]
  cases rows[i]? <;> simp [Nat.testBit_or]

theorem selectRows_xor (rows : List Nat) (x y : Nat) :
    selectRows (x ^^^ y) rows = selectRows x rows ^^^ selectRows y rows := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, selectRows_testBit]
  cases rows[i]? <;> simp [Nat.testBit_xor]

def rowProjection (rows : List Nat) (cut w : Nat) := canon cut (selectRows w rows)

theorem rowProjection_zero (rows : List Nat) (cut : Nat) :
    rowProjection rows cut 0 = 0 := by
  simp [rowProjection, selectRows_zero, canon_zero]

theorem rowProjection_canon {rows : List Nat} {mask cut : Nat}
    (hm : selectRows mask rows = cut) (w : Nat) :
    rowProjection rows cut (canon mask w) = rowProjection rows cut w := by
  have hp : rowProjection rows cut (w &&& mask) = rowProjection rows cut w := by
    simp only [rowProjection, selectRows_and, hm, canon_land]
  rcases canon_cases mask w with ⟨he, h0 | h1⟩ | ⟨_, h0 | h1⟩
  · rw [he, rowProjection_zero, ← hp, h0, rowProjection_zero]
  · rw [he, rowProjection_zero, ← hp, h1]
    simp [rowProjection, hm, canon_self]
  · rw [h0, hp]
  · rw [h1, ← hp]
    simp only [rowProjection, selectRows_xor, hm, canon_xor_mask]

theorem rowProjection_op {rows : List Nat} {mask cut : Nat}
    (hm : selectRows mask rows = cut) (op a b : Nat) :
    rowProjection rows cut (binOp mask op a b) =
      binOp cut op (selectRows a rows) (selectRows b rows) := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;>
    simp only [bsel_true, bsel_false, rowProjection_canon hm] <;>
    simp only [rowProjection, selectRows_and, selectRows_or, selectRows_xor, hm]

theorem rowProjection_avail {rows : List Nat} {mask cut : Nat} {big small : List Nat}
    (hm : selectRows mask rows = cut)
    (sub : ∀ x, Avail big x → Avail small (rowProjection rows cut x)) {y : Nat}
    (gate : GateBin mask big y) : GateBin cut small (rowProjection rows cut y) := by
  obtain ⟨a, b, op, _, ha, hb, rfl⟩ := gate
  have ea := sub a ha
  have eb := sub b hb
  have ca : canon cut (rowProjection rows cut a) = rowProjection rows cut a :=
    canon_idem _ _
  have cb : canon cut (rowProjection rows cut b) = rowProjection rows cut b :=
    canon_idem _ _
  have eq := rowProjection_op hm op a b
  have hs := canon_sub_binOp (op := op) (a := selectRows a rows)
    (b := selectRows b rows) (masked_self cut)
  rw [binOp_canon, ← eq] at hs
  change _ = 0 ∨ _ = rowProjection rows cut a ∨ _ = rowProjection rows cut b ∨ _ at hs
  rcases hs with h | h | h | ⟨op', hop', h⟩
  · exact ⟨0, 0, 0, by decide, Or.inl rfl, Or.inl rfl, by
      rw [h]; simp [binOp, bsel, canon_zero]⟩
  · exact ⟨_, _, 0, by decide, ea, ea, by rw [h]; simpa [binOp, bsel] using ca.symm⟩
  · exact ⟨_, _, 0, by decide, eb, eb, by rw [h]; simpa [binOp, bsel] using cb.symm⟩
  · exact ⟨_, _, op', hop', ea, eb, h⟩

theorem rowProjection_builds {rows : List Nat} {mask cut : Nat} {big small : List Nat}
    (hm : selectRows mask rows = cut)
    (sub : ∀ x, Avail big x → Avail small (rowProjection rows cut x))
    {vs : List Nat} (h : BuildsBin mask big vs) :
    BuildsBin cut small (vs.map (rowProjection rows cut)) := by
  induction vs generalizing big small with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨rowProjection_avail hm sub h.1, ih ?_ h.2⟩
    intro y hy
    rcases hy with hz | hmem
    · exact Or.inl (by rw [hz, rowProjection_zero])
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Or.inr List.mem_cons_self
      · exact avail_weaken (fun z hz => List.mem_cons_of_mem _ hz) (sub y (Or.inr hmem))

theorem lowerByRows {mask cut goal smallGoal n : Nat} {big small : List Nat}
    (rows : List Nat) (hm : selectRows mask rows = cut)
    (hs : ∀ w ∈ big, Avail small (rowProjection rows cut w))
    (hg : rowProjection rows cut goal = smallGoal)
    (cert : LowerBin cut small smallGoal n) : LowerBin mask big goal n := by
  intro vs hv ha
  have sub (w : Nat) (hw : Avail big w) : Avail small (rowProjection rows cut w) := by
    rcases hw with rfl | hw
    · exact Or.inl (rowProjection_zero rows cut)
    · exact hs w hw
  have hv' := rowProjection_builds hm sub hv
  have ha' : Avail (vs.map (rowProjection rows cut) ++ small) smallGoal := by
    rw [← hg]
    rcases ha with rfl | ha
    · exact Or.inl (rowProjection_zero rows cut)
    · rcases List.mem_append.mp ha with ha | ha
      · exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem ha))
      · exact avail_weaken (fun w hw => List.mem_append_right _ hw) (hs _ ha)
  simpa only [List.length_map] using cert _ hv' ha'

def swapIndex (i : Nat) : Nat :=
  if i < 64 then if i.testBit 3 == i.testBit 4 then i else i ^^^ 24 else i

def swapWord (w : Nat) : Nat :=
  (((w >>> 64) <<< 64) ||| (w &&& 0xff0000ffff0000ff)) |||
    (((w &&& 0x0000ff000000ff00) <<< 8) ||| ((w &&& 0x00ff000000ff0000) >>> 8))

theorem swapIndex_inv (i : Nat) : swapIndex (swapIndex i) = i := by
  by_cases hi : i < 64
  · interval_cases i <;> decide
  · simp [swapIndex, hi]

theorem swapWord_bit (w i : Nat) : (swapWord w).testBit i = w.testBit (swapIndex i) := by
  by_cases hi : i < 64
  · interval_cases i <;>
      simp only [swapWord, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    all_goals norm_num [swapIndex, Nat.testBit, Nat.shiftRight_eq_div_pow]
  · have h64 : 64 ≤ i := by omega
    have h8 : 8 ≤ i := by omega
    have e64 : 64 + (i - 64) = i := by omega
    have hkeep : (0xff0000ffff0000ff : Nat).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 0xff0000ffff0000ff < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) h64))
    have hlow : (0x0000ff000000ff00 : Nat).testBit (i - 8) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 0x0000ff000000ff00 < 2 ^ 56)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hhigh : (0x00ff000000ff0000 : Nat).testBit (8 + i) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 0x00ff000000ff0000 < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [swapWord, swapIndex, hi, h64, h8, e64, hkeep, hlow, hhigh,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]

theorem swapWord_inv (w : Nat) : swapWord (swapWord w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [swapWord_bit, swapIndex_inv]

theorem swapWord_injective : Function.Injective swapWord :=
  fun _ _ h => by simpa only [swapWord_inv] using congrArg swapWord h

def swap23Index (i : Nat) : Nat :=
  if i < 64 then if i.testBit 2 == i.testBit 3 then i else i ^^^ 12 else i

def swap23Word (w : Nat) : Nat :=
  (((w >>> 64) <<< 64) ||| (w &&& 0xf00ff00ff00ff00f)) |||
    (((w &&& 0x00f000f000f000f0) <<< 4) ||| ((w &&& 0x0f000f000f000f00) >>> 4))

theorem swap23Index_inv (i : Nat) : swap23Index (swap23Index i) = i := by
  by_cases hi : i < 64
  · interval_cases i <;> decide
  · simp [swap23Index, hi]

theorem swap23Word_bit (w i : Nat) : (swap23Word w).testBit i = w.testBit (swap23Index i) := by
  by_cases hi : i < 64
  · interval_cases i <;>
      simp only [swap23Word, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    all_goals norm_num [swap23Index, Nat.testBit, Nat.shiftRight_eq_div_pow]
  · have h64 : 64 ≤ i := by omega
    have h4 : 4 ≤ i := by omega
    have e64 : 64 + (i - 64) = i := by omega
    have hkeep : (0xf00ff00ff00ff00f : Nat).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 0xf00ff00ff00ff00f < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) h64))
    have hlow : (0x00f000f000f000f0 : Nat).testBit (i - 4) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 0x00f000f000f000f0 < 2 ^ 60)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hhigh : (0x0f000f000f000f00 : Nat).testBit (4 + i) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 0x0f000f000f000f00 < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [swap23Word, swap23Index, hi, h64, h4, e64, hkeep, hlow, hhigh,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]

theorem swap23Word_inv (w : Nat) : swap23Word (swap23Word w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [swap23Word_bit, swap23Index_inv]

theorem swap23Word_injective : Function.Injective swap23Word :=
  fun _ _ h => by simpa only [swap23Word_inv] using congrArg swap23Word h

structure RowTransform where
  word : Nat → Nat
  slot : Nat → Nat
  bit_spec : ∀ w i, (word w).testBit i = w.testBit (slot i)
  word_injective : Function.Injective word

def composeRows (outer inner : RowTransform) : RowTransform where
  word := outer.word ∘ inner.word
  slot := inner.slot ∘ outer.slot
  bit_spec := by intro w i; simp only [Function.comp_apply, outer.bit_spec, inner.bit_spec]
  word_injective := outer.word_injective.comp inner.word_injective

def firstRowSwap : RowTransform :=
  ⟨swap23Word, swap23Index, swap23Word_bit, swap23Word_injective⟩

def lastRowSwap : RowTransform :=
  ⟨swapWord, swapIndex, swapWord_bit, swapWord_injective⟩

def chooseRows (tag : Nat) : RowTransform :=
  match tag with
  | 1 => firstRowSwap
  | 2 => composeRows firstRowSwap (composeRows lastRowSwap firstRowSwap)
  | 3 => lastRowSwap
  | 4 => composeRows firstRowSwap lastRowSwap
  | 5 => composeRows lastRowSwap firstRowSwap
  | _ => ⟨id, id, by intros; rfl, Function.injective_id⟩

def moveWord (tag word : Nat) : Nat := (chooseRows tag).word word

def moveSlot (tag slot : Nat) : Nat := (chooseRows tag).slot slot

theorem moveWord_bit (tag w i : Nat) : (moveWord tag w).testBit i = w.testBit (moveSlot tag i) :=
  (chooseRows tag).bit_spec w i

theorem moveWord_injective (tag : Nat) : Function.Injective (moveWord tag) :=
  (chooseRows tag).word_injective

theorem moveWord_and (tag x y : Nat) :
    moveWord tag (x &&& y) = moveWord tag x &&& moveWord tag y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [moveWord_bit, Nat.testBit_and]

theorem moveWord_or (tag x y : Nat) :
    moveWord tag (x ||| y) = moveWord tag x ||| moveWord tag y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [moveWord_bit, Nat.testBit_or]

theorem moveWord_xor (tag x y : Nat) :
    moveWord tag (x ^^^ y) = moveWord tag x ^^^ moveWord tag y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [moveWord_bit, Nat.testBit_xor]

theorem moveWord_zero (tag : Nat) : moveWord tag 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [moveWord_bit, Nat.zero_testBit]

theorem canonByTopBit {mask top : Nat} (hp : mask = 2 ^ (top + 1) - 1) (w : Nat) :
    canon mask w =
      if (w &&& mask).testBit top then mask ^^^ (w &&& mask) else w &&& mask := by
  unfold canon; dsimp only
  set v := w &&& mask
  have hhigh (j : Nat) (hj : top < j) :
      v.testBit j = (mask ^^^ v).testBit j := by
    have hj' : ¬ j < top + 1 := by omega
    have hb : mask.testBit j = false := by
      rw [hp, Nat.testBit_two_pow_sub_one]
      simp [hj']
    simp [Nat.testBit_xor, hb]
  have hone : mask.testBit top = true := by
    rw [hp, Nat.testBit_two_pow_sub_one]
    simp
  by_cases hz : v = 0
  · rw [hz]
    simp [bsel]
  by_cases hf : v = mask
  · rw [hf]
    simp [bsel, hone]
  rw [beq_false_ne hz, beq_false_ne hf]
  simp only [Bool.or_false, bsel_false]
  cases hbit : v.testBit top
  · have hv : (mask ^^^ v).testBit top = true := by
      simp [Nat.testBit_xor, hone, hbit]
    have hlt := Nat.lt_of_testBit top hbit hv hhigh
    have hcheck : Nat.blt v (mask ^^^ v) = true := by simpa only [Nat.blt_eq] using hlt
    simp [hcheck, bsel]
  · have hv : (mask ^^^ v).testBit top = false := by
      simp [Nat.testBit_xor, hone, hbit]
    have hlt := Nat.lt_of_testBit top hv hbit (fun j hj => (hhigh j hj).symm)
    have hcheck : Nat.blt v (mask ^^^ v) = false := by
      cases hh : Nat.blt v (mask ^^^ v)
      · rfl
      · rw [Nat.blt_eq] at hh; omega
    simp [hcheck, bsel]

theorem moveWord_canon {mask top : Nat} {tag : Nat} (hp : mask = 2 ^ (top + 1) - 1)
    (hm : moveWord tag mask = mask) (ht : moveSlot tag top = top) (w : Nat) :
    moveWord tag (canon mask w) = canon mask (moveWord tag w) := by
  rw [canonByTopBit hp, canonByTopBit hp]
  have h : ((moveWord tag w) &&& mask).testBit top = (w &&& mask).testBit top := by
    rw [← hm, ← moveWord_and, moveWord_bit, ht, hm]
  rw [h]
  by_cases htop : (w &&& mask).testBit top = true <;>
    simp [htop, moveWord_xor, moveWord_and, hm]

theorem moveWord_gate {mask top : Nat} {tag : Nat} (hp : mask = 2 ^ (top + 1) - 1)
    (hm : moveWord tag mask = mask) (ht : moveSlot tag top = top) (op a b : Nat) :
    moveWord tag (binOp mask op a b) = binOp mask op (moveWord tag a) (moveWord tag b) := by
  unfold binOp
  simp only [bsel]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;>
    simp [moveWord_canon hp hm ht, moveWord_and, moveWord_or, moveWord_xor, hm]

theorem moveWord_drop (tag : Nat) (keep : Bool) (w : Nat) (S : Finset Nat) :
    (dropIf keep w S).image (moveWord tag) = dropIf keep (moveWord tag w) (S.image (moveWord tag)) := by
  cases keep <;> simp [dropIf, Finset.image_erase (moveWord_injective tag)]

theorem moveLiveBin {mask top goal fuel tag : Nat} {S : Finset Nat}
    (hp : mask = 2 ^ (top + 1) - 1) (hm : moveWord tag mask = mask) (ht : moveSlot tag top = top)
    (g : moveWord tag goal = goal)
    (h : LiveBin mask goal fuel S) : LiveBin mask goal fuel (S.image (moveWord tag)) := by
  induction h with
  | done => simpa only [Finset.image_singleton, g] using (LiveBin.done (mask := mask) (goal := goal))
  | @step k T a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    refine LiveBin.step (a := moveWord tag a) (b := moveWord tag b) (op := op)
      (Finset.mem_image_of_mem (moveWord tag) ha) (Finset.mem_image_of_mem (moveWord tag) hb)
      ((moveWord_injective tag).ne hab) ?_ ?_ hop ?_ ?_ keepA keepB ?_
    · intro h; exact ha0 (moveWord_injective tag (h.trans (moveWord_zero tag).symm))
    · intro h; exact hb0 (moveWord_injective tag (h.trans (moveWord_zero tag).symm))
    · rw [← moveWord_gate hp hm ht]
      intro h; exact hz (moveWord_injective tag (h.trans (moveWord_zero tag).symm))
    · rw [← moveWord_gate hp hm ht]
      intro h
      obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp h
      exact hf ((moveWord_injective tag eq) ▸ hx)
    · simpa only [Finset.image_insert, moveWord_drop, moveWord_gate hp hm ht] using ih

def moveBankF (tag : Nat) (saved current : List Nat) : Bool :=
  let mapped := current.map (moveWord tag)
  Bool.rec false (allN (fun w => memN w mapped) saved)
    (allN (fun w => memN w saved) mapped)

theorem moveBank_image {tag : Nat} {saved current : List Nat} (h : moveBankF tag saved current = true) :
    current.toFinset.image (moveWord tag) = saved.toFinset := by
  let mapped := current.map (moveWord tag)
  change Bool.rec false (allN (fun w => memN w mapped) saved)
    (allN (fun w => memN w saved) mapped) = true at h
  have hh : (allN (fun w => memN w saved) mapped) = true ∧
      (allN (fun w => memN w mapped) saved) = true := by
    cases hc : allN (fun w => memN w saved) mapped <;> rw [hc] at h
    · contradiction
    · exact ⟨rfl, h⟩
  simp only [allN_eq, List.all_eq_true, memN_eq, List.contains_iff_mem] at hh
  ext w; constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hh.1 _ (List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩))
  · intro hw
    obtain ⟨v, hv, he⟩ := List.mem_map.mp (hh.2 _ (List.mem_toFinset.mp hw))
    exact Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,he⟩

def allowedMove (mask goal top tag : Nat) : Bool :=
  Nat.beq (moveWord tag mask) mask && (Nat.beq (moveWord tag goal) goal && Nat.beq (moveSlot tag top) top)

def dagRefPermF (mask goal top count : Nat) (states : Nat → Option ReplayState)
    (links : Nat → Nat → Option Nat) (parent token : Nat) (current : ReplayState) : Bool :=
  match links parent token with
  | none => false
  | some code =>
    let dest := Nat.shiftRight code 3
    let tag := Nat.land code 7
    Bool.rec false
      (match states dest with
       | none => false
       | some saved =>
         Bool.rec false
           (Bool.rec
             (Bool.rec false (moveBankF tag saved.2.1 current.2.1) (allowedMove mask goal top tag))
             (eqListN saved.2.1 current.2.1) (Nat.beq tag 0))
           (Nat.beq saved.1 current.1))
      (Nat.blt dest count)

theorem permRefTransfers {mask top goal count : Nat} (hp : mask = 2 ^ (top + 1) - 1)
    (states : Nat → Option ReplayState) (links : Nat → Nat → Option Nat) :
    RefTransfers mask goal count states (dagRefPermF mask goal top count states links) := by
  intro parent token current h
  unfold dagRefPermF at h
  cases he : links parent token with
  | none => rw [he] at h; contradiction
  | some code =>
    rw [he] at h
    let dest := Nat.shiftRight code 3
    let tag := Nat.land code 7
    change Bool.rec false _ (Nat.blt dest count) = true at h
    cases hb : Nat.blt dest count
    · rw [hb] at h; contradiction
    · rw [hb] at h
      have hlt : dest < count := by simpa only [Nat.blt_eq] using hb
      cases hs : states dest with
      | none =>
        change (match states dest with | none => false | some _ => _) = true at h
        rw [hs] at h
        contradiction
      | some saved =>
        change (match states dest with | none => false | some _ => _) = true at h
        rw [hs] at h
        change Bool.rec false _ (Nat.beq saved.1 current.1) = true at h
        cases hf : Nat.beq saved.1 current.1
        · rw [hf] at h; contradiction
        · rw [hf] at h
          refine ⟨dest, saved, hlt, hs, Nat.beq_eq.mp hf, ?_⟩
          intro k hLive
          change Bool.rec _ (eqListN saved.2.1 current.2.1) (Nat.beq tag 0) = true at h
          cases hz : Nat.beq tag 0
          · rw [hz] at h
            change Bool.rec false _ (allowedMove mask goal top tag) = true at h
            cases hm : allowedMove mask goal top tag
            · rw [hm] at h; contradiction
            · rw [hm] at h
              change moveBankF tag saved.2.1 current.2.1 = true at h
              have hfixed : moveWord tag mask = mask ∧ moveWord tag goal = goal ∧ moveSlot tag top = top := by
                simpa only [allowedMove, Bool.and_eq_true, Nat.beq_eq] using hm
              simpa only [moveBank_image h] using
                moveLiveBin hp hfixed.1 hfixed.2.2 hfixed.2.1 hLive
          · rw [hz] at h
            change eqListN saved.2.1 current.2.1 = true at h
            rw [eqListN_eq, beq_iff_eq] at h
            exact h ▸ hLive

def dagCheckNodeWithF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option ReplayState) (reference : Nat → Nat → ReplayState → Bool)
    (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (reference (Nat.add i 1)) st

theorem dagCheckNodeWithF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (states : Nat → Option ReplayState) (reference : Nat → Nat → ReplayState → Bool) (i : Nat) :
    dagCheckNodeWithF mask goal bounds states reference i =
      dagCheckNodeWith mask goal bounds states reference i := by
  unfold dagCheckNodeWithF dagCheckNodeWith
  cases states i with
  | none => rfl
  | some state => exact dagCheckChildrenF_eq hgoals _ state

theorem dagAllNodesWithPicks {mask goal fuel count : Nat} {stock : List Nat}
    {picked : Nat → List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {reference : Nat → Nat → ReplayState → Bool}
    (hrefs : RefTransfers mask goal count (dagTrace mask stock fuel forest) reference)
    (hgm : Masked mask goal) (hknown : ∀ i, KnownBin (picked i))
    (hsub : ∀ i b, b ∈ picked i → mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeWith mask goal (picked i)
      (dagTrace mask stock fuel forest) reference i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNodeWith at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm (hknown i) (hsub i) hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · obtain ⟨dest, saved, hdest, htr2, hfEq, hMove⟩ :=
              hrefs (i + 1) (makeToken a b op keep) _ href
            have hbelow : rem - 1 < cap := by omega
            exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hMove k' hlive')

theorem lowerDagWithPicks {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {picked : Nat → List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {reference : Nat → Nat → ReplayState → Bool}
    (hrefs : RefTransfers mask goal count (dagTrace mask stock fuel forest) reference)
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hknownPicked : ∀ i, KnownBin (picked i))
    (hsubPicked : ∀ i b, b ∈ picked i → mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (reference 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeWith mask goal (picked i)
      (dagTrace mask stock fuel forest) reference i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · obtain ⟨dest, saved, hdest, htr, hfEq, hMove⟩ := hrefs 0 tok _ href
    exact dagAllNodesWithPicks hrefs hgm hknownPicked hsubPicked snd hnodes fuel dest saved hdest htr hfEq k
      (by omega) (hMove k hlive')

abbrev ReplayBound := Nat × List Nat × Nat × Nat

def pickedBounds (bounds : List ReplayBound) (indices : List Nat) : List ReplayBound :=
  indices.filterMap (fun j => bounds[j]?)

theorem memPickedBounds {bounds : List ReplayBound} {indices : List Nat} {b : ReplayBound}
    (h : b ∈ pickedBounds bounds indices) : b ∈ bounds := by
  obtain ⟨_, _, hb⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hb

def pickBlockF (index split low high : Nat) : Nat :=
  Bool.rec high low (Nat.blt index split)

def pagedUnpackF (width pageLog : Nat) (blocks : Nat → Nat) (index : Nat) : Nat :=
  unpackF (blocks (Nat.shiftRight index pageLog)) width
    (Nat.land index (Nat.sub (Nat.shiftLeft 1 pageLog) 1))

def unpackIndexedForestF (words : Nat → Nat) (tokenBits : Nat) : Nat → Nat × Nat :=
  fun i =>
    let code := words i
    (Nat.shiftRight code tokenBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tokenBits) 1))

def unpackIndexedLinksF (index data : Nat → Nat) (sizeBits tokBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := index parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := data mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)
def unpackIndexedPicks (positions elems : Nat → Nat) (lenSize i : Nat) : List Nat :=
  forceW (positions i) fun atIndex =>
    forceW (Nat.land atIndex (Nat.sub (Nat.shiftLeft 1 lenSize) 1)) fun count =>
      forceW (Nat.shiftRight atIndex lenSize) fun start =>
        (List.range count).map fun j => elems (Nat.add start j)

theorem lowerDagPickedF {mask top goal fuel count : Nat} {stock : List Nat}
    {bounds : List ReplayBound} {picks : Nat → List Nat}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hp : mask = 2 ^ (top + 1) - 1) (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefPermF mask goal top count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeWithF mask goal (pickedBounds bounds (picks i))
      (dagTraceF mask stock fuel forest)
      (dagRefPermF mask goal top count (dagTraceF mask stock fuel forest) links) i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr, dagCheckRootsF_eq hgoals] at hroots
  rw [htr] at hnodes
  refine lowerDagWithPicks (picked := fun i => pickedBounds bounds (picks i))
    (permRefTransfers hp _ _) hgm hgnz hcs snd hknown hsub ?_ ?_ hroots ?_
  · intro i b hb; exact hknown b (memPickedBounds hb)
  · intro i b hb; exact hsub b (memPickedBounds hb)
  · intro i hlo hhi
    have hg : ∀ b ∈ pickedBounds bounds (picks i), canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 :=
      fun b hb => hgoals b (memPickedBounds hb)
    simpa only [dagCheckNodeWithF_eq hg] using hnodes i hlo hhi



def oracleChildren (mask goal : Nat) (rule : Nat → ReplayState → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          rule tok ch))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

def packPairColors (a b c d : Bool) : Nat :=
  Bool.rec 0 1 a + Bool.rec 0 2 b + Bool.rec 0 4 c + Bool.rec 0 8 d

def pairColors (x y rows : Nat) : Nat :=
  forceW (Nat.land rows x) fun hi =>
  forceW (Nat.xor rows hi) fun lo =>
  forceW (Nat.land lo y) fun loHi =>
  forceW (Nat.land hi y) fun hiHi =>
    packPairColors (Nat.blt 0 (Nat.xor lo loHi)) (Nat.blt 0 loHi)
      (Nat.blt 0 (Nat.xor hi hiHi)) (Nat.blt 0 hiHi)

def clashLeaf (p n : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff53070000ffffffffffffffffffffffffffffffffffffffffffffffffffff0753ffff0000ffffffffffffffffffffffffffffffffffffffffffffffff5555055151050000ffffffffffffffffffffffffffffffffffffffffffff7035ffffffffffff0000ffffffffffffffffffffffffffffffffffffffff33333031ffffffff13030000ffffffffffffffffffffffffffffffffffff7777ffff7035ffff0753ffff0000ffffffffffffffffffffffffffffffff35703570313030301550055011000000ffffffffffffffffffffffffffff3570ffffffffffffffffffffffffffff0000ffffffffffffffffffffffff77773570ffffffffffffffffffffffff53070000ffffffffffffffffffff3333ffff3130ffffffffffffffffffff0313ffff0000ffffffffffffffff7035303170353030ffffffffffffffff5015001150050000ffffffffffff5555ffffffffffff1550ffffffffffff5015ffffffffffff0000ffffffff07530551ffffffff07530550ffffffff03130011ffffffff03030000ffff5307ffff5105ffff1303ffff1100ffff5307ffff5005ffff0303ffff00000000000000000000000000000000000000000000000000000000000000000000 (16 * (p + 16 * n))) 65535

def pairClashes (x y : Nat) (ws : List Nat) : Nat → Nat → Nat :=
  List.rec
    (fun p n => clashLeaf (pairColors x y p) (pairColors x y n))
    (fun w _ rest p n =>
      Bool.rec (Bool.rec
        (forceW (Nat.land p w) fun ph => forceW (Nat.land n w) fun nh =>
          Nat.lor (rest ph nh) (rest (Nat.xor p ph) (Nat.xor n nh)))
        0 (Nat.beq n 0)) 0 (Nat.beq p 0)) ws

def clashFlag (word op keep : Nat) : Bool :=
  Bool.rec false (word.testBit (4 * op + keep))
    (Bool.rec false (Nat.blt keep 4) (Nat.blt op 4))

def clashChildren (mask goal : Nat) (rule : Nat → ReplayState → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            forceW (pairClashes x y (dropValF true x (dropValF true y ws))
              (Nat.land mask goal) (Nat.land mask (Nat.xor mask goal))) fun clash =>
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (Bool.rec (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          rule tok ch)) true (clashFlag clash op keep))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)


theorem fpDagPartPair {ws : List Nat} {p n r s : Nat}
    (hp : p.testBit r = true) (hn : n.testBit s = true)
    (hws : ∀ w ∈ ws, w.testBit r = w.testBit s) : dagPart ws p n = false := by
  induction ws generalizing p n with
  | nil =>
    have p0 : Nat.beq p 0 = false := beq_false_ne (by rintro rfl; simp at hp)
    have n0 : Nat.beq n 0 = false := beq_false_ne (by rintro rfl; simp at hn)
    change (Nat.beq p 0 || Nat.beq n 0) = false
    rw [p0,n0]; rfl
  | cons w ws ih =>
    have p0 : Nat.beq p 0 = false := beq_false_ne (by rintro rfl; simp at hp)
    have n0 : Nat.beq n 0 = false := beq_false_ne (by rintro rfl; simp at hn)
    have same := hws w List.mem_cons_self
    have rest : ∀ w' ∈ ws, w'.testBit r = w'.testBit s :=
      fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')
    change ((Nat.beq p 0 || Nat.beq n 0) ||
      forceW (p &&& w) (fun up => forceW (n &&& w) (fun down =>
        dagPart ws up down && forceW (p ^^^ up) (fun offP =>
          forceW (n ^^^ down) (dagPart ws offP))))) = false
    simp only [p0,n0,Bool.false_or,forceW_eq,Bool.and_eq_false_iff]
    cases hw : w.testBit r
    · right
      exact ih (by simp [Nat.testBit_xor,Nat.testBit_and,hp,hw])
        (by simp [Nat.testBit_xor,Nat.testBit_and,hn,← same,hw]) rest
    · left
      exact ih (by simp [Nat.testBit_and,hp,hw]) (by simp [Nat.testBit_and,hn,← same,hw]) rest

theorem fpBitExists {w : Nat} (h : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! all
  apply h
  apply Nat.eq_of_testBit_eq
  intro r
  simp [all r]

theorem packPairColors_small : ∀ a b c d, packPairColors a b c d < 16 := by decide +kernel

theorem packPairColors_bit : ∀ a b c d (i : Fin 4),
    (packPairColors a b c d).testBit i.val = [a,b,c,d][i.val]! := by decide +kernel

def pairSelect (u w : Nat) (high : Bool) : Nat :=
  Bool.rec (u ^^^ (u &&& w)) (u &&& w) high

def pairRows (x y u : Nat) (i : Fin 4) : Nat :=
  pairSelect (pairSelect u x (i.val.testBit 1)) y (i.val.testBit 0)

theorem pairColors_small (x y u : Nat) : pairColors x y u < 16 := by
  simp only [pairColors, forceW_eq]
  exact packPairColors_small _ _ _ _

theorem pairColors_bit (x y u : Nat) (i : Fin 4) :
    (pairColors x y u).testBit i.val = Nat.blt 0 (pairRows x y u i) := by
  simp only [pairColors, forceW_eq, packPairColors_bit]
  fin_cases i <;> rfl

theorem pairSelect_bits {u w r : Nat} {high : Bool}
    (h : (pairSelect u w high).testBit r = true) :
    u.testBit r = true ∧ w.testBit r = high := by
  cases high
  · exact offBits h
  · change (u &&& w).testBit r = true at h
    simpa only [Nat.testBit_and, Bool.and_eq_true] using h

def pairPattern (x y r : Nat) (i : Fin 4) : Prop :=
  x.testBit r = i.val.testBit 1 ∧ y.testBit r = i.val.testBit 0

theorem pairColor_exists {x y u : Nat} {i : Fin 4}
    (h : (pairColors x y u).testBit i.val = true) :
    ∃ r, u.testBit r = true ∧ pairPattern x y r i := by
  rw [pairColors_bit, Nat.blt_eq] at h
  obtain ⟨r, hr⟩ := fpBitExists (Nat.ne_of_gt h)
  have hb := pairSelect_bits hr
  have ha := pairSelect_bits hb.1
  exact ⟨r,ha.1,ha.2,hb.2⟩

def pairGate (op : Nat) (x y : Bool) : Bool :=
  Bool.rec (Bool.rec (Bool.rec ((!x) && y) (x && !y) (Nat.beq op 2))
    (x || y) (Nat.beq op 1)) (x && y) (Nat.beq op 0)

def pairToken (i j : Fin 4) (t : Fin 16) : Bool :=
  let ix := i.val.testBit 1
  let iy := i.val.testBit 0
  let jx := j.val.testBit 1
  let jy := j.val.testBit 0
  (pairGate (t.val >>> 2) ix iy == pairGate (t.val >>> 2) jx jy) &&
    ((!t.val.testBit 0 || ix == jx) && (!t.val.testBit 1 || iy == jy))

def clashKind (i j : Fin 4) : Nat :=
  (0xffff3030055011003030ffff0011500505500011ffff0303110050050303ffff >>> (16 * (4 * i.val + j.val))) &&& 65535

theorem clashKind_ok : ∀ (i j : Fin 4) (t : Fin 16),
    (clashKind i j).testBit t.val = pairToken i j t := by decide +kernel

def clashWords (p n : Fin 16) : List (Fin 4 × Fin 4) :=
  ((List.finRange 4).flatMap fun i => (List.finRange 4).map fun j => (i,j)).filter
    (fun (i,j) => p.val.testBit i.val && n.val.testBit j.val)

def clashJoin (p n : Fin 16) : Nat :=
  ((clashWords p n).map fun (i,j) => clashKind i j).foldr Nat.lor 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem clashLeaf_eq : ∀ p n : Fin 16, clashLeaf p.val n.val = clashJoin p n := by decide +kernel

theorem clashFold {words : List Nat} {bit : Nat}
    (h : (words.foldr Nat.lor 0).testBit bit = true) : ∃ w ∈ words, w.testBit bit = true := by
  induction words with
  | nil => simp at h
  | cons w words ih =>
    change (w ||| words.foldr Nat.lor 0).testBit bit = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨w,List.mem_cons_self,h⟩
    · obtain ⟨v,hv,ht⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,ht⟩

theorem clashLeaf_valid (p n : Fin 16) (t : Fin 16)
    (h : (clashLeaf p.val n.val).testBit t.val = true) :
    ∃ i j : Fin 4, p.val.testBit i.val = true ∧ n.val.testBit j.val = true ∧ pairToken i j t = true := by
  rw [clashLeaf_eq] at h
  obtain ⟨word,hw,hwbit⟩ := clashFold h
  obtain ⟨⟨i,j⟩,hm,he⟩ := List.mem_map.mp hw
  have hb := (List.mem_filter.mp hm).2
  rw [Bool.and_eq_true] at hb
  subst word
  rw [clashKind_ok] at hwbit
  exact ⟨i,j,hb.1,hb.2,hwbit⟩

def pairClashWitness (x y p n : Nat) (ws : List Nat) (t : Fin 16) : Prop :=
  ∃ r s i j, p.testBit r = true ∧ n.testBit s = true ∧ pairPattern x y r i ∧ pairPattern x y s j ∧
    pairToken i j t = true ∧ ∀ w ∈ ws, w.testBit r = w.testBit s

theorem pairClashes_valid {x y p n : Nat} {ws : List Nat} {t : Fin 16}
    (hit : (pairClashes x y ws p n).testBit t.val = true) : pairClashWitness x y p n ws t := by
  induction ws generalizing p n with
  | nil =>
    change (clashLeaf (pairColors x y p) (pairColors x y n)).testBit t.val = true at hit
    obtain ⟨i,j,hi,hj,hij⟩ := clashLeaf_valid ⟨_,pairColors_small x y p⟩ ⟨_,pairColors_small x y n⟩ t hit
    obtain ⟨r,hr,hx⟩ := pairColor_exists hi
    obtain ⟨s,hs,hy⟩ := pairColor_exists hj
    exact ⟨r,s,i,j,hr,hs,hx,hy,hij,by simp⟩
  | cons w ws ih =>
    change (Bool.rec (motive := fun _ => Nat) (Bool.rec
      (forceW (p &&& w) fun ph => forceW (n &&& w) fun nh =>
        pairClashes x y ws ph nh ||| pairClashes x y ws (p ^^^ ph) (n ^^^ nh))
      0 (Nat.beq n 0)) 0 (Nat.beq p 0)).testBit t.val = true at hit
    simp only [forceW_eq] at hit
    cases hp : Nat.beq p 0 <;> cases hn : Nat.beq n 0 <;> simp [hp,hn] at hit
    rcases hit with on | off
    · obtain ⟨r,s,i,j,hr,hs,hx,hy,hij,hw⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hr hs
      refine ⟨r,s,i,j,hr.1,hs.1,hx,hy,hij,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [hr.2,hs.2]
      · exact hw v hv
    · obtain ⟨r,s,i,j,hr,hs,hx,hy,hij,hw⟩ := ih off
      have hr' := offBits hr
      have hs' := offBits hs
      refine ⟨r,s,i,j,hr'.1,hs'.1,hx,hy,hij,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [hr'.2,hs'.2]
      · exact hw v hv

theorem clashToken_fields : ∀ op keep : Fin 4,
    ((4 * op.val + keep.val) >>> 2) = op.val ∧
    (4 * op.val + keep.val).testBit 0 = Nat.beq (keep.val &&& 1) 1 ∧
    (4 * op.val + keep.val).testBit 1 = Nat.beq ((keep.val >>> 1) &&& 1) 1 := by
  decide +kernel

theorem pairBool_eq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp_all

def pairRaw (m op x y : Nat) : Nat :=
  Bool.rec (Bool.rec (Bool.rec ((m ^^^ x) &&& y) (x &&& (m ^^^ y)) (Nat.beq op 2))
    (x ||| y) (Nat.beq op 1)) (x &&& y) (Nat.beq op 0)

theorem pairBin (m op x y : Nat) : binOpF m op x y = canonF m (pairRaw m op x y) := by
  unfold binOpF pairRaw
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

theorem pairRaw_at {m r : Nat} (hm : m.testBit r = true) (op x y : Nat) :
    (pairRaw m op x y).testBit r = pairGate op (x.testBit r) (y.testBit r) := by
  unfold pairRaw pairGate
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;>
    simp [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hm]

theorem pairCanon_agree {m v r s : Nat} (hr : m.testBit r = true) (hs : m.testBit s = true)
    (h : v.testBit r = v.testBit s) : (canonF m v).testBit r = (canonF m v).testBit s := by
  have hv : (v &&& m).testBit r = (v &&& m).testBit s := by simp [Nat.testBit_and,hr,hs,h]
  unfold canonF
  dsimp only
  cases Nat.beq (v &&& m) 0 <;> cases Nat.beq (v &&& m) m <;>
    cases Nat.blt (v &&& m) (m ^^^ (v &&& m)) <;> simp [Nat.testBit_xor,hr,hs,hv]

theorem pairClash_close {m g x y op keep f : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)}
    (hit : clashFlag (pairClashes x y (dropValF true x (dropValF true y ws))
       (m &&& g) (m &&& (m ^^^ g))) op keep = true) :
    dagLocalF m g [] (f, insertSortedF (binOpF m op x y)
      (dropValF (Bool.rec true false (Nat.beq (keep &&& 1) 1)) x
        (dropValF (Bool.rec true false (Nat.beq ((keep >>> 1) &&& 1) 1)) y ws)), hist) = true := by
  unfold clashFlag at hit
  cases ho : Nat.blt op 4 <;> cases hk : Nat.blt keep 4 <;> simp [ho,hk] at hit
  have hOp := Nat.blt_eq.mp ho
  have hKeep := Nat.blt_eq.mp hk
  have fields := clashToken_fields ⟨op,hOp⟩ ⟨keep,hKeep⟩
  have ht : 4 * op + keep < 16 := by omega
  obtain ⟨r,s,i,j,hr,hs,hi,hj,hij,hrest⟩ := pairClashes_valid (t := ⟨_,ht⟩) hit
  rw [Nat.testBit_and, Bool.and_eq_true] at hr hs
  have hGate := hij
  simp only [pairToken, Bool.and_eq_true] at hGate
  have sameInput : pairGate op (x.testBit r) (y.testBit r) = pairGate op (x.testBit s) (y.testBit s) := by
    rw [hi.1,hi.2,hj.1,hj.2]
    apply pairBool_eq
    simpa only [fields.1] using hGate.1
  have zx : (binOpF m op x y).testBit r = (binOpF m op x y).testBit s := by
    rw [pairBin]
    apply pairCanon_agree hr.1 hs.1
    rw [pairRaw_at hr.1, pairRaw_at hs.1]
    exact sameInput
  have hx : Nat.beq (keep &&& 1) 1 = true → x.testBit r = x.testBit s := by
    intro hx
    have hx' : (4 * op + keep).testBit 0 = true := fields.2.1.trans hx
    rw [hi.1,hj.1]
    have rule : (!(4 * op + keep).testBit 0 || (i.val.testBit 1 == j.val.testBit 1)) = true := hGate.2.1
    exact pairBool_eq (by simpa only [hx', Bool.not_true, Bool.false_or] using rule)
  have hy : Nat.beq ((keep >>> 1) &&& 1) 1 = true → y.testBit r = y.testBit s := by
    intro hy
    have hy' : (4 * op + keep).testBit 1 = true := fields.2.2.trans hy
    rw [hi.2,hj.2]
    have rule : (!(4 * op + keep).testBit 1 || (i.val.testBit 0 == j.val.testBit 0)) = true := hGate.2.2
    exact pairBool_eq (by simpa only [hy', Bool.not_true, Bool.false_or] using rule)
  let ka := Nat.beq (keep &&& 1) 1
  let kb := Nat.beq ((keep >>> 1) &&& 1) 1
  let bank := insertSortedF (binOpF m op x y)
    (dropValF (Bool.rec true false ka) x (dropValF (Bool.rec true false kb) y ws))
  have agree : ∀ w ∈ bank, w.testBit r = w.testBit s := by
    intro w hw
    change w ∈ insertSortedF (binOpF m op x y) _ at hw
    rw [insertSortedF_eq,insertSorted_mem] at hw
    rcases hw with heq | hw
    · rw [heq]; exact zx
    · rw [dropValF_eq,dropVal_mem] at hw
      have hyMem := hw.1
      rw [dropValF_eq,dropVal_mem] at hyMem
      by_cases ex : w = x
      · have kept : ka = true := by
          cases h : ka
          · exact False.elim (hw.2 (by rw [h]) ex)
          · rfl
        rw [ex]; exact hx kept
      by_cases ey : w = y
      · have kept : kb = true := by
          cases h : kb
          · exact False.elim (hyMem.2 (by rw [h]) ey)
          · rfl
        rw [ey]; exact hy kept
      apply hrest w
      rw [dropValF_eq,dropVal_mem,dropValF_eq,dropVal_mem]
      exact ⟨⟨hyMem.1,fun _ => ey⟩,fun _ => ex⟩
  change dagLocalF m g [] (f,bank,hist) = true
  have part : dagPartF bank g (Nat.xor m g) = false := by
    rw [dagPartF_eq]
    exact fpDagPartPair hr.2 hs.2 agree
  unfold dagLocalF
  dsimp only
  rw [part]
  cases Nat.blt (Nat.add f 1) (lenN bank) <;> rfl

theorem clashEarly_eq {m g x y op keep f : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)}
    (rule : Nat → ReplayState → Bool)
    (closed : ∀ t st, dagLocalF m g [] st = true → rule t st = true) (tok : Nat) :
    let ch : ReplayState := (f, insertSortedF (binOpF m op x y)
      (dropValF (Bool.rec true false (Nat.beq (Nat.land keep 1) 1)) x
        (dropValF (Bool.rec true false (Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1)) y ws)), hist)
    Bool.rec (rule tok ch) true (clashFlag (pairClashes x y (dropValF true x (dropValF true y ws))
      (Nat.land m g) (Nat.land m (Nat.xor m g))) op keep) = rule tok ch := by
  dsimp only
  cases hit : clashFlag (pairClashes x y (dropValF true x (dropValF true y ws))
      (Nat.land m g) (Nat.land m (Nat.xor m g))) op keep
  · rfl
  · exact (closed _ _ (pairClash_close hit)).symm

theorem clashChildren_eq (m g : Nat) (rule : Nat → ReplayState → Bool) (st : ReplayState)
    (closed : ∀ t s, dagLocalF m g [] s = true → rule t s = true) :
    clashChildren m g rule st = oracleChildren m g rule st := by
  rcases st with ⟨f,ws,hist⟩
  simp only [clashChildren, oracleChildren, forceW_eq, forceWs_eq, clashEarly_eq rule closed]


theorem simple_or (m g : Nat) (bounds : List ReplayBound) (ch : ReplayState) :
    dagLocalF m g bounds ch = (dagLocalF m g [] ch || knownClosesF bounds ch) := by
  rcases ch with ⟨fuel, ws, hist⟩
  unfold dagLocalF
  dsimp only
  cases Nat.blt (Nat.add fuel 1) (lenN ws) <;> cases dagPartF ws g (Nat.xor m g) <;> rfl

def withPickedBounds (bounds : List ReplayBound) : List Nat → (List ReplayBound → Bool) → Bool
  | [], k => k []
  | j :: rest, k =>
    match bounds[j]? with
    | none => withPickedBounds bounds rest k
    | some b => withPickedBounds bounds rest (fun bs => k (b :: bs))

theorem withPickedBounds_eq (bounds : List ReplayBound) (picks : List Nat)
    (k : List ReplayBound → Bool) :
    withPickedBounds bounds picks k = k (pickedBounds bounds picks) := by
  induction picks generalizing k with
  | nil => rfl
  | cons j rest ih =>
    unfold withPickedBounds
    cases h : bounds[j]? <;> simp [pickedBounds, h, ih]


def forceHistory : List (Nat × Nat × Nat) → (List (Nat × Nat × Nat) → Bool) → Bool
  | [], k => k []
  | (w,x,y) :: tail, k => forceW w fun v => forceW x fun a => forceW y fun b =>
      forceHistory tail fun rest => k ((v,a,b) :: rest)

theorem forceHistory_eq (ht : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) :
    forceHistory ht k = k ht := by
  induction ht generalizing k with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨w,x,y⟩
    simp only [forceHistory, forceW_eq, ih]

theorem fixedImageDrop {f : Nat → Nat} {P : Nat → Prop} {S : Finset Nat} {x : Nat}
    (hinj : ∀ {a b}, P a → P b → f a = f b → a = b)
    (hS : ∀ y ∈ S, P y) (hx : P x) (d : Bool) :
    (dropIf d x S).image f = dropIf d (f x) (S.image f) := by
  cases d
  · rfl
  · simp only [dropIf, ite_true]
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨v, ⟨hne, hmem⟩, rfl⟩
      exact ⟨fun h => hne (hinj (hS _ hmem) hx h), v, hmem, rfl⟩
    · rintro ⟨hne, v, hmem, rfl⟩
      exact ⟨v, ⟨fun h => hne (congrArg f h), hmem⟩, rfl⟩

theorem liveByNormalizedMap {f : Nat → Nat} {P : Nat → Prop} {mask goal k : Nat}
    (hzero : f 0 = 0) (hzP : P 0) (hgoal : f goal = goal)
    (hinj : ∀ {a b}, P a → P b → f a = f b → a = b)
    (hP : ∀ op a b, P (binOp mask op a b))
    (hgate : ∀ op a b, f (binOp mask op a b) = 0 ∨ f (binOp mask op a b) = f a ∨
      f (binOp mask op a b) = f b ∨ ∃ op' < 4, f (binOp mask op a b) = binOp mask op' (f a) (f b))
    {S : Finset Nat} (hLive : LiveBin mask goal k S) (hS : ∀ w ∈ S, P w) :
    LiveBin mask goal k (S.image f) := by
  induction hLive with
  | done => simpa only [Finset.image_singleton, hgoal] using (LiveBin.done (mask := mask) (goal := goal))
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    let v := binOp mask op a b
    have hpv : P v := hP op a b
    have hz' : f v ≠ 0 := fun h => hz (hinj hpv hzP (h.trans hzero.symm))
    have hf' : f v ∉ S.image f := by
      rintro h
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h
      have eq : w = v := hinj (hS _ hw) hpv he
      have hvS : v ∈ S := eq ▸ hw
      exact hf hvS
    have hfa := Finset.mem_image_of_mem f ha
    have hfb := Finset.mem_image_of_mem f hb
    rcases hgate op a b with h | h | h | ⟨op', hop', heq⟩
    · exact (hz' h).elim
    · exact (hf' (h ▸ hfa)).elim
    · exact (hf' (h ▸ hfb)).elim
    · refine LiveBin.step hfa hfb (fun h => hab (hinj (hS a ha) (hS b hb) h))
        (fun h => ha0 (hinj (hS a ha) hzP (h.trans hzero.symm)))
        (fun h => hb0 (hinj (hS b hb) hzP (h.trans hzero.symm))) hop'
        (heq ▸ hz') (heq ▸ hf') keepA keepB ?_
      have small : ∀ y ∈ dropIf (!keepB) b S, P y :=
        fun y hy => hS y (dropIf_subset _ _ _ hy)
      have inter := fixedImageDrop hinj small (hS _ ha) (!keepA)
      have inner := fixedImageDrop hinj hS (hS _ hb) (!keepB)
      have htail := ih (by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hpv
        · exact small _ (dropIf_subset _ _ _ hy))
      simpa only [Finset.image_insert, inter, inner, heq] using htail

theorem doubleSelect64 (rows : List Nat) (hlen : rows.length = 64)
    (hback : ∀ i : Fin 64, (rows[i.val]?).bind (fun j => rows[j]?) = some i.val)
    (w : Nat) : selectRows (selectRows w rows) rows = w &&& fullMask := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [selectRows_testBit, Nat.testBit_and]
  have hm : fullMask.testBit i = decide (i < 64) := by
    change (2 ^ 64 - 1 : Nat).testBit i = _
    rw [Nat.testBit_two_pow_sub_one]
  rw [hm]
  by_cases hi : i < 64
  · have hb := hback ⟨i, hi⟩
    change (rows[i]?).bind (fun j => rows[j]?) = some i at hb
    cases hj : rows[i]? with
    | none => simp [hj] at hb
    | some j =>
      simp only [hj, Option.bind_some] at hb
      simp [selectRows_testBit, hb, hi]
  · have hnone : rows[i]? = none := List.getElem?_eq_none (by omega)
    simp [hnone, hi]

theorem normalizedRowGate {rows : List Nat} {m : Nat} (hm : selectRows m rows = m) (op a b : Nat) :
    rowProjection rows m (binOp m op a b) = 0 ∨
    rowProjection rows m (binOp m op a b) = rowProjection rows m a ∨
    rowProjection rows m (binOp m op a b) = rowProjection rows m b ∨
    ∃ op' < 4, rowProjection rows m (binOp m op a b) = binOp m op' (rowProjection rows m a) (rowProjection rows m b) := by
  have hs := canon_sub_binOp (op := op) (a := selectRows a rows) (b := selectRows b rows) (masked_self m)
  rw [binOp_canon, ← rowProjection_op hm] at hs
  exact hs

theorem normalizedLive64 {rows : List Nat} (hlen : rows.length = 64)
    (hback : ∀ i : Fin 64, (rows[i.val]?).bind (fun j => rows[j]?) = some i.val)
    (hm : selectRows fullMask rows = fullMask) {goal k : Nat} {S : Finset Nat}
    (hgoal : rowProjection rows fullMask goal = goal) (hLive : LiveBin fullMask goal k S)
    (hS : ∀ w ∈ S, canon fullMask w = w) :
    LiveBin fullMask goal k (S.image (rowProjection rows fullMask)) := by
  let f := rowProjection rows fullMask
  have hinv (w : Nat) : f (f w) = canon fullMask w := by
    change rowProjection rows fullMask (canon fullMask (selectRows w rows)) = _
    rw [rowProjection_canon hm]
    change canon fullMask (selectRows (selectRows w rows) rows) = _
    rw [doubleSelect64 rows hlen hback, canon_land]
  apply liveByNormalizedMap (P := fun w => canon fullMask w = w)
    (rowProjection_zero rows fullMask) (canon_zero _) hgoal ?_ (binOp_canon _) (normalizedRowGate hm) hLive hS
  intro a b ha hb he
  change f a = f b at he
  simpa only [hinv, ha, hb] using congrArg f he

def dualRows (_ : Nat) : List Nat := [63, 61, 62, 60, 59, 57, 58, 56, 55, 53, 54, 52, 51, 49, 50, 48, 47, 45, 46, 44, 43, 41, 42, 40, 39, 37, 38, 36, 35, 33, 34, 32, 31, 29, 30, 28, 27, 25, 26, 24, 23, 21, 22, 20, 19, 17, 18, 16, 15, 13, 14, 12, 11, 9, 10, 8, 7, 5, 6, 4, 3, 1, 2, 0]

theorem dualRows_len (tag : Nat) : (dualRows tag).length = 64 := by
  unfold dualRows; decide +kernel

theorem dualRows_inv (tag : Nat) :
    ∀ i : Fin 64, ((dualRows tag)[i.val]?).bind (fun j => (dualRows tag)[j]?) = some i.val := by
  unfold dualRows; decide +kernel

theorem dualRows_mask (tag : Nat) : selectRows fullMask (dualRows tag) = fullMask := by
  unfold dualRows; decide +kernel


abbrev LaneStep := Nat × Nat × Nat × Nat

def laneMove (s : LaneStep) (w : Nat) : Nat :=
  (w &&& s.2.1) ||| ((w >>> s.1) &&& s.2.2.1) ||| ((w <<< s.1) &&& s.2.2.2)

def laneSlots (s : LaneStep) (i : Nat) : List Nat :=
  (if s.2.1.testBit i then [i] else []) ++
  (if s.2.2.1.testBit i then [s.1+i] else []) ++
  (if s.2.2.2.testBit i && decide (s.1 ≤ i) then [i-s.1] else [])

theorem laneMove_bit (s : LaneStep) (w i : Nat) :
    (laneMove s w).testBit i = (laneSlots s i).any w.testBit := by
  simp only [laneMove, laneSlots, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, List.any_append]
  cases e1 : s.2.1.testBit i <;> cases e2 : s.2.2.1.testBit i <;>
    cases e3 : s.2.2.2.testBit i <;> by_cases h : s.1 ≤ i <;> simp [h]

def applyLanes : List LaneStep → Nat → Nat
  | [], w => w
  | s :: ss, w => forceW (applyLanes ss w) (laneMove s)

def traceLanes : List LaneStep → Nat → List Nat
  | [], i => [i]
  | s :: ss, i => (laneSlots s i).flatMap (traceLanes ss)

theorem applyLanes_bit (ss : List LaneStep) (w i : Nat) :
    (applyLanes ss w).testBit i = (traceLanes ss i).any w.testBit := by
  induction ss generalizing i with
  | nil => simp [applyLanes, traceLanes]
  | cons s ss ih =>
    simp only [applyLanes, forceW_eq, laneMove_bit, traceLanes, List.any_flatMap]
    exact congrArg (List.any (laneSlots s i)) (funext (fun j => ih j))

def dualLanes (_ : Nat) : List LaneStep := [(0x1, 0x9999999999999999, 0x2222222222222222, 0x4444444444444444), (0x1, 0x0, 0x5555555555555555, 0xaaaaaaaaaaaaaaaa), (0x2, 0x0, 0x3333333333333333, 0xcccccccccccccccc), (0x4, 0x0, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0f0f0f0), (0x8, 0x0, 0xff00ff00ff00ff, 0xff00ff00ff00ff00), (0x10, 0x0, 0xffff0000ffff, 0xffff0000ffff0000), (0x20, 0x0, 0xffffffff, 0xffffffff00000000)]

theorem dualLanes_rows (tag : Nat) : ∀ i : Fin 64,
    traceLanes (dualLanes tag) i.val = ((dualRows tag)[i.val]?).toList := by
  unfold dualLanes dualRows; decide +kernel

def fastDual (tag w : Nat) : Nat := canon fullMask (applyLanes (dualLanes tag) w)

theorem fastDual_eq (tag : Nat) : fastDual tag = rowProjection (dualRows tag) fullMask := by
  funext w
  unfold fastDual rowProjection
  rw [← canon_land fullMask (applyLanes (dualLanes tag) w)]
  congr 1; apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, applyLanes_bit, selectRows_testBit]
  have hm : fullMask.testBit i = decide (i < 64) := Nat.testBit_two_pow_sub_one 64 i
  rw [hm]
  by_cases hi : i < 64
  · rw [dualLanes_rows tag ⟨i,hi⟩]
    cases (dualRows tag)[i]? <;> simp [hi]
  · have hn : (dualRows tag)[i]? = none := List.getElem?_eq_none (by rw [dualRows_len]; omega)
    simp [hn, hi]

def sameMovedBank (f : Nat → Nat) (saved current : List Nat) : Bool :=
  let mapped := current.map f
  allN (fun w => memN w mapped) saved && allN (fun w => memN w saved) mapped

theorem sameMovedBank_spec {f : Nat → Nat} {saved current : List Nat}
    (h : sameMovedBank f saved current = true) : current.toFinset.image f = saved.toFinset := by
  simp only [sameMovedBank, Bool.and_eq_true, allN_eq, List.all_eq_true, memN_eq, List.contains_iff_mem] at h
  ext w
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (h.2 _ (List.mem_map.mpr ⟨v, List.mem_toFinset.mp hv, rfl⟩))
  · intro hx
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp (h.1 _ (List.mem_toFinset.mp hx))
    exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, eq⟩


theorem knownOne {b : ReplayBound} (ch : ReplayState) {bs : List ReplayBound}
    (hb : b ∈ bs) (ok : boundClosesF ch b = true) : knownClosesF bs ch = true := by
  induction bs with
  | nil => simp at hb
  | cons x xs ih =>
    change Bool.rec (knownClosesF xs ch) true (boundClosesF ch x) = true
    rcases List.mem_cons.mp hb with rfl | hs
    · rw [ok]
    · rw [ih hs]; cases boundClosesF ch x <;> rfl

def selectedCut (bs : List ReplayBound) (j : Option Nat) (ch : ReplayState) : Bool :=
  match j with
  | none => false
  | some i => match bs[i]? with
    | none => false
    | some b => boundClosesF ch b

theorem selectedCut_covers (bs : List ReplayBound) (j : Option Nat) (ch : ReplayState)
    (h : selectedCut bs j ch = true) : knownClosesF bs ch = true := by
  cases j with
  | none => contradiction
  | some i =>
    cases he : bs[i]? with
    | none => simp [selectedCut, he] at h
    | some b =>
      exact knownOne ch (List.mem_of_getElem? he) (by simpa [selectedCut, he] using h)

def routeMix (x : Nat) : Nat :=
  forceW (((x ^^^ (x >>> 16)) * 0x85ebca6b) &&& 0xffffffff) fun y =>
    forceW (((y ^^^ (y >>> 13)) * 0xc2b2ae35) &&& 0xffffffff) fun z => z ^^^ (z >>> 16)

def routeLookup (m seed width cells tok : Nat) : Option Nat :=
  forceW (routeMix (tok + (seed <<< 11))) fun h =>
    let read := fun i => cells >>> (width * (i % m))
    some (((read h) ^^^ (read (h >>> 11)) ^^^ (read (h >>> 21))) &&& ((1 <<< width)-1))

def withRouter (descriptor deck : Nat → Nat) (i : Nat) (k : (Nat → Option Nat) → Bool) : Bool :=
  forceW (descriptor i) fun h =>
    if h = 0 then k (fun _ => some 0) else
    forceW (h &&& 7) fun width => forceW ((h >>> 3) &&& 255) fun m =>
      forceW ((h >>> 11) &&& 31) fun seed =>
        forceW (((deck (i >>> 5)) >>> (h >>> 16)) &&& ((1 <<< (m*width))-1)) fun cells =>
          k (routeLookup m seed width cells)

def thinChild (bs : List ReplayBound) (hint : Nat → Option Nat)
    (ref : Nat → ReplayState → Bool) (tok : Nat) (ch : ReplayState) : Bool :=
  Bool.rec (Bool.rec (knownClosesF bs ch) true (ref tok ch)) true (selectedCut bs (hint tok) ch)

theorem replayRec_mono (test : Bool) {a b c d : Bool}
    (left : a = true → b = true) (right : c = true → d = true) :
    Bool.rec a c test = true → Bool.rec b d test = true := by
  cases test
  · exact left
  · exact right

theorem replayAnd_mono {a b c d : Bool} (left : a = true → b = true) (right : c = true → d = true) :
    Bool.rec false c a = true → Bool.rec false d b = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

def replayRange (steps : Nat) (f : Nat → Bool) (lo hi : Nat) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let mid := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next mid b) (next a mid)) (f a) (Nat.beq a mid))
        (Nat.blt a b)) steps) lo hi

theorem replayRange_mono (steps : Nat) {a b : Nat} {f g : Nat → Bool}
    (point : ∀ i, f i = true → g i = true) :
    replayRange steps f a b = true → replayRange steps g a b = true := by
  induction steps generalizing a b with
  | zero => exact id
  | succ n ih =>
    change Bool.rec true (Bool.rec
      (Bool.rec false (replayRange n f ((a+b) >>> 1) b) (replayRange n f a ((a+b) >>> 1)))
      (f a) (Nat.beq a ((a+b) >>> 1))) (Nat.blt a b) = true →
      Bool.rec true (Bool.rec
      (Bool.rec false (replayRange n g ((a+b) >>> 1) b) (replayRange n g a ((a+b) >>> 1)))
      (g a) (Nat.beq a ((a+b) >>> 1))) (Nat.blt a b) = true
    exact replayRec_mono _ id (replayRec_mono _ (replayAnd_mono ih ih) (point a))

theorem replayBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (point : ∀ i, f i = true → g i = true) :
    treeBlockF lo hi f = true → treeBlockF lo hi g = true :=
  replayRange_mono (Nat.add (Nat.sub hi lo) 1) point

theorem clashChildren_mono (m g : Nat) {u v : Nat → ReplayState → Bool}
    (st : ReplayState) (point : ∀ tok ch, u tok ch = true → v tok ch = true) :
    clashChildren m g u st = true → clashChildren m g v st = true := by
  rcases st with ⟨f,ws,hist⟩
  simp only [clashChildren, forceW_eq, forceWs_eq]
  refine replayRec_mono _ ?_ id
  refine replayRec_mono _ ?_ id
  refine replayRec_mono _ id ?_
  apply replayBlock_mono; intro a
  apply replayBlock_mono; intro b
  apply replayBlock_mono; intro op
  refine replayRec_mono _ ?_ id
  refine replayRec_mono _ ?_ id
  apply replayBlock_mono; intro keep
  refine replayRec_mono _ ?_ id
  exact replayRec_mono _ (point _ _) id

theorem thinChild_sound (m g : Nat) (bs : List ReplayBound) (hint : Nat → Option Nat)
    (ref : Nat → ReplayState → Bool) (tok : Nat) (st : ReplayState)
    (ok : thinChild bs hint ref tok st = true) :
    Bool.rec (dagLocalF m g bs st) true (ref tok st) = true := by
  unfold thinChild at ok
  cases r : ref tok st
  · change dagLocalF m g bs st = true
    rw [simple_or, Bool.or_eq_true]
    right
    cases h : selectedCut bs (hint tok) st
    · simpa only [r,h] using ok
    · exact selectedCut_covers bs (hint tok) st h
  · rfl

theorem clashChildren_sound (m g : Nat) (bs : List ReplayBound) (hint : Nat → Option Nat)
    (ref : Nat → ReplayState → Bool) (st : ReplayState)
    (ok : clashChildren m g (thinChild bs hint ref) st = true) :
    dagCheckChildrenF m g bs ref st = true := by
  let v : Nat → ReplayState → Bool := fun tok ch => Bool.rec (dagLocalF m g bs ch) true (ref tok ch)
  have good : clashChildren m g v st = true :=
    clashChildren_mono m g st (thinChild_sound m g bs hint ref) ok
  have closed : ∀ tok ch, dagLocalF m g [] ch = true → v tok ch = true := by
    intro tok ch h
    dsimp only [v]
    rw [simple_or, h]
    cases ref tok ch <;> rfl
  rw [clashChildren_eq m g v st closed] at good
  exact good

def clashNode (m g : Nat) (bs : List ReplayBound) (st : Nat → Option ReplayState)
    (ref : Nat → Nat → ReplayState → Bool) (hint : Nat → Option Nat) (i : Nat) : Bool :=
  match st i with
  | none => false
  | some (fuel,ws,hist) => forceW fuel fun f => forceWs ws fun bank => forceHistory hist fun hx =>
      clashChildren m g (thinChild bs hint (ref (Nat.add i 1))) (f,bank,hx)

theorem clashNode_sound (m g : Nat) (bs : List ReplayBound) (st : Nat → Option ReplayState)
    (ref : Nat → Nat → ReplayState → Bool) (hint : Nat → Option Nat) (i : Nat)
    (ok : clashNode m g bs st ref hint i = true) : dagCheckNodeWithF m g bs st ref i = true := by
  unfold clashNode at ok
  unfold dagCheckNodeWithF
  cases h : st i with
  | none => simp [h] at ok
  | some s =>
    obtain ⟨fuel,ws,hist⟩ := s
    rw [h] at ok
    simp only [forceW_eq,forceWs_eq,forceHistory_eq] at ok
    exact clashChildren_sound m g bs hint _ _ ok

def clashRouted (m g : Nat) (bs : List ReplayBound) (st : Nat → Option ReplayState)
    (ref : Nat → Nat → ReplayState → Bool) (descriptor deck : Nat → Nat) (i : Nat) : Bool :=
  withRouter descriptor deck i fun hint => clashNode m g bs st ref hint i

theorem clashRouted_sound (m g : Nat) (bs : List ReplayBound) (st : Nat → Option ReplayState)
    (ref : Nat → Nat → ReplayState → Bool) (descriptor deck : Nat → Nat) (i : Nat)
    (ok : clashRouted m g bs st ref descriptor deck i = true) : dagCheckNodeWithF m g bs st ref i = true := by
  unfold clashRouted withRouter at ok
  simp only [forceW_eq] at ok
  split at ok <;> exact clashNode_sound m g bs st ref _ i ok


def fixedGoal : Nat := 0x11515571337377f

theorem directFacts : ∀ t : Fin 6, moveWord t.val fullMask = fullMask ∧
    moveSlot t.val 63 = 63 ∧ moveWord t.val fixedGoal = fixedGoal := by decide +kernel

theorem flippedGoal : rowProjection (dualRows 6) fullMask fixedGoal = fixedGoal := by decide +kernel

def twelveMove (t : Nat) : Nat → Nat :=
  if t < 6 then moveWord t else fun w => moveWord (t-6) (fastDual 6 w)

theorem twelveLive {t k : Nat} (ht : t < 12) {S : Finset Nat}
    (h : LiveBin fullMask fixedGoal k S) (hcan : ∀ w ∈ S, canon fullMask w = w) :
    LiveBin fullMask fixedGoal k (S.image (twelveMove t)) := by
  by_cases hp : t < 6
  · obtain ⟨hm,hi,hg⟩ := directFacts ⟨t,hp⟩
    simpa only [twelveMove, if_pos hp] using (moveLiveBin (top := 63) (by decide +kernel) hm hi hg h)
  · have hi' : t-6 < 6 := by omega
    obtain ⟨hm,hi,hg⟩ := directFacts ⟨t-6,hi'⟩
    have hflip := normalizedLive64 (dualRows_len 6) (dualRows_inv 6) (dualRows_mask 6) flippedGoal h hcan
    have both := moveLiveBin (top := 63) (by decide +kernel) hm hi hg hflip
    simpa only [twelveMove, if_neg hp, fastDual_eq, Finset.image_image, Function.comp_def] using both

def strictMovedBank (f : Nat → Nat) (saved current : List Nat) : Bool :=
  forceWs (current.map f) fun mapped => allN (fun w => memN w mapped) saved &&
    allN (fun w => memN w saved) mapped

theorem strictMovedBank_eq (f : Nat → Nat) (saved current : List Nat) :
    strictMovedBank f saved current = sameMovedBank f saved current := forceWs_eq _ _

def groupRef (n : Nat) (states : Nat → Option ReplayState) (links : Nat → Nat → Option Nat)
    (p tok : Nat) (cur : ReplayState) : Bool :=
  match links p tok with
  | none => false
  | some word => forceW word fun code =>
    let d := code >>> 4
    let t := code &&& 15
    if d < n then
      match states d with
      | none => false
      | some st => Nat.beq st.1 cur.1 &&
          (if t = 0 then eqListN st.2.1 cur.2.1
           else decide (t < 12) && allN (fun w => Nat.beq (canonF fullMask w) w) cur.2.1 &&
             strictMovedBank (twelveMove t) st.2.1 cur.2.1)
    else false

theorem groupTransfers (n : Nat) (states : Nat → Option ReplayState) (links : Nat → Nat → Option Nat) :
    RefTransfers fullMask fixedGoal n states (groupRef n states links) := by
  intro p tok cur h
  cases he : links p tok with
  | none => simp [groupRef, he] at h
  | some word =>
    let d := word >>> 4
    let t := word &&& 15
    change groupRef n states links p tok cur = true at h
    simp only [groupRef, he, forceW_eq, ← show d = word >>> 4 from rfl,
      ← show t = word &&& 15 from rfl] at h
    by_cases hd : d < n
    · simp only [if_pos hd] at h
      cases hs : states d with
      | none => simp [hs] at h
      | some st =>
        simp only [hs, Bool.and_eq_true, Nat.beq_eq] at h
        refine ⟨d, st, hd, hs, h.1, ?_⟩
        have hm := h.2
        by_cases hz : t = 0
        · simp only [if_pos hz, eqListN_eq, beq_iff_eq] at hm
          intro k hk
          rwa [hm]
        · simp only [if_neg hz, Bool.and_eq_true, decide_eq_true_eq, allN_eq, List.all_eq_true,
            Nat.beq_eq, canonF_eq, strictMovedBank_eq] at hm
          intro k hk
          rw [← sameMovedBank_spec hm.2]
          exact twelveLive hm.1.1 hk (fun w hw => hm.1.2 w (List.mem_toFinset.mp hw))
    · simp [hd] at h

theorem lowerDagGroupF {fuel count : Nat} {stock : List Nat}
    {bounds : List ReplayBound} {picks : Nat → List Nat}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked fullMask fixedGoal) (hgnz : fixedGoal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon fullMask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 fixedGoal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF fullMask fixedGoal bounds
      (groupRef count (dagTraceF fullMask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeWithF fullMask fixedGoal (pickedBounds bounds (picks i))
      (dagTraceF fullMask stock fuel forest)
      (groupRef count (dagTraceF fullMask stock fuel forest) links) i = true) :
    LowerBin fullMask stock fixedGoal (fuel + 1) := by
  have htr : dagTraceF fullMask stock fuel forest = dagTrace fullMask stock fuel forest := by
    funext i; exact dagTraceF_eq fullMask stock fuel forest i
  rw [htr, dagCheckRootsF_eq hgoals] at hroots
  rw [htr] at hnodes
  refine lowerDagWithPicks (picked := fun i => pickedBounds bounds (picks i))
    (groupTransfers _ _ _) hgm hgnz hcs snd hknown hsub ?_ ?_ hroots ?_
  · intro i b hb; exact hknown b (memPickedBounds hb)
  · intro i b hb; exact hsub b (memPickedBounds hb)
  · intro i hlo hhi
    have hg : ∀ b ∈ pickedBounds bounds (picks i), canon b.1 fixedGoal = b.2.2.2 ∧ b.2.2.2 ≠ 0 :=
      fun b hb => hgoals b (memPickedBounds hb)
    simpa only [dagCheckNodeWithF_eq hg] using hnodes i hlo hhi

def unpackRows (size word : Nat) : List Nat :=
  (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ rest v => (v &&& 63) :: rest (v >>> 6)) size) word

def projectionOK (mask cut goal smallGoal : Nat) (big small rows : List Nat) : Bool :=
  Nat.beq (selectRows mask rows) cut &&
    (big.all (fun w => availB small (rowProjection rows cut w)) &&
       Nat.beq (rowProjection rows cut goal) smallGoal)

theorem lowerByCheckedRows {mask cut goal smallGoal n : Nat} {big small : List Nat} (rows : List Nat)
    (cert : LowerBin cut small smallGoal n) (ok : projectionOK mask cut goal smallGoal big small rows = true) :
    LowerBin mask big goal n := by
  simp only [projectionOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, availB_spec] at ok
  exact lowerByRows rows ok.1 ok.2.1 ok.2.2 cert

def f_1761 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
def l_1761 : Nat → Nat → Option Nat := unpackLinksF 0x8608608608608608607e47e07e07e07e07647607607607607607606e46e06e06e06e06646606606226206205e25c15c05a15a05a05a05a05a05a05245205205205204a44a04a04624604604224014003e13e03e03a23a03a0362341340321038001 0xf54cf140ec4ce840e128dd24d828d424c64cc240bc4cb840b13cad34a818a4149c28982490188c1481208234724c6e40694c65405c3c5834542c5024492845243c2c38242c202d34253c2134183c143408100924fe3ffa3be637d233cd3fc93bb537a133952f892b85277d23783f743b60374c33402f342b302728231c1f101b0c170413000f 12 5 10 6 6
def m_1761 : Nat := 0xaaaaaaaa
def s_1761 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_1761 : Nat := 0x222222a
def bds_1761 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1761 : KnownBin bds_1761 := by
  intro b hb
  simp [bds_1761] at hb
theorem sub_1761 : ∀ b ∈ bds_1761, m_1761 &&& b.1 = b.1 := by
  intro b hb
  simp [bds_1761] at hb
theorem gl_1761 : ∀ b ∈ bds_1761, canon b.1 g_1761 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp [bds_1761] at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_1761 : dagCheckRootsF m_1761 g_1761 bds_1761 (dagRefF 64 (dagTraceF m_1761 s_1761 5 f_1761) l_1761 0) s_1761 5 = true := by decide +kernel
def node_1761 : Nat → Bool := dagCheckNodeF m_1761 g_1761 bds_1761 64 (dagTraceF m_1761 s_1761 5 f_1761) l_1761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_1761_0 : treeBlockF 0 64 node_1761 = true := by decide +kernel
theorem nc_1761 : ∀ j, 0 ≤ j → j < 64 → node_1761 j = true :=
  (certBlock nb_1761_0)
theorem lb_1761 : LowerBin m_1761 s_1761 g_1761 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1761 sub_1761 gl_1761 rc_1761 nc_1761

def f_15 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_15 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
def m_15 : Nat := 0xcccc
def s_15 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_15 : Nat := 0x44c
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by
  intro b hb
  simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, m_15 &&& b.1 = b.1 := by
  intro b hb
  simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp [bds_15] at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsF m_15 g_15 bds_15 (dagRefF 1 (dagTraceF m_15 s_15 3 f_15) l_15 0) s_15 3 = true := by decide +kernel
def node_15 : Nat → Bool := dagCheckNodeF m_15 g_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) l_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 1 node_15 = true := by decide +kernel
theorem nc_15 : ∀ j, 0 ≤ j → j < 1 → node_15 j = true :=
  (certBlock nb_15_0)
theorem lb_15 : LowerBin m_15 s_15 g_15 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_15 sub_15 gl_15 rc_15 nc_15

def m_75 : Nat := 0xc0c0c0c
def s_75 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_75 : Nat := 0x4040c
theorem lb_75 : LowerBin m_75 s_75 g_75 4 :=
  lowerByCheckedRows (unpackRows 16 0x6da0004d20002ca0000c2000) lb_15 (by decide +kernel)

def f_1745 : Nat → Nat × Nat := fun _ => (0, 0)
def l_1745 : Nat → Nat → Option Nat := fun _ _ => none
def m_1745 : Nat := 0xf0f0f0f
def s_1745 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_1745 : Nat := 0x307070f
def bds_1745 : List (Nat × List Nat × Nat × Nat) := [(m_75, s_75, 4, g_75)]
theorem kn_1745 : KnownBin bds_1745 := by
  intro b hb
  simp only [bds_1745, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact lb_75
theorem sub_1745 : ∀ b ∈ bds_1745, m_1745 &&& b.1 = b.1 := by
  intro b hb
  simp only [bds_1745, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
theorem gl_1745 : ∀ b ∈ bds_1745, canon b.1 g_1745 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp only [bds_1745, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_1745 : dagCheckRootsF m_1745 g_1745 bds_1745 (dagRefF 0 (dagTraceF m_1745 s_1745 4 f_1745) l_1745 0) s_1745 4 = true := by decide +kernel
def node_1745 : Nat → Bool := dagCheckNodeF m_1745 g_1745 bds_1745 0 (dagTraceF m_1745 s_1745 4 f_1745) l_1745
theorem nc_1745 : ∀ j, 0 ≤ j → j < 0 → node_1745 j = true := fun _ _ hj => absurd hj (Nat.not_lt_zero _)
theorem lb_1745 : LowerBin m_1745 s_1745 g_1745 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1745 sub_1745 gl_1745 rc_1745 nc_1745

def m_1986 : Nat := 0xf0f0f0f00000000
def s_1986 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_1986 : Nat := 0x105050700000000
theorem lb_1986 : LowerBin m_1986 s_1986 g_1986 6 :=
  lowerByCheckedRows (unpackRows 32 0xec0e80e40e00cc0c80c40c00ac0a80a40a008c0880840800) lb_1761 (by decide +kernel)

def m_60100 : Nat := 0xffffffff00000000
def s_60100 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xff00ff00000000, 0xffff00000000]
def g_60100 : Nat := 0x1155557700000000
theorem lb_60100 : LowerBin m_60100 s_60100 g_60100 6 :=
  lowerByCheckedRows (unpackRows 60 0xefae78000000cf2c70000000aeaa680000008e2860000000000000000000000000000000000000000000000000) lb_1986 (by decide +kernel)

def m_60101 : Nat := 0xffffffff
def s_60101 : List Nat := [0x55555555, 0x33333333, 0xff00ff, 0xffff]
def g_60101 : Nat := 0x337777ff
theorem lb_60101 : LowerBin m_60101 s_60101 g_60101 5 :=
  lowerByCheckedRows (unpackRows 28 0x6da6588208204d24508208202ca2488208200c2040) lb_1745 (by decide +kernel)

def m_297 : Nat := 0xa0a00000a0a
def s_297 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_297 : Nat := 0x20000020a
theorem lb_297 : LowerBin m_297 s_297 g_297 4 :=
  lowerByCheckedRows (unpackRows 16 0xae90008e10002c90000c1000) lb_15 (by decide +kernel)

def f_1776 : Nat → Nat × Nat := fun _ => (0, 0)
def l_1776 : Nat → Nat → Option Nat := fun _ _ => none
def m_1776 : Nat := 0xf0f00000f0f
def s_1776 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_1776 : Nat := 0x5070000070f
def bds_1776 : List (Nat × List Nat × Nat × Nat) := [(m_297, s_297, 4, g_297)]
theorem kn_1776 : KnownBin bds_1776 := by
  intro b hb
  simp only [bds_1776, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact lb_297
theorem sub_1776 : ∀ b ∈ bds_1776, m_1776 &&& b.1 = b.1 := by
  intro b hb
  simp only [bds_1776, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
theorem gl_1776 : ∀ b ∈ bds_1776, canon b.1 g_1776 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp only [bds_1776, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_1776 : dagCheckRootsF m_1776 g_1776 bds_1776 (dagRefF 0 (dagTraceF m_1776 s_1776 4 f_1776) l_1776 0) s_1776 4 = true := by decide +kernel
def node_1776 : Nat → Bool := dagCheckNodeF m_1776 g_1776 bds_1776 0 (dagTraceF m_1776 s_1776 4 f_1776) l_1776
theorem nc_1776 : ∀ j, 0 ≤ j → j < 0 → node_1776 j = true := fun _ _ hj => absurd hj (Nat.not_lt_zero _)
theorem lb_1776 : LowerBin m_1776 s_1776 g_1776 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1776 sub_1776 gl_1776 rc_1776 nc_1776

def m_60102 : Nat := 0xffff0000ffff
def s_60102 : List Nat := [0x555500005555, 0x333300003333, 0xff000000ff, 0xffff]
def g_60102 : Nat := 0x5577000077ff
theorem lb_60102 : LowerBin m_60102 s_60102 g_60102 5 :=
  lowerByCheckedRows (unpackRows 44 0xaeaa684104108e28604104104104104104104104104104102ca2484104100c2040) lb_1776 (by decide +kernel)

def f_1963 : Nat → Nat × Nat := fun _ => (0, 0)
def l_1963 : Nat → Nat → Option Nat := fun _ _ => none
def m_1963 : Nat := 0xc0c0c0c0c0c0c0c
def s_1963 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_1963 : Nat := 0x404040004040c
def bds_1963 : List (Nat × List Nat × Nat × Nat) := [(m_75, s_75, 4, g_75)]
theorem kn_1963 : KnownBin bds_1963 := by
  intro b hb
  simp only [bds_1963, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact lb_75
theorem sub_1963 : ∀ b ∈ bds_1963, m_1963 &&& b.1 = b.1 := by
  intro b hb
  simp only [bds_1963, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
theorem gl_1963 : ∀ b ∈ bds_1963, canon b.1 g_1963 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp only [bds_1963, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_1963 : dagCheckRootsF m_1963 g_1963 bds_1963 (dagRefF 0 (dagTraceF m_1963 s_1963 4 f_1963) l_1963 0) s_1963 4 = true := by decide +kernel
def node_1963 : Nat → Bool := dagCheckNodeF m_1963 g_1963 bds_1963 0 (dagTraceF m_1963 s_1963 4 f_1963) l_1963
theorem nc_1963 : ∀ j, 0 ≤ j → j < 0 → node_1963 j = true := fun _ _ hj => absurd hj (Nat.not_lt_zero _)
theorem lb_1963 : LowerBin m_1963 s_1963 g_1963 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1963 sub_1963 gl_1963 rc_1963 nc_1963

def m_60103 : Nat := 0xcccccccccccccccc
def s_60103 : List Nat := [0x4444444444444444, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_60103 : Nat := 0x444444004444cc
theorem lb_60103 : LowerBin m_60103 s_60103 g_60103 5 :=
  lowerByCheckedRows (unpackRows 60 0xefa000000000cf2000000000aea0000000008e20000000006da0000000004d20000000002ca0000000000c2000) lb_1963 (by decide +kernel)

def m_566 : Nat := 0xa000a000a000a
def s_566 : List Nat := [0x2000200020002, 0xa0000000a, 0xa000a]
def g_566 : Nat := 0x20002000a
theorem lb_566 : LowerBin m_566 s_566 g_566 4 :=
  lowerByCheckedRows (unpackRows 16 0xcf10008e10004d10000c1000) lb_15 (by decide +kernel)

def f_1828 : Nat → Nat × Nat := fun _ => (0, 0)
def l_1828 : Nat → Nat → Option Nat := fun _ _ => none
def m_1828 : Nat := 0xf000f000f000f
def s_1828 : List Nat := [0x5000500050005, 0x3000300030003, 0xf0000000f, 0xf000f]
def g_1828 : Nat := 0x500070007000f
def bds_1828 : List (Nat × List Nat × Nat × Nat) := [(m_566, s_566, 4, g_566)]
theorem kn_1828 : KnownBin bds_1828 := by
  intro b hb
  simp only [bds_1828, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact lb_566
theorem sub_1828 : ∀ b ∈ bds_1828, m_1828 &&& b.1 = b.1 := by
  intro b hb
  simp only [bds_1828, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
theorem gl_1828 : ∀ b ∈ bds_1828, canon b.1 g_1828 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp only [bds_1828, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_1828 : dagCheckRootsF m_1828 g_1828 bds_1828 (dagRefF 0 (dagTraceF m_1828 s_1828 4 f_1828) l_1828 0) s_1828 4 = true := by decide +kernel
def node_1828 : Nat → Bool := dagCheckNodeF m_1828 g_1828 bds_1828 0 (dagTraceF m_1828 s_1828 4 f_1828) l_1828
theorem nc_1828 : ∀ j, 0 ≤ j → j < 0 → node_1828 j = true := fun _ _ hj => absurd hj (Nat.not_lt_zero _)
theorem lb_1828 : LowerBin m_1828 s_1828 g_1828 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1828 sub_1828 gl_1828 rc_1828 nc_1828

def m_60104 : Nat := 0xff00ff00ff00ff
def s_60104 : List Nat := [0x55005500550055, 0x33003300330033, 0xff000000ff, 0xff00ff]
def g_60104 : Nat := 0x550077007700ff
theorem lb_60104 : LowerBin m_60104 s_60104 g_60104 5 :=
  lowerByCheckedRows (unpackRows 52 0xcf2c702082082082082082088e28602082082082082082084d24502082082082082082080c2040) lb_1828 (by decide +kernel)

def f_1820 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def l_1820 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
def m_1820 : Nat := 0xf0f00000f0f0
def s_1820 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_1820 : Nat := 0x105000003070
def bds_1820 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1820 : KnownBin bds_1820 := by
  intro b hb
  simp [bds_1820] at hb
theorem sub_1820 : ∀ b ∈ bds_1820, m_1820 &&& b.1 = b.1 := by
  intro b hb
  simp [bds_1820] at hb
theorem gl_1820 : ∀ b ∈ bds_1820, canon b.1 g_1820 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp [bds_1820] at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_1820 : dagCheckRootsF m_1820 g_1820 bds_1820 (dagRefF 1 (dagTraceF m_1820 s_1820 3 f_1820) l_1820 0) s_1820 3 = true := by decide +kernel
def node_1820 : Nat → Bool := dagCheckNodeF m_1820 g_1820 bds_1820 1 (dagTraceF m_1820 s_1820 3 f_1820) l_1820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_1820_0 : treeBlockF 0 1 node_1820 = true := by decide +kernel
theorem nc_1820 : ∀ j, 0 ≤ j → j < 1 → node_1820 j = true :=
  (certBlock nb_1820_0)
theorem lb_1820 : LowerBin m_1820 s_1820 g_1820 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1820 sub_1820 gl_1820 rc_1820 nc_1820

def m_1978 : Nat := 0xf000f000f000f00
def s_1978 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_1978 : Nat := 0x100050003000700
theorem lb_1978 : LowerBin m_1978 s_1978 g_1978 4 :=
  lowerByCheckedRows (unpackRows 48 0xefae78000000aeaa680000000000000000000000000000006da6580000002ca248000000) lb_1820 (by decide +kernel)

def m_60105 : Nat := 0xff00ff00ff00ff00
def s_60105 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xff000000ff00, 0xff00ff00]
def g_60105 : Nat := 0x1100550033007700
theorem lb_60105 : LowerBin m_60105 s_60105 g_60105 4 :=
  lowerByCheckedRows (unpackRows 60 0xefae78000000000000000000aeaa680000000000000000006da6580000000000000000002ca248000000000000) lb_1978 (by decide +kernel)

def f_1947 : Nat → Nat × Nat := fun _ => (0, 0)
def l_1947 : Nat → Nat → Option Nat := fun _ _ => none
def m_1947 : Nat := 0xa0a0a0a0a0a0a0a
def s_1947 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_1947 : Nat := 0x20202020a
def bds_1947 : List (Nat × List Nat × Nat × Nat) := [(m_566, s_566, 4, g_566)]
theorem kn_1947 : KnownBin bds_1947 := by
  intro b hb
  simp only [bds_1947, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact lb_566
theorem sub_1947 : ∀ b ∈ bds_1947, m_1947 &&& b.1 = b.1 := by
  intro b hb
  simp only [bds_1947, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
theorem gl_1947 : ∀ b ∈ bds_1947, canon b.1 g_1947 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp only [bds_1947, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_1947 : dagCheckRootsF m_1947 g_1947 bds_1947 (dagRefF 0 (dagTraceF m_1947 s_1947 4 f_1947) l_1947 0) s_1947 4 = true := by decide +kernel
def node_1947 : Nat → Bool := dagCheckNodeF m_1947 g_1947 bds_1947 0 (dagTraceF m_1947 s_1947 4 f_1947) l_1947
theorem nc_1947 : ∀ j, 0 ≤ j → j < 0 → node_1947 j = true := fun _ _ hj => absurd hj (Nat.not_lt_zero _)
theorem lb_1947 : LowerBin m_1947 s_1947 g_1947 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1947 sub_1947 gl_1947 rc_1947 nc_1947

def m_60106 : Nat := 0xaaaaaaaaaaaaaaaa
def s_60106 : List Nat := [0x2222222222222222, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_60106 : Nat := 0x22222222aa
theorem lb_60106 : LowerBin m_60106 s_60106 g_60106 5 :=
  lowerByCheckedRows (unpackRows 60 0xec0e40000000cc0c40000000ac0a400000008c08400000006c06400000004c04400000002c02400000000c0040) lb_1947 (by decide +kernel)

def m_1984 : Nat := 0xf0f00000f0f0000
def s_1984 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_1984 : Nat := 0x105000003070000
theorem lb_1984 : LowerBin m_1984 s_1984 g_1984 4 :=
  lowerByCheckedRows (unpackRows 48 0xefae78000000cf2c700000000000000000000000000000006da6580000004d2450000000) lb_1820 (by decide +kernel)

def m_60107 : Nat := 0xffff0000ffff0000
def s_60107 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xff000000ff0000, 0xffff0000]
def g_60107 : Nat := 0x1155000033770000
theorem lb_60107 : LowerBin m_60107 s_60107 g_60107 4 :=
  lowerByCheckedRows (unpackRows 60 0xefae78000000cf2c700000000000000000000000000000006da6580000004d2450000000000000000000000000) lb_1984 (by decide +kernel)

def f_60190 : Nat → Nat × Nat := unpackIndexedForestF (pagedUnpackF 21 7 (fun p => (pickBlockF p 4 (pickBlockF p 2 (pickBlockF p 1 0x1f4a20fa4f07d268361531e92f0f45586c2823613b1dca00d84dc752b83612b1c9a80e45406c24e36a341bc920da5706d288361230041b8d4550388be341440e22d8cc5b0388ae31348189a20c4510388a6301540e1af8bc4d0386b62e16c0e1ab8b0d70586a82c1340e1a98ac5103869e2a1340e1a58a45703868e281340e1a18709284c6b4263560e123090d7448274241360e0ab083168418ac20b5a105ab0828e4414621c1460e5ab07c8d03969c1ca560e5230725283928c1c13e0040f86c960028be19a480cca400516c314c0014570b1a4058d102c4901614800a29854960026be14238009ad84a980252c001357081ae040d502047010138009a983a9201d2900134f06d1c004d2c194a0013470591c02c4e0026860a1460092d0191781168806452031a6818d140c2b4061560092500ed780768c0395601ca30048c8034b401a3200c968045280102e0001f 0x3f4221fa0b8fd03c560233bda69ded14ef4a477a3a3bca51ea540f50b8779463bc2f1de118f1488778363bc0f15806ced4907034d3ad281c0d14e04a47024a39c9b1c0920e52907023a384a41c40e0e10587004a2b00b9bc110ad69a6e05c2b5a295a578ad2a45693a359a81ac910ad26c6a0343391e9a4500ce46a671423389519c074ad2485685e32c1a15a148c92485684d3149218c050c50885684a30c0a15a118c1280601242b422968934b40845a03e2d0191680a8b404c5a8322d41816a088b50345a0142b422164110ad074573502b9a215c910ad06c560130042311ed58a96a84795f29ca211e56ca36d851a6c28d3011e55c9e2a84f1442789e13c4d08f2a64e2502692b1345588f2724bb4825ca211e4ac956904792724d1c1208d0902a84814423c918020fc6c8b4464681b1af9151606c6ae444581b0af90c5706c2b641460209361049806c2ae3e95c) (pickBlockF p 3 0x2b11eaf6d797d47cbda445ec149588ed7649cbc0245d9212ec144ac46eb33435991fae4d096647cb7a4e5bc122cc8c96609eb304b5a8ae2d45416608eb414059caa2cc10cac46ab024d58122ac08d561288b01392b027aaed455769aabb45565a82b294159488ab83655c1715810d4e68aa7249538af29c549506a0a82445381b29c0b8ac0769fa5d529262941413f46aa41354fcae27e54545080a22354fca82841413f26aa01504fc211580dd2c68c9e24e4b1a22749112c4bc962464b1222584a52c250999364cc9a2584912d68896a444b49425c4d12d048960522b017a3ed791f6a48fb4d47da2a3e529252a08f94647c2f23e1491f0948f84647c171580ad0a6a485350429a5234d410a49a8bb5045d22214929154808524644da021491510464880424292221c5110a26285b5042d22214128ac04e7eb5e41c1a1fa578fd2a47e85e3f4232008f90007c80032 0x7fd233fc8d1be27efba5a7ed283ee959f72b4fb9567dc9f37c4eded8b4f6b5a7b5ab3da905ed2b4f724a7b9233dc129ed098df1377a4ab3d24f9e925cdf133781a53c0969e44a0f215c7812b3c0559e028cf012e6f895bb6d69db694ee13c76cad37c49dcd494ec04c735233aa8e9d525ae6a3474d1a39a569d1248e6956734a539c131cd28cdf12371da238e911c7250e413471c9237e0bdbf04ee20446fc11b7e06dc0490e00106fc0bb7c11801094c5b5d62da6b731b1b96a8c5b4b6ddae316d1d8b68ada14662ca8b1652dae4d8d72606bd2835c5418b28ed2454691b6348d51a4470d42446911a34a8e1a5268d216062c9fb431b1a12d8c593b67a3033cd518b26ecd46c668b63345518b266cbb6065cb63164ad946c0ca35862c93b249418c468c616c638a031c4c18d248c615462c9180211d89088c40392b127b080a584050c20242b121b00d39816b8c024f)) (pickBlockF p 6 (pickBlockF p 5 0x9f51d4fa8da7d29b1ba469e8a24f41126e69f3c2389b9a5cec9426e68f392389c89a4e40d26e6873723a9bd1b4dc4b637469352349ac924d4152372bf31a4699d1d4c68d2652493195698ca346e56a614a1302348dcabc9ed765d08927b4d93da2c9e54a4f2752bb5095d2249e4da550692823d9411aca050a502812812a93c9246e55a4c4912623892d1a46e53e482ad241468dca548a922454712123490c924841723728f1d45a8ea2b474d6a3a6ad1d04e8ec2a47410a3728d1c3448dc0b80248e358bd09355849a2c6451a1229314c648a62a452d92296a914a388a92a454912294690913f89caa4244ee228b111364889aa4445621226f0f96487caa4244ce1d2a90912b865b4432d62192b10912784d1a42c492132c90a12484caa42448c0109f081396f9a5c1c545be68f0604c828a34144f9be29702b5d8152e40a946054a0df1477fa2b3fcd59fe472ff238 0xbf4a25fa4d2fd0317c943be495df4d32f924f7c04c0049bdea552f50a971b5fbcc9a5c6d6ef12d971b57bb5aa5da4d2ed06971b53bac225d2936e948b71956b99ab5cc95ae327d72156b8c970024cee02a970054afa2fdbad22dd2895f45bb69b05b45b2be8af6b348b58a25ac112be8a769b46b4da257cd4ad126d5f34ab3da557c96acc4a16623aaf92b590d76c94b96423aaf8ab58116ac08ad6035ab01ab58056ac12a160156af8a357c4b8012575cb58aec9e572562b90a95145fadda454516eb56c151457ac5a4562522b108951453ab22cd5c112ac8a356246a89ad55296aa94ad5134aa8da554696aa327b5214aa8c9e5445680124f4f954a7c2a46f17e9d2891bc5ba6cb646f15e982894c0448de29d28d169428b4a1448dd2f51e91a9047548236a3d2246e94a8d2894435ea29a25148d2886a54434a8dd254fad6a7d6ad41a44a0ca24fa97a814693ea52) (pickBlockF p 7 0xdf62a6fad537d0a9b2a5fded226ca96f786d9bc160d952bee695373489b9928dcc126ca94f71089b735edb9ab6dc95b65473b6044da127ed45436848fb4027d951c6cc91b654680093fd8c2a67d17f3e8afaf954d7c2a67cd7f5d2699f35bd6cb667cd5f576a9ab934d5c1a67cd4f3e697aa13ecf92d6a44934c4a3a723dd391ae9c49b4c4a1a615dcf92b6941533e2bf9f15acf8abe8ad374568b9f156cf89fe82d5b414ad9f13ecf89be7c05c012779e254ce41f674153390657c45acce34667163332b19a340ccc2a5f0d7f316ad7c35acba2c65c582f86af96152be1ab64d163266a993158c9da064c152f84bf91d68c8d2e5f096f208c190160be12be315a3184b98e358c61226304a3192818c024be129e2c913146bd8a256be120e244a2f847788150be11be14d6b0a6ad8514dc2ca66144baf82b57cb46c1da25f293ef948f82344be4a7df252f010a17c947 0x7d2527e908800b4ff99ab7cc4e401697ea95ff8d367aa56fdf4d9efa60f7c367aa55fdc4a1ee15cf6d327aa54fd52a3ea85ff58b67ac583d50ae00b47f349cfa04bfd024fe8017f349c79a4d3cd06800b43f21a2f9491bc8493e4044004a7f6916fb48afda35bf09a4784d13b429fe005ced0a3f74d6bba6addd04eeec2a77410bb428dda13fedd237684fbb426fda017004a5f32d77b08d9d8138e65a5f5ad73ad2c1ccb47ea925f5491f994b9d4246e6528f4c4e39f697d2150e7da3f3e8ffa1099cfa37e7c13f329439d2b9ce128e6525f345839948e00947e10a670851b8f47fc7a3be4c2671e8df8f467c783fe3c1bf085138d48dc213ee211ff141338846fc4027e109e7084d38425dc2014004a1f04d7b658adb2b56))))) 11
def l_60190 : Nat → Nat → Option Nat := unpackIndexedLinksF
  (pagedUnpackF 18 7 (fun p => (pickBlockF p 4 (pickBlockF p 2 (pickBlockF p 1 0xcc0033000c81032000c80031040c40031000c30430c00c20430800c2002f840bd042f400bc042f000b90c29150a40028c10a30028030a000270409c00270009c0026430990026010980025c109700254209500254009500248309200240209000238208e00234108d0022c208908224008900214408500214008500204408100204008100204008100204007b181ec007b001e8107a001e8007a001e800741818d106300184206100184005f0817c005d08174005c04170005c0015c505700154205500150105400150005208148005200148005200138404e00138004b0c12c004a0412800470c11c0047001142045001083042001080041041040041001040041000ec603b000ec003b000ec0036140d80036000d800330c08d0001880001 0x19900664019120644019004640019000640019000640018e08638018e00638018d046301182286080180085fc117c0c5ec117b005ec0179085e40177085d42175005d011710c5a091670459421650057c615e04574115c04570015c0056431590056011580055c11560455411550052ca14b0052c014a0452411470851811460051411430850c014204508014104500114000500014000500014000500014000500014000500013c104bcd12f004b8112e004b8012e004ac3117503f5a0fd003f400fc043f000fb043ec00fb003e810f6103d800f6003d800f6003c840f2003c410f1003b830ee003b800ec083ac10e9083a400e8043a000e80039430d63c35020d40034c10d30034810d20034020d00033c10cf0033c00cf0033030cc003300) (pickBlockF p 3 0x278049e002750c9d4026f189bc026f009b4226c04978e25d04974025d00970125c0097002590c96402580496002570494c4253009481250088d1c234008d00234008d00233048b0722a088a80228088a00228008a002250c89402183485822150485402150085402150084c22130081cc2060481802050480442010080011fd0c7f401fc047dc51f7007d031f4007cc11ea247a411e90079051e40078c11e30078811e20078411e10078401df0877811de0077801de0077411d91074091d00074001d00073c11cf0073c01ce0473801ce0073801ce0073801c0386fc11b9186e401b9006dc21b7006dc01b5086d401b3086cc01b2046c801b2006bc31af006b811ae006b801ac08680c19f0467c019d08670119c00670019c00670019c006643 0x37208db0636c00db0036b04dac036b00dac036224d88036104d7c235f00d78135e00d78035e00d68435124d40135000d40034c10d30034c00d30034c00d28234a00d28034a00d0c734204d04134100cfc233918ce4033900ce0133800ce0033314ccc033204cc4132f08cbc032f00cb8132428c8c132300c8c032300c88131e10c70231c00c6c131b00c6c031a04c60230b34be132f218bc412f100bc402ef08bb812ed04ba442e900b9442e500b9402e404b9002e304b8032df04b7c02df00b7812de00b7412dd00b7402db08b5462d500b5402d308b4c02d300b4422d100b4402d100b3832ce00b3802cc08b2c12cb00b2032c704b1422c500b1402c500b0c22c204afc32a85caa002a704a64e29900a64029708a2cc28a04a280288089e4f)) (pickBlockF p 6 (pickBlockF p 5 0x49e0127804932d248149105234448d01230148b05220348801220048801214347d211f404791119934630d18c046205178445e01178045a1116414570915c04501d13c144d0912c244a05124144709110344305108144201108043f0d0fc043e050f8043d050ec243a050c0a42041080042001078241c0906c141b0105c44170105c04140d05004130504424110104014100103c140f0103c040e05010a4040100c13e770f9c03e01cf7043dc00f6433d708f5813d504f5403d404f4c13d300f4033c91cf2403c708f1c03c604f1803c600f0453c004f0003bd0cef403bb08ee813ba00ee803b418ec433b004eb823ae00eb413a910e61139800e50439400e2c938b00e28138a00e08838200e08038104dfc237918ddc237604dd8037504dd01 0x5bf016fc05bc0d6f005bc016ec15b225669859a0166415960d65805950565405920d648059201648058f0d63c058e0563805871d61c0587016085582015fc3572355c80572015bc356f015bc056c0d5b0056c0159c55670159c05670159035640159005610d584055b1956c055711550355305534654d01534054c0551c55470151c0547015181546015180545054f48539114a115270549c052605494151f19478151b0d464251511450151401448250c19430050c0142c150a0540495000540004f91d3e014f50d3d404f4053c434ea1d36cf4d90935c24d21534804cd1533014c42130c14c2052fc34be052f804ba112d454b3092cc04b3012c424ad112b404ac052b004ac012a824aa0128c74a30128424a101284049f0927c049e052780) (pickBlockF p 7 0x6aa01aa416a511a9406a405a9006a305a8036a001a8006a001a80069c11a70069b05a68169a01a50669401a4c169301a48169201a2c768615a0456723d9c8066f0d9b0366c019b006690d9a406670999c06640d98c166205988065e11974165d01968365a0196416590196406590195056540193c564f01934264911924064901924064511914064501914064015900064001889e6220188416210188016172585c06170185c061701858160f1d8381608198200608018104603057e895fa017e415f9017e405f8057c475f1017c405ed117b405ec057a435e8057a005e80179435e40579005e30577075dc0176c15da0575065d40174435d10172c65cb0172815ca0172805c90570875c20170805c10570405c10170015c00170005bf056fc0 0x8360e0b8881b4e05c481119ff547fb09fe817f611fd417f309fcc07ec1dfac17eb01fa037e50df8057e001f8007e001f6867b1a5eb837ae01eb807ae01ea457a709e8c47943de44379101e3c278b11dfcc77d09de8377809de0077801dd4377501dd0177401dcc177301dcc077205db0676c01db0076619d98076601d29c74515d14074405cfc573e05cf0273715cdc073605cbc772f01c94a72501c90172305c84271f09c7c071d09c74071035c40070f05c38170d05c2446f359bc426e921ba406e805ba006e50db9406e501b9406db29b6c06d711b5c06d701b5816d601b4456cf09b3816ca11ae126b705abc86aa15aa80)))))
  (pagedUnpackF 24 7 (fun p => (pickBlockF p 8 (pickBlockF p 4 (pickBlockF p 2 (pickBlockF p 1 0x11445611035a10c3561082391042310f82340fc3560f434e0f02560ec2460e814a0e41461a445f19c45b19445718445317c35f17435b16c35715c35315434f14c34b14434713c34313824a12c24611c1561001460e013e0d82580482480d02480cc1480342680c42600442480bc3480b83440402580b42480b01480a82580282300a023809826009416008c35c08835408423808013803c25807824807414806c23806425003824802423005c23805813801424a03414a05014604434404845e04045203c34d03834503415a03015602835e02434601024a02015601c14601425a01023200c12d0d445f0c845b0c04570ac4530a435f09c35b09035707c35307034f06834b06034705434304c25a02c24a01823200814afa034ff9434bf50347f30343f1da4fecda4be61a47e0da43d91a3fcf5a3bbdda37b89a33f1c14fecc14be60147e0c143d9013fcf413bbdc137b88133af592faf412ba841278d812384404f6f404a6280472ac04623803f1ac0370dd82f0058270dc01f00401700001f 0x3b801b37c0172b00132a435429c14427013829436c29026c28c26026c13828415428014427c13c27813427025026c256261a3e26815626034825c14424c13025434824812024c2382482342441542401442a83562a1a5f299a5b289a57275a53265a392a015f29815b28815727415326413925992f25812b25012723c12323045d2284552304682284582204581ec14021815c21046020c26c20826020015c1fc1441f813c1f41341ec25e1dc2461c82361e81561dc1401d415c1cc3501c9a501c81501c01201bc14c1bc1241c02341b815c1b414423445a22c35f22435721da5f215a5b205a571f1a531e5a411e1a3b1d9a3721c15f21415b2041571f01531e41411e013b1d81371d192f1d012b1c41271b01231a81541342541101541a014413024419816c11416410c14419034818c34418814418015417813417016c0fc13c16835c1643541601341581440f413c10815415013414815c1041541401341242560e823e13435a1303561201560e412e12835d11435512413a12013611845a) (pickBlockF p 3 0x3480203942583ac25034401034002039413a39c13639414833c02038992c38802c38803838c14838402c31c0103b034d3a83453a42523a024a39824839023a38194a38004a33401035001434c124378044359a3435813434412437005c2bc0542b80342f00442ec0442e804435c3503582442e40443500343481402d80342d403434c23d34423534014233c12a32403d31c03a30c0363000352d003433801d32c03431803432412431404431803431801431c12431404430c0143041403001242e00322dc0302d80222d401a2f824d2bc2452f59422f193e2ed9322e992a2e59262f40422f003e2ec0322e802a2e40262d00142c80442c03502bc3442b824437434d36c345369a5e365a52361a3a355a3636815e36415236013a35413633412433005e32805232004d31004a3080462fc0452cc0442c403a2b403661c24f60c2435fc23d5e823b5d423759423557d94f55994353593b4f99374ad92f47992b4259273f192357c04f55804353403b4f80374ac02f47802b4240273f00233b981f 0x509a443141443d80285140405102352f593550004249402a3d801a31445050994050805050015053025d52423551c15c51815150c1505041354fc04249002a3d001a4d01244f024e4e823e4cc1244c403245c0254e82444c00324bc0424d01364cc1344b80244b81344c43444c02444bc1284b40244f43464ec3444e425e4e02464dc2444d81294d41284c81244b005245c0344941504a835e4a43524a034d49c34549814a4901463e192e36012248c05e48805248404a48004647c02e2c402244434446834d46034a45434644c34543004a35c01246835045c24446035045c24445424042c03844c34044423244004235801243814443035042c24447435247035046c34a46424d45824a45024644824543c2443f423d43413142804a35401240804440404441c03440004440823e40403e40003242035e41815e41415241005e40c0463fc0443f802e3f401e3c40343d81503d405c3c42443140443ec34d3e83453e42523e023a3dc14a3d01463cc05e3c80463c00363bc01e3b424834c010)) (pickBlockF p 6 (pickBlockF p 5 0x5740434a002b4640273ed81f3ec01b3b00173740135f42445f423e45d92545c0255f835e5f02444599355ed9294580355ec0295e19245e00245281445e424e5dc2424859595d99515559395259354f592d4519254840595d80515540395240354f402d4500255c824c5c83425c024e5bd9245bc0245400345a004052c25c5ac15c5a815059c0405a014059c1544401345d03435cc23f5c423e5b82325b594f5b194b5a594759994358d93f5719334ed92d49d92b44992743d9255b404f5b004b5a404759804358c03f5700334ec02d49c02b44802743c0253e981f3e801b3a801736c01358414459024d58c24558823558013954c04a41802236801256804456c0344c413c56403456c35056825056424457835157434d57034554814a4fc1464b013e4141323e592e36412248803a56003655c02e32802242c13454003438c13454435054024455434555024954c15e54815249813a4281363dc12a38012648403a53c03653802e31002252c24451414052c24c52014c510140528050520135 0x7d813b7b01377a013377d92f77c12b7681277301236f80466e835a6dc356689a39671a316881396701316e43456e846c6e43545f40446dc35c6b1a3d679a356b013d6781356b825669024e661a3e6d01466bc1506bc2506c426c6c02606b81506a02346981506a02446982386941346b04546ac36c6a83546a423869c23469016068846c68416c67c46067835467046c66c16c66815466036065c16c64813065436065035864412063814464825063414463c14063813063412464423464016c6301546f035d6ec34d6e034b6d83476d43456cda516c9a4b6b5a4768da3f681a3b675a37665a336cc1516c814b6b414768c13f68013b67413766413365992f65812b64c12762c12362404460034160024d5f824a5e42465cc2455c42446219394899314a99294219216200394880314a80294200215e02365bc2345dc3465b83445799514a59396199296159286119245780514a403961802961402861002460434d60435c5f423460834e60024f5f023559194f5759434a192b46592759004f) (pickBlockF p 7 0x79412a82035d81c25c8182518142507e813a78c12a7fc23472c0447280447240467200347fc24671c04680c4568083568042398002387f82347180567ec2507f025a7e825679da3e7642327e415a7e01567dc13e73c1323f40567c004c45c0447bc03c7b804c7c024a7bc2467b804a7600127d445a7d035a7cc3567a434d7c82417c415a75c1227140567b404c7100447ac1567a813e7a412e70c05679425079015c79c34a79825a78c25678815678414678012e70805670405475813077013c74c12077835a77434a76da5a76c15a7501206fc05676004c75823a74c14a74414675412d70004674c23431803474412431404473804c765b4a75db4676424a75c24675023474815a74015673c14a7341463bc05672012472013472c34472824472412871c12456c35045c2447100443180347042487000105f023571992f3f592b71592770d92371802f3f402b71402770c02370981f70801b6fc0173bc01383c34b834347825a4b811a477f5a3f7d9a3b7b1a377a1a3382414b8101477f413f 0xa5c453a4db5ea39b52a1db4a9f1b46a4c25ea38252a1c24a9f02469b42349a415f98815a97c15793815692814f91c14a9041478e414684805f73005a62c0572b005623c04f1b00478dc0178d445e8c1a3d891a358c013d8901356e40455f00448bda3d88da358bc13d88c1358882468642368c81468ac23472c0448a82347280447240447200348ac2548a824471c0448c04648bc4548b83648b43548b02388a423471805489c1543f405445c04489445889036488c35488815871405471004488016487c15470c05487415470805470405486c368868358865a5886415885c1206fc05485815485014470004431803485812431404485012485c23485416484c1543bc0548d03558cc3458c5a498a1a3f899a3b885a37879a338c41498a013f89813b88413787813387192f87012b8601278481236f80447d1a45841a397d01458401397e5a59839a5180da3d7cda357e415983815180c13d7cc1355f004483004c7f024a7c424679823a76c2367e414a82c14682813e7481327941387ec13a))) (pickBlockF p 12 (pickBlockF p 10 (pickBlockF p 9 0x93012575804a33c04691823a9bc23675404a3380469e434f9dc34b9d43479c43439c023a9b014f99814a98014793c14692c13f9101379b812d85c04f75004a64404733404624803f1c00378e00179941443240549ac0449ac1249b02349901543200649a805499c23a99414674c04a31c0463180349941243140449a1b469a024699823499015698c14674805a3100563040449842503000449802342fc0542f805495401495012497404495da3495c13494c1242f40442e804496035095c2442e40449540342e003463c0352dc0342d403495023d94c23594814294414094012a85803d74403a30c0366340352d003497835d8fc35597034d96c345969a52965a3a959a3696815296413a95813693c12485404d74004a3080466300452cc04493424893023892c2349201442c804492415692014673c05a2c405691824891423890c04c90c12491023490805c2bc0442b80448ec05490045a8fc4568f835a8f435673405a2b40568f004e8e804224403d1b40358e0344a7845fa7045ba68457 0xa9db5aaa825aaa4256a9c15a9c013077405a39005699c130a91a3ca9013c38c054388044a9014a77004a384046a9c34aa9825aa9413da8c13c99812076c05a380056ae045fad845bad0457ac0453aac35aaa034aa89a5aa8815a9b412086005f76805a64c05737c05625004f1c40479ec1243780549e81249740549e4234970164a80154374064a7c054a19b54a182549dc2348f8154a74144370044a15b44a142449d4234a6c16c8fc16496c1548f414436c0549cc1249c81249c4234a64144a60044a11a34a3592aa0d92679004a3d4046a58345a31a3aa09a36a54145a50144a2da38a05a34a4423aa40236a25b4aa01b46a48246a3c244a34144a2c344a28234a3035ea24352a2034a9fdb4696415676405a36005695c144358044a10244a0c144a04234a1835aa14356a0825ea002529fc23a9f82369a015a9581569f414d75c05a3540563500449540449501549ec14434c0549e80449e02383480449d825094c1443440449d02389cc1349c803499c14a94014693413d91413591812d) (pickBlockF p 11 0x3f4056bd035fbc835bbc0357bb0353ba0156b9413eb8c12e87805f7a005a6640573f005613d83f055837b841543ec064b80054b78348b10154b74144b6c360b6816cb14164b0c1443e8054b60348b5c144b58044b50346b4c344a8d934b3c25ab30256b20156b4413679c05a3e0056b3c34ab0824679805a3dc056b0413679404a3d8046a3595cb34250b3023aa5015cb0013678c04a3d0046b2425cb2835db14355b2023a78804a3c80463c4044b04150b1845ab14456b1035ab0c356b0815ab0015678405a3c005699015692014678005a3bc056b7c45fb7045bb64457b54453b48352b4034ab3825ab2c256b1c156afc146af812e87005f77c05a6580573b805625804f1d00473b4054aec13c9e8010af0358ae9a58ae81589e41203b0064ae40549e0130abc368adc3489dc1209d81303ac054aa8368ad43609d41203a80549d0130ab82589c8010ab4368acc348ac9a48ac81489c4120ac4044ab804439c054abc459ab4451aa824aab024686c05d77805a3a0056650055398054394054 0x89004d7cc04a45004667804543c04413001da10120c9c340ca8458ca4354c54240ca0158a08120c98054c0c04cc90568c8c25c9a0120c0805cc0404cc84460c80160c0004cc70254c70358a04120bf803cbf404cc64140c78568c7425cc6c244a00130c68128bf005cc60024c58244438044c5435ec41b46c502569202467c805a4340569fc130c48128bec05c920450c41a40c401509f8120be585cbe404c42c044c2c14cc3835ac34356c3014dc2812e9a01227c405a428056c1c344c10344c04050bfc144bf8134bf4018be834cc20346c1824fc14247c0c14fc0814bc00147bf0143bec12bbe4127ce045acc835fcc035acb4357cac356b8c34dc9425fc8825bc7c257c5c253c4c241c4423bc3c237c2415a9f012288405f7b005a674057424056be004c1d803714582f06182712c01dbac054ba8164bd8154bd4054bcc134bc416cba4154b9c13cbbc354bb8134bb4034bac044ba824dba424588004d7ac04a40c0466680453fc044b9c356b982567a805a3f8056059835b901567a405a)) (pickBlockF p 14 (pickBlockF p 13 0xe00356df025fde825bddc257dc8253db4239d9c238d942348a005f7f405a68c0574ac05615582f071827d181644a0064d8c054d14154cc414449c054a30230d80154d7c054b3da4cd74134b31a3cd6c16cd0813ca2c230a28130d64354a24240d60134d5c034a20240d5013e7f005a498056d48124d4023dd3c235d381267ec04a494046d44251d34250d3015d7e804a490046b90154d28054b90156cd81467e405a484056d1834dd143457e004a480046d08356c49b46d042567dc05a47c056d8845fd84457d7835fd7035bd68357d58353d5434bc45b47d4c25ad2c256b41a3ea1c232d2415fd2015ad1c157d10156d0c13fd0013ecfc13791c13289805f7d805a6800574780561e004714d83f06983713802d008025cf8017cf0254ce8054cdc45dcbc455cd8346c90259c782517d405a46c056cec03ece4032cd0340cdc468cd8458cc4354cd4158464064ccc054c1804c45c044cc4356c3815aa181227d005a45805613401dcbc458cb8160448054c1404c440044cb0152c3414aa14122 0xddda3fd69a3bc7da37bc1a33d2c13ab2c12a81004a6b40474f804628803f20403716d82f09182716982f08d827dd9a3dd65a39c6da35bbda31b5192ea4812228403d1fc035a44130c71c58a40120e4c04ce5423fe5023be48237e44233b4d92ea3c122e4003fe3c03716582f089827dd1b4ec69b46e34246081835e2804ce2c23fe2423727c03f1f8037e2002727803f1f4037cd8146dcda3fd5da3bc61a37bb5a33dc9b4fd59b4bc5db47bb1b43b49a3ea38232e5c14ce58146e38144e3013ee1c13ce18134e1412e27404f1f004715d83f07d837e100144f0044e0835ed98234cc41358c004d80c04a4f40466b00454ec0448b804d80804a4e00466a80454dc044dc4128dfc454df8354dc0238df4054dec244da8238de436cdbc238de0160dd8254dd4244dd0128dcc024dc4044da8150dc035edbc356db825680405a4d8056075835db0044da8150dac24fda42478b004f80004a6a40474d4046da00278ac03d7fc03a4d00366a00354cc034d982468a404f7f804a69c0474c8046e04456) (pickBlockF p 15 0xa5827c38254ef8154c34244ef4144554054a98244550064f0c348f08344cd8144f0005c540044eec054ef835aef435682c05a53c056ef004eee8042e71b56edc246d5014ac2814682805a538056f1845bf14457f1035be6db57de9b4fd71b4bc89b47bc9b43d4c24ac24246b3823aa88236f0414fd2014aefc147ee4146ee013fed813eed413798813282405a6c805753405629804f21404717583f09d837ed0017b90456ec435aeb835682005a530056e98250ec446cb9036ceac26ce94260ec013852c044e90250528044eb835cea825ce8c250eb4160524044520044eac24bea824781c04a6c404751c04629002f20c027e69b56de1b4ec81b46990256ea0246d4414ab3413881805a518056095835e98138514044e90150510044d40148da9938d3c138e8404ce9434be8c347969a47e8823fe80237d3413ab3412a81404a6c004750c04628c03f208037e7c027e7415ce70128508044990560e69a50e68160504044e1445dec835debc34beb0347ea425ce9c251e78250e6c24be64247 (pickBlockF p 16 0xc982719c01f0c8017f8c1685b4044f70154f8c26cd14154ef41445b00545ac034f741505a8044cbc46ceb836cf8426cf80260f6c150f7c06c5a40445a0044f74250f7015c59c044f6c264cb0244598054eb4256cb8246b6da3e83805a5d805622846c6dc36cf5da6cf59a60f5c16cf58160f91a5ff89a5bd21a59f79a57f69a53f65a51f15a4beb1a47e05a3dd85a3bcb5a37cada35f9015ff8815bd20159f78157f68153f64151f1414beb0147e0413dd8413bcb4137cac135b6592fb6412bad0127a68123f6005ff540578d004d83404a6d80475d40466d404559404422403719582f0c182719401f0c0017b61a3eac82360b0025f4812ff4412719182f0bd827f4001718d81f0b9817b5981fb5801bac4017a60013f4da39f3da38f39a34f4c139f3c138f38134b5592fb5412bac0127a5c123f3403418582f0ad82718401f0ac017dfda3dca5a35a58122ca1b46f28246df592fd7d92bc99927bd5923f2c345f24249df1a3fd79a3bc95a37bd1a33a4c122f200442a003f21c03717d82f 0xcd4246ae8236cd8146d8d92bccd927d8c02bccc027b8181fb8001bae4017a7c013f9c345fa9a49d89a3bcc9a37fa8149d8813bcc8137b7d92fb7c12bae0127a781236ec0555fc054fa404422c0371a582f0d58271a401f0d4017cc5a35cc41356e40455f0044ec0256b79a3eb9015684005a5ec0560cc025f9c356f19a5bebda57cc1a45f99a39f1815bebc157cc0145f98139b7192fb7012bad8127a7012383c05a6e00575e805619d82f)))))))
  6 11 7
def m_60190 : Nat := 0xffffffffffffffff
def s_60190 : List Nat := [0x5555555555555555, 0x3333333333333333, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def g_60190 : Nat := 0x11555577337777ff
def bds_60190 : List (Nat × List Nat × Nat × Nat) := [(m_60100, s_60100, 6, g_60100), (m_60101, s_60101, 5, g_60101), (m_60102, s_60102, 5, g_60102), (m_60103, s_60103, 5, g_60103), (m_60104, s_60104, 5, g_60104), (m_60105, s_60105, 4, g_60105), (m_60106, s_60106, 5, g_60106), (m_60107, s_60107, 4, g_60107)]
theorem kn_60190 : KnownBin bds_60190 := by
  intro b hb
  simp only [bds_60190, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_60100
  · exact lb_60101
  · exact lb_60102
  · exact lb_60103
  · exact lb_60104
  · exact lb_60105
  · exact lb_60106
  · exact lb_60107
theorem sub_60190 : ∀ b ∈ bds_60190, m_60190 &&& b.1 = b.1 := by
  intro b hb
  simp only [bds_60190, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_60190 : ∀ b ∈ bds_60190, canon b.1 g_60190 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  simp only [bds_60190, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rc_60190 : dagCheckRootsF m_60190 g_60190 bds_60190 (dagRefPermF m_60190 g_60190 63 1003 (dagTraceF m_60190 s_60190 8 f_60190) l_60190 0) s_60190 8 = true := by decide +kernel
def picks_60190 (j : Nat) : List Nat :=
  forceW ((pagedUnpackF 8 7 (fun p => (pickBlockF p 4 (pickBlockF p 2 (pickBlockF p 1 0xc40084cf0232ff870a0f0096002016200000202b5f4243028e000b00000c8f101300320496000044c7049e022b121300be8f00028f430202ff020200020200ff80008004130008efdf424b00000e0406000808000f10130022100016003040007708000e0032101b00000f427f0200060402020277020212126f0200040f5f01 0xd00005f001800004010101000040000445f00400404050000050040000000405f00400008041218000404404004040440404541004940004040000044540000540050041010040000000004550040010100425f43ff0407028700000407004000004b000000ff000013000700040102bf5fff024b0243040700820000000648) (pickBlockF p 3 0x4a000049085f420042485f430a005e00001e04000000030001444b00040200405f09000900030102005f0c04000200000a405f0800040c004144040445440404045f4000140005000d000d0000090000000000005f0206000008404002000000005f020f0300020000000444040e02005600400000005f0000000a0900000008 0x95d0800000000005d0600400000000000065d0000005d00400000000400045d000000005d180004000045000040140000015d000000000040020040000040404241bf4b00090b024b4b07bf8701450000470002050500010000004702028b060207000209cf00021302054700450200000021f75f00085f000b0f5f430001)) (pickBlockF p 6 (pickBlockF p 5 0x40c04de40006500440404004040654400446545400075040064401403ff0064f400000008501400040400000400400064ff000004bc0003e30000250000bd031700e0010002ff2023ff004afe06fe00000000000000084e0086060002020f00004a0096000020566040004000625e085f405f0001405f004104455f0000000d 0xe0000020e5f004059003804dc004400cd000008bf8004ef00ffdf0400d5000018101018000c009d007074107e00d45400d4030000ff00040010000000ffffdf0000200055044c04040820405d040014071f00005f0004900090d45f14407503bc00fc0c00bd10044454100004c4d400100000040cde04440000040044) (pickBlockF p 7 0x1004101d0434141014304430307d000104146f00010004002d081d5f00c5c400009508b40494040c00cdb400de00100000005400de00cdb7cc0002bfbc8004efbc83df00010002bf020300000245405c0201cd005c03100000021d040465140515044b00710100027d0000146f0135001d0040500008de020002020002000004 0xff4a5fffbf5f84008400040285000001c4ff030203035fff008000c94d4a5f7f037f465f8c8cb40000cc00cd0002010002fff400ffb483dfbf00000c02048c000055277f00040404040035006500203454145fcdff84000085000084c543ff84000100e5d5ffc6df005c3f))))) j) fun w => (List.range 8).filter (fun k => w.testBit k)
def node_60190 (j : Nat) : Bool := withPickedBounds bds_60190 (picks_60190 j) fun cuts =>
  clashNode m_60190 g_60190 cuts (dagTraceF m_60190 s_60190 8 f_60190) (dagRefPermF m_60190 g_60190 63 1003 (dagTraceF m_60190 s_60190 8 f_60190) l_60190) (fun _ => none) j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_0 : treeBlockF 0 48 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_1 : treeBlockF 48 96 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_2 : treeBlockF 96 144 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_3 : treeBlockF 144 192 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_4 : treeBlockF 192 240 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_5 : treeBlockF 240 288 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_6 : treeBlockF 288 336 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_7 : treeBlockF 336 384 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_8 : treeBlockF 384 432 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_9 : treeBlockF 432 480 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_10 : treeBlockF 480 528 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_11 : treeBlockF 528 576 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_12 : treeBlockF 576 624 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_13 : treeBlockF 624 672 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_14 : treeBlockF 672 720 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_15 : treeBlockF 720 768 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_16 : treeBlockF 768 816 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_17 : treeBlockF 816 864 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_18 : treeBlockF 864 912 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_19 : treeBlockF 912 960 node_60190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nb_60190_20 : treeBlockF 960 1003 node_60190 = true := by decide +kernel
theorem nc_60190 : ∀ j, 0 ≤ j → j < 1003 → node_60190 j = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock nb_60190_0) (certBlock nb_60190_1)) (joinChecks (certBlock nb_60190_2) (certBlock nb_60190_3))) (joinChecks (joinChecks (certBlock nb_60190_4) (certBlock nb_60190_5)) (joinChecks (certBlock nb_60190_6) (certBlock nb_60190_7)))) (joinChecks (joinChecks (joinChecks (certBlock nb_60190_8) (certBlock nb_60190_9)) (joinChecks (certBlock nb_60190_10) (certBlock nb_60190_11))) (joinChecks (joinChecks (certBlock nb_60190_12) (certBlock nb_60190_13)) (joinChecks (certBlock nb_60190_14) (certBlock nb_60190_15))))) (joinChecks (joinChecks (joinChecks (certBlock nb_60190_16) (certBlock nb_60190_17)) (joinChecks (certBlock nb_60190_18) (certBlock nb_60190_19))) (certBlock nb_60190_20)))
theorem lb_60190 : LowerBin m_60190 s_60190 g_60190 9 :=
  lowerDagPickedF (top := 63) (picks := picks_60190) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_60190 sub_60190 gl_60190 rc_60190 (by
    intro j hlo hhi
    have hj := nc_60190 j hlo hhi
    simp only [node_60190, withPickedBounds_eq] at hj
    exact clashNode_sound _ _ _ _ _ _ _ hj)

def m_2298 : Nat := 0xf0f0f0f0f0f0f0f
def s_2298 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_2298 : Nat := 0x10505070307070f
theorem lb_2298 : LowerBin m_2298 s_2298 g_2298 9 :=
  lowerByCheckedRows (unpackRows 64 0xefae78efae78cf2c70cf2c70aeaa68aeaa688e28608e28606da6586da6584d24504d24502ca2482ca2480c20400c2040) lb_60190 (by decide +kernel)

def m_2302 : Nat := 0xff00ff00ff00ff
def s_2302 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_2302 : Nat := 0x1500570037007f
theorem lb_2302 : LowerBin m_2302 s_2302 g_2302 9 :=
  lowerByCheckedRows (unpackRows 60 0xdf6d74208208cf2c702082089e69642082088e28602082085d65542082084d24502082081c61442082080c2040) lb_2298 (by decide +kernel)


end PublishedSigned

namespace SignedTransfer

open PublishedSigned

def reading (cut : ℕ) (rows : List ℕ) (w : ℕ) : ℕ := canon cut (bitsAt rows w)

lemma inverterReading {cut m : ℕ} {rows : List ℕ}
    (hm : bitsAt rows m &&& cut = cut) (a : ℕ) :
    reading cut rows (a ^^^ m) = reading cut rows a := by
  unfold reading
  rw [bitsAt_xor, Nat.xor_comm (bitsAt rows a) (bitsAt rows m)]
  calc
    canon cut (bitsAt rows m ^^^ bitsAt rows a) =
        canon cut ((bitsAt rows m ^^^ bitsAt rows a) &&& cut) := (canon_land _ _).symm
    _ = canon cut (cut ^^^ (bitsAt rows a &&& cut)) := by rw [masked_sub_xor hm]
    _ = canon cut (bitsAt rows a) := (canon_xor_mask _ _).trans (canon_land _ _)

lemma binaryReading (cut : ℕ) (rows : List ℕ) (stock : List ℕ) (d : Bool) (a b : ℕ)
    (ha : Avail stock (reading cut rows a)) (hb : Avail stock (reading cut rows b)) :
    Avail stock (reading cut rows (op d a b)) ∨ GateBin cut stock (reading cut rows (op d a b)) := by
  let x := bitsAt rows a
  let y := bitsAt rows b
  have possibilities :
      canon cut (op d x y) = 0 ∨ canon cut (op d x y) = canon cut x ∨
      canon cut (op d x y) = canon cut y ∨
      ∃ k < 4, canon cut (op d x y) = binOp cut k (canon cut x) (canon cut y) := by
    cases d
    · exact canon_and_in_binOp cut x y
    · exact canon_or_in_binOp cut x y
  unfold reading at *
  rw [bitsAt_op]
  rcases possibilities with h | h | h | ⟨k,hk,he⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (h.symm ▸ ha)
  · exact Or.inl (h.symm ▸ hb)
  · exact Or.inr ⟨_,_,k,hk,ha,hb,he⟩

lemma afterBinary {cut g n w : ℕ} {stock : List ℕ}
    (lower : LowerBin cut stock g n) (gate : GateBin cut stock w) :
    LowerBin cut (w :: stock) g (n-1) := by
  intro tail built hit
  have hit' : Avail ((w :: tail) ++ stock) g := by
    rcases hit with zero | mem
    · exact Or.inl zero
    · right
      simp only [List.mem_append,List.mem_cons] at mem ⊢
      tauto
  have floor := lower (w :: tail) ⟨gate,built⟩ hit'
  simp only [List.length_cons] at floor
  omega

theorem costOfSteps {m T q u A} (st : Steps m T q u A) (rows : List ℕ) (cut : ℕ)
    (hm : bitsAt rows m &&& cut = cut) :
    ∀ stock bound, (∀ w ∈ A, Avail stock (reading cut rows w)) →
      LowerBin cut stock (reading cut rows T) bound → bound+u ≤ q := by
  induction st with
  | done ht =>
    intro stock bound cover lower
    have h := lower [] trivial (by simpa using cover _ ht)
    simpa using h
  | @un q u A a ha rest ih =>
    intro stock bound cover lower
    have reach : ∀ w ∈ insert (a ^^^ m) A, Avail stock (reading cut rows w) := by
      rintro w (rfl | hw)
      · rw [inverterReading hm]
        exact cover _ ha
      · exact cover _ hw
    have h := ih stock bound reach lower
    omega
  | @bi q u A d a b ha hb rest ih =>
    intro stock bound cover lower
    obtain old | gate := binaryReading cut rows stock d a b (cover _ ha) (cover _ hb)
    · have reach : ∀ w ∈ insert (op d a b) A, Avail stock (reading cut rows w) := by
        rintro w (rfl | hw)
        · exact old
        · exact cover _ hw
      have h := ih stock bound reach lower
      omega
    · let v := reading cut rows (op d a b)
      have reach : ∀ w ∈ insert (op d a b) A, Avail (v :: stock) (reading cut rows w) := by
        rintro w (rfl | hw)
        · exact Or.inr List.mem_cons_self
        · exact avail_weaken (fun _ hj => List.mem_cons_of_mem _ hj) (cover _ hw)
      have h := ih (v :: stock) (bound-1) reach (afterBinary lower gate)
      omega

end SignedTransfer

open SignedTransfer PublishedSigned
def domain : ℕ := 17361641481138401520
def target48737 : ℕ := 18368186892719530112 &&& domain
def rows48737 : List ℕ := [63, 62, 55, 54, 61, 60, 53, 52, 59, 58, 51, 50, 57, 56, 49, 48, 31, 30, 23, 22, 29, 28, 21, 20, 27, 26, 19, 18, 25, 24, 17, 16, 47, 46, 39, 38, 45, 44, 37, 36, 43, 42, 35, 34, 41, 40, 33, 32, 15, 14, 7, 6, 13, 12, 5, 4, 11, 10, 3, 2, 9, 8, 1, 0]
def masks48737 : List ℕ := [11574427654092267680, 13889313184910721216, 17361641481138401520, 17294086455919964160, 17361376567555522560, 17361641477096079360, 0, 17361641481138401520]
example {q u} (st : Steps domain target48737 q u {w | w ∈ masks48737}) : 9+u ≤ q := by
  apply costOfSteps st rows48737 m_2302 (by decide +kernel) s_2302 9
  · have h : masks48737.all (fun w => availB s_2302 (reading m_2302 rows48737 w)) = true := by decide +kernel
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp h w hw)
  · have h : reading m_2302 rows48737 target48737 = g_2302 := by decide +kernel
    rw [h]
    exact lb_2302
end InversionFree
end PEqualNP.Research.FourInputBinary
