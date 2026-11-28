import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48737

-- The monotone circuit adapts willakone’s L-meta-48127, PR 53828.
-- We recompute all numerical lower bounds for this function and its signed subcubes.

-- Signed live-wire semantics, the restricted-domain criterion, and the six-input comparison
-- follow underzark, L-meta-48514, https://github.com/open-goat/pequalnp-proofs/pull/56517.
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

abbrev ReplayBound := Nat × List Nat × Nat × Nat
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

def pickBlockF (index split low high : Nat) : Nat :=
  Bool.rec high low (Nat.blt index split)

def pagedUnpackF (width pageLog : Nat) (blocks : Nat → Nat) (index : Nat) : Nat :=
  unpackF (blocks (Nat.shiftRight index pageLog)) width
    (Nat.land index (Nat.sub (Nat.shiftLeft 1 pageLog) 1))

def unpackIndexedForestF (words : Nat → Nat) (tokenBits : Nat) : Nat → Nat × Nat :=
  fun i =>
    let code := words i
    (Nat.shiftRight code tokenBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tokenBits) 1))

-- A compact address is a hint. Every successful reference checks the remaining
-- gate budget and the entire live wire list against the state it points to.
def liveFingerprint (seed : Nat) (st : ReplayState) : Nat :=
  let h := st.2.1.foldl (fun h w => ((h ^^^ w) * 1099511628211) &&& 18446744073709551615)
    (2166136261 + st.1 + seed)
  let v := ((h ^^^ (h >>> 30)) * 13787848793156543929) &&& 18446744073709551615
  (v ^^^ (v >>> 32)) &&& 4294967295

def scrambleAddress (v : Nat) : Nat :=
  let a := ((v ^^^ (v >>> 16)) * 73244475) &&& 4294967295
  let b := ((a ^^^ (a >>> 16)) * 73244475) &&& 4294967295
  b ^^^ (b >>> 16)

def addressOf (seed slots buckets : Nat) (shifts tags : Nat → Nat) (st : ReplayState) : Option Nat :=
  let h := liveFingerprint seed st
  let d := shifts (h % buckets)
  let i := scrambleAddress ((h + 2654435769 * d) &&& 4294967295) % slots
  if tags i = 1 + ((h >>> 12) &&& 255) then some i else none

def checkedAddress (n : Nat) (states : Nat → Option ReplayState)
    (probe : ReplayState → Option Nat) (_parent _token : Nat) (cur : ReplayState) : Bool :=
  match probe cur with
  | none => false
  | some i =>
    if i < n then
      match states i with
      | none => false
      | some saved => (saved.1 == cur.1) && eqListN saved.2.1 cur.2.1
    else false

theorem checkedAddressTransfers (mask goal n : Nat) (states : Nat → Option ReplayState)
    (probe : ReplayState → Option Nat) : RefTransfers mask goal n states
        (checkedAddress n states probe) := by
  intro parent token cur h
  cases hp : probe cur with
  | none => simp [checkedAddress,hp] at h
  | some i =>
    by_cases hi : i < n
    · cases hs : states i with
      | none => simp [checkedAddress,hp,hi,hs] at h
      | some saved =>
        simp only [checkedAddress,hp,if_pos hi,hs,Bool.and_eq_true,beq_iff_eq,
          eqListN_eq] at h
        exact ⟨i,saved,hi,hs,h.1,fun _ hl => by rwa [h.2]⟩
    · simp [checkedAddress,hp,hi] at h

theorem lowerFromAddresses {m g fuel count : Nat} {stock : List Nat} {cuts : List ReplayBound}
    {forest : Nat → Nat × Nat} (probe : ReplayState → Option Nat)
    (hmask : Masked m g) (hgoal : g ≠ 0)
    (hs : stock.all (fun w => Nat.beq (canon m w) w) = true) (hnd : stock.Nodup)
    (hc : KnownBin cuts) (hsub : ∀ b ∈ cuts, m &&& b.1 = b.1)
    (hg : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hr : dagCheckRootsF m g cuts
      (checkedAddress count (dagTraceF m stock fuel forest) probe 0) stock fuel = true)
    (hn : ∀ i, 0 ≤ i → i < count → dagCheckNodeWithF m g cuts (dagTraceF m stock fuel forest)
      (checkedAddress count (dagTraceF m stock fuel forest) probe) i = true) :
    LowerBin m stock g (fuel+1) := by
  have htr : dagTraceF m stock fuel forest = dagTrace m stock fuel forest := by
    funext i; exact dagTraceF_eq m stock fuel forest i
  rw [htr,dagCheckRootsF_eq hg] at hr
  rw [htr] at hn
  refine lowerDagWith (checkedAddressTransfers m g count _ probe) hmask hgoal hs hnd hc hsub hr ?_
  intro i hlo hhi
  simpa only [dagCheckNodeWithF_eq hg] using hn i hlo hhi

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

def projectionOK (mask cut goal smallGoal : Nat) (big small rows : List Nat) : Bool :=
  Nat.beq (selectRows mask rows) cut &&
    (big.all (fun w => availB small (rowProjection rows cut w)) &&
       Nat.beq (rowProjection rows cut goal) smallGoal)

theorem lowerByCheckedRows {mask cut goal smallGoal n : Nat} {big small : List Nat} (rows : List Nat)
    (cert : LowerBin cut small smallGoal n) (ok : projectionOK mask cut goal smallGoal big small rows = true) :
    LowerBin mask big goal n := by
  simp only [projectionOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, availB_spec] at ok
  exact lowerByRows rows ok.1 ok.2.1 ok.2.2 cert

-- Cuts related by a signed permutation of their independent inputs share one
-- lower bound. Each change of input coordinates is checked on all 64 rows.
def inputStock (m : Nat) : List Nat := ((rawVars.map (canon m)).filter (fun w => w != 0)).eraseDups

def priceEntry (target m price : Nat) : ReplayBound :=
  (m, inputStock m, price, canon m target)

def coordinateRows (packed : Nat) : List Nat :=
  (List.range 64).map (fun i => (packed >>> (6*i)) &&& 63)

def transportedBounds (target price : Nat) (records : List (Nat × Nat)) : List ReplayBound :=
  records.map (fun e => priceEntry target e.1 price)

def validCoordinates (target mask goal : Nat) (stock : List Nat) (e : Nat × Nat) : Bool :=
  projectionOK e.1 mask (canon e.1 target) goal (inputStock e.1) stock (coordinateRows e.2)

theorem transportedSound {target mask goal price : Nat} {stock : List Nat}
    {records : List (Nat × Nat)} (lower : LowerBin mask stock goal price)
    (ok : records.all (validCoordinates target mask goal stock) = true) :
    KnownBin (transportedBounds target price records) := by
  intro b hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  exact lowerByCheckedRows (coordinateRows e.2) lower (List.all_eq_true.mp ok e he)

theorem joinBounds {a b : List ReplayBound} (ha : KnownBin a) (hb : KnownBin b) : KnownBin (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem subBounds {a b : List ReplayBound} (hb : KnownBin b)
    (ok : a.all (fun e => b.contains e) = true) : KnownBin a := by
  intro v hv
  exact hb v (List.contains_iff_mem.mp (List.all_eq_true.mp ok v hv))

def tableWord : Nat := 0xfee8e8a8fc88a080

def priceOn (mask cost : Nat) : ReplayBound := priceEntry tableWord mask cost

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

namespace Shape1

def m : Nat := 0x3c3c00
def g : Nat := 0x82000
def stock : List Nat := [0x141400, 0xc0c00, 0x3c00]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x4) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x160000760088008a94dcb5) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 12 6 (fun k => 0x52600000081400052a00042642a007728) i
def forest := unpackIndexedForestF stateCodes 9
def address := addressOf 0 11 3 shifts tags
def states := dagTraceF m stock 3 forest
def reference := checkedAddress 11 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 11 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 11 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 4 :=
  lowerFromAddresses (forest := forest) (fuel := 3) (count := 11) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape1

namespace Shape1Images
def records : List (Nat × Nat) := [(0x3c3c00, 0x5544d200000034c2ca000000000000000), (0x5500aa0, 0x2c96980000001c5594000000000000000), (0x6066060, 0x651692000000345386000000000000000), (0x112211220000, 0xb28961000000718551000000000000000), (0x50a050a00000, 0x967b2e00000055771e000000000000000), (0x5000a05000a00, 0xcb08e10000006982c9000000000000000), (0x28280000282800, 0x4f35750000002eb36d000000000000000), (0x440088004400880, 0x6ba2eb0000005b61e7000000000000000), (0x600600006006000, 0x6ba6790000003ae36d000000000000000), (0x1248000012480000, 0x73c6790000005b64f3000000000000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape1.lower (by decide +kernel)
end Shape1Images

namespace Shape2

def m : Nat := 0xaaaa00
def g : Nat := 0x220a00
def stock : List Nat := [0x222200, 0xa0a00, 0xaa00]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x2b000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x1c0) i
def forest := unpackIndexedForestF stateCodes 3
def address := addressOf 0 5 1 shifts tags
def states := dagTraceF m stock 2 forest
def reference := checkedAddress 5 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 5 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 5 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 3 :=
  lowerFromAddresses (forest := forest) (fuel := 2) (count := 5) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape2

namespace Shape2Images
def records : List (Nat × Nat) := [(0xaaaa00, 0x5c05404c04403c03402c0240000000000000), (0xcc00cc0, 0x5c05801c01806c06802c0280000000000000), (0xf00f000, 0x3c03803403006c0680640600000000000000), (0x28282828, 0x7405403401406c04c02c00c0000000000000), (0x33cc0000, 0x5c05804c0480740700640600000000000000), (0x44448888, 0x3c02c01c00c0780680580480000000000000), (0xf00f000000, 0x9c09809409006c0680640600000000000000), (0x303030300000, 0xb40b00940900740700540500000000000000), (0x404080804040808, 0xe80c80680480ac08c02c00c0000000000000)]
def data := transportedBounds tableWord 3 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape2.lower (by decide +kernel)
end Shape2Images

namespace Shape3

def m : Nat := 0x505a0a0
def g : Nat := 0x1050020
def stock : List Nat := [0xa0a0, 0x1012020, 0x500a0]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xd400) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x38) i
def forest := unpackIndexedForestF stateCodes 3
def address := addressOf 0 5 1 shifts tags
def states := dagTraceF m stock 3 forest
def reference := checkedAddress 5 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 5 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 5 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 4 :=
  lowerFromAddresses (forest := forest) (fuel := 3) (count := 5) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape3

namespace Shape3Images
def records : List (Nat × Nat) := [(0x505a0a0, 0x1a0180000000120103c03400000001c0140000000), (0xc0c3030, 0x1a00c0000000120046c03400000004c0140000000), (0x550000aa, 0x7005000000003001780700000000680600000000), (0x84842121, 0x4104104104104104104104104104104104104104104104104104105a0480410410520407c13410410415c1141041041), (0x99009900, 0x1c01800000000c0087c06c00000003c02c0000000), (0xa5a50000, 0x1a0180000000120107c07400000005c0540000000), (0xaa0000aa, 0x1d0190000000050017c06c00000001c00c0000000), (0xc00cc00c, 0x1e01200000000e0027c04c00000003c00c0000000), (0xc0c03030, 0x1e00c0000000160047c03400000005c0140000000), (0xaa000000aa, 0x250210000000050019c08c00000001c00c0000000), (0xaa000000aa0, 0x250290000000050099c0ac00000001c02c0000000), (0x448800004488, 0x2e02a00000000e00a9c08c00000001c00c0000000), (0x50500000a0a0, 0x2e02c0000000260243c03400000001c0140000000), (0x5050a0a00000, 0x2e02c0000000260247c07400000005c0540000000), (0x50a0000050a0, 0x2e02c00000000e00c9c09400000001c0140000000), (0x550055000000, 0x2a02e00000001a01ea00b00000000600700000000), (0x5500aa000000, 0x2e02c00000002a0287c07400000006c0640000000), (0x55aa00000000, 0x2e02c00000002a0289c09400000008c0840000000), (0x606000006060, 0x2e02600000000e006b40940000000340140000000), (0x882200008822, 0x25021000000005001bc0ac00000003c02c0000000), (0xaa00000000aa, 0x2d029000000005001bc0ac00000001c00c0000000), (0xc00c0000c00c, 0x2e02200000000e002bc08c00000003c00c0000000), (0xc0300000c030, 0x2e02400000000e004bc09400000003c0140000000), (0xc0c000003030, 0x2e00c000000026004bc03400000009c0140000000), (0xcc00000000cc, 0x2e02a000000006002bc0ac00000001c00c0000000), (0xcc000000cc00, 0x2e02a00000000e00abc0ac00000003c02c0000000), (0xcc3300000000, 0x2e02400000002a020bc0940000000ac0840000000), (0xf000000000f0, 0x2e02c000000006004bc0b400000001c0140000000), (0xf00000f00000, 0x2e02c000000016014bc0b400000005c0540000000), (0xf00f00000000, 0x2e02c000000022020bc0b400000008c0840000000), (0xff0000000000, 0x2e02c00000002a028bc0b40000000ac0a40000000), (0xff00000000000, 0x3103300000002d02fc00c80000000b00b80000000), (0x22008800220088, 0x350310000000150119c08c00000001c00c0000000), (0x44004400880088, 0x360320000000260225c04c00000001c00c0000000), (0x44004488008800, 0x360320000000260227c06c00000003c02c0000000), (0x44008800440088, 0x360320000000160129c08c00000001c00c0000000), (0x44880000448800, 0x36032000000016012bc0ac00000003c02c0000000), (0x48004800480048, 0x36026000000016006cc08c00000004c00c0000000), (0x55000055000000, 0x3203600000001a01ec00d00000000600700000000), (0x550000aa000000, 0x360340000000320307c07400000006c0640000000), (0x5500aa00000000, 0x360340000000320309c09400000008c0840000000), (0x55aa0000000000, 0x36034000000032030bc0b40000000ac0a40000000), (0xa0000a00a0000a, 0x35021000000015001dc08c00000005c00c0000000), (0xa00a0000a00a00, 0x35029000000015009dc0ac00000005c02c0000000), (0xaa0000000000aa, 0x35031000000005001dc0cc00000001c00c0000000), (0xc0000c00c0000c, 0x36022000000016002dc08c00000005c00c0000000), (0xc0003000c00030, 0x36024000000016004dc09400000005c0140000000), (0xc000c0000c000c, 0x36012000000026002dc04c00000009c00c0000000), (0xc00c0000c00c00, 0x3602a00000001600adc0ac00000005c02c0000000), (0xcc0000000000cc, 0x36032000000006002dc0cc00000001c00c0000000), (0xcc003300000000, 0x36024000000032020dc0940000000cc0840000000), (0xf00000000000f0, 0x36034000000006004dc0d400000001c0140000000), (0xf0000000f00000, 0x36034000000016014dc0d400000005c0540000000), (0xf0000f00000000, 0x36034000000022020dc0d400000008c0840000000), (0xf00f0000000000, 0x3603400000002a028dc0d40000000ac0a40000000), (0xff000000000000, 0x36034000000032030dc0d40000000cc0c40000000), (0x202202002022020, 0x39031000000019011b40940000000340140000000), (0x208020802080208, 0x39029000000019009cc08c00000004c00c0000000), (0x300030030003000, 0x1c03800000000c028740e40000000340a40000000), (0x300c0000300c000, 0x2e03800000000e018bc0e400000003c0640000000), (0x30300000c0c0000, 0x1a0380000000120306c0e400000004c0c40000000), (0x3c003c000000000, 0x36038000000026028dc0e400000009c0a40000000), (0x840084008400840, 0x36026000000016006ec0ac00000006c02c0000000), (0xa000a00000a000a, 0x39011000000029001ec04c0000000ac00c0000000), (0xa000a0005000500, 0x1a01800000000a008ec0e40000000ac0a40000000), (0xa000a000a000a00, 0x39029000000019009ec0ac00000006c02c0000000), (0xa0050000a005000, 0x2e02c00000000e00cec0e400000006c0640000000), (0xa0a505000000000, 0x2e02c000000026024ec0e40000000cc0c40000000), (0xa5000000a500000, 0x36034000000016014ec0e400000006c0640000000), (0xa500a5000000000, 0x36034000000026024ec0e40000000ac0a40000000), (0xc000c00000c000c, 0x3a01200000002a002ec04c0000000ac00c0000000), (0xf000000000f0000, 0x3a038000000012010ec0e400000004c0440000000), (0xf00000000f00000, 0x3a038000000016014ec0e400000005c0540000000), (0xf00000f00000000, 0x3a038000000022020ec0e400000008c0840000000), (0xf000f0000000000, 0x3a03800000002a028ec0e40000000ac0a40000000), (0xf0f000000000000, 0x3a038000000032030ec0e40000000cc0c40000000), (0x1100110000880088, 0x3c03800000002c0285c04c00000001c00c0000000), (0x1800180000180018, 0x3c01400000002c004ec04c0000000ac00c0000000), (0x2020404020204040, 0x2e02600000000e006f40d40000000740540000000), (0x2200002222000022, 0x39021000000019001f40940000000740140000000), (0x2200220011001100, 0x1c01800000000c008f40e40000000b40a40000000), (0x2222000000002222, 0x39031000000009001f40d40000000340140000000), (0x2222000011110000, 0x1c018000000014010f40e40000000d40c40000000), (0x2222000022220000, 0x39031000000019011f40d40000000740540000000), (0x2244000022440000, 0x36032000000016012f40e40000000740640000000), (0x2244224400000000, 0x36032000000026022f40e40000000b40a40000000), (0x30003000000c000c, 0x3c01200000002c002f404c0000000b400c0000000), (0x3030000000003030, 0x3c03400000000c004f40d40000000340140000000), (0x33000000000000cc, 0x3c006000000038002f401c0000000e400c0000000), (0x3300000000003300, 0x3c03800000000c008f40e40000000340240000000), (0x3300330000000000, 0x3c03800000002c028f40e40000000b40a40000000), (0x3333000000000000, 0x3c038000000034030f40e40000000d40c40000000), (0x4040404004040404, 0x1a01200000000a002f80d80000000b80980000000), (0x4040404040404040, 0x36026000000016006f80b80000000780380000000), (0x4444000011110000, 0x1c018000000014010f80e80000000d80c80000000), (0x4444000022220000, 0x1d019000000015011f80e80000000d80c80000000), (0x4444444400000000, 0x3a03200000002a022f80d80000000b80980000000), (0x50005000000a000a, 0x13011000000003001f80f00000000b80b00000000), (0x5000500005000500, 0x3c01800000002c008f80680000000b80280000000), (0x500050000a000a00, 0x1b01900000000b009f80f00000000b80b00000000), (0x5050505000000000, 0x3c03400000002c024f80d80000000b80980000000), (0x55000000000000aa, 0x7005000000003001f80f00000000e80e00000000), (0x5500550000000000, 0x3c03800000002c028f80e80000000b80a80000000), (0x5555000000000000, 0x3c038000000034030f80e80000000d80c80000000), (0x8040080480400804, 0x36022000000016002fc0ac00000007c02c0000000), (0x8040804008040804, 0x36012000000026002fc06c0000000bc02c0000000), (0x8241000082410000, 0x36030000000016010fc0e400000007c0640000000), (0x8241824100000000, 0x36030000000026020fc0e40000000bc0a40000000), (0x8844000000008844, 0x36032000000006002fc0ec00000003c02c0000000), (0x8844000022110000, 0x36014000000032010fc0740000000ec0640000000), (0x8844221100000000, 0x36024000000032020fc0b40000000ec0a40000000), (0xa05000000a050000, 0x36034000000012010fc0f400000006c0640000000), (0xa0500a0500000000, 0x36034000000022020fc0f40000000ac0a40000000), (0xa500000000a50000, 0x3a038000000012010fc0f400000005c0540000000), (0xc300000000c30000, 0x3e038000000016010fc0e400000005c0440000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape3.lower (by decide +kernel)
end Shape3Images

namespace Shape4

def m : Nat := 0x66006600000
def g : Nat := 0x2004000000
def stock : List Nat := [0x22002200000, 0x6000600000, 0x6600000]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x860620000001) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xd60200d039221b8dbe2a2a00e29143050000f92f00434b1a9446008bbfea219d987900) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0xc171c2400000c1b30146d3c1c2c8e300c2b0d272828000028248e380c1f0a34000000002c34113c0000301811300d2b0c130d2f00000c2f0c232c3c812c0c2700070d230000) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 35 10 shifts tags
def states := dagTraceF m stock 4 forest
def reference := checkedAddress 35 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 35 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 35 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 5 :=
  lowerFromAddresses (forest := forest) (fuel := 4) (count := 35) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape4

namespace Shape4Images
def records : List (Nat × Nat) := [(0x66006600000, 0x2aa4002694000000000000001a640016540000000000000000000000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape4.lower (by decide +kernel)
end Shape4Images

namespace Through3
def data : List ReplayBound := ((Shape1Images.data ++ Shape2Images.data) ++ (Shape3Images.data ++ Shape4Images.data))
theorem sound : KnownBin data := (joinBounds (joinBounds Shape1Images.sound Shape2Images.sound) (joinBounds Shape3Images.sound Shape4Images.sound))
end Through3

namespace Shape5

def m : Nat := 0xf0ff0f0
def g : Nat := 0x3075070
def stock : List Nat := [0x5055050, 0x3033030, 0xf0f0, 0xf00f0]
def cuts : List ReplayBound := [priceOn 0xf00f000 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x570000000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0xf0000) i
def forest := unpackIndexedForestF stateCodes 4
def address := addressOf 0 5 1 shifts tags
def states := dagTraceF m stock 4 forest
def reference := checkedAddress 5 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 5 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 5 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 5 :=
  lowerFromAddresses (forest := forest) (fuel := 4) (count := 5) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape5

namespace Shape5Images
def records : List (Nat × Nat) := [(0xf0ff0f0, 0x6da6580000004d24503ce34c0000001c6144000000), (0x33cc33cc, 0x75c65800000034c2485d64d20000001c60c2000000), (0x3c3c3c3c, 0x6d32c3000000692282755345000000714304000000), (0x5555aaaa, 0x79a5920000007185103cb1c3000000349141000000), (0x55aa55aa, 0x79c38c0000006982885d51c50000004d10c1000000), (0xf0f0f0f00000, 0x51571d00000059779f925b2d0000009a7baf000000), (0x55550000aaaa00, 0x3cd2c9000000bacaa85d54d1000000db4cb0000000), (0xaaaa0000aaaa00, 0x24b34f000000a6bb6f453557000000c73d77000000), (0xcc00cccc00cc00, 0x28b69b00000038f79f8a3cb30000009a7db7000000), (0xcc00cc00cc00cc0, 0x28b69b000000aabebb1875970000009a7db7000000), (0xf00f0000f00f000, 0x61969b000000e39ebb30d38f000000b2dbaf000000), (0x1414141428282828, 0x6d32c3000000eb2aa2755345000000f34b24000000), (0x3030c0c03030c0c0, 0x51571d000000d35f3d18738f0000009a7baf000000), (0x33cc000033cc0000, 0x61971d000000e39f3d493597000000cb3db7000000), (0x5a5a00005a5a0000, 0x51671e000000d36f3e45365b000000c73e7b000000), (0x6600660066006600, 0x28e69e000000aaeebe24d65d000000a6de7d000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape5.lower (by decide +kernel)
end Shape5Images

namespace Shape6

def m : Nat := 0x99999999
def g : Nat := 0x1111919
def stock : List Nat := [0x11111111, 0x9090909, 0x990099, 0x9999]
def cuts : List ReplayBound := [priceOn 0x99009900 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 4 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 5 :=
  lowerFromAddresses (forest := forest) (fuel := 4) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape6

namespace Shape6Images
def records : List (Nat × Nat) := [(0x99999999, 0x410410410410410410410410410410410410410410410417c105c6c10585c10544c10503c104c2c10481c10440c1040), (0xa5a5a5a5, 0x410410410410410410410410410410410410410410410417c105a7410583c104a3410485c10525410501c1042141040), (0xcccc3333, 0x820820820820820820820820820820820820820820820827c208d78208c6c20896820885c20855820844c2081482080), (0xf00ff00f, 0x1041041041041041041041041041041041041041041041047c41137841127441117041103c4103384102344101304100), (0xff0000ff, 0x2082082082082082082082082082082082082082082082087c82077482057882067082046c8203648201688202608200), (0xaaaa0000aaaa, 0x400050c000724000d2c000f8400258c0027a4002dac002f), (0xcccc0000cccc, 0xbc002eac002a9c00268c00223c000e2c000a1c00060c0002), (0xf00ff00f0000, 0x80002c84002d40001c44001d88002e8c002f48001e4c001f), (0xffff00000000, 0xbc002eb4002c9c0026940024ac002aa400288c0022840020), (0xff000000ff000, 0xbc002eb4002c3c000e34000ccc0032c400304c0012440010), (0xaa00aa00aa00aa, 0x40003140007440013540017840023940027c40033d40037), (0xcc330000cc3300, 0xdc0036b4002c5c001634000ccc0032a400284c0012240008), (0xf000f000f000f0, 0xdc0036d400349c00269400245c00165400141c0006140004), (0xff00ff00000000, 0xdc0036d400349c0026940024cc0032c400308c0022840020), (0x5050505a0a0a0a0, 0x7c003a7400383c002a3400285c00325400301c0022140020), (0x50550500a0aa0a0, 0x3c000db8002c6c0019e800381c00059800244c0011c80030), (0x505a0a00505a0a0, 0x400005480007c00025c8002760000d68000fe0002de8002f), (0xa0a0a0a0a0a0a0a, 0xec0039ac0029cc00318c00216c00192c00094c00110c0001), (0xc0c0303c0c03030, 0x7c000d78000cec0029e800285c0005580004cc0021c80020), (0xc0c30300c0c3030, 0x100005480013900025c8003330000d68001bb0002de8003b), (0xc0cc0c003033030, 0xbc000db8000cec0019e800189c0005980004cc0011c80010), (0xf0f00000f0f0000, 0xec0039e800386c0019680018cc0031c800304c0011480010), (0xf0f0000f0f00000, 0xc00038c4003950001c54001dc8003acc003b58001e5c001f), (0xf0ff0f000000000, 0xc00031c80033900025980027e00039e8003bb0002db8002f), (0xff000000ff00000, 0x50001654001760001a64001bd00036d40037e0003ae4003b), (0xff00ff000000000, 0xa00029a8002b900025980027e00039e8003bd00035d80037), (0x1111111188888888, 0x7c003c6c00385c00344c00303c002c2c00281c00240c0020), (0x1144114422882288, 0x5c0013d80032740019f000381c0003980022340009b00028), (0x2222222222222222, 0xf40039d40031b40029940021740019540011340009140001), (0x300c300c300c300c, 0x8000330000d880023b0002d48001370001dc80033f0003d), (0x3300330033003300, 0xf40039f00038740019700018b40029b00028340009300008), (0x33003300cc00cc00, 0xa00038a4003928001a2c001bb0003cb4003d38001e3c001f), (0x3c003c00003c003c, 0xec0013e80012f40015f00014ac0003a80002b40005b00004), (0x4444888811112222, 0x40003250003604002314002760003a70003e24002b34002f), (0x5500550000aa00aa, 0xf8003ce800385c00154c0011b8002ca800281c00050c0001), (0x5500550055005500, 0xf8002ef0002c78000e70000ce8002ae0002868000a600008), (0x55005500aa00aa00, 0xa0002ca8002e24000d2c000fe0003ce8003e64001d6c001f), (0x5500aa00005500aa, 0xbc0007b40005f80016f00014ac0003a40001e80012e00010), (0x555500000000aaaa, 0xf8003af000383c000b340009d80032d000301c0003140001), (0x5555000055550000, 0xf80036f00034780016700014e80032e00030680012600010), (0x55550000aaaa0000, 0xc00032d00036440013540017e0003af0003e64001b74001f), (0x5a005a005a005a00, 0x2400192c001b30001c38001ea40039ac003bb0003cb8003e), (0x5a5a5a5a00000000, 0x900026b0002e840023a4002bd00036f0003ec40033e4003b), (0x6666000066660000, 0x44001954001d48001a58001ec40039d4003dc8003ad8003e), (0x6666666600000000, 0x880026a8002e840025a4002dc80036e8003ec40035e4003d), (0x8484212184842121, 0x41041041041041041041041041041041041041041041041001045481057801065c8107720104d68105fa0106de8107f), (0x8844221188442211, 0x41041041041041041041041041041041041041041041041fc1076b410647c1056341044ec1072a410606c1052241040), (0x9900990099009900, 0x20000b30000fa0002bb0002f60001b70001fe0003bf0003f), (0xa0a00a0aa0a00a0a, 0x400150c001724001d2c001f8400358c0037a4003dac003f), (0xa5a50000a5a50000, 0x400015480017c00035c8003760001d68001fe0003de8003f), (0xaa00550000aa0055, 0x41041041041041041041041041041041041041041041041fc106ef4106cec106ae410685c10465410444c1042441040), (0xc0c00c0cc0c00c0c, 0x800160c001728001e2c001f8800368c0037a8003eac003f), (0xcc00330000cc0033, 0x82082082082082082082082082082082082082082082082fc20adf820acec20a9e820a85c20855820844c2081482080), (0xcccc00000000cccc, 0x800320c003328003a2c003b1800361c003738003e3c003f), (0xcccc333300000000, 0x800032840033a0003aa4003b900036940037b0003eb4003f), (0xf000f00000f000f0, 0x10002c14002d50003c54003d18002e1c002f58003e5c003f), (0xf000f0000f000f00, 0x20002c28002e24002d2c002f60003c68003e64003d6c003f), (0xf0f00f0f00000000, 0x800034840035a0003ca4003d8800368c0037a8003eac003f), (0xff0000000000ff00, 0x20003824003928003a2c003b30003c34003d38003e3c003f), (0xff00000000ff0000, 0x40003844003950003c54003d48003a4c003b58003e5c003f)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape6.lower (by decide +kernel)
end Shape6Images

namespace Shape7

def m : Nat := 0xaaaaaaaa
def g : Nat := 0x2220a2a
def stock : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def cuts : List ReplayBound := [priceOn 0xaa0000aa 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 3 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 4 :=
  lowerFromAddresses (forest := forest) (fuel := 3) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape7

namespace Shape7Images
def records : List (Nat × Nat) := [(0xaaaaaaaa, 0x7c07406c06405c05404c04403c03402c02401c01400c0040), (0xcccccccc, 0x800c04804c01801c05805c02802c06806c03803c07807c0), (0xf0f0f0f0, 0x1001403003401801c03803c05005407007405805c07807c0), (0xff00ff00, 0x2003006007002403406407402803806807802c03c06c07c0), (0xffff0000, 0x4004806006804404c06406c05005807007805405c07407c0), (0xc0c0c0c0c0c0c0c, 0xec0e80ac0a80cc0c808c08806c06802c02804c04800c0080), (0x2424242424242424, 0xf40e80d40c80b40a80940880740680540480340280140080), (0x3030303030303030, 0xf40f00d40d00b40b00940900740700540500340300140100)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape7.lower (by decide +kernel)
end Shape7Images

namespace Shape8

def m : Nat := 0xff000000ff
def g : Nat := 0x570000007f
def stock : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def cuts : List ReplayBound := [priceOn 0xaa000000aa 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 4 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 5 :=
  lowerFromAddresses (forest := forest) (fuel := 4) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape8

namespace Shape8Images
def records : List (Nat × Nat) := [(0xff000000ff, 0x2082082082082082082082082082082082089e69648e28602082082082082082082082082082082082081c61440c2040), (0xff000000ff0, 0x9e6964aeaa680000000000000000000000000000000000001c61442ca248), (0x55550000aaaa, 0x3cbbaa349b280000000000000000000000000000000000001c39a2141920), (0x555555550000, 0x796714692610000000000000000000000000000000000000ba6b24aa2a20), (0x666600006666, 0xb69baa9619a200000000000000000000000000000000000034938a141182), (0x55005500aa00aa, 0x5d5db44d1cb00000000000000000000000000000000000001c59a40c18a0), (0x5a005a005a005a, 0xcf1db48e19a40000000000000000000000000000000000004d15940c1184), (0x30303030c0c0c0c, 0x6cb68ae69e280000000000000000000000000000000000004c3482c61c20), (0x303030330303030, 0x755714e71e30000000000000000000000000000000000000345304a61a20), (0x303303003033030, 0xb6ce78964c7000000000000000000000000000000000000034c658144450), (0x30c030c030c030c, 0xcf2e788e2a680000000000000000000000000000000000004d26580c2248), (0xa050a050a050a05, 0x41041041041041041041041041041041041ef2e70ae2a600410410410410410410410410410410410416d26502c2240), (0xa0aa0a00a0aa0a0, 0x45314765b34f000000000000000000000000000000000000c73967e7bb6f), (0xf0f000000000f0f, 0x104104104104104104104104104104104104ecbe8ae49e08104104104104104104104104104104104104cc3c82c41c00), (0x2222111122221111, 0x41041041041041041041041041041041041f6ce68d64c6004104104104104104104104104104104104174c648544440), (0x2288228822882288, 0x24d0c765d4d7000000000000000000000000000000000000a6d8e7e7dcf7), (0x3300330000330033, 0x82082082082082082082082082082082082f55f14e51e10082082082082082082082082082082082082b45b04a41a00), (0x4141414141414141, 0x41041041041041041041041041041041041fb8db0ba89a0041041041041041041041041041041041041798590388180), (0x4488448844884488, 0x29a0d339e1d7000000000000000000000000000000000000aba8f3bbe9f7), (0x5050a0a05050a0a0, 0x51c14d59e1cf000000000000000000000000000000000000d3c96ddbe9ef), (0x5500550000550055, 0x41041041041041041041041041041041041f96f14e92e10041041041041041041041041041041041041b86b04a82a00), (0xaa00aa00aa00aa00, 0x24d2cf65d6df000000000000000000000000000000000000a6daefe7deff), (0xaaaa0000aaaa0000, 0x45355765b75f000000000000000000000000000000000000c73d77e7bf7f), (0xc0c0c0c0c0c0c0c0, 0x18738f59779f0000000000000000000000000000000000009a7bafdb7fbf), (0xcc00cc00cc00cc00, 0x29a2db39e3df000000000000000000000000000000000000abaafbbbebff), (0xcccccccc00000000, 0x8a39a7aabbaf000000000000000000000000000000000000cb3db7ebbfbf), (0xf0f00000f0f00000, 0x51c55d59e5df000000000000000000000000000000000000d3cd7ddbedff), (0xf0f0f0f000000000, 0x9259a7b2dbaf000000000000000000000000000000000000d35db7f3dfbf)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape8.lower (by decide +kernel)
end Shape8Images

namespace Shape9

def m : Nat := 0xff00ff00000
def g : Nat := 0x75003700000
def stock : List Nat := [0x55005500000, 0x33003300000, 0xf000f00000, 0xff00000]
def cuts : List ReplayBound := [priceOn 0x66006600000 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 4 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 5 :=
  lowerFromAddresses (forest := forest) (fuel := 4) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape9

namespace Shape9Images
def records : List (Nat × Nat) := [(0xff00ff00000, 0xaeaa689e69640000000000006da6585d6554000000000000000000000000000000), (0x666666660000, 0xbaa9a2b6996100000000000079a592759551000000000000000000000000000000), (0x660066006600660, 0xe69649eaa68a000000000000d65545da6586000000000000000000000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape9.lower (by decide +kernel)
end Shape9Images

namespace Shape10

def m : Nat := 0x5555aaaa0000
def g : Nat := 0x155502220000
def stock : List Nat := [0xaaaa0000, 0x111122220000, 0x5050a0a0000, 0x5500aa0000]
def cuts : List ReplayBound := [priceOn 0x5050a0a00000 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 4 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 5 :=
  lowerFromAddresses (forest := forest) (fuel := 4) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape10

namespace Shape10Images
def records : List (Nat × Nat) := [(0x5555aaaa0000, 0x2e02c02a0280260240220207c07406c06405c05404c0440000000000000000000000000), (0xf00f0000f00f, 0x10410410410410410410410412e12212c12010e10210c100bc48c4b448443c40c4344044104104104104104104104104), (0xff000000ff00, 0x2e02a02c02800e00a00c008bc0ac0b40a403c02c0340240000000000000000000000000), (0xff0000ff0000, 0x2e02c02a028016014012010bc0b40ac0a405c05404c0440000000000000000000000000), (0xff00ff000000, 0x2a02e02b02f01a01e01b01fa00b00a40b40600700640740000000000000000000000000), (0x550055aa00aa00, 0x360320340300260220240207c06c07406403c02c0340240000000000000000000000000), (0x55aa000055aa00, 0x36032034030016012014010bc0ac0b40a403c02c0340240000000000000000000000000), (0xcc003300cc0033, 0x820820820820820820820820b60a40b20a0096084092080dc2942cc28425c21424c2042082082082082082082082082), (0xff000000ff0000, 0x36034032030016014012010dc0d40cc0c405c05404c0440000000000000000000000000), (0x303c0c00303c0c0, 0x2e03802603000e018006010bc0e409c0c403c06401c0440000000000000000000000000), (0x3c003c003c003c0, 0x36038026028016018006008dc0e409c0a405c06401c0240000000000000000000000000), (0xaa00aa00aa00aa0, 0xb02b00702701b03b017037240a40140940640e40540d40000000000000000000000000), (0xf00000f0f00000f, 0x104104104104104104104104139121138120119101118100ec48c4e848846c40c4684084104104104104104104104104), (0xf000f0000f000f0, 0x3a03801601402a028006004ec0e405c0540ac0a401c0140000000000000000000000000), (0xf000f000f000f00, 0x39029038028019009018008ec0ac0e80a806c02c0680280000000000000000000000000), (0xf000f00f000f000, 0x2903902b03b00d01d00f01fa00e00a80e80300700380780000000000000000000000000), (0xf0f0f0f00000000, 0x3a03803203002a028022020ec0e40cc0c40ac0a408c0840000000000000000000000000), (0x2244224422442244, 0x36032026022016012006002f40e40b40a40740640340240000000000000000000000000), (0x3300003333000033, 0x820820820820820820820820b90a10b80a0099081098080f42942f02902742142702102082082082082082082082082), (0x3333000033330000, 0x39031038030019011018010f40d40f00d00740540700500000000000000000000000000), (0x3333333300000000, 0x3c03803403002c028024020f40e40d40c40b40a40940840000000000000000000000000), (0x4444444422222222, 0x3a03201901102a022009001f80d80740540b80980340140000000000000000000000000), (0x4444444444444444, 0x36026032022016006012002f80b80e80a80780380680280000000000000000000000000), (0x4444444488888888, 0x2603600701702e03e00f01f880c800c04c0a80e802c06c0000000000000000000000000), (0x4848484848484848, 0x1603601303301e03e01b03b1809800c08c0380b802c0ac0000000000000000000000000), (0x505050500a0a0a0a, 0x3c02c019009034024011001f80b806c02c0d809804c00c0000000000000000000000000), (0x5050505050505050, 0x36026034024016006014004f80b80f00b00780380700300000000000000000000000000), (0x50505050a0a0a0a0, 0x2602e00700f03603e01701f900b00140340d00f00540740000000000000000000000000), (0x5555aaaa00000000, 0x3203602302703a03e02b02fc00d00840940e00f00a40b40000000000000000000000000), (0x8241824182418241, 0x41041041041041041041041076070066060056050046040fc1e41bc1a417c16413c1241041041041041041041041041), (0xa0500a05a0500a05, 0x41041041041041041041041076062074060056042054040fc1ac1f41a417c12c1741241041041041041041041041041), (0xa050a0500a050a05, 0x41041041041041041041041076052074050066042064040fc16c1f41641bc12c1b41241041041041041041041041041), (0xaa00aa0000aa00aa, 0x302b00702f01303b01703f040a40140b40440e40540f40000000000000000000000000), (0xaaaa00000000aaaa, 0x503500703700d03d00f03f040c400c0cc0240e402c0ec0000000000000000000000000), (0xc0c03030c0c03030, 0x501700d01f02503702d03f100580300780900d80b00f80000000000000000000000000), (0xc0c0c0c00c0c0c0c, 0x2603602703702e03e02f03f0804800c04c02806802c06c0000000000000000000000000), (0xc0c0c0c030303030, 0x2602e02702f03603e03703f100300140340500700540740000000000000000000000000), (0xcc00cc0000cc00cc, 0x302b00702f01303b01703f080a80180b80480e80580f80000000000000000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape10.lower (by decide +kernel)
end Shape10Images

namespace Shape11

def m : Nat := 0x55aa000055aa
def g : Nat := 0x15020000552a
def stock : List Nat := [0xaa000000aa, 0x112200001122, 0x50a0000050a, 0x55aa]
def cuts : List ReplayBound := [priceOn 0x55aa00000000 4, priceOn 0xaa000000aa 4, priceOn 0x448800004488 4, priceOn 0x50a0000050a0 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x80c70624b010c040040200586) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xe1000034d400344d00c8fe826ee99400afc032004f5a000009a0fb37ed6449029b611ae9937efa1d7c160054a60085faede47f8a68) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0xa53a00000000852b853b0000a536c5360000c94acb467131841f4928a54600005e351534a54a0000000f712900000000a64a8427c8158d34d5445e4d84375d39a63a72468637a4364d417346ca4a5d414c4d734a0000c9463f440000c745c4157046b0140938a4464140) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 53 15 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 53 states address
def preferred (i : Nat) : Nat := pagedUnpackF 2 6 (fun k => 0x205001000300000002460011204) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 53 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 53 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 53) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape11

namespace Shape11Images
def records : List (Nat × Nat) := [(0x55aa000055aa, 0x2e02c02a0289c09408c084000000000000000000000000000e00c00a0081c01400c0040), (0xcc330000cc33, 0x820820820820820820820820ae0a40aa0a0bc2942ac284208208208208208208208208208e08408a0803c21422c2042), (0xff00000000ff, 0x20820820820820820820820822e22c22a228bc8b48ac8a482082082082082082082082082062042022001c81480c8048), (0x33cc000033cc00, 0x2e03402a030bc0d40ac0c4000000000000000000000000000e01400a0103c05402c0440), (0x5500aa005500aa, 0x360340320309c09408c08400000000000000000000000000160140120101c01400c0040), (0xf0000f00f0000f, 0x104104104104104104104104136134122120dc4d448c48441041041041041041041041041161141021005c45440c4044), (0xf00f0000f00f00, 0x3603402a028dc0d40ac0a4000000000000000000000000001601400a0085c05402c0240), (0xff0000000000ff, 0x208208208208208208208208236234232230dc8d48cc8c482082082082082082082082082062042022001c81480c8048), (0xa500a500a500a50, 0x36034026024ec0e40ac0a400000000000000000000000000160140060046c06402c0240), (0xf000f00000f000f, 0x10410410410410410410410413a138112110ec4e444c444410410410410410410410410412a128102100ac4a440c4044), (0x2222444422224444, 0x2e02a026022f40e40d40c4000000000000000000000000000e00a006002740640540440), (0x3333000000003333, 0x820820820820820820820820bc0b80b40b0f42e42d42c4208208208208208208208208208c088084080342242142042), (0x4242424242424242, 0x39031029021f80d80b80980000000000000000000000000019011009001780580380180), (0x4444444411111111, 0x4104104104104104104104105c058054050f81e81d81c8104104104104104104104104104c048044040b81a81981881), (0x5050505005050505, 0x4104104104104104104104107c058074050f81681d8148104104104104104104104104106c048064040b81281981081), (0x5555555500000000, 0x3c038034030f80e80d80c8000000000000000000000000002c028024020b80a80980880), (0xaa0000aaaa0000aa, 0x300701b01f04014064074000000000000000000000000002302703b03f840940e40f40), (0xff00ff0000000000, 0x2902b02d02fa00a80b00b8000000000000000000000000003903b03d03fe00e80f00f80), (0xffff000000000000, 0x31033035037c00c80d00d8000000000000000000000000003903b03d03fe00e80f00f80)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape11.lower (by decide +kernel)
end Shape11Images

namespace Shape12

def m : Nat := 0x55aa55aa0000
def g : Nat := 0x150201220000
def stock : List Nat := [0xaa00aa0000, 0x112211220000, 0x50a050a0000, 0x55aa0000]
def cuts : List ReplayBound := [priceOn 0x55aa00000000 4, priceOn 0x550055000000 4, priceOn 0x50a050a00000 4, priceOn 0x112211220000 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x70d11513200) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xc78ecf00a24fba03f8f6b68b455b256900ac0400fb00c48d00470000e8a18b65009bb828a7605b95) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0xf6c350d350000a127924e0a4e0a3a08360a428024313d334ea13f33423c350000094e0a360000324e00006e3531250000a23f00000000a0279342903d0e3500003d35084e8a34934ea03fa0170936) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 40 11 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 40 states address
def preferred (i : Nat) : Nat := pagedUnpackF 2 6 (fun k => 0x584018000820220400) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 40 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 40 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 40) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape12

namespace Shape12Images
def records : List (Nat × Nat) := [(0x55aa55aa0000, 0x2e02c02a0289c09408c084001e01c01a0185c05404c0440000000000000000000000000), (0x5500aa5500aa00, 0x360320340309c08c094084001e01a01c0183c02c0340240000000000000000000000000), (0x5500aa005500aa0, 0x5007025027500580d00d8000900b02902b600680e00e80000000000000000000000000), (0x606606006066060, 0x500d02502d180380980b80011019031039480680c80e80000000000000000000000000), (0x1122448811224488, 0x3007023027280380a80b80011015031035600700e00f00000000000000000000000000), (0x1248124812481248, 0x3013023033180580980d80009019029039300700b00f00000000000000000000000000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape12.lower (by decide +kernel)
end Shape12Images

namespace Shape13

def m : Nat := 0xa5a5a5a50000
def g : Nat := 0x50501250000
def stock : List Nat := [0x50505050000, 0x212121210000, 0xa500a50000, 0xa5a50000]
def cuts : List ReplayBound := [priceOn 0xa5a50000 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x5b1bc0c00001) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xe59898a3003d002600f700a622e3338be67f10db449e3c4e7a009e13856a2300c8001e) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x21272237212b894c0000192400008f400000223b000021332123223f6244213b213f8840192889404c385d4c5d44212f8c3000005c18000f8f48223318280000501800002137) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 35 10 shifts tags
def states := dagTraceF m stock 5 forest
def reference := checkedAddress 35 states address
def preferred (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 35 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 35 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 6 :=
  lowerFromAddresses (forest := forest) (fuel := 5) (count := 35) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape13

namespace Shape13Images
def records : List (Nat × Nat) := [(0xa5a5a5a50000, 0xbc0b4002a0289c09400220207c074001a0185c0540012010000000000000000000000000), (0xcc33cc330000, 0x7c07800150146c0680011010bc0b80025024ac0a80021020000000000000000000000000), (0x99009999009900, 0xdc0cc00340309c08c00240207c06c001c0183c02c000c008000000000000000000000000), (0x30330300c0cc0c0, 0x3c0b4000e02c1c09400060246c0e4001a0384c0c40012030000000000000000000000000), (0x30c030c30c030c0, 0x5c0cc00160321c08c0006022740e4001c038340a4000c028000000000000000000000000), (0x50a50a0050a50a0, 0xcc0e800310384c06800110189c0b8002502c1c038000500c000000000000000000000000), (0xa0aa0a005055050, 0xbc0b4000e00c9c0940006004ec0e4001a018cc0c40012010000000000000000000000000), (0xaa00aa005500550, 0xdc0d400160149c0940006004ec0e4001a018ac0a4000a008000000000000000000000000), (0xc03c0300c03c030, 0xec0e800310306c0680011010bc0b800250243c0380005004000000000000000000000000), (0xcc003300cc00330, 0xec0e800290286c0680009008dc0d800250245c0580005004000000000000000000000000), (0x1144228811442288, 0xb40f000290383407000090189c0d800230321c0580003012000000000000000000000000), (0x2222888811114444, 0xbc0ac000e00a9c08c0006002f40e4001c018d40c40014010000000000000000000000000), (0x2288228811441144, 0xdc0cc00160129c08c0006002f40e4001c018b40a4000c008000000000000000000000000), (0x3003c00c3003c00c, 0xf40f00031030740700011010bc0b800230223c0380003002000000000000000000000000), (0x4411882244118822, 0xf80e80034030780680014010bc0ac00250213c02c0005001000000000000000000000000), (0x4848484812121212, 0xec0cc0019011ac08c0009001f80d8001c014b8098000c004000000000000000000000000), (0x5050a0a005050a0a, 0xbc0b4000b0099c0940003001f80f0001a018d80d00012010000000000000000000000000), (0x5a00005a5a00005a, 0xf80f00026024780700006004ec0e400230216c0640003001000000000000000000000000), (0x6060606006060606, 0xf40d40019011b40940009001f80d8001a012b8098000a002000000000000000000000000), (0x6600006666000066, 0xf80e80026022780680006002f40e40025021740640005001000000000000000000000000)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape13.lower (by decide +kernel)
end Shape13Images

namespace Shape14

def m : Nat := 0xf0f00000f0f0
def g : Nat := 0x105000005070
def stock : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def cuts : List ReplayBound := [priceOn 0xc0300000c030 4, priceOn 0xc0c000003030 4, priceOn 0xf000000000f0 4, priceOn 0x50500000a0a0 4, priceOn 0x50a0000050a0 4, priceOn 0x606000006060 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 2 6 (fun k => 0xc7) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xe7111377009d187800009c00b0d7d50a0500) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0xc8ef13bc09f023000313f003f03f0000000c0ec000c04f23fc48f017c49c000) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 18 5 shifts tags
def states := dagTraceF m stock 5 forest
def reference := checkedAddress 18 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 18 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 18 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 6 :=
  lowerFromAddresses (forest := forest) (fuel := 5) (count := 18) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape14

namespace Shape14Images
def records : List (Nat × Nat) := [(0xf0f00000f0f0, 0xbeeb6c0000009e69640000000000000000000000000000003ce34c0000001c6144000000), (0xcc00cc00cc00cc, 0xdf6cf20000009e68e20000000000000000000000000000005d64d20000001c60c2000000), (0x4444111188882222, 0x7cdfac0000006c9ea80000000000000000000000000000005c5da40000004c1ca0000000), (0x50055005a00aa00a, 0x7d3fb2000000751f300000000000000000000000000000003c3ba2000000341b20000000), (0x8844884488448844, 0xff6ef2000000be6ae20000000000000000000000000000007d66d20000003c62c2000000), (0x9900990000990099, 0x41041041041041041041041ffcef80410415d44d0041041041041041041041041041041becae80410411c40c0041041), (0xa0a05050a0a05050, 0xfeef6c000000de6d640000000000000000000000000000007ce74c0000005c6544000000), (0xa5a500000000a5a5, 0x41041041041041041041041ffaf78041041df2d700410410410410410410410410410413ca3480410411c2140041041), (0xaa005500aa005500, 0xfeef6c000000eeae680000000000000000000000000000007ce74c0000006ca648000000), (0xaa550000aa550000, 0xff6f74000000ef2e700000000000000000000000000000007d67540000006d2650000000), (0xaa55aa5500000000, 0xff6f74000000ef2e70000000000000000000000000000000be6b64000000ae2a60000000), (0xaaaa555500000000, 0xfeef6c000000eeae68000000000000000000000000000000de6d64000000ce2c60000000), (0xc300c300c300c300, 0xff9fb8000000be9ba80000000000000000000000000000007d97980000003c9388000000), (0xc3c30000c3c30000, 0xff9fb8000000df1db00000000000000000000000000000007d97980000005d1590000000), (0xc3c3c3c300000000, 0xff9fb8000000df1db0000000000000000000000000000000be9ba80000009e19a0000000), (0xcccc000000003333, 0x82082082082082082082082fcdf8c082082ec9e88082082082082082082082082082082dc5d84082082cc1c80082082), (0xf000f000000f000f, 0x104104104104104104104104fd3f92104104f51f10104104104104104104104104104104bc3b82104104b41b00104104), (0xff000000000000ff, 0x208208208208208208208208fc7f86208208f45f04208208208208208208208208208208ec3e82208208e41e00208208)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape14.lower (by decide +kernel)
end Shape14Images

namespace Shape15

def m : Nat := 0x3c3c00003c3c00
def g : Nat := 0x14140000341c00
def stock : List Nat := [0x14140000141400, 0xc0c00000c0c00, 0x3c0000003c00, 0x3c3c00]
def cuts : List ReplayBound := [priceOn 0x28280000282800 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 4 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 5 :=
  lowerFromAddresses (forest := forest) (fuel := 4) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape15

namespace Shape15Images
def records : List (Nat × Nat) := [(0x3c3c00003c3c00, 0xd74cf2000000b6caea0000000000000000000000000000005544d200000034c2ca000000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape15.lower (by decide +kernel)
end Shape15Images

namespace Shape16

def m : Nat := 0x4444888844448888
def g : Nat := 0x4000000440808
def stock : List Nat := [0x888800008888, 0x404080804040808, 0x44008800440088, 0x44448888]
def cuts : List ReplayBound := [priceOn 0x44008800440088 4, priceOn 0x404080804040808 3, priceOn 0x44448888 3, priceOn 0x44880000448800 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through3.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x7c) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x9e30876c2758e600e86dca657100004d7f0099) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0xd4b5a09b53f7050d4ce69f000f000110e251e3433683734c80000000409888f0000112c) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 21 5 shifts tags
def states := dagTraceF m stock 5 forest
def reference := checkedAddress 21 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 21 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 21 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 6 :=
  lowerFromAddresses (forest := forest) (fuel := 5) (count := 21) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape16

namespace Shape16Images
def records : List (Nat × Nat) := [(0x4444888844448888, 0x3e00003a000036000032000bc0000ac00009c00008c000001e00001a0000160000120003c00002c00001c00000c0000), (0x50a050a050a050a0, 0x3e00003c00002e00002c000dc0000d400009c000094000001e00001c00000e00000c0005c00005400001c0000140000)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape16.lower (by decide +kernel)
end Shape16Images

namespace Through4
def data : List ReplayBound := (((Shape5Images.data ++ (Shape6Images.data ++ Shape7Images.data)) ++ (Shape8Images.data ++ (Shape9Images.data ++ Shape10Images.data))) ++ ((Shape11Images.data ++ (Shape12Images.data ++ Shape13Images.data)) ++ ((Shape14Images.data ++ Shape15Images.data) ++ (Shape16Images.data ++ Through3.data))))
theorem sound : KnownBin data := (joinBounds (joinBounds (joinBounds Shape5Images.sound (joinBounds Shape6Images.sound Shape7Images.sound)) (joinBounds Shape8Images.sound (joinBounds Shape9Images.sound Shape10Images.sound))) (joinBounds (joinBounds Shape11Images.sound (joinBounds Shape12Images.sound Shape13Images.sound)) (joinBounds (joinBounds Shape14Images.sound Shape15Images.sound) (joinBounds Shape16Images.sound Through3.sound))))
end Through4

namespace Shape17

def m : Nat := 0xffffffff
def g : Nat := 0x3775f7f
def stock : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def cuts : List ReplayBound := [priceOn 0x99009900 4, priceOn 0x3c3c3c3c 5, priceOn 0x55aa55aa 5, priceOn 0xaa0000aa 4, priceOn 0xc00cc00c 4, priceOn 0xf0ff0f0 5, priceOn 0xf0f0f0f0 4, priceOn 0xffff0000 4, priceOn 0x33cc33cc 5, priceOn 0x5555aaaa 5, priceOn 0x99999999 5, priceOn 0xa5a5a5a5 5, priceOn 0xcccc3333 5, priceOn 0xf00ff00f 5, priceOn 0xff0000ff 5, priceOn 0x550000aa 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x21) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xa800000000e60d7dfcfc) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0x7c00000000000002b47a0de927a91e817) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 10 2 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 10 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 10 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 10 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 10) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape17

namespace Shape17Images
def records : List (Nat × Nat) := [(0xffffffff, 0x8208208208208208208208208208208208208208208208207de75c6da6585d65544d24503ce34c2ca2481c61440c2040)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape17.lower (by decide +kernel)
end Shape17Images

namespace Shape18

def m : Nat := 0xffff0000ffff
def g : Nat := 0x175700005f7f
def stock : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def cuts : List ReplayBound := [priceOn 0xf0f00000f0f0 6, priceOn 0xffff00000000 5, priceOn 0xcc330000cc33 7, priceOn 0x55aa000055aa 7, priceOn 0xaaaa0000aaaa 5, priceOn 0xff00000000ff 7, priceOn 0xcccc0000cccc 5, priceOn 0x666600006666 5, priceOn 0xff000000ff 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x114) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => 0x1c415003e47e000000194861a1660000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0xe2d001f0000a1751ae800000000000c2b6b47d08fa0dcdab0000) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 14 3 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 14 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 14 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 14 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 14) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape18

namespace Shape18Images
def records : List (Nat × Nat) := [(0xffff0000ffff, 0x410410410410410410410410beeb6caeaa689e69648e28604104104104104104104104103ce34c2ca2481c61440c2040), (0xff00ff00ff00ff, 0x208208208208208208208208df6cf2d74c709e68e29648602082082082082082082082085d64d25544501c60c2144040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape18.lower (by decide +kernel)
end Shape18Images

namespace Shape19

def m : Nat := 0xffffffff0000
def g : Nat := 0x175703770000
def stock : List Nat := [0x555555550000, 0x333333330000, 0xf0f0f0f0000, 0xff00ff0000, 0xffff0000]
def cuts : List ReplayBound := [priceOn 0xffff00000000 5, priceOn 0xf0f0f0f00000 5, priceOn 0xffff0000 4, priceOn 0xcc33cc330000 6, priceOn 0x55aa55aa0000 7, priceOn 0x666666660000 5, priceOn 0x555555550000 5, priceOn 0xa5a5a5a50000 6, priceOn 0xff0000000000 4, priceOn 0xff00ff00000 5, priceOn 0x112211220000 4, priceOn 0xff00ff000000 5, priceOn 0xf00ff00f0000 5, priceOn 0x303030300000 3, priceOn 0x5555aaaa0000 5, priceOn 0x550055000000 4, priceOn 0xff0000ff0000 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x100a901) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x4218780bdea16700d1faf671d3760033005b98c9240000857ae300) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x4a4e4037984c403f423f4137c35e000042377b5d40278a4e404f43430000434f00008b424127001fd45200000000c2357b49994d0000) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 27 7 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 27 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x302013001500050506900001500) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 27 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 27 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 27) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape19

namespace Shape19Images
def records : List (Nat × Nat) := [(0xffffffff0000, 0xbeeb6caeaa689e69648e28607de75c6da6585d65544d2450000000000000000000000000), (0xff00ffff00ff00, 0xdf6cf2d74c709e68e29648607de6da75c6583ce2ca34c248000000000000000000000000)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape19.lower (by decide +kernel)
end Shape19Images

namespace Shape20

def m : Nat := 0xf0f0f0f0f0f0f0f
def g : Nat := 0x107070703070f0f
def stock : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def cuts : List ReplayBound := [priceOn 0xf000f00000f000f 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape20

namespace Shape20Images
def records : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f, 0x104104efae78104104cf2c70104104aeaa681041048e28601041046da6581041044d24501041042ca2481041040c2040), (0x3333333333333333, 0x82082f7ce78082082b6ca68082082d74c7008208296486008208275c65808208234c248082082554450082082144040)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape20.lower (by decide +kernel)
end Shape20Images

namespace Shape21

def m : Nat := 0xf0f0f0ff0f0f0f0
def g : Nat := 0x107070700705070
def stock : List Nat := [0x505050550505050, 0x303030330303030, 0xf0f0f0f0, 0xf000f00f000f0, 0xf0f0000f0f0]
def cuts : List ReplayBound := [priceOn 0xf000f00f000f000 5, priceOn 0x303030330303030 5, priceOn 0xf0f0000f0f00000 5, priceOn 0x30c030c30c030c0 6, priceOn 0x5050505a0a0a0a0 5, priceOn 0xc0c0303c0c03030 5, priceOn 0xf0f0f0f00000000 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x188000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x7c00) i
def forest := unpackIndexedForestF stateCodes 5
def address := addressOf 0 5 1 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 5 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 5 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 5 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 5) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape21

namespace Shape21Images
def records : List (Nat × Nat) := [(0xf0f0f0ff0f0f0f0, 0xefae78000000cf2c70000000aeaa680000008e28607de75c0000005d65540000003ce34c0000001c6144000000), (0x33333333cccccccc, 0xf7ce78000000b6ca68000000d74c700000009648607de6da0000003ce2ca0000005d64d20000001c60c2000000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape21.lower (by decide +kernel)
end Shape21Images

namespace Shape22

def m : Nat := 0xf0ff0f00f0ff0f0
def g : Nat := 0x107105003075070
def stock : List Nat := [0x505505005055050, 0x303303003033030, 0xf0f00000f0f0, 0xf00f0000f00f0, 0xf0ff0f0]
def cuts : List ReplayBound := [priceOn 0xf0f00000f0f0 6, priceOn 0xf00f0000f00f000 5, priceOn 0xf0ff0f0 5, priceOn 0x606606006066060 7, priceOn 0xc03c0300c03c030 6, priceOn 0xa0aa0a00a0aa0a0 5, priceOn 0x303303003033030 5, priceOn 0xa0aa0a005055050 6, priceOn 0x50a50a0050a50a0 6, priceOn 0xf0f00000f0f0000 5, priceOn 0xf0ff0f000000000 5, priceOn 0x202202002022020 4, priceOn 0x30330300c0cc0c0 6, priceOn 0xf0f000000000000 4, priceOn 0x30300000c0c0000 4, priceOn 0xf00f000 3, priceOn 0x303c0c00303c0c0 5, priceOn 0xff00000000000 4, priceOn 0x6066060 4, priceOn 0xff000000ff000 5, priceOn 0x505a0a00505a0a0 5, priceOn 0x300c0000300c000 4, priceOn 0xa0050000a005000 4, priceOn 0x600600006006000 4, priceOn 0x50500000a0a0 4, priceOn 0xc0300000c030 4, priceOn 0x505a0a0 4, priceOn 0xc0c3030 4, priceOn 0x606000006060 4, priceOn 0x50550500a0aa0a0 5, priceOn 0xc0cc0c003033030 5, priceOn 0xf000000000f0000 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 1 0xe00400082ca8f20247090800112021c1090414b051a10e00060c480000c387021400014102800e0100306040000004783060028500d0002 0x8f0e4a52004006ac01f0102)) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0xcae79706b7e0b522ee06566a00bf00442db60060512e005a006d2f745cc8e059972524fcb42103e7df249000a5b0ff3676d5bff714ef5dcc7611a4dcd64e8f97 0x3fd7860200d8787400002300f05d49105bb39611e65533b46f090d4c00753838cf7dc326d614009e597b7aab664fc3008e0b21000f3c0b9dab00247c1c770000) (pickBlockF k 3 0xdf007e003400be094400ba837d00f2431800dcdb6afdb189eb63fc002dc1478f7ed18a75c3671f99009f8287003b8aa2400e0000ce35a26e3f3c4d17638a4a3e (pickBlockF k 4 0xc9c276003124cd3eacfb00fcf7008dee9f8cfd55a1cea1106d7bb1fdcc3a3100d0d4c6f70bb2510034ae39a052de4034cbd5ab007c7cf92b4e65cefba600e42e 0x15dc86c5472138a2b4a42d00)))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 20 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x5535130a6c6494e0001f1e81f6345a5f35a68c5f1e84f1e45b7c83458a560000056a440000031a4f6d24d0a256000005692813a457ba45000001ea4b000001eb4f1e9235f3424214e3296c1c2456ab5f3d16c3d944748363795c6025730b6c608426da4e0e36c1345b64b4700000861366ab4b64956568241c1483635774b571ea371e1566ab5b5035a743510f24e1e45f4fa4d108541ea4f55b5451b5682856 0x1eb4b503566a9565605c000001e34f8635764c5f000000000068c5b000001e833842563645b74b5b0f2421e3471ea478424e1e92b8284e1e84360b5a0983400b4d6a84e1e357000006093014a4e5523f27a5a6d35a64b5f1ea3b7484e8425a000003634f47c607da5e60a473f25d423578282c373510000035b5a60b4260a5f000004f45a60c5f4c8367704436156000006d2456ea5660a4f093510000000000) (pickBlockF k 3 0x1e83f000006a936000004786c000004086c0395460c5b00000131561e35f5524700000729541ea3333356000005a9541ea436ab476ab531e84774b43603564234f5525d000007d3566484e7d45a29b4b3614e1e8371314e35c5a679361f356350361e83b000001ca546d45e6085a000006f8546a94e64b57691363a357000000000031a373a34f8634f2e828658447d25764c5b34c591e94b36347493566ab57 (pickBlockF k 4 0x3f351758543a34300000492351e1361ea3f3a35b3635f3a0560000031b4b31a4700000558342e824648566f1546ab4f0583427c5e6ac5f2e9281e84b6a85682c5b842421345f29b4f68a5656828000003345a82c5f3645f6023524351421361e14e0000025b5864b4f60a571e81381256861561e93b1e82f8404e1e9434f940000005045e74b4f6024f1e82b840568383468a4e31a3f53944000007da461e827 0x1e933783518125a548346a8366ab436ac5b1e8236335a31b4f3a03600000)))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 268 78 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 268 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x10c4010c05388010140280c0119c01014000010a00100100430648001041100e600403188c028067 0x58c0001005000206512700906030a800008008620010460000220800048001100188c00000321800) (pickBlockF k 3 0x100000000010002380011800832047111004106003003074e6000070000800c001100100de3003a8 (pickBlockF k 4 0x800008101c020000138081028270001300420195241800001100180c1100400108a1042000082 0xc00004e100880)))) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 140 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : treeBlockF 140 210 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : treeBlockF 210 268 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 268 → node i = true :=
  (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (certBlock block3)))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 268) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape22

namespace Shape22Images
def records : List (Nat × Nat) := [(0xf0ff0f00f0ff0f0, 0xefae78000000cf2c70beeb6c0000009e69640000000000006da6580000004d24503ce34c0000001c6144000000), (0x33cc33cc33cc33cc, 0xf7ce78000000b6ca68df6cf20000009e68e200000000000075c65800000034c2485d64d20000001c60c2000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape22.lower (by decide +kernel)
end Shape22Images

namespace Shape23

def m : Nat := 0xff00ff00ff00ff0
def g : Nat := 0x110075003700f70
def stock : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def cuts : List ReplayBound := [priceOn 0xff00ff000000000 5, priceOn 0xcc00cc00cc00cc0 5, priceOn 0xf000f000f000f0 5, priceOn 0xaa00aa005500550 6, priceOn 0x5500aa005500aa0 7, priceOn 0xa500a500a500a50 7, priceOn 0xf00f0000f00f00 7, priceOn 0xff000000ff00000 5, priceOn 0xaa00aa00aa00aa0 5, priceOn 0xff000000ff0 5, priceOn 0xcc003300cc00330 6, priceOn 0xf000f000f000f00 5, priceOn 0xf0000000f00000 4, priceOn 0xaa000000aa0 4, priceOn 0x5500aa0 4, priceOn 0xf000f0000000000 4, priceOn 0xa000a000a000a00 4, priceOn 0x660066006600660 5, priceOn 0x3c003c003c003c0 5, priceOn 0xcc00cc0 3, priceOn 0xff00ff00000 5, priceOn 0x66006600000 5, priceOn 0xa000a0005000500 4, priceOn 0xf000f0000f000f0 5, priceOn 0x440088004400880 4, priceOn 0xf00000000f00000 4, priceOn 0xf00f000000 3, priceOn 0xc0003000c00030 4, priceOn 0xf00f0000000000 4, priceOn 0x840084008400840 4, priceOn 0x3c003c000000000 4, priceOn 0xf00000000000f0 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 1 0xe051850c1d40002508e60e3408602175030258016200c6210402082000830b0600005022420602300891618000001c0001a180080240701 0xa0911ec20628a0114005c109160c082)) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x53810fc100031812c46f845821521374980a4e2504e54000d800c03e9051e0000279e6004580110008001ceaa00baec94ae3b1d10cb7729a0007322a0822127a83c3ab66f234acb8 0x900060002783c00404820c025500071961475995540039a0054000b9d05cd318344bc00003ad400054800244e1bbd942004a0014e4001b2400727a10dea03750003ce72c134ca98) (pickBlockF k 3 0x69078001e0d27cd8d3658fc0c474cbf000946e87022001a094003d471e974c014171b800002011ce04a8a53c0203a456eba62979d81106ae5a8d82e0548040390b8b040000946aaa (pickBlockF k 4 0x26161482b003609806773009a940eb98845a673780e0d789ecae5c3208034bc168008082791b12e84063b14a7b1e3d59a0011a5876e934394f46739a5018402584c72d772801d676 0x6280000f33b3f94ecc1f2f0d6a7003516c5717228f45144800daea38af4a66c)))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 20 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x5825f89c574d83717356000004d8436c024580562316c5cb4e2b0467005c4d9336c12421856580348515b5c13a4db4b709240000070824000007534a2c845293454d93b00000000005136c2445f00000633560000021c5b000002b0560f0443325f494573bb57330531a01561346240562424b3305f3584d751461b45a000007545b8b8358212475156134571c9497d25c8512b2912b8e14c729441b8340535d 0x5b34b000005825b000008515f7295c000004535a41b454da377545724457000001d84668a441f237179461f24f77a380000055c524d93776956000002425b1f2574db474c4582b45b2a1441934500000000004da47200540000063846000000835a4d94f242473bc5a4d813000004945b000004d84706944029541f242000004d92f77834580244416c514584d83b000002913b5b3430296c4d82b5803c0c96c) (pickBlockF k 3 0x2935d1f240000005bc6827c5a2346c3535d4d8234d8171f35f218541f3575c14a8614b00000490564d8335c24a5b34f000002934d1f24e0000068a5c6524e241568614f750158ab5a1f05629237000000000013015778381f15b1f24c0001f21846769461f15f1f14375246053457d25017a4a4d84b4cb565802c514601a1566595c778355805c630357793476c571f13b87b464b04d000004d84f1f45676a46 (pickBlockF k 4 0x4da3b3e3546084486b5c000008ca401f14f5c230131564db4f6786c8ba381c94d1f45a4da4379246853564db434f95a4d81f2425f55c5a4d92b2cb450e35d841291935d1f12b33153000001b35a4924b5b347031442925f41a48031540845a4d45a6585c492434e347170350000041b555295a5c824611474d94b21c573305d4ed680b15a5ca471f05a3b84d320444d81b4da3f1385219349000004d82f5ca4f 0x6504e00000000001f1374e34f4d93f2404649046291534d8276a45e7b845000005ca39852571f45358054083564d83f293475c846000006796c612464da333b16c1f45b35a3b)))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 284 82 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 284 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x4b81100003a89400ac62a88200000220d400166010040188a328d421aa2e30002524c42004204a00 0xe04980018853000d203c200a4e0688200ac60008800000951400180608380908003001db00800) (pickBlockF k 3 0x8ac007100048c5150003028009b8005800200ca00380e1184a7384d02c640083a1804172b5a00e2d (pickBlockF k 4 0x580c0039cb220a104505084079804404c6e20003280ab000061b82018009389c4000620004018166 0xa02800208030004e0c82300000081c6)))) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 140 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : treeBlockF 140 210 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : treeBlockF 210 280 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlockF 280 284 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 284 → node i = true :=
  (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (joinChecks (certBlock block3) (certBlock block4))))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 284) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape23

namespace Shape23Images
def records : List (Nat × Nat) := [(0xff00ff00ff00ff0, 0xefae78df6d74000000000000aeaa689e69640000000000006da6585d65540000000000002ca2481c6144000000), (0x3333cccc3333cccc, 0xf7ce78beeaea000000000000d74c709e68e200000000000075c6583ce2ca0000000000005544501c60c2000000), (0x5a5a5a5a5a5a5a5a, 0xfbcbacef9ae9000000000000db49a4cf18e100000000000079c38c6d92c90000000000005941844d10c1000000), (0x6666666666666666, 0xfbadb2f79d71000000000000baa9a2b6996100000000000079a59275955100000000000038a182349141000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape23.lower (by decide +kernel)
end Shape23Images

namespace Shape24

def m : Nat := 0x3c3c3c3c3c3c3c3c
def g : Nat := 0x14141400341c3c
def stock : List Nat := [0x1414141414141414, 0xc0c0c0c0c0c0c0c, 0x3c003c003c003c, 0x3c3c00003c3c, 0x3c3c3c3c]
def cuts : List ReplayBound := [priceOn 0x3c3c3c3c 5, priceOn 0x28280000282800 4, priceOn 0x1800180000180018 4, priceOn 0xc0c0c0c0c0c0c0c 4, priceOn 0x3030303030303030 4, priceOn 0x2424242424242424 4, priceOn 0x28282828 3, priceOn 0x3c3c00003c3c00 5, priceOn 0xc0c30300c0c3030 5, priceOn 0x300c300c300c300c 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0xe29) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x7dc90e431500b6873700f4000050) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 13 6 (fun k => 0x348fb46da5651f25e000ca5e12803e000c958000001a4b) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 15 4 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 15 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 15 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 15 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 15) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape24

namespace Shape24Images
def records : List (Nat × Nat) := [(0x3c3c3c3c3c3c3c3c, 0xf7cefa000000d74cf2000000b6caea0000009648e200000075c6da0000005544d200000034c2ca0000001440c2000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape24.lower (by decide +kernel)
end Shape24Images

namespace Shape25

def m : Nat := 0x5555555555555555
def g : Nat := 0x115155501555555
def stock : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def cuts : List ReplayBound := [priceOn 0x5555555500000000 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape25

namespace Shape25Images
def records : List (Nat × Nat) := [(0x5555555555555555, 0x7e07c07a07807607407207006e06c06a06806606406206005e05c05a05805605405205004e04c04a048046044042040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape25.lower (by decide +kernel)
end Shape25Images

namespace Shape26

def m : Nat := 0x55555555aaaaaaaa
def g : Nat := 0x115155502220a2a
def stock : List Nat := [0xaaaaaaaa, 0x1111111122222222, 0x50505050a0a0a0a, 0x55005500aa00aa, 0x55550000aaaa]
def cuts : List ReplayBound := [priceOn 0x5555555500000000 7, priceOn 0x55550000aaaa 5, priceOn 0x55005500aa00aa 5, priceOn 0x4444444488888888 5, priceOn 0x50505050a0a0a0a0 5, priceOn 0x50055005a00aa00a 6, priceOn 0x4444111188882222 6, priceOn 0x44004400880088 4, priceOn 0x55005500aa00aa00 5, priceOn 0x55550000aaaa0000 5, priceOn 0x50500000a0a0 4, priceOn 0x1414141428282828 5, priceOn 0x55550000aaaa00 5, priceOn 0xaaaaaaaa 4, priceOn 0x1144114422882288 5, priceOn 0x5500aa000000 4, priceOn 0x550000aa000000 4, priceOn 0x5500550000000000 4, priceOn 0x5555000000000000 4, priceOn 0x4444000022220000 4, priceOn 0x500050000a000a00 4, priceOn 0x4444444422222222 5, priceOn 0x505050500a0a0a0a 5, priceOn 0x5050505a0a0a0a0 5, priceOn 0x1111111188888888 5, priceOn 0x5500550000aa00aa 5, priceOn 0x555500000000aaaa 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x50053e00280052e18484261050d0200a020a10011007c28412081040a3018c10100800c240870000484) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 1 0x2fd3a8526a65b85400235924c0000800fc7d988a6004ab6400aa3f80196493d9304a8e631dcae50052ad56f0630ec56df6d2b474f6091999897003fd1edd138e9dcf27d85c6294 (pickBlockF k 2 0x67000c8f40b8e9c8b866a41704c263315e5927085b23d111cc02d900051ba41332749282458f572005088800002d001c26056178061e003b1808342801404533909b2c76180c6081 0x6a4eac860d269b84002b001e88c8a0026000fc80225ea000e000802e001b478b65c17d3ab12b0880a72))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 19 6 (fun k => (pickBlockF k 1 0x3a971be2bb4b4b074b71a51979adb492700000ce95979af8a1460000026d7000003bc605e2acd2d3d780a000004c26904568000043c57824b600001a4a7af3576928e988e00d279496c6f28c4b1b1a525c12531d04824d1c94b60b35b4448905169a49daa85c692862451e082634a47872ad464a1309c3eb54000008491076b4403585c266d24fe0529d1457a3048bc55048a798241 (pickBlockF k 2 0x1d48800001462d2f353a324824d3d19aa35c58166af0495cd8aa51a46946d8720f01d2f83b565448ed252d709f81a472e48f0497e8d260001f00000d28ce50363492f516ac2cd7c0d25af15c654acee1b1a49980000a3488ded2c0000000001068a0000045aed1356110b884091381a4394600000a892da51fb4a376968600000b927b805c3048a4c11059a9c095303486609241d29b6b5c 0x2e13b6949ed290da51dd23455c26ef11b000001456800000241296c9a2a04700000988d000002f13c074ae7ad59301a00000106ba00002892b3492b00000e4d517dac09137424a8d248d789a1824d7d26836571a49bb4b47))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 165 48 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 165 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 1 0x342008500014460000d30c80004017800200000308016bda700405034223000303020184a218033 (pickBlockF k 2 0x28004004a05018500421800016840000041288000b40001400300451004500800180003052699420 0x1000212c0b0180d0000008060000a00000d0000030020))) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 140 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : treeBlockF 140 165 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 165 → node i = true :=
  (joinChecks (certBlock block0) (joinChecks (certBlock block1) (certBlock block2)))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 165) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape26

namespace Shape26Images
def records : List (Nat × Nat) := [(0x55555555aaaaaaaa, 0x3e03c03a03803603403203002e02c02a0280260240220207c07406c06405c05404c04403c03402c02401c01400c0040), (0xff00ff00ff00ff00, 0x2802c03803c02902d03903d02a02e03a03e02b02f03b03f2003006007002403406407402803806807802c03c06c07c0), (0xffff0000ffff0000, 0x3003203803a03103303903b03403603c03e03503703d03f4004806006804404c06406c05005807007805405c07407c0)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape26.lower (by decide +kernel)
end Shape26Images

namespace Shape27

def m : Nat := 0x5555aaaa5555aaaa
def g : Nat := 0x115020201550a2a
def stock : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def cuts : List ReplayBound := [priceOn 0x5500aa005500aa 7, priceOn 0x4444888844448888 6, priceOn 0x5555000055550000 5, priceOn 0x5555aaaa 5, priceOn 0x5050a0a05050a0a0 5, priceOn 0x5050a0a005050a0a 6, priceOn 0x5500aa005500aa0 7, priceOn 0xaaaa0000aaaa 5, priceOn 0x5500aa5500aa00 7, priceOn 0x5555000000000000 4, priceOn 0x5555aaaa00000000 5, priceOn 0x5000a05000a00 4, priceOn 0x505a0a00505a0a0 5, priceOn 0x505a0a0 4, priceOn 0x4444888811112222 5, priceOn 0x404080804040808 3, priceOn 0x55aa0000000000 4, priceOn 0x5500aa0 4, priceOn 0x55000055000000 4, priceOn 0x5500aa00005500aa 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x1912a5e100c20020013d8a0505a23910200804) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0xcc8d4325713c0000beae7ed4b548008249f21b003000070017739b4980b21f31a159d0bbf4d17a007f007a760000d5cdf35ce0479f6ffa975a9e3600a8001a2a 0xf2ec37ba11fb2a42000e98dc89942686ede13591636005a365b1efa077b7316c2060001b100132c3d64)) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 18 6 (fun k => (pickBlockF k 1 0xbf16ce15696d1e113f9c158915f0000000000c55e5a4ba41b3393f71181ac6c00003006c9e118305a345580000ba51800000d1680000968ee5a3f8e5b1d8541d169d858840eee856840ff336ca6558905f844ec9153844cc00007116000009a519645a00000000084d1e693c8451ee846844de59469691eec5b6adb110568915d0b45840dc00008916c0000445590836 0x1c56af846ba55a10474055de838228fce25684d2c0000bf15e101bced76101320d76994696d2ef856228ee9a568d163435d00002101fbb15c9053a716e104b840ce114b3cd26993c7a0d10356000029c57228dc00008405deb560007ecb49)) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 106 30 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 106 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => (pickBlockF k 1 0x71041b0030731300121020100030105150132720301000110501021134303054 0x252370024070121201030002533102220102603105)) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 106 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 106 → node i = true :=
  (joinChecks (certBlock block0) (certBlock block1))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 106) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape27

namespace Shape27Images
def records : List (Nat × Nat) := [(0x5555aaaa5555aaaa, 0x3e03c03a038036034032030bc0b40ac0a409c09408c084001e01c01a0180160140120103c03402c02401c01400c0040), (0x55aa55aa55aa55aa, 0x3e03a03c03802e02a02c028dc0cc0d40c409c08c094084001e01a01c01800e00a00c0085c04c05404401c00c0140040)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape27.lower (by decide +kernel)
end Shape27Images

namespace Shape28

def m : Nat := 0xaa55aa55aa55aa55
def g : Nat := 0x15025502550a55
def stock : List Nat := [0x55005500550055, 0x2211221122112211, 0xa050a050a050a05, 0xaa550000aa55, 0xaa55aa55]
def cuts : List ReplayBound := [priceOn 0xaa55aa5500000000 6, priceOn 0x8844884488448844 6, priceOn 0xaa550000aa550000 6, priceOn 0xa500a500a500a50 7, priceOn 0xaa00aa00aa00aa00 5, priceOn 0xa050a050a050a05 5, priceOn 0xa000a000a000a00 4, priceOn 0xa050a0500a050a05 5, priceOn 0x55aa000055aa00 5, priceOn 0x8040804008040804 4, priceOn 0xa05000000a050000 4, priceOn 0x55aa0000000000 4, priceOn 0xa0500a05a0500a05 5, priceOn 0x550055aa00aa00 5, priceOn 0x8241824182418241 5, priceOn 0x44004488008800 4, priceOn 0x550000aa000000 4, priceOn 0xa0500a0500000000 4, priceOn 0x8844000000008844 4, priceOn 0x2244224422442244 5, priceOn 0x8040080480400804 4, priceOn 0x8844221100000000 4, priceOn 0x8241000082410000 4, priceOn 0x8241824100000000 4, priceOn 0x8844000022110000 4, priceOn 0x840084008400840 4, priceOn 0xa5000000a500000 4, priceOn 0xa500a5000000000 4, priceOn 0x2244000022440000 4, priceOn 0x2244224400000000 4, priceOn 0x44880000448800 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 1 0x268d7000064482020870000081011c04013047820010002020054708245c0060008082023410600005800028c01081020000003043818282 (pickBlockF k 2 0x4004d6020c08004284ae241400100900000e14288200018744203041c1c70302004042e00783080c282000020002180820e0cb002008403 0x1019385026401c520808f1a1cb830050189060c008))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x4701136f4118c1ca385434d4e93339941e9b7f2a00072608c0006343840025233800c2842008d24000d9651cba54b241c450925d5cd30cb6050d66cabc5c5b5a8ec5200632b00000 0x1000864932b1d1d875422bd3c5a1a0cd42191f3c0829800068f06e638d4e8525c800d23480230006b06971fab0599b000825700d8a007d84076007a3cc7a961d20da4b84f05d0629) (pickBlockF k 3 0x16000c4d608051987d4b9987e5f13800ea886d9fcda08320557e3473355c4004c1482c5841358c01200949d6d86d000929c0008120d958261983a60a89909850be420b634349d2a2 0x2d001887100001daf84b08d7ea76c00060e72c95cb4930900054004fb85fef30da8c486e0b360c68166000f63f5401dcc2000000d41000000e8c278171881744908006f453dc2201)) (pickBlockF k 6 (pickBlockF k 5 0x4500000001e3e58010692e48cf047a48e0e429829109b660b5665a27244000000109cc405b349b6a553215e600003256a00042a54470088a56aff27bd828ec001c92a00000ac7eb3 0x53800008417001c82430bd940e16213572473f1159e005faa53ef97411c6a657aad8001144acdca5f46371620f4d800cc7b2f09cd4d52d18c00e404175cec93e82c145f743ecbac3) (pickBlockF k 7 0x439e0bc43343e800eb00258ac0076b914c930fa602a562d9617e18248dcc83a763192e535c2c8cc7861a4d4e2319231442d7b0d1ba170a325d8980e80000216485002b864000f830 (pickBlockF k 8 0xca71de215138c84f56907c5086002bdb6163a001b68d1897848c80037414f5002b02000002edb40028bdc7613019e470005c9ec58ea3b25496a231800b4001f2ec9af97fa81ec0c 0x3087c7e22589806c00))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 21 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x52836142539c12643813c648978dd1608f6842d0247d8a6992068a16967786c50db01ac4d09c6a888834580a601e098000000745b65c1aa949b000000aca5f3249eacc981c026e3594e57436000000c9482db9576dc93b02099538b0000002851b3671606b4b4ed05c6f1a8890d440e2ac9405d432300c80b4ee06a9e3596ddad1420d9c027ebd15c5f5a4942d3c1069cb993523e2d81e5583a04a00000310aeab296c0000000000 0x374ab02c514ef6c0f593d23c1e94e159664d89c8356b02abf1155e7470c2035111b02dc0b45a4d8c414e28519aca1755947eacb570000037e4f56009877c6c0589281e159590ba5e24457c9280000008288221542703629495000000ec34254db0083159924762a9366dd1a9149680000050a426a9a42ba5b0ce698000005089294296da68ac0000028521ba45b0c929aae45a23dab39a8e1eb08ac7825648938ab1683e690dba4d) (pickBlockF k 3 0x7b632000001d26c07ea4871630302d2466692be945669a8a18550c80bad504474da4000001ce46a55c585f42e81e5680f684cc348119a83248fdc16a2073561562b1421398506800000271b63a61119a692e00175642fb665b085488df9276dd2bbd6095b38c0b046823da1800000702c801b6c0000014295c2609a3fa5c6fda738049d4d288bba442851fb36d457504a1c15634a2b19a4d5b78b62d4606cdb00789b15808877135 0x809a4800000cd46a50c5b00000000000216d80e35832518890d41bf686f585d0409a000000552acfea566b51ab2495d8d8b4a415d4ae2c8000007b6a0000007e1acc04114386acc41426049520ed259b49abaa56649a9878090644b4070355d1a8800000a709cb04507f492b9a0d0556925b15500000000001b726acb93500000000000a1476c935160522b2e8d4418b4c0844701a384051000000c935f701238400f0a749a5bb40)) (pickBlockF k 6 (pickBlockF k 5 0x1202e0000000000000000648ae8dcd81882acacb4965d1bbb05687c2ac53956081a41964f4a14961b2347ada4b2497c8f4aed6b540fd1ab7ed684c6a8e2a6c23cab2b294c0000000000000003d64941627a1e25464922a9a1103a4ac9913c6151ab2455d9a48a00000000004109692828a000006052e9251598107cd345a071a02d48e0c5288c0b516489fbb0d6a0825a06238000003249748f69c00000000001960f4c46a61e16c 0x6cc2600000000000df8564a1190000005a4c8a986c594aeb2494dc148ae012f6fdab3ed1697d05ae0b49160a68a0d698f24a000001212eae8974a704caea600fcad336d04a16aeafa563f522088da000000c82382851bb808edf06d850c570391ab5a935c1254e0147565af800001596b6bea326f89a3ec55c0f6b49916474a360431800000050a4f49d2202c175422ae1b1345092b39c4d45a4a8ac857431b237e55dc005e1f956) (pickBlockF k 7 0xfb8009d926b68935056522b24d5c00000c925b000003800fdd126a000001c0aa3244dd8569c7046429dab02cd25d82ac50a4e320aeb34975bf29eae04d49c12156d800e49adf3544f12ab78174d247ae906c0d81a372db0e10bac9a35635ad324514a14ac98a5860499380d2df06a8c98355d0ae2b2d45c008eab1344a1a4b8092d56068e023f4e51a800000000006205d2851d38a951b746e0735a09a2d000001538c050856 (pickBlockF k 8 0x431b637e95d0728adfb4229d1a8b11699b4badb94f2852d37c0d1c006ec915f000000a0558a72b4a6c640392b8000001046aacb537aca2b6e158ef2d8e69340000001e138364701fa4d00000240d44c9044000000000038a491d106a000005dc921ba935c54c8be8452849b2b7151c14ba0000028523b7f16d594ae623510391baacd519269250b5b3289a000001746a000000071a1010d21b76acaca3b11496be05b1202ba50956 0x57c12bd89706648a47b5a8162c87ed59594ba00000))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 521 152 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 521 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x40020200410008308060180010000100043100013ac404002010020100003884009800410000f800 0x84000480201c0000003000c5000630c0001806f188000008300000001600000000c004012040403) (pickBlockF k 3 0xa002006000024030000000040018010086000ca001c00384001801c0480038860800010800000020 0x180600002002c601800103460180004000008c4100400000001080000001000005846008c0008c00)) (pickBlockF k 6 (pickBlockF k 5 0x218025000030002300140084000040000c2004880000201024348002000000004000068 0x8001080670020268035000200004000803080005900510c21080a14944018005080200001210405) (pickBlockF k 7 0xa01140f000400140910487081a008063008011740308020084600040308686100000086c08001 (pickBlockF k 8 0x1000000c000040a40001084000080000000004000006f000002b50118c04001400000100c00 0x1800118020))))) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 140 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : treeBlockF 140 210 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : treeBlockF 210 280 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlockF 280 350 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5 : treeBlockF 350 420 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6 : treeBlockF 420 490 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7 : treeBlockF 490 521 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 521 → node i = true :=
  (joinChecks (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (certBlock block3))) (joinChecks (joinChecks (certBlock block4) (certBlock block5)) (joinChecks (certBlock block6) (certBlock block7))))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 521) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape28

namespace Shape28Images
def records : List (Nat × Nat) := [(0xaa55aa55aa55aa55, 0xfc1f41ec1e41076074072070bc1b41ac1a410660640620607c17416c16410560540520503c13412c1241046044042040), (0xaaaa5555aaaa5555, 0xfc1ec1f41e4106e06a06c068dc1cc1d41c410660620640607c16c174164104e04a04c0485c14c1541441046042044040), (0xc3c3c3c3c3c3c3c3, 0xfc2dc2f82d820b90b10b80b0bc29c2b829820a90a10a80a07c25c27825820990910980903c21c2382182089081088080)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape28.lower (by decide +kernel)
end Shape28Images

namespace Shape29

def m : Nat := 0xaaaaaaaaaaaaaaaa
def g : Nat := 0x2020202220a2a
def stock : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def cuts : List ReplayBound := [priceOn 0xa0a0a0a0a0a0a0a 5, priceOn 0x2222222222222222 5, priceOn 0xaa00aa00aa00aa 5, priceOn 0xaa00aa00aa00aa00 5, priceOn 0xaaaa0000aaaa0000 5, priceOn 0xaa0000aaaa0000aa 7, priceOn 0xa0aa0a00a0aa0a0 5, priceOn 0xaaaa0000aaaa 5, priceOn 0x2288228822882288 5, priceOn 0xaa0000aa 4, priceOn 0xa0a00a0aa0a00a0a 5, priceOn 0x208020802080208 4, priceOn 0x2222000022220000 4, priceOn 0xaaaa00000000aaaa 5, priceOn 0xaa000000aa 4, priceOn 0xa000a000a000a00 4, priceOn 0x2222000000002222 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x2620b04508400) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x7beee403b400b6877d3c370013d100c94ebf4100149a970037c700a3bfbef800f8d493007734) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 17 6 (fun k => 0x110bc8b5e44290a10ce06800008e28a2578527ca25e142780001106a293200000a90a304b2844141f8000098a02833341c80002349c2b43000046139c27c895215270000118a4001f50290000146bce349) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 38 10 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 38 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x222100000010360840000000a0060020b20072) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 38 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 38 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 38) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape29

namespace Shape29Images
def records : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 0xfc0f40ec0e40dc0d40cc0c40bc0b40ac0a409c09408c08407c07406c06405c05404c04403c03402c02401c01400c0040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape29.lower (by decide +kernel)
end Shape29Images

namespace Shape30

def m : Nat := 0xcc33cc33cc33cc33
def g : Nat := 0x13041300334c33
def stock : List Nat := [0x4411441144114411, 0x33003300330033, 0xc030c030c030c03, 0xcc330000cc33, 0xcc33cc33]
def cuts : List ReplayBound := [priceOn 0xcc330000cc33 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape30

namespace Shape30Images
def records : List (Nat × Nat) := [(0xcc33cc33cc33cc33, 0xffe082efa082082d74082c70bee082aea0820829640828607de0826da0820825540824503ce0822ca082082144082040), (0xf0f00f0ff0f00f0f, 0xffe104f7c104104aea104a68df6104d741041048e21048607de10475c1041042ca1042485d61045541041040c2104040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape30.lower (by decide +kernel)
end Shape30Images

namespace Shape31

def m : Nat := 0xcccc3333cccc3333
def g : Nat := 0x4131300441333
def stock : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def cuts : List ReplayBound := [priceOn 0xc0c03030c0c03030 5, priceOn 0x4444111188882222 6, priceOn 0xcccc000000003333 6, priceOn 0xcc003300cc0033 5, priceOn 0xcc330000cc3300 5, priceOn 0xcc003300cc00330 6, priceOn 0x8844221188442211 5, priceOn 0xcc00330000cc0033 5, priceOn 0xcccc333300000000 5, priceOn 0xc0c30300c0c3030 5, priceOn 0x8484212184842121 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x23001933000099bb00) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 12 6 (fun k => 0xf4700001ff43000000f4ff4b000) i
def forest := unpackIndexedForestF stateCodes 9
def address := addressOf 0 9 2 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 9 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 9 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 9 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 9) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape31

namespace Shape31Images
def records : List (Nat × Nat) := [(0xcccc3333cccc3333, 0xffe082efa082df6082cf2082082b6c082a680829640828607de0826da0825d60824d208208234c082248082144082040), (0xf00ff00ff00ff00f, 0xffe104f7c104bee104b6c104104cf2104c701048e21048607de10475c1043ce10434c1041044d21044501040c2104040)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape31.lower (by decide +kernel)
end Shape31Images

namespace Shape32

def m : Nat := 0xcccccccc33333333
def g : Nat := 0x4044403331333
def stock : List Nat := [0x4444444411111111, 0x33333333, 0xc0c0c0c03030303, 0xcc00cc00330033, 0xcccc00003333]
def cuts : List ReplayBound := [priceOn 0x4444444411111111 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def forest := unpackIndexedForestF stateCodes 1
def address := addressOf 0 1 1 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape32

namespace Shape32Images
def records : List (Nat × Nat) := [(0xcccccccc33333333, 0xffe082efa082df6082cf2082bee082aea0829e60828e208208275c08265808255408245008234c082248082144082040), (0xf0f0f0f00f0f0f0f, 0xffe104f7c104bee104b6c104df6104d741049e61049641041046da1046581042ca1042481044d21044501040c2104040), (0xff0000ffff0000ff, 0x12080832081052081872088212088a32089252089a720820861920869b20871d20879f208e39208ebb208f3d208fbf)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape32.lower (by decide +kernel)
end Shape32Images

namespace Shape33

def m : Nat := 0xcccccccccccccccc
def g : Nat := 0x4044400444c4c
def stock : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def cuts : List ReplayBound := [priceOn 0xcc00cc00cc00cc 6, priceOn 0xc0c0c0c0c0c0c0c0 5, priceOn 0xcccccccc00000000 5, priceOn 0x4444444444444444 5, priceOn 0xcccc0000cccc 5, priceOn 0xcc00cc00cc00cc00 5, priceOn 0x4444444400000000 4, priceOn 0x4444888844448888 6, priceOn 0xcc000000cc00 4, priceOn 0xc000c00000c000c 4, priceOn 0x4040404040404040 4, priceOn 0xcccccccc 4, priceOn 0x4488448844884488 5, priceOn 0xc0c00c0cc0c00c0c 5, priceOn 0x8844884488448844 6, priceOn 0x4040404004040404 4, priceOn 0xcc00cc0000cc00cc 5, priceOn 0xcccc00000000cccc 5, priceOn 0x4848484848484848 5, priceOn 0x4444444488888888 5, priceOn 0xcc00cccc00cc00 5, priceOn 0xc0c0c0c00c0c0c0c 5, priceOn 0xc0000c00c0000c 4, priceOn 0xc00cc00c 4, priceOn 0xcc00cc00cc00cc0 5, priceOn 0xcc0000000000cc 4, priceOn 0xc000c0000c000c 4, priceOn 0x44004400880088 4, priceOn 0x48004800480048 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 1 0xc046060230c41120c4800e3c0009a1001600000101420501001809e0e0000808305801a001010a1428526084000a002000a00584220829a 0x4a90400d892224302160c38b04980800a14204060938218115010610c8d04148060000082006088a140018c0004012)) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x4e24d5a5a26abc322f03a08002a69801a87a80055ca002dbcd3e855a140749f003ed60fe002c5487251bd0c2146eaf8042c28bacfcc21c11574a52f800bc705326100ff1fa6912ef (pickBlockF k 2 0x7b3ad9c413e80072c90023c68001a31000c95881930c017b457a2515b39d2a6041a400003c110002d59001ea7e0005d9c923133d2cb8198fc00004f32c668b729b936b4002b5ead4 0x1eb3400ac0b8e400b664ab15ec450800007e0020cc28639ae5deb4000e5127d748011eb35b90c468b28a41ea423897422466a3e1c47a23b0140f42e20800942082dc0ec0011d20c4)) (pickBlockF k 5 (pickBlockF k 4 0x4f1e5d2a2223743878369c100e50a3dc96b50ab0554bc75368b04e68b7c008c6c0fd6eba29164000d760cdbeb2129f514cf45b69fcab709140cd46db3c00f61200000002724c44b4 0x562c56a0065a856600559d942007fa69c42e2d0d4366c5a224903244398908272088c6001db545000789c540d1002310e5a0f2cd2c1b76a5da8707532c00053d81850c53a000007c) (pickBlockF k 6 0x432317090711e98a0a568001af8768cc6e53002f0ae65289e13800350f994d6002200aae4e995302423a80309c4c1e5bc6c07088004b630ec9288000011ce5293f000e130a41dc07 0x19420002d3154e88368f5948a6d8bc000124894e8001e32090be)))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 20 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x1e0269824296a52778464325298c6c7e83432a48a7a5e0a060000002b84e4993c00000432434312f7c85c2282f7ca5000000a81393d14c38c5b58a5e9b815722525db526a02400000a123338244b6b5000000478444314fc405c5d8156085c9bb5e418252845fb12443f1440312f38c570a260bd9377f123785606bc606ea504693960b50000006a8249813f39c528f82ea104c9824b6a1244692f4313178360 (pickBlockF k 2 0x8f83c2181698033c792f5a250000000b123bf845000001e2358b92400000980237b24600000981232845b6693c4784858939721356bc6c1e24598017469238fa43c9b5e34c53568343635000000000007b4539804b00000bc8169bb50000002603898243000008f946b6b5cb413ec9a430a06c9982e799529812f58a520000000000983430114e2825e4393c2f83c8d04d434522603400000c984aa102ec9946 0x22923479440000027c50228239813b000005e02cbfa5ec9c5320a5e77844431230000000000c9846000005dc526f94199a3f01a44bd13420a52b695c000005db5e260355d81baf82500000c994f58931bd9237d8607784cac9457f12f9d93e7c9514345eb1044c99473f23f15144bd93b431435d95e0a16c2b93938c5338c5f9803f5da53b6a500000060b5c3bb50b313398037c8c520000098233261391e24d)) (pickBlockF k 5 (pickBlockF k 4 0x88c52c9c5f7c950a123f11824284577213d983479d93284c529802f1e4500483438815998460e35e431539801b7135298a60204505d81720b52a784d9824e3a046000001f8274314130244c994aafa5e341448f846000007815c7da6c60a50bd034bd92f9b946b692f72b4a99a333f233bc8467b25e7c95c522526b960c9a4b981332fa33a8238000002b9310e35200000000000000003123189506612498147 0xa393e579455784500000b6951578442ca4600000b013c9814304838000004315f9803b9834fb69230001f2fa3fa393228025a7c52b715e0b12fb3934b0350b313fc7923b735e1e451b593c5dc5e000006f9319801384b5e000005b944048351fa37b745200000a124b18a5ca10465a15cb10489bb523894674a5e13b507c8503f02e6a25402a3c0000043139c985eaf4507d960a225c2f82e0000000000c9b52) (pickBlockF k 6 0xb41329814f2c825c4560ca1249804fa134bc98529a4580000020c5234c5f978340b233a256066024000005313134a4a98047b31230b1333895e000008684472352a104443453000007235e28453c995f9814b9823b84b52b1944c1c514325e4b034469497d86c88b5a74c5e7e9348a9413514000000608509834b98137c9a53339240000000000c995e39b52bfb45bc844000005d95f43253c415c980430b13f 0x6ba6c66815000008fa4b9801fb3233282460e152b695020931c8b527225e58c5200000b312fa12476692e9896c0000098c6034a5234b5e8b824)))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 407 118 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 407 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x620023000122401000091d4a0080211350001c0100121010e0280202816d30001080010882048426 (pickBlockF k 2 0x2882000122031200000029401280845840100000088003802000860080490040008400100c1008e0 0x158000004022800100405024030002b001615802100069baca05a4e009d213940410000000e0)) (pickBlockF k 5 (pickBlockF k 4 0x5a465014030040608020488600b56400008081a000800014050941408403080212840400000000a7 0x401a80029c202080501400205204562030120008400850b008a2000e00004148c025880e10008) (pickBlockF k 6 0x1004018420002400000000830000030c490002218040201210142900002090e0000fa0980102455 0x200800008c17004091040059081)))) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 140 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : treeBlockF 140 210 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : treeBlockF 210 280 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlockF 280 350 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5 : treeBlockF 350 407 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 407 → node i = true :=
  (joinChecks (joinChecks (certBlock block0) (joinChecks (certBlock block1) (certBlock block2))) (joinChecks (certBlock block3) (joinChecks (certBlock block4) (certBlock block5))))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 407) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape33

namespace Shape33Images
def records : List (Nat × Nat) := [(0xcccccccccccccccc, 0xffe000efa000df6000cf2000bee000aea0009e60008e20007de0006da0005d60004d20003ce0002ca0001c60000c2000), (0xf0f0f0f0f0f0f0f0, 0xffe000f7c000bee000b6c000df6000d740009e60009640007de00075c0003ce00034c0005d60005540001c6000144000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape33.lower (by decide +kernel)
end Shape33Images

namespace Shape34

def m : Nat := 0xff00ff0000ff00ff
def g : Nat := 0x10017000077007f
def stock : List Nat := [0x5500550000550055, 0x3300330000330033, 0xf000f00000f000f, 0xff00ff, 0xff00000000ff]
def cuts : List ReplayBound := [priceOn 0xff00ff0000000000 7, priceOn 0xff00000000ff 7, priceOn 0xf000f00000f000f 7, priceOn 0x5500550000550055 5, priceOn 0xff00000000ff0000 5, priceOn 0xcc00cc0000cc00cc 5, priceOn 0x3300330000330033 5, priceOn 0xaa00aa0000aa00aa 5, priceOn 0x9900990000990099 6, priceOn 0xf000f00000f000f0 5, priceOn 0x3300330000000000 4, priceOn 0xff000000000000ff 6, priceOn 0xcc00000000cc 4, priceOn 0xa000a00000a000a 4, priceOn 0xf000000000f0000 4, priceOn 0xf000f000000f000f 6, priceOn 0x5500550000000000 4, priceOn 0xf000000000f0 4, priceOn 0xaa00000000aa 4, priceOn 0xc000c00000c000c 4, priceOn 0x3c003c00003c003c 5, priceOn 0xaa00550000aa0055 5, priceOn 0xff0000000000 4, priceOn 0xf000f0000000000 4, priceOn 0x33000000000000cc 4, priceOn 0x50005000000a000a 4, priceOn 0x1100110000880088 4, priceOn 0xc300000000c30000 4, priceOn 0xf00000f00000 4, priceOn 0xf00000000f00000 4, priceOn 0x30003000000c000c 4, priceOn 0x55000000000000aa 4, priceOn 0xa500000000a50000 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through4.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x4014000502000180c000100a02018000e01088040e24008000402000581e010583002081b0080408008700000000141e0000080060e00004120e0202802140b8000203048080001 0x200000390782c50000102400020a048020303834020a000100002000001a000481c08050000000270102c0402000500e07008100205000d80e010a800000d000100604080180002) (pickBlockF k 3 0x300000040100006010101c0016028301e0001024060501074b8020084018140000c0800000a40400000101a06078040600000101200000006e010402816020002c08030507c2e02 (pickBlockF k 4 0x287c0413150001401020101e020581c081d02008060203010000a0100004280d8540a140000800010606c28390001014000004c0a06000083800028380a04028342005010d02002 0x4f80c20030000e030101836101504834063000c3a15060000c05032000c0c078c402030301c02202505808350101458000880006000b80c5a1a09804101c0580400000c0201e16)))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x278c0a08a65b307a7f23800aa04660388eff5e1c87c4725974d24d128d9785a0840014fc002e90e225813000d847819ba0044378b4e369a854c567e289fa9259b311c2069b74b67d 0x12adcf8906328c98001a8e0000e39059c50049001e6f72a889d4e3360d024071a3bd3400360ecd68421188481409a8dea6a581a45ab257aa9c2b44a850388c688f400061f390000b) (pickBlockF k 3 0x18ba15c176408d46d11d1ad9e4d2e9e53e821880000f818a847a002c0f9a298453d000346597800d65f8509a09488009c9b498acce1300274000000280c87d52b2c30ba6c82400cf 0x1dbc0a21360358964f233ac2e000009d7e5a002bc4cc672814a2d97a3e5483f3b80598eb7919856212f86c00db66369e6e660079f80d001ac6cf328a300000172780e137130d787a)) (pickBlockF k 6 (pickBlockF k 5 0x2c1ed2c510005000f177001e8cd5e2992e057f83414b56abe0a6907c8019497568003cbf2a9dc003d280ed360021a74005a7c9ac72b14ea6d84000037c9a7e0010902001eb11fa9a 0x329facf5b8a8e6ce001a0004b4b8c0fe007dae8d6d86380178002c8d94c4f003a148000d3d8fa5e53119fea92b2952678548800071223e4eea05832ca4af769f8000065864607b) (pickBlockF k 7 0x5780106430b0000053360002cfc0e26d56000028d124736ad510f80002980003aa2400a71700002d42501c70582d22cdcad00369ca19388b5468f00225f017693a4d8244f96d9a77 (pickBlockF k 8 0x17800eb34224009b4882900cd5714814531d8e8a4c25fa380037731708094469d09a20713c9ce5a4519d003e113c57800001c4ae602301e00a1100018e00001d12a00162202cfb 0x895420fd03291dc31000808015513f476173209cf8332207600130d9c17ee862a4986bc250000a775c34422ef023e5c6137899876b90fbddf08b603953274472a954450692c006f)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0x1284ad341039523b42a1178ae25ab928ee413b092c91208400b11126c36935e12158bb00079d62a25801f0006c0142200748f5120000000644a479e5d65d0a33cb2ea001017433 0x198018c8f39118e235390012e001b0b1744f270f80aaf28afd040000338aa267122588070bb74a4eb78aa400cf4a001e84e31a1086004d9649895100016e78663a8aef77e8d40000) (pickBlockF k 12 0x66f12f15438e208aa4002f6c000a0d52c4002ca725275666b77241c0b730000c0c44fbac42d45ea2978d77080164af57390b2b5141e100af533ad02c2112b10cdd5e8fde2de 0x550a47e5f6a0011cad45801989d0691000f268288bc092392966ae0f3b880200c870c40f4e309ccc55c3e0648c2730d2e24621ecca827d80000007230810bc0600c00500b8b5fced)) (pickBlockF k 15 (pickBlockF k 14 0x3e8310ed14b8d542380000112c57c8f9848a3d0cd0ab364158102c001e97eb56c831d6006a010006d3c349544c00000e86c60ad800394ea8cf0b418a2d5aa5003d1e08100068d432 0x440680055328bdd86875000827d0e89de29b781a800c02c135a2b417001607f00374a2660c0f9344a5db192e97041816e57561fc8c050a0a166d107a85209d42001fc8b4eb2d68b9) (pickBlockF k 16 0xf34002860011100f42583d60bb4426882003db00d8000c289e4fb0a1c9eea57db49ba00538149a517c939de6c6fb3c80036713cfa54300288a4d4c97c002a3480036036e0d5583f (pickBlockF k 17 0x66269104766131485727048769e00b211e002f215ba903635094623095144c42f02964a73ca305c0035961fecf001100075390e0880e169916aef363edee8927000800c049d0d2c8 0x6cbe08a3e)))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 22 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x74a90cba1393229098293e06cd4d570391d2558b70454771980000017a4cc27d6475a5701d2405bad74c89310f95a0ef5606ab145022390e41743925357317d1f13f51c1b12e8147e115cc935b2ac0d07481581e8f442c56000001c6c555300504405044c578e9b560000003101504654e11b556e40d40000040a9b9b38353244f92fb523bc17008a340b91b09404521e5311236419e0512f129866525b704531c050e9c5a712d0ce6949509190d3c6c 0x39c978e6a3b55c9081b13e39c4a53285548c1b4000001d315ce724c0000012296e4c314c6212917ad1d2485d622938000006d694c11957478db1dcb5f734174cda627e117df915d24c8c13846c4765981b0170e4544000001d314c74a5258d178e9c52480d89b3939286540d956a78c4fa168141600b58294e1148d1d2a4b17a8edc9c5a2bf5843004544c949ae93e4ee0d5f21233a6d698e04f4809954545900000141c58772d160483d00000029025) (pickBlockF k 3 0x7e0508ba34e39c9740001f4520916205c77a5701194f40a9993ec54018d3937d6a4ff14d1dd6684e151321444ee8d000000000001f815a1d25489724e41515c0000032317dfc45d2c45b0c8a4e2be979ce96e0000011d84580456c9335a0000022182460ad857d1290564a47cc6c1d317c000002408d1f916d7e0539b3b566ded91b714900000039349000000000000000018935354ad49dc564292d15f93623b64d07494e2304f920262000000db454 0x1d0520e994106c55e12c6c564150c7a564981b5fc24e7e4554fb0553a68cc00000000001c493e4148f4b535d0000014c015866d48ba35e4da5720e1433229185e92304716c85c68752114d256c24c4c19083532254ce983e547178c915e58656087b52338090c915a00000109c5f76c4f88ec541064a1ad1543a6904bf2650fe4a52345d000001139523d65561213b2264a52145c000000000007e4589f12548820501195b72696d5596c7f11853a94c)) (pickBlockF k 6 (pickBlockF k 5 0x17a8ccf306c25359119c6c000001c494e000000c8a5a4ff16c000007e0d0cb9a393be1101e035030570c8a5e3649b811c5777290d0b9287e51b4c40551d316d5cc530a4978000001d2518e75618085140000046a5152025d81ed0810b5e0000005a1444144a5d2a4706315c000003a656d450390000011f143772d75dca3b43b5909d8357415a0e99237d6db000000000001ae96e700518ba239000001b693c8345780000048a9698935b844509f2253 0x2534e39a8cdedc5470115dea03d39c935f22570000007f06d0000000203517ad0ce9c5b46ad88000000784d018a5241493c5c8440ab1b0000007e45b00000042716c6414c77250c3246c00000167837735598000008488ece9a5b6b71b130c5f804d4c3a968772d445601570116d6783f21ed88df13e6705b1f835b000001fc12939a92582c6d1ec9b9a1145481189cc23a25e581f90147f4090ae138000000000005f4915c7d64614170da14c) (pickBlockF k 7 0x39c9700000072656d2745e06c4b4000000000016b04409e530000002525116a95480454df81563a690c00000000000ba456832d40d583545e9b1c4b4b54c97152a3d000001f91651695900000060b174128350000010524e59a4f8000005c209189834280949dc9338869700b85d3365b9d681632292961854000001aeb5117a4ec5e82f866d79050270f05890596c00000145451586550b535506c57d3115070a5b11035583f591dc1444811b8ce128 (pickBlockF k 8 0x20d25a000001202554c4940e115c0000014c13c21e535574561d257ce6b4546a9887494a324d4e1613444f168950450db1b0e9b5373b188e6933000002121334fed09f736c4ff15dc346c7991503c16d6bb1a96ec5e088d008781604651dd6d691d2d49c03437d71b06f8452361715b35e7351a8000000000005e8373ed195c9b5a2585513fb523a694c5e84f2804a4000002e00b4000000000013ec64506d90000003bd5a01d34d1c4d5834c6c 0x7728cdc6b427000561c9687e45387494f4809b9c695500000141c6455d169c9923844909f92420a49489993c2808f4d9a330dc970c8a527100d408835727159aea622e915c8795c0c1591d09447345b835a491905b1ae962846114000008875a0c8c537b915087a52324549c481555c508d92627f20560c85c0f0d88c8929338095c014f3a71787593e834558bc86c130555c6c6517a90dfc95c019158e6b5d6e28e4a00273a714d8e043000001ccc68)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0x1f82325f4955c694e48a9aa1756414f5b12046c32252c2fb423ed154e7026772138dc45471a5952026d3364f8e99337c897c8795275a4f88d06c0000016fa58422114201287351983c16c21f1a8c1c543a7159f813e00000074a4283890dc694248a598000000d318000000130154a4a521d256800000280968c895b4669b00000000000000000772d35ef05528095cd0835254515c0147432d0d9e5681d255c748170000001b1563651a8c8943 0x734598000006d696c89c623365551e4544c315df813273a4f800000336050000002809784c15404657e160345ded39e314521e0511246825d1b51ad660eed380000000000188a4604652d2f8257725452025c3365b5cfa5c036d00ba35d2cd1b5f212b0a49681b45f0000018505406c548000004660901b15a322d6936568255198000001160d1b3a3980455d09c5706316c0000075a05113c56772d0ca48492be4a4bc96046a5b88796e00000000000) (pickBlockF k 12 0x19169d694d772944f145c72694d1a9553644a462a6c000001a1c58726d58000007004f9b016c2e80ddd694c32295a20c6c6bb588cb84c0c0515dd81463811dc7948632110cdc6e4084e40000025e5b113a5255cd68c7a5e568115f915c7e51559895821e578380357e0d2c0000047c53c18c5f7a6915f8152074501889291c68e856014230578e693b4ea511461445b85b1573567a45b1aed6a3365715d06c33605811c5f3655893c366 0x47c4cd8e04b3e40d429b5c364d88000006aa4e5c9a3946b1980000021e57619a5229d1a16783b0000012295e76cd855cc5775a515bc85d7e0969b724942e9721a86c7e09295cc5b3a6d6cab35c280958a495248a55874b42849150151541d05100782d7f205055c6c2c41b1d2a4f75a5789c1443668edf815e2400d20135b3240545ea4b3371880000000000000000726d79ded687e4058cd95d79691074044000001dc953580d511f34b236541c4946)) (pickBlockF k 15 (pickBlockF k 14 0x17a50dea83510a0d5b7c64322d29c012d7d60d10524700000000000679581c99394ff17d2026c6ced39dcb5344c5491d96e17ad3ced83539c915f814602f179d69550000005eb4b21e515423642269b9d29236fd1580000033658836c60000000e994348d1b4b314e7e517567833000000000000d6524e70246060d215825000001fa15c2315843686c3d359018a4239ad245026c4c316dd695d000001dd16c7e0529f9262000001de81475b5a201133 0x2e64e51095c0000008796271a908b5132482d985e84706314c000000e454dba15403e5b0bf1298825b07b56a4a6d5a0113f000000e995340ada8f59657e0d4c1b15e82a0d4000007355a905025000002161380f01b487d6a21e5551f14b6780d1dc93b042175234551d251d3796e3b80d431a6a18cd717556456c1245e83f7e116cae13441491811c533d64f8e69231140d1fc46d8488cc5e94b06cd6c000004804a487c660e4d38324540f0989b8939) (pickBlockF k 16 0x4650d3ca4556cd494d954000000cb8442d48c87494277294db801444cd499335c4800994736077248c0000017a07df916e7c896c00000292d35f934239ad54bf25522a531620542611a1fa1542800950cb4b28117c000003365b02e46028097d24034726d49c78443245599786c3be131859444424f1c034b254510e756821f5981b457622095c5564800591aac592e8d350545b0000010435c39d5a40000072654d9796c4dc150831580a495982c61 (pickBlockF k 17 0x4da5b03a56471e51114d60292d75939445921403196e6c04f05614c030550c8c576df15120024336594000004535a0561447e114d1a96247cd0c392512024a03c16e0c659a0115f39c955dcb4f2e80d47495e813150ae03431ed6909c5328115c000002e915041a6c70005d1f14700000029129000001c014e0871501306c8005b1d292b10c0b42f8252e9155785642b0510ab56832316c301445661340000078c5554686c3371b15b15206c055fc954 0x289a087a6275b585f9142)))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 1092 319 shifts tags
def states := dagTraceF m stock 9 forest
def reference := checkedAddress 1092 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x401080200802108400060420096202c01803a5010204000101c0000024010600100000000080a1 0x2120400088004c400100c120003010206802008800185024ac0109840304413840011c0400000) (pickBlockF k 3 0x20400140600003110a02000008c40008001900018410090200802100c0102000030e10042149c00 0x2802078002200000046000048004014002010426004a110408088000522400ce1200003896300054)) (pickBlockF k 6 (pickBlockF k 5 0x118a600400100220900010c002002b10022000342940108820000000000008020004220000003040 0x40080e200012000200904f00000400000042010008380000802e000010046017107000002e880) (pickBlockF k 7 0x1000020007000000000000f130071d004400b0027000b284400100b0042028100004650800500462 (pickBlockF k 8 0x122c20104210040618401264400042001026084c001480000801904008000014e0004c3 0x1040018401024010884030c006940640023608050006d008201140008001000000b0414804000000)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0xe5000020908718082480654980000081084600084700020084201044000000108219182000441 0x8063214604802010467014a030c00008c200838020c118401081410002058824080271809929800) (pickBlockF k 12 0x4000440e400000200040309c20080e3080030004000000000c100041e06a0380000842022044 0x1019e30000080200000008c800080202cc1108010006008026000603b402080000188412c0024fc1)) (pickBlockF k 15 (pickBlockF k 14 0xcc0501142000401080042004380a100080304e03e40020c2000022588143002407d010000202c22 0x8006118600802001003a88010102108020000210980001023080010000111521388411008019041) (pickBlockF k 16 0x21010c100020a7c0000060004070101404c400884b2ac23200020882100b07408003002028041 (pickBlockF k 17 0x101000000072000820305851080800c430042701040000010040100401008c008c010008008001 0x823)))))) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 140 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : treeBlockF 140 210 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : treeBlockF 210 280 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlockF 280 350 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5 : treeBlockF 350 420 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6 : treeBlockF 420 490 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7 : treeBlockF 490 560 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlockF 560 630 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9 : treeBlockF 630 700 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10 : treeBlockF 700 770 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11 : treeBlockF 770 840 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlockF 840 910 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13 : treeBlockF 910 980 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14 : treeBlockF 980 1050 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15 : treeBlockF 1050 1092 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1092 → node i = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (certBlock block3))) (joinChecks (joinChecks (certBlock block4) (certBlock block5)) (joinChecks (certBlock block6) (certBlock block7)))) (joinChecks (joinChecks (joinChecks (certBlock block8) (certBlock block9)) (joinChecks (certBlock block10) (certBlock block11))) (joinChecks (joinChecks (certBlock block12) (certBlock block13)) (joinChecks (certBlock block14) (certBlock block15)))))
theorem lower : LowerBin m stock g 10 :=
  lowerFromAddresses (forest := forest) (fuel := 9) (count := 1092) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape34

namespace Shape34Images
def records : List (Nat × Nat) := [(0xff00ff0000ff00ff, 0xffef7cefae78208208208208beeb6caeaa682082082082082082082082085d65544d24502082082082081c61440c2040), (0xffff00000000ffff, 0xffeefaf7ce78410410410410df6cf2d74c704104104104104104104104103ce2ca34c2484104104104101c60c2144040), (0xffffffff00000000, 0x822926a2ab2e000000000000c32d36e3af3e000000000000000000000000863967a6bb6f000000000000c73d77e7bf7f)]
def data := transportedBounds tableWord 10 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape34.lower (by decide +kernel)
end Shape34Images

namespace Through5
def data : List ReplayBound := ((((Shape17Images.data ++ Shape18Images.data) ++ (Shape19Images.data ++ Shape20Images.data)) ++ ((Shape21Images.data ++ Shape22Images.data) ++ (Shape23Images.data ++ (Shape24Images.data ++ Shape25Images.data)))) ++ (((Shape26Images.data ++ Shape27Images.data) ++ (Shape28Images.data ++ (Shape29Images.data ++ Shape30Images.data))) ++ ((Shape31Images.data ++ Shape32Images.data) ++ (Shape33Images.data ++ (Shape34Images.data ++ Through4.data)))))
theorem sound : KnownBin data := (joinBounds (joinBounds (joinBounds (joinBounds Shape17Images.sound Shape18Images.sound) (joinBounds Shape19Images.sound Shape20Images.sound)) (joinBounds (joinBounds Shape21Images.sound Shape22Images.sound) (joinBounds Shape23Images.sound (joinBounds Shape24Images.sound Shape25Images.sound)))) (joinBounds (joinBounds (joinBounds Shape26Images.sound Shape27Images.sound) (joinBounds Shape28Images.sound (joinBounds Shape29Images.sound Shape30Images.sound))) (joinBounds (joinBounds Shape31Images.sound Shape32Images.sound) (joinBounds Shape33Images.sound (joinBounds Shape34Images.sound Through4.sound)))))
end Through5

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

-- The only extra identification at the root comes from an input permutation
-- preserving this particular target. The verifier checks the moved bank too.
def movedBank (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | w :: ws => insertSortedF (f w) (movedBank f ws)

theorem movedBankSet (f : Nat → Nat) (ws : List Nat) :
    (movedBank f ws).toFinset = ws.toFinset.image f := by
  have ins (v : Nat) (xs : List Nat) : (insertSortedF v xs).toFinset = insert v xs.toFinset := by
    ext w
    simp only [insertSortedF_eq,List.mem_toFinset,insertSorted_mem,Finset.mem_insert]
  induction ws with
  | nil => simp [movedBank]
  | cons w ws ih => simp only [movedBank,ins,ih,List.toFinset_cons,Finset.image_insert]

def movedState (f : Nat → Nat) (st : ReplayState) : ReplayState := (st.1,movedBank f st.2.1,[])

def orbitReference (n : Nat) (states : Nat → Option ReplayState) (locate : ReplayState → Option Nat)
    (move : Nat → Nat) (p tok : Nat) (cur : ReplayState) : Bool :=
  checkedAddress n states locate p tok cur ||
    (allN (fun w => Nat.beq (canonF fullMask w) w) cur.2.1 &&
       checkedAddress n states locate p tok (movedState move cur))

theorem orbitTransfers (g n : Nat) (states : Nat → Option ReplayState)
    (locate : ReplayState → Option Nat) (move : Nat → Nat)
    (valid : ∀ {k S}, LiveBin fullMask g k S → (∀ w ∈ S, canon fullMask w = w) →
      LiveBin fullMask g k (S.image move)) :
    RefTransfers fullMask g n states (orbitReference n states locate move) := by
  intro p tok cur h
  obtain keep | moved := Bool.or_eq_true.mp h
  · exact checkedAddressTransfers fullMask g n states locate p tok cur keep
  · obtain ⟨hc,hr⟩ := Bool.and_eq_true.mp moved
    obtain ⟨i,st,hi,hs,eqFuel,transport⟩ :=
      checkedAddressTransfers fullMask g n states locate p tok (movedState move cur) hr
    refine ⟨i,st,hi,hs,eqFuel,?_⟩
    intro k path
    apply transport k
    change LiveBin fullMask g k (movedBank move cur.2.1).toFinset
    rw [movedBankSet]
    apply valid path
    intro w hw
    simp only [allN_eq,List.all_eq_true,canonF_eq,Nat.beq_eq] at hc
    exact hc w (List.mem_toFinset.mp hw)

theorem lowerFromOrbit {g fuel count : Nat} {stock : List Nat} {cuts : List ReplayBound}
    {forest : Nat → Nat × Nat} (probe : ReplayState → Option Nat) (move : Nat → Nat)
    (valid : ∀ {k S}, LiveBin fullMask g k S → (∀ w ∈ S, canon fullMask w = w) →
      LiveBin fullMask g k (S.image move))
    (hmask : Masked fullMask g) (hgoal : g ≠ 0)
    (hs : stock.all (fun w => Nat.beq (canon fullMask w) w) = true) (hnd : stock.Nodup)
    (hc : KnownBin cuts) (hsub : ∀ b ∈ cuts, fullMask &&& b.1 = b.1)
    (hg : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hr : dagCheckRootsF fullMask g cuts
      (orbitReference count (dagTraceF fullMask stock fuel forest) probe move 0) stock fuel = true)
    (hn : ∀ i, 0 ≤ i → i < count → dagCheckNodeWithF fullMask g cuts (dagTraceF fullMask stock fuel forest)
      (orbitReference count (dagTraceF fullMask stock fuel forest) probe move) i = true) :
    LowerBin fullMask stock g (fuel+1) := by
  have htr : dagTraceF fullMask stock fuel forest = dagTrace fullMask stock fuel forest := by
    funext i; exact dagTraceF_eq fullMask stock fuel forest i
  rw [htr,dagCheckRootsF_eq hg] at hr
  rw [htr] at hn
  refine lowerDagWith (orbitTransfers g count _ probe move valid) hmask hgoal hs hnd hc hsub hr ?_
  intro i hlo hhi
  simpa only [dagCheckNodeWithF_eq hg] using hn i hlo hhi

namespace Root

def m : Nat := 0xffffffffffffffff
def g : Nat := 0x117175703775f7f
def stock : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def cuts : List ReplayBound := [priceOn 0xffffffff00000000 10, priceOn 0xf0f0f0f0f0f0f0f0 9, priceOn 0xffff0000ffff0000 9, priceOn 0xcccccccccccccccc 9, priceOn 0xff00ff00ff00ff00 9, priceOn 0xaaaaaaaaaaaaaaaa 8, priceOn 0xff00ff00ff00ff 8, priceOn 0x5555555555555555 8, priceOn 0xffff0000ffff 8, priceOn 0x3333333333333333 7, priceOn 0xf000f00000f000f 7, priceOn 0xffffffff 7, priceOn 0x3333cccc3333cccc 9, priceOn 0x6666666666666666 9, priceOn 0xff00ff0000ff00ff 10, priceOn 0xffff00000000ffff 10, priceOn 0x55555555aaaaaaaa 9, priceOn 0xaaaa5555aaaa5555 9, priceOn 0x5555555500000000 7, priceOn 0xf0ff0f00f0ff0f0 9, priceOn 0x55aa55aa55aa55aa 9, priceOn 0xaa55aa55aa55aa55 9, priceOn 0x33cc33cc33cc33cc 9, priceOn 0x5a5a5a5a5a5a5a5a 9, priceOn 0xff00ff00ff00ff0 9, priceOn 0xa0a0a0a0a0a0a0a 5, priceOn 0xf0f00000f0f0 6, priceOn 0xc3c3c3c3c3c3c3c3 9, priceOn 0x2222222222222222 5, priceOn 0xcc00cc00cc00cc 6, priceOn 0x55aa000055aa 7, priceOn 0x3333000000003333 7, priceOn 0xf0f00000f0f0000 5, priceOn 0xaa0000aaaa0000aa 7, priceOn 0x4040404040404040 4, priceOn 0xf0000f00f0000f 7, priceOn 0x5050505005050505 7, priceOn 0x5555aaaa5555aaaa 9, priceOn 0x3300330033003300 5, priceOn 0xaa000000aa 4, priceOn 0xf0f0f0ff0f0f0f0 7, priceOn 0xf0f0f0f000000000 5, priceOn 0xcc330000cc33 7, priceOn 0xaa00aa00aa00aa 5, priceOn 0xa000a000a000a00 4, priceOn 0xffff000000000000 7, priceOn 0x5555000055550000 5, priceOn 0x4444444411111111 7, priceOn 0x5050505000000000 4, priceOn 0xf000f000f000f00 5, priceOn 0xf0000000f00000 4, priceOn 0xff00ff0000000000 7, priceOn 0x5500aa005500aa 7, priceOn 0xffff00000000 5, priceOn 0xff00000000ff 7, priceOn 0xc0c0c0c0c0c0c0c0 5, priceOn 0xff0000000000 4, priceOn 0x2222000022220000 4, priceOn 0x3300330000000000 4, priceOn 0x5050505050505050 5, priceOn 0xff0000000000ff 7, priceOn 0xf000f0000000000 4, priceOn 0xcc000000cc00 4, priceOn 0xff00ffff00ff00 8, priceOn 0xf0f00000f0f00000 5, priceOn 0x3333000033330000 5, priceOn 0xaaaa0000aaaa 5, priceOn 0xf000f000f000f0 5, priceOn 0x50500000a0a0 4, priceOn 0x4242424242424242 7, priceOn 0x4444444444444444 5, priceOn 0xff000000ff 5, priceOn 0x303030330303030 5, priceOn 0xf0f000000000000 4, priceOn 0x606606006066060 7, priceOn 0xf0f0f0f00000000 5, priceOn 0xcccc0000cccc 5, priceOn 0xff00ff00000000 5, priceOn 0x208020802080208 4, priceOn 0xcc00cc00cc00cc00 5, priceOn 0x5500550055005500 5, priceOn 0x44004400880088 4, priceOn 0xa500a500a500a50 7, priceOn 0x48004800480048 4, priceOn 0xaa00aa00aa00aa00 5, priceOn 0x4444888844448888 6, priceOn 0x3333000000000000 4, priceOn 0xaaaa555500000000 6, priceOn 0x3c3c3c3c 5, priceOn 0xc3c3c3c300000000 6, priceOn 0xaaaa0000aaaa0000 5, priceOn 0x55550000aaaa 5, priceOn 0xaa0000aa 4, priceOn 0xc3c30000c3c30000 6, priceOn 0xc000c00000c000c 4, priceOn 0x1248124812481248 7, priceOn 0x3333333300000000 5, priceOn 0x300030030003000 4, priceOn 0x50a050a050a050a0 6, priceOn 0xa0a05050a0a05050 6, priceOn 0x5a5a5a5a00000000 5, priceOn 0xaa55aa5500000000 6, priceOn 0x5555000000000000 4, priceOn 0x8844884488448844 6, priceOn 0x99999999 5, priceOn 0x3300000000003300 4, priceOn 0xf0ff0f0 5, priceOn 0x5500550000000000 4, priceOn 0x30c030c30c030c0 6, priceOn 0xaa550000aa550000 6, priceOn 0xff000000ff00 5, priceOn 0x5a5a00005a5a0000 5, priceOn 0x4444444400000000 4, priceOn 0xcccccccc00000000 5, priceOn 0xc00cc00c 4, priceOn 0x2222000000002222 4, priceOn 0x33cc33cc 5, priceOn 0x606000006060 4, priceOn 0x2222444422224444 7, priceOn 0x202202002022020 4, priceOn 0x55aa55aa 5, priceOn 0x2200002222000022 4, priceOn 0xaaaa0000aaaa00 5, priceOn 0xc000c0000c000c 4, priceOn 0xf0f0f0f0 4, priceOn 0xaa005500aa005500 6, priceOn 0xff000000000000 4, priceOn 0xc300c300c300c300 6, priceOn 0x6666666600000000 5, priceOn 0x5555aaaa 5, priceOn 0x5a005a005a005a 5, priceOn 0x4141414141414141 5, priceOn 0x33cc000033cc0000 5, priceOn 0x6600660066006600 5, priceOn 0xf00f0000f00f00 7, priceOn 0xff000000ff0000 5, priceOn 0x4848484848484848 5, priceOn 0xc0000c00c0000c 4, priceOn 0x50505050a0a0a0a0 5, priceOn 0xcc33cc33cc33cc33 8, priceOn 0xff00ff00 4, priceOn 0xcc0000000000cc 4, priceOn 0x303303003033030 5, priceOn 0x55005500aa00aa 5, priceOn 0xff0000ff 5, priceOn 0xc0c000003030 4, priceOn 0xf0f0f0f00f0f0f0f 8, priceOn 0x3c3c3c3c3c3c3c3c 7, priceOn 0xf00ff00f 5, priceOn 0x30c030c030c030c 5, priceOn 0xa5a5a5a5 5, priceOn 0x30303030c0c0c0c 5, priceOn 0x2222000011110000 4, priceOn 0x666600006666 5, priceOn 0x2200220011001100 4, priceOn 0xf00f0000f00f000 5, priceOn 0x4444111188882222 6, priceOn 0x4444444488888888 5, priceOn 0x3030c0c03030c0c0 5, priceOn 0xf000000000f0000 4, priceOn 0x1122448811224488 7, priceOn 0xcccc3333 5, priceOn 0xff000000ff0 5, priceOn 0xa000a00000a000a 4, priceOn 0x3003c00c3003c00c 6, priceOn 0x5500aa005500aa0 7, priceOn 0xc0c03030 4, priceOn 0xcccc00000000cccc 5, priceOn 0x3030303030303030 4, priceOn 0xaa00000000aa 4, priceOn 0xf000f000000f000f 6, priceOn 0x6600006666000066 6, priceOn 0xf00f00000000 4, priceOn 0xcc003300000000 4, priceOn 0xf00000000000f0 4, priceOn 0x3300003333000033 5, priceOn 0xc0c00c0cc0c00c0c 5, priceOn 0xaa0000000000aa 4, priceOn 0x4444000011110000 4, priceOn 0x4488448844884488 5, priceOn 0x5a005a005a005a00 5, priceOn 0x9900990099009900 5, priceOn 0xa5a50000a5a50000 5, priceOn 0xaa000000aa0 4, priceOn 0x50055005a00aa00a 6, priceOn 0x5050a0a05050a0a0 5, priceOn 0x5a00005a5a00005a 6, priceOn 0xcccccccc33333333 8, priceOn 0x50a50a0050a50a0 6, priceOn 0x555555550000 5, priceOn 0xf0f0f0f00000 5, priceOn 0xf0f00f0ff0f00f0f 8, priceOn 0x30300000c0c0000 4, priceOn 0xa0aa0a00a0aa0a0 5, priceOn 0xf0f00f0f00000000 5, priceOn 0x84842121 4, priceOn 0x33cc000033cc00 7, priceOn 0xf0000f00000000 4, priceOn 0xa050a050a050a05 5, priceOn 0xa0a00a0aa0a00a0a 5, priceOn 0x2222888811114444 6, priceOn 0x55aa55aa0000 7, priceOn 0xc00c0000c00c00 4, priceOn 0x5050505a0a0a0a0 5, priceOn 0x550055000000 4, priceOn 0x44008800440088 4, priceOn 0xcc330000cc3300 5, priceOn 0x1414141428282828 5, priceOn 0x6060606006060606 6, priceOn 0xffff0000 4, priceOn 0x55aa00000000 4, priceOn 0xc0300000c030 4, priceOn 0x2288228811441144 6, priceOn 0xcccc3333cccc3333 7, priceOn 0xff0000000000ff00 5, priceOn 0x5500aa00000000 4, priceOn 0x5500aa5500aa00 7, priceOn 0xa00a0000a00a00 4, priceOn 0xff00ff000000000 5, priceOn 0x2020404020204040 4, priceOn 0x6666000066660000 5, priceOn 0xf00f0000f00f 5, priceOn 0x30330300c0cc0c0 6, priceOn 0x1144228811442288 6, priceOn 0x3030000000003030 4, priceOn 0xa5a500000000a5a5 6, priceOn 0xff00000000ff0000 5, priceOn 0x550000aa 4, priceOn 0x99009900 4, priceOn 0xa5a5a5a50000 6, priceOn 0xff00ff000000 5, priceOn 0xaa00aa005500550 6, priceOn 0xc03c0300c03c030 6, priceOn 0xcc003300cc00330 6, priceOn 0xf00000f0f00000f 5, priceOn 0x2288228822882288 5, priceOn 0x33003300cc00cc00 5, priceOn 0x4411882244118822 6, priceOn 0x5000500005000500 4, priceOn 0xf000f0000f000f00 5, priceOn 0xf00ff00ff00ff00f 7, priceOn 0x33cc0000 3, priceOn 0xa5a50000 4, priceOn 0x882200008822 4, priceOn 0xc00c0000c00c 4, priceOn 0xf000000000f0 4, priceOn 0xffffffff0000 8, priceOn 0x22008800220088 4, priceOn 0xa0000a00a0000a 4, priceOn 0xcc00cccc00cc00 5, priceOn 0xf0f000000000f0f 5, priceOn 0x1111111188888888 5, priceOn 0x2222111122221111 5, priceOn 0xc0c0c0c00c0c0c0c 5, priceOn 0x50a0000050a0 4, priceOn 0xcc3300000000 4, priceOn 0x99009999009900 6, priceOn 0xc0003000c00030 4, priceOn 0xa0a505000000000 4, priceOn 0xc0c0303c0c03030 5, priceOn 0xcc00cc00cc00cc0 5, priceOn 0xf00000f00000000 4, priceOn 0x1248000012480000 4, priceOn 0x33333333cccccccc 7, priceOn 0x4848484812121212 6, priceOn 0xc0c0c0c030303030 5, priceOn 0xff0000ffff0000ff 8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : KnownBin cuts := subBounds Through5.sound (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by
  intro b hb
  have allCuts : cuts.all (fun e => (m &&& e.1) == e.1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp allCuts b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb
  have ok : cuts.all (fun e => decide (canon e.1 g = e.2.2.2 ∧ e.2.2.2 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok b hb)
def shifts (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 31 (pickBlockF k 15 (pickBlockF k 7 (pickBlockF k 3 (pickBlockF k 1 0x302804090000c16000380012000300c080400024000601000000002804180000010000c0081010030380c10040780c0a0d0081414040604408000400002000e0240003000000000 (pickBlockF k 2 0x28502c08000e0041101800000c0080000010001c0800018140206000001c01088000c000000c0200000182603028380a1b0500800010300402060280c06030000c0000080000400 0x183c001f010180e060284c00070683c0012038200001000440602000081801128000002010480000018000002000080606008000207068001807000040c0203810080c0082c0005)) (pickBlockF k 5 (pickBlockF k 4 0x80012020082c06000081000000000c0a030b80c02000203c0e02008002a030000404030500400000004802000204812060e8040012018080203000040000010001206018000401 0x10043c010100818050188000010201c0c01038000e0003010000600804040d0000038070082800010501400030700c00000200020000380000170000400000200024110e0280a03) (pickBlockF k 6 0x1008060e0507018080001000050400026060004000000201018200001c080100008000d0000002070300c0000010001804040084a000706c0000000001804010343408038100a04 0x404090503844060002802080f004000800000021d02804005701804000004000000c0002c00020800800000000c1002038040800038000c020000c0c07050141c00000000407))) (pickBlockF k 11 (pickBlockF k 9 (pickBlockF k 8 0x28a82601000880002028541002010080403068080000020080202050001c060007c3a01008040e040d0041e040000c0c0500004020c000381c040283c0e00028000a0c018000001 0xc06010384c00000802c0203000080209078081801020100a00088180a020000808030080002010301402130280402130309c0408058040004018280e0e00010081201000000d) (pickBlockF k 10 0x706c0800058041200000001e000202000020000428040980c00050081000010000408000a00c0c0e0001c040000028001d0081c00040180400041381c0006060180a11010541801 0x8141c010082404090080c000d0100004040180c00010180804040280836090200002060101c16090001412010300c080b02804020b088002c000b86006120180400000102c0205)) (pickBlockF k 13 (pickBlockF k 12 0x810260301000300105000000004094ac0004804240400800000701000240701800020f020040c00018000000060000c0601000260805800040a098243a010184818040206c2e00 0x20100400018081001000980003000141002000000401040241c110082c180d00014660501864100206000080f25070040808854040305804000100004080e000000002030040005) (pickBlockF k 14 0x2820020d0781c0c010000410000081c000b0081c00000003400010086404010380400000000000030000006010082c00050082c0800018000008000340009008080004010180000 0x600030000003000001001000003e04010540a010a85c00000100c06070d844320403004000d0003800080b8000a11080141a0104008000f058041202020100400020381405)))) (pickBlockF k 23 (pickBlockF k 19 (pickBlockF k 17 (pickBlockF k 16 0x380408010681c04050980c120b000180e2f0204014010084c1c0d010180c04008000000030201e0e008180c0c0b8180e01028240203110000200060041603010040800000641000 0x800000b010300e010001c08090003012061000860070280814000004800100781804001d81c0016008a016080082400000181016070006404010080c02000180c0a0d000002c07) (pickBlockF k 18 0x41004000182a00030081203068080000000000e06008080203008000e050484428000b018000d040501a120800806040002c0c08088040200068501802000080e1b048183200 0x381c1c01008040c000080c06010100c1000030201e0100010000e008100600030040c05038540001000180000020402008020080200028080a00000101a0d0a018000d008040002)) (pickBlockF k 21 (pickBlockF k 20 0xa0c02c08000c82c18000083c060d010040004028003a030400002010080c3a010004c2c181700c0601020040a0c0084800040180808050485c0201000c418071b8b40004 0x180000080000c1c002000042080502400000002c2c0a018140e130e05c000a02800001c058041e01000002c051201032050180800030a85c02020180c1e090001c02000304c0609) (pickBlockF k 22 0x5800000e011600a0205000020e0000408050300464080300c04030180000110001c080300844000d0184008030005400010203c041e000001e0000848080100004040e080101403 0xc020100d0581400030982414050184c060d018040e000382858020880c020303024041805814000105804100e03800020f0002804050182002000a0082400018780215008040000))) (pickBlockF k 27 (pickBlockF k 25 (pickBlockF k 24 0x2820031b01c060a000100e07000000e0508808080400048000b028000a000401008030b02002060982800000001c00160007400080000c0614000041615050300002008180202 0x18201601010000e01030243e01040043400008400a1507808380c000140201020080c0a0502c0001030480c280500c0a080100c2404050000c1619800021a010000a02010001200) (pickBlockF k 26 0x80400409008000434000182c050000000010204400000200000000100038080101800050b0000007060081a12000001a041b8180205028740e020580c2805030680a01000641a0f 0x3800041001804380501014000b0400c2c0003014141b030402a010905c5a150505802010000402070200002071b8000c06008403e250100002010086812000501c0000010080000)) (pickBlockF k 29 (pickBlockF k 28 0x10002c310104c000b0302c0c15070000224008600006070000802020003200000000201008201205058180803050d4022b0082404000280c0201340480c00081388c0d07060161d 0x100c00120000c06001d804020303000584c00050040a008601001000400a030108c1407030000218070803e020082402010900c0405058001605040380007020180003008081404) (pickBlockF k 30 0x10100f0a01804000003000000103c1e02000b00e0203824060c01014000d0703c00120000c1e06100143a000483802010e80818030001c020e010201e02000000c03070240000 0xd078060284408270280000000d02c0204048040203020001a0006804085c020000a060080c040907878000d058001c001f8000a0101030500000000042a0a0040a01000240c07))))) (pickBlockF k 47 (pickBlockF k 39 (pickBlockF k 35 (pickBlockF k 33 (pickBlockF k 32 0x68203008048000a0e078100c08060100203008b400060209c0403010080a00000040a00038001a0c000000202048000e1303800000400000184d108000803010000000088940a03 0x804080f0681c0015120c8080b01080240205000080100020063f000440640018045e06000140c10000008601050800404038b000050005c00220100802090006c0011048001002) (pickBlockF k 34 0x70000205020005214000344000090280000000286219080040c380780c0207108141c1f0003014180380028150001c1a0910844240c0a8203408070000203130444c3d0102c020e 0x2416000380000000f80036040a8040801058001e010402c000008820060003028040c05808160214800040000014060e00800000d018000e0211024121c008000800000801207)) (pickBlockF k 37 (pickBlockF k 36 0x1084c6c170f830002100070000007820140d000100824058082600010681814028580009028180e09018e02000030000029180140c0e0484400121284402091301022100808c0205 0x98280400008180000000300003008002c00018780017000882a170001c0600010780404158d46a09000009e01018840405000080c1d018001001008040000000000405000041e05) (pickBlockF k 38 0x58003c2b1e0080c0100804021c12874041c04038040a0301000060480000070088806090100018000b030380806868000001054040406000441f0000400010b8044809018401013 0x280084020c0100e000e04810080283c0209040040017000102a01050400405030741200000080e06000b41805000580003020242c000301c5810010601800078dc460604030220e))) (pickBlockF k 43 (pickBlockF k 41 (pickBlockF k 40 0x30801e000300c0c070284c0a000000c103000000280f04090023417080021d02008320b0a8001001000980800020343807018001c01028248015070005607058040009038041a00 0x20387603018002a001203498040c01004080180408040081c0e0006850000907094000b010002603350302e1c0a800023302010220203034100424818060b00004002f020040457) (pickBlockF k 42 0x8241201030040c00148040604070002806000040405001240200050e022050080002050384000000a80c2c0b000901c1e088080802048b818021481414070a0581e0a010281400 0x5868181f0200c02091885814060880810090000804090381c040100808000f000104e050e0000804030040005010281002008140816010100203038040215060081600040100a01)) (pickBlockF k 45 (pickBlockF k 44 0xa818060300808300c000140607000000a0300800043e1a80c04170103c0c010401002000681804220983810030205014112e8001a020001c06040a80c50030b0900e01078086608 0x4818080c0307c00000702c2c1d0001404000586412010a00c74130880000010a0501e3d0f830003b1600414040080010040001806000402400020001c40000c0440201008100000) (pickBlockF k 46 0x68001601000181a031185cac000288844050801800090c0000428200000020280540030008342e17008548c0a0b004020f0082424170000c120c0502810290684c3601058000a06 0xb06458640c0cc000c1880408030608c560d080240208020000000000780e00120d004080281c0640060003000028040008160bc0c1102008123c0310402040b804001507050000b)))) (pickBlockF k 55 (pickBlockF k 51 (pickBlockF k 49 (pickBlockF k 48 0x401c3600040087e010108c4e070f89402080081c220d0180004200e81c000a1a8001e0f040580004018302e070c8740802028000000070182609050083c000202c0000140083807 0xe070580002864160b0001c0001010481e03018080420028446e060181c740b0001c42000b810021b010840218028001e3625838001a0200c280c0c8080609000ac4e01030000000) (pickBlockF k 50 0x300022000e81402370085402000488822000905804090181c1e00020040c1305800006e068d8220a0a1003a080004400010580002020704c1a031281414000680c0430020001a01 0xc8143c1a05004140504808201a008043c050002c10490087410230680c36170104c36002c02408100904c2a12188001e23178252a0f0802c0000080380406000184812020740a11)) (pickBlockF k 53 (pickBlockF k 52 0x38901e121701410110083808100f8042405000080230040a00016078200a0b008b806060006400155082c521f030246e050102428030080484040400c081205070980f000a80035 0x60104a0408038040e0a84006010780412010a03400000404800000285802012b864e60301850240002000161a0b0042408018300c563d80802000502c0606270004008008002604) (pickBlockF k 54 0x160001204318000c0103024160a042a8a4060187472020f06c0005088140003010001804008000202048141405020747e0128020020307014120501808000016824e2080009c3a01 0x80c0617240584006028c4041c070300e040e07824060b080081b1201c1a34168dc18230200418120b0140404018145837000141e110486c2416120100e0000000000f020181402))) (pickBlockF k 59 (pickBlockF k 57 (pickBlockF k 56 0x1a004000a0b00806030400c3e00228047e180c8282a04010209c22050a4221041858040b018b82807078100030020000a01000202e240081c0620191bc0e1900010071e0e0887a01 0x10380208010a47801098300402078400c69230a80427018080a0c00820084815008020207818080c000344602050545e14018000201088c000000d8180608038000c050c80c000b) (pickBlockF k 58 0x68c804010190c32000e0e46017078000a2c008240020060001a0a0086056010d080400c008003c0d0003c0e0b000007c0612014000c000103e000600812920680800280f0003603 0x2014140205058801c0105c0610131080a28038001c042c008001d038002604048040219028341c000182066002380440091001808310e86c0e0400848004e0c8701e02000105600)) (pickBlockF k 61 (pickBlockF k 60 0x809c04370100804060000000450904424270002800020d0040215000443a08090200064000084604040400a030e024081c028885603010040811038040441068000017038340c00 0x600020191e82c581c0a04834050a01400110687c061104800480c0b9c016030102826130204020061a0444c081c828082d03090100b030005607060b45600000204608080083408) (pickBlockF k 62 0x8100c04010242e140000c0617000001e080301c04000185c58061081d1e00140000a2b0b800440611048280a16878162a0c02c26a202ad0541001804a8000402c0000050102200 0x3a010006008090101c000300034120724000100000004140756840002f030080e011983878024892878160b000341c02800561c0f064060c0b0082259028143202))))))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 108 (pickBlockF k 54 (pickBlockF k 27 (pickBlockF k 13 (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0x8e106a119c2db001759c5b000001c353a8ad682e35bf400847801c06f552941c66b0a90c0e00689a996571935d3c0000284008c320d07abb4d809c0940035c9a9e003c81ab1 (pickBlockF k 2 0x4472693008da4fe4c188001f109b082df1431438f00db781093600a4a0002a25840b7128a16afc0000018276580082ac2e000728200039a6ed001c11c82478e0861f500000a32 0x60181fc785cb55d2ab07979dc725501dae331e80096a5202a8f8002c0ec1800003991a78500394ae62c07d74c5453b14a2e2c260181156a3470746b879ea834b14948e94490ca0d5)) (pickBlockF k 4 0x2484400fc7f27436da4c9f5ce793db700014003c0f4c4393a9684144001c034449f998e200238a8796d138f8420025c4a6075881e20060850bc3a038e9ae64781143a3b000547671 (pickBlockF k 5 0x4b80c68882a17c5c2000279466f69a1888957d80140cf0cb94547d61045e0ff7f995b26c5e001c8ab4892c8ce207070c81f5bab97a7b5916d5240023c4542355bb59602249941c00 0x939c6c00692a1529f2f800360922aa8069d26099f20c09328ec8e179dda60f590492e6e7b32c00b5490017800623089c006317174f2351ed4cb7001f5fa6d018105eca023a40022))) (pickBlockF k 9 (pickBlockF k 7 0x18964e86c7f1a1046875bf560056694428023c90d02861006d1a59400d920285d8c9f4c132b5538004b3845aef438204c006c15000f4000c800773c0d104fd0000132ee2b0013a72 (pickBlockF k 8 0x43800b4e55086800362a25cfad71e00028a7002e84e4236a6d42994e9a942007e800424e1d19000b76880126007e8fc36c35d9c0e0006ba7cb8000009d7a20001853a6f2e849f848 0x52845844b532b14e6200135c4e217814e80060be450397c0f0fc9c3380500be0027d6e814e1cc424600034ce3327029660000241365a3f338405c7e9c4d86f03a34827d4306968e8)) (pickBlockF k 11 (pickBlockF k 10 0x6f90522683c26c0077439e894d400159363f3d23cc6e219a8cc027003f99a0054b2106ff4e1d85e92789f06600180c5362300000fa264fab8029203825b4150234c00003b800d864 0x77af11ac1361388a6b580ecea3d59b10da5742885940006b0c98344687dc4002a2c8e48f45b49fe8c271794e00000801699503f4c2ac0c308b8034680174c521001ae00000017469) (pickBlockF k 12 0x48a74122f2e8e046ac072f88031003d85c9d378b5a0816b9bd2cfd6425df87d30aa526644b848e2276100044f21dc01420f54bd420cc059a110002f2458ef000858300a5c3f1a675 0x156004a84800065eae9ac522a80826007b308062346888bc8f62ab164f2538c800fc00239ee5615accc42011039e4ba353f1185170aed586a3f80000027f805a4f900155f68a)))) (pickBlockF k 20 (pickBlockF k 16 (pickBlockF k 14 0xd99800920001454a84db2972ae303b9c01071b5d80887787466484233800e24a1d5f62e67a1c38ce0032840240b2b800353c00000d1208e98c6534010000015a492ce13800c1a00 (pickBlockF k 15 0x3c3dc949a0a3c4e0cb30395240028a019800002994cd0490244e915a0a120f3528294e1a0001db27a1a39194b800268dc967c86d94e3710f9029e4e000ac9d7b1f43eb3002c5ba00 0x330042af4000cd82b5422195ee7592f8f6666989482e03b869e0410e351fe4415a900096560c4c8af04a8ce2c34d80034a644adc001f31800c26366bd9a891051e188b53dbe55a62)) (pickBlockF k 18 (pickBlockF k 17 0xb33538b17c900f8ff001d596cb49af894560984c02005c85d644c030c56a2626925b6ad7927124d6609bc165a7d058f251291140000183f44cb82f9a10c7b74800b80832088d87a 0x2aac000f5232d9b6a8201cda8821f27d08e36ebecce9c469242aea40155f873678b926d10909d84173b84cfa84309508eb66e16daef9088c8b68064b354ed62da282e3c062f5b630) (pickBlockF k 19 0x25bd864327934c00862d159463b363300ae009b38e4d22f12400b84708c24af3d8011e421eab000af0910c10711fba1f6f2618ccc452569985a03003a52c58709cc46973e9597400 0x24829d6c5392b8cc5b05819ec00788007e36711a0900008a859a320ba7932bc3c1d58af020ae95c724cb25ba2e1d0180ce375bacfc9723ad800d13a898103271ac0f000119550ea0))) (pickBlockF k 23 (pickBlockF k 21 0xbb7d646765ae4bab8000c0006b28bd5fc9b6b0d48e6b3c39c14e557909fa39533ece4d47a28844cb53260e200003cc36593e86450595802046e15f19854e10c83c705056b9c123b (pickBlockF k 22 0x54034bac07900192f532a6cde0000209948926004f6ae3089dba4b003d87a4462205d4f34aa3484557da046c181524d4a0f2b0e9944d598c9920000000009a3e8c8543b4a871ee6e 0x69ab1ca496da96004262125225a072f8bcf900000322335000c66d723e1f0de242b8ce424a0012c390a95c00d1419906800628cc00ec2830dc0951519c9c8f75b558400530406c00)) (pickBlockF k 25 (pickBlockF k 24 0x130f84c6c19a24002900001f200202a0600e1f291404a6c2ac0e7b153d4f8361c00cc4002b1e00c9366801ea8534359e2d84eb84960031211303418238cacc49aa1f870568acce3b 0x1db28000375345108e41800c8ed6933800007e031f0d2018bc34f21dbc5029c518c10a591faf54e454dbf934cb26b5896127325cce135920098591aa0000001304c469a3aaed76c9) (pickBlockF k 26 0x4e9882efb003fc4ae42c0000ce6003d0b08b12a8800c525b8048411c8a1e6ed461943862571694e000500088152c861e23d6828018f70211800993e299e8a50f0f9d4c60000008bb 0x7980138d143a1cbec80c8748c9436a74a28542800000046170f2590038800b6479f8ea307e92182593702c4a4c72b8122820000060cc2297c367f7d209e400461cdf800700c526c4))))) (pickBlockF k 40 (pickBlockF k 33 (pickBlockF k 30 (pickBlockF k 28 0x2eba858b57fb107667728f08e63002e8002c3e970a00900200c4ea3b2a9169938281f66200000aa0064060a280001b5a0ed35215ca1c6c8e08a0041b0808330d1f0e267000014687 (pickBlockF k 29 0x5229116c9003c51e966680038fd1a00140585e8003c567a3b80072360207e814b2d5ac00263c48ee80d06444c05a85194000fa5dc6a3003413000443fc00ba2306db8084614da287 0x50801c6040b0cced00761ac00a9411fc000f0010800046d0004c67002b1a210000c166c901048dc846c06caa2c349998ed600049ca8a702553eaa2c91c3abc02ac4d8913b3d412cd)) (pickBlockF k 31 0x288244eb46d85cf48e4e3513c0036021a300000d01a652228d12fd2c0e43e5d443b4fc214abb856000a140c07700204286161158002d5c2b8009d6031daa587403c42f7069091c00 (pickBlockF k 32 0x6a22d4a1b382cc8ea5740141e1a2c90000423f8f41c234b138aa9e73840d2006c1e400516f2a436ab0023492e22eb64ea283bbedc41e6a8e8f25b271f5989f3c8dd2abf023dd6aba 0x6b87d0463099245aa12b9855ce4300b49e26228d9204c68828b8cb001ad8c340b800c60067a6cacaf13af400f81800092477308dd2713c2d400290000070005d1f5ec0830958c6cc))) (pickBlockF k 36 (pickBlockF k 34 0x7000000687810108b1003a8f02a01addba9142144f09c4100052ab3b2e45edb0d278e27d7888c000040314003d55a8450fc691d1be7a36801ccb20c34974d81825548fb141995ac0 (pickBlockF k 35 0xe536332a05ca20b410014e526197494fa32ae89c6b2f974008102ac4c0ce7f13510b522001aa2e4e14cd87d5e3601a9d179d4e8ec4e1557aa05a06c2ab574801d0001d111ba02 0x32000aa08000acca165216874800db81fe603b8005ed603000bc80698e43cde651d03440198611e081f2b9f8650680120c32819d22002a23428002ca415a8820001f0aa002e5fa00)) (pickBlockF k 38 (pickBlockF k 37 0x3601de600369a4c0f23d36db6401180128496c31000004c81d94c347258d26700000000f509fc0aa80021582e6182b436b824a69040067285e47b14809986c4724512d0001c5fcd0 0x24b5d0e0065931de921d35c28b7111b514604380000f30718dcc6f281d402003002894351d8152ca46c0003c0069ad05c25480e1a06c073881e2416268de0d22ab400ef6900094f6) (pickBlockF k 39 0x18a0055375ca6b220301ab80001400df06a897eee271c4ba851c88c0e681037c309169b0876003686d54f433019eab57380466e300050fa02419492ab9659c9b898118017a69 0x351b41ce619344a62b2d8005c7734b657c5f4a2e802af71aec707917800788c6c19de0853b2f1c897022b05ab1001410c8641b60c2525131c983b42bcd9e48098a9920000000ccf5)))) (pickBlockF k 47 (pickBlockF k 43 (pickBlockF k 41 0x6b2fd70ed72915b09f00000a2637996db48264b70006c11001d82c791a14c397e24ce61f553f5dc023ab3c3ed50a844f09b51000bcbc13a09fc30668000e0c088482a0060b708063 (pickBlockF k 42 0x6f0e000343e1f5d01e001c948a01bb9caa6228234e8b33000132982aa11feac4f80058b54000062a20c254960c1094dcac96ba0d3c0b79b10e8ba4f3218c6d051b0b6114a0012e06 0x98940a050031d5c141b119fa472e8004cd4258e9a227002fd024311be42a0065401bc3173800b2175e3593e006f000d8860d00072574087400dd6497022635bbad28f93c8b8f000)) (pickBlockF k 45 (pickBlockF k 44 0x3a8d91aa10e001a4ea41a84c40604280920017398a2003e1c1b4bd34930e600550f020af5198cd8ac1c1fd72000e194b6397c208685e79135eac1298018e29598001ce823880d6d6 0x2a05a300c12800ef6c20de2432c364060042a013a5355975564e1780000415528d9671293edf09b579a548001e24916a20011494c77e0c0005f000b4720068a2c1a570d035cef6) (pickBlockF k 46 0x5d1b43a91629059c814c08400902f2789a754027c20c768948cc16550a9e20051b4c589c5f8c000c47e2cc6adf00178b2db411e800882593564fa1a305944f42000223d78264006a 0x4c89400000006cba4f660798e1d40a80066135800ba950ba69f85a002f5e4585a9089aad28a34847644a98ac967d8fc008a429c0f444741d0008d3616db6007325888be003200080))) (pickBlockF k 50 (pickBlockF k 48 0x548ad66000001c702602940a0001a210005e5f89cc82b67a38c2810015cdc592b1c400002e26122006d0b800c2333217cce6a1a12cfd07bf8ca007f950a009003d0004b3f000002a (pickBlockF k 49 0x26245e84d698cd9c203c1e8ba21003511e9d6e96d962a002f9aee3163a59e2600359ba0f0009938481a90400150000000417438de6b00026448815d98c8a7f2c1d400eb6ea7472e9 0x5080098624e004ca301b170008838b0454fa598018a00000cd185f002454eb00008d029b32935d48c6cb84a20f7ac006849003a84675232093e87548252e67570ddf4b11f871fcf9)) (pickBlockF k 52 (pickBlockF k 51 0x17b75b6531b3b88a07123e54cc4202097ce35704dae64428fcd46147a5514ed1d80142de063b40000118004e00290e000d21e86dc06b66360c6dc3b260a0e9350540c7e12080843d 0x83880046709a5deac7685dd8e425b718aec0036158562b075b4af3319da40d6f8011cf868bd8a08248231680a000408e39388002cbe35a7828133a0018e0028b3000ea642d08065) (pickBlockF k 53 0x2e1d7638cc2542a280f85f04ae0dae479974dc9a270d000617415d320010b0d0405478558cc1001800a6a6f131d6004382890515cbf132f2010c4d0286395c005b30b958e00 0x23d5465461545c185b15dc0007bb106ce94e001cead4ca15f66d0835dce6b72239fcc626300e47e60330507a67985f6a502120163f002ad40a610171f4e65aba53a8f3c06c0000)))))) (pickBlockF k 81 (pickBlockF k 67 (pickBlockF k 60 (pickBlockF k 57 (pickBlockF k 55 0x618fc485a170d400cc330dc00e63db783e00001c8866c001a822df5c810002a6c8011e123eab9323e09300ea2d58a144c8800040968b529f89ab34916df8c9321e0e6c5699d0001c (pickBlockF k 56 0x4a12ca0073ba0400ae003dc0000432fce8003b91c2c1d12a093e846591d0ebe002e53a2e54831420017359442d531d0003b05040346820af468d37db9c0079000298895250c5c491 0x7e08d7c1c70aa8d43a0033c9a9459bd5367d66000184b74808004f771d8aa001e17d06b6799f9266c001d9f44a6c270340000009b0f52100000a32a8a41c7f341cc88833a0147ae6)) (pickBlockF k 58 0x50bbd44c070bcd80e700331048a4900068442a050d8477006dccf83a021ce595b8583cdb36074d4cf0007c4693198007c04092d5aa6d3d8d8b8a70027200835ba3c0014003996a1c (pickBlockF k 59 0x55b5404627e124f2b92b04dea006d1440000711edc21a30a3d0ede11aed58e65c110000000028fe0036a04e4d051964666c120000019450b1b46f550001c6c2a11c90f4718004613 0x63001107a120785c8f511f03867000003a0906240e80055800dc5b7a8c0126e2cb2800e4720015c3361001e07637b9d06bb2225450b200000ea7b020709054149000cab2933c8e58))) (pickBlockF k 63 (pickBlockF k 61 0x37d0c4400200ae002d85da800712688a7446950de894e91c660068800bca54900028a83489d1e603db9c00d8288443e047b925d89d72b5000fd5716098002b91cdc070d8f14683 (pickBlockF k 62 0x7e060162c241101c306b1ed987d0028996933f938bc3c289eddada7e8c12c10588092a8242ac4a8495f8011c42779f0ba474f3cc008b5ab71da0000000264966bcc640074931b458 0x3b1cd10690d12930b00010844b71721c289179971e6fc473fde0ee57374005c7b20d26b8000f5381171a74e24e4f291eecb0da0dae92363792c2f11a34fa0e003f82ecd02b4ce086)) (pickBlockF k 65 (pickBlockF k 64 0x28071e6a911ad044b1728b8f2840031d62a30d96c0055002217a2e3d801781702059980b423199aee7087cb0d20e9555adf4c98c449a5881d1a44001b46e48001904af7000656473 0x5100c56040d17cc64f0f28c00196b001a6d4568d01c5319111e8bc59b692af327244004f2083578f8001f06ca300001e8ed5ca4c00813f0b8541e3300168447b8011ccd6b84c2234) (pickBlockF k 66 0x12820d2937000000fb5d8000064062348800109a8e01d733093e810daf5141a4423cd400559a5d2ac3f044143769aa456b43905c724722b38103d4db8038d467854704927001e200 0x37bf998c841035070003000ce2a60ae4905651270d67900111d89a7832c50250023460377ba018a532886db2373f345ce141519000472280016006db7dd6f70000038fe432bcf800)))) (pickBlockF k 74 (pickBlockF k 70 (pickBlockF k 68 0x4a1c40037029b98ec43200c94b33489c00dc78805481030a8436050025c00a5000f9d600398005cee103bccae043b702adb39000b6ee409f5582b42b15744d55294bc36673986a17 (pickBlockF k 69 0x669819cf45500000a3003883e9c5f3486c007ead184ad5e879da745fabda6d95f34d140300060bca7292d9bc00000fcc8960b890ce4a78800aa8e58001068c52230340027315accb 0x39324007d08ba1dc0e1a001f6f65c3ac885600bb0de257419802d71d2908a6d7ba15823652000280029b04a0cb11934006b3080000cd240014e465e000f6766ea95ec0c520d9ca2a)) (pickBlockF k 72 (pickBlockF k 71 0x6f8812e0034289e2df379cdf8533d1613e0a02a419e975a8b5d8c02e0951a477a95400934f1909800448009257009fd4ed517be08e7e500016c00451915a73699b0dac05d240b24f 0x700018616f91412c4002c5b2004b801c2f765000d26b249099e73003c84c013405c0ae560b64fa6c0716824002696400032b8b96e00280900800000015e2110000fc644a8c1aa01) (pickBlockF k 73 0x541f80692111716ce3518a1beb44128caa326089c04ef5784cdeae4c00120162bbe9ce82580ed1c6e6388c14a01900046e049001da0014000ee570015990ea468a5c28911170464d 0x14308544a3419d9088033d8b4001111dc64e2500016d211001868a002b918c500331c2464a28874e559074402162908ba606f3b09c82761dcd2e8203356c647a95c0a5b003fd5220))) (pickBlockF k 77 (pickBlockF k 75 0x192a54aba6d83dd065310010cad2a0f05c106b8f154a279a8034de4ca78988c00111daf7320c800e22d2857a69549886ebc0ba342ea864a8d1a4a731b400573ea9c9c301b16908c6 (pickBlockF k 76 0x729000a2e48800dafb023484e985eaf0001c79025d45b002988e830c93c98f66d018f8650000000323b9a91e5035bb400c30001db64228179263310050c2996e1bd8621749b53200 0x7b1ed78ec3b91000c4001a8ba0379a6c966a69000d000491a5603e080d10c0207928010043a292c8a5f2ccda000fa58b2ac003f5d6145a8a8f400003d9f65344a55b0dd5d00166d2)) (pickBlockF k 79 (pickBlockF k 78 0x2e21caa422832dd0c7741f5f8b17d0b0fce75a26502005691c00de5a8b9fe8409ad1827a2d8b1fa007db6400007a080d2565b93000f2671bd108f7f044fa250f335b4f30e01c005a 0x2717d02cb7aab898a3491a19a0000300caa661bf4e63e6db088e005800000615a825d8954892000f2508d8d6861693c00ac3634944a9552e5d0773b964928b7d13560560027140a3) (pickBlockF k 80 0x54801d62b5a34600c954b9d2600002d40c3b0c168a2515b2dd1676518d4aa75072e1c0c45818514e1003588ebc428b996092091d042f3b3a048e10eb4ce628550003c8f0291d9a2c 0x1194138346b8b1660000000c8f35a8ac66f34c30c20852a8c068ed001f4006d00299d6b31b000c25972a4cf0050d809a0916d918001a78ac82a0000288005d211d92ed50021906fd))))) (pickBlockF k 94 (pickBlockF k 87 (pickBlockF k 84 (pickBlockF k 82 0x114b933ae860fe379e8e464760b5de9e1db5d4a001f9cc9404000f5362a003eca6615c89800e550249049863000000045801b83e24000fc94652c46af32c0c400452a2903099 (pickBlockF k 83 0x549a00c42411ac427500001f80057afc98b34baf9922f1aafd14001f9302e6a7d00196d110110007760bd5bce00d228863f2111134b005a4172b5719c800175395000b454a881e54 0xc8000078000545ad34c9002c047aa69200000160000c0019c00d845b4d1a283a000e88d1f8e07c656b3c5948176b8d9a6a64bd8d825411e8c24f263593ab62a90c44ee1abc5ec02)) (pickBlockF k 85 0x38a34beba7a1cdbcfc57000d69e4da4ccaf900135365b3880168ed1394de27023324900e3f18452ad2f3a906140912d428b6b1d8004d7406848001a2ec18cc5d35cb0e22c91cceed (pickBlockF k 86 0x922d9ad12c111d40145000e4000d8004e41340d15c007736946c60019d1685620cd84ee5298000000026040077b328020063328cc771a33930002e2cd4229250792882410cc0ab0 0xf0bc50753623008173a905f29a1b0790aa92b3c14e004d338d8360039814f20b28934c4039c89276181ddb8e6413bc00c24fb9800a9601714a004ba79589e09850b2f213998a0da))) (pickBlockF k 90 (pickBlockF k 88 0x38800b861750853c6e80035da0128bc4624f3f80102f37396c8eec51b6400ed001b1305d1e9300aab00214c2d5559e818bd2bb993c4600078a2c442800c6de2a00000ac18321be7e (pickBlockF k 89 0x619300ced6292c2032211e51a90002ac00cd719187a6366355305a729a1f6bb4893952d7581b9fe872a98836b518a4c00230e001403e5c9e5c02c5185906840031c0c0e002148ee9 0x500b400000e8b42c0e4080008ef36368aa0062029f40000055c20815224642d002e17c09349a404f61f0681acd0b001365c05a3c00002e800aa2f7a9a91e402997422ca24980543b)) (pickBlockF k 92 (pickBlockF k 91 0x372c01800090a14e0023a4400cc1fa8d62494ea046a407599c3e0013b8c046253a599e6b578002e5f1b32518b27f19c321b003818aae258794efb6c929ba93298411a0e6737094a2 0x2a958316a0017cf470bbdf4ac049d4fe9d35031f8e26d37d8e000003c7c9879345426e74b79ae0069000228460a5400c11c9f07244552b9be002cbb87c274a001227f000518ce8) (pickBlockF k 93 0x4b2297e7768320a240002a556440018c2c247ba45729c5bb9d12822a1e5aa003d9f5626109a94f4003798ca6ae069a0f0a64002c6abe56244f0e16193d1a660039d6e9e738e15219 0x45150622e2a3d52800571f858380c01da0ae488c154354317400174c981c42d370453ce3349085ae2112b5bc1313ab108ba269ec3e3e00085fcdc652c1940064b4000b65b2b01c6a)))) (pickBlockF k 101 (pickBlockF k 97 (pickBlockF k 95 0x3907d3288470495e8f4f8c0a8a11c8ed841f0886daadf10b89f204683e94c002cae000192da7c2aa8150009aa6628cc004300388402546800b600783e4002e33b840e3c2a011600d (pickBlockF k 96 0x41a797c0100269aa0040800cca700388e4096681dea002c0010ae62236c120b511e4b47665849f4ea7f0d0707000058de006925548393f019205a65a38009e51a684a0004911ce70 0x714e1b31265ae00000c080000d0003c9100001901a07884ecf240185a29d7a274284b001ec7abc001ac96840b2545e4c002fc8ea71b0f5e830720f852df461f400004c801e275)) (pickBlockF k 99 (pickBlockF k 98 0x298019add2c3a8007a0022434143b28dac0014c00e6a22f000ec150c92962080d03c72e8740bd86007180800c45b1d96298001f0a40e3baf01a00002e000950e86d7016552208c50 0x205180e7458715ecf070000e0a5bbc4b20073bf46ec4292389258090cc443b70ab800157f19858dc4a1b000004c1f02c0000168bc273d001e2f95b0a400c1501c840e6000200000) (pickBlockF k 100 0x6baadeece0009c00e00622d2e6b633f4ec254880136fe4b1f44880449201ede5fa99d8cc00318c8411da504a49530b1b0004a328008277144900017b8cf43732b51d65f0090d1e90 0x4b68f2fc0001936be5db70007d243c0d8813717c86421b3c8a2f809a902ee6610251cc702028e0ae5b8000008112b98c80321e9d65560801a2814636900005b8004e1f4d3f05cc2))) (pickBlockF k 104 (pickBlockF k 102 0x619087c256db18709b7f29c602b09adc002925370d41e1d001a24c329b400fd0019068c51ea103c0011a60641b001a490842415c0c672e17512300daf400a02015dec12518c16ab0 (pickBlockF k 103 0x739490a2e4b1a4a0b24215c64645480c00051c241684f191f8763104b7510d709b115a180012cda8a772e8ccbb20bcdc80000049f6b109a4c70002aae120000a30ce6fe1a90daa4c 0x57001a8f45f3980eae31a50e8845d1008aae3d1d064d5000bc228c28075181c158f15a1d6e21176f6762a100bd622e140661b874286d68001c45c2225cd0750a1a1c2f10014c5c71)) (pickBlockF k 106 (pickBlockF k 105 0x5bab5b66e1833c648565b20cef924141ece1419389677338011804002ccb400183d154ab00148087141024865f000fd0a73721ddd6e20022d943b58230708c62ae000ae529dcbef6 0x6b83902b87e9f4e6fd30304ae8e319e806041cab12c003c0a4321b1e861de701daf4c42d110385e39000782e5d358514c5c23288d60064801c6fb483983a363880da43d612c0c469) (pickBlockF k 107 0x6c90c007b6091408ca6aa912c0056105fc9e3938876df5b1a828937589c84004d1f4e4a013081ca274eb25d60f6c128a89545b48264b2a8ccb6cd2402cd4a573311d20032a48ca29 0x4aafc00bc5f001baed4f9802c6946800286e05248e48f5fbe14005581ccf28f083ec188b153751860169ad1826002e9963a55001b66c199996f0057bf800bd1a3a05c586717598da))))))) (pickBlockF k 162 (pickBlockF k 135 (pickBlockF k 121 (pickBlockF k 114 (pickBlockF k 111 (pickBlockF k 109 0x1800020030a958004c2a3249060380012cf3508f5e418000f1d01961b410a00179689604340215a56753bc44a91e2ecdaa3003c54eaa350a908890cae80000061a17e280d8ed9c20 (pickBlockF k 110 0x369152e00698e8264e61801dead33271ce1e78b9df46c3eb7800d60014c8cbb469ad92a230a6c006614801ac000c801cebd7980c06006e400963643ae00013001e000006d170a61a 0x458001eb32297c78005ba71b2eb41898006e7c00168e57bacc009b38b8c0000788253abf0019500f26e00090030eaf8ecc35b1e400b9581d400bf0f1e1ba887880000e15b21046be)) (pickBlockF k 112 0x6a9c1c8a32a08512f746328ba977a00014ba119a400c80003456633536024a55e844006713859d0b5003e06c374b814009a1500000b95c07124a75b399dc931a85168121b235be00 (pickBlockF k 113 0x5e9246a5a24255d400520b1fe79660855087139082e1177801c66f000007663033c002e40b80000a44c8c800492c000986104824c8de18bd86c0d513c8868706155ac3f4e93c7e15 0x14de8a13989de0b6404800f233000ae156c00184131e0883cf9560b8c4523926da49776b10d614550b1b8885f0001e5640ac0005f698c0002531bf400053027800001a2bd4e82))) (pickBlockF k 117 (pickBlockF k 115 0x21c007510140940b5d26856c6002a43e320a96cf2ce16220b247639dcfcc7000f4480069181c8ef5a0d80051271d842005d001d056340340430410bdfe003c2d8bc737e130889f (pickBlockF k 116 0x77381a0110126c0075758bc7a0029bec60f94b8f496e248291a8003d8003080460d146516faf4003d2186c6abc3e93c120079ae02092412ade27b7f854007c001d43c7700001b8c8 0x13960006c0d076c66225ca23c78a91388b14b6c70ff4e094fc573d234a4ac76260f4273bb11a4e33a000003c5e270b6bb52921e06b7d8001c3c003bdcec4001c57a2c00000bc00)) (pickBlockF k 119 (pickBlockF k 118 0x31374004a3593dd0426800000eb1eb30c2257f1cc4ae8083e516462f9b838fe1f99892006d981f4dd002a50a9e5f3e5e04b32b14ec987fb7cfabe7c2090c9e59000005d1fa48586f 0x32b38003e00388fc00000110659443e80036608015c467594100000cad1c4a2473b8de91301f9809b00038120d283f928a53fba89eb97d05174004d8f53cd562159f68100331a872) (pickBlockF k 120 0x15a0c007e348e4040000060007400001182445a788cdf44a84ec001b009ac647a939e0912c001da006525546905d30940e02c238d45d3a8c18808708cc00007c0840ad015001121b 0x62131c0bc66a4490b80eb189000160784ea35e319b60039374540205a3c985244ae8ec380a29c3e59392c142f100221c4054b03564d24a28ce42d69800f80030bdc00090bbd9b800)))) (pickBlockF k 128 (pickBlockF k 124 (pickBlockF k 122 0x1b808ab27a581c9f2a101fa886d90900000ab286a766e0d4d87e1f83400512313dca6d003c0528e0896994f3382e18ab111aa400496780188a7272cdccbc12b0590725b30df069 (pickBlockF k 123 0x6b9d12caf63945809d001680efe19148a1002712000cd0b9349a404b375b4d3002a49eb54dac440d0053a83e1411af84cac5a9c82c7d0017102c25a1f94c793db0d226b22a54ac6d 0x31829baf651be878b70013092f86e3a8a82864b2800bd3936c54887eaf026003d9bd28b258289c2d41e2b0365675228b20e1d1590c055b9b8006c16b3c68e8750a468bc6e324dcaf)) (pickBlockF k 126 (pickBlockF k 125 0x3d001b4b40e825504a349dd14ee0d3c56a5c233b8da5c3b30024ec2694934fd4984964b400044d0bd001c4e00074a31cc2c6f0f8000137b81b475002e0a6546db29ba610b0fd6af1 0x142a53e584c3a9c4204a0c86ab118399aea83282c383e43a454e4b4985400005e8797c406a3bdfc3b31ba800af5892d5c00520a1820015948946f0ca08badd06abc72a346868b070) (pickBlockF k 127 0x26045ec1c5fa6518fd393cce6730040166b35722c2e30160c83c405a00192260025000cf799e426cf75344c8b15a2985eb20711546420029994852fb2000180e9746eaa013d4cce8 0x531fdc286110fc8ab36ca00a4dc7480000002b004008751a51260d13bc1a08e00095c2cb07939ac38411e174cd2a0b82e1a7f341f27c2991c00f47e000fe00299cdb86a00048ae6a))) (pickBlockF k 131 (pickBlockF k 129 0x113d4aefc798cde2003486c46ab3108de60042a00767354948247a46b1c201a7f3a4d25e1eb355cd46621554000d895e0630011dc6da2f09d960d1a894740004139326d39958c87d (pickBlockF k 130 0x1894d48870bb71e09c1c254000075800e80a0727430f81ea40c8c800220780f0a225a6d53a0e56cd331afc060c4b001e2670d801f64518ae09e9605800be4a44831800c4dad9608f 0x19388c2da402a44681449e44884692f034747483d5a335d980c4f44835d2c91308016a580b2bde20800308c2e70031cdc77671d5aa703cb4868e61b850001e4f0680093001b1ac15)) (pickBlockF k 133 (pickBlockF k 132 0x5e349568e093b4ba6f79801f4c01baac4e7700000ae70122a806fd7d9dc9ade66bcd7e96002d44a695fba45c8962984a2675280042ee60974a6b14c1306a000b118c2f6069f96a0f 0x38701282408017eef5419800520610800a800001281e1b35462d56f2b4f0cc64b04dc896eaa0a6fc100010c955029000984db51d8300c35d220022ac4f2fe3e0f4dc81478007ecb) (pickBlockF k 134 0x41a451c5e003e1625a2eb94b09b6b9194638358e9ca7c2bb68003a1c84808ab71bb98a82490017a1e16830121603a19a620339196c006b9252672229ad86135a048000051ac9f844 0x4ba9816845eae5fc006ba0cf45971af082dd0000056007994c424b11b2cc6c56d96c58495987dc66b4c9ecc65a091909ea31da5c9acc023256a8919a44140005a490e937e0e15661))))) (pickBlockF k 148 (pickBlockF k 141 (pickBlockF k 138 (pickBlockF k 136 0x5b80100005819ca4961b918bab51eb04800258979cea4440019c9b00ad0282b2b0180a0a05269d4b40a2adaece0c091fc050c04800170027d08995d9b536001fa5cb2da2c1410e00 (pickBlockF k 137 0x1f05dce27782f8f4003326c00c400060000670b7cb4043d341a6004e3d0347539235dec153b5564a76fb28f6b8742f1f8e9001b04c9e4000124f86e8208c40000b820b967bdc8443 0x3183000f27307838957f280b0d055375046d300b12c8445a84005a5d82176146e401740a0db7408983f8e544067b88532d340b2c16d00614dac340030d000026295ae02162e80073)) (pickBlockF k 139 0x37c00e142ba5b8ff43000ae2a4bb3d82c15622ca6d900260ec00002ec866b1b02c004357159c25f5f8e1f07c2333d6843000c8da434d371dc002d085a2813b000c63e6a03cd29b (pickBlockF k 140 0x2838005f0180172653ab0df8ee41914267f00001c44d2e0f88464200018cb54d00d16cd000015a0044824006e49374d0b11604c347b001b40081001a8d0fa0417118d0001200081 0x1b9141a002c482bf3584ce4005283d1c85309ad4a333414568140280030a1330750cb2703103456312e8763c48000984e1239d46654a1758c005cb7152967b801426406a99d02c))) (pickBlockF k 144 (pickBlockF k 142 0x2caf9fe00243dd42f21f1a110bc7b2c0bc007780112f600001fc206f97000e7551cd46d0579a884cc5a9bd84b500241f21324240cc02523c9924e7e998ac991c811b01e4c3d11089 (pickBlockF k 143 0x758a474830c9dd02b300314241b79088a26d07a51aab27e024e0e629099a0a44c2e1a27f5e9e52082450d9bc00070bc00076b000003c002a594a11b2d4103f3229ce0384c07c6600 0x2d96c7210118dc00c461a9170b46c080e4340027098b228919d00073084b01e3918440cb578005440003e9321b74a8c52b53702c5400699a890006aa011ac437b91be74269e090ef)) (pickBlockF k 146 (pickBlockF k 145 0x2100244039801a2e8388f160d13d8018e716f8d1ce223e3658aad7ba11fef1002c450624d8280047003b800b06f801f8ce089550856238dc0c731200042b55db61348370aa146d7 0x7e3704c8800250aaef1aa313e8966210600f099b400284d8fcfea05f141149b4200156005d1ac1e0006b40ba02001c1d6de0c29d9e1f601043e002a0809e003e8b4fc154480000a9) (pickBlockF k 147 0x46288c6e2179743e4303a10989a4d800fa0a668008cf1663c50ebc5fb006c0c3b0ada2910f27190a67fb59b04d2580000000f3ec58ce46bb54e89118b5da1c1d26912ca39a61f2de 0xf33d80007abb48a882aae814ef06b858885629e9cafe1f9e92e9971ad91cf32180156d27e1b42ce34431524c0349499a1e010301e4b063a1023e0837c00b13a834d2cd7c12c6c00)))) (pickBlockF k 155 (pickBlockF k 151 (pickBlockF k 149 0x472155ea11f3c0ee40721e100ef370792afc2803df4b30031582d20ca551650402fcc8dd0e000d65525381e8740d800463c7a168c6c377400aa0058801e60037a418e3e28b6c9027 (pickBlockF k 150 0x5989d90a12c20d80836ba8144c36c08d886314b543479002705cd913254120069ad8a8152eb181c37141fc009951b7470a9001891ed300001be3b00000525a003093c1c5dbd000e2 0x7bba54c2d7d21d60ca1a139e0bc6c33cf6001037000267d308f400603bd90e97a8007a004fbf510ff24aa8b0ab1a221c89973359b6000312c06886aa6ce80e47000fca44a0c532cf)) (pickBlockF k 153 (pickBlockF k 152 0x392b4684803a1c763f6cbd13cbd40079329b152e0c2da282b1267c54b9dc6db7e095f0d123bd9988059800622b6b001d86049291863160000006179200000006245625e7e800c8e7 0x47b99649416bd8dae00e000c835079290a09001481a2247ba076530017d721d000f450242d1adb06334801889f12829b81365268c8b62f2dc88f3273b4ce0019af820ff7bbe8b4a8) (pickBlockF k 154 0x4515c86866d321bec476278a6cd0b399cc034e3289adf791bc00d6578c5de594a114481b3d8a1928926375aaf1622b44ceb2b80038264c9193c6c2ec007c9a68020b2a8673b97e00 0x1889cfa249f8461a5aa7576f02c30000a6622a8549f001e04000003e8ee007e0754e0034801708f540013e84142bc16fa3b391fc20641e1c45737180001f363f8b637453040c6d))) (pickBlockF k 158 (pickBlockF k 156 0x84000e140649d4d175285e44a881204371d906be0a8bc4400549e9e8af00001fa16291846cf80d1a940431697400c2000c5e4476b8d4acd01712c6ca1002a400cd0199c0000 (pickBlockF k 157 0x52a4a8f11229c003977001f4c5300000041130692a727f211d6e16f1b848fd7ba48208a080042483688ac62616b37022aa160f17a80040480ea9152295ca55a800009a27924869d 0x60a01fc8c00080a0c76280130652c8edf41d671bc209b3ba74ca5b691ec00346aba000763439d9ebb131243ea1343e99a397b18914c2558006a552f0301a002284020c20aa044ed4)) (pickBlockF k 160 (pickBlockF k 159 0x728716e00038c8d4ef210a15a2b398000041012dcf8f95c000d2367c236003c319b0dad5242194e0031aa18e00460015c7f6f2d8000b733d4627454829c4d24eab59c8b011ecae96 0x3d800aac26f115a83b160d158ae2f8184c6f022584e2f52b7010952586552f13804958007b95c00fa650104ee62018496516fb8de20a7d090285e75001f67a5180dc8c949998a20d) (pickBlockF k 161 0x642d984a14a86cce3f67800acec0f868007170b1dbcda3b001463604a00306049b25f0da34000ae436f804de3403285a6615c25016004fb25dac32624c600002ba51e3a042aca65f 0x3391c27007580146086580000c34f8a5246c06ab800f7142a5889f000a0f8aa3a935549d002e18800273957c1743334262130104620000400f60c00001902c00084002a57875bc1c)))))) (pickBlockF k 189 (pickBlockF k 175 (pickBlockF k 168 (pickBlockF k 165 (pickBlockF k 163 0x33a6060ec6318578f61b814048b00130ce00001ed58263c001c20069964001065bb80041751d4003f50801145726b999600153d4e4580d0a012003200536006e000921312b8c34af (pickBlockF k 164 0x7aaa1ee00743edcc004300150650d148ba844f821eee745804d05b6a9c094b602801feee2933ce0494009df091611200045691108400573d504e71a88096fa003c166f36a0613c62 0x7721cb60b71aadf26e1183076e558aa5d08b34be0aa79429a850a2062456c0000001a0f070908c8ae738fddcd73eb388e00653f88e9478800f66777b7ccc0938001228744a840049)) (pickBlockF k 166 0x6e8cc5e960f2fcc27600001f400211a800f941378106c3f9d1322e639cd64b3101b80020340d04aad350055a295d00174422a93100f73a014bca273b0dca8837ba13e6f21011ec00 (pickBlockF k 167 0xc801a20078904445202000b0f00582c04bf0000148c25a001c24626801209a00000c8f16109c8c870000188107a9614c2f0002d3e2e74bc15a004e82c5e3358914005a548940011 0x180bd22c2000b8bc02763b104090f025bee72e3e8beee6a001e61f58aa5143861b8460cc0b270c6076ba40840070b452ef2548240400310283a96278014c0362800c0184e9e800ff))) (pickBlockF k 171 (pickBlockF k 169 0x7ea98f4634a8d95ec729b6d5c42701643e5c3095da81807ae8900076929500d0f2b5708e2d85582cf440a4904b0007810f4668652e6b71b8970d02739c005a4aa80201d62a29fcde (pickBlockF k 170 0x2496400e079154488d3e001906a309991e314b0a8002850b240ce325095e45277bd0b04a3a14c00700000162bf6b94534517c800188d36acc5cce56355b8f90ea39320d42be4a05a 0x800d48e7d000005c6e4683848162739446260c9e0860000000c21d0021cdc29071801c990337d586663289aa001a1b93688589b4f0ef452f400982c2709edb6712c786500000809a)) (pickBlockF k 173 (pickBlockF k 172 0x7f13800b2002f436374c2d1da4377b4084451f0004a0038129a6437a329f65649be800002eb31c2591e04860193591c78206903d6e4c018854692698d838481d801628a1a27000af 0x66279c2030002c00bc57b493c7a5f3d806136f30cfe0f3023dda841ca9d1ac4303513e000036cbaaf232317cd00cae89020558c8d200648bcce2b58801166a2c98d0a0004b6ca415) (pickBlockF k 174 0x22b3000c7738017af06ca6c14001595c3e6d05a052e007893dc8000035c00da6280d40292cbc40c131085000412c318001700019dcab73a8800090391daa11761752a44723318add 0x7c910f04e00359a07757121c2fc66031a8116a065b2cf479a98461018000025292adc09074ac0daf91f000ac3060801462c733d116553ea59f2a5082806281068003a21551989200)))) (pickBlockF k 182 (pickBlockF k 178 (pickBlockF k 176 0x730507443000e08cdf003ac80394382800aa2d0011e0002b05c3003e0013e670038d88d521315386d298ed92dc1c8ac6400218b14c65171641c5c2d0011000693883ce805114dee1 (pickBlockF k 177 0x6c8e0dc3a193550a133412d1c30560f48c0033b25ee005b0008a317a9fd885a063186e0e002e182a70026c126524b2d8e50529509200451586aba001900057558495c61070010e7f 0x208d9a431018e48e880419090be14c00c6394518d7e502e809d24200248ece15aa4982434a8c986e86e000d2d917000365e7024c16be43a0c003a0009cc60059c018c683988000c7)) (pickBlockF k 180 (pickBlockF k 179 0x7590c72a6129f83279499ddf681599e91e612385c2cf800055162524af8e472702bc00851eb2140db6804422ff76a998e9f4f014baa451000389a3783016910004cacb45d8b470b8 0x6c80028a75f0d57ac21b9d1f0e3422e052766338176160500c007b161bd6276692a9021b2e000a6e43712888f867a10ee6c6119de6a66937dca25553b460670021058a24180008ee) (pickBlockF k 181 0xc3cc7ac34c269ec4e2909d303e4d000084c75000404e0029dd8a9480ac005e002bd0c1d78ad000f017a45dc561d8f000860a14d4ad40b9b988f56316000886e268a2a23bb4126b4 0x6d161c22a230dc88004e9d89e7a0f2196c67002210ac32f95132183c24c00006dbac006d3a32436ae662e0140867064881a3890592fc2b179840011979966a5280000006c989604f))) (pickBlockF k 185 (pickBlockF k 183 0x381501ee25f16d16400001400f30434000987706094af600013aef2c0d186735e0f8045f2dbb800981d9d800d75ba55c8765f2680043001fdfe12513e0f293000783a0054b581e55 (pickBlockF k 184 0x89900023452f4fe7a761f50062769611a0e27aad34076f0fc386b4db084cb0778e43ee4029b490001a2d95e41228d026d2470812ae828b84a44344094aab8002a4003d401d4204e 0x1406cea6221800ec006c10d58b967a8d00ea5b965f6bb00351ac284d0bc0c381529800a57a9450ccf0a0249471690040046799946c1b431510e005d0ad32a6119481e9b07b30926b)) (pickBlockF k 187 (pickBlockF k 186 0x2142cba0000136000f3ac04540b134ae62278006c51520b0fa14370ed26ad52b0400171dba07e000012c68437a3f82c38332f84017588f180621f16c3aa610af1e83b6229d02a2 0x2899ee00000086112196cd8f67831114935a114646c781fde23a33b8cfef35d20c1cf51c8002ceb5e9a546b6003e4c600402e1f0d86aa3ca63f49a9880003db18789665b900000) (pickBlockF k 188 0x4a9e5a9f128d367a98a40b1ca61ca03000cdd2e819050fca561b20d4d70000064b23e98d361e1f2a5427c7f904725e10141fe076e8009aa96c1dc00d9532345c124ca285cb7 0x5804d36445a8014427619817e00688a0003b2a83d9824000bc7a00362094a5475800e86f001500000319cde030089c052824700000472b2b1da7d03bdc306309b3dbac806894d6f2))))) (pickBlockF k 202 (pickBlockF k 195 (pickBlockF k 192 (pickBlockF k 190 0x3eba500086f24918e000175acd93885866607c9687a0065850b20073ba48c1c0c109f2cb391ec9c7614128a08b1732cb0d73ba314800000d80083003ece01c7d92996441aa44008a (pickBlockF k 191 0x50abde4b1002bcd6fb62b9000223e0a04e9511339226e4c3687eb035ba9de00099ac164d27aa9defa278a88ebc5d324c42400000000667aa8dedc009f12690443e4ac2c3e1598ea4 0x44a1d8412002903a4b6b8dca87400044c420679e192184ac01cc0e003654c2221159aaeb62138f4432e23d664132b39d600310598689378dc00914b8600021403bcc6283ea855212)) (pickBlockF k 193 0x198a8ae962016000007f08c00cd4b87cbebb1e800003646308140e002e9c28f3f000b01b5929dbe007c3ed5847003b0660000398e60027885ea5653bcd90744c0016424300d556bc (pickBlockF k 194 0x7e96928054a000a8000125df8004a8e4ceb764be8325c74ac4fe77341cdde007a21dfc1e620a8f2e6510d5bc575b27c004a0c1d800005f0505a0d298880ee806054e6b23da48d800 0x4592ca4fa0303c0ca40fb598cf849801a8b833b01346e769841ae20b17c987d5498c00187395074622321966c273aa4e48523bbd7af1322749eca01b4000176482d265b542057a00))) (pickBlockF k 198 (pickBlockF k 196 0x6fabdfa23379a8000000228b885572f4e07f3b260007a00028e6d42c8583652372e18a143586966ca748dc06f1570019ce140888142d322b000cf31919fc7a633640e0d44000725b (pickBlockF k 197 0x193c800e1001d800067c8059a8d1fbf8009000b24022b0e0ac009e288181e9100aa1aafd2c34c0a5a77b7976916f2dd0e483b8652c9a2a3155ab102b3d1e227425ce6c7089191835 0x1e929fce07425d425f001b0329c7f1217c3620178004a5d801c0ae2ba50a046680150ef4000c180630004d98cc002d4440021020d4d6188d474af622250cd93536800001e98c0200)) (pickBlockF k 200 (pickBlockF k 199 0x27800be0025a44c8001908d128e34bbc00557298cf6000d9f0deb70e18d9eb751ab4b03f68be9c4b32b26d7aca7b2dcf4fc30a30b850029b070fa1c349a8c84c2b4360c5685dbccf 0x230c84e185bbbc5c3b093055acf4d3ccf8002e948f009003382a874318d866829259d67b1739c74a0562ac00c57b2355c7d2ab8ca0c851000fccf394000402278083227258005268) (pickBlockF k 201 0x2bb51ec27602007abd70210a8f83d8006ccd2514534001f8010c5418ba002e5133582a6a1926ceccc229dd7a6205b0de0122d03c42596e08900775939584174e09544897a255c8e1 0x6d001b479000009483003486cd43e879481d22a58389416bd832f25b2a0127d7a3f80a87000dc2073162ac943c3c08834a835bc0aa946c908de45388209ab0003a940004d2e0002c)))) (pickBlockF k 209 (pickBlockF k 205 (pickBlockF k 203 0x39971c0ef0021948006c28500f3398f0004d65ba5180874b20ac274fac8a88d001a5feb2588d86a2058b485ecf0ab08403900860828e6f9615202001e0ca861292d32a1590004482 (pickBlockF k 204 0x7336400a62b86cce147cac0b8390011d58000a1910ea95aa30502e00190c8584f2f8d099759c4d2014a0ad0c00090002c1f6522ca8000500152db43935e0cc62c01eab55c8008219 0x4729c0e5c7d314d27d002c1a4ae6621436a40014d82624182c0000301f9d6d106aed4c000019998b0003f12e5e38801fa506629c341738800000e4700050006314444e2002581600)) (pickBlockF k 207 (pickBlockF k 206 0x5b0f844146ca2d22003e2b920585d1719468648191225533c1a830662cd60352d80958b27106964002d2cdc09c002848ae30192426c5001640000191655a6a68b51146d3e88400eb 0x37a9df8030ea7c00d7000f0ea4f32001c6e45a00172117ab21deee6c1bcb60074975e0000a87078007100172d540000002101395883705bf9f4002a3b44ed64000188f17ba14d047) (pickBlockF k 208 0x11bc410000037cf8c140a5002c353a9836242900000553185d1c1f0000000ae020083000213e83aa417b405aea060258ab8158a9dc5a001e0d04c0009c56cd1a80170000aa553e20 0x38a95c2f337098280044bcd12c02d2e1fe0246a6528f233b0d6a035402d907d0daa9e2686605dd6c061bedd4a024a7d36cf0c3a114b5218b9b2000005dec3d1a035bea60024cb6b2))) (pickBlockF k 212 (pickBlockF k 210 0x1d001d06f51b199600768302cd3339d400000015cf6035c971ae230a11552000900000b9558640000000cd640045b24fe91003e00e7d0006000fb05885fcc7002557a6e0180000c1 (pickBlockF k 211 0xd16400be1b8bc2c8c37a98002b63174c4a427341e296090a892375a8a116ee6d2958800003f110796638048fe54a0050000cb99d63b52108a4bb6f235264a0ea01be8a1abd5b854 0x719cd862c678009c00599888efe4c93d140c35bb896004b3a89c072fa0984f1131719e6e00135420f0e335424e0f93d44d550801f0b66304cb6f83d00000de3f9cdd8bb7caf5c005)) (pickBlockF k 214 (pickBlockF k 213 0xab1964002538416a43113000bd3d801364d28875c62e522bda40038800000000018ba000028000021e96916d14d33cf88c7580000b55c354003434b9c003e1507058c367be1b033 0x529b998757180c00c376000b8e3440d8cabc5293400e5060f9bc993c149da4e7f2bd7673598b000001325044720ebadbc1b3123d76f527088b20710b6c007f21000acf44aa580075) (pickBlockF k 215 0x83c5f4a9598459eb44e8bd744504acdba000ea40c2461c001fec85f8a4d06363a04945e640418aee2c9b12852688a1bca100000c4313e01832485b39400a9000711ab4001d1aa3e 0x28b4800fb0012c5a57071905077))))))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 25 6 (fun k => (pickBlockF k 108 (pickBlockF k 54 (pickBlockF k 27 (pickBlockF k 13 (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0x267daf616796408f5aca5a04ed3e5ad4a25a6c0000005572db0eab277a66574000000000000169ed18754d8c3bbd2258dd5bde048b6b653548e2f393902558000000447b487fe1a9ca932308130d8126b71cfc635d166d4df4b6e0a58d6f03a9ae942f1b19272be00000012ae3d49e6965f77cf4fd627e7c6d3ede109c1bef2cc00000000000049ccd4c0000005c1b588752403b668cec236cb9d24554cd9b6a4161f65380f986aa5f0000003384d841c56a984a16c00000013d4090d4f6d79c2944 (pickBlockF k 2 0x63ed1ea34129ca4d96d9f2527933f59dd12ae516e564b89da2b8dcd5000000049db7db4a9b31bc697dbc38d9469c7c4999c64b7e9fd50b4ae017578a0644696641f09752d89f1c80c801b983d857e992504000000a4a09ba9e59dc38e0ab3e4d7f08df3c92a0de06bc6d613e47d00000000000011356c6f6b964bd66be8000000c018b75f5a6a06649200000008bd8d02f837c000000323d1f2ef3af45d625c00000001ea8d2f598fa6e937486f522e3015c8dea4b7984568264ab40000000b918c1525b54 0x8961b5bc499d90b66c0817e7084403e53b6d7dcd2d10b259546e3dbf0f06d0df5b8d0a6b5711235a90bbd5c227b2c990ac5f117938800000144369acc41473abdb925d3161f778c20000003d51ac43be9bacc74e400000000000061ab14c9554fc15736cca51391d76df2c3a8b101245584a0b345a716c97e2c9558d8c1b2c9d83f2d214b16ae7fda5715892d2a9e9c8fdd69b39fb7e729a3615395a5efd486bb6b4735f1b869bd1555e704b6c596c0bedadb85add16ee8f9359c58d4dd323106d80db48e063487d)) (pickBlockF k 4 0x7ed5a849d59c80000005c7c7cc9293e4c629c810a2f8fadd67337c463344d0f4946ce86036bcd85b79f5b1f40000008af58c00000027ca5520a04f92a9c7a78c0a5c9f81f4b494fe08603e78701e80000001b62acf56472053e2deafa92e0e28fc0ba5680000004f045506c7d049ac3659b1c1eb0209fd3d88c33db24d0000004d8f1ac6a20aa38d47a4c02315939168950cf0000000b116bfa8fa9ae942900d7b16c0159a2c1ca5faad746b7ac956c40ab78f389f63f5ac6364b7000000044b0d9e1caae1538a4c (pickBlockF k 5 0xa155b65bc59c9f0d6b70b247c9fa6b5296298e0884c33e4b7f000000169895cfb44c6ed9a3f8575be5e189b859e6cc373a8c15f2b38000001fe78e557d3775f79aa8a44a3928b4e42e5e805a02b966e0115e95acf140035568d2fe9d29430d50da1a64588970a78000000899acaf2fa5eac0a36975899a0cb4ec162c76ca5239c4b85b62706c6819576018c4686eb16e4bf2faaa79731d7d1dae16d20b1c2c890937d31582201635da6858ca274125b5d8b63093238e2c8fcfd62545130a733951f1d63d02000000 0x425923a54b5ca67d6a0000000999639aa7ae31db36db332e7ea0493e00000029f048557546e1e0da3be301574a968b1bdc889a16b2c9f8dcadc2ad4a8b97ec3bdb88146d16a9e4e17755651d4cae539d59ce516be1ffd7e51f53388985996982f913236cb43ebe2b8a9100000004aad7257cdb60000002c436ba00000092fd39e1b15a23f72ca000000830f40652d595347af454db56a938b63cec51890b2568ff565000000033f5aa7e9cef3dfc7e417413cccb18eadf24933ea4ac3763ee284d9000000010dd69))) (pickBlockF k 9 (pickBlockF k 7 0x6a6b2c5e6d202c3af460e04d9cc5a443881593006dc162c6eca6523d1300d1a9c2778194710815b853dcd6f4c52eaa85b479399ad9fe4d6f4f509b1ff5633cc1ba2fe31e0ffb4d644ba6f7bb33bb8361162a0ad6051575afaeb5a054dbcd276e987e455ac202a6332495b9e0c800000008e5b667fd20a968b1167e23b3af9a5e2ea956cf511800000012833818ad1f800000143cb8e00000006e91880000010a0575a9ef3b8ac49a16286d2bc207d000000000000334f1184828456d502a80000015e8af4ecbb61 (pickBlockF k 8 0x8e0c1280000028d36903c23545cc9c0bf244fc000000cd14537e2ec6145a91238b6ed9135828091a38000000b788c385896e00000006ead2a4f1ad0456d65080ebe1ba88ec2e46face3d676585be05b15f06034e00000001dbeb38000002f1b0ab779a50830e3857f451000000012d37dc0c9380000002e9d04e000000a649c7029e9be078acd05a93632b8366904dc1dd1afc000000632c3ea88a9c690b49e0000000000000b059eaab9268d5b46800000010d1a00ebd8bb4275630425283922dfa69268f99b48c 0xd6f9b81bd896c7128c82076801141be29acd589d52c1332c7a0000004cfad8c6234b0e3ee802f3ac04c9c5fa736ad20000007df646cc479ed89c0ccb7a0652c0dad0326592c632aa1afe724bac2a1a6edb2a406a8b51c76000000073e5c19a26c4d1536997c139439d5e0c194f8ab34670000004f98df6b1f0cb78fe805e16b431a2d5c8298ce0000000000001deb5c04dd0897a207d3b39be067209427e2a6ac4b80d3611f91b1600b1d6d6f98145d69b395aff5e09b611939f87eb5b2b8a96319dcf648c281c68)) (pickBlockF k 11 (pickBlockF k 10 0x7281b2cafb9fe81e6ad2cd674d2a93f60aa5900000003e53700abb3dea0b1b3458ae11235690000001e4917d11f4dcc50243c05d1d823360307048adb2b75ce21b1434918af5c69548c8540000002234df8fe48fe000000ab782a3a2b1ef0672f8918a4778113f362b9ed0bd6a058947e2926b2b0be910f242ac0000006455b85dc11bde040e44c0d7d0000000000002f0eac092624978ed361b188d66e86fcecba4a8c44159dcd5bd9ca4f905b15647873d9c420940000000000002faa3000000020c62f840b154 0x5a193ebedf16cf86aca92418cc5901ad8215c12186b8e2e27ec69b4004911930028a167ab8cb272b3b5120a4b8ff14f71c60c151be0e94df6ad74ae00000035963f9b975de1406d0600b472b543e892316a1229020000005e19a7d1a55aa6c7adf359c730c9dad2f131eb4346cf859452907db488e8d7daf451800000000000044f49c0018acaa8ba7006a6340758df03746dc33847cafddae147ba00fe48f564e36a9a8b3d000000109bace388e8d670cae00000031d3ace0000000000000000002f876c025cb54) (pickBlockF k 12 0xaf10a9d150d80f268d98fa9347e523061ab1b62704fd77056fc3289a5d3413b2500883f4c66000000046f9e25834fb8ba9557adc2a3dfb19e5858b619cc687569bc3e1ad3e59fce6dd12712451b03d2b5bf2fab00d15361542e33e295a02af64d52d956b81583e19df59ddb349f67dc68554da18000000b788dd3c187c4f96bb4b081532edac80589547d6eb2bb58e3335b6c790ac5bbedd2b181e1b5ef6cee000000306d1a91651693ca8c99c284519a42a1ba88df0e60985bc27f7f182a4cd84d5135486ac2a40 0x866acc0000000e86b38c2c9b400000082eb4b08ba2a9b34d527ec04b07297ca1363d60bd16098fae00000004cd81b29379ca0014f4fbbb7e1f662fc4341127b88e333eb59b1bab5bfce090d1128d82694f771b3d25b92000000004dda4400000066e91e3180cee85958a372ebf865299e3f58a6bae13447863344e0da5b88b006da4720aa6b4b2e05329b5488ca085f05393e4f9316c0ca8b513d3719ae0220000000000001348d63b3f135e3855c8f2e6d94a608c0000003b245757234b8ffe348)))) (pickBlockF k 20 (pickBlockF k 16 (pickBlockF k 14 0x4c9ade0d230000001664c5800000069fe9750ea4f9225e808690a64a9a92ada328cd4e1274789332a2e9fe67daef7032740b163cc34895df9a6d63ce37d36d2bfe7e291d7b2ce48f157669e1aad0612280000003ae16c717e3913025b9f084eda9ba542522371c228dda782bc02c26400000031969f98484ac18d3760ad13e16685f0000000c710452a082a8000000000000e5cd67ade5a7da9497cd5bade3ec9567812b98290d6800000000000018b03ed3d2111e8c6f8d4db5a1c7e3ec8111c13b88fc000000 (pickBlockF k 15 0x4012b40e5b5c8d1b4fca42458cd849d416d5f6f40acb639c67723092460b1921ceae80000008205339d6959ea02cf00000000000002517e059c7ad6a24c612de12d8e36dacd4c6b84ff4580f25311bd815c203ae1436b6a4b98a21d1891234269172f344000000331119df6ccf36554672bd846446a5f1c5c68eab335600000011d85514b128e004b7d5cbd380bc89c26c769452d144604231d4af19165a8dba40d6aa26ab8000000013b4bd0a05651512b14a936329f926cbe925f0000002962d7e7fc4a4000000 0xc375b828fb58c0188d0a64a7e0000000a3f1fb0e36d391328ebbb01ad6b69ac48dacda43470b1cda521151b6e9406a18f580b3f133887edfa67f0491ba94c3e193558dc94ec3c8caae65707ff8ba27f4095b08d00cedb55c7e1b696f11c800000079db66a438ae06aa530f2246b8cc2656a71a3d354d88dcfd00690c663945b580000006600ca0be37cb73ab959811a400000174337458962a80000017874ae414c63ca0b3e621a1b5b0e6bb04046571f2b52e025fb1b04c90482462095ae3f46d593b304d9c2a44)) (pickBlockF k 18 (pickBlockF k 17 0x5b5d3ebc08969519f0109f56798853e675451a7d56f8a21a370000003ced17f09047ee7f565c7033b89fd5f97df4e379b57ca524339a22d8da554c80000008389b9a79ad55ef66a6f4c47c02dd1a5aa0d0c53104b33eb52b8fc32c04b5e1797afd69eb668ef63c675a980c016d7a2dd7da521b961c7596154ae33984687831bf2054d9d05d026cc4247a079b3226adbc000000000000d1d73fd78b15a41f8af05b5716c082a096a60175448d80b85eb5db3d0000001a47690f7e4531423382cbb16959991b50e964 0xaada2d5ddd5e80000016ba379820635e09a90977e0a7311b674085a39b5c1569f76c4e2f134596936e8075c40f7cfeb0d0658e2646166019e57404844b237bb812d42ca9283ff8a8900d7ad55a3d47aed92d8db007a72764d19a559f958d22146847f4593546b3e2481b49e22fd7a405d1d392202225b19c02a82c12609bccaa3e301520706975d196422fdab49f011505f6ae24e4665935b9a0b659208c8aa0a7c636455be02165f1ef16cac28a6d4a75afa5841704e8afc1dc87d7ea6345fe0d913d991ba7fd7a) (pickBlockF k 19 0x6fe032227b9e9dc60db7a0364619e2dae5c5f0000000009d6bceb7394314da0b3bacf332b775db631ea835c13ce06a10197c78109d04065c290d48791745b5bae2d4cfad4c00000092612ba6153332035e970a488823b660c69ae00000004254ccadaa4b39362bdd3a93400000182987c3005a7af6a961dd14e73f4966b9a1b053dcd1d011cfc6f938d5d8d26af0e97e2704e51faa67b94ab789b520475a8fb74ea56000000195e19240e8f9a5f85435963b9e449d6c996aa1aac63a391aaa3b51ee64e0fa000000 0x4e640330e151e766bf8b4a67710e302fd4dfe9db6cfa019571bc13e4cd99fb32fade000000b3cd22000000143c4b8bb6966b1da332fe449550b47e0000000a9c1ac67f5c10e04cc7c356b52c5298806e30ffbade1cb57279b73be33e991e2b6ba1b968d1b45a3aa781d16286d08154633c32380c579dd1da4ee1a685f13c5b6da6851301c8d124d2704922c03c0890db676cec9d874a8301add569a0000000ba74533906b51692d8e0804875f824b7014aa0cab1bf3c0ad00000001fd63e96f098e17e06a19327f))) (pickBlockF k 23 (pickBlockF k 21 0x38ad2f1d5f5cd64309a8bcd80631bc166c69706d18ba3f6a5700000022c08d4000001640d705878a249cc53f32f2e51faa6b79e41ab8b8dcc5ed2f87c187cc8492389381145498a1332b7fc28d36029f15a3ee279a1847c1219b0227b5d8b7849647557065052fbced18c13eae7373b6d6c7d3261c49509674a80000000000000e64dc258e6c0f3b46b09c53e58dd15e1db90035e3675fa1aa4afb9ddc74adf8b6d7856bab2d6b617e6f38efa4a3635ecabbb558d2262b8bf26c48c8259b7072d9eef596e2d22835 (pickBlockF k 22 0x3f923f675ad840b34963e8458ba7412800000157c6fad89356abdab3a2348d5a340aa000000000000672ba01ebb69d2fd47d5d37c03ee89cb284acb67e56b148eb0166b1a212069046ad700000000aa097465305f9e3570ab5abf1f3116235f48cce05767f7a454b7e8df03868ab08d803d6535d7e093de5f6d2c5f03767dc462b4a9facb54825c7f82a3edbe430b9c35086d4e035658970a3c7675944b5d000000000000000000000000001a7fc6607e63f509c98c971d01913c643fee2d3cecd1d5a56e186ab5f 0x18d4b66aecd0f0fbd002c24803d252a9b531fa2bf8e00a2b504174b1adc99c9b810ab7f03706bfdaae5a88eddb38da736c580000000000001f0d4dd6f556f0f0a3080000011440f9249d7d1bfa2bac4ad1df69902dcc0541b8d19daec5b9dd18defcd45f2d5ac00000001f0d6c68f157b66e23d38f958c000000368a3f244a2d611b1532be4ee0000004728b246220ec0000008151466885c64fc0193182afadcaa542f5e3827711f193a0aa27f4550cc9a8e1d2d981da4cc0000000dd5a189b6a3170126c000000)) (pickBlockF k 25 (pickBlockF k 24 0x50c9a2c1f35c44f147f01695cd3ff39a8559e800000138d47a0000000000000a2d0480000007d1c223b0d1d8e628b734cd7d545d3968eb5f8a102d96f6b6707b0ab829e96e48f2a9310d70963d2a2054dad8d66f975467b0426bb5d555e8f86ace000000786e3787909126e86ed30748cc0411d8000002dda8c9119b5caee9be25f0a307bb08a58ab684eddb623c55ceafa8d8000000c12629badf1aae482f882cd7d765db4cf98d7cd7e2ae985944abda298a83154667adeadab4f3e0cb80b711683727025c9c57 0xd15a2a3945600000001459d72c81d39446f9e995468f004367b31e2a0000002446cfe8d59235fc13ea8e2df8000000000000b1cd3511cc55a00e6e33e727c14cd3399f514990e2acb80b619e4eb3d84c550f318ce624a7f1d864621acd7cc13ae10bca549d7ac63db2511be36a9621b5cb7b4ab1b16d5ab167193ec26cb0d6becbb851339c26873737d3a25b455ae94de5fae24cf24551d5be416cdc48384c333d45a32a4a20b3d59c000000000000629d2de4421534940bef0747a79b6b5180319d78bb18cbc36e) (pickBlockF k 26 0x9f32b83eb114cb606f928b67200000041bd182a780f845ca4a69e1b5800000074e4916a216c0000002963159edb47767a2423d7a2993b2d7c00000187db603d063436775ae5ed0aaa58d632fad30c7821353e5ac61f1b6c3e29a4df4ed3ebaf4acdb3b7c820537bd80d52d7f4a20000003f04a7800000342ece172fd7640f1b65da61b507c6cd622a346e723f61dedc2691acf63db6a1e0d27a7ca5f8000000ed847e025b3924f29c174e8acfc6b516e202e2a975ea070ade2ff36c0000000000002c09cee6adc71 0x1db6360000001ed6ce03ca964a76c0ac808970a0ecf773f13587b13e9b695f528b0fa70bd7808892352cb595f744941cd15c65f1b3000000000000000000098cd1fc2cd5ea6c78b75e0b4800000042df1b0000000ffbd76542db186eadc684ead7566a57731e346b2e631a8cce19643544175a33ded5ec7c7118188e7259e82acd75a352168fb66f47c00000000000010048d0ca0b458511b9264b16103906abe7b685e5ebdc83ed8f1222ac000000b63e2ae66ed0cb78cfc0000007bbda45d555caaf571924925e))))) (pickBlockF k 40 (pickBlockF k 33 (pickBlockF k 30 (pickBlockF k 28 0x99f5ad83d2dc235f6c0a16472bd72be8012d0cb7f8a868d56812b81256875a0955af49e6c550000003ded5e800000096e08d8046b3d03916e4c78f4059a4300000054931d326bad4450c572605ab3673619d976e31699656e5c4689681117544b933667f00000000000024aa8fa0000000ca5261fe4d0c9816fd7556770000001f32df332f8dc89fc76697c3e896cdc04fe8fe86016644ff3fe224df3199ac4000000987d373c011c2b5bad6a38567a3b23b3eef1ddc4906b01e9640000000000001c694b30e1b7d (pickBlockF k 29 0x2de2363c36dacd21d1ba9ab6c000000087e5fac0046e90a94478113080000014c606b12e2614efdbb800000267daecf8db57d2ac3280000003cd2885f23675c189387071a0000001485a478299b84f049521470a926d5723aed3e3b2e4fb5450ac0000006c563d3ced59dc516acfc5a547fe2b0b34515c5224c868db774b41b3c5e61173e271800000045c927a60093535f8f67af473000000341ca324568d80000004102b84c9d1f4000000b1896c1b9629a23e4ae67d6d6b595681c6f39d64cdd1ba946a5a0d78 0x9ed92b00000013328e92a9c7281c9220af848944bcf6cded7860412dc5a75ac000000e3248c81a64329040900000005bc46000000019f51e8000001a01d7999783280000014108b7aa63450000002f649b53b84c5000c720000005208d0f5b00f89dc37fcd8637be371c23f56bf2e5f8a42383287e0df6fa76ab35d681852d35e66ed5589b519a6c35b00000006581545d34892b4c6899b1b90f94dc690d8a71c046068deb3ae135c014e2acd14b6c6c113eca4d5b402f6c95bcb5b98ae29e94958ea0f8f0fec835)) (pickBlockF k 31 0x29c138e500512f0a4eccc41679cc63f62055897e86cd56b9270ab9bf41489b8dc0aec000000b1b8b14e455cd0b368b37a964000000114317c4172f8b18237177ab02a795e06c711a909371a64e2d65819e9ab98c0d1636c5a414661cd1a2ef34c5ab65708fd531ce12df82c50e80000003444bf3d0ed52a782e188338c0000002e26910732af8f3b46f9756b840f15b800000017227ca0373d41181540000015753730dd1b127a319178b11a7af463668a37c2e315ca016a88f967aaabebd96935c00098aa000000 (pickBlockF k 32 0x2a0138b13eda20cbad133296d30723423b51cab0fafcf7b37b280abe6040932b798bf363d6798854769555fc000000f1505486433c3b0a9a9c2e03e53827cbe6db830335c16d78f833985e6786c1483e5fad606a00000003401395c3890c000000748b478501bc12f64fd90e6cb4d0a6400000005691c153a8f527315b65a2b92356946dd3adefc325cca523fa57a970c29488f80468cfb7c12f21161d15cf02f6c7d7d6132c4e05f267dace119b7d63b62c0c0cdde8e88d9919347c4eda240d2df15174fd459b51 0x85d9ad0735601ee004e9dc3734f55be1a051828c1cee436a568bca2bd5bb196ad76dc217a3429f52a3b04dc24ddcf888fc62a4a11bcb7f9eb41a4709f81646330b210709ba7bf8f927312300000066b4d097ea8f73e4c797bfa3e0000002c564de000000998c9a1660da9d7904b03813e1871b5adccda4000000d9b47bbf673900000031ef2a6e28d77b300129bd495d9158fcf8da47bbae3082cd1e000000012d57000000000000011e1cee00000030f91a288a9f6e606f8bd916d8b3dad6afa91d2a18b17d438c))) (pickBlockF k 36 (pickBlockF k 34 0x51c63d00000000000003fdb542c5927cc0b20073450479347e00000028ce5b11da46f4a3b613289a80a7e1515862d8f09b7d8db92f69545596766fb12e12fccbebf80000033dccff56ba5b2d25a3a9f45514b149f71e3508039b08958df1e8c51d225c809d0abe36355880000000000005b642e8b36910000001994065ab909b615c0d02334f8b21b65a3a63c5d5558af494a805f87c40452300000027a54a92c4380a4362b93c44f231e4c9346b47b0263d15af194abf6b55b8a7cc74eb7d7ed1f84e4b00d8ad76 (pickBlockF k 35 0x55ae59dda7ae0f7b17e4cd9ba9fa8dc215daf8cc3b54cf881a000000299eac511f9240ea1369f4f140f2428d3cb06d70653e62525b1b126f93f497e3fb6b439301900000012505656b4122de18988cef6aedc5475ac4c3ee096d913468fb4ed93c0ca63d0000000a11268bf5377363dc714225307fd8f4a3ec6fc63abed5ae4d5c5c02932aa4710bc9a2a0d1b985c4c92c1a45c899aa307c53d2b26fd58b18c4a62b232409f1d158da42456ad205ae0000001c6d4cc0000006fbeb2d9f6194e2c8f8ce746d 0x3d6bf8000000783486590260000000082c1fb3da2dd925270b79da82f1720260e068f2f85e66b13e3d751ea027d1b2b9354b216b900000007fd8fecfc85469e2b70000000b788ec119b71d2aab99d5f1a505d2a66e9b452e99be514b5bc8974ae067a665d7436bb2cd9ab7968f76c34a7e349b65db5f806faf0f8083436ddb28000001a900dab3b13a9fa73da75e8d1cc7b040000004b1e2ac03c91139d04800000097ec2623b09525bf6fe76c94457a33b800000262b2ac8323680000003e480d45e4af8000000)) (pickBlockF k 38 (pickBlockF k 37 0x58c1a3ab9f1a3102ace0000008091a7be1b59e84e2dc7da26b89c1b0b11a516aa56fa4ecc6510febf0000002f260bc88fc52cbb5af44f4d840000000000000bfab7553c9f26664e99adb6f728d2b37b6d9a94b8aac5c864000000000000000000030e35d4cca2c5a511994438e50cf94400000059824fcd328b06cf671d3303a86bc99c5314cd50985550a91ac86b1a56eb0fa0000000e01ad09580d6a2369c334c5879d9adc9cc15c2aeaff722b78c07d3e64871f1e5f4a517945b0000003056d7229f2cd9b5d7d 0xc88eb20b3d5ad3e5afc0000007812bfd03c0d584b6fcfd34668f5d3296929ce0ff2b8aa79339bf012c78318c06331c45fa5786512a0000000000000a21d704cde3eaa585b4b8fb04a92477a1363dbefba01dab7000000005fe9a801761545224f98af23879bcb35bf49f198c288d3605db74db7800000019bd000000004d61a5da1a9a20eeafca58a5bd26c222421a01dd46f439194a0b15b74a452307b34a8ee316c4880a34918d594a82a12fd4712286298a571a000000020fb63512f3d0000000fb36cb5da933) (pickBlockF k 39 0x259cace00000098122a945b601c924c563756336dec010c51e25cbf0c4f11360000004b644d800000120fb4a8e6a3d50612098492881c1c72ac3caae70ad15ef6ae667c47da76db59a6ce31dad8e4bcb97e7e19330545195f746e501fc552f45a54b7ad2a90b08e0000000882b82e951f736e8af03c56a7bd9b5b484d9b3ad6f60f134ba6d1324e571c976b6ac8dda5f00000016f08dcccf2cd8938654af9ac02a9148ff12b40c7e72b9102ad4f05f113f4cd2a9a4d4c023d0000001ba24fa48593f 0x596836885f634b78ce6a91454a335b029f41557a848b889b40b7e4b680000035150ab933d715ef92e06791c13bd46b5b597c0c3f46270a110abf6c1356b584cd9b2a6885158104c6f6da53481eb800000025530b9511b5683983eb55c17490b26616b5622f5d3ed2935a91132b8c3386dccd017865299981807ab2d16d0000004048d2c1fe8f8dc2c662df6b853dc1b59882de4e8371242cb1aba419554fae4f7ea6b70274610d160150f06b169c64b5749a4d669ca9938d20000000000000000003403af8dbab60)))) (pickBlockF k 47 (pickBlockF k 43 (pickBlockF k 41 0xc249c025b963345b2fa624a779cdabde5a80d50d6ad6bc25700000000000002bfacfe38f15c564d20d19d595ca23190bb2438182bf5aa0d9c000000f8da5369b2b500000007ef8f18e8c536c98b23f355af0174cad1557e7ba8aa68eedf2fa1ad419215435763922532321d88cca85c6f7bb2b5580099f586268a9e27411d0329770d9a7966c120ec71a1381a80000010a28d082e94396cab30fc649619b06b2533702b489d00000016860fb06647017ca3e1638196e27088000000ac9b3c049d5a150b6cef5d472 (pickBlockF k 42 0x5968b7ca08df80000014edd6b69e2bf5d3493d3346b9169967000000144d5c19882d77c247a4175a1cbd891180d0ba8edc70c800bf41dc9f89956d8f12674a50a4600000032158a6a7925c81141a4b6e1d2045718807e7a9ace3b00000032d28e7a5a4698181bf00000022c58d90f657c120ec644a81d4543ae43a437478102d6b22db2ed78f5a5a27209aabe9ab71f87d96df6efb486e462c5216d1f39a69139ac6b2c563292d26311d36c11232354d133f69badf161768b6f1d807dbe35800000176d6de4d8d73 0x31251a81ee9d9e537183c137d0000001ad457ec5090538fd703d093225060d6c1d719ada236933d390000000a666b85d657867f52642bc590ff724b39127e0000005de8995d13ae189267a6a71aae796dc3226b1c00000095eda2289718a19bcf707114472c4b600000022374daf10a347fe1b6a9631a92bc2d80000007a32c5000000306d68a0fb570511e3380000033ffad0f7ea4b067d351d85164000000c8eb48a3b33f8e94dfd17246e82e82b7d622d3003a032946e139fb7098d8bf5ff6150dea4be000000)) (pickBlockF k 45 (pickBlockF k 44 0x512c12ea225522a0ac794403e5a09b2800000097306af7b35f14c6b8e1168f74ffcef6f6c53c468b862bb9f1c068b4000000a3b2334e7d59511d2c800000061153207200d02758a80d8d6c0dd5a5d32719af87af8000000a9b5b33ced15e485d00a1db54545cb91ab8d5ac97ad0b7ea428d812ec04f5c2b5b4ce000000b76632a34c9c214bad660e567559a2be4e0dc11490885dc0354ae6b8d5e41f5e8c71cd91b555a88b20000000be46d60a74579525c60000001443ae213f05f39f93c01aed2264e2f8a85b57 0x326ad9dae28b63d0244024eb85c3849c000000bb7824c591b264248ed35f6fc06556f423ab2a26695e949acc000000356d3e05a91c171b4d8d16035ae72321eb21363f58dc7f93539b7238000000000000091c356335c3ebefa91b1e34e87ad254553cafcfd29732e4af45f205d8ffab79ca35a153f46e0000006ae921b7b25907d928c38de7e00000034591f150b46f72f4761582b816e6d3400000080b035000000597f5d02978ae0000008084323e305523d74bec69d8c1dc6b7dbda4da1ce0e8d2fa70) (pickBlockF k 46 0x263ea8fb5acb496e6c5034727422da4105f35630a9a4a46f52c4ab8244d0c0000013aac7ab93db026861155e36de78296483e6be660f19a6658c394c154d35a3b07000f58626c13e3264783a35253761aed38b200000034e4462878092ba4cf601d144c63a2d3ca8d68000000d77568392b3d103b1bd182add3391340000003139595f1b4761ba46e8c4c3eb07c51c0000013aaa5d4359abbe3692e543288e7b37e8eba3802351c2dd3ace4859471dc51d800000090b276248d7d9755382a46d40000000f7b37f 0x16b9aa9cc31e000000000000000000068b61f072d0fa22ba4fa76db1d78894eac046eb48e7ad4c42eb36adb6da368658a8659b402a000000012e6a8394b5c99f5b91a4d5f40218c8ee897e000000617b5cb45b8b560fd68621e3c1839168bdc2ed878c723f3c22ca755ca2466ac09027d3f922cc4385f17646d868047c4e202ec1105b800000083f854bb823390520561766ac769b48169eb416f09bc00000069dd793b1a4624fd5bd9156fe000000b97b3be2e11be2b52e8193d7d0000000e379e8000001449b6c))) (pickBlockF k 50 (pickBlockF k 48 0x5ef92f39a0d6cf410ca00000000000017644d06732beb7267a96c8af2e65602c644be00000013e6c016f4d1c00000003e68d585c329647a0230cafa96e28098ae32a24b1566214a9338a4d0000006332df9ae28a667d376c854ab13a11c400000000000013e93e1c035f27ee702000000c408added11480000003fec7b7c6e3e1ab69c936668b9a5025510ab380268d6ded02b6c795583a0be5f4f155c7ccee0000004410c65c7eda1f748faa153760000005f4ed2c0000013bef820e392b800000000000170e24f (pickBlockF k 49 0xb0f11faff5598d4f6c6b12b4371edbc4b069c66f0ceae1d58209f82ebb0d5f8803ae135e1440000003ff0d7ec768c95a9b7d838a3b44b91872076e45c408c00000045e496c12269f2025800acc332686d145504a71f718c0000003ca0d0e41129c1b405c000000568e95b25a8ba5352446689a347eb1ac00000110534a00000000000000000009bd68dad362a9b18d591356ce86ad6800000053b6d5de766c797fd70988db31a355802de8f9552c7d21193041eb1a0000000debd675899b33e3696e50a90127315f 0x553c9f80000026d0900d955685daeb2831960133cce10b7a8c81e1b53e8e1140000017ae47dbb4e3687f31e05a40490fe23817202200000034aa2680000000000001e3da003b92fd1e0d6700000032df59d0c0adfa4194e00000041fb63228a2c8c93b61393c323f36978ef9518724b7e426eb59a90db0e190c949f67224ea35a234df10c08c7a9f9440000004a9ad2238a48b449c6c0286b79d78134cfaaee1bab6164ee3c69ad9ff3882dd56b957cb201ab18ce19eba4e53c047429d12628075c31de09ba12c7d)) (pickBlockF k 52 (pickBlockF k 51 0xd0ae3ee946a327750fb61ab7c510ebf188f60222b918ec2a80a1362853e4db0145af427d27e5c073d36255f621e4fd1d145836b92a51d99cc3758af64bb65d641aa38eb6025e46a03dc96a94f5aa3c091c8c014ae4c0a7333223000000007040ab33eb5ebd1dbe3e375f40000000000001b45a5800000019facc00000062163b5028d14000000bcb95c64d5b1dd3b5defa768ed298446475a4b922d79c54ad729125461942ebb4f1c10b18f92ce26391401ee7c898c3db4ad51a12507e422e6e0d14e116ce8bfe7a 0xa051b3e2ef5e0000000a3ea4b0789a3b1fcd119a207f58968caba8bf0a6719b3a84b8900a6651f62b43b6a319522aafc59540000003e1a92ab2c694bb5d7b7fc23e3ed32019d6adef43b6c148ab86676632038ac09df56f2991be8000000ddcafa24b85d7a1c1a4b7eddd8862f8d9185556052f97b8054c01686f7a970000000328299da5acf02e2845868e30000000061c69b25836c668a35c626df30b78e4f7b154358cae0000002b5b4a600000082912358ac9b800000015a47328041adcfc8d4a1d6ca2f997c) (pickBlockF k 53 0x7eb48f4d34726439af81929f56fd09e2a1e77b97e3b3f5899813eaef055854af112f899ba3185c48d0b8c5b0c6036dbbf9dd6f32f98e157a4acb3d2cbf1600000007d2b7881813996f15fe62e694000000ac39becb72dd000f4f920fc73b41ab8553cdc111f8dc334c540000004b7e9b690d48f319b6f954eb945f01174078c8000000144db628979f8ff26ae48594b79d9b7dfe5580179aca50a5638c4413896a232f0ccfcbe694ecdaeb8e234dc0000001549a7c66d1b2e7ba0de79e46e000000 0x29a919a3f92d82a3a4481941a9d5f5fe2d46f80a7c53c35531d932dc70f06e400000013a2b940cadf0b468feb56d650aa4a90000000bf068a49d4673946b305151c1a540aa1dcb727449bf246898f599068a85a5b9fa03e01621571348aa5f30447c55b5a6c1160fbd28882e94bab5d33c7eb59c4b8690e6835a4f342a9d5c9d87182fa7acb6672c0be3e8ed205e00cae3a03d00000029625adcebb0160026fa306351db0d570324fb9f9d655eca3d36f49f16ed4bb021b656dc022ce791c0000000000000)))))) (pickBlockF k 81 (pickBlockF k 67 (pickBlockF k 60 (pickBlockF k 57 (pickBlockF k 55 0x8f06b5cafb5caf44ae592c361817eb847d959400000014dc5508a02716929bc000000a9206c3d78a3283cdf8f9a4b800000000000002fd15d701ce4c89065000000259cdf15c368af86b5325e1ab3daa5b8000000731453602d3800000019e428859dd6bbaab3dc8449721df8c667ac601ee7399b3d9f542ace4aab87d8fcb40d5ae54cb496fa1cfb700000003c089a42aece422a570806f44168cd2e31146e950d7d242da9c7eb1a85e0af05be14426bfc464248cd85e498d2e8567dde36eafc95c000000301a7c (pickBlockF k 56 0x3006358b76d9a5cb04b3ec27cc001461f5f19400000024947d0000003b8d9d80000000000005ce9ba250b230b494be0000001cb63934d69599d6acf044269a76d3723b51df32f6e09bf5655d982ac0f09ae3162691972800000004b64510eef4cd560d678220b61bd893f39c8f80000002740a3550c1108f5ae07d12353eccb31d5b1d00000001933728ff8b34b7f5ecfe48e681dc62242dafaa9e52c62c8f912093b784e3819f45a800000103a37d0000000be49100466d90f627c7cd4c638756004fa2fd1d5374 0x285cb63574116b558f800e678bd713844631ea5534df2ee954000000069ad4df9a6c75adc6a847d3e5fae9c1345ad16bf06593fda40000002f04b01909243c355a7c2dfa000000009df5676388a2616f9ecf478e8000000ce0e32181f9eabeb4a0583a4bc2411deb20954f83af98e03660000002d692329db6de64aa6f9e3022b4bedf4f046cc00000000000013dc95a4daae0a58c5a14a43a0000000000000b6094416a33847ef195d0b6e0d8858aa7a64629b5a0837bcef9fc027cf733dbc9a59090a8e882ea5f)) (pickBlockF k 58 0x8e7813d32b5b17b7cff92d34a7e6d37617a9d84b428815a47200000030c60960d78b6a60d684ec13480000001adafc35e5639dea3c2abe11565a8c67f2272c2a1b8282c5d32d28f41b585d20163d051ad38fef6fa4bbe8096f1330992d719a26d5976b7e03dab9a8ca5b02168dcba124b0000004c9cdc8ab76f003a46075a1a58000000d39319336235629740379f23a25a8e0f0da6fb4e1b1227f9cd8c72a91afb6800000011cc5f2cfc6bfa7fd62225e2d1d829d8000000e5fb660000001bd899c9b1aff1faa43 (pickBlockF k 59 0x89b81a858b9e33a40aad2a15556d51be33559ea934e0ca0d636c42c32454a332d68f80000004e3c9a64945f00000000000003d6521a0ba06e0784e757b45bc086b81fc9162b796bf332c7b11b62c171f1c1d8608a93968a9cb2b5de395f40000000000000000000658551676ae000000098743e8d78d6c5504fb437a5ecbaab05c380ac90b2de6a79661fedb200000000000018f2055497c92914316cd5fae12b0025b1b9358000001c8a6c0f022497705aa80425957802be99807da3eab780000028c1ad4cd6570 0x7833800000001b626d03c562cd6db381b2959160af87932639fa5b786eade49a58d0a25a760000000000001c3a4b902f87db946340f72dc8237904000000a2cdbd800000107f8aa7d13561af2b3d8131c9e766d60eb8649f41a836cedc000000118882f57622f80000012e90aaca385d78e9b2000000246d2fcd9b4736344abd9c8532bab8d091e834a329aea0ba91d58711ba3e261000000000000164d6f69fdd65ccbe3784ad5c46e3476545d8c9a7927a3b4ddc7343059ce37d48d1b6bfe15f0b78cf774ea57))) (pickBlockF k 63 (pickBlockF k 61 0x44a8d5493e0f806767000000053b6d6c9632b80000003ecc32c6600d2f9a9000000003ba1b8600a5f0eaf6fce28a349996bf80dd9c890b6866d2a44728c12cb645989554a800000010b09a000000090b29ef2a56b242ca980000011768e164a94d77fc1236081f0b468ae50a353966b4725845700000007f935fa1489a597cd967934acdd2065c849a7c3461f25806e06f6257545d3e32a91f40000012aeb70225eb39f14516992b140000004dbe3e611ad52dbeb008f936db026b91e4d1f07604d0e3a25a (pickBlockF k 62 0x44f6bf33209151634a907a84da5aa361bd6a316e20a94ad08c84f4aa1ae8910a808e2fb897c000000268f9e93588cb87468cab06b7c8329232db6e8e7707c25eeb79dab1b6fd406a1c32707105330a419ea4c26fcec8b62c6349aa66de049f207a62b244d14f3e1fe4d2c90b246309c7ea04a38000000017e8bebb69465b6535e188db223f24a817e712852b5c9b6910000000299571b43ec602769f8cfa6b6000000000000000000342b0f8b2d45f64a4a223b49ff14d6f6000000c15138a5431c003b8fca2156f 0x7d6320a90da19c26d881534f408636ea6e9f87fd8d0eb1e8d0000004d269b6cec2697a9b6e5e5c0a21811bd33cce519c34b390412c4b89b6207248f3b36793402ec10f595619ce1557835566da98cd255400000067d37ed40136112e9addfa6b2b4e86c0000002e0409935869ebc1d80ae082a2efc17c14f4c6f8dc5a053d2fb73a4d0b788ae6e847d13a2bd189da3577e6d2f2336241fcaa0f2adac0f52688a4845a831ab0c8cda33adcf4aa9565000000371f9fdf0d8deb15134c87d1ae3335dade6aca09da44)) (pickBlockF k 65 (pickBlockF k 64 0x3b1c4663015a9c0c4d93e4d7d4570c03e1a918c84680bd5c640aa6b0e1f8964a706fabd5b6400000046ee195f0d4c42dc01584d6c6226a99c0000008c9b470000005d555a8e618d141116c29f73f00000035c36a893f17c52c52f8a7a510e116de62ba5fade5abe49f1995620c8e8aa545ed52a436a5122514a8aa5d736d3d1a2d62d5a7b604a88fa6232a63b0cdf1553804e072c37c8520b2a3e116d88904b4969640000005366ddb2136b0187d820000005bdadac9b56e58315700000004dbf18f1fa46ec93b6d 0x22ca2b3fac1565e1ad158938c5e5db981ee0973cb0fa299b63c2a7c03baf5f4000001000c7ab8b63880000013bf6db09614ccb82b016f11e980e8e02a0c7d4ba62ccf995f9f0d4b461f0347a56b183b44caeed71913ba6c53f41231411b400000190a9669b9e3668a71f0abad013bca3400000030429f74418e3189a7c0000000000001c5fad4b7247248aeb2c33e11000000133ed6a93422ed9f897e8de8c023c87d59e1a380000019602a88a4270105abf800000258bae0c72c6b954f3ddea8d53517ae14eed6f) (pickBlockF k 66 0x4e3f3dbced58e8ca6fa53e8555ede390000000000000152044841db780000000000014f248236d2398360d98e516f600000071f12e4a091f8ddcae38ee065d0adb89f66592cf449d7830344080a5c24515040ed18bb9d70cda5302fec591504490000000315ca9bc368ddfd16e0a588669281ab086f5f8cfa8b45f2b4a1214a2613c990eaf2fcb8b47c744abf2de291def52f8ddf15a78643692ad19220a8fa09827033adb606355ca4c6afae1925ccd292340f0dc82374dd63b36623204680000009aa288000000 0x9398a589ba511cd24d9527134adbc9a049c195efc8b773d458762a340000002ef3accaa7d799efc3e9bd8558b78476b0bb657171b1c9bb1f72984a98fb4600000001bbe1147a04cd9acb5c882432b9fcd920e2cef85ea6600000038e894a8c1cf67af47f0e02b3ca1f9f9d228f8581b4a6c21c624020917ea8ec9bac5ac856b7e908d834f36e17ae35a37002ac1480940000007e3d6329a8a200000032158de0000003572bed79edc15d86af715b6700000000000024982c871ac5e0190264670d1d7898c0000000)))) (pickBlockF k 74 (pickBlockF k 70 (pickBlockF k 68 0xa8573ddc4f1f8000000a16a640a4b3d4fc69f2e2f2c8a23a6a578e33a0769ced506d78c056339053f5e5be28000000967c7492ca300aaa150df72f86d786c4e8a31012d5dc013acf1383790000002ee899400000143d47c00000053f2dc7298b1800000051f5318000001e6531abdba4d1cfebfe5a61f304e8f49d984c79be32a6019cd1e10898f234700e5b38000002b8ad191a1476aa01be4c3e9196a38f636417c8f6a335f5759c4da9000a946c0e5a3123b515087ad0145214499d630069a1755f97198c025e (pickBlockF k 69 0xad28ae55ae4acd6a8bb88115f06c23700000000000014f256a00000058e80957012dc299845d290afcb645518a06da0000004469ab4c74da54658d9a59d7ec6652f0a120d6af68d60a74539fc1b816f093c1ec4aec87134bc1b404e445f0b410e93ea46000000020bad294706d64f137d96f62b9d8f63090b69600000000000008e2db1f0d4ad61e34b7da64641c4d15f746e104946444733d80000031b84c6a933481efab8000000154fafd4c9c6aaeaeb4224a9661f4b18000000aabebba79cd90fa28d987a95c 0xa095b866c2d1c00000076a92bbe9e3e9eb4151b10704bcbb7758dabe8000002e9dacf52d26b2c0e35c3381711930a91a8b4a93102a1b9e9b15f6b191f715c6e52beac9915eeef6ca24e46469ae3e9c5a990c494da677b6323cdaa20bb17cff18b441ed8c52c6358000000e9668e0000003f91bb98331c34d6afc688d6fc961b4b5fa970000001139c703e5a30000000000000095ed683445b9800000352b69d2fdc625f9f4000000024ff28b363c633400b92fc60d5fd68b0f9237cb7d6b39fbad9dc064ca87a065)) (pickBlockF k 72 (pickBlockF k 71 0x6e71392fe11f6830b1c000000b3bc92cb640517be4a991338ec8222c5a08571f1b8aefb6366d72c3293029bc78d468154d6a8552b80296920d118fe11486442963034880d1d858e0d9e9563571be16f9a0332f2fcfadd6bbbcebb53b6d4c000000eb5c6c3cb9bf186e5913fa4ec00000044a52200000008666e4f180464f19b20db2e3163baf0cbfa669f252fb344dbb2be04b9293479411b100000011e22a8000000d4663d24db5e3212496b26b6d671ab6a9e55aaa7baf5040a436ed52f3c4811e66cad82a8470 0x7aaeb480000001b628caa7b5347e62928875e533646afc697e0000003f5919a84e6ac00000031a63900000010c08ae89aa6b1f649b0000000f94489465160a5589a411d5c07cc8e03a214400000010701b5bc44aebdd035abaab792631b14b1256cd14630169ae16019cad116b9ac4d67cac0a60e5a5f94b12be00000048aeb4b07a9100000002d7247733cb74d8f15c14eae600000012af3d4b3899b4ffad40000000000000000001d718fc88b2370b15b10000000b7c489972c5fa7ba36887a5f0b01ac0194c6a) (pickBlockF k 73 0x69e2b139184a08cacf186ab539bb6b94ba65f31de487a6f57c6a71a5bd5759667f4d8708d6e30062a99091cceefcf25f2b6087fab05bdb1ad333ad13416801d7a3d34a856c329cee16e36cd04d2d0000002caa8df89ca6c8239aed6f85b18fbafaa3834b8d7db10a10a322d30c874b471c791a78f1a59aeb04715c968050a9bf00000002164fc414c5385f9b200000009774d8000000553c9380000008f76a94e6b7000000047fd19c0bf2f949413bb5db3b33ded960c26dd813582a4362db73d5a129b71ca58a3b 0x1f9dbeaa80df50c06cee0cb7060412781ee932ee08b6c0807e3d7a379cded3719ef1400000000b22a63d7591ef6ad7799b5069101a80000001178ca4cc38e2d18be000000354c8fd933f82000000168c51a29131cadfe720000004202dc28556f85894723f91bfa0ba0fc7bb08994246823ee3e912e94f1096f912e46db7fc3e28fb15f2264c8f32e80d3a535029f5bebd44d9a85b546f50a13fee15478348ed3b56840e41a48685b28ce8cae05b60478b3b819294e0816ac35e35700000065769920f94fb0bb04d))) (pickBlockF k 77 (pickBlockF k 75 0x4c94a60c38d16f2df047fda53426232c280194b168a620b372ab3eb280000023bc8e15a057c96fdaad90d1c1e1b6be9492702d3017a24a90e5384f903d26c0b16303334dc14108ca5a31365e5caa42badc15a347b0658250000002ac4d9564c68d20fb4611aca03ca0d380000000d68559cb91a41c4dad801718331c8c5e023e89cb9e5c3d4a0e24d7a75b1be2de11c33618cf06c6773ecdb5dccc1b24358ca6ae07c5d0a38b11359c00000009da5449a6b40f400947a806b31745b33beb59ca2d4deba8b0bc005e (pickBlockF k 76 0x69e0b33db119825268f54007d7c6daf80000005c58c8c082576bff3bc6252328e46d7190d6f786eb10e379c8000000c65b7f303f3f52859c19276aebc045500000062499ca2278e51fad6b139a34657a0f576d69f58b58072dca345dc092d508cec84470000000000000000000137985580073ba4571965bf6bf96e67a7196b434549f80000015ada5f00000002cd9e28b88f80d6a5452c631a82114c3266b43c6934c2ac32a88f1958862e0b91d8049b1319802d9d4586c092db7ec6653f3864492bf048e000000 0xb9173c36089c19a669027425e877e2b9f0edd00000000a44720000004e445f8b788e77c3154bfed2ac0bedf5f5b4be64194c49eeb38000001d522ac00000078109b48785b259a8d8e4dc7d193e34179ce30f96f05238a37202a4633104ac00000027425c912dc639a04cc16b8e161e355717eb916835e4d926a800000036703251bda0052248964e3660000004f92dbceee4680bf25f4726302e171fa90b8ae0000000000002f0054edf94db8fef807bd9bbaf88114ca66fa1f0c6c637db9000000348c0cb871244)) (pickBlockF k 79 (pickBlockF k 78 0xc3bcbf4a2b1ea62b28c7a725c28f6360f3d5827c94e786a135936ab8d29a8d53fece4fada65717ebd0ce011315a0cb6e1865cc349a14a359c93e2f8000000356dbf861ee380000015e9455d719a1b635580df2d10c1f34a7dbeb58dfc51de0448089ee7e9f25abbe1ad7d43d4cc000000aef6b843331c00000000000006a70a5d67b200667ac6d3c67f45674644500d0000000138d7c1c11aca2c75f29854fc954a7221a73b812697075e8d0e549646604363c36d1d05d2df8b6b68c40ab5a77f9c8000000d3c35d 0x6e22b53c3697d44209a600b4b3005aba4fc5f87e9ac4c2fa8c2d252ebc368fd1f20da00000000000020ba10dbd00aaa24c7b37aab7eb68d2f28f46839f8355c2c22483b1f5f926c6000000870daa8000000000000693874b63e3ecaeed9b1996a8c06a532e2a461e4916c0000008ed23b3f952f491495acbe6a36762349c3432d8a1180000000b1b8349692b550fe196122900581c67394ec43cecd0e1108f8ce025407be2913a359ec168f6b2d35eaade2b2517e259e524917945300000066c2d9df588ac25a045) (pickBlockF k 80 0x47c52e000000152c2cb6e9b676c563049408d60706862d724336ecbe07b3600f262fc0000000000005f395c33fa6c854e568ab0637d9b009dd19d182cf356585dbbe510d7d02a68f0dae8237a925e66d6316b72c8a5892389049baf6e9deb888b38712645df0138c3897c61c0bb622b56000000387809dd2126c688b7f4175312bb4590c035186f64575302b11c409918dcb0102e782c3cf384de75daf1b686f0dd6ec5763e8d1695affbafd90047258bab3800000321269759903f839a3f1124daf376b0128c244 0x94f41aa7069ca1076bae68233caf939b8a35ed5068d40000000000000000002c1bf00f80856b31ebf2f54d935bb8c6265264b644b244ee4d8f594ceb80b6d372d2d5f8ce31e1b69650a35b00000029689c8000000b1326700000067ba0fd5fe8e044b36d7dbeb3800000150b696278a379f42bdba4811666cce411b8246915bb66e89963136fa162c78cfc52793500d400000046a97c5931b7897c5931826e0000000000000588b5cc000000d7157d2851b59aa35bc1670f8f438350000003c0815b1306e168885d))))) (pickBlockF k 94 (pickBlockF k 87 (pickBlockF k 84 (pickBlockF k 82 0x2d418f51fa84d21bd395d54d7174e8e0287065c7eec636c319919a6cc5c7c8a2d263f98ccd9708e8d096813743000a96011b2c048c0000000b636c6580ed91efd8de22b27a0000001350d9b3dcce6a8346600000023c9a320884974d9b6c83962d55ed15c000000bc5a8c2678273eb69346d1476417a45263c2e0000000000000000000c2c5b68000000063b0492f95781c22b80000020430ccc0824334e6c03c368ef4946df67e25331a63f3e1b5bc000000c6597e7d2d38168c55a84e46a355476 (pickBlockF k 83 0x19cdaf45e490d7688aa126b69a64e3433021bb16d0c8b479540000000000000d0dafc000000559ab385a2116c9c8ad273037191a32aa01221d5e8fa6e8155bd6a285f8d9c0249ae20000006ae9259098986a51248139a548eda2f8000003072acca5994c10a91a5dbe1500000009dfc728394ab620415e73e4d2825c64093dad10ed60b53f8cc064c709cd635633e59323268b20228c360535c6065592f92d906167134a1220f10d98000001147c70d60d2a00dedd40000009dfe7a309ca151831c8cfa6e6eb8845 0x9acdbf80000000000009d9a4300000041224d23c1ac7558134a304aed4711965c66a933637e526eb93ef2df23fe68e0000000000004d19140000000d3c56a00000046bf15c000000e2e146a2b64630429c163f6a904b2622b2741000000031c0e8f69b65c7db3dd5ed17ddadafd4bcc600b59ae66621b4f5e8aeeea5724691b824fc1f490b6c6fd9d6ad4fc9b2a975dafb724b18ea472d26b8a072d511f60bf4f268db39abc3a60510f816b594a34a34f0aa24d918d5e86e4aca97cbff9b93ad11f689026688b26f)) (pickBlockF k 85 0xce709b01461135568d5a5cb437bdb3fb5851989554cd93395e784da280000006c7d01282472123abe217b5c2b7cce130137200000055ed1949eb09a4e9b4bc4082f8000000ef94a879747e9cdabb05f615cb038b691c13579d9ab858a1d947d6be7c1d70b1283acb3f1cb0fc8dab6624b3445a5e94c5b1a086c9162c8a313a40509d59cf478f27279649232b7cc17230000000842845c2b62daedad2d4f88d4000000387dae3c361750216da28a944d0e23025fad584e825179e9457bf631d5720d0b204d8af3a4d (pickBlockF k 86 0x2c5827b8b69b0c888cea3a580542eb3c7931f9e53d183a557ebf9cbf00000026e88fc00000039f83a0000001dfa68e434c76296124e1465b8fb44de000000cbb6b9462204f199ae4b8e1460000000ebd5da3f549a8244580d3529a37695ecfc4df91136c4d31c63c3758c0000000000000000000a11202ea2b0010b86d866dbb180315e7bf4fe0000007c61aa980215667d6fc46db647a10b620ba11ee784680000006671333dec4dad7b2d94da9443440b229da911801500ca8c5a4bc2324b8cd927ae4f800cb64 0xa1263e458b1808928bd332e722b81388223a0129046804d9356f36326868dbd74d8f91ff16e9cc63b243919324a2fb97006d2fc2365c6d5ea68524a00000000b02ad0f52306782689845810000002bbd1b75084d43c4565aae51a1fe45188e602abef2364455b21e760d58664cb9093553d1e3c31c4110239ce2688b6fcaf817a5d6154000001a3ac76810db5e3bc50800000055fd7d8b4eb3e20ed523bd8c0000000852d2f8b1e972da9ae0b52d6512af3b617b9dded38ca52c02e2a023e9b2edcd0594b4b1b370))) (pickBlockF k 90 (pickBlockF k 88 0x679233000000235548d9ed2630158229d1f5b834d6ba6d4d77554e2ebf351bc4abd0ca25e7233beb780765d823b8e1ae33470fadbf00000024e8ad2213b7e9672b79f231b19f30baaef4778fd527b7bcd8c0000013d5065000000620457709e2c8d9cd8a22e2b809dcd91f0d6ae4ae464000000086cdd138f6fc1cb241307026169f602215b0087024458cd22058b1eb170adea5a37e00000023c45f9f5b8b553dd7696c9b380000031982ca09b25c4870228000000000000fc356aa9c6b2969358cf192a848657b (pickBlockF k 89 0x29c138276f9e96e44da88d034cdc51c3ba29f5aaead1065a5cafc6322054d8c3758cb1a084700000063335a80000009f2d6656d42a881da26dc268190924f577a3d99e5141a786c7160c7c1c6c36a27a9b70324f990a96e2f3dbe983918177e6c2aa5d7b81d2380f76d5d1e2ad4980460353eb54a4491284eadef6b4803bfab28a669bc0000016604655130a30000002231cf43d0677838b3fe31d1f24d48f407538d0f363f582d1eb5a7b1889aa4f00000006df180fc76ac053b470000005ea6db15de4dd62687c 0x4d1c36cd2695c0000000000004085a7b0209cf25c6dc950c7220a4b3000000241f2ad80147251f633a2fe980508d000000003a422d39a40934e9ad40000000000002022d198106e475e85d40ca3d4f745924268d038dc7700000025659cb0998d83a1a4537be381ff758cd814cf3e4a7f4ec522465f5964e66af13d5718ba5ad000000194bacfa73b69c7bd2fc2ed16c00000000000042563e8000002be54885bc46266881edbdb17d891ae2aa7a7e7746b1beb715a7bf6dd330b8c70f528b6e091554b6a050a56f)) (pickBlockF k 92 (pickBlockF k 91 0x9575a820551bc0684680000006911aa5e815ad18eace000000476a2c9a231f40000006ce46415412f99689525334ac79747c25de4696fcdb09e26c6a3eb6f44cd2fc048d54e9e28400000048bca2143cd811488f920fc6f4e76b423c459a5b26dece3a5f683a400000000b496def0dd66a78d3e328298e4ec28944fb5e1589291641a00670288ebe37400000046dc99215e2cca25a6e61723b981f9c9075b009cea64bc5dbd22cc9c9eff08a6f097c1e3e2eb79fa2b25cace20ec688582be245f19afa74fad3026e 0x4beb5f448d8cc9c1d701895b60000002573ae0860d6a5e1eb5e298570b2d6e082fc61832d3f1c58dc85e9489040055053eb3b2975bc740ace9dfa7e0b6a3bc7ead9dc7caec0000000000004b35a08e510cebcb95e8fd5abbb3717c17eac61cd568a3ae2d539d5ad7a48ea0000008944aa00000035456ac8601560476b86204d9c000000d4fb70541a313c4811904b08ac0695fd5142a206a99a4642a8000000d669b83dec578da9af6b8946831a5390000000cf58f576f360000000489d5b56fd08e7e0c6b) (pickBlockF k 93 0x8c440bc396d256f48d06c7e8d4085a1818cd531c0cfed9837900000059e6095d968cce4936f00000053dfe2267dcee382054c2fabea1ad59f47e8ec24bd70bf153e249848d13569ad44a6e99b2bf2bfcdc268504a000000681cb21ab69ce29111ae86d64647d2e33c3a355538be000000c8003e844515e32b2d93e29435ed0be06484d9e1369b742c7c8d21322f0094cfe4afd36fc55b74cabd697630c4e700b4eb6dcb7d2240e118ead74d713d15600000021ee972e1c496bf3c8134682e6972df4df70f9881153 0x242db78e019e905d28e1c1d7e09609a086e5516cc49e0000002c70b368a64d6c3a90085887dc409b7aa9e94b0f2ad6b3b1726bcab402188ed732b19273143049ca6509c9bc0000008b5e7b5761afcd6d5ca81e6dc4aaa5eb1b92bdfb60d10666d27d9b676cc42ece395c006e6f607ba668ff9adb4b35a1eb06fa89f9442c1c239f455b51496910b7e8244d531c17d5a2f0c6da77ab6d00000055f59e814e28d844c734b1d3e8855238db48fc000000b63ca3a6c12000000002bbb70b346384ebc4d0b462fcc2e47b)))) (pickBlockF k 101 (pickBlockF k 97 (pickBlockF k 95 0x8b4cb5a3b6df11da4e6ba745a3cad2ad4f09c12346c71d7472a5ae3b4cfad4644e6c20108660b463b530b9dd4b18af82c036ccbdbf4d105f00ec26c34723351f2b829ad5f73a469650897c4ef22ce9c292f18d6cc0000002a013eb4a71980000016420354c013f87749fa48a8a49245811982340000000a588d24f135779a1a7a96254c000000810247000000593958d1b6d00954d7da0c3c500000013fd2e0000000af29c001ef9dc000000ca0a37d231b24fd2050d100c99093476505b396931bf2be04f245025 (pickBlockF k 96 0x5079b2168d5f6e5e4fd0b2c550000003fb20d0d4f26c00000067ab3a8000002a15ce756f3540000005e0e4d8e11476261a8eaba93f3ccb633226b140000003bb9b600000011da4ab29345640ee393e3695e6656df32747fc3f0b6c78314c1488e16162446c6836cf7e5c9fe78e0de6b753f1db31752df483a31abdf2640000000370d7207291800000084122c2f26152e1c25ef465824b123419b40d4d858e0031d802f1dc62b4a1f40000009d0924115939595518ef8e8c00000005895a7dff05b92c78fa0b995c 0x294e31f5b0c963724ba329b6e0b4d30d96ad200000000000056269f86d9b000000009d901a00000004e86fd0ca2440000000000000c034a8ef3c590c9db02430194dcb8b4efd459d2fe2c0eca09464aae129e8344728329d2b181c194e0c33c5700000019a19fc7892888a82340000004cfe9511da6fe624b769ba11abfbd5c14716ec19827c000000163054345526c6d0568417425e02f585e5f4fc009b562362b80a6455998824f37a865be5eb7c3a96000000000000009839c6000000203424a5bc477)) (pickBlockF k 99 (pickBlockF k 98 0xaef5be800000144bce765237c1f9e2aa89a0900000008f0c7e0000000012d3dd0e0896024707cfbc01ad514cf2668a00000071b9b612aa972cf55188f846f4ea23680000010e04a938815c6979ad1802d5681eadf9d2347319a32b7bcdaca584829de455797ebf117e96d7b74d400000014cd31a22c9ac00000150496402563017b84d9aba08f32aa4b0000002f325b12048cd62b26269681ad2d39c2cccae00000000000004c460dc0000007af45b35a92999a15fa7aa4c86f626b3cc23a5093e021104f88b5e7e 0x1969aa5f12dc0af528859ba647e352e62575957098e122367331253d8000002a2fb0047da70d0a9b3aa809f0b468de0000007025ae472914ae1349d27e27247e6b2cdbba308694887cb37c16dc2a9a9e5703e78e424d26e0236b428b759400000091eb7c7c35334cfb5faa8ab1892f95f593237a8931dc0000000000005baabe4bee90e6b36ee000000000000298cd99b65ad03889440b163a00000032edcfca9667a4ba52ae6d2de0000000cd136b58bebe34f05f9b706ca3dcb6a0000003eee918000000000000) (pickBlockF k 100 0xa526b44fa9163199af50ea28c00000013629c800000011e856cdc0a26752d74a6a8ed459d73b2052882f8d90ddc8b56b195fa9b73a80000033f18cf9c4563a42da7873e5f08130daecbb43be263ea8971b345b8c0e2893440513e1e705b32158c750f15c0000003f34d7f5b3691a3a845d16a412a16d6df286ccc00d8c7dbe29c4f51f4dd2b08000000c2b629bd74ddc000000b2d16c5bc1386b32e307bd6e0000000278abeaedb19ec456fd935a4057a2b5322b5b8c494ae1e4a6f89cd3e47ea95cef94c987504e 0x2a8f3d63d6da23d86fc31637d00000019f55fd1f2ce566324cbe6d33e4871c000000108385db541a5e3ed1da84d8ed43e846c3593544828ee7816a8e2e34bb68da7b3d56230bdaf4046d72512e3bacb45ba7b008b4fbb60a73ab7c1064da1b6ae0d6e96c184e3b19f4dee7096ed33ed736dd5ad00000000000008bb27ca95db215ab1c2b92d194edd67107db5bde75a16ebafb9003700d91b30000001a9c266fd5c7dd5fa2a94049f4e51ad400000094ceb380000033ad2c352416472111bafbe9f70714b49dfb45))) (pickBlockF k 104 (pickBlockF k 102 0x15891814289ae9ae4e0c14d6c2851b18a655f66d1ae1856c57b3f1b5ea3415035028881cb64be5eb5eb76dbc000000518364c134a1ddc0d2aae9af4500d74b72a3680000024c28fd40a35b88dc36b6c11c00000016b93480000004c8ada20ee0a93beb8213e9b71356530d3209a0000002199393c651954d068b370d7a00000001411c4439900e63c8a05393f6b76d554b1ad707281558b5b2d9cc5d25e46c1ae61447aca36593813400000112fe7a7d6234ab6ad1e3ee6e05088149f32b952111ea3c18ad1ff156 (pickBlockF k 103 0xc856b5c4cc977198aca757c5b2619b66928d2ea308ae5906887a313e09d09106f32891fac66b3012b28e11bc0000015f824388fc9462f8590e41ae4551e724c023b213b59d13d4aacd2c6d86912fd498dda2708e6004b554c7cb33e6aa324e624e339d6300000021d49f5be62c818d23537a817e5312009e6acf7594664679b869a00d74916d800000000000059f8d9eab12a8408d80384823c15c5b0a0ecee00000089c231e12d1e98104de0000002de0361b535ce1be2c88511658bd1b5c24d1551292880bf257 0x5dd03280000020f58b12ce25b0e5a3d1a581152cfae97866733ae422d42b9dec6eacf3c2a5cb76238410091d313900e1715081174006ea559cbbaceb32d8c000000162d16a67d8fe98f9363d652782c91589b1afa6f6243b7b62da11c590cdbce53e4a4355d832d354d69c5c6fe93646f0c6abd61ab1bd2ee6c10aed70b27027adc4952ee0495694044184d2a5439e2201b4d881546b19c2c60000001a9c2ab21c1549202be4c055ca81eacea930454afc2ebf1a5104f16bb13d4570000004f051573fe900bbf27e)) (pickBlockF k 106 (pickBlockF k 105 0x3f0a3068795e05480ca2c103d00c9b631395ade1cacf27e370c05eb4e2e00f408d0ba688956a139b721655c33a46ab167d6f9632b29d8ca01d7128972657ac355a18000000eaf0ac0f134300000061f8555710ce40000001859b64f531f2a8a918bdba7b00000067115bf2d38e17f3972008432521692c068b0108837c0000004386d1d15c3198c717d6585ae0f86dda0e68e4ac3b8e0000002c5ed62270686be0166a051b7de7c92ae1b8f196a03722febed2d75f80000008d824ec1bac53d1b5802034fa2be25a 0xbf1caa26f56030466f80ec488184d220630d816864f9179c7652c4a18a635a814f4a60d6954b2b84655d4df6b4d0aa4f127c4a0dba44151c6a656f800000062252b2cb498ef442fc3dce7b10fcb90ccc5126658d8fc9133c76eb51e8f5d23558fb29345a154138bc3719dfe751882e8630000005d515c98c38e51ebb567e6ab795ea11648c4c58482339399af8fb318c2164f800000056d62a800000200e6c10c7d7cd341b31cab5d80f60fb5ac8247bdabf2d4ba322a0ace299b6b786db19ab69c0a1447f22bc70) (pickBlockF k 107 0x6196b453be990000000bdbc6aceb4b6af00955dd1ae2010a65127d2b57315b449c48a000000025a2c36ece32bbaaf8feb5765e06b3c8cd19e9938ac48657741762994fad54d278e97a2570b1ae360d48df8fc9d18000000b2c2b51ec80f63496eb279a517d88122ebb5d9a7624920946093982fb1c4911011ce40d525c476a3d011b5e9e134fa81de7f91052c6590dd9f0e0caee316ebaf5b326eb1c11a68ca63306512d63814220618d38b096803604983e0e7f1fad82f000000009172b84cffa212d0ae85bc377 0x5d0e3e01ef1c80000007aca6398cd3780000021dc2d93e3164513027566d635d868ccb6b87d5edf3b80000019414dedcb07d23989a6125a00b788fd1034557f05b04d671edb852d73d707c8adb3dcd6edeca6a08b9aa25dc8202a2a455f9f0d6ce82ea6e8bf4a21d795945096d884c0654c003744504d11e2af54ea4600000002ee919192908a89ac6bb0273d80000025158ed188833d5fa2d881cd8443f8d3a6647858c127c0f15c8000000521164a0943ed0e11e17400944bca6c00d80a521613c5336df29482c))))))) (pickBlockF k 162 (pickBlockF k 135 (pickBlockF k 121 (pickBlockF k 114 (pickBlockF k 111 (pickBlockF k 109 0xad13f00000027e06c957507db3c83e542a510000000d3c3679c6926be2a9a921508a5f2c7d702c3000000027d0aed61e34700fb46091b5a8f984e545dc580000001372d51201cf7829b70ad6412e3f48ef2808fc00000079bc32e2055b9955ad0ad115a41c1230b5c8ef2712c8dce1722f4a2b80ac9145e06caf86d631e82b50d92df235505c9f296600000046e04f27c949a153b7c69e1b7c3588ee3f58ac677b67988daee1de5f0000000000000817da5e4015ba4758dac24c8cab5eb3b36a5b0b466be39a682 (pickBlockF k 110 0xbd86b7c5d295905a4d40000005e5ebd0b5cd1db756a42494718b4eb280000017ea8eef022417872b7d932df49fe0ac79326f69522daa1edd9ad028a8801648672b43c755d400000060756f0000006400df9d358e0a25a7e3f80b62e851f6090248f86c6b8eb9ad11a19c00000019a9a48335eb80000001e046e40000002c0e2b80000026664b8808b48922ab5ce571c197f49800000058d9b8b4f0d451d22a8b432702e4e29bc56d9400000064fc680000005970da8000000000000c12b4043588fec73494cec67b 0x1259b40000001d5202b94757027f82a21455a27d0ae60000006fd1a88fa01509168c1800680822131d5be9f00000015bec50654a2c800000164c8b75e285414091a3a501100000004c09726dc0a2b67759c0000000000004eddbf168cd6c9e24fc3c1a4b0000000ccf59d1e2ce6f09b71553cae8000001a6bafad0ad753846b10f1159ca69acea3ea3b923233e444dd8000000e9ad713af9a3be1ad2c000000298d661cd24736cad70da96fc607c6c7c6d1b800000000000027412471ba2a593eda6b714e16bb672)) (pickBlockF k 112 0x5ec23ea022d26eea8d0372c5b6b8a2fb719601450cf484b24fb97b398996db013eaf63f3c7dd16ac000000007a86c8165b7c4aa5b810531bc000000fc325e0000002f2f5d84abd1cb4f58081ab3c24d89bcd116fa595455a564be4d0b5a400000029fc589e4d2ba2355fa0704943455700000003eb1184862910a87b7e6c61220f409700000006533556bfdaa00000000000011afb72c635b72f2ed7d6e48b0adaa4f447c93a3b51dadeeaea5e09458ddab11acb1ceadd8aaf2336e8cfebe28fad5e993ace000000 (pickBlockF k 113 0x73492a4c9cdf9e3e6a8f024561c6db0666ed94b4668e00000004fabfe0925714434fed55560ae933bad911c20814c6409c6c8d5e3ece6ad013834e0fadc5b0eb2b800000019346fcff3d8c00000000000021ca0fa319b78a7b9b6e1461b4425acc8fee80bd793e0000000000000ead37035f6b3a0ba93c00000050a567092933000000105d8ded2ed71aadc2ac5d15f4653adeb32b8070d2c0560e1b64bf0fb319b473a3e333ab15982df6f93e4c53a7d4a2b99b5c14b16de4e8d6386d5222524df5517adcbe8b44 0x137c1f255768a7d6c5752c497971ea3abc58b43fcb6c89a41ab1871e80000001cb677a76c9b00000009566c87100256d60368000002ab70aed8227c5b9dac184d6010f4acb17945f0f601ac68c5184082a8e69264c801bfccc11aa8ce4d019903ecac6c147ea8dd76d6d719b074242ca18c389adb6168a32158084f8ab00000031b84de4e9564150cae162d5bc0000008603637751b91c835e80000013e294fc3893e3cf4968000000e2fc6aa59432a5b51f0000000000000bb45aa1dced98e6e28a50a233))) (pickBlockF k 117 (pickBlockF k 115 0x69ff5c8000000239574875d2a2acc0d5d324cd20fb799459b0a816d531d0adf77c88c0000001023202cfc6de5210658ff9b3ab5c0b659a8dc52c26971edb01d355e47af0ab83b17c16123533949c163069e6e5c7200000045e494df8dcee00000096febf4187181dabb01a8c38c49f9b7150099400000139157d05fab7bc86db07956ce000000080cbe80000004fe2a85bc47bce8eb4605a1119fcad4a0a045d29129af7c0916e7ae8000000276da8558315e8b3af7940244c354af41ccdfac6b68a6b5153 (pickBlockF k 116 0x3b0436a1d79c28ec2fcce2e804d7ebf6928dac0000006c9d661c2cba59815965bf4c20000003296465da696503b4f66b525f21b4be69ff9ed13dcece1fb7dc7cc329ca2ddd2e608a000000a46b3d8000000dd26c8624b7e0f84b65decda88694cc10ed7d2dddb639371b400000165718c2754b0898762b36e8a62fa132943caa0598dab4aa2f80000005311aa5a08d7267d6e7395d7d004c1a8ce12329f246ace73479c3ebe5ea64d0000000f2834b00000023b491df010f8f55b6800000000000034980cb3e4c63 0x318718135f8ee0000001665be6b4ed5010c466a21d724aca3d3618d9abc42bef0227240d4129d695be1764d79b747dab06359dd457107c0685ee67a2ca49a25a08d6afbae0255e8a47dab1ea10d703304d972fd743945aea3ab5a0fe48ed39107dafd9a2e6680949a846812ab64053d21800000000000113846f104e3454dedf1f1e68af0da6376164042a897a7c98b585ea7ecf92368000001dfa69f0123430000003c26d773826bb85eb5c00000026e15e82fb6ab4a6b66000000000000269e496000000)) (pickBlockF k 119 (pickBlockF k 118 0xcc18b205271e8000000516b8c4e3f3fbf56d1cb796cae3a26ac569b40000000000000c54c6c8f062dbbe2116a938e0414c5bc90d1b46304dea4ed0074f14e59e1a1a0ba13d5f6d1857ce8abe9d2a916c0d52ee6dabc0d636b52b4029d1cdbd4ace00000021a63f3fde4d6aa56da3e547c00000004075f5e044b784d85478902254f15f2eaa488677b5fca089a8034d5105d267927e8c9fdec6bb66d1e4bdae0f8ab674755b2a4b69726fe9003d9954b6ddaa800000000000105226c51d7c02c931c0cc809b33eb58 0x9a35b6a1d6a30000000436b7c00000015ac551ff86ba00000000000049d51b1f78494807b77ca6537bcec59800000159645596fdb08000002cfc467844c6d5daebb828b9dd4b18c40000005edd3fe806159d6b28a051c7c29241e8e316109368fb78ab546439a9c7160d71fb318b7727c000000181c8d1f5b8d5225e88c1bab406ea56a0784ba60796e329a2acd3c90ee1c48ebd936c7919b0cfe15b73ec6ae000000313846609317f556cf7278865cac6b450409d08298d720fb4b0000000a8e99a4044883bc124) (pickBlockF k 120 0x32ab388ae90c000000c36d658345ae1b0e990c010ae00000000000033f2d54000000ab346f000000000000150b6aa9a3d7299249a342f60271faf92aa97c2c5a2b519a0f54706de000000760db64f935cd4d906b81335c344d3243cc9c09b18fce08a61a6cc1a80000020e26f60000001259b4e2445f055c4b85ca3702c5826ae9d1cabea8c0c080568fd62de7f48d6808d18f0db67686dae22399cd9c08aa66d3646e14a4972e5840000000000002d26b983600d72158ae8fc94c64c41a00000028ec8fc5a4d7e 0x7294131c58df89d1ad661338c997ab46afa90c8694fd94ca6396de4413ab1b22d38d20000009bb1ae3f3515d35826d7ed835d00eb82329161d8591000000059dab916929f62b6ce69022485cc23251e5202969b0082d272c40ab1b4f09f82492e00b9b5352093364ba9526f36e46edb51a0791ac9cc51dae629860db660000000c3899e54dd0d3aa07db5292b93a05596336898594788a9b3826899f267d48d6cb1647e69ad8000000c406c800000030722c1d2cd2c0000018fbe8041740bb4b4db134c118000000)))) (pickBlockF k 128 (pickBlockF k 124 (pickBlockF k 122 0x1775fa53b04c5bc36c0f1ebc1b40991a6b24a30e3532c4a30bc2ce024e603eaabb7d03ccb23f56dc43acb140000005faa39a180dbccfdcef75512587b138169e99a8780cb090c701f64b352da5f0000001332c77495a3b09875c2602ae0ba745b0000001d5e55af2f2697856817add2a4590dd1c068f19d5015375236eac2df2c9c8b65a2865b870139b6914c0000001ee15d03182a00000016b4500e2e47daa54aa4c4209045e4fac2e2544ccc329b184d667daccb12678037231803cd5574e8e6301b7d (pickBlockF k 123 0x1d7a39003cdf45530a8246e77c28d374102d6a3f54bf18635a00000063335ba0d56cf622d77b026b5314e94d49baf44bdb634ee1390f831c80000011ff1465b9036d980919de28fa6ce3686c562ce0bed701356f897127c0000003dd39ea7d28fb7046709c50beb22a5fa1b5d157a1b545141b008a5e2a237af404b47a9e35bb3020df9c0906922313490dd3e322a9f0e9b6fd3493430000001bd892d7fb4a74a48652de121a8e65b0cae6c03cf3529848b6420ed8d941ad6aa7d716f6432eb135ae53d6c9543045 0x16b91b844514cdd449f6229343f1c9a5fcf6289628f519fd7d00000037529c54b12b6a96676d3fa33a22cdbd6b4b009ac1569a49a59fc89f800000199b38c480492b72b9df0544f88b586ec3be374212910b3e918000000848a460986e38c26d00777a54468c9a28a85902ae6ec139d8c92ae3038b85f2d7fae07f945b593235cc3b1f6665aef848365b5b2be8fb35be8e84d8990a6e6e04aa6150df000000114f47e647d33051cd520086d7a0195b19a62cab9cd92f6107ada3946491d46194a9119b48d081dc6a)) (pickBlockF k 126 (pickBlockF k 125 0xc6c12300000033ed915169c66c27db09af11c6f442e4f7b5723feeb5c01cdc2514298f37c7748cda43dad2305808c9522b65b8722d88d919f04568b71fd7560763e91655f4f832f8e4da607c6e38b22b1f18b8f013cf24da7b9a5bb60df98e58ce40538000000025891e18d149ec07b45000000296259f5522f8000000a76eb1e7db1f71c06fc49db7c0415ab680f59400000088a8355695bf4a1e1553fa4fd27301700000037e8d76f2d6e3718458650529e0e49ae2e3ad46bc47d7e8db317b99ca83c8f882e853 0x7850b606239e825a6be5a4a63adfd384291612ef36d4e4223f26041a3c3694c48d0babfb06471709b6afb1b516b6d879db7684a1b2e42a054ffd8d1227360a306b916f09ece061185bc277c8023f69295ac00000000000032e63522355c8457496cc6348c499beb1c519abb52764c337651ed1b29625bc0000001689446a709bd1675f8aad8fa0000002789bf8a931ead7e8d000000048adb4b052916ee64f84a2254708a361aba5fae7aacaf6498c1b54be58e718f38b0ca45fb7c20e131de199ec5ae8aaf29834) (pickBlockF k 127 0x59d2be8ee28dea87d0541a56aaf5cb839f2d827ccaf378667232bcb242e317e0b66b424695200000028fa91dc744c44d9b509dd53f40531a044d068ab7468ab5d31829c5fa38248cf71b60cd32b8000000284e4d74723670000003e1adac00000032992e791837556ad997b28e5498a6c67bc9d09f45f23fe02ace527dc67eb4b092111bfcb19169c5a3a5a2aa73aa3b18d06a5e8c6d000000448c0d54c16caa5894b936d3a029d17c0000009b648093c9b633764d14b14d6b152342d312da6655d017c26a92f03f 0x42c09a48c55c19156fa124c70bb8231a9a8da9f9aac6f0237e394432c7fd17ea28b1194ca5f5ab89a000000000000000000026c6293538d0c0000015ad85d526f3d1fe4d3de6dcf6817b6e1eddb6c83ed0e5a0d1b46703d0000005922d56b7768920c37a11d22f9c35594b7848f1f045a7fe2b067b919b08f2f964e4630684be99a0d22c9cad6f1f154afddaec6c158278d6a8eab5675869b200044d000000083c06512af41000000306e488000000a7dda565591f0416ae6aab48c00000063de5541b6acad07024))) (pickBlockF k 131 (pickBlockF k 129 0x2e9c22be1b5ae0808aa6a7b6f9cfe390961168d9cd1c0000005c04bb3dd99ec9918b07c1b7c99b11dca30111e653000000005736be06eada51d24a86073564e0c3ebfd65109422d8a7c67bb1353e4cfb1de2b66ecd2fa7d554d2fb6331567c94de2a1e738c2c1a0a075a21718a75438441fe51a5166dcc3d3688000000d36119ca92df1dce2b8396d7e0000002edcde5a158b592e045b619a7375013471b0ce5e945fa1e6c523911e28ff7000000004d7c2a1d2e158ac24c4ba137da9e89a28871f939f918cd134b (pickBlockF k 130 0xa76cb70efad98e2c6f82e99445b5cbe38bcd5970a8cd6ee26552c4a782911680000000000007df52a00000015174e735c3456688ad578a1580cc09ae49367335eb8af331b14108ae624a5b0000004f4a55182bac186ab4bcaf93f931f1c24260ca989e8cab5cafbc3699cd4f2a84dab70bc31b196f92308358faf600350ba49200000030f2aced8ad7a60342f80000023114775bc9467dbe338ace9c0f24afa4d9d6a5899b3800000272e6c8baeb500ad23f029f16a588b005a4b4baf102eaa169bdb196ab2abc66 0x6bd24051fe232f1b68f57b266c56525205519e4ef6b93f4b6770eb469d8495625c24f56b96bd6753ea501196a87288298d79ad7cbe46955c0ff28aef1246e4626bf3d5b58e312d1959ac60cdba2de03e9c1e7dacf4f4c7c786d3580000009736cd5adc6649c119936a9ca8d9489227e77000000029d1fc2c68ab986c8e000000181c4d154f4b902fb47c6ae46665c1511da8fcbb6b43b3f1319a50950f2648a7acc634174af8c509f000000199787d27889a5470518000001ab3470000000694854d55369e860146)) (pickBlockF k 133 (pickBlockF k 132 0x7246c66ac715507c468ec2c6a10d1c600d04d01a8b00ee897266d63680000010f48f1848237573eb2a76c59300d0c8dc7e770000000000002ad74bef3d57d37a81399388d65604f806bc76afea3b5872d2248aace82e92b3946b4e0e498ead72b7319c6f0000001ad517d4836cc7c9c78b44dbe15b41f67e9af4200a6c7e69a5a3e00f48686b8c68b4f6cd8a600000008664fd0b7a8e8311360dcb5b4e1a2cc04db743336b3c7ea96e88b0ca00000020ea40346b5c80bbaed04146c151e3320beddc3748f5332e7b 0x3dd3f6a36a32e1c256c65c6ed4adbe000000136b900025c6f44a6c653d25100000003f3b477f9d263cde59000000154b96e0000000000002cbe0ca17da57679022cfc69c0f2b4baba747ea76eb7e66ed1e7c98fc55fb700341ba1ba71f1f1b4bf85f356c7aeb43ced19ebb46fac00a8ccf912580000011bed10954b723574ab29f415000000108f97cd246b6a97e99ac564c64ff4545c073b277a0d6f61ace00000071f12222ede2086fafce3e57a59ec120a6691414f49f459d7acac54600000013328f10c5565) (pickBlockF k 134 0x21b6b885c89c162569768fb4500000016241389786f93dfa737616c6064d1caded28c1b4d7c3f75b58d795bd13569e3ec81503b6b516928edd556e45b15681e711d9324174000000b0e144306c1adb67581dd406a39a68029f6bb2326d55a826db7f3b7ebbbabb000000176d8ded3c5761a39ac6a805932970a82f02657b8e3c2600d891a68fb5bcb4bb5282b3cca632e0106800000034422faefcd2e6df0aa187e8e979cb2509c58a5cb50c8a85814b41b7912f58c000000000000cffa3051a7632ba4ad565c34a 0x190a4016f11fe4466fd5add63561ec10c90dc2ef66c6000000b49e3459035a944368a8f15635a75b666df1f027d6c01a785400000000000021ca2fc000000b0f02adc98940db4ae7710e8c3b1b40095cd50de36b44c0b7c69e12a16f0d5f2d46cea38463731eb43ced16f1ebad27d40349a7923c7fcd2ce0048a951567671d2bbef55eb21926957b56b8f5d29ab4adc73dc8fca5a37cc05dafcda11a24aa8e216fb70184dbf3b2f1965bd8de00000069d92e11fd1451d3cf473145763e5284d8e929a1b04ab7827c))))) (pickBlockF k 148 (pickBlockF k 141 (pickBlockF k 138 (pickBlockF k 136 0x8293380000000eee6e80000004359ad8c6091b4696ca2afc7c6d0933285d1c106826ce04b8c7f9e355834512760470bf546077fd2210d39fda604d8b2012637b233800000013b048e27b44612dbb01ba5f06558ce755154bf32b3e1c6da35b76d8af1c6f84a63ec83ed8250faec20b4720b46332dc95ded040b89a0a4499f6b913a15c4bd9b186ada7f954f3be558df4000000545d80000000161114267dcff8d5b8c148ac54cfb5e8e516ca0000002556b589871c1f8dae4de1e72ad342cc83edfb13b8fc000000 (pickBlockF k 137 0x5dc6b8071c96d49d68b482d67c0411b847ad627276aa0000008ed5b6620455c000001a4a467000000226adac000001a4a35f64e82a5fe4d7322e48d5fb244c7462fc04f5a8cd008a0000003abe29c2de9b35c34a9a7ed60136a465ca319a70a6c0162e79911b3db6f09f947d4b63cf35048563b016e8e1347ce4d06464d292b5b73c5933f48c8ee8b6f0000000e322303f1494933c72bd242a0000001edb4de58eb6340a9a5842c1f74aa2fc3af57e000000204092f2e56be1a6b6f9c04ae4c5cd6a6e16a08b3376 0x7752bd1ebe4d0000000f9c4584ebdbe09691fa41f2e4d7f8355898b3e1f8565f588b6b04b45a7f42a2f0f59d9546fb927c8c907cad08692306b46b4d6927cad31b41901a0000000082fc69872ab89aca9f903c268d4c3542de126d800dbe0f924cbf1b76be78be4afb5a8e12496d5a5625968b137112015e86ed9a52547455363c769f0deb7185bf35492fd3eccb29926b7cf590ad63797ebc824091608e6fb26335a0000004fc8e317be4e80000008d7c393eb7198c016b67980749374a3445cd680000006e857c)) (pickBlockF k 139 0x17ae498000000929c68609491451009296f6c1a5a37e1e21b500000028ec2cc2a1e7f3631be45a71ab4f569a3e5b6fa0742ed27d9e8b466df31b16400000014fa550c848f60000000000002a599f954f6d382a27d6a553c326adbc000000ed9a374e3c1a46304eed5069e4755719deb3c39c4dd85326e198823542aa30148c1774f72ce90eb4500000026bedc8d21d030cde773f6ebd1c58117286288000000ccc5b0683f5a0bb86fc9b0680552d39000000273f0f86f9680168b4648b3180ca16cc3e5b63 (pickBlockF k 140 0x41e2b44d6d5a00000009f2d7269a6320000001d3eb193db2573906b13f6d5c00212d6010967ab04ab58e71ae9db26915056f0000000000001efd4c71c5145c4ae293a24df32a36bb9f8827c5c23380000030f0afd03c673a9301acfd24d9d6c6d8e05b6100000000000023ec6ca00000099f739a9da51000000105bc5004eeb5c766d9013e6ac574488c574a329629bdca0af0e9925c00000003604d40000003f5a4b00000024f1a32cfc6bb95657c8b4e2993c4dcc2fa6fa5bc2570000005dded1400000012d35d 0x40f15da0b528823da3e000000151215a7c98e32cfb7e0538be57111551e2cfe000000c602bf25f9202e510ce3dbb611e0da594289bde0ecee39485cb57ec65b221945518e03e127c0c56be80000009b54b4834d70c52b4140235bf52f088624b6cb0f8be0041230b060a80d6854ca8da2a7bb1ea1a749868c366c63a38000000353f6d6a3836331b9b1218159c9d08a648585e83993969629b6bc40be00000053591a869ad8f4916acbe92561a89aa0000000fef8e1addb4f47d92f97b89b23726c172935a))) (pickBlockF k 144 (pickBlockF k 142 0x53d2bbed69f123d6ac0000003868b23b2ed2c866ad415ca7dd362be97c8dbf1804a41e6845d00caecc62d6188309a000000d5f8ad80000011da4f76c7b4a0000000000001f6fac71b81340c56b8d782d84000000a43e803e8d2e347cd823846d5676366554da3c83e0fad446daf6da63553eb1bf2ad9290e0b82831540000001d5e1f87a04fd20fb720c213635f011333f8ccf0217e6739b68e0d9e5c2e2a2b75c608739bc62eb1f5d358b48ed473542d1dbca0d099272c34b5944388caa609ad0cd9726c07b570 (pickBlockF k 143 0x72451adcbf1d27144fa1d628e053d33a2c0d993366fcc7a9440000005caa952aea4f882fc7aa50eb4e4248fc50906830702585d82788e41d505d24e27427e449d473d1b58544b8ff6a206c093ebeb0cc196cec06aefad6537422a9070988237d15526854afe8228a635c32076e004b16da88eb3a9a8d2271a04a000000068cb21aba0540000016a846f6a074000000000000000b257d0000002de292e37eae1475c6087b1be6928d4f0fc8b22a3e770085b35ed6592ed34aa1d786421989a88ad1eaee04c4000000 0x1c1b3c21665164e6276eab56b36ddc6bf28df400000170e45712e52aacb49be17649f2731374ba73f181f1b9ae28ae21568a000000668edf5e044a62949751f6637e695155a158f0000000923237aca60d47ad8c1021b67d3ce3e98605f07069145ee17e7810b90000002b620dabf547f0000005f1c136df5ade731246d2aa2d55ae5bf5c669f086567cc37453bcb5f6e2d8fa0000002b29bb27909f07772aa0000006406b0348ad51691ce4a3834f04fdaa30b69b0bb9088acd83ea8bd464a5e1142a92bd90a946)) (pickBlockF k 146 (pickBlockF k 145 0x19ceb5da0ea304e804814eb64d251a380000018274d551bb6c3f1eb5b5fed9cef5ae2efd36d44fe330000001d2808b3d137d6eba334522e399048e09a34551d81b2abb0d1d0b251d34b4783bbb4433ef230c1cade624c6c00000030211ca0814d710392538449b921649c00000186ab6f00000068ea51000000151845b12d4c60000002cbfd102993712c453e2b0295e8de70007b5716bfd1b34f19ce3122884bda3323cebe0000000c2709a91a26f03beb3b488db27aaaca8cc84f9f25318854e398f62f930d244 0xaf8abb3e06155ad48d0187e82000000144cdf4f516b0b5d4705869b35de75a8cef6de74b35560a5a2e4435f8d6748ce2e27c21612402956000000016e995b85da2d09d09520cc4f8922e7243d2290d488d6ee06b53f208c5e67400000001e5f4e4000000cb511be2db592d648a8000000aa01ab52f21307ef518f4635400000041ccdc97016cb599c65c8f53e82f961259ad14c61b77c8549b617a0947880ca0000000ab9b71692d7e57dcf60000004de92e67535c1e766961ada7dbc24a600000000000019b8d72) (pickBlockF k 147 0x22744634a915f53e488aa7b728f042793a4da15e86d4d1637ca33e3820ba4fedc26f59d6d76294a2f800000013b4cce78c5586b1a5800000113dce505f05d44ff3da6f49989b14fc265e804244aa47e5a030dd294d33567786eb526f0115e176fad2b94c6a709fe383188bd48e40f207c81e128c1561552108c156023b4b9a3f00000000000000000008cbdb458dd19d928d0115ad784aa5ad2a499c82036f90af06552c5269bb916d9a26951a42460d10ba018d162fc08e04e8457a64ebbdfc56283514f86aeb72 0x2db5b820bb18cf492aa0000009b1e3389349b15fe8b153a16cad362cb4bcdc14476ca35e363337ec02e64e02cfc47ee2fe7b232abc1b341555cc2f8765024ab062db1bf5f947d4af587b541e20338da2db400007e53a0253b1e38000000316f6c980bb650c1ab7216b1b1e0e480c9395b69c523c7ae96f0d568f9e7d7cafeb3bd16a5b06034fb4ef0340e0caacd691c1ca27190acd6069512ac1c44d81202f8bc025f8cbac0173c174000001935c6ac621b860dc9d14d626ad29b45a776b190ccda86bc6a6000000)))) (pickBlockF k 155 (pickBlockF k 151 (pickBlockF k 149 0x933da44a9ba2a8442b940a3635ec232dc3808c42a268126b798c86b3ab7b1616256aacbc36c75c63b483edc511c6c0b80e7eb87091c10093ceccacb3cd2460000003d60dc4615ac9188823554dafcb780969930caeb446d8cba40065c9989814c6516a8c2a54a7000000019faf5aba374ade4ab6486df6578ce903035434462d800000170102b8cca66d1d5a2ad05194e5b8fb9c0b6c5d66b3c7fd5acbe69180000009f42bd0000002d8f24e0000002046b569fd1ac3b66c12d95632d25aeb62b1463106f84ff459 (pickBlockF k 150 0x627eb298ae94cc664c8b263470665362c9918e4daaf2af1b674286c6e31d1c54706ceb8312532553193c455916bce695a57a4dc2b916cd5b0f1c8e9517b8c000000287f5c2e8d4c164e56f3f04a183aada9dd46ec000000c8963818fcd5120bafb77ce704175a9c28f162c9c8d6b3b1360be5b404c11f40000009f295c24ee3ebe1b16d4156dc4c096200000029624deffb6a9318d7e0000000000001e17ae133ed6b00000000000025668c074b34300000041ad5c1c1b6b1a58a5d6ab5c62f2f5c80000012bdc66 0x48aa403c3617d5decfcf86a36800539625adf04ab4f4624d7f12d4c696f0dfca368e8c5e1365204a63b0b1e14b12c60000009169bc30cf1b4000000bc1e8c2378ae0706954b504c00000005bf9b002c91f26f06f255fd6d0e5926800000032e8d40000002d19b9cb7edb4c0c0dabbf05d8bc817c96b58267dac62084743f923d811a57218b6e3693b654cb238147ae3093e0fa00000044a422413760544948c8a1c708f5d1ad01a90cfe48a91fca61b70b3b800000254d6922cf034c3cab19e4c5cb5c669642e367)) (pickBlockF k 153 (pickBlockF k 152 0x8be1a24c041f4b5b0caa5057a324ac059f88dc2162fc77957d1ca6b416935ca3aacf0eb1944a4a11ddeab9e16178c9713c6610582b0fc68f9f8dac4299c6e69e2bd00519c0d96ad0b662430635b83f1adbcd2fb1805b8345edd3351d75f68c36b98c067b2c5921ca08dbaaa58da7f945f7bd9ae8000003180acc6942742199b30000002c644af9694764a8ab5dbdb19d257ce50a81549a46b580000000000019603610482be0e36d8c0000000000000dd23dc4cc954fe48e416d67acdc233000000071f2f973c36c 0x5df017c5b95a2e716ca6bc57161701299531fa2708fae5857d252022800000152c2d33db57766b8229a225f0425adc50a25f00000065aa550f2426d6a84632c19ba35384ac64facb90037c0000004b3f9ec2352acc1b24400000047eb18e3f92da5bc27323a9be81765509fe8acbb6b67b1ba37800000013bac6b85266bbd2b249848d0f44248d152721542b8e04da3554f2560dcc74132dc63a651a8df26c289f966147a2a05d79dc73f6d8000000af0422af465b347e08aa7c67769512bbedf17f1a24cf1a4b74) (pickBlockF k 154 0x5cc1b20e0d2085a70baa5892754a23ec24d1f513f48890f34a7446b2827cdf92340df310a442d1abfdaa0d8da786e7919046a526b4859d6017802aa38de7f52c62dcbcf5a00000019ba85dd2d1b922d51f17b74e6a58a571479aa2e02da6edf8b0fd5b4b697d3e4a9a91ab5b4de101a7c94a22abca84f7382ae07d2b4265ce2a81df5acbe34884f1014241ab800000022356faf6ad6e984b400a651f7215ace312b7497dda2a6011425a02688153437dedbe4ccb1cb5b46a733ed6f147c220cd35f8529910000000 0x17a514f3678c84c236e96cab507b817a7c98e754434e96feb996f0dbad5068f0a2370c39ab296f09b40000012e216c65d62f1f93a019414774d556b00000007ec1b0372d0000000000000040bed75a2aae40000009dea3a4f7cd8144b8dc0000008dd2be0000001dd1ae485308c0fc2b880000007326e2954a4a77533fab0ea3b0322fb47fc8c32441f20bad456250aaf5684d5251a44e271a27868f8cd136619a52ab250e300000008eea70290a32a72edc905acfed2a25bb64dad31951d67cc6e7648a36))) (pickBlockF k 158 (pickBlockF k 156 0x103bcee0000001c6db10dd29b94188f8dc6a6c9ff63008129450216975fd47ebd0e2a47fcd7ec17b0011146999f6bfd3dcd5e52f8e818d035954eb511291f54bf04a000000786da9a963199283cf047ba3400000000000003838f545993e71d1ad61aadb71cc6e003e56a85d933be371581d78d165f5681b9f403bcf16000000078a4640000006a7e55174eafe4c7c8a9f25afb3b9191150b1ae2e36f82341a0a3e511cb94ac9fb13500000021804d800000181947c1ff639e2c2e30000000000000 (pickBlockF k 157 0xd2e5b899f559e90d8dfa2d5828c441beb33a00000000ecbb797ec92b000000267d6d48f0845156b38000000000000103845b48acab18ee909aff06e6e194e71f01213028d562d8c87f10644599aa6b771bdc54adf20fb7314ddb526881172158ced8705d7cb5b8554ad1e2518ab8835805df9b927bedde0014d4f805650408b222f0da66fe50194ca53d5fa2bcd0a95a87d28c15588c5c053248eb1875cb8d0e8aa7e0716bf5e2b6307b98cd42725f6697380000000000001087b688432b5ae99156fe7b0cb25855 0x88a2de20a1343dcad25bc4630000001ab71c9f5b4afa1536b7faab400000026196d94c9d65c4ad265e2b162022acadd734474d5b869ff9fc30f705603b7411d232bcd84922a18e01b948c90aeb549ba9f0000000248c7026a8235922d500000002e3e704359a9e6101959156e60a7c6b98cda59654d540b14a897a04524623817cb15c8e28c0fc6966cdd2b2db724e73f805e19347eca1da88000002d5dae2a4b16c03d5ab3b5c0901efaca0000003a5c136054d12cb58c088d57c8590be56c45bc866aed0bb456)) (pickBlockF k 160 (pickBlockF k 159 0xb709b50a66d9d3b706a00000073493b17a31f6d760db90017c03d8bf56f316e0706c750a36c47dab5800000000000077c5684aca3901ed5fa425acf87458ca39cae00000023fe8de3a535d2fdda411f00be078afc5a35738cd8ba1b81161f0d8cf95596417c13ece6d1dcff22ac0000000fe644018d165db3496000000c05d2e80000011f08ae4d6b5437ad4019f51c800000145b8358b15b61349180c53af4299a3f88df394b31631cfb06b69926c825e29cf995cd47d6cebdba6b955e3f1b6ad9de76ad7ad3c80 0x103b4080000016786da5d496564389b26bf1559f3ad18a3d70d2d0b9483f1ff4350cb597b6c25fdaa33031b28af8f1a2d970b77e3b63299c071bcef829d6856d51dd1b69d9edb4bea5893ba776b3a4f4d23410d14d6d1444e3f3bc29759dd862880000004e3f39828b5c80000005088157eceb9081297625a8c10b357213c519c40e4a31516ad1ebd657b6d1b95215e9d686fb55bb565e5c9b4b731d04f14776a435405392b00000001b9cf04859370aa52e91d11609d0afa2a817cc3beb7dc2b1934a908a38de7b) (pickBlockF k 161 0x8df12b521a93f59a8fa9c1d7276cda796f41395f61189f1c70c9c03e00000019d1288fc5854c9ae3d3138d9000000062b1442de237cc42970373718c3c8655101190000002f406cc53137c4ee1bec7c11c1a714df8b85677125ae30cd19292d8ca1e4a638d241b00000024e6696299b452c0c1ed01a1359108c0720e77d02dbe607add96cc48edd747e786d2ebcfad8b24326c00000076c11ade915c75a2468aafb45212e36ae3cd5430026c0000002d1ab7a568d40fad2f852c4727395ae10db5f4a3e8b424d681 0xd23e3841035bd011694bcbd7312443e8000000f264fe5bc45b7fdebf000000000000047f024c5e846582d1dacb246b0ec3482199bf4fa09e80000008b013538ea34437a11574eafb336b790000005dde91528b4fd9278448cdabc4e18d92a5d8bab8d86d0000003e951c1731484000000a875be40cad59b9a6c9a8ce7095f739920a51325a8faed9b4388dd2ebfb2d9938168600000000000061655964e627e7f2155000000000000079e4bd844c7b00000050409900000010b03702431ab32109c1acb6cd7d5d6b)))))) (pickBlockF k 189 (pickBlockF k 175 (pickBlockF k 168 (pickBlockF k 165 (pickBlockF k 163 0xb9463522f36057be4890475720fad22458be08f864ccd9957c891ab2e6e9169c7c4fc1e6c660000004cfa5a97feaca0000000000003b0ba3554f696cf0d62d3a1b3000000284d8e6000000bb822bcd4e1140000006adc704f96b5d7335800000015a5c8c83c5c621ac8c800000103c172783e328000002f066f82076825ede3118679c052c6ca00000003d032c16a5997d24aecc414b4ecc3e232615521bd00000000482d3e2468dbcae04f8000000bfc1ba0000001eecaf470b875183813c75b1a23136e18d408c (pickBlockF k 164 0x9548230f739de8b6aca0000008c4e3e9f2d2291e22b80000007ff022000000257a8d857196ccc1d223c48114ae8cea806570be20be1060535fa04c11d014cab5c91e9ff1daef97188bb07d6bfdb3555ed5a5b74eb297c64649cb68000001c062cb85886db27c32c52323897748cbe246425aa2c2db28ec0c80ca697b805845463eef9c80000001c1c54bdbdaa483f14e5534ba0000006ab02297ae4a922b26c39fa359829b751204fd9272aebc0d6b000000495c116fc74a8195b5162e13e038a15733d4f8a58a47 0x17f9be15bf5c2736ac392ea4c3abc13046e990a582e51c256a449dc1616f9ddc91f02755937142ac656c498de07b189084800b711aeb76d1deadad6f3b56f33ddb681411f580d2a7528926c0ca3803639c8cda6e80000000000000000002f086b58bac558346c04eaa95648d2d8c4e56783b9bf538b6294f20ba75a563bf89414af71f95dece400000071781ae0b95c05e7268bacd6f22ca2d8000002da368f20fb709c78ae3ba35c03286a817d855c1b93200000014f72f8e3e2543d780a037b5bc000000391c65)) (pickBlockF k 166 0x67953221d49c0dd46bb33623737b235e2e0d68c698e09802450000000000002bc58a800000026bdaa09b763000000163745f73da3be1284d940e4ae607e762b402a2edb1ac4f9b109a3b77cc35c72b4adcb2612c91ff36f4fa1331a371c800000151ea6c2aa236a1aa1743692f983b27cd362b8ae869f7226b0c6cbc765f7e3e00000018cb6e742a934773dac5e024d26e74d82bbb726e8c9a281c97e6476d8e6813f67633bdbdb5ade7f2c8f0db6f05389b0ce654df272cc4ec86560f1be532619cb78aee000000 (pickBlockF k 167 0x53abf800000024eaf00000007eadbeccd84ec3b96e15384542d04ba0000003371472688c73662237c20edaf1598ca67c27d00000000000020e64fcc96934044da40000002c090b92c7954353db380000026b76c378567600000000000030698c361e23bb9793322c0d793476b8e12467000000000000359991998436595a432cf30d9454704b00736c00000047ea9bd1da49ef03b8c27b92b81451a28add18000000365ab9bb46df2c006ce82eb591dbd2b44e0dc4000001a7fa510738229cbaa3000000103e46a 0xb4c2b80ffb1db5766977cbd63000000547114e78008b5b11630cad1fc6be16a59c4aca9667251c22be7c891d55369772c4504bcc2a675adccc014ab85f17c9cdabd00000025858ae688b4f30f89a3e6092631107f3a157d9f251bb1408ee4668d72b3470914f380a879ecdb48b7223234a5b63e49cc4cd6d7ac00000006b3d4653bb5ac826b184bae8039053361dedc92838e8000000c9423e2638d9ae5e4a850a267c626ba00000016fd8ae5a7a441f78be00000007354ad332c5b2b0230247b5f400000175396c))) (pickBlockF k 171 (pickBlockF k 169 0x3de3d4625632ac18cf72f4660aae403af76014f2af41a347a6a7091a0bf1ca1ac68f34934fd5f92dbd755d9fa604ae4c464088812a4039dc3e928839947d85549a214ce0099e49a00000049ca47563a0d687c8b4d40a8d03d41a8a8e951f5b8c98c1a7c5dadb25930150ff268ec8ab7e829237a9d31c2c9f6d1816a440000006716da33732caf3b34fb1d93294d35adf9a6de3cf561b83caa44e0d2da894ccaf18558fd631268c9c0000000e28b7e10d9b269ac116ed0b10731461b68e329f6158806f6da7b8164 (pickBlockF k 170 0xa1393388c6d1400000148234b4360be23c44dada369709f56bcbb6bb0000002a8791ca82044386832b02116ef49b18900a7e9ba33d1dcd59c00000103c27f22f6badebb19441b6e04aad7ea64ebdca2b141fb204a1ba47314249a439d1d0e3aad0b4035c6976384f6e510000000efd3550000000000001e466c005f9705ad34063355bcb128d09ac1460b092300000034df8a982a27005cdafddd71b554f2c74e7563b27229d88b5eefa8b0150ae7f02edbf36535a08e82a81a6a6f8d25b2e38a4ad5d90b816728c 0x654a2c0bdb5f61944e9388562000000000000082f68af7b373abda33cdd19cb3740ca3099246e75b60dd15c0d284c87d6c5f69e1acaedad8d2796e000000000000000000034b968e0a2e7b00000025e8d143268e074b255cb1db837d65f0b8f6f84baa6c91463000431a897bace38fb70adc63e1ff759e4ab9000000005830b255d45f23ae8b410b573ce41b0c2ed59c96951999337c352a3c2fc91940000001fd9649232b3beb71a714a8c2cb4b763d65b5029d16e237ae50b628c000000000000208109e05fc7c)) (pickBlockF k 173 (pickBlockF k 172 0xc669b33846590000001abf1570000004f9857a8146af254b549f13463c424d1f0d6df95f27b25edb58698962ed4acf73f9644d19b8000000165db1a00000024e8b5b51a5b10c08ce11ba4c040db3561f1c8774d0009134738449db8161b0000000000000903abe3b6690cee6ad674b37d6c563b683b6017414885c3d658086b449cc0fdf0d8be16494c39b922a7db1aa027118287368095db41bd51be23d8e120fb618b61a20aab162f896f8ce734f39fa3c0000001b124e47e7b4841742f99ded6c000000f86a3a 0xc93da401b91acd108cac9de7500000051ae154000000b1b93410fe28a54316aaea6fec61b5713f9b923e15bd05f8c179eb7d1335c63f4c998cd208b15b57a78103f587d5c04bc48b322c6475e52b4f0d5f63d74ae449345664eb83c091a476a8e800000000000029e59edc7c68d0bb4532f503ea2d79cae510cb4f7a7c45723861465b13e5cee21236078c9253a1359cfe48ee00000093fc22a96317e814acf7ec1540481388000002dceaf550217c2c5ab1dbbf19aaaab00000000bcbdc63c575a2ad76cda53360) (pickBlockF k 174 0x3a352d14b01f80000003af255ade62b80000034dc6ccf86a6a6f2ebe38f95ad3184a000000011193255891556bf2c8a3ed673fe022379ee0b5be6e40000007a7d3ec29699d11f8bc00000000000015e05b000000123ac7dabeeb956fedc1a548aa11967a25de40a9d6d8044c2c844b23b37af4653b65580000006f5253b97b3d88c61100000006533590000003efa9b20a48c6b318451e21b4426b60000000116986633691a9e4914cee66acb23d68d7109540e0daee0508a5ea272a2da345b84d884faafaee8a7f 0x6f6b3869ad7ee418cb332c7600000038095eaaa5696e893720bae3324708d70ba8b05d4c70542d33a1d7201f16aea21ea7cc135273bf49645b46cc6add6e48ac0a872c9beaeaafec3396e5ea81a80000000000003a557251f51bd2dadf24a468a343565832d331d5f1869cdafb6fad6b9e35bf00000013fd2f83cf252d5f62e8000000d11afe7fc04530ad2b55acd563558ae09fc54505e3053505f00c82cb4d037637b22da97e490d118dfa738657d6c3300000002a9ac8c24e821e71b89ba8d1e48aac6000000)))) (pickBlockF k 182 (pickBlockF k 178 (pickBlockF k 176 0x65042e9fb75caeb26911e0c5a00000029e55c90c069e463365000000072d1a90c08b73232345fed2fafe3180000000a3ea6f83e6b800000032ed6b8000000b542358276496e514ca1673802c75b78000000bd307a09dd6a00000019ded4f2ed46ac0846963a6403d3e9c272b8b486e3742b07391a1ad602cc07a5a6027bc5db0136a5f93b38c200000083e538a02292990e27863e07d3f8338323b1d99740a8b8b3704e892600000024e8aca000000c2b62fe7055cad07901844e7206c1ab0042d90d8e8e082e94f (pickBlockF k 177 0x5143390a5e4d1f8d6cf7788254300b736625732b151c1bac53ba11b24a312302a9ad0b26467b4ee3e59b9141f6f8c60000004999464245630aa1ace00000034463180000009582681fb92447c52364a41381b66bea6d68029d092d0295bc9856b804b472000000268e9b4dd469ecaa34b0000004efb60ab798a692f03305e6345d519ddef62cc48537479d43ac3bf1bc68068e000000717e3d4104914897ad7253a5a0000005bf5628000000a58a37353a348c269f9c5b48d3c02445edd3380000023accf0c9ec64 0x962d3e3c481296d72e17c8d801cd046a5a04d4fceaceb0016cc3cab7eb045b2ad7ade4df370820125aeda4d8f3b268241b5e3cb81a04c69114b129a1ba67bb9502216935e593b6f100d824000000594f1806c730549513696c8ae4ccb1be26604d9ba57b0238125d6a9f2e4caec518a66cf91378000001b858d54d2c70a46b3b80000019152f9010964b521ab3d93a02eaa4cc0550459f252bb48b1f8000000a25e760000001f86110d5b4fa000000271d262eb0914bd3acef3b3536c90b658131a80000010aea7c)) (pickBlockF k 180 (pickBlockF k 179 0x30052d8e371fdf774fc154d6692fd3fa0780d1a5fac059db5ad16cbe0b435f83598e1406942b2aa359cfd5d266cae529d57aa3063d33031b913fceeb7a57500000062979e2c7307b447b4705c1be4808998f2e6f8bfd36a59e1a5c9c35c4000001620054974ebee65f5f72df2892efd7c20a4a332e8550a686b986aa6f03d6b9b1871f956c8c8eac0378739bce0381972b1b009fd47209c1360000000a112d9aa2b542de925c9ca9c22dc6d0b2cb580000001912092a4e2a89dc345334a2f02145c26658dd013b80 0x89eabe8000002cc54e01c185479d8ab3ba8dfa4ae0893de570acf8be603e1f6f08afa624d77797eb8521690cef7ace5e945b98cdb193025fa0a4ce2dcf2648ff9b1de095c000000018a83641f1aa67c4db17976fef2fd723159a2c9e4db8bff46b997b73d26234000000357d49e49f17d03182abbf51b7192d18d399742ee09a40b2d61b9c4fc44bd6f70ee2aca685f2e60f10ee8b6e895638028b5a9e2428b349a5f0dd23b63335984938b00a7d6b00000028fa97e59c4d727e17e09f1a500000023114670de844) (pickBlockF k 181 0xd5b23804739c1f3928843357298babeb140d3ce5e2a8d8c8540258360933182942500d4ad745a8ab40000002b5b4c763b364d6d1a380000015528d12b0256000000064edc03968e46cbc7e47c231a26a9bc0000015bcb4300000046611719ea0e95f157a7fdd2a226b18c000000f7ad7c1e82bc4ea91ca0978bed3c37f20da2ac84b5bc00000198b48dc6d8aa131f608ca1acc6f62470bbd381e4c9ce2b6aed9b4a6c3b5530b702150000000faf96c03d8be0b099d65534ce52c17e115d2382e4134d122d840e94a 0x353eb32a9e97831a6fcdc7b56527422a3c559a6048da000000aa5e2f871c55c8298aeb4da6c9f07c641c45f8d93ad4ff3c800000006120d553ce6e832d45426c6390ce1238adaae062b95f936abe4fd35c80000000000002dfb4047ef1f4000000b4ec6d0d901a8ce16387f9269a553721b65464b3f9d8731d00d0758c535135652892aebd06a437d725627c021e91a25734fb51f17c5db40a84931f1e6daf40000003531aebad64fd05d066b995810abb398000000000000000000c40ab32e848edfa3ace6d4b56))) (pickBlockF k 185 (pickBlockF k 183 0x3b4eb858a51ea0cbcee29f95460352fa9eb1e15542b837183e0000001d2d1f4000000412b668d7da52a595d8000000d8237cb19b4017c8d75af20ca892454a34e460000001247d001cb26752d03eb8eedb1aba09ea25a468f62b9353850c57f8e454c34426a09a5518df0000000175c7eadaa36379a11400000115b36ca34c2258dcd58f5e8fa99b3647bf635c75c13400000079db7e00000020ba1bdc7c4bc5a4b7f0f08a1416b19840d6b147994f0000000f10da41c58a8000000403db6bf24daf267b14e4396c (pickBlockF k 184 0x303cb64ccad5c0000011f0865b52a30475b1d1ef66ce1c7357545dbe00dcdb5562ad03dcb480b39c603ab199fa64887f4164055a36b2a515062b4fd27315353ec1383aad226658c021568233bdb5e6c24dac6e4df1ab0657df5462a9e5fecfc6a6039b587e69b3b34516ca586fc00000006c2b7e3a0d7d0396fd7d3b7d4cb1ad53be590a016c804b26d6328b262041752016b823646bcb51a397271ae7d04a4893d8a0aa42fb9c4db284e6cd80bb5d00000040875900000011a8c7d7925b3c336df8cfa6ad78526e 0x476a3fdbbf1fb4076c942556023f9230000000216afe000000ac6a3048ad5b34102899bf826cbb89a289a4904cd06851eb6c2de339029d5f46b68f194a3720000002a485b15536ba99b37d8dd631be1b18cff28a6e0dc7cc81c3ebd2b5ac00000093f46f1e0da7de8da0352a8f0a6885c004c1a40f0dfafe06e581e835c9d9ba1c00d140000002d734fc949a7838a1518c68d8a94c7c4bcdac3ad64ccbe6d18000000b3049ba0ad1f41ec4bf16783db3d5402e16512f596fa30e35f1079ab44a11b2b624de34034b)) (pickBlockF k 187 (pickBlockF k 186 0x1218dfa66caf405747c000000000000037568c000000d6d1a1d97d5e00eab0158918cb559b5645c9584ee6fca85d6f12b52200000017f6ac9a47f8018712986b3180b06ae8b25a540be632bf1b5eace60e8ca0b4d5b99b2ac4cda8000000424d709addb98f739fead725e000000000000136d6303b48e08b6a6081e1b33f58912d0f4a97acd718c7527a1469981b046b1fad6f26d5ad53ee52a6324a8d24164255492989a958a68ae04d345403d5bb63015acd78afa162c621c6db72ee95e163e8d1315936 0x16ac99a6860e8af45720000000000001cf64fcaec4572aee2ac250590d89ae0ea0d6727c9b4526649641f8c752d2675cbdb8819e95304508a1fba6c48c62bb5785f94b149612946d7e69a3e8fd19afe76e4125b641636b3c58e4d1dd18fecf8354835e2b8000001e65718cd1363d1f8a224ad1e8dae0a8bc0d6f0000002050153403afc00000082063199bfa0279e47f1f095cccdda5d3f11811f74d94a39363632bebc8cd8ea4e318000000ac4ac664a4d0cda9afe4d8c5e44fcbf0244d2c000000000000) (pickBlockF k 188 0x10b204987787d7a7d38a2b963043f6e41575777eea360b7e0d262306b10d045542db7b4f04d96416d1363a62000000353853f2ed26a6f936d2101a720bad88ffb4dec80b5064d5b5bcacdd8b938cf5ea26e00000000000023bf6c0b1824b79d89b4ccb9cea3706afb7c6f686daf0e23a0648a4b413045570183236729f0aa1adebaeb60c5c12534a855cb128d2d35d719cda3f80000014708b78f7a55d0adb83d56134000001a20c7d0ad03eaf49196f40acf0b626c37cb412bf3a304148bb1ca45a 0xab5d37b7de592b41b00c93b5f055a3e8000000b168b681e36ecf8b405284a330d58be0000009cdab9a5e61540000011a537c0f243693c4d6f403ae438d86f0000000a12d5145a4f80000009e8abebdbd5c13366f838f87c5c6f3c000000237026c8e737e00000024fd15c00000000000096f63390525b89b90a889196ed1e2ba06e85b86e58c13e4d63bb5e3b0000000000001a681346a5ca238eb2025bfaed92ea667c362bcc3e98a67d6f75fb045bd649b2a58584b496a6d0747003a9b2e8625922dc0c95bcb53))))) (pickBlockF k 202 (pickBlockF k 195 (pickBlockF k 192 (pickBlockF k 190 0x57e6465deb181dd1ae794a47d97dd27eaecd1c8842f8f4cb6c00000014b0dcb2dc4c17c497c99c51acccb18925f4ac90407cbc39be98939c82f58a0000000a6a3c0433f1fb0264cc000000ae082aeae91d34fdae04afc7a9bcebf2a1e4d0541af940f13513e74033711c85f046b39127c27409b35851900c64aab2d163a2cdac95940d44e0ae18a548d303ab1af2eded53d9180000000000001331a28000000cea3660000001ab61f42e4af85a345f557da3bded5d8f248ae4ff45a841db3e3a158c000001482d6b (pickBlockF k 191 0x3ed133d3dd15d1f60bb2e5f8e0000003711a34f5909e5744783ae2c65c380bc000000e9d024ae0eb857495c8b3d6b50bcd8c720dbe612d1da60d6eda97944b298afd1d85108760b8c65a7c25573b921657e3a4ce00000006a04463bbc4d15146c903c255c5a537c99f1d89a86ec220b6678112b1ab69f974246f3abe8075ada40a861715f50aa0f4a7c0000000000000000000aa796f4679b00e575b9d1548c5c9c5bd09ab8b0b91557424e36f6d674b9a3b331099f30dd04a7d4586c40b2027cd98fa58cb6b8b54 0x74563be1b21b00f78d584685500000055af58f1e3ae897717d0858be5aae9fb2592d8c61c6100000069989e1b650ca7e1458365cbf55535a300c8c8900d6ac6bab2e4b0dc6389518f7eb6e00000040f099ee588f41b968cc2b81a92901120784df4b584544689a97241749674bcdb3b7d791dad17c8d8ee518d2a150352b8f39033f5d92962b20000006345addf369f503b4d78d095ccaf5b005f6d5c0000009d9a4fab04a33f7e1300000007a758a9e4c13168d58d3b7aeeed9a3b6246bee7fe9929d48a0581d67)) (pickBlockF k 193 0x6d61b038eaa318214f89dfb617dd1a52e16114000000000000c35631b1e55c00000010d1f82b4949a45a71a14b1acf01fb5546cdc600000000000010efc5325ed1fc1765f10c8ae4b1a95c00000056869727c94772f6b55ad88378000001b022a812d345c09947410359e0b68fa0000003d6537b01654845709cb65454000000353851ecde8d8000000000000413763753748c000000476a2c0ba959c5314bd2e5f8251f6b7c336d985fc0c81a6a5f7dbe2b80000002c3aed315d6569a5b42c4c5adeba0ab625478 (pickBlockF k 194 0x89c23fa328150372700e4c964bb4e2a80000003c9adc00000025e2bec7831ac4e8aec0000001088b24220dc33ad4d8d2e826560c9a1bee4d91da496aa9c53988f3bb368da6c0bf00fbb825bea9ac624c4ea06951c00000099eab3861091977e4e50e5b48bc71b8226a8fef0acf5ae168c4efe3b0c569980b78a83ca966a1f4a22456d9400000147667b64553f4cfb19c0000000000003ad2b59b2e5110b24f8aa7d7067002ae424d0cb3e8cd128855683032b7495e27bf2fda4a5638c4a3e2cbb5952706c0000000 0xc07e3817e0db70d56c71faa3b512832af705f0706d141c056b01f2c138be1762c826b54057d378d2b80000034ff8fc3ecc5703252fa70253325c6c47731345521a7e4b95bf1c54ab3bed8a7e6ab3c3f55c27ccae2516a54c1b9475bdb15c000000cfb37c279ab5d94c54c9d08fad5647cbd1cbe38a958d40b0a8d61065c7bcafc74edb1b392f8ca9255526ca8e84d5f5fe74cc9fed7c5db4b704925491daafc9dbe723751259e4c1100000005bc3629cfdb90b456031b36b9934570b9b123288e99865068a000000))) (pickBlockF k 198 (pickBlockF k 196 0x1b6c9a07b8171cfb6ec42186569502baa9e54c000000000000000000525f5a2522518b478559bbe3e80dcddee5e4883af0551af1afc0e119c000000d2eb7000000036de5f1f030a8e6823fbf8ac32b6ad9721246f470964557e36c83f1f4c494e75d7a46aed2be0154d129652c913813ed2d230aff55a8d008fd99a266b7ebc100000022f249727315775601f88db1c20a48da374c5e3e71a146f71e0000001944353caaa2d4e5959f53f6c68fdc6c30994652f91903c94dd5aca540079b28000000baccf35f5d63 (pickBlockF k 197 0x426bd4dbf1bc000001a889340000002c9914c00000088b23b4bc0b25decdac8a96f987e25552c6375d09594000001aab6772cf6b3aad4d116c36d2fef582008634dd549f80000010940655dfab965a8dbe2702fc20b04c8ffa2bc1209b235f684f1246d4e14228e3edf17fa4c4fcd4679ace3d33275c5e54ace8af580bf89473b5c9b19f7318f5d27ece041a5bbe114c694fd3fe56557793133941f6b774883b2a664bf02a1124d9ca584c2591c6014b2b41dcd58f4b9696696245b29e4000431a24e668f022c6c 0x7c35a3e3335fb369cf0aa047c49fa3e92ab5d905acee9ee95c0000002a595fa403b10b2d35f5d3ab9e65a4d07004ed97826f8ff89b3b619f800000133ec6fad2f460000002a879186a795e757a2ac0f19fd70625661e835bc6da5c2ed5ad5a34ae3fec7700000024081131266e2c93953000000446013ac738df6d193600000056591f5a00ac0000000922a2f6366d75b986aaaa9b533cc23c10ed5a167b24937403582d5a289571c8b494a6010c66d4303e064cd580000000000008615361276dc08bf4fa000000)) (pickBlockF k 200 (pickBlockF k 199 0x7c35a180000030958a0000000545dbf120b199d708e000000043a9be45e8d9ed632a6cc43629919ab4aa71a8000000194a6a542d35ad471e9f5849a000000b41ec61d2cd3ec048d13db027911b3bc4a4d26f5c8af4c9d6b66ddb53a2a0974942bc1963557fb537a3c59eef0c6df57da7d5ff9b25d652307b9078a58a4352c637935451a3eead055be786a06382efd5fb374aef03c2634459ae89cad994b14cf273343b03a2c66e2df969d4d96efe7f07e63b682b63451e0a89022448e2ab613629687b98ed88156a 0x8ffab3a7235f43dcac214e56703de3109fd1df0900ab877b7e63442bb4ba95dc7c4cc5a33631cb63f3488dfa3af8e000000077fc922cb51bd2477183e3e800000004cfb9ef5786e58b088c0e5ab5184f16661d2f9052679b7b4b70c579fdaf45006573617ab535c62a8d2ab78a928294448563f072c974000000255a7630953806211558108c34a1d657e192a41021351f64a6d4136c9f26380000000e896b46f7370a2cebb3d6ae308418e0a4d95d57d52a172718ce55af580b85c068ab0000000259a690968366) (pickBlockF k 201 0xb541b79bb8dc29386f8e2e17e621e344e455fc3266fd36858c077eb3c0c0dd83896e1140a384c22c000000025bfce50c6266c8023fd3e99c95534a60000008d213f000000208149e3695745749b41e4cdf51da486b3b17ecac52e05521760604ab6fad635b3c3695c09c1b8f6ccca5d6b64543ec5b0910e878c105ab6b9b4dab42a15d0cef2ad27312b00e5b7c728179e762dca3846b7409ae15d11aab608f8536c6c50aa3617271bdbcb8f8a0ec70053eb1b8e959e0a10da3cfc6412573c0c549952ee6d824cc7a 0x79da29800000061c0bea7c47a00000000000008deae16a1a8c000000616f1a9f5b8a6d6fc704806b9406f5a00d708a10b57d160b3b23919e194bac790047cb3ee3c40f08d4c91477ad1354a411a3ccca58ee5207aea7d70abdab2905457924e0b96bb67e0000001acb1ec3f0ae050a263786daebc679c93460aadf786589c1255b005b03f1484a9fb61636dbf288516a2510a992527d877e2dc83f16ec2c2885bc96469dd2224bc8fe66caec63cb5c00000019349814f58d00000007d411a6400dc80000006da45a)))) (pickBlockF k 209 (pickBlockF k 205 (pickBlockF k 203 0x114a30173d1a071b6c2d2223500000013a0df54bf6c400000008a5b220dc5528256e5252c7c3595234a605580000013e4a5b3158229864d787b98fca75e80ad2ca23e315fb45b4faeebd7147c1a55a325d0bec2f964b8650000002abe11c9729001399544bf2c6187ad92bfb08a51846477443ea442dfa9a06d84f117c27422fab36d7c41e46b078c8c34449b563d1a8bce5199f6f8a1ba436d5c8d248b26acdb4b6400000002a91686258d951be780f342253c9600d4f6baa8b87d9f253e80000019276a658eb67 (pickBlockF k 204 0x48d036e7c4df0000001a5198cad0646ae849f554f28eae0b5477e92ab1215c2ac98f830367a00000036335f92e9aec0000007bd8ae14a55972b0686a58c5338d422afa31f17742ca3c456b00000069ab1600dc8ceb2d16026611a1ca2d9f3da4de5ab024a52532cc9d1ccbd48e08910560dd03740c09fe92e0aa000000903cb2000000025a69aa9246d8fd62d405f59e67d2cc0000002e3db800000004332c8101a7094c09f0e655f463ab016ffc60a051b5d35559d88c8a071e4573e40230000000f80af14f2582 0x8ccdaa46ab1c6a788f8a384674c701ad1d99de8254e4693c780000001d2c9f6fa7686e88865ccbdb8cfdce032164ce668466000000334519ccefac686034b88309a43945c8000000000000922ab7b534da26658af229b7c631b412f12134cd08ec00000000000002ccdd2b0f4aa9f515c0000000eb51b58b2d18e59568517f3c000000332fae66f5d8c417537b65499234109e8101477341a98000000000000bcbb533a9eb900000035636aa000000417e3f521b18df8dcf6e60b660000005ad295438e0ae000000)) (pickBlockF k 207 (pickBlockF k 206 0x5e4c2ace7f1c207b2b93a615c20fca2382a5507ef9000000000a473f36056329e48d47092478fd5b7b3109beb4704af0245a1f662dc1dcdd964c6ce3ce47da52caa665edcaa9b8e19d697fc58e2c14a35bdf6fadf150d7db5cdb2147a2325b22fccd11560646443624dfa7e32f80000006aacae50281145b70a929d856000000653292cd118ae54487e78c0a3d46114c6ce6884dad7d00000049799dc0000000000004459b38042da85334d68ae08c4c5a303bf515587e4a8bf547ac7d51a13c4dbc000001336137 0xbd01ab2e784d24ac2c996dd7406853eeb181140000002cf37e000000187add1a78accfe3458c4c64000000020888dab1823b898ab800000006a46c85bc06e11c93a10cd5e98d12b6ed9a47053d35c4bc0955a54e4000000c35536887f164f2b8c00000004ef5b2014359e1056920000006455b90000002ee08d6cd617cbf5ebe00000000000003a53739ee238202a0d44ae4cda5225f872e334fe3169b088d80000003db2324d8f1bdd41ad789226c781130000000231d09c3ecc53bc19c665db5ea7c98ad67e363) (pickBlockF k 208 0x791a3738f99ecb4946e0000000000004b1cde950b6d6fc137020e13057e3596ef148d85896c0baf3d962c9bcaa20cb557934bd9032800000000000133296fa8142250ced968aed01865c70000000000000000000093624b2788b64be15c8b4947e00000089051b8f0715e3f92c0f7fa445931a7e83b6318cb2f97ecc6cd6ee2ae7b99dde216a98f7a538361bf1cf40de1ea8b4fef47000000049b4174b836b289ab43000000103b19eb52f0196947b7e8eb58000002f366aa000000511e359e491f60ee6a8b7527c 0x390ebe10ed1a0d038f0a2db645b5cbe81179c05508f80000002a0232e0b9580f722f8ca0b6f97ee30137c9c073f6ec9f2e7b643ab2e3b85930176a7a6e36e27a8920e379da8144c4634c73ac48c049b55f8d2169198b35868d22abd3e9f06bc6df72f67f4f29b24ccb1f9da02693e637f102532969ea31e048a69aa9747850364db75c24104cc5a337f0d92bc5a9409a6e16a560856a478ab585f696d336f120000000000000d455d9fb3cee817b6c1a1a34055d9f9e496d6f9d5700000001216d1dc5106afb816c))) (pickBlockF k 212 (pickBlockF k 210 0x13e83e80000032158d606e46f1c11ac69de5916176f60000009bce3fbb66d2db7bad086046b7f9f46916c0d000000000000000000002611c0b2a0ab64cc7d58ec3aa810d9b3ed8e3315a563fb42e8b125b20b64e000000054709a0000000000001909455aec120ad2cdc80000000000000000002962d9dc5fcee0000001871b3a1cf5830beae21c715b000000324ed6d17a2685e9b5a00000023c4578000000037e78c905be27ca5791f24d8305b7c00000040f05fb5198c0f172663ba1be00000000000008a8134 (pickBlockF k 211 0x72e52606e99cc00000191ea7179581ae4a4d2e6e72d87af17ea6ec9b06724940000008d257c60401328fb17c7636f803787434003eaf9a519968af42afc7016e0ab018d5f905d03ef0dd6bb63ca5cbb8dc91ab25704ae80ab5dab14851dd9128d00000000000004fdc2327548e0dc2943537eba24d893ecd58d003cb507aeabf4692d916a38e6000000c8552b4be84967c8ac8bb58657562b5559b59e6e78da9d0928559ab78a62971e07b012f857e6fd9aa38d2155f58aca316345c5c22b81ed5cb2aeacb637247 0x650535c7ea13c90c2689dbb760ca63100000026f108a0000009919be370a5050982c9a54a45b799b25dc159e3186af8cd56bcbc2b7d42b1f8f866ca0000008721a21d22d3f1116e0fc312581e2bd40e11bd39f2897c397d223832ea98110440af1270d700000000d00d0f5b46bf8a6b73184c9437495a0ac9d0024d6809f263939601f60708d621fd722fdda480000002da8ff000c6a8ff9b5d88b1f97f16c07a387480073f80000000000008ca58c73a8a641975e9b9c6d3332c7f20eac03ba99dd9932f8609470)) (pickBlockF k 214 (pickBlockF k 213 0x53a3ed5ae58da78ae4000000b898a235c51f745a11a1a34724375b32a1698c0000012464570b84a200000024714de583a473400bf558318dc5006b67ae7027662f9164d696eb4fa00000089a5ae00000000000000000000000004b191a0c2b04a0000000000003a405300000007acc6b82e6b834ba96c78cce533eb6626053f936295b14dce4009b6e17223a0000000000000cc416354e2b83ee85f80000012d235c7152b3d9815a400000020768ea435258dd29b25046e58e835744a746160cd5013b4b8303361 0xb39abcd2b563090b6db4ed9668f55b81038db000000034034f08dd360000000f5e2f98c948001bdb0afed190743088d1b15422ca3858c35d000000183b57cd361ab24809105612f8df5d7c1ca42ed4671c04cb6a88f835a199eb58fb358dc386e820f565219abf3d1e0940000000000002f5d269cb71c5d22af9077272949a3027f2992c092bb18c35fc2f6b56285594a528ca420035d0c0be5d26119ad62999adb6b7c3629865ad4400000105327c16e2380000000a704fab26e720b60be4e12d500000006da456) (pickBlockF k 215 0x9885322ecd194f2e26a6e82553a3c2292165b46a2cfc6234787b61a26a7e59af1b6ab91bc7c907c1e4e6b18c35f6ec000000be5eb392f64ccddc8ad311b6f1d7d1b8000001daa6ad993460d444b23e3717d8c66d93572766e5dc012d3a005848e07cd1249456300620d1cb565184f126e5e4e2c5d9d1fa070acf3e63536df0a25b1e4aed7e8f10468350000000000000ad46d8b7247aab5eb58c4b9e103b4d599d88c832eb9624c5f00000008f0b480000000fec5500bb6e59ab6800000000d795add718cca3856f 0x4f96bd47835bc0000015fb4760000001428d68f242f849f1705b0130633558e7c9ade198264))))))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 13772 4026 shifts tags
def states := dagTraceF m stock 12 forest
def swapRows : List Nat := [0, 1, 4, 5, 2, 3, 6, 7, 16, 17, 20, 21, 18, 19, 22, 23, 8, 9, 12, 13, 10, 11, 14, 15, 24, 25, 28, 29, 26, 27, 30, 31, 32, 33, 36, 37, 34, 35, 38, 39, 48, 49, 52, 53, 50, 51, 54, 55, 40, 41, 44, 45, 42, 43, 46, 47, 56, 57, 60, 61, 58, 59, 62, 63]
def swapLanes : List LaneStep := [(2, 0xc3c3c3c3c3c3c3c3, 0xc0c0c0c0c0c0c0c, 0x3030303030303030), (8, 0xff0000ffff0000ff, 0xff000000ff00, 0xff000000ff0000)]
theorem swapRows_len : swapRows.length = 64 := by decide +kernel
theorem swapRows_back : ∀ i : Fin 64, (swapRows[i.val]?).bind (fun j => swapRows[j]?) = some i.val := by decide +kernel
theorem swapLanes_rows : ∀ i : Fin 64, traceLanes swapLanes i.val = (swapRows[i.val]?).toList := by decide +kernel
def fastMove (w : Nat) := canon fullMask (applyLanes swapLanes w)
theorem fastMove_eq : fastMove = rowProjection swapRows fullMask := by
  funext w
  unfold fastMove rowProjection
  rw [← canon_land fullMask (applyLanes swapLanes w)]
  congr 1; apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, applyLanes_bit, selectRows_testBit]
  have hm : fullMask.testBit i = decide (i < 64) := Nat.testBit_two_pow_sub_one 64 i
  rw [hm]
  by_cases hi : i < 64
  · rw [swapLanes_rows ⟨i,hi⟩]
    cases swapRows[i]? <;> simp [hi]
  · have hn : swapRows[i]? = none := List.getElem?_eq_none (by rw [swapRows_len]; omega)
    simp [hn, hi]

theorem moveValid {k S} (live : LiveBin fullMask g k S) (hc : ∀ w ∈ S, canon fullMask w = w) :
    LiveBin fullMask g k (S.image fastMove) := by
  rw [fastMove_eq]
  exact normalizedLive64 swapRows_len swapRows_back (by decide +kernel) (by decide +kernel) live hc

def reference := orbitReference 13772 states address fastMove
def choice (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => (pickBlockF k 108 (pickBlockF k 54 (pickBlockF k 27 (pickBlockF k 13 (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0x9509400603120024c3000401a9090040060088008011 (pickBlockF k 2 0x10003200cc0a000085f008080000a41f00106008b228208 0x21046204124a20f4c80180c0068200040068002180218040)) (pickBlockF k 4 0x2000c805200003000200005700201a0484b0601042e98008 (pickBlockF k 5 0x69140129000c0c1a00006006011c68a0040a50488499048 0x40022040ab9400040040000000a80300210003200000))) (pickBlockF k 9 (pickBlockF k 7 0x403fe21084034200005b00041000024808608480000000a (pickBlockF k 8 0xac0140bc020080400a8000040000001c00098103039001 0x480000d8a3800044340814000100201014819004903c183)) (pickBlockF k 11 (pickBlockF k 10 0x18e040211083b0d2000180411c8840201001208408200a0a 0x840040840484208c09058054040060039002059a01000001) (pickBlockF k 12 0x200000280119a08c41238142c1b200442049250008640000 0x846641008c204c064048004011a30020000a000000040)))) (pickBlockF k 20 (pickBlockF k 16 (pickBlockF k 14 0x2000081c0072c02e82400240202080480004382640681000 (pickBlockF k 15 0x85a8a030400101b002002001d80d7001210448001063018 0x400028078400000012208001000000200840401789a00019)) (pickBlockF k 18 (pickBlockF k 17 0x240140009218088451040cd00481fa011200203440429101 0x440002809206140006000080012451188000281c18020) (pickBlockF k 19 0x25064100020020930008723dc066683386c02c4048c062d0 0xc020f000023208003700ca74812184d040c000a58a00800))) (pickBlockF k 23 (pickBlockF k 21 0xa823120000c509500043820044804000900818b011e120d3 (pickBlockF k 22 0x60000004004ac38018001022005b013c0040040000248010 0x718c0a50340003030c3648002a141060280048210000390)) (pickBlockF k 25 (pickBlockF k 24 0x8645018288282005018000608a08042288217420201160 0x20000602d4c04026020118c3218411009040888140b81020) (pickBlockF k 26 0xd84000282462c3410cc2440e08420080000078c11000 0x3022109000020b14220c001c80011001080538040000))))) (pickBlockF k 40 (pickBlockF k 33 (pickBlockF k 30 (pickBlockF k 28 0x8000400eb084e40001000087038040002058298248408008 (pickBlockF k 29 0x4800980500000ae00008300012138008009110080164042 0x81822840240000003100104461c400200012108000205208)) (pickBlockF k 31 0x438239000089040281201618af004100000000212181a200 (pickBlockF k 32 0xa280c2142c0110220f0000c020a08204080002a03200804a 0x28c03020221000005a06040844c20601200e600008080240))) (pickBlockF k 36 (pickBlockF k 34 0x40005a008645009ec08700c01400910c8e00008088087 (pickBlockF k 35 0x78081c05200000001000031018ac00360186c0028000418 0x4010188494ff0064010ae0c00010c0030180018482000000)) (pickBlockF k 38 (pickBlockF k 37 0x38c0d800e000000002100021001d982820020800848b001 0x5000134808120043014004000400040d200052202206a10) (pickBlockF k 39 0xc0020000d880922301000001f040104b010c38008009 0x220202649048000005008a001c0180032000010140000)))) (pickBlockF k 47 (pickBlockF k 43 (pickBlockF k 41 0xf0101900a1052038330002020b800805301b450003288243 (pickBlockF k 42 0x150002860004700920a000039600440e11046210018210 0x4000400120008200209801002001000202800020a004058)) (pickBlockF k 45 (pickBlockF k 44 0x19a8020c13405c8288808c1220300804828963100a010050 0xd2402185802082002000310004006900401011e00490b3) (pickBlockF k 46 0xc829204000a1c0400098030040f05028583c00240a11002 0x124504820c1c01431c0003041000017402088240000))) (pickBlockF k 50 (pickBlockF k 48 0x60804101808060d428008440220580023240228441040e03 (pickBlockF k 49 0x3110fa0881884c9045c28002101000000802040000280148 0x8083000040d3c2808201000b258600208000200101819600)) (pickBlockF k 52 (pickBlockF k 51 0x2800200014034410192012304002000003029991de040083 0x8000034c0040001029050800208008088010280008a40601) (pickBlockF k 53 0x280069219c400003c0841038002148002000001642a38 0x9028a580404010001400813c5240002440080102020000)))))) (pickBlockF k 81 (pickBlockF k 67 (pickBlockF k 60 (pickBlockF k 57 (pickBlockF k 55 0x6180812000000100c30c1a0b688248047108080219c40a00 (pickBlockF k 56 0x601a400803000282c81480080481c044001b098000059489 0x20c098041088000740398041a690080f804800200a480209)) (pickBlockF k 58 0x12024800801001b08008580001508320018b048140300078 (pickBlockF k 59 0x252600000aa9018013700080010200000cc8036006002 0xd036000082400000020816000060590700012000c11c4))) (pickBlockF k 63 (pickBlockF k 61 0x38040410012e0900021b40c250603c0004128419866a019 (pickBlockF k 62 0xf04190530190420802315502020000436000104c0219 0x41401016c810400024004000886000787c7010087140340)) (pickBlockF k 65 (pickBlockF k 64 0x60860000800080000020a6c01150940110540400400890c1 0x3401dc12006000026002020c010a009400e3000a009600) (pickBlockF k 66 0x20100060004801a080439c40041200c020070286ca620010 0x40000802062b54006a20905a2822004400012103b0009008)))) (pickBlockF k 74 (pickBlockF k 70 (pickBlockF k 68 0x2020400030011100080400900002025c8210240059002a00 (pickBlockF k 69 0x412000100001400092002901c1048001080009000600440 0x4c0002e2020004021b20863900060a080000408001011000)) (pickBlockF k 72 (pickBlockF k 71 0x8f019e077050c97240040840048001018602000080482002 0x60063000801040540100041100901840049080001000201f) (pickBlockF k 73 0x4010403401880482a0e000380f0000211200200088400288 0x50c484204d001000002800078040101ee132006005d0010))) (pickBlockF k 77 (pickBlockF k 75 0x2a051a2070030c00000800000000400f1218581100004658 (pickBlockF k 76 0x10082580023c008318a00600284080104a04a00d403140 0x400010852592302c017234000a28020200309000c401601)) (pickBlockF k 79 (pickBlockF k 78 0x3ac2002824780002406472c000041a0408002081c1302 0xe01001050081050240007dc124304a00501a052280309000) (pickBlockF k 80 0x485800000406822421192800022010a0088b08008078 0x1868000004121204800004300b983650240008040008001))))) (pickBlockF k 94 (pickBlockF k 87 (pickBlockF k 84 (pickBlockF k 82 0x8004078080018002048081201028c00408402150002209 (pickBlockF k 83 0xc02010008904006581cb4004003c3012000208700184002 0x5058080010002100b48402ef219048820a0404002c1200)) (pickBlockF k 85 0x2014c002800000101800900000240005904028001064028c (pickBlockF k 86 0x80000000c000b06a8063580200018418200058000007208 0xc182164302800000c2001401248682a02001000204150240))) (pickBlockF k 90 (pickBlockF k 88 0x4020530250006001c0102002800045208010000406000e01 (pickBlockF k 89 0x4491010030021832100420340500480c5015204400016085 0x1806804000c038001000100060820b032080e000800190c0)) (pickBlockF k 92 (pickBlockF k 91 0x8002400806a0a08600208013800143008010640040318080 0x1c00006000c01b80680c021a0e0400007019108408008022) (pickBlockF k 93 0x2f2080001872110c300023000040028000706104818e092 0x10822042b018402046c0807a03142020d085100980040641)))) (pickBlockF k 101 (pickBlockF k 97 (pickBlockF k 95 0x1fec94004310a604b608880e4a4016800c0000c41000200 (pickBlockF k 96 0x8b080e080005d86000020ca0cb4c3008e8801a201468748 0x30a0000041900024000140004801821802040100a040806)) (pickBlockF k 99 (pickBlockF k 98 0x290410c000000ce00e4c501040602080079040001049f90 0x880182020500080000004010031c0a20029c00604809000) (pickBlockF k 100 0x2280002101c00102415424080f203f2982c100028024805a 0xa0301028000620226aa00208018e0420120ae0800082b0f8))) (pickBlockF k 104 (pickBlockF k 102 0x808080201000c0320104000825800013b0196180000730d2 (pickBlockF k 103 0x4060410000004adc276200a7040087480000030800c40208 0x160000400452370804012800526180c1341401808018000)) (pickBlockF k 106 (pickBlockF k 105 0x700ca000201808209000428038d52018000027940280600 0x4180591422a1000941e80000be2000001050439503401341) (pickBlockF k 107 0x2002008600001c0643000018240058696002202288c40200 0x4454080d081000110121060008ae13050632703602001019))))))) (pickBlockF k 162 (pickBlockF k 135 (pickBlockF k 121 (pickBlockF k 114 (pickBlockF k 111 (pickBlockF k 109 0x2002404402d1801914041f15001ba00000740100282210 (pickBlockF k 110 0x2000000242436810400800012c0400400600a83240000053 0xe300e022d00100944100028d011228008000140001000342)) (pickBlockF k 112 0x880614248200080020c170c0050002b4120028bec1647000 (pickBlockF k 113 0x96210a20ca8008a04000080200240202241c002030014ce 0x108a32006200009601d544d1a5254920f0821442014007d8))) (pickBlockF k 117 (pickBlockF k 115 0x4038a010004398032580400414020000000400c0600000 (pickBlockF k 116 0x8040540340afa000c1820910100c4282610a06000d1000 0x5821000802823201424121a40900400d1c1006009000000)) (pickBlockF k 119 (pickBlockF k 118 0x6033d14004090042c401b048000000203169800072005030 0x20504000f2000083009db1b8218000001408848998acc041) (pickBlockF k 120 0x44a00101000001400201a00610050008011a11000010410 0xc82c900000000000820822ec102000a0000dc0008040208)))) (pickBlockF k 128 (pickBlockF k 124 (pickBlockF k 122 0x484c11c00400b03d144675004c00045020062840b000201 (pickBlockF k 123 0x2044580db0c0001001400039058438680241040a862504c8 0x584000500002c100e4086192820012ba688400c0a000458)) (pickBlockF k 126 (pickBlockF k 125 0x44260ac0274102d04821100800820804088810044d082 0x3d0c3200041200170000e4c880001090208405000040000) (pickBlockF k 127 0x204008e0020000c142e00041480180000281068030 0x40b240080200240058a6802887000205d008203818073010))) (pickBlockF k 131 (pickBlockF k 129 0xaca0080c0a80000013a040002ca40801000023800865000c (pickBlockF k 130 0x25a28104000e400471001800200a43203008090801001000 0x40a00001308000049c82a11c180be0070d90c2180000002)) (pickBlockF k 133 (pickBlockF k 132 0xc8020002ae0500804144d188030002038000208f40008240 0x2022024402830074583010190000000802484081050c001c) (pickBlockF k 134 0x60800381220015ea400032400120131c5c001c0661600040 0x181a001fa00100000280003966209800b280058280060080))))) (pickBlockF k 148 (pickBlockF k 141 (pickBlockF k 138 (pickBlockF k 136 0xa00080490208242205000003e12448080040003008b40400 (pickBlockF k 137 0x1400407c204040100040960e7c6401009180201a8114a010 0x20028100001004c200000040228003a5984221801800b000)) (pickBlockF k 139 0x910008000010070001000088010b800ca000209a2023c (pickBlockF k 140 0x602200680048000602203008010600a00001040081647000 0x40010001223c41e0000810a000008088000041200281))) (pickBlockF k 144 (pickBlockF k 142 0x8302080000418000ec020210a01000003810907b0e920a (pickBlockF k 143 0xc40000090048108c2925104154820000020014824100c080 0x853001211642000540006000004009a40a2000026900a202)) (pickBlockF k 146 (pickBlockF k 145 0xf1b43a2404000407b00010a800004100c2002c8637050a08 0x800010200038400400701200fc0286014199400018002000) (pickBlockF k 147 0x18118060020820120700020ea0d4000280000080f20c0 0x2c040064000b0402000866080052482600038588002c2600)))) (pickBlockF k 155 (pickBlockF k 151 (pickBlockF k 149 0x101090010402ac8009000108006090200510288008e42000 (pickBlockF k 150 0xe50049401a000e00aaa4085101400004100001000904e000 0xc009a10100100400080240004011da6808404c5000820608)) (pickBlockF k 153 (pickBlockF k 152 0x600010808159e404432c8803a0040100068060070001b406 0x3692004a1b0016ba00000d042019008400049a48250003) (pickBlockF k 154 0x200e00e004280870008002817c80400c101205100160b008 0x58402000e0120b100040c000010211401800c0043405001))) (pickBlockF k 158 (pickBlockF k 156 0x3024d84a0b1d080002080042544054000786d2420080000 (pickBlockF k 157 0x20000420000110a0470000107101e73c0010ed0201200702 0x3800010010002000401414436082500002000004402c93c2)) (pickBlockF k 160 (pickBlockF k 159 0xc081205020000b4101020813c00000106010010c1200203 0x1020900923823f200000248201008201001069020811807) (pickBlockF k 161 0x25008040200100880014a24060b008220800048008400140 0xc8201f400200000004026440000268c41eb00080300c2003)))))) (pickBlockF k 189 (pickBlockF k 175 (pickBlockF k 168 (pickBlockF k 165 (pickBlockF k 163 0x1980022420081380000014010400046100654003c8000010 (pickBlockF k 164 0x278400208022230204281200002001140040021003013240 0x240900c00548008709008001a00613000401010440600000)) (pickBlockF k 166 0x248290030000121041012200000058410801000089090038 (pickBlockF k 167 0x408491001e4200023040400d23800100f059000048080081 0xc080421000083a0001018349c002488c00803c821802f041))) (pickBlockF k 171 (pickBlockF k 169 0x2400944030c8140058c04440281a110b12c67300422010c0 (pickBlockF k 170 0x3c14106102902000bd600200400002640001c4b469242768 0x8800204120848003800000120000028ae0000000927a000)) (pickBlockF k 173 (pickBlockF k 172 0x200018980008220217200400208019058641040b10001140 0x24414001110b04100820d008083200690a580d8620650200) (pickBlockF k 174 0xe0100014800018024000000830d6433c1008200240080008 0x800082410000000d100004008360620020123825003e258)))) (pickBlockF k 182 (pickBlockF k 178 (pickBlockF k 176 0xa088008600400222000002841006410bc11c1020608203 (pickBlockF k 177 0x401090008408201092cc010800a001000218000051003 0x800104828b2404210040330020000082050c00e0008000)) (pickBlockF k 180 (pickBlockF k 179 0x4009900838000b180a07202440408206c29000182000441 0x420008021f6124240005040061800a240e70e031400f0009) (pickBlockF k 181 0xe00013c06408c00180201030200a5a2410310ce081300205 0x4000805d2e41089008e002401800002008480000d0200168))) (pickBlockF k 185 (pickBlockF k 183 0x22820900080008021e0c0086200000c17241000200108400 (pickBlockF k 184 0x2004112004090022021000080402d8218001244008000684 0x648010090c70080000c490c208a2000c0448588e38252238)) (pickBlockF k 187 (pickBlockF k 186 0x10003430002044ca8110010481d0002449200000428848 0x1c100104820880100008004000421000040884430065b240) (pickBlockF k 188 0x2410800020c440128000d00007f009203e080001c80c8 0x2a001020000004005000022008008540300240006240c030))))) (pickBlockF k 202 (pickBlockF k 195 (pickBlockF k 192 (pickBlockF k 190 0x60001001203204040018848100a0e24102b00800020906c3 (pickBlockF k 191 0xd041c004022b20001aa00c4060800462800122975246a020 0xb090705400802000080000580010400006423c4000088e1a)) (pickBlockF k 193 0x4090006c120020101802b00708840b008080044082032281 (pickBlockF k 194 0x1b2008298080218040148400060008481200601442858000 0x4cd043031002e086f0083c806030c30005e0401ac08c0e00))) (pickBlockF k 198 (pickBlockF k 196 0x19200000998008209064000805400400ada920218804b018 (pickBlockF k 197 0x4604520004003e0011c240801800000b20006c0c904ce09 0x1425400010a04002100282c01a50900006000004c0dc0208)) (pickBlockF k 200 (pickBlockF k 199 0x2002503c0e07000018a2300208000dc860031c10013291c0 0x5042c20020482000c011000420a40401000803d038a66000) (pickBlockF k 201 0x300812184010000104d800bc43201002241028202041840 0x20000201900259a00100000204020200005424ba40080487)))) (pickBlockF k 209 (pickBlockF k 205 (pickBlockF k 203 0x26109800304500424740001005000048d000080009451018 (pickBlockF k 204 0x26800000000b014b00201084e0406183000003c021c400 0x580400089f910200023820800000001b200002c10058000)) (pickBlockF k 207 (pickBlockF k 206 0x12438cb82602c040024704000820915104100001b000440 0x49140050005600228038800200208a01438e081190110c1) (pickBlockF k 208 0xec0008212292400200005008009010040068020108200280 0x20021000100a24822860024100801800a3a154007004b011))) (pickBlockF k 212 (pickBlockF k 210 0x2086084412c018300001000004000844a0c1000010007000 (pickBlockF k 211 0x409828000000280810881c80c30c041110184f203288 0xa01600010001000a0808e048000255088000403800146000)) (pickBlockF k 214 (pickBlockF k 213 0x4500008004110410480000000420803c1205e000c0040240 0xcc10408010080400100ca68104004100ba50001240a10047) (pickBlockF k 215 0xe4000b050db80000000c1008081411018009241b0100a010 0x482002840))))))))) i
def preferred (i : Nat) : Nat := getDN [0, 1, 2, 3, 6, 4, 11, 9] (choice i)
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 140 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : treeBlockF 140 210 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : treeBlockF 210 280 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlockF 280 350 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5 : treeBlockF 350 420 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6 : treeBlockF 420 490 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7 : treeBlockF 490 560 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlockF 560 630 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9 : treeBlockF 630 700 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10 : treeBlockF 700 770 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11 : treeBlockF 770 840 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlockF 840 910 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13 : treeBlockF 910 980 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14 : treeBlockF 980 1050 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15 : treeBlockF 1050 1120 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlockF 1120 1190 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17 : treeBlockF 1190 1260 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18 : treeBlockF 1260 1330 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19 : treeBlockF 1330 1400 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlockF 1400 1470 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21 : treeBlockF 1470 1540 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22 : treeBlockF 1540 1610 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23 : treeBlockF 1610 1680 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlockF 1680 1750 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25 : treeBlockF 1750 1820 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26 : treeBlockF 1820 1890 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27 : treeBlockF 1890 1960 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlockF 1960 2030 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29 : treeBlockF 2030 2100 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block30 : treeBlockF 2100 2170 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block31 : treeBlockF 2170 2240 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlockF 2240 2310 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block33 : treeBlockF 2310 2380 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block34 : treeBlockF 2380 2450 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block35 : treeBlockF 2450 2520 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlockF 2520 2590 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block37 : treeBlockF 2590 2660 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block38 : treeBlockF 2660 2730 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block39 : treeBlockF 2730 2800 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlockF 2800 2870 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block41 : treeBlockF 2870 2940 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block42 : treeBlockF 2940 3010 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block43 : treeBlockF 3010 3080 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlockF 3080 3150 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block45 : treeBlockF 3150 3220 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block46 : treeBlockF 3220 3290 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block47 : treeBlockF 3290 3360 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlockF 3360 3430 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block49 : treeBlockF 3430 3500 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block50 : treeBlockF 3500 3570 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block51 : treeBlockF 3570 3640 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlockF 3640 3710 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block53 : treeBlockF 3710 3780 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block54 : treeBlockF 3780 3850 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block55 : treeBlockF 3850 3920 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlockF 3920 3990 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block57 : treeBlockF 3990 4060 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block58 : treeBlockF 4060 4130 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block59 : treeBlockF 4130 4200 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlockF 4200 4270 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block61 : treeBlockF 4270 4340 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block62 : treeBlockF 4340 4410 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block63 : treeBlockF 4410 4480 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlockF 4480 4550 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block65 : treeBlockF 4550 4620 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block66 : treeBlockF 4620 4690 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block67 : treeBlockF 4690 4760 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlockF 4760 4830 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block69 : treeBlockF 4830 4900 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block70 : treeBlockF 4900 4970 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block71 : treeBlockF 4970 5040 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlockF 5040 5110 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block73 : treeBlockF 5110 5180 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block74 : treeBlockF 5180 5250 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block75 : treeBlockF 5250 5320 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlockF 5320 5390 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block77 : treeBlockF 5390 5460 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block78 : treeBlockF 5460 5530 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block79 : treeBlockF 5530 5600 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlockF 5600 5670 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block81 : treeBlockF 5670 5740 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block82 : treeBlockF 5740 5810 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block83 : treeBlockF 5810 5880 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlockF 5880 5950 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block85 : treeBlockF 5950 6020 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block86 : treeBlockF 6020 6090 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block87 : treeBlockF 6090 6160 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlockF 6160 6230 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block89 : treeBlockF 6230 6300 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block90 : treeBlockF 6300 6370 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block91 : treeBlockF 6370 6440 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlockF 6440 6510 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block93 : treeBlockF 6510 6580 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block94 : treeBlockF 6580 6650 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block95 : treeBlockF 6650 6720 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlockF 6720 6790 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block97 : treeBlockF 6790 6860 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block98 : treeBlockF 6860 6930 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block99 : treeBlockF 6930 7000 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlockF 7000 7070 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block101 : treeBlockF 7070 7140 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block102 : treeBlockF 7140 7210 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block103 : treeBlockF 7210 7280 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlockF 7280 7350 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block105 : treeBlockF 7350 7420 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block106 : treeBlockF 7420 7490 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block107 : treeBlockF 7490 7560 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlockF 7560 7630 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block109 : treeBlockF 7630 7700 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block110 : treeBlockF 7700 7770 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block111 : treeBlockF 7770 7840 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlockF 7840 7910 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block113 : treeBlockF 7910 7980 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block114 : treeBlockF 7980 8050 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block115 : treeBlockF 8050 8120 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlockF 8120 8190 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block117 : treeBlockF 8190 8260 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block118 : treeBlockF 8260 8330 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block119 : treeBlockF 8330 8400 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlockF 8400 8470 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block121 : treeBlockF 8470 8540 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block122 : treeBlockF 8540 8610 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block123 : treeBlockF 8610 8680 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block124 : treeBlockF 8680 8750 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block125 : treeBlockF 8750 8820 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block126 : treeBlockF 8820 8890 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block127 : treeBlockF 8890 8960 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block128 : treeBlockF 8960 9030 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block129 : treeBlockF 9030 9100 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block130 : treeBlockF 9100 9170 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block131 : treeBlockF 9170 9240 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block132 : treeBlockF 9240 9310 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block133 : treeBlockF 9310 9380 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block134 : treeBlockF 9380 9450 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block135 : treeBlockF 9450 9520 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block136 : treeBlockF 9520 9590 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block137 : treeBlockF 9590 9660 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block138 : treeBlockF 9660 9730 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block139 : treeBlockF 9730 9800 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block140 : treeBlockF 9800 9870 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block141 : treeBlockF 9870 9940 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block142 : treeBlockF 9940 10010 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block143 : treeBlockF 10010 10080 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block144 : treeBlockF 10080 10150 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block145 : treeBlockF 10150 10220 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block146 : treeBlockF 10220 10290 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block147 : treeBlockF 10290 10360 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block148 : treeBlockF 10360 10430 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block149 : treeBlockF 10430 10500 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block150 : treeBlockF 10500 10570 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block151 : treeBlockF 10570 10640 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block152 : treeBlockF 10640 10710 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block153 : treeBlockF 10710 10780 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block154 : treeBlockF 10780 10850 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block155 : treeBlockF 10850 10920 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block156 : treeBlockF 10920 10990 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block157 : treeBlockF 10990 11060 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block158 : treeBlockF 11060 11130 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block159 : treeBlockF 11130 11200 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block160 : treeBlockF 11200 11270 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block161 : treeBlockF 11270 11340 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block162 : treeBlockF 11340 11410 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block163 : treeBlockF 11410 11480 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block164 : treeBlockF 11480 11550 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block165 : treeBlockF 11550 11620 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block166 : treeBlockF 11620 11690 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block167 : treeBlockF 11690 11760 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block168 : treeBlockF 11760 11830 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block169 : treeBlockF 11830 11900 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block170 : treeBlockF 11900 11970 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block171 : treeBlockF 11970 12040 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block172 : treeBlockF 12040 12110 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block173 : treeBlockF 12110 12180 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block174 : treeBlockF 12180 12250 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block175 : treeBlockF 12250 12320 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block176 : treeBlockF 12320 12390 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block177 : treeBlockF 12390 12460 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block178 : treeBlockF 12460 12530 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block179 : treeBlockF 12530 12600 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block180 : treeBlockF 12600 12670 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block181 : treeBlockF 12670 12740 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block182 : treeBlockF 12740 12810 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block183 : treeBlockF 12810 12880 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block184 : treeBlockF 12880 12950 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block185 : treeBlockF 12950 13020 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block186 : treeBlockF 13020 13090 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block187 : treeBlockF 13090 13160 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block188 : treeBlockF 13160 13230 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block189 : treeBlockF 13230 13300 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block190 : treeBlockF 13300 13370 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block191 : treeBlockF 13370 13440 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block192 : treeBlockF 13440 13510 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block193 : treeBlockF 13510 13580 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block194 : treeBlockF 13580 13650 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block195 : treeBlockF 13650 13720 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block196 : treeBlockF 13720 13772 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 13772 → node i = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block0) (joinChecks (certBlock block1) (certBlock block2))) (joinChecks (certBlock block3) (joinChecks (certBlock block4) (certBlock block5)))) (joinChecks (joinChecks (certBlock block6) (joinChecks (certBlock block7) (certBlock block8))) (joinChecks (certBlock block9) (joinChecks (certBlock block10) (certBlock block11))))) (joinChecks (joinChecks (joinChecks (certBlock block12) (joinChecks (certBlock block13) (certBlock block14))) (joinChecks (certBlock block15) (joinChecks (certBlock block16) (certBlock block17)))) (joinChecks (joinChecks (certBlock block18) (joinChecks (certBlock block19) (certBlock block20))) (joinChecks (certBlock block21) (joinChecks (certBlock block22) (certBlock block23)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block24) (joinChecks (certBlock block25) (certBlock block26))) (joinChecks (certBlock block27) (joinChecks (certBlock block28) (certBlock block29)))) (joinChecks (joinChecks (certBlock block30) (joinChecks (certBlock block31) (certBlock block32))) (joinChecks (certBlock block33) (joinChecks (certBlock block34) (certBlock block35))))) (joinChecks (joinChecks (joinChecks (certBlock block36) (joinChecks (certBlock block37) (certBlock block38))) (joinChecks (certBlock block39) (joinChecks (certBlock block40) (certBlock block41)))) (joinChecks (joinChecks (certBlock block42) (joinChecks (certBlock block43) (certBlock block44))) (joinChecks (joinChecks (certBlock block45) (certBlock block46)) (joinChecks (certBlock block47) (certBlock block48))))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block49) (joinChecks (certBlock block50) (certBlock block51))) (joinChecks (certBlock block52) (joinChecks (certBlock block53) (certBlock block54)))) (joinChecks (joinChecks (certBlock block55) (joinChecks (certBlock block56) (certBlock block57))) (joinChecks (certBlock block58) (joinChecks (certBlock block59) (certBlock block60))))) (joinChecks (joinChecks (joinChecks (certBlock block61) (joinChecks (certBlock block62) (certBlock block63))) (joinChecks (certBlock block64) (joinChecks (certBlock block65) (certBlock block66)))) (joinChecks (joinChecks (certBlock block67) (joinChecks (certBlock block68) (certBlock block69))) (joinChecks (certBlock block70) (joinChecks (certBlock block71) (certBlock block72)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block73) (joinChecks (certBlock block74) (certBlock block75))) (joinChecks (certBlock block76) (joinChecks (certBlock block77) (certBlock block78)))) (joinChecks (joinChecks (certBlock block79) (joinChecks (certBlock block80) (certBlock block81))) (joinChecks (certBlock block82) (joinChecks (certBlock block83) (certBlock block84))))) (joinChecks (joinChecks (joinChecks (certBlock block85) (joinChecks (certBlock block86) (certBlock block87))) (joinChecks (certBlock block88) (joinChecks (certBlock block89) (certBlock block90)))) (joinChecks (joinChecks (certBlock block91) (joinChecks (certBlock block92) (certBlock block93))) (joinChecks (joinChecks (certBlock block94) (certBlock block95)) (joinChecks (certBlock block96) (certBlock block97)))))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block98) (joinChecks (certBlock block99) (certBlock block100))) (joinChecks (certBlock block101) (joinChecks (certBlock block102) (certBlock block103)))) (joinChecks (joinChecks (certBlock block104) (joinChecks (certBlock block105) (certBlock block106))) (joinChecks (certBlock block107) (joinChecks (certBlock block108) (certBlock block109))))) (joinChecks (joinChecks (joinChecks (certBlock block110) (joinChecks (certBlock block111) (certBlock block112))) (joinChecks (certBlock block113) (joinChecks (certBlock block114) (certBlock block115)))) (joinChecks (joinChecks (certBlock block116) (joinChecks (certBlock block117) (certBlock block118))) (joinChecks (certBlock block119) (joinChecks (certBlock block120) (certBlock block121)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block122) (joinChecks (certBlock block123) (certBlock block124))) (joinChecks (certBlock block125) (joinChecks (certBlock block126) (certBlock block127)))) (joinChecks (joinChecks (certBlock block128) (joinChecks (certBlock block129) (certBlock block130))) (joinChecks (certBlock block131) (joinChecks (certBlock block132) (certBlock block133))))) (joinChecks (joinChecks (joinChecks (certBlock block134) (joinChecks (certBlock block135) (certBlock block136))) (joinChecks (certBlock block137) (joinChecks (certBlock block138) (certBlock block139)))) (joinChecks (joinChecks (certBlock block140) (joinChecks (certBlock block141) (certBlock block142))) (joinChecks (joinChecks (certBlock block143) (certBlock block144)) (joinChecks (certBlock block145) (certBlock block146))))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block147) (joinChecks (certBlock block148) (certBlock block149))) (joinChecks (certBlock block150) (joinChecks (certBlock block151) (certBlock block152)))) (joinChecks (joinChecks (certBlock block153) (joinChecks (certBlock block154) (certBlock block155))) (joinChecks (certBlock block156) (joinChecks (certBlock block157) (certBlock block158))))) (joinChecks (joinChecks (joinChecks (certBlock block159) (joinChecks (certBlock block160) (certBlock block161))) (joinChecks (certBlock block162) (joinChecks (certBlock block163) (certBlock block164)))) (joinChecks (joinChecks (certBlock block165) (joinChecks (certBlock block166) (certBlock block167))) (joinChecks (joinChecks (certBlock block168) (certBlock block169)) (joinChecks (certBlock block170) (certBlock block171)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block172) (joinChecks (certBlock block173) (certBlock block174))) (joinChecks (certBlock block175) (joinChecks (certBlock block176) (certBlock block177)))) (joinChecks (joinChecks (certBlock block178) (joinChecks (certBlock block179) (certBlock block180))) (joinChecks (certBlock block181) (joinChecks (certBlock block182) (certBlock block183))))) (joinChecks (joinChecks (joinChecks (certBlock block184) (joinChecks (certBlock block185) (certBlock block186))) (joinChecks (certBlock block187) (joinChecks (certBlock block188) (certBlock block189)))) (joinChecks (joinChecks (certBlock block190) (joinChecks (certBlock block191) (certBlock block192))) (joinChecks (joinChecks (certBlock block193) (certBlock block194)) (joinChecks (certBlock block195) (certBlock block196)))))))))
theorem lower : LowerBin m stock g 13 :=
  lowerFromOrbit (forest := forest) (fuel := 12) (count := 13772) address fastMove moveValid (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Root

def witnessGates : List Gate := [⟨.and, [1, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [16, 13]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [15, 18]⟩]

theorem signedLower : LowerBin fullMask rootStock (canon fullMask (4276676776 * 2 ^ 32 + 4236812416)) 13 := by exact Root.lower

theorem witnessSize : witnessGates.length = 14 := rfl

theorem witnessMonotone : Monotone2 ⟨witnessGates, 19⟩ := by
  intro g hg
  simp only [witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨witnessGates, 19⟩ (List.ofFn x) =
    Nat.testBit (4276676776 * 2 ^ 32 + 4236812416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end PEqualNP.Outside.L_meta_48737

theorem PEqualNP.Outside.L_meta_48737 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676776 * 2 ^ 32 + 4236812416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676776 * 2 ^ 32 + 4236812416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_48737.table2_from_lowerBin
    (4276676776 * 2 ^ 32 + 4236812416) 14
    PEqualNP.Outside.L_meta_48737.signedLower
    PEqualNP.Outside.L_meta_48737.witnessGates 19
    PEqualNP.Outside.L_meta_48737.witnessSize
    PEqualNP.Outside.L_meta_48737.witnessMonotone
    PEqualNP.Outside.L_meta_48737.witnessEval
