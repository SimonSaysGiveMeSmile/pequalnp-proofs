import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_43368

-- The 13-gate upper circuit adapts Gabriel Luiz Freitas Almeida’s L-meta-45550 (PR 52861).
-- It swaps inputs 1 and 2 and changes one operand of wire 14.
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


def tableWord : Nat := 0xfeeaeae8fe88c888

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

def m : Nat := 0x303c0c0
def g : Nat := 0x1030040
def stock : List Nat := [0x1014040, 0xc0c0, 0x300c0]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x980000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0xe00) i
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

end Shape1

namespace Shape1Images
def records : List (Nat × Nat) := [(0x303c0c0, 0x6580000000004503ce0000000001c6000000000), (0xa0a5050, 0x64c0000000004446ce0000000004c6000000000), (0xf00000f, 0x1041041041041041041041041041041041041041041041041041041046581041041040406da1041041040c2104104104), (0xf0000f0, 0x6580000000001446da0000000001c6000000000), (0xf000f00, 0x6580000000002486da0000000002ca000000000), (0xf0f0000, 0x6580000000004506da0000000004d2000000000), (0xff00000, 0x6580000000005546da0000000005d6000000000), (0x55005500, 0x69800000000028879c00000000038c000000000), (0xa00a5005, 0x4104104104104104104104104104104104104104104104104104104174c0410410414407ce0410410414c2041041041), (0xa0a05050, 0x74c0000000005447ce0000000005c6000000000), (0xa500a500, 0x7580000000003487da0000000003ca000000000), (0xa5a50000, 0x7580000000005507da0000000005d2000000000), (0xc3c30000, 0x6580000000004507de0000000005d6000000000), (0xf0f000000, 0x8a300000000069b821000000000619000000000), (0x330000cc00, 0x9640000000008603ce0000000002ca000000000), (0x3333000000, 0x92500000000071d821000000000619000000000), (0x5555000000, 0x92600000000071e82200000000061a000000000), (0xaa00005500, 0x94c0000000008489ce0000000008ca000000000), (0xf00000000f, 0x1041041041041041041041041041041041041041041041041041041049641041041040409e61041041040c2104104104), (0xf0000000f0, 0x9640000000001449e60000000001c6000000000), (0xf000000f00, 0x9640000000002489e60000000002ca000000000), (0xf000f00000, 0x9640000000005549e60000000005d6000000000), (0xff00000000, 0x9640000000008609e60000000008e2000000000), (0x3030000c0c0, 0xa680000000008603ce0000000001c6000000000), (0x3030c0c0000, 0xa680000000008606da0000000004d2000000000), (0x3c0000003c0, 0xa680000000002489e60000000001c6000000000), (0xa0a00005050, 0xa4c000000000844ace0000000008c6000000000), (0xa0a05050000, 0xa58000000000850ada0000000008d2000000000), (0x112200004488, 0x96c0000000008681ce0000000000ca000000000), (0x121200004848, 0xa6c0000000008642ce0000000000c6000000000), (0x121248480000, 0xa6c0000000008646de0000000004d6000000000), (0x222200004444, 0xa4a000000000842b4e000000000946000000000), (0x222211110000, 0xa58000000000850b5c000000000954000000000), (0x30030000c00c, 0xb6c0000000008603ce0000000000c2000000000), (0x30c0000030c0, 0xb6c00000000034c9e60000000001c6000000000), (0x424200004242, 0x9a1000000000181ba9000000000389000000000), (0x50a00000050a, 0x96c0000000000489ee0000000000ca000000000), (0x550055000000, 0xb2e00000000071ea2a00000000061a000000000), (0x55aa00000000, 0x96c0000000008689ee0000000008ea000000000), (0x5a000000005a, 0xa6c000000000044aee0000000000c6000000000), (0x824100008241, 0x41041041041041041041041041041041041041041041041041041041a60041041041240be60410410413c6041041041), (0xa0500000a050, 0xb64000000000344be60000000003c6000000000), (0xcc3300000000, 0x964000000000860bee000000000aea000000000), (0xf000000000f0, 0xb6c000000000144bee0000000001c6000000000), (0xf00000000f00, 0xb6c000000000248bee0000000002ca000000000), (0xf00f00000000, 0xb6c000000000860bee0000000008e2000000000), (0x300030c000c00, 0xc700000000008606da0000000002ca000000000), (0x300c0000300c0, 0xc700000000004509e60000000001c6000000000), (0xa000a05000500, 0xc58000000000848cda0000000008ca000000000), (0x12004800120048, 0xc740000000004548e60000000000c6000000000), (0x22002211001100, 0xc58000000000848d5c00000000094c000000000), (0x3000c0003000c0, 0xd740000000005549e60000000001c6000000000), (0x5000a0005000a0, 0x9740000000001549f60000000001d6000000000), (0x50a0000050a000, 0xb74000000000354bf60000000003d6000000000), (0x55000055000000, 0xd3600000000071ec3200000000061a000000000), (0x5500aa00000000, 0x9740000000008709f60000000008f2000000000), (0x5a00000000005a, 0xc74000000000044cf60000000000c6000000000), (0x5a0000005a0000, 0xc74000000000454cf60000000004d6000000000), (0x82004100820041, 0x41041041041041041041041041041041041041041041041041041041c60041041041440de60410410415c6041041041), (0xa0005000a00050, 0xd64000000000544de60000000005c6000000000), (0xc0003000c00030, 0x964000000000144df60000000005d6000000000), (0xc3000000c30000, 0xc70000000000450df60000000005d6000000000), (0xcc003300000000, 0x964000000000860df6000000000cf2000000000), (0xf00000000000f0, 0xd74000000000144df60000000001c6000000000), (0xf00000000f0000, 0xd74000000000450df60000000004d2000000000), (0xf0000000f00000, 0xd74000000000554df60000000005d6000000000), (0xf0000f00000000, 0xd74000000000860df60000000008e2000000000), (0x101020204040808, 0xa780000000008702da0000000000d2000000000), (0x101020240408080, 0xa780000000008703de0000000001d6000000000), (0x102010204080408, 0xc780000000008684da0000000000ca000000000), (0x140028001400280, 0xa780000000002589f60000000001d6000000000), (0x202020202020202, 0xa61000000000241e71000000000651000000000), (0x202020204040404, 0xc52000000000842e5a000000000a4a000000000), (0x202020210101010, 0xc54000000000844e5c000000000a4c000000000), (0x202020220202020, 0xc55000000000845e5d000000000a4d000000000), (0x30000030c00000c, 0xe780000000008606da0000000000c2000000000), (0x50005000a000a00, 0x6780000000002686fa0000000002ea000000000), (0x500050050005000, 0xeb8000000000aa879c00000000038c000000000), (0x5000a00005000a0, 0xa78000000000154afa0000000001d6000000000), (0x50500000a0a0000, 0x6780000000004706fa0000000004f2000000000), (0x5050000a0a00000, 0x7780000000005707fa0000000005f2000000000), (0x5050a0a00000000, 0xa78000000000870afa0000000008f2000000000), (0x50a00000000050a, 0xc78000000000048cfa0000000000ca000000000), (0x50a050a00000000, 0xc78000000000868cfa0000000008ea000000000), (0x606060600000000, 0xc72000000000862e7a000000000a6a000000000), (0xc000c0003000300, 0x658000000000248efa000000000aea000000000), (0xc030c0300000000, 0xc70000000000860efa000000000aea000000000), (0xc0c000003030000, 0x658000000000450efa000000000cf2000000000), (0xc0c030300000000, 0xa68000000000860efa000000000cf2000000000), (0xf00000000000f00, 0xe78000000000248efa0000000002ca000000000), (0xf000000000f0000, 0xe78000000000450efa0000000004d2000000000), (0xf00000000f00000, 0xe78000000000554efa0000000005d6000000000), (0xf00000f00000000, 0xe78000000000860efa0000000008e2000000000), (0x1100110044004400, 0x6b80000000002a87bc0000000003ac000000000), (0x1111222200000000, 0xa78000000000870b7c000000000974000000000), (0x1122112200000000, 0xc78000000000868d7c00000000096c000000000), (0x1212121200000000, 0xc74000000000864e7c000000000a6c000000000), (0x2002200220022002, 0xb61000000000341f71000000000751000000000), (0x2020020210100101, 0x41041041041041041041041041041041041041041041041041041041a48041041041840f5c041041041d54041041041), (0x2020020220200202, 0xd61000000000541f69000000000749000000000), (0x3000300003000300, 0x658000000000248f7c000000000b6c000000000), (0x3003300300000000, 0xc70000000000860f7c000000000b6c000000000), (0x3030000003030000, 0x658000000000450f7c000000000d74000000000), (0x3030030300000000, 0xa68000000000860f7c000000000d74000000000), (0x3300003300000000, 0xe78000000000860f7c000000000964000000000), (0x4400440011001100, 0xe98000000000a88f9c000000000b8c000000000), (0x4444000000004444, 0xdb2000000000182fba00000000038a000000000), (0x4444000011110000, 0xe98000000000c90f9c000000000d94000000000), (0x5000500005000500, 0x698000000000288fbc000000000bac000000000), (0x5050000000005050, 0xdb4000000000184fbc00000000038c000000000), (0x5500005500000000, 0xeb80000000008a0fbc0000000009a4000000000), (0x5500550000000000, 0xeb8000000000aa8fbc000000000bac000000000), (0x5555000000000000, 0xeb8000000000cb0fbc000000000db4000000000), (0x8040201080402010, 0xb64000000000344ff60000000007d6000000000), (0x8400840021002100, 0x758000000000348ffa000000000bea000000000), (0xa500000000a50000, 0xf78000000000550ffa0000000005d2000000000), (0xc000300000c00030, 0xb6c000000000144ffe0000000005d6000000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape1.lower (by decide +kernel)
end Shape1Images

namespace Shape2

def m : Nat := 0x11224488
def g : Nat := 0x1220400
def stock : List Nat := [0x220088, 0x4488, 0x1020408]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xcc0000) i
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
def records : List (Nat × Nat) := [(0x11224488, 0x1c00001800054000044000e00000a0001c00000c0000), (0x5050a0a0, 0x1c00001400034000014001e0000160003c00001c0000), (0xf000000f000, 0xe00000c000a80000a0000f00000d000ac0000a40000), (0x444444440000, 0x1a000012000a8000088001e000016000b80000980000), (0x505050500000, 0x1c000014000b0000090001e000016000b80000980000), (0x660000006600, 0x29000009000a8000028002d00000d000b80000380000), (0x5000a5000a000, 0x3200001e0008c00003c003000001c000840000340000), (0xf00000000f000, 0xe00000c000c80000c0000f00000d000cc0000c40000), (0x30003030003000, 0x1c00000c000d0000090001d00000d000d40000940000), (0x300030030003000, 0x1c00000c000e00000a0001d00000d000e40000a40000), (0x303000030300000, 0x1c000014000e00000c0001d000015000e40000c40000), (0x404080810102020, 0x1c00001400034000014003a000032000ac00008c0000), (0x404202004042020, 0x25000005000c8000048002d00000d000e80000680000), (0x440044004400440, 0x26000006000a80000280036000016000e80000680000), (0x1010202010102020, 0x25000005000d0000050002d00000d000f00000700000), (0x1020102010201020, 0x25000005000b00000300035000015000f00000700000), (0x1100220011002200, 0x29000009000e0000060002d00000d000f00000700000), (0x1122000011220000, 0x31000011000e00000600035000015000f00000700000), (0x1400140000280028, 0x3c00002c00054000014003a00002a0004c00000c0000), (0x4080040810200102, 0x1c00000800054000004003e00002a000dc00008c0000), (0x5000050000a0000a, 0x3c00002800054000004003e00002a0005c00000c0000)]
def data := transportedBounds tableWord 3 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape2.lower (by decide +kernel)
end Shape2Images

namespace Shape3

def m : Nat := 0x11442288
def g : Nat := 0x1442200
def stock : List Nat := [0x2288, 0x440088, 0x1040208]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0xa2) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xed005746009f004879bf00) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 13 6 (fun k => 0x3490000007212000245a000912cc9665a000) i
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

end Shape3

namespace Shape3Images
def records : List (Nat × Nat) := [(0x11442288, 0x1c0000180160000120000003400002401c00000c0000), (0x1020040810200408, 0x15000035003000023000000700000f00280000a80000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape3.lower (by decide +kernel)
end Shape3Images

namespace Shape4

def m : Nat := 0x55005500000
def g : Nat := 0x4004000000
def stock : List Nat := [0x11001100000, 0x5000500000, 0x5500000]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0xa) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x80ac0001000640021e7) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 13 6 (fun k => 0x1a5112a0038002054000813000224c814) i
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

end Shape4

namespace Shape4Images
def records : List (Nat × Nat) := [(0x55005500000, 0x2a02802602400000000000001a018016014000000000000000000000000000000), (0x60600006060, 0x2a02202902100000000000000e00600d005000000000000000000000000000000), (0xcc00cc00000, 0x2602702a02b00000000000001601701a01b000000000000000000000000000000), (0x112211220000, 0x2c02802502100000000000001c018015011000000000000000000000000000000), (0x114411440000, 0x2c02802602200000000000001c018016012000000000000000000000000000000), (0x30c030c00000, 0x2602702c02d00000000000001601701c01d000000000000000000000000000000), (0x11002211002200, 0x3403002502100000000000001c01800d009000000000000000000000000000000), (0x5000a05000a000, 0x2502703403600000000000000d00f01c01e000000000000000000000000000000), (0x101020210102020, 0x3803002902100000000000001c01400d005000000000000000000000000000000), (0x102010210201020, 0x3802803102100000000000001c00c015005000000000000000000000000000000), (0x5000a005000a000, 0x2902b03803a00000000000000d00f01c01e000000000000000000000000000000), (0x50a000050a00000, 0x3103303803a00000000000001501701c01e000000000000000000000000000000), (0x600060060006000, 0x2903902a03a00000000000000d01d00e01e000000000000000000000000000000), (0x1040208010402080, 0x1c03c00d02d000000000000016036007027000000000000000000000000000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape4.lower (by decide +kernel)
end Shape4Images

namespace Shape5

def m : Nat := 0x6006006006000
def g : Nat := 0x2006006004000
def stock : List Nat := [0x2002002002000, 0x6000006000, 0x6006000]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x2c740580008a1) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xd430fd4dec7dd7009300146ae1430000ec00a84e9f8b872e5600937b0e4ec4cd6b0015) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x2013792440243c14653c202f21270000303c0000201f8d247928303400000000193400002017202b212b36342123201b6534000004240007202720233c18402c04280000212f) i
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

end Shape5

namespace Shape5Images
def records : List (Nat × Nat) := [(0x6006006006000, 0x32c4000000000000002694000000000000001a64000000000000000e340000000000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape5.lower (by decide +kernel)
end Shape5Images

namespace Through3
def data : List ReplayBound := ((Shape1Images.data ++ Shape2Images.data) ++ (Shape3Images.data ++ (Shape4Images.data ++ Shape5Images.data)))
theorem sound : KnownBin data := (joinBounds (joinBounds Shape1Images.sound Shape2Images.sound) (joinBounds Shape3Images.sound (joinBounds Shape4Images.sound Shape5Images.sound)))
end Through3

namespace Shape6

def m : Nat := 0xf0f0f0f
def g : Nat := 0x1070707
def stock : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def cuts : List ReplayBound := [priceOn 0xf000f00 4]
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
def records : List (Nat × Nat) := [(0xf0f0f0f, 0x1041041041041041041041041041041041041041041041041041046da6581041044d24501041042ca2481041040c2040), (0xff00ff0, 0x6da6580000005d65540000002ca2480000001c6144), (0xa5a5a5a5, 0x410410410410410410410410410410410410410410410410410417da7580410415d25500410413ca3480410411c2140), (0xff00ff00, 0x20a61a00000024b65b00000030e71e00000034f75f), (0xff000000ff, 0x2082082082082082082082082082082082082082082082082082089e69642082088e28602082081c61442082080c2040), (0xff00ff0000, 0x9e69640000008e28600000005d65540000004d2450), (0xaaaa55550000, 0x4216290000004a36ab00000052572d0000005a77af), (0x330033cc00cc00, 0x82128b00000092538f000000c3169b000000d3579f), (0x55005555005500, 0x79c698000000db4cb000000038c2880000009a48a0), (0x5500aa005500aa, 0x9f69740000008f28700000001d61540000000d2050), (0xcc003300cc0033, 0x82082082082082082082082082082082082082082082082082082df6964082082cf28600820825d61440820824d2040), (0xf0000f00f0000f, 0x104104104104104104104104104104104104104104104104104104df6d741041048e28601041045d65541041040c2040), (0x303c0c00303c0c0, 0x41118700000061938f000000c319a7000000e39baf), (0x50505050a0a0a0a, 0x6fa6780000004f24700000002ea2680000000e2060), (0x5050505a0a0a0a0, 0x7fa7780000005f25700000003ea3680000001e2160), (0x606060606060606, 0xe71a61000000eb2aa2000000651241000000692282), (0xa0a0a0a50505050, 0x1213290000001a33ab0000005317390000005b37bb), (0xa0a50500a0a5050, 0x11119300000031939b0000009319b3000000b39bbb), (0xc0c0c0c03030303, 0x82082082082082082082082082082082082082082082082082082efa658082082cf2450082082aea2480820828e2040), (0xf0000f00f0000f0, 0x10518700000061969b0000009259a7000000e39ebb), (0xff000000ff00000, 0x51559700000061969b000000d35db7000000e39ebb), (0x1111222244448888, 0xc21e2900000048368b000000d25f2d00000058778f), (0x1212121212121212, 0xe71a61000000f34b24000000651241000000714304), (0x1212121248484848, 0x921b2900000018338b000000d31f3900000059379b), (0x2222222244444444, 0xa12a90000001a53ad0000004b16b90000005b57bd), (0x3003300330033003, 0x82082082082082082082082082082082082082082082082082082f71b61082082f30b20082082751341082082710300), (0x30033003c00cc00c, 0x821b2d00000008338f000000c31f3d00000049379f), (0x3030030330300303, 0x82082082082082082082082082082082082082082082082082082f69d61082082f28d20082082749541082082708500), (0x3030303003030303, 0x82082082082082082082082082082082082082082082082082082f7c658082082d74450082082b6c248082082964040), (0x3030c0c003030c0c, 0x411d350000000839a7000000619f3d00000028bbaf), (0x33000033cc0000cc, 0x821e3900000008369b000000925f3d00000018779f), (0x4242424242424242, 0x4986900000018e9ae000000459c7900000059edbe), (0x5555555500000000, 0xfbceb8000000db4cb0000000bacaa80000009a48a0), (0xa0a05050a0a05050, 0x11519700000031d39f0000009359b7000000b3dbbf), (0xc3c30000c3c30000, 0x41159700000061979f000000c31db7000000e39fbf), (0xcc00cc0033003300, 0x22a63a00000026b67b00000032e73e00000036f77f), (0xcc33cc3300000000, 0x821aab000000925baf000000c31ebb000000d35fbf), (0xcccc000033330000, 0x43263a00000047367b00000053673e00000057777f), (0xcccc333300000000, 0x821cb3000000925db7000000a29ebb000000b2dfbf), (0xf0f00f0f00000000, 0x821d350000008a3db7000000a29f3d000000aabfbf)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape6.lower (by decide +kernel)
end Shape6Images

namespace Shape7

def m : Nat := 0xf0ff0f0
def g : Nat := 0x1073070
def stock : List Nat := [0x5055050, 0x3033030, 0xf0f0, 0xf00f0]
def cuts : List ReplayBound := [priceOn 0xf0f0000 4]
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

end Shape7

namespace Shape7Images
def records : List (Nat × Nat) := [(0xf0ff0f0, 0x6da6580000004d24503ce34c0000001c6144000000), (0xaaaa5555, 0x410410410410410410410410410410410410410410410410410417dd38c0410415d51846d92880410414d1080041041), (0xc3c3c3c3, 0x820820820820820820820820820820820820820820820820820827de6580820825d64503ce2480820821c6040082082), (0xff0000ff, 0x20820820820820820820820820820820820820820820820820820800161920820808369b10571d20820818779f208208), (0xffff0000, 0x41161900000049369b51571d00000059779f000000), (0xff0000ff00, 0x9e69640000008e28603ce34c0000002ca248000000), (0xf0f0f0f0000, 0x6d96980000004d1490ae9aa80000008e18a0000000), (0xff000000ff0, 0x9e59a40000001c5184ae9aa80000002c9288000000), (0x3333cccc0000, 0x812853000000a1aa5b916957000000b1eb5f000000), (0x33cc000033cc, 0x9ed9ac0000001cd18c8e98a80000000c9088000000), (0x55aa000055aa, 0x9ee96c0000008ea8681ce14c0000000ca048000000), (0xaa550000aa55, 0x41041041041041041041041041041041041041041041041041041bed9a40410413cd184ae98a00410412c9080041041), (0xc3c3c3c30000, 0x41159700000061979f8219a7000000a29baf000000), (0xcc330000cc33, 0x82082082082082082082082082082082082082082082082082082bee964082082aea8603ce1440820822ca040082082), (0xf00f0000f00f, 0x104104104104104104104104104104104104104104104104104104beeb6c1041048e28603ce34c1041040c2040104104), (0xf0f00000f0f0, 0x1051870000009259a730d38f000000b2dbaf000000), (0xff00000000ff, 0x208208208208208208208208208208208208208208208208208208bedbac2082081c5184ae9aa82082080c1080208208), (0xff0000ff0000, 0xbedbac0000005d5594ae9aa80000004d1490000000), (0xffff00000000, 0x822863000000926967a2aa6b000000b2eb6f000000), (0xf000f0f000f00, 0x6d96980000002c9288cf1cb00000008e18a0000000), (0xf00f0000f00f0, 0x9e59a40000001c5184cf1cb00000004d1490000000), (0x3300cc003300cc, 0x9f59b40000001d51948f18b00000000d1090000000), (0x55aa000055aa00, 0xbeddb40000003cd594ae9cb00000002c9490000000), (0x5a005a005a005a, 0xcf6c740000004d64548e68640000000c6044000000), (0xaa005500aa0055, 0x41041041041041041041041041041041041041041041041041041df59a40410415d5184cf18a00410414d1080041041), (0xc300c300c300c3, 0x82082082082082082082082082082082082082082082082082082df6c700820825d64509e68600820821c6040082082), (0xcc330000cc3300, 0xdeddac0000005cd58cce9ca80000004c9488000000), (0xf0000ff0000f00, 0x821d350000008a3db720971d00000028b79f000000), (0xf00f0000f00f00, 0xdf5db40000005d5594ae9aa80000002c9288000000), (0xf0f00000f0f000, 0x515597000000d35db730d38f000000b2dbaf000000), (0xff000000ff0000, 0xdf5db40000005d5594cf1cb00000004d1490000000), (0xff00ff00000000, 0x822863000000926967c32c73000000d36d77000000), (0x3c003c003c003c0, 0x206247000000a26a67616657000000e36e77000000), (0x5050a0a05050a0a, 0xafaa780000008f28702da2580000000d2050000000), (0x50a050a050a050a, 0xcfac780000008ea8684da4580000000ca048000000), (0x5500aa005500aa0, 0x505587000000d25da760968b000000e29eab000000), (0xa500a500a500a50, 0x10624b000000926a6b51665b000000d36e7b000000), (0xc030c030c030c03, 0x82082082082082082082082082082082082082082082082082082efac70082082aea8606da4500820822ca040082082), (0xc0c03030c0c0303, 0x82082082082082082082082082082082082082082082082082082efaa68082082cf28606da2480820824d2040082082), (0xf000f00000f000f, 0x104104104104104104104104104104104104104104104104104104ef9eb81041044d1490ae9aa81041040c1080104104), (0xf000f0000f000f0, 0xef9eb80000005d5594ae9aa80000001c5184000000), (0xf000f000f000f00, 0x20a24b00000061a65ba2aa6b000000e3ae7b000000), (0xf0f00000f0f0000, 0x41245300000061a65bc32c73000000e3ae7b000000), (0x2222222222222222, 0x49869000000459c7914d96d00000055dd7d000000), (0x3300003333000033, 0x82082082082082082082082082082082082082082082082082082f7c964082082e7886075c144082082658040082082), (0x5500005555000055, 0x41041041041041041041041041041041041041041041041041041fbc9a4041041eb88a079c184041041698080041041), (0x5500aa00005500aa, 0x401e29000000483eab505f2d000000587faf000000), (0x5555000055550000, 0xfbcdb4000000eb8cb079c594000000698490000000), (0x5a005a00005a005a, 0x101b29000000183bab511f39000000593fbb000000), (0x6060060660600606, 0xf75a61000000755241fb6aa2000000796282000000), (0x8241824182418241, 0x4104104104104104104104104104104104104104104104104104100624f041041826a6f41665f041041c36e7f041041), (0x8844221188442211, 0x41041041041041041041041041041041041041041041041041041fedda40410417cd584ee9ca00410416c9480041041), (0x8888222244441111, 0x4104104104104104104104104104104104104104104104104104101287304104121aa7b11697704104131eb7f041041), (0xa050a050a050a050, 0x10634f000000926b6f51675f000000d36f7f000000), (0xa0a00a0a50500505, 0x4104104104104104104104104104104104104104104104104104101487504104121ca7d0968f704104129eaff041041), (0xa500a500a500a500, 0x20a34f00000061a75fa2ab6f000000e3af7f000000), (0xa5a50000a5a50000, 0x41255700000061a75fc32d77000000e3af7f000000), (0xaa00550000aa0055, 0x41041041041041041041041041041041041041041041041041041ffdbac0410415d5184ef9aa80410414d1080041041), (0xc00c3003c00c3003, 0x82082082082082082082082082082082082082082082082082082ffeb6c082082cf28607de34c0820824d2040082082), (0xc0c03030c0c03030, 0x105597000000925db730d79f000000b2dfbf000000), (0xf000f000000f000f, 0x104104104104104104104104104104104104104104104104104104001b2d104104083baf411f3d104104493fbf104104), (0xf000f00000f000f0, 0x105b2d000000187baf515f3d000000597fbf000000), (0xf0f0000000000f0f, 0x104104104104104104104104104104104104104104104104104104001d35104104083db7209f3d10410428bfbf104104), (0xff000000000000ff, 0x208208208208208208208208208208208208208208208208208208001e39208208083ebb105f3d208208187fbf208208), (0xff00000000ff0000, 0x411e39000000493ebb515f3d000000597fbf000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape7.lower (by decide +kernel)
end Shape7Images

namespace Shape8

def m : Nat := 0x3333cccc
def g : Nat := 0x1330444
def stock : List Nat := [0x11114444, 0xcccc, 0x3030c0c, 0x3300cc]
def cuts : List ReplayBound := [priceOn 0x303c0c0 4]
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

end Shape8

namespace Shape8Images
def records : List (Nat × Nat) := [(0x3333cccc, 0x75c0006580005540004503ce0002ca0001c60000c2000), (0x5a5a5a5a, 0x79c00038c0005940001846d90002c90004d10000c1000), (0xf0f0f0f0, 0x79c00038c0005940001847dd0003cd0005d50001c5000), (0xff000000ff00, 0x30d000b2d00038f000baf209000a2900028b000aab000), (0xaa550000aa5500, 0x315000b35000397000bb7211000a31000293000ab3000), (0x5a005a005a005a0, 0x615000e35000697000eb7205000a25000287000aa7000), (0x3300330033003300, 0x30d000b2d00071d000f3d209000a29000619000e39000), (0x3333000033330000, 0x515000d3500071d000f3d411000c31000619000e39000), (0x4444444444444444, 0x496000cb600069e000ebe0860008a600028e000aae000), (0x5050505050505050, 0x516000d3600071e000f3e10600092600030e000b2e000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape8.lower (by decide +kernel)
end Shape8Images

namespace Shape9

def m : Nat := 0x33cc33cc
def g : Nat := 0x1443344
def stock : List Nat := [0x11441144, 0xcc00cc, 0x30c030c, 0x33cc]
def cuts : List ReplayBound := [priceOn 0x11442288 4]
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

end Shape9

namespace Shape9Images
def records : List (Nat × Nat) := [(0x33cc33cc, 0x75c0006585d60004d200000034c0002481c60000c2000), (0x5555aaaa, 0x79c0006983cd0002c90000005940004901c50000c1000), (0x660066006600660, 0x2aa0002691a60001650000006ba0006795b6000575000), (0x50a0050a50a0050a, 0x5500087521c000a3c0000000d70008f729e000abe000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape9.lower (by decide +kernel)
end Shape9Images

namespace Shape10

def m : Nat := 0x55555555
def g : Nat := 0x1551555
def stock : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def cuts : List ReplayBound := [priceOn 0x55005500 4]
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
def records : List (Nat × Nat) := [(0x55555555, 0x4104104104104104104104104104104104104104104104105e05c05a05805605405205004e04c04a048046044042040), (0xff00ff000000, 0x2802a02c02e02902b02d02f01801a01c01e01901b01d01f), (0xff0000ff000000, 0x3003203403603103303503701801a01c01e01901b01d01f), (0x303030303030303, 0x820820820820820820820820820820820820820820820820b90b10a90a10b80b00a80a0099091089081098090088080), (0x505050550505050, 0x1e01c03a03801601403203000e00c02a028006004022020), (0xa0a0a0a0a0a0a0a, 0x100901101900300b01301b02102903103902302b03303b), (0xa0a0a0aa0a0a0a0, 0x502100d02900702300f02b01503101d03901703301f03b), (0x1111111144444444, 0x1e03c01a03801603401203000e02c00a028006024002020), (0x1212484812124848, 0x1401100600301c01900e00b03403102602303c03902e02b), (0x3030c0c03030c0c0, 0x1401500600701c01d00e00f03403502602703c03d02e02f), (0x33003300cc00cc00, 0x2800a02c00e02900b02d00f03801a03c01e03901b03d01f), (0x5500550000550055, 0x4104104104104104104104104104104104104104104104107e07c07a07805605405205006e06c06a068046044042040), (0x5a5a00005a5a0000, 0x1401101601301c01901e01b03403103603303c03903e03b), (0x5a5a5a5a00000000, 0x2402102c02902602302e02b03403103c03903603303e03b), (0x6666666600000000, 0x2202102a02902602502e02d03203103a03903603503e03d), (0x8282828282828282, 0x100901101900700f01701f02102903103902702f03703f), (0xa00aa00aa00aa00a, 0x100d01101d00300f01301f02102d03103d02302f03303f), (0xa0a00a0aa0a00a0a, 0x101500901d00301700b01f02103502903d02303702b03f), (0xaa00aa0055005500, 0x800a00c00e02902b02d02f01801a01c01e03903b03d03f), (0xcccc00000000cccc, 0x200600a00e00300700b00f03203603a03e03303703b03f), (0xf00000f0f00000f0, 0x400500600701c01d01e01f02402502602703c03d03e03f), (0xf0f00000f0f00000, 0x1401501601701c01d01e01f03403503603703c03d03e03f), (0xff00ff0000000000, 0x2802a02c02e02902b02d02f03803a03c03e03903b03d03f), (0xffff000000000000, 0x3003203403603103303503703803a03c03e03903b03d03f)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape10.lower (by decide +kernel)
end Shape10Images

namespace Shape11

def m : Nat := 0x55aa55aa
def g : Nat := 0x1221522
def stock : List Nat := [0xaa00aa, 0x11221122, 0x50a050a, 0x55aa]
def cuts : List ReplayBound := [priceOn 0x55005500 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x8008002b) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xa35cd51800edec00b8f745b7b0fa2498007bbaa80b00daa98f2afb49009f00be620083) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x7424414c682f6a330000214c682b00006a3f000f81244240802885243024303c00006823424c683749340000204c68336a3b303480246a370000683b00006827683f00002040) i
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

end Shape11

namespace Shape11Images
def records : List (Nat × Nat) := [(0x55aa55aa, 0x1e01c01a0185c05404c044000e00c00a0081c01400c0040), (0xa5a5a5a50000, 0x1f01a01d018bc0a80b40a000170120150109c0880940800), (0xcc33cc330000, 0x2f02502e0247c054078050002b02102a0206c0440680400), (0xa500a5a500a500, 0x1f01a01d018dc0c80d40c0000f00a00d0089c0880940800), (0xcc0033cc003300, 0x370250360247c03407803000330210320206c0240680200), (0x30c30c0030c30c0, 0x2702602d02ccc0c80e40e0000700600d00c4c0480640600), (0x3300cc003300cc0, 0x27026035034ac0a80e40e000070060150142c0280640600), (0x50550500a0aa0a0, 0x1b01903a0383c0340b80b000130110320301c0140980900), (0x55005500aa00aa0, 0x1b01903a0385c0540d80d0000b00902a0281c0140980900), (0xa05a0500a05a050, 0x2f02602d024ec0c80e40c0000f00600d0046c0480640400), (0xa0a0505a0a05050, 0x1f00e01d00cec0a80e40a00017006015004cc0880c40800), (0xaa005500aa00550, 0x37026035024ec0a80e40a000170060150046c0280640200), (0xc030c03c030c030, 0x3b03103a0307c054078050002b02102a0203c0140380100), (0xc0cc0c003033030, 0x3b01903a018bc0340b803000330110320109c0140980100), (0xcc00cc003300330, 0x3b01903a018dc0540d8050002b00902a0089c0140980100), (0x4444888811112222, 0x3e01c03a018bc0340ac02400360140320109c01408c0040), (0x4488448811221122, 0x3e01c03a018dc0540cc044002e00c02a0089c01408c0040), (0x5500550000aa00aa, 0x3e03c03a0385c05404c044002e02c02a0281c01400c0040), (0x555500000000aaaa, 0x3e03c03a0383c03402c02400360340320301c01400c0040), (0x6006600660066006, 0x3d03102d021f80c80b8088001d01100d001780480380080), (0x6666000000006666, 0x3e00e03a00af40340e40240036006032002d40140c40040)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape11.lower (by decide +kernel)
end Shape11Images

namespace Shape12

def m : Nat := 0xffff000000
def g : Nat := 0x1701000000
def stock : List Nat := [0x5555000000, 0x3333000000, 0xf0f000000, 0xff000000]
def cuts : List ReplayBound := [priceOn 0x3333000000 4, priceOn 0x5555000000 4, priceOn 0xff00000000 4, priceOn 0xf0f000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x40a6021011c200e) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x482b6b100000d0eaf827c87b7f9c488a0a00f3d2c48c00e11cc2d4284fcc70507b558400753700004aa40e0e00ca005162e68de700) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x87412d29853e713c000000002c25281f6d42b932282f5a41ad29b93eac4eba4221300000b94e6f4229336c150000ae42ae4eb94229235941ba32b14c5a39283fb84eaf4255400000ad316e4200000000792843402a33000f0000b83e00006d4e841559399e40b4140000) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 53 15 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 53 states address
def preferred (i : Nat) : Nat := pagedUnpackF 2 6 (fun k => 0xa4004050c08055200000000) i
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

end Shape12

namespace Shape12Images
def records : List (Nat × Nat) := [(0xffff000000, 0x9e69648e28607de75c6da658000000000000000000000000000000000000), (0xaa00aa55005500, 0x9ce94c8ca848dded5ccdac58000000000000000000000000000000000000), (0x1122112244884488, 0x1ce96c0ca8685ded7c4dac78000000000000000000000000000000000000), (0x5555000000005555, 0x41041041041041041041041041041041041c32d36e3af3e00210620a30e041041041041041041041041041041041041), (0x5555aaaa00000000, 0x9f69748f2870bfeb7cafaa78000000000000000000000000000000000000), (0x55aa55aa00000000, 0x9ee96c8ea868dfed7ccfac78000000000000000000000000000000000000), (0xf000f0000f000f00, 0xbeeb6c2ca248ffef7c6da658000000000000000000000000000000000000), (0xf0f000000f0f0000, 0xdf6d744d2450ffef7c6da658000000000000000000000000000000000000), (0xff0000ff00000000, 0x9e69648e2860ffef7cefae78000000000000000000000000000000000000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape12.lower (by decide +kernel)
end Shape12Images

namespace Shape13

def m : Nat := 0xf0f0000f0f0
def g : Nat := 0x50700003070
def stock : List Nat := [0x50500005050, 0x30300003030, 0xf0f0, 0xf000000f0]
def cuts : List ReplayBound := [priceOn 0xf000000f000 3]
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
def tags (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x4d) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0xf) i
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

end Shape13

namespace Shape13Images
def records : List (Nat × Nat) := [(0xf0f0000f0f0, 0xaeaa680000008e28600000000000000000000000003ce34c0000001c6144000000), (0x333333330000, 0xb6c964000000a6886000000000000000000000000075c554000000658450000000), (0x666600006666, 0xbaa38a0000009a2182000000000000000000000000b69349000000961141000000), (0x33003333003300, 0xd74964000000c7086000000000000000000000000075c34c000000658248000000), (0xf0f0000f0f00000, 0xc31e39000000cb3ebb00000000000000000000000051571d00000059779f000000), (0x30c0030c30c0030c, 0x835970000008a3db700000000000000000000000020971d000000a29f3d000000), (0x50500a0a50500a0a, 0x4324b000000863a6b00000000000000000000000051671e000000d36f3e000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape13.lower (by decide +kernel)
end Shape13Images

namespace Shape14

def m : Nat := 0xff00ff00000
def g : Nat := 0x51001700000
def stock : List Nat := [0x55005500000, 0x33003300000, 0xf000f00000, 0xff00000]
def cuts : List ReplayBound := [priceOn 0xff00000 4, priceOn 0xf000f00000 4, priceOn 0xcc00cc00000 4, priceOn 0x55005500000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x180344c5a00060) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xdb7c42e700cb00bc94e8cd9501eb0448b60000f9847bb4a28c00490048cf75c60300ed369a6500bb) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x74197042814272390000112b0000804e10134c2e2a381133102b4c36803a7536823a0000000040342c3910338d428242804200002d390000702e123f813a8d4e734e0000704e8036000f8c1900008f4e) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 40 11 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 40 states address
def preferred (i : Nat) : Nat := pagedUnpackF 2 6 (fun k => 0x4100122000080260801) i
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

end Shape14

namespace Shape14Images
def records : List (Nat × Nat) := [(0xff00ff00000, 0xaeaa689e69640000000000006da6585d6554000000000000000000000000000000), (0x55aa55aa0000, 0x5d54d179c6980000000000009e58e1bacaa8000000000000000000000000000000), (0x5500aa5500aa00, 0x3cd2c979c6980000000000009e58e1db4cb0000000000000000000000000000000), (0x50a050a50a050a0, 0x5d51c579c38c000000000000cf18e1eb8aa8000000000000000000000000000000), (0x606060660606060, 0x18e59e14d55d0000000000008aacba869c79000000000000000000000000000000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape14.lower (by decide +kernel)
end Shape14Images

namespace Shape15

def m : Nat := 0x33330000cccc
def g : Nat := 0x111300000444
def stock : List Nat := [0x111100004444, 0xcccc, 0x30300000c0c, 0x33000000cc]
def cuts : List ReplayBound := [priceOn 0x330000cc00 4, priceOn 0x3030000c0c0 4, priceOn 0x30030000c00c 4, priceOn 0x112200004488 4, priceOn 0x121200004848 4, priceOn 0x222200004444 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x840) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x2d8c00cb2e96a800fa00295592fb6b1f0000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 13 6 (fun k => 0x2277033000407e24723f893800205600089fc06e477037007c0bc000000) i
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

end Shape15

namespace Shape15Images
def records : List (Nat × Nat) := [(0x33330000cccc, 0xb6c000a680009640008600000000000000000000000003ce0002ca0001c60000c2000), (0x5a5a00005a5a, 0xbac0009a400038c000184000000000000000000000000ae90008e10002c90000c1000), (0xaaaa00005555, 0x41041041041041041041041041b4c041a48041944041840041041041041041041041041bce041aca0419c60418c2041), (0xc3c30000c3c3, 0x82082082082082082082082082ba80829a0082388082180082082082082082082082082be90829e10823c90821c1082), (0x30303030c0c0c0c, 0xe78000c70000a680008600000000000000000000000006da0004d20002ca0000c2000), (0xa0a0a0a05050505, 0x41041041041041041041041041e58041c50041a48041840041041041041041041041041eda041cd2041aca0418c2041), (0xf0f0f0f00000000, 0xe78000c70000a68000860000000000000000000000000efa000cf2000aea0008e2000), (0x2222222211111111, 0x41041041041041041041041041e58041c50041a48041840041041041041041041041041f5c041d54041b4c041944041), (0x3333333300000000, 0xe78000c70000a68000860000000000000000000000000f7c000d74000b6c000964000), (0x4141828241418282, 0xfb8000db0000798000590000000000000000000000000be90009e10003c90001c1000), (0x4848121248481212, 0xfac000da400078c000584000000000000000000000000ee9000ce10006c90004c1000), (0xa0500a05a0500a05, 0x41041041041041041041041041f74041a60041754041240041041041041041041041041ff6041ae20417d60412c2041), (0xc0c00303c0c00303, 0x82082082082082082082082082fa8082da0082788082580082082082082082082082082fe9082de10827c90825c1082)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape15.lower (by decide +kernel)
end Shape15Images

namespace Shape16

def m : Nat := 0x33cc33cc0000
def g : Nat := 0x110401440000
def stock : List Nat := [0x114411440000, 0xcc00cc0000, 0x30c030c0000, 0x33cc0000]
def cuts : List ReplayBound := [priceOn 0x30c030c00000 4]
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

end Shape16

namespace Shape16Images
def records : List (Nat × Nat) := [(0x33cc33cc0000, 0xb6c000a689e60008e200000075c0006585d60004d2000000000000000000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape16.lower (by decide +kernel)
end Shape16Images

namespace Shape17

def m : Nat := 0x555555550000
def g : Nat := 0x151501550000
def stock : List Nat := [0x111111110000, 0x50505050000, 0x5500550000, 0x55550000]
def cuts : List ReplayBound := [priceOn 0x550055000000 4, priceOn 0x5555000000 4, priceOn 0x444444440000 3, priceOn 0x505050500000 3]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x91701) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x369a00d2003223201e80d1a79e00203fb6c20000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0x187691100002d2a000110d061bd034184e306471b8c2b5a4c000169d2d363048003c0000000) i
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

end Shape17

namespace Shape17Images
def records : List (Nat × Nat) := [(0x555555550000, 0x2e02c02a02802602402202001e01c01a018016014012010000000000000000000000000), (0xf0f0f0f00000, 0x2402502602702c02d02e02f01401501601701c01d01e01f000000000000000000000000), (0x303030330303030, 0x1d01500d00501c01400c004039031029021038030028020000000000000000000000000), (0xf000f00f000f000, 0xc00e01c01e00d00f01d01f02802a03803a02902b03903b000000000000000000000000), (0x1111222211112222, 0x3c03803403001c01801401002d02902502100d009005001000000000000000000000000), (0x1122112211221122, 0x3c03802c02801c01800c008035031025021015011005001000000000000000000000000), (0x1248124812481248, 0x600302602301601303603300c00902c02901c01903c039000000000000000000000000), (0x30c030c030c030c0, 0x600702602701601703603700c00d02c02d01c01d03c03d000000000000000000000000), (0x5050a0a05050a0a0, 0x500702502700d00f02d02f01401603403601c01e03c03e000000000000000000000000)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape17.lower (by decide +kernel)
end Shape17Images

namespace Shape18

def m : Nat := 0xcccccccc0000
def g : Nat := 0x40400440000
def stock : List Nat := [0x444444440000, 0xc0c0c0c0000, 0xcc00cc0000, 0xcccc0000]
def cuts : List ReplayBound := [priceOn 0xcc00cc00000 4]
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

end Shape18

namespace Shape18Images
def records : List (Nat × Nat) := [(0xcccccccc0000, 0xbee000aea0009e60008e20007de0006da0005d60004d2000000000000000000000000000), (0xcc00cc00cc00cc0, 0xefa000aea0006da0002ca000df60009e60005d60001c6000000000000000000000000000), (0x1144114411441144, 0x20c00061c000a2c000e3c0000860004960008a6000cb6000000000000000000000000000), (0x50a050a050a050a0, 0xfbc000bac00079c00038c000df50009e50005d50001c5000000000000000000000000000), (0x5500aa005500aa00, 0xfbc000eb800079c000698000bed000ae90003cd0002c9000000000000000000000000000), (0x55aa000055aa0000, 0xfbc000eb800079c000698000df5000cf10005d50004d1000000000000000000000000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape18.lower (by decide +kernel)
end Shape18Images

namespace Shape19

def m : Nat := 0xf0f000000f0f
def g : Nat := 0x101000000707
def stock : List Nat := [0x505000000505, 0x303000000303, 0xf0f, 0xf00000000f]
def cuts : List ReplayBound := [priceOn 0xf00000000f 4]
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

end Shape19

namespace Shape19Images
def records : List (Nat × Nat) := [(0xf0f000000f0f, 0x104104104104104104104104beeb6c1041049e69641041041041041041041041041041041041042ca2481041040c2040), (0xf000f000f000f0, 0xdf6d740000009e69640000000000000000000000000000000000005d65540000001c6144)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape19.lower (by decide +kernel)
end Shape19Images

namespace Shape20

def m : Nat := 0xf00f00f00f000
def g : Nat := 0x5001001003000
def stock : List Nat := [0x5005005005000, 0x3003003003000, 0xf00000f000, 0xf00f000]
def cuts : List ReplayBound := [priceOn 0x6006006006000 5]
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

end Shape20

namespace Shape20Images
def records : List (Nat × Nat) := [(0xf00f00f00f000, 0xcf2c700000000000009e69640000000000006da6580000000000003ce34c000000000000000000), (0x66006666006600, 0xdb29a2000000000000d7196100000000000079a38a000000000000759349000000000000000000), (0x606606006066060, 0xeb2692000000000000e71651000000000000ba6386000000000000b65345000000000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape20.lower (by decide +kernel)
end Shape20Images

namespace Shape21

def m : Nat := 0x5050a0a5050a0a0
def g : Nat := 0x105000200502020
def stock : List Nat := [0xa0a0000a0a0, 0x101020210102020, 0x5050a0a0, 0x5000a005000a0]
def cuts : List ReplayBound := [priceOn 0x101020210102020 4, priceOn 0x5000a005000a000 4, priceOn 0x5050a0a00000000 4, priceOn 0x5000a00005000a0 4, priceOn 0x5050a0a0 3, priceOn 0x404080810102020 3, priceOn 0x5000a5000a000 3, priceOn 0x101020240408080 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0xf10e6057c2111f911252028c803850268801) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0xf8728e00f9e9e244008c01eb86006900e3ab5c3f095b0003a95cb3fc8ff87a00001c00443ccc18e6c4e43a15eb20c00862f0d1df3b852f5a469ccf1da82f00d0 0x63009549790000220043d55fad7b3236fe183d97257c2200cb5d2137be3e0b00edbe19c0)) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 17 6 (fun k => (pickBlockF k 1 0x78991d53b22480000280a86901169c113f00004ed3422665023a60b80002828000003aa150090a4672541a2195349c00001c241098884967c6a6d34a692b49028a4e000000003c0480001452b780f494e6882f2535c9265b13116846a3aa213034e44685643035212c4ae4c6b6c240a9b0553a726d894ca213940cca07f441fa215518fc00008929 0x61f00000a05e52328218800000000213d0000030c9604d4c27789f5d9321c6ab127069ad10f8a47c000fa615d14fe8a660000731a5306c3e99443f45275a056729a0000971a530c47a98103e)) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 100 29 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 100 states address
def preferred (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => (pickBlockF k 1 0x4104600802a5406c0008001114006328a30d4064a603 0x63000414000880200000a018000)) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 100 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 100 → node i = true :=
  (joinChecks (certBlock block0) (certBlock block1))
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 100) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape21

namespace Shape21Images
def records : List (Nat × Nat) := [(0x5050a0a5050a0a0, 0x3a038000000032030000000ac0a400000008c084001e01c0000000160140000003c03400000001c0140000000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape21.lower (by decide +kernel)
end Shape21Images

namespace Shape22

def m : Nat := 0x1144228811442288
def g : Nat := 0x104000001442200
def stock : List Nat := [0x228800002288, 0x44008800440088, 0x104020801040208, 0x11442288]
def cuts : List ReplayBound := [priceOn 0x1040208010402080 4, priceOn 0x11442288 4, priceOn 0x140028001400280 4, priceOn 0x1100220011002200 3]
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
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x30) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x4b001e0e8a00f800) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 13 6 (fun k => 0x7800106112b893800226a000) i
def forest := unpackIndexedForestF stateCodes 9
def address := addressOf 0 9 2 shifts tags
def states := dagTraceF m stock 5 forest
def reference := checkedAddress 9 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 9 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 9 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 6 :=
  lowerFromAddresses (forest := forest) (fuel := 5) (count := 9) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape22

namespace Shape22Images
def records : List (Nat × Nat) := [(0x1144228811442288, 0x3c000038036000032000000b40000a409c00008c000000001c0000180160000120000003400002401c00000c0000)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape22.lower (by decide +kernel)
end Shape22Images

namespace Through4
def data : List ReplayBound := ((((Shape6Images.data ++ Shape7Images.data) ++ (Shape8Images.data ++ Shape9Images.data)) ++ ((Shape10Images.data ++ Shape11Images.data) ++ (Shape12Images.data ++ (Shape13Images.data ++ Shape14Images.data)))) ++ (((Shape15Images.data ++ Shape16Images.data) ++ (Shape17Images.data ++ Shape18Images.data)) ++ ((Shape19Images.data ++ Shape20Images.data) ++ (Shape21Images.data ++ (Shape22Images.data ++ Through3.data)))))
theorem sound : KnownBin data := (joinBounds (joinBounds (joinBounds (joinBounds Shape6Images.sound Shape7Images.sound) (joinBounds Shape8Images.sound Shape9Images.sound)) (joinBounds (joinBounds Shape10Images.sound Shape11Images.sound) (joinBounds Shape12Images.sound (joinBounds Shape13Images.sound Shape14Images.sound)))) (joinBounds (joinBounds (joinBounds Shape15Images.sound Shape16Images.sound) (joinBounds Shape17Images.sound Shape18Images.sound)) (joinBounds (joinBounds Shape19Images.sound Shape20Images.sound) (joinBounds Shape21Images.sound (joinBounds Shape22Images.sound Through3.sound)))))
end Through4

namespace Shape23

def m : Nat := 0xffffffff
def g : Nat := 0x1773777
def stock : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def cuts : List ReplayBound := [priceOn 0x55555555 5, priceOn 0xff00ff00 5, priceOn 0xffff0000 5, priceOn 0x55aa55aa 6, priceOn 0xff00ff0 5, priceOn 0xff0000ff 5, priceOn 0xf0f0f0f 5, priceOn 0xf0ff0f0 5, priceOn 0xc3c3c3c3 5]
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
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xa800) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x3e0) i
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

end Shape23

namespace Shape23Images
def records : List (Nat × Nat) := [(0xffffffff, 0x8208208208208208208208208208208208208208208208207de75c6da6585d65544d24503ce34c2ca2481c61440c2040), (0xf00ff00ff00ff00f, 0x10410410410410410410410410410410410410410410410400130d821b2d08338f8a3baf41171dc31f3d49379fcb3fbf)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape23.lower (by decide +kernel)
end Shape23Images

namespace Shape24

def m : Nat := 0xffff0000ffff
def g : Nat := 0x151700003777
def stock : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def cuts : List ReplayBound := [priceOn 0x666600006666 5, priceOn 0xaaaa00005555 6, priceOn 0xc3c30000c3c3 6, priceOn 0x33330000cccc 6, priceOn 0xffff00000000 5, priceOn 0x5a5a00005a5a 6, priceOn 0xff000000ff 5, priceOn 0xf0f00000f0f0 5, priceOn 0xaa550000aa55 5, priceOn 0x33cc000033cc 5, priceOn 0xcc330000cc33 5, priceOn 0xf0000000f0 4, priceOn 0xff000000ff00 4, priceOn 0xf0f0000f0f0 5, priceOn 0x55aa000055aa 5, priceOn 0xff0000ff00 5, priceOn 0xff00000000ff 5, priceOn 0xff00000000 4, priceOn 0x55aa00000000 4, priceOn 0xf00f0000f00f 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0xa308e9394071c48208400) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x6f74331528cc0073f2aaf163a7003dbf35085337989700afbc0094004300008ee0ba866277bb3b61c8648134008a00d26404fcacfd3e007fd9132a) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 17 6 (fun k => 0x62d1506a3984e000fe64c386960000da2f7009e12bdc24f44a720d340001095639ad6e93b30ac8345e099e691b746c000044a370d3c0001c13b00003254000000000e1a1f00fce8bdc347a0ab1d149c69ce35e6dad7050dc271c14be02380003846e0000a8102651b68badb56e4104691682bc0000cd2f6c0d4e6ac994e) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 59 17 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 59 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x31364000d05000000119300000900000300520008081020030306001f20) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 59 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 59 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 59) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape24

namespace Shape24Images
def records : List (Nat × Nat) := [(0xffff0000ffff, 0x410410410410410410410410beeb6caeaa689e69648e28604104104104104104104104103ce34c2ca2481c61440c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape24.lower (by decide +kernel)
end Shape24Images

namespace Shape25

def m : Nat := 0xffffffff0000
def g : Nat := 0x151701770000
def stock : List Nat := [0x555555550000, 0x333333330000, 0xf0f0f0f0000, 0xff00ff0000, 0xffff0000]
def cuts : List ReplayBound := [priceOn 0x555555550000 6, priceOn 0xf0f0f0f00000 6, priceOn 0x333333330000 5, priceOn 0xffff00000000 5, priceOn 0x55aa55aa0000 7, priceOn 0xffff000000 7, priceOn 0xff00ff00000 7, priceOn 0xcc33cc330000 6, priceOn 0xff00ff000000 5, priceOn 0xffff0000 5, priceOn 0xf0f0f0f0000 5, priceOn 0xff00ff0000 5, priceOn 0xa5a5a5a50000 6, priceOn 0xcc00cc00000 4, priceOn 0x550055000000 4, priceOn 0xff00000000 4, priceOn 0xf000f00000 4, priceOn 0xaaaa55550000 5, priceOn 0x3030c0c0000 4, priceOn 0xff0000ff0000 5, priceOn 0x33cc33cc0000 5, priceOn 0xf0f0000 4, priceOn 0x444444440000 3, priceOn 0xc3c30000 4, priceOn 0xc3c3c3c30000 5, priceOn 0xa0a05050000 4, priceOn 0xcc3300000000 4, priceOn 0x222211110000 4, priceOn 0xa5a50000 4, priceOn 0x112211220000 4, priceOn 0x114411440000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x2f103007be62051d02060862c2000141042) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0x3f4300ba634404f95508690096c1103d67f47459bc6000004398eb61e700d10f7d0000c6950da87f10baf2d06c13b6864e79000000f7579a58562b816f152528 0x9a4fc40be0e8e8a728ef7a59003b950077)) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 18 6 (fun k => (pickBlockF k 1 0x6e179745200000385e4c12a6c5250d0d434f3853140335093c0000060d1eb5d4c14a74524a110384e504dd33524c52e3b5e0000000000007d10345009c3c53748dc0000740ec3c5f9c500000000001345f4c50d401f5013d401b744dcd349500fe234806179412b6e579b3494cd08cc5f00000000000001413f2cd78ca425053d402b5010d614c16d79403b504ccb052 0x16c513314e8044500dd42370c139e05e3217a535132139423f4c4c000004d14d413b00001d037)) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 82 23 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 82 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => (pickBlockF k 1 0x200263002c100120a000001310922002a503409308901200070543360203 0xcd02201525110d70d)) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 82 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 82 → node i = true :=
  (joinChecks (certBlock block0) (certBlock block1))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 82) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape25

namespace Shape25Images
def records : List (Nat × Nat) := [(0xffffffff0000, 0xbeeb6caeaa689e69648e28607de75c6da6585d65544d2450000000000000000000000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape25.lower (by decide +kernel)
end Shape25Images

namespace Shape26

def m : Nat := 0xff00ff00ff00ff
def g : Nat := 0x15001700770077
def stock : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def cuts : List ReplayBound := [priceOn 0xff000000ff0000 5, priceOn 0xff00ff00000000 5, priceOn 0x5a005a005a005a 5, priceOn 0xc300c300c300c3 5, priceOn 0xff000000ff 5, priceOn 0xf0000f00f0000f 5, priceOn 0xf0000000f0 4, priceOn 0xaa005500aa0055 5, priceOn 0xf000f000f000f0 4, priceOn 0x3300cc003300cc 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 2 6 (fun k => 0x8) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x2cdf002a007bc5004a00d9) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0x1b436d3c0006d1c000007e05c0002c340001b4b) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 11 3 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 11 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 11 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 11 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 11) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape26

namespace Shape26Images
def records : List (Nat × Nat) := [(0xff00ff00ff00ff, 0x208208208208df6d74cf2c702082082082089e69648e28602082082082085d65544d24502082082082081c61440c2040)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape26.lower (by decide +kernel)
end Shape26Images

namespace Shape27

def m : Nat := 0xff00ffff00ff00
def g : Nat := 0x15001701003700
def stock : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def cuts : List ReplayBound := [priceOn 0x33003333003300 5, priceOn 0xff00ff00 5, priceOn 0xf000f0f000f00 5, priceOn 0xff00ff00000000 5, priceOn 0xa500a5a500a500 6, priceOn 0xaa00aa55005500 7, priceOn 0x5500aa5500aa00 7, priceOn 0xff0000ff000000 5, priceOn 0xffff000000 7, priceOn 0x55000055000000 4, priceOn 0xcc0033cc003300 6, priceOn 0x55005555005500 5, priceOn 0x55005500 4, priceOn 0x5000a05000a000 4, priceOn 0xff0000ff00 5, priceOn 0x66006666006600 5, priceOn 0xf000f00 4, priceOn 0x30003030003000 3, priceOn 0xf00f00f00f000 5, priceOn 0x6006006006000 5, priceOn 0xff00000000 4, priceOn 0x330000cc00 4, priceOn 0xf000000f00 4, priceOn 0xf0000ff0000f00 5, priceOn 0xcc003300000000 4, priceOn 0xf0f000000 4, priceOn 0xf0000f00000000 4, priceOn 0x11002211002200 4, priceOn 0xf00000000f000 3, priceOn 0x300030c000c00 4, priceOn 0x5500aa00000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 1 0x10048850238226081410000006800810104ae1c38104080010a402250838082160009b000d70a00305010204003780800e0c000010200881 0x200000060d78e046c40d1608480)) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x3c8015c11401d0a0962b3c1a2214da310c130024db0007333c00575f9102ae86981c005d729f57e8b4cbb5f200288014a8124ba078007281d52e066139ae890c098eeb3404015aa8 0xfa4dd42a120000048039015ec56d049b2f16d0846878688005e2b5b2b900b247248001c0004d5469690b5b2f938a7400a71b995d61513361e6003d1444086139f400432bb314400) (pickBlockF k 3 0x3495c887754138ec7d0011cda000a244004c4e95c4a771029888116f8cc36f97c3109660000ad5c0459b38aa824f000aa03003d4aca236a7094202a1c8c482010000062541388094 (pickBlockF k 4 0x80325c8004b015ea79400007289388810e0074bf800a82825d4a193933d12006d0c1ae273d0005a3f48240005c2c8c1e0dd19020569500124e0dc2eb2c4e82560d1085e002d80086 0x36859b4ee07b25283a4c9dc00ec54ad854fb209dce20000078c299280fcbe38)))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 20 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x78034000002cb4970c531a4530383e5683e66a5c440472b8344f0246e94e4413f8794e8793687b43000000934325241000004402f6685c000004c94c603435745f8d3494434f62c531624e000008aa4e6394256b438193444243440272c01466a500000057937000000e14b0b14c0385e87c534413300000258402cb5d6da5e8da44522526034b3f34634a3812a494403b6783463c5370b5e4135e2c13e0e04a 0x57a3b3ec5e0ec5139b492594c00000000004414b1783469c5283a5c5b23f4f24e4424f524537ab4f4615e259402535e6e46065b42000006713f7ab434da4555b4919142254525212b02a44000006d929000005614068b5e252495825e8a94e4f4515705e4413b87b4b000002d24657a37574534424729b4873b595b23b1a24f000006ba5e442378784e7ab4b7ab475d34e000004401f8334b293515225700000) (pickBlockF k 3 0x440430ec5339b53193424c24e3cb4f4434b4125e000003625e4414f000008c4520ec590000045d604423b443434402b44033440378785e0e1306713b251221a35e669500e927442331a25f0934f52024000006323e4424b87c5f521275235e1c3510e14365b52000002545e160420000070a521a2431a2396194355b513c94e7b458520263cb4755a510ea4e0001f00000000006da5667b5c5f23869a4157a39 (pickBlockF k 4 0x9844460197226c0000081b5c4f23e25c528535866a510000069a5f5705c1da5e138543cb4b0000087b537424e000004c93c523524595c25c588824887a325225e0e342000005b2335202b5685e4423f298440000048a5e4412b5b2375202a000008a13470c5b8783e3c93e4e85448b5e441372cb515704e0000056b5325c504434756c534412751b542584c833434412f87a4244023000004403f000000625e 0x791346db5e63a5e5d23963a4e5783b5823e441233cb43712510000083a4439b5f4401b5245b3645e0083c8a81465c5f00000000001a253520280913e18834161435225f0e82b)))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 284 82 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 284 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x8230020080225202d0294008408600007840a484040840030028018e001000780000000220401 0x7808200007100ce21040688065000500386900000040002484500002144000140001000bc01011a0) (pickBlockF k 3 0x1909104d60001c0344000006309820018060114107080a90a12000100940400c069d8f4000028000 (pickBlockF k 4 0xc04108020081000001841c2180143c204c0a228002734008a0c00008301400288011390300400 0x4c4514076900020c406040002872405a5)))) i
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

end Shape27

namespace Shape27Images
def records : List (Nat × Nat) := [(0xff00ffff00ff00, 0xdf6d74cf2c700000000000009e69648e28607de75c6da6580000000000003ce34c2ca248000000000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape27.lower (by decide +kernel)
end Shape27Images

namespace Shape28

def m : Nat := 0xf0f0f0f0f0f0f0f
def g : Nat := 0x105050701070707
def stock : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def cuts : List ReplayBound := [priceOn 0x303030303030303 5, priceOn 0xa0a0a0a0a0a0a0a 5, priceOn 0xf000f000f000f00 5, priceOn 0xf0f0f0f00000000 6, priceOn 0xf0f00000f0f0000 5, priceOn 0x30303030c0c0c0c 6, priceOn 0xa0a0a0a05050505 6, priceOn 0xc030c030c030c03 5, priceOn 0x202020202020202 4, priceOn 0xc0c0c0c03030303 5, priceOn 0xf0f0000 4, priceOn 0xf0f0f0f 5, priceOn 0x5050a0a05050a0a 5, priceOn 0x50005000a000a00 4, priceOn 0xf000000000f0000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0xc222c6) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xbe0000a200269bb182f2b700ae99cf449300c5cf446500d2) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0x24ac00000003a3f000045388ab5535727e357400f8000707ce51c9a13846846a00009ad124e724ee91c0002e5d) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 24 6 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 24 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 24 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 24 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 24) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape28

namespace Shape28Images
def records : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f, 0x104104efae78104104cf2c70104104aeaa681041048e28601041046da6581041044d24501041042ca2481041040c2040), (0xc3c3c3c3c3c3c3c3, 0x8208200604708208220e24f082082826867082082a2ea6f08208241645708208261e65f082082c36c77082082e3ee7f)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape28.lower (by decide +kernel)
end Shape28Images

namespace Shape29

def m : Nat := 0xf0f0f0ff0f0f0f0
def g : Nat := 0x105050700703070
def stock : List Nat := [0x505050550505050, 0x303030330303030, 0xf0f0f0f0, 0xf000f00f000f0, 0xf0f0000f0f0]
def cuts : List ReplayBound := [priceOn 0xf000f00f000f000 6, priceOn 0x303030330303030 6, priceOn 0xf0f0f0f00000000 6, priceOn 0xf0f0000f0f0 5, priceOn 0x5050a0a5050a0a0 7, priceOn 0xf0f0000f0f00000 5, priceOn 0x50a050a50a050a0 7, priceOn 0x606060660606060 7, priceOn 0xa0a0a0aa0a0a0a0 5, priceOn 0xc030c03c030c030 6, priceOn 0xf0f0f0f0 4, priceOn 0x505050550505050 5, priceOn 0xa0a0505a0a05050 6, priceOn 0x202020220202020 4, priceOn 0x500050050005000 4, priceOn 0x5050505a0a0a0a0 5, priceOn 0xa0a00005050 4, priceOn 0xf00000000f00000 4, priceOn 0xf000000f000 3, priceOn 0x303000030300000 3, priceOn 0x5050000a0a00000 4, priceOn 0x3030000c0c0 4, priceOn 0xa0a05050 4, priceOn 0x300030030003000 3, priceOn 0x60600006060 4, priceOn 0x50a000050a00000 4, priceOn 0x606060600000000 4, priceOn 0xc030c0300000000 4, priceOn 0xc0c030300000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x14041e3c201321e899021c2020698203147400200043010000000) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0xdb000500dcba0080bedc698300f400deba5b232204c79e5bcdfd328248e0f33c17a0d5fce061153a550064006f16008b7f9900d25949d37b62e4ac6341303b91 0x5393007bb62782c600050070063c00245b006cf04f9ed1fb830a72598075ca451848df00e3fec400)) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 18 6 (fun k => (pickBlockF k 1 0x56d5c00000e09800001853869340000198240007e62457005db24200000484200001724d18054135098117394270d2dc03f42d09c01f52d3c694c0c055b13a104af2035524d9c1275316c49426c50a1b436cd3e193316539083d028d400000e498000094d44624e00000b2408613a1b42000021943704adc14b5649db0367013d484e704cc2342528d853488653dc13f 0xcad78581500001b23a708fc535042509b35f000000835000003136864fd5a3500000424586d4c000088d11593752539b45b944fd2a4252939593b6ad34f1367053d4b5f7011d124e4453aa45a568dc0000564adc0277093c0000)) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 104 30 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 104 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => (pickBlockF k 1 0x70000200042100060927710291104000d0319a4000001300000a043021102031 0x4200023301003000609a134011004e2104005060)) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 104 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 104 → node i = true :=
  (joinChecks (certBlock block0) (certBlock block1))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 104) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape29

namespace Shape29Images
def records : List (Nat × Nat) := [(0xf0f0f0ff0f0f0f0, 0xefae78000000cf2c70000000aeaa680000008e28607de75c0000005d65540000003ce34c0000001c6144000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape29.lower (by decide +kernel)
end Shape29Images

namespace Shape30

def m : Nat := 0xf0ff0f00f0ff0f0
def g : Nat := 0x105101001073070
def stock : List Nat := [0x505505005055050, 0x303303003033030, 0xf0f00000f0f0, 0xf00f0000f00f0, 0xf0ff0f0]
def cuts : List ReplayBound := [priceOn 0x606606006066060 5, priceOn 0xf0f00000f0f0000 5, priceOn 0x50550500a0aa0a0 6, priceOn 0xf0f00000f0f0 5, priceOn 0x30c30c0030c30c0 6, priceOn 0xc0cc0c003033030 6, priceOn 0xa05a0500a05a050 6, priceOn 0xf00f0000f00f0 5, priceOn 0xf0ff0f0 5, priceOn 0xf00f00f00f000 5, priceOn 0xa0a50500a0a5050 5, priceOn 0x6006006006000 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x3610020c0100040) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xbfb127a7c6772a5400d5bd000120c62eb73bc9007019cf00570000868aa8c6009100a1db92bd) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 17 6 (fun k => 0x1d68e1c51822f2016846bc845275a5b29240000001f18ad00001d096eb4f0e2cc117500ac234e682700000b4a4334a741980000b4bc000000003a8ee0072845e19a900001d046000075a1ba90c348c3142) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 38 10 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 38 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x40002030120200030300350b0043030900635) i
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

end Shape30

namespace Shape30Images
def records : List (Nat × Nat) := [(0xf0ff0f00f0ff0f0, 0xefae78000000cf2c70beeb6c0000009e69640000000000006da6580000004d24503ce34c0000001c6144000000)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape30.lower (by decide +kernel)
end Shape30Images

namespace Shape31

def m : Nat := 0xff00ff00ff00ff0
def g : Nat := 0x110051001700770
def stock : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def cuts : List ReplayBound := [priceOn 0xf000f000f000f00 5, priceOn 0xcc00cc003300330 6, priceOn 0xcc00cc00cc00cc0 4, priceOn 0x55005500aa00aa0 6, priceOn 0xf0000000f00000 4, priceOn 0xff00ff0 5, priceOn 0xff00ff00000 7, priceOn 0x55005500000 4, priceOn 0xaa005500aa00550 6, priceOn 0xf00f0000f00f00 5, priceOn 0x3300cc003300cc0 6, priceOn 0xf0000f00f0000f0 5, priceOn 0xff000000ff0 5, priceOn 0xa500a500a500a50 5, priceOn 0xf0000f0 4, priceOn 0xf000f00 4, priceOn 0x440044004400440 3, priceOn 0x660066006600660 4, priceOn 0xff000000ff00000 5, priceOn 0x5500aa005500aa0 5, priceOn 0xf000f0000f000f0 5, priceOn 0x3c003c003c003c0 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x5b221014) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x6f0f10bc0092b1f4156826ad84d8784c100000001000c68f00f73ec2) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0x2a69a9429a39a3800012570219b8390a4d4d3e3a3852a8e96112c3a5d34b0e8e000000000000e8600029a1c74300011d3c3a7801f) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 29 8 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 29 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x4000100d400324700020440070) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 29 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 29 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 29) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape31

namespace Shape31Images
def records : List (Nat × Nat) := [(0xff00ff00ff00ff0, 0xefae78df6d74000000000000aeaa689e69640000000000006da6585d65540000000000002ca2481c6144000000)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape31.lower (by decide +kernel)
end Shape31Images

namespace Shape32

def m : Nat := 0x3333333333333333
def g : Nat := 0x111111301333333
def stock : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def cuts : List ReplayBound := [priceOn 0x3333333300000000 6]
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

end Shape32

namespace Shape32Images
def records : List (Nat × Nat) := [(0x3333333333333333, 0x82f7c082e78082d74082c70082b6c082a6808296408286008275c08265808255408245008234c082248082144082040)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape32.lower (by decide +kernel)
end Shape32Images

namespace Shape33

def m : Nat := 0x33333333cccccccc
def g : Nat := 0x111111300440444
def stock : List Nat := [0x1111111144444444, 0xcccccccc, 0x30303030c0c0c0c, 0x33003300cc00cc, 0x33330000cccc]
def cuts : List ReplayBound := [priceOn 0x33330000cccc 6, priceOn 0x30303030c0c0c0c 6, priceOn 0x3333333300000000 6, priceOn 0x1122112244884488 7, priceOn 0x1111111144444444 5, priceOn 0x33003300cc00cc00 5, priceOn 0x1100110044004400 4, priceOn 0x30033003c00cc00c 5, priceOn 0x1212121248484848 5, priceOn 0x1111222244448888 5, priceOn 0x30000030c00000c 4, priceOn 0x3003300300000000 4, priceOn 0x30030000c00c 4, priceOn 0x33000033cc0000cc 5, priceOn 0x121200004848 4, priceOn 0x330033cc00cc00 5, priceOn 0x1212121200000000 4, priceOn 0x101020204040808 4, priceOn 0x3030c0c0000 4, priceOn 0x2222222244444444 5, priceOn 0x330000cc00 4, priceOn 0x3030000c0c0 4, priceOn 0x300030c000c00 4, priceOn 0x1111222200000000 4, priceOn 0x3030030300000000 4, priceOn 0x222200004444 4, priceOn 0x202020204040404 4, priceOn 0x3300003300000000 4, priceOn 0x112200004488 4, priceOn 0x102010204080408 4, priceOn 0x1122112200000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => (pickBlockF k 1 0x16810624900518a00a2800861813201761471073054140020820810060012c02021452c74010030c24425c64090c9006 (pickBlockF k 2 0x68a0673c008108e1139ca34399750449231320724524208b09405018000020d20100006304b100500182004006002000 0x1b1d93850002ce2c90c11034801c2108036))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x11c000ce3cb0c2cae2db34b6cf000fd3ed404378bc272ba949475653317e15001047c942694400f55a2f026df293bde8161a22400520bbb12ef806080005b7a1cc064758ad0008b 0x1400f204811624e0030400dd27ad4da1c65bf8286d66839c4461f9319e00001905c1d6881d646b1a99862975f05c008713334e80003adc8894000692a4734101a6151ea746ad9) (pickBlockF k 3 0x4cae0006e0098816c4409ac70ca0217c9e696e171e60000001046b648b8bc4748199bac0778003200003948ebe271a000807e9c800a56abf57e54422ecf4662a2f56a1b2914c0005 0x81fdb26a0010cfe011b0d956007a9d000d9521f0d2ad2eb7540a94e2d8a4606d9888e6872a597ee30031d22f30600152000584d3cc1008dc000d51b058ae22f2fcaa79720393ae5)) (pickBlockF k 6 (pickBlockF k 5 0x2200262003d800af4f2c4c63133bd41c384804dbaf3261ec6ae34d000faad3a89dc47c29800106e11325a2a87926de09d4783800ce5a02c22a00004d66f0381a5144f7f9d0c8f4 0x5080000d005a480c5533be096e30010c9c915b8c97e586985cb08f140f90e8b73bb50a044cb35227053001e6f8372b190c247a853ab05b231926f41bfcae95628c4ec00039ad0400) (pickBlockF k 7 0x14c654f890009c0027cee00443b40c000000114711a13984dc4b9acb01b13bad2adc1aae54eec45bd42600802106c5e78bfd1a835b03800c800261827447094d0790033400c5 (pickBlockF k 8 0x6838822187805944c65300032b51b1f4e0000b010aee200048f28b7717924097b12800d95eb21e61c793504c2640a08141d000788c581d001c2f27e80078ad49bf08eee5c804e41f 0x8e572cc4ef6000056083))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 21 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x74018ab114800000d4a5c77cae0aa50c6d2b6698441709cb0a90a0203ed5814000000da8ece40288284e414afa0a50d886bc18826809adb564f05b2621885e04caf20f181fe2a4240320000026e5098849eef24e6622f09ad78000008295b1711aa12d78db4884c3527cda1016d49f24788495e34d2420a4e8000008294e808ab9ce9089827304138164aa4044d80000014830809af8760543b26efe3536acae16c4a400000a7835 0xba53000000af845520a61d00559f04c73a5a0000040457c00000829426d0b0250509eb2682c9583d80a18a114c568a2a83f2d927062549fc6929ab5462229a0e5b05d268000000000005a100d88a46093877629392921a129c829521b62929e8d587250fe1331351a0ea948000000001f4dd290da8dd7b46a0000039522b52091188a436b52000001c2091ab288e414e4142f19a484a947036a5f215213a00a5052669bb5e) (pickBlockF k 3 0x1a1a43fc57c0000082c537cda914a4e1fe02acb9485dd2433c531886a4ce26c3c0af09a8d4932989814d390ae3b2930d406a0000000000000000f42b882b4367c271c89202d29882b5b154918d0110758a4448155b1a880000106488000000000026b1619e2881dc531551fa9e4e400000f59444f5a20da4ac00000b3132740a298e571aa4bc3aa3a7f9212144c4556962a94b4c1291425084807cef1294c0af1e00500000082b5f 0x4149fbba9795f26452834000002bed257569acfa351b49daea969882a6000004149d8264d80000087129808a930a48431254f99521e51e40a4e14748a49b442289ca0a4d8112550115e1b491863148986bcf99422e9af1e04d0c7288bac5200000202d3549488242451b51a800001e007a00000224a720b16dfe69e8c2525c4221c452400000870251349c01cd78d3288e4944214a740454cee469014523d8a63f8915984a4d4a4c)) (pickBlockF k 6 (pickBlockF k 5 0x118d354729249a5000000310d4c000009b0242a41a3104c530082fe23f31c0a17a521fc2a66393c62027410d70ed0782e93639daf3e64a8ba4840583d2900a80000208068af0143c40ab52911fc48efe12b720af000001b76bd0101780c2283a9b048264ef8148080aa42050f026ce435e3d09e203148000005214e7ac0a32e5105546618b5e000001ce5088a06aff1420eca72d84ce022662a81f660af4044fd4c25301252 0x4daf0000000000021244390a2310d3a0506836a33414ab876d3d3004236939000000905486d2662412a62095a0a4dd0849ada260154238ea578bb298a624e77c9e40ad71052bcb48354d41a1ced091106abd938414a7bfc5782c270ac34d42d26000000118b4a41344152114a8e15826c10939231af0745719b49ccc3450b09a0aad0d9f69c36b5b155258225490202a46452620a18dad79a6470000004240a1404e4e468800000) (pickBlockF k 7 0xc32a2a224e408a73e61380000008a41000000da9359826c000001b5aba425514f46e00000000000000011869ae835280daf20a54c9806a36a5b24ca20ba579308a48381402daf20a9485b07ab61515e1b00625006d2a6ff35e808ad82653179688000001b4a0a0ad3ca9268710453d00a090d24bd288bb9441b5afc108d00000104a32000001ca1154d8d890a5815413c128f82c6b8a6025000003a04f4000000806c (pickBlockF k 8 0x68c9b3e6978552568493615427accd25e38a42aa4f2612f000001e0684808256dc9ca0a0d80b4b4000000b11c2060d1a329c73b52000003bc50c7569aac15e4051b186d443149a1d1445e230310d0800000199280ec9b4044ec5505eff14e041b0130d7d074c06c25a5edaf0628d56648a6c141000003f8526038bc1d0141b42f000001f30846c45e5a49c8000007526cff4534151d36e9788c02a980397adae4044dca52688035c 0xc425e1b5a99ce939d009236a3f00000404d3455266c1a44))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 521 152 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 521 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0xab802000201024000420048410000100004000210001910c0700c001340000001000000006100001 0x80001800104820781400006018c0910400610001840018408000020004108280) (pickBlockF k 3 0xc00004001844e00001100000028501c0000c800800000c20080000040108005080200800000000 0x200000002120a00004024000460000002d43202c0000000080400000000001000000380000a20)) (pickBlockF k 6 (pickBlockF k 5 0xa00c00002a70000008400000200002000060100400664000c000000038020004270018010061 0x1801401c3601c2000240000611000300400180030006c0010208840008000041a200000040018000) (pickBlockF k 7 0x70084008060000010642108028008400002370c200000000000084000020310c0300400 (pickBlockF k 8 0x1000010066180211000008043014a2086a0004010004000c200006000001080a0000001000000000 0x30042000000))))) i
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

end Shape33

namespace Shape33Images
def records : List (Nat × Nat) := [(0x33333333cccccccc, 0xf7c000e78000d74000c70000b6c000a680009640008607de0006da0005d60004d20003ce0002ca0001c60000c2000), (0xaaaaaaaa55555555, 0x41f5c041e58041d54041c50041b4c041a48041944041840fde041eda041dd6041cd2041bce041aca0419c60418c2041)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape33.lower (by decide +kernel)
end Shape33Images

namespace Shape34

def m : Nat := 0x3333cccc3333cccc
def g : Nat := 0x111040401330444
def stock : List Nat := [0x1111444411114444, 0xcccc0000cccc, 0x3030c0c03030c0c, 0x3300cc003300cc, 0x3333cccc]
def cuts : List ReplayBound := [priceOn 0x3300cc003300cc 5, priceOn 0x3030c0c03030c0c0 5, priceOn 0x3333000033330000 4, priceOn 0x1212484812124848 5, priceOn 0x3333cccc 4, priceOn 0x3300cc003300cc0 6, priceOn 0x303c0c00303c0c0 5, priceOn 0x3030c0c003030c0c 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x6) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x365b13a61b0000e1de004bdc00) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0x2947a06e843007eb4e0000000a53ec240001848a12c000) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 14 3 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 14 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 14 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 14 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 14) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape34

namespace Shape34Images
def records : List (Nat × Nat) := [(0x3333cccc3333cccc, 0xf7c000e78000d74000c70bee000aea0009e60008e200000075c0006580005540004503ce0002ca0001c60000c2000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape34.lower (by decide +kernel)
end Shape34Images

namespace Shape35

def m : Nat := 0x33cc33cc33cc33cc
def g : Nat := 0x104110401443344
def stock : List Nat := [0x1144114411441144, 0xcc00cc00cc00cc, 0x30c030c030c030c, 0x33cc000033cc, 0x33cc33cc]
def cuts : List ReplayBound := [priceOn 0x30c030c030c030c0 6]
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

end Shape35

namespace Shape35Images
def records : List (Nat × Nat) := [(0x33cc33cc33cc33cc, 0xf7c000e78df6000cf2000000b6c000a689e60008e200000075c0006585d60004d200000034c0002481c60000c2000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape35.lower (by decide +kernel)
end Shape35Images

namespace Shape36

def m : Nat := 0x5555aaaa5555aaaa
def g : Nat := 0x115000201552222
def stock : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def cuts : List ReplayBound := [priceOn 0x5555aaaa00000000 7, priceOn 0x1111222211112222 6, priceOn 0x5050a0a05050a0a0 6, priceOn 0x5555000055550000 5, priceOn 0x1144228811442288 6, priceOn 0x5500aa005500aa 5, priceOn 0x5500aa5500aa00 7, priceOn 0x5050a0a05050a0a 5, priceOn 0x5050a0a5050a0a0 7, priceOn 0x4141828241418282 6, priceOn 0x55aa000055aa00 5, priceOn 0x5500aa005500aa00 4, priceOn 0x5000a0005000a0 4, priceOn 0xa0a05050000 4, priceOn 0x1100220011002200 3, priceOn 0x50500a0a50500a0a 5, priceOn 0x11442288 4, priceOn 0x50a0000050a000 4, priceOn 0x1010202010102020 3, priceOn 0x1040208010402080 4, priceOn 0x5500aa00005500aa 5, priceOn 0x5555aaaa 4, priceOn 0xaaaa55550000 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0xc1090086a6310201ca0114b24100b00210018004900001500a) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0x3d6594584e75530000ebf10011bdf01b1f1ce400853f1c0000003a07b3e30a6a0bf5cd9700c954dd8daadf0077f9c2a3d388064eb7a88700002311c2005193ca 0x2f5f6c89213fb9f5279e04800014e7e87b00189039f2accf25ad91f4f9e076b400afd8e259d50cf300d0002c4048f9b6cdb5280f4d)) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 18 6 (fun k => (pickBlockF k 1 0x7cfb6c989117952871497b5e808ec00000000261244158000008050e293fbc961294598092012fb4d4c00004651092499249400000000000003b582024f84d3e012b8049d795fb094e124722d81a347000010124848eef14cbb182124b22150000044d49794780d3d115f064d5195eb457a7c5ec24fae03422960000000002d13ec297a1249000021046b11497a5e 0x17a477c9110a6c98d5332468493c31462ed717c5f84d1f925c68d2c0000b44d172345e57af45800001025c4494a0123b0905a13e848dec15f0c118ea5c804ed0854804dc91455649400008a4cc1939c317c193d3a572194dc257800008490c0000784d60243cc1180b5d5ed4a1044b44f202378053d7134)) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 117 34 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 117 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 1 0x360309440041200000100080010200012010c0322903011a4684200882168420000000082400424 0x20400200002100e002c2001083110e100050106c0680f400880801240908100001)) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 117 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 117 → node i = true :=
  (joinChecks (certBlock block0) (certBlock block1))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 117) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape36

namespace Shape36Images
def records : List (Nat × Nat) := [(0x5555aaaa5555aaaa, 0x3e03c03a038036034032030bc0b40ac0a409c09408c084001e01c01a0180160140120103c03402c02401c01400c0040)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape36.lower (by decide +kernel)
end Shape36Images

namespace Shape37

def m : Nat := 0x55aa55aa55aa55aa
def g : Nat := 0x100150201221522
def stock : List Nat := [0xaa00aa00aa00aa, 0x1122112211221122, 0x50a050a050a050a, 0x55aa000055aa, 0x55aa55aa]
def cuts : List ReplayBound := [priceOn 0x1122112211221122 6, priceOn 0x50a050a050a050a 5, priceOn 0x55aa000055aa 5, priceOn 0x55aa55aa00000000 7, priceOn 0x5500550000000000 4, priceOn 0xaa00aa55005500 7, priceOn 0x55aa000055aa0000 4, priceOn 0x1122112244884488 7, priceOn 0x55aa55aa 6, priceOn 0x50a050a50a050a0 7, priceOn 0x50a050a050a050a0 4, priceOn 0x55aa55aa0000 7, priceOn 0x1020102010201020 3, priceOn 0x1122000011220000 3, priceOn 0x55005500 4, priceOn 0x1020040810200408 4, priceOn 0xa000a05000500 4, priceOn 0x50a00000050a 4, priceOn 0xaa00005500 4, priceOn 0x1122112200000000 4, priceOn 0x55aa00000000 4, priceOn 0x50a0050a50a0050a 4, priceOn 0x550055000000 4, priceOn 0x50a00000000050a 4, priceOn 0x102010210201020 4, priceOn 0x11224488 3, priceOn 0xaa550000aa5500 4, priceOn 0x5a005a005a005a0 4, priceOn 0x1400140000280028 3, priceOn 0x5000050000a0000a 3, priceOn 0x5000500005000500 4, priceOn 0x4080040810200102 3, priceOn 0x112211220000 4, priceOn 0x102010204080408 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0x603020219030c0b0d000000090a0003011f01070000200102020000021002070006000101020008020212010000030200010802000000000103040400000409 (pickBlockF k 2 0x500002d05280405010b1c04090306100f09013f3a030502070d00011500000624100f010036060a06102e1d021601051b0b0009080e2302010100000c010110 0xa0010000001b49010e31000337041a013500011b00005608050002493b2825020c040100041c0600100510061204040112100107050011063b04091b00))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x20000ec003ba61b80073b0508dd002ec4ae26aa598e79002314c48212b804681b2c5167f003951a1351934c23226b4800177230128ce0b9f5c89c052c8aac12539c3c1c381306494 0x5484c6a007a830f0713c2f8c44b1c05d3e98130005ce23f03920bb0229c0000569c598004b0b862003c80142027b2414092000d46238568a400227d99c0c6e752ad28a147084f88e) (pickBlockF k 3 0x7d8f99ad57a14c00d548964f43e6ab980026638007a5e7f890006e000f064b7000f8585e41bf8beea26a35c89f3a3fc20c662054eafe149485c5c5284800001f348d2170015d0c4a (pickBlockF k 4 0x32892dd34b54f29f002b5aae600014c247003e9d8912f8a4a288338a0e876003092ebc1bb9d362b70800ec696b82800cd7925dd4003d3b8c27333400c80c33aac00ea00189b09c 0x22378128819315e4007b39c00ed603cd44426b3a150371f35000aa5d1a84e6a7e1f0320725111101b001b96e6244201a80000071c23330080ccd3033e9682a7c2b87e89000001c00))) (pickBlockF k 8 (pickBlockF k 6 0x5519d46fd42b34dea7411e05c17081e49c240015554553000026ae00001588c05125fc9e6e06600fc358ad0e4b26160000c74000008d62161d04a342a982775e969b07438180a62b (pickBlockF k 7 0x3aa7850d57100c18ba6ea481c20363f40ed72f8011800359cde22d25aec007755001264b0f061caa52305418e76080196df639592661670018c74060eccc9472a50dc6a7a0cd0c13 0x5f361b0626a2cd30004b008b26d588b994ec43ae1c06f00399f0094b27800c0000c0e8ec002edf4d4003bc001c341f4fc4b793a4c27c6dae8b23155bd1a2004a0012ef61b36866b1)) (pickBlockF k 9 0x21808ad80b06d16175139c548925a85f858002fcaab947971da00533d1f40035b9400bb758b46a00518ed7649451b1f4ae3d980bc3b1f2ddf2fa59889ccd72d2000ece0a870fc00 (pickBlockF k 10 0x5c9a82629251f54a6e003f90816423859a810019030e363b9c0000019d582f139235ac9c5031c008678a8cca280020c001a10000966f250a9e42600370fc004c158ceb964b1c940e 0xdb0792d6600650ec32bc))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 21 6 (fun k => (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x7c15800001fa46e000007e89c806d14de4a80000083da841e111f62512e137000000071791a2707703c1dd21b20975546be843480000006a951776bcaa34d8c80b282d147727b3883947c1349a50c030a44a2450000049a0b81f04f17a46971a6b944bdc546a67d60440933a917c0000011b434c012381144ed6a0a72451e0132a9148798a72b94c264969e20d0a94a4c435228da3b120d16d076ea142750a903e0ce578a40d13c 0xc1b49d14a078b0000006289a2769782328f2692f72811cb8912512b0bba5e368af0ee93c2b49811b4b100af000002422683bb42100a73cad71e8278148463789a330d1400000000004411ac70d257707c00000035a1080d78678a0000005b51d800001d469f1b9247d42e2b6908a206b03958000004fd1495425cbda5c98423198d24000006d4533252fa4ad72570828fa493d52fab60d82646b17a4a2141239409cdf68891144) (pickBlockF k 3 0x84c949360902928cfa850255202b6d3800000d3824750a7a264920c6b926b4f255262da904000001e1366611b000000a926b1913d9f92f2760d800000ea24e000001660a52d4b8e51390000049a93c1f0867a941258a6b9449e7e068e21343d8a94fc078b548a3c1340c22822c9165c68ab6837750a7358511498b8203468b12e464d493b6bc171541b9a24b84fc0000000000122302f64909e6848b0490000039406c6346a2005e (pickBlockF k 4 0x1a8570564b80182461126cfc0d81e49d38a31000003044e65c26d26a37000004aed4a134bc2005200000294d316d06664a47a191ea97581f64880f35200da6880548da29d1314a000000440d10c6892e152038a4007148a328606a4e6081b0000024d2471d2350549a34e0f00000054a5e9f82f3f48d5d649c000006749b046d1c466800f15e07d27874531824a5269276409f1dc17000000c2452000001da541888bcd212e 0x9700b4b4518a96bd1c23b8c8a949c93671472000005b493806510000012fb544e1282be0c961489214541002137a4ba024980195257920494970000011c2371012f3a89092769a1193f75894a885400304b1235c0309c3940ada96d8ce144000000084d9826a470b4542daf4369181f69e00000000003f48ec10290a03458e8a9310d78486b0ce020100a149a8ccfd49c9c35032629a8a9459624b2535000000000000da25c00000))) (pickBlockF k 8 (pickBlockF k 6 0x795a82a85792d2689db522649cbc25787948836a359089c2a84da328bca5a5c7151b24ed140e68826360000001b517c8327c0f94e7e89d800000ac6a14214400000000000c92a51d35e39d2e31cd7212278a01327001739405c9e29d1b8243d5a90ee8f6322bccb1491e11ab8a0e400000e78429349d800000000001824c461231ecd481f09eb314e70d1a49c94c8b4a851b4b0251a0105b1774a52e15e985a3160910fd6852e452 (pickBlockF k 7 0x325a91f2490ed68051034848ae4dedb08f8a014b52884a21fa108ee0687884c1c49a0a6d11296b0261586089b800000298bc0000075229bb655213250c125f734174e20c400000072447151a00000217468ea25e8bc1f4651496627a5a9495001b294930d909c0195e97129000001ca05ebbc52079a1044091174809805c750af000001546a6c425e495aa3c28d14e6929b94e07d1f946d24f66bc3994407c1ba784f24d47e04160 0x33024a3e8f4a207a85a4e4691aa109124d686000007851a9664aa3a4a6b6a37721249fad399f4885194f858ae2648f1e72901194f000004fcd34de29885a5e2881b0864f400000519470000000a5723848a0f83f0000027694a4246903b58000004b8d7c000011a9489181f1fa13a4d48719245934958449723b46a98b5c5f00a03c4f15c69a7093473c271025724d09c0000008ca70000007949c0fb43971a9a6ed0a746a0c4452)) (pickBlockF k 9 0x7151d320d76172b91b8287500b4b897a4d27f1e04e934a7ada8ccd94bc64a4f751afc64934c928421949000000464d8e126c6cc5228ca5992d09d44a4000003662f42e090a24b8000005b51faeed48000006f144365292164a44d288000001e62fba8d791d2791ba5c7f9ae3c2148a209cea3471fd1ac9a8ec1e0a51e24e5709c806978030bd0d8465b41f9dc0907849262a343da2949c97e0a0486983e9722f3051481e08400000 (pickBlockF k 10 0x6389a2325301f076ea3524e1a01f20a113250c145e000003c2d794546abfa3d610af304d78296bc51846000004708fcb324c9ba3d8a8a719e57000000000008e1198120e0cd4a03ca5e80c9c9ec5784009cc125e010a647497c000002e35093499c26490da6bc519490000003e8dc000007ea42750a3800000968a464c5f7e89b946d3e4d26e0001f000003044ed6d25e000003d81f3908d4f58a47b45e6201c8f2930a368611937 0xc4a4037014ab6939404880000008da7c7c4900f68a90014))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 649 189 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 649 states address
def preferred (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x1002800083c00080060011402090420051410420c0200200008089280001001004001154201091000002400206188200 0x4400000001820032050050c12c04802d200024100000014010004020014000510f00004000000a000000005746001000) (pickBlockF k 3 0x4001c64000018010100400504000100500200000400020104104800800815804030d011001201542000040008000148 (pickBlockF k 4 0x1055105d200d0810040200052c1005208080100000206282080040102000000000000141000000102000004000240 0x8e0022010000080011080cf00020100000100604600320400124300528800304000a00108800004400008c200000080))) (pickBlockF k 8 (pickBlockF k 6 0x4800020000410c104810128200100000000c0000800001055020000452002000000400003880800012000122000c0000 (pickBlockF k 7 0x810c0405400000002002800001880c000b0002000020c20002001410000800000c00000400022001001550400d0 0x114b0005000801800120030060090c000801200500200524f0060008401080c8040002000000000000088100100)) (pickBlockF k 9 0xd0001820800891410080840001480020001401000080102040000400c0000001141100000200000100001003040200 (pickBlockF k 10 0x2000440000010002000000000021140010000800000000801420000c300000100018008129004300a0000c5000043146 0x7040180000))))) i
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
theorem block7 : treeBlockF 490 560 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlockF 560 630 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9 : treeBlockF 630 649 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 649 → node i = true :=
  (joinChecks (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (joinChecks (certBlock block3) (certBlock block4)))) (joinChecks (joinChecks (certBlock block5) (certBlock block6)) (joinChecks (certBlock block7) (joinChecks (certBlock block8) (certBlock block9)))))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 649) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape37

namespace Shape37Images
def records : List (Nat × Nat) := [(0x55aa55aa55aa55aa, 0x3e03c03a038dc0d40cc0c4002e02c02a0289c09408c084001e01c01a0185c05404c044000e00c00a0081c01400c0040)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape37.lower (by decide +kernel)
end Shape37Images

namespace Shape38

def m : Nat := 0x5a5a5a5a5a5a5a5a
def g : Nat := 0x10101200521252
def stock : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def cuts : List ReplayBound := [priceOn 0x5a5a00005a5a 6, priceOn 0x1212121212121212 5, priceOn 0xa0a0a0a0a0a0a0a 5, priceOn 0x5a5a5a5a00000000 5, priceOn 0x5a5a00005a5a0000 5, priceOn 0x5a005a005a005a 5, priceOn 0x202020202020202 4, priceOn 0x1248124812481248 6, priceOn 0x1212121200000000 4, priceOn 0x5050505050505050 4, priceOn 0x5a0000005a0000 4, priceOn 0x5a5a5a5a 4, priceOn 0x12004800120048 4, priceOn 0x5a005a00005a005a 5, priceOn 0x4848121248481212 6, priceOn 0x5a00000000005a 4, priceOn 0xa500a500a500a50 5, priceOn 0x50500a0a50500a0a 5, priceOn 0xa0a0a0a50505050 5, priceOn 0x5a000000005a 4, priceOn 0x424200004242 4, priceOn 0x5050000000005050 4, priceOn 0xa0a5050 4, priceOn 0x202020210101010 4, priceOn 0x121248480000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 1 0xa28018061042e0a08514140408200080001200191241030f0054002620400000042801040282064c000241840102500831e143860088881 0x340034a0f850a0e49f02002830c0cb0b06100007ce53190204787060810e181808106400000604c9804040880e3040f)) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x5ba5c50aa000a5020080084ceee1433d8a2f7f80000d6231911268001647ef547025aafb24238542b4183920b8000e5d21e0025506a73f1fdb4d13cb65aa790cb908af607020b60b (pickBlockF k 2 0x269a9324c23949f88b4d285c89a3b0001c011aa89d80000098d2bf00148006b41009fe642ab257c277f40000054485c16522984060002611c2cfc002d168d0213a8c2b40033866cd 0x139145a7477820b43a001d492807d248927f438e05abe65b412c00002293e423a0014af84c80196301f10d5e5419be92e11260619ec7518d482a41398c44f2478b11ed6763ed9af4)) (pickBlockF k 5 (pickBlockF k 4 0x560c510431d1c86e440a0bcb800260dd9c90000880a562a04d5400178a8c8f10032098b64c801ded016a68069568b0dfa6755800ac003f801baa94e3c0f2b23c801309325300145a 0x3e800cf25949062a602593c375c029a2be77ba106ce59acc00b70019d129b27ab5d6fb29ae43c9551af484a30028c002f2ba45c60207271f021602912e002f320f40d000002642) (pickBlockF k 6 0x2fc0000fb4d84dcedf7f1dc9e120033410005c248a654681895494538000411218dc8ce32410800003890000ff021553a00003001c147230c00672d0997e9a4a0004e763dbf55700 0x27946001aa8c22e820bd800e2378207a036607932337f11000ed)))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 20 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x1285c4aa4e3783e8012400000439520a94e00000c645c2e815301235382b1d123af938591265803e6ea4900000000003a0243d04eb004cafa390a813000006a134a935d0aa475935263123c482445a44068152192b4395ebe35c3784c129508e46c6624d000004d03e98a330001f00000ab04db814e672452e95e9d1449993b0a92b4d2332103510152ad8363f45e1da4e4d23b0b0250a827538258f044c3b5e (pickBlockF k 2 0xb4a41438420694ebd4609a84e5802c0a8230a84f8435e7705453b530a8479aa33000000a83f24a3e3935f0a8439d3480000000000afa343a9503aa5c000005823b00000a6825c214487154438523ab503aa500aa4b898440a9234e3483d34300000a69289992b2ec5f6b1521b9528d35c8dc5e12b5c00000ab0400a81f0ab43030240000043b43cb824670441d1430e1233913b3915e00000afa380aa3fa6a3e 0x1623943a4f0e23b53a5f3c92398a411484e1da4200000ada414385eb492b988178405e392390a93b0a84b3f82653a5e2b8543ca3f2f928a913500000000000aa3305b520a9331d12f000009a83e5a95ca935c000008db5e81044391232795e0a83b3d34b010336835412b500aa430245339237949443923ba2024810483104c421443104ea92513924906124393520a82f8114477058229293ca331d14f99a37)) (pickBlockF k 5 (pickBlockF k 4 0x582332135e9c23a99a3b43c5f2d9347516cc3c560245f98349b7c5d0000043a421285001133ada49000008592406c5fa9239bd46c5f1283a9230000006c537c35889c6caf83800000b312c98a430e13b98a49000006a03443a4e538272b8589893f7e2543012b0625c528155935e37b4300000af834000003925f0000053c5e43a5eb4a31c8a418f0482ec57754600000037844b004447236229310f13e5a242 0xb6048000000e2378f249489283912b3784e0b84c95a32588150a83306c574d14cb80150a9420aa4f0695e452463d03e338240215e000009992300000cb45c7e92877154a115c6eb5eab04c3102643a473aa510ab4f43a5f392532794ea901675360000000ab4700000b6044bd16c37b4f43b539ca3924a326704527c5f5912abec5e37a3b6d035000004384e2192352025c246c000000000006c5bb6348) (pickBlockF k 6 0x899444e1440000039241840522ec533a92b8b95043c53c2a5ebd3600e12b00000980452b954000000a943023523c92b43b4b2ec5b6496cb004e0a837a2124000000a94b1925076b503f35ea2a387546c0a82b0ab4b00000000008ba513d14e0000001a52769243935e0aa3700000000004c93439152c2c5e9a16c1a015000000aa3b790180113f162495295e53c5200000b6144a913d37a433ab5cb49234a825 0x37a33a9241000008134880024842418f0456312b8e2440000084249a914d858244723a9aa3b6ec5e2e94e9c23602342391533d02c0000006024)))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 407 118 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 407 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x98e403000181ab004810000018c20024c78000000002190c200980008000100011402b00802804b (pickBlockF k 2 0x10c0010460158212000008c000042101002700610844000804b084212c20100d60080638000004a2 0x340259c01009626084008ce05840000040000603004020042000272880200100118493000002ce2)) (pickBlockF k 5 (pickBlockF k 4 0x2140010004114a0685650544100080208a1004e06004028182024001802028047100440004200c00 0x81238081300032080c280430000900c000084058443300800040000c2000c40110001080000080) (pickBlockF k 6 0x480031188148815014000148220062480000000b184000a00200440000cb00002008004800020568 0x1c600004200002200045800521000)))) i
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

end Shape38

namespace Shape38Images
def records : List (Nat × Nat) := [(0x5a5a5a5a5a5a5a5a, 0x3e03cec0e40036034cc0c4002e02cac0a400260248c084001e01c6c06400160144c044000e00c2c02400060040c0040)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape38.lower (by decide +kernel)
end Shape38Images

namespace Shape39

def m : Nat := 0x6666666666666666
def g : Nat := 0x4040600662666
def stock : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def cuts : List ReplayBound := [priceOn 0x2222222222222222 5, priceOn 0x666600006666 5, priceOn 0x4444444444444444 4, priceOn 0x6006600660066006 6, priceOn 0x606060660606060 7, priceOn 0x66006666006600 5, priceOn 0x6666666600000000 5, priceOn 0x6666000000006666 6, priceOn 0x606606006066060 5, priceOn 0x600060060006000 4, priceOn 0x606060606060606 5, priceOn 0x660000006600 3, priceOn 0x2222222244444444 5, priceOn 0x202020202020202 4, priceOn 0x606060600000000 4, priceOn 0x424200004242 4, priceOn 0x6060060660600606 5, priceOn 0x2002200220022002 4, priceOn 0x4242424242424242 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0xc25a30) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xbb24001ae8de7f00d4db899900817a007f00bf000ed52acff968b7) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0x105720a700009257250f12138450001209c00fca3392460002527c84f000189480000c25000120bce2f49336c8b290dca4dd36) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 27 7 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 27 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x200113005131000000005585011) i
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

end Shape39

namespace Shape39Images
def records : List (Nat × Nat) := [(0x6666666666666666, 0x3ef4003ae40036d40032c4002eb4002aa4002694002284001e74001a64001654001244000e34000a240006140002040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape39.lower (by decide +kernel)
end Shape39Images

namespace Shape40

def m : Nat := 0xa5a5a5a5a5a5a5a5
def g : Nat := 0x105050501252525
def stock : List Nat := [0x505050505050505, 0x2121212121212121, 0xa500a500a500a5, 0xa5a50000a5a5, 0xa5a5a5a5]
def cuts : List ReplayBound := [priceOn 0xa500a5a500a500 6]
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
def states := dagTraceF m stock 5 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 6 :=
  lowerFromAddresses (forest := forest) (fuel := 5) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape40

namespace Shape40Images
def records : List (Nat × Nat) := [(0xa5a5a5a5a5a5a5a5, 0xfc1f4107a078dc1d41072070bc1b4106a0689c19410620607c174105a0585c15410520503c134104a0481c1141042040), (0xcc33cc33cc33cc33, 0x204208a08b10214208e08f40244209a09b50254209e09f8028420aa0ab9029420ae0afc02c420ba0bbd02d420be0bf)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape40.lower (by decide +kernel)
end Shape40Images

namespace Shape41

def m : Nat := 0xaaaaaaaaaaaaaaaa
def g : Nat := 0x200222222
def stock : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def cuts : List ReplayBound := [priceOn 0xa0a0a0a0a0a0a0a 5]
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
def states := dagTraceF m stock 5 forest
def reference := checkedAddress 1 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 1 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 6 :=
  lowerFromAddresses (forest := forest) (fuel := 5) (count := 1) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape41

namespace Shape41Images
def records : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 0xfc0f40ec0e40dc0d40cc0c40bc0b40ac0a409c09408c08407c07406c06405c05404c04403c03402c02401c01400c0040)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape41.lower (by decide +kernel)
end Shape41Images

namespace Shape42

def m : Nat := 0xcccc3333cccc3333
def g : Nat := 0x4111300443333
def stock : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def cuts : List ReplayBound := [priceOn 0xcccc333300000000 5, priceOn 0x4848121248481212 6, priceOn 0xc0c00303c0c00303 6, priceOn 0xcc003300cc0033 5, priceOn 0xcc0033cc003300 6, priceOn 0xcc330000cc3300 5, priceOn 0x8844221188442211 5, priceOn 0xc00c3003c00c3003 5, priceOn 0xc0c03030c0c03030 5, priceOn 0x3333cccc0000 5, priceOn 0x8888222244441111 5]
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

end Shape42

namespace Shape42Images
def records : List (Nat × Nat) := [(0xcccc3333cccc3333, 0xffe082efa082df6082cf2082082b6c082a680829640828607de0826da0825d60824d208208234c082248082144082040)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape42.lower (by decide +kernel)
end Shape42Images

namespace Shape43

def m : Nat := 0xcccccccccccccccc
def g : Nat := 0x4040400440444
def stock : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def cuts : List ReplayBound := [priceOn 0xcccc00000000cccc 5]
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

end Shape43

namespace Shape43Images
def records : List (Nat × Nat) := [(0xcccccccccccccccc, 0xffe000efa000df6000cf2000bee000aea0009e60008e20007de0006da0005d60004d20003ce0002ca0001c60000c2000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape43.lower (by decide +kernel)
end Shape43Images

namespace Shape44

def m : Nat := 0xf0f00f0ff0f00f0f
def g : Nat := 0x10050700700707
def stock : List Nat := [0x5050050550500505, 0x3030030330300303, 0xf0f00000f0f, 0xf0000f00f0000f, 0xf0f00f0f]
def cuts : List ReplayBound := [priceOn 0x3030030330300303 5, priceOn 0xa0a00a0aa0a00a0a 5, priceOn 0xf0f00000f0f00000 5, priceOn 0xf0000f00f0000f 5, priceOn 0x50500a0a50500a0a 5, priceOn 0xf0f00f0f00000000 5, priceOn 0xa0500a05a0500a05 6, priceOn 0xc0c00303c0c00303 6, priceOn 0x30c0030c30c0030c 5, priceOn 0x3030030300000000 4, priceOn 0xf0000000f00000 4, priceOn 0xf0000f00000000 4, priceOn 0xf0000ff0000f00 5, priceOn 0x2020020220200202 4, priceOn 0xa0a00a0a50500505 5, priceOn 0xf0f0000000000f0f 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x180) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x39f0004100846762f5c700a500) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0x1f21580006574000d51e05dd11f6332968000d05c000) i
def forest := unpackIndexedForestF stateCodes 10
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

end Shape44

namespace Shape44Images
def records : List (Nat × Nat) := [(0xf0f00f0ff0f00f0f, 0xffef7c104104df6d74104104104104aeaa681041048e28607de75c1041045d65541041041041042ca2481041040c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape44.lower (by decide +kernel)
end Shape44Images

namespace Shape45

def m : Nat := 0xf0f0f0f00f0f0f0f
def g : Nat := 0x10101001070707
def stock : List Nat := [0x5050505005050505, 0x3030303003030303, 0xf0f0f0f, 0xf000f0000f000f, 0xf0f000000f0f]
def cuts : List ReplayBound := [priceOn 0xf000f0000f000f00 7]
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

end Shape45

namespace Shape45Images
def records : List (Nat × Nat) := [(0xf0f0f0f00f0f0f0f, 0xffef7c104104df6d74104104beeb6c1041049e69641041041041046da6581041044d24501041042ca2481041040c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape45.lower (by decide +kernel)
end Shape45Images

namespace Shape46

def m : Nat := 0xf0f0f0f0f0f0f0f0
def g : Nat := 0x10101000703070
def stock : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def cuts : List ReplayBound := [priceOn 0xf0f00000f0f0 5, priceOn 0xf0f0f0f0 4, priceOn 0xf0f0f0f00000 6, priceOn 0x5050a0a05050a0a0 6, priceOn 0x30c030c030c030c0 6, priceOn 0x5050000000005050 4, priceOn 0xc0c03030c0c03030 5, priceOn 0xf0000000f0 4, priceOn 0x5000a0005000a0 4, priceOn 0xa050a050a050a050 5, priceOn 0xf000f00000f000f0 5, priceOn 0x3030c0c03030c0c0 5, priceOn 0xa0a05050a0a05050 5, priceOn 0xf00000f0f00000f0 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x190) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x6e000000c29e00c7008c521fb3) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 13 6 (fun k => 0x43b000000000074f41c0000866000c2e110ce8601f) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 13 3 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 13 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 13 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 13 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 7 :=
  lowerFromAddresses (forest := forest) (fuel := 6) (count := 13) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape46

namespace Shape46Images
def records : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 0xffef7c000000df6d74000000beeb6c0000009e69640000007de75c0000005d65540000003ce34c0000001c6144000000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape46.lower (by decide +kernel)
end Shape46Images

namespace Shape47

def m : Nat := 0xff0000ffff0000ff
def g : Nat := 0x100001701000077
def stock : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def cuts : List ReplayBound := [priceOn 0xff0000ff00000000 7]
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

end Shape47

namespace Shape47Images
def records : List (Nat × Nat) := [(0xff0000ffff0000ff, 0xffef7cefae782082082082082082082082089e69648e28607de75c6da6582082082082082082082082081c61440c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape47.lower (by decide +kernel)
end Shape47Images

namespace Shape48

def m : Nat := 0xff00ff0000ff00ff
def g : Nat := 0x100150000770077
def stock : List Nat := [0x5500550000550055, 0x3300330000330033, 0xf000f00000f000f, 0xff00ff, 0xff00000000ff]
def cuts : List ReplayBound := [priceOn 0x5500550000550055 5, priceOn 0xff00ff0000000000 5, priceOn 0x5500550000000000 4, priceOn 0xf000f00000f000f 5, priceOn 0xff00000000ff0000 5, priceOn 0x5500550000aa00aa 6, priceOn 0xf000f00000f000f0 5, priceOn 0xff00000000ff 5, priceOn 0xf000f000000f000f 5, priceOn 0xff000000000000ff 5, priceOn 0xff0000ff0000 5, priceOn 0x5a005a00005a005a 5, priceOn 0xaa00550000aa0055 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x31de2) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xd301aa1f00275306cac4d9b20000a300f6c3240000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0x4c1d984a007e6a700009a85390a616cc3f986f3d3e72700000000c0f8000135d9e8730540000000) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 21 5 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 21 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 21 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 21 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 21) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape48

namespace Shape48Images
def records : List (Nat × Nat) := [(0xff00ff0000ff00ff, 0xffef7cefae78208208208208beeb6caeaa682082082082082082082082085d65544d24502082082082081c61440c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape48.lower (by decide +kernel)
end Shape48Images

namespace Shape49

def m : Nat := 0xffff00000000ffff
def g : Nat := 0x115000000003777
def stock : List Nat := [0x5555000000005555, 0x3333000000003333, 0xf0f000000000f0f, 0xff0000000000ff, 0xffff]
def cuts : List ReplayBound := [priceOn 0x5555000000005555 7]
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

end Shape49

namespace Shape49Images
def records : List (Nat × Nat) := [(0xffff00000000ffff, 0xffef7cefae78df6d74cf2c704104104104104104104104104104104104104104104104103ce34c2ca2481c61440c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape49.lower (by decide +kernel)
end Shape49Images

namespace Shape50

def m : Nat := 0xffff0000ffff0000
def g : Nat := 0x115000001770000
def stock : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def cuts : List ReplayBound := [priceOn 0xff000000ff0000 5, priceOn 0x5555000055550000 5, priceOn 0xffff000000000000 5, priceOn 0xf0f00000f0f00000 5, priceOn 0xf0f000000f0f0000 7, priceOn 0xffff0000 5, priceOn 0xf0f00000f0f0000 5, priceOn 0x5a5a00005a5a0000 5, priceOn 0x3333000033330000 4, priceOn 0xa5a50000a5a50000 5, priceOn 0xff00000000ff0000 5, priceOn 0x55000055000000 4, priceOn 0x5a0000005a0000 4, priceOn 0xff000000ff00000 5, priceOn 0xa500000000a50000 4, priceOn 0xc3000000c30000 4, priceOn 0x5555000000000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x400a210a682009) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x9fb391cf2a00b28f63424c001240003a07005e000027e01e4d7b35e400df870fc2dfc30d0081) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 17 6 (fun k => 0xd69ed15e352123144d2660000741a34d7a629263438a2f00000d277125200004514a26bc000058a20000000006943662835149129c001f340f1ad0c000111352c9c9a04a22bd11523527160d80000634f) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 38 10 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 38 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x157b00006a000c009000000000010da07d0200) i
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

end Shape50

namespace Shape50Images
def records : List (Nat × Nat) := [(0xffff0000ffff0000, 0xffef7cefae78df6d74cf2c700000000000000000000000007de75c6da6585d65544d2450000000000000000000000000)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape50.lower (by decide +kernel)
end Shape50Images

namespace Shape51

def m : Nat := 0xffffffff00000000
def g : Nat := 0x115151700000000
def stock : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def cuts : List ReplayBound := [priceOn 0x3333333300000000 6, priceOn 0xf0f0f0f00000000 6, priceOn 0xff0000ff00000000 7, priceOn 0x5555aaaa00000000 7, priceOn 0xffff000000000000 5, priceOn 0xff00ff00000000 5, priceOn 0x55aa55aa00000000 7, priceOn 0xff00ff0000000000 5, priceOn 0x5555555500000000 5, priceOn 0xffff00000000 5, priceOn 0x5500550000000000 4, priceOn 0x5555000000000000 4, priceOn 0x5a5a5a5a00000000 5, priceOn 0xcccc333300000000 5, priceOn 0x6666666600000000 5, priceOn 0x606060600000000 4, priceOn 0xff00000000 4, priceOn 0xcc3300000000 4, priceOn 0x1212121200000000 4, priceOn 0x3030030300000000 4, priceOn 0xf00f00000000 4, priceOn 0x3003300300000000 4, priceOn 0xc030c0300000000 4, priceOn 0xc0c030300000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x68e04c8012083971a905010ccc6803439204020c2020024c9008001000e0c000000c000120008c62001002c001800628003) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x6ef0f3000088cd2300a440000056eba00046ab00f5989583cfc092d7620f00a5a658f8830f00e40bafa15f0b4aa18fb357bbbec600cd000c96ce36642b57003f 0xf66b09430082c2e0fb0a44523b71c92b00d7001b6877fe7526ab11b173e82648625659a5bf7b453496e5a89588eaf85e010c441000f934b9ae46867f13e99f97) (pickBlockF k 3 0xd4fa628248c09a2a40e500001000a1001d00db04008c380e30089b00358adac49b79fd3233aa646e89007a00ba66cba0f85ddd7bb500c34e1fee0b647071b651 0xe7b37a00b7a1))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 19 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x6509d4e8e664a1000000000150d09041bcb35200001109124c160000000001148cc2519a904e00000d6582581180000154bd1848e3121e213e20060c49265891b0452776a588d0c0000154514e07cc8930aa29919346548600000e62815a4eb748948909592e4612f7f080969725817a6a41402823893230a7df13e000006697000004604f294852c09e9daf5f4514b4882a93800005f14e 0x640495c13b149e1512700000e2972300981c526529d128e56a28ccb53b04bc824dcfda94b12f000007c8c800000924c414732c95ea80c47a39964be9c8caa0af46023964a70a92225af18a41b049d5c90b001a14a4e4d4737053a3125ab244642496010a2529cb452964bcea8e230258e024152845516664216214e000014e94e1898dbb485a49d2c96e522915027a4684f4d0d389946343) (pickBlockF k 3 0x5268710d2265293225c476d80c9263099d224e992642b14c000000000964a400000991a000008c05e0000264195c2420000150d4a58959524e99465184fcb89a000005207c7c4fae89f4b1277104852d09c526163499968728579ac3046017a828400002311980000994852c0add1a4ce2380e46718d2ef9a8998240003e000023019c603fb08a65653a281f4cc531224884530e62918a39 0x251a0d71428c29600000492e5a25e))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 198 57 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 198 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x40000600040001123002e008426000a319c0038000200010946101a61108a0008093000000000 0x1c060148608005098c5000000000000001780010040001020001a100080004460144603ca301080) (pickBlockF k 3 0x20c407800011400602a008041024a00826019005000a028005000000240228020000004800500000 0x2438000))) i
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
theorem block2 : treeBlockF 140 198 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 198 → node i = true :=
  (joinChecks (certBlock block0) (joinChecks (certBlock block1) (certBlock block2)))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 198) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape51

namespace Shape51Images
def records : List (Nat × Nat) := [(0xffffffff00000000, 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e2860000000000000000000000000000000000000000000000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape51.lower (by decide +kernel)
end Shape51Images

namespace Through5
def data : List ReplayBound := ((((Shape23Images.data ++ (Shape24Images.data ++ Shape25Images.data)) ++ ((Shape26Images.data ++ Shape27Images.data) ++ (Shape28Images.data ++ Shape29Images.data))) ++ (((Shape30Images.data ++ Shape31Images.data) ++ (Shape32Images.data ++ Shape33Images.data)) ++ ((Shape34Images.data ++ Shape35Images.data) ++ (Shape36Images.data ++ Shape37Images.data)))) ++ (((Shape38Images.data ++ (Shape39Images.data ++ Shape40Images.data)) ++ ((Shape41Images.data ++ Shape42Images.data) ++ (Shape43Images.data ++ Shape44Images.data))) ++ (((Shape45Images.data ++ Shape46Images.data) ++ (Shape47Images.data ++ Shape48Images.data)) ++ ((Shape49Images.data ++ Shape50Images.data) ++ (Shape51Images.data ++ Through4.data)))))
theorem sound : KnownBin data := (joinBounds (joinBounds (joinBounds (joinBounds Shape23Images.sound (joinBounds Shape24Images.sound Shape25Images.sound)) (joinBounds (joinBounds Shape26Images.sound Shape27Images.sound) (joinBounds Shape28Images.sound Shape29Images.sound))) (joinBounds (joinBounds (joinBounds Shape30Images.sound Shape31Images.sound) (joinBounds Shape32Images.sound Shape33Images.sound)) (joinBounds (joinBounds Shape34Images.sound Shape35Images.sound) (joinBounds Shape36Images.sound Shape37Images.sound)))) (joinBounds (joinBounds (joinBounds Shape38Images.sound (joinBounds Shape39Images.sound Shape40Images.sound)) (joinBounds (joinBounds Shape41Images.sound Shape42Images.sound) (joinBounds Shape43Images.sound Shape44Images.sound))) (joinBounds (joinBounds (joinBounds Shape45Images.sound Shape46Images.sound) (joinBounds Shape47Images.sound Shape48Images.sound)) (joinBounds (joinBounds Shape49Images.sound Shape50Images.sound) (joinBounds Shape51Images.sound Through4.sound)))))
end Through5

namespace Root

def m : Nat := 0xffffffffffffffff
def g : Nat := 0x115151701773777
def stock : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def cuts : List ReplayBound := [priceOn 0xffffffff00000000 9, priceOn 0xffff0000ffff 8, priceOn 0xf0f0f0f0f0f0f0f 8, priceOn 0xffff0000ffff0000 8, priceOn 0x5555000000005555 7, priceOn 0x3333333333333333 7, priceOn 0xf000f0000f000f00 7, priceOn 0x55aa55aa55aa55aa 9, priceOn 0xf0f0f0f0f0f0f0f0 7, priceOn 0xff00ff00ff00ff 7, priceOn 0x5555aaaa5555aaaa 9, priceOn 0x5a5a5a5a5a5a5a5a 9, priceOn 0x6666666666666666 8, priceOn 0xaaaaaaaa55555555 9, priceOn 0x33333333cccccccc 9, priceOn 0x2222222222222222 5, priceOn 0xff00ffff00ff00 9, priceOn 0xf0f0f0ff0f0f0f0 9, priceOn 0xffffffff 7, priceOn 0x3333333300000000 6, priceOn 0xffffffff0000 9, priceOn 0xff00ff00ff00ff0 8, priceOn 0xff0000ffff0000ff 8, priceOn 0xaaaaaaaaaaaaaaaa 6, priceOn 0x5555000055550000 5, priceOn 0x5500550000000000 4, priceOn 0x1122112211221122 6, priceOn 0xf0000000f0 4, priceOn 0xf0f00f0ff0f00f0f 8, priceOn 0xff000000ff0000 5, priceOn 0x55555555 5, priceOn 0x1111222211112222 6, priceOn 0xff00ff00 5, priceOn 0xf0ff0f00f0ff0f0 8, priceOn 0xa0a0a0a0a0a0a0a 5, priceOn 0x303030303030303 5, priceOn 0xcccccccccccccccc 5, priceOn 0x30c030c030c030c0 6, priceOn 0xff00ff0000ff00ff 8, priceOn 0xff000000ff 5, priceOn 0xf000f000f000f00 5, priceOn 0xc3c3c3c3c3c3c3c3 8, priceOn 0x202020202020202 4, priceOn 0x4444000000004444 4, priceOn 0xf0f000000f0f0000 7, priceOn 0x55005500 4, priceOn 0xff00ff00000000 5, priceOn 0xffff0000 5, priceOn 0xaa00aa55005500 7, priceOn 0xf0f00000f0f00000 5, priceOn 0xf0f0f0f00f0f0f0f 8, priceOn 0xf0f0f0f 5, priceOn 0xf0f00000f0f0 5, priceOn 0xffff00000000ffff 8, priceOn 0x303030330303030 6, priceOn 0x5050a0a05050a0a0 6, priceOn 0xf0f0000 4, priceOn 0x5555000000000000 4, priceOn 0x55aa55aa 6, priceOn 0xf000f00 4, priceOn 0xa00aa00aa00aa00a 5, priceOn 0xc3c30000c3c3 6, priceOn 0x606060660606060 7, priceOn 0xff00000000 4, priceOn 0x55aa55aa00000000 7, priceOn 0x2222222211111111 6, priceOn 0xf0f00000f0f0000 5, priceOn 0xf0000000f00000 4, priceOn 0x555555550000 6, priceOn 0x666600006666 5, priceOn 0x1122112244884488 7, priceOn 0xf0f0f0f00000000 6, priceOn 0xff00ff0000000000 5, priceOn 0xf0f0f0f00000 6, priceOn 0x5000a0005000a0 4, priceOn 0xff0000ff00000000 7, priceOn 0x3300330033003300 4, priceOn 0x6006600660066006 6, priceOn 0xa0a00a0aa0a00a0a 5, priceOn 0x50a050a50a050a0 7, priceOn 0x33330000cccc 6, priceOn 0x5050505050505050 4, priceOn 0x5555555500000000 5, priceOn 0xf00000f 4, priceOn 0xf0f0f0f0 4, priceOn 0xc300c300c300c3 5, priceOn 0x2002200220022002 4, priceOn 0x33cc33cc33cc33cc 7, priceOn 0x3300003333000033 5, priceOn 0xffff000000000000 5, priceOn 0x1144228811442288 6, priceOn 0xf000f00f000f000 6, priceOn 0x5a5a00005a5a 6, priceOn 0xaaaa00005555 6, priceOn 0x3333000033330000 4, priceOn 0x1248124812481248 6, priceOn 0x606060600000000 4, priceOn 0xc000c0003000300 4, priceOn 0x5555aaaa00000000 7, priceOn 0x30c30c0030c30c0 6, priceOn 0x3000c0003000c0 4, priceOn 0xc3c30000 4, priceOn 0x6666666600000000 5, priceOn 0xc0c00303c0c00303 6, priceOn 0xff00ff00000 7, priceOn 0xffff00000000 5, priceOn 0xc030c030c030c03 5, priceOn 0x50500000a0a0000 4, priceOn 0xcccc00000000cccc 5, priceOn 0xff000000ff00 4, priceOn 0xa0a0a0a05050505 6, priceOn 0xa0500a05a0500a05 6, priceOn 0xa5a50000 4, priceOn 0xaa550000aa55 5, priceOn 0xf00000000f 4, priceOn 0x30303030c0c0c0c 6, priceOn 0x4848121248481212 6, priceOn 0xcc330000cc33 5, priceOn 0x5500005500000000 4, priceOn 0x3003300330033003 5, priceOn 0xcc003300000000 4, priceOn 0x3300cc003300cc0 6, priceOn 0xa05a0500a05a050 6, priceOn 0x333333330000 5, priceOn 0x202020220202020 4, priceOn 0x33003333003300 5, priceOn 0xc0c03030c0c03030 5, priceOn 0x5a005a005a005a 5, priceOn 0x33cc000033cc 5, priceOn 0xa050a050a050a050 5, priceOn 0xa0500000a050 4, priceOn 0xf0000f00000000 4, priceOn 0xa0005000a00050 4, priceOn 0xf00ff00ff00ff00f 7, priceOn 0x5500aa00000000 4, priceOn 0xc3c3c3c3 5, priceOn 0x30c0000030c0 4, priceOn 0x50005000a000a00 4, priceOn 0xaa005500aa00550 6, priceOn 0xf0f00000f0f000 5, priceOn 0xcc33cc330000 6, priceOn 0xf000f00000f000f0 5, priceOn 0xc0c000003030000 4, priceOn 0x424200004242 4, priceOn 0x50505050a0a0a0a 5, priceOn 0xa0a0505a0a05050 6, priceOn 0xff000000ff0 5, priceOn 0xf00000000000f0 4, priceOn 0xaa005500aa0055 5, priceOn 0x5050a0a5050a0a0 7, priceOn 0xf00000000000f00 4, priceOn 0x8282828282828282 5, priceOn 0xa5a50000a5a50000 5, priceOn 0xa0a05050 4, priceOn 0x4141828241418282 6, priceOn 0xa500a500a500a500 5, priceOn 0xf00f0000f00f 5, priceOn 0x3333cccc3333cccc 7, priceOn 0xffff000000 7, priceOn 0x55aa00000000 4, priceOn 0x3300cc003300cc 5, priceOn 0x5a0000005a0000 4, priceOn 0xc030c03c030c030 6, priceOn 0x55aa55aa0000 7, priceOn 0x3030030330300303 5, priceOn 0x5500aa5500aa00 7, priceOn 0xcc0033cc003300 6, priceOn 0xff00000000ff0000 5, priceOn 0x5050a0a05050a0a 5, priceOn 0x55005500aa00aa0 6, priceOn 0xa500a5a500a500 6, priceOn 0x3030c0c03030c0c0 5, priceOn 0x222200004444 4, priceOn 0xc3000000c30000 4, priceOn 0xa5a5a5a50000 6, priceOn 0x3003300300000000 4, priceOn 0xf000000000f0 4, priceOn 0x5a5a5a5a00000000 5, priceOn 0x6666000000006666 6, priceOn 0xf000f00000f000f 5, priceOn 0x4444888811112222 6, priceOn 0xcc00cc0033003300 5, priceOn 0xa0a00005050 4, priceOn 0x1212121200000000 4, priceOn 0xcc003300cc0033 5, priceOn 0x1122112200000000 4, priceOn 0xf00000f0f00000f0 5, priceOn 0xcc3300000000 4, priceOn 0x5a5a00005a5a0000 5, priceOn 0xf0f0000f0f0 5, priceOn 0x50550500a0aa0a0 6, priceOn 0xc030c0300000000 4, priceOn 0x2222222244444444 5, priceOn 0xa0a05050a0a05050 5, priceOn 0xf0ff0f0 5, priceOn 0x300c0000300c0 4, priceOn 0xf00f0000f00f0 5, priceOn 0xaa00aa0055005500 5, priceOn 0xc3c30000c3c30000 5, priceOn 0x222211110000 4, priceOn 0xf00000000f0000 4, priceOn 0xc0c03030c0c0303 5, priceOn 0x4444000011110000 4, priceOn 0xc0c030300000000 4, priceOn 0xcc00cc003300330 6, priceOn 0xcc33cc33cc33cc33 6, priceOn 0xff0000ff 5, priceOn 0xff00ff0000 5, priceOn 0xff00000000ff 5, priceOn 0x12004800120048 4, priceOn 0x1111222200000000 4, priceOn 0x2020020220200202 4, priceOn 0x33003300cc00cc00 5, priceOn 0x4488448811221122 6, priceOn 0x303c0c0 4, priceOn 0xff00ff0 5, priceOn 0x55aa000055aa 5, priceOn 0x50a050a050a050a 5, priceOn 0xc0cc0c003033030 6, priceOn 0x8040201080402010 4, priceOn 0x82004100820041 4, priceOn 0x50a050a00000000 4, priceOn 0x606060606060606 5, priceOn 0xcccc000033330000 5, priceOn 0xcccc3333cccc3333 7, priceOn 0x660000006600 3, priceOn 0xf0f0000f0f00000 5, priceOn 0x3030000003030000 4, priceOn 0x5050000000005050 4, priceOn 0xa500a500 4, priceOn 0x3030000c0c0 4, priceOn 0x3c0000003c0 4, priceOn 0x550055000000 4, priceOn 0x55000055000000 4, priceOn 0xc0003000c00030 4, priceOn 0x202020204040404 4, priceOn 0x404202004042020 3, priceOn 0xa0a0a0aa0a0a0a0 5, priceOn 0x3000300003000300 4, priceOn 0x3030030300000000 4, priceOn 0x8400840021002100 4, priceOn 0xff00000 4, priceOn 0xa5a5a5a5 5, priceOn 0xaaaa5555 5, priceOn 0xf000f0f000f00 5, priceOn 0x22002211001100 4, priceOn 0x55aa000055aa00 5, priceOn 0xcc330000cc3300 5, priceOn 0x5050a0a00000000 4, priceOn 0x50a00000000050a 4, priceOn 0xf00000f00000000 4, priceOn 0x1040208010402080 4, priceOn 0x1100110044004400 4, priceOn 0x2020020210100101 4, priceOn 0x4400440011001100 4, priceOn 0x5500005555000055 5, priceOn 0xcc33cc3300000000 5, priceOn 0xa00a5005 4, priceOn 0x824100008241 4, priceOn 0xf00000000f00 4, priceOn 0x5500aa005500aa 5, priceOn 0x5a00000000005a 4, priceOn 0xf0000f00f0000f 5, priceOn 0xa500a500a500a50 5, priceOn 0xc0c0c0c03030303 5, priceOn 0x1111111144444444 5, priceOn 0x1144114411441144 4, priceOn 0x3030303003030303 5, priceOn 0x555500000000aaaa 6, priceOn 0x8241824182418241 5, priceOn 0xaa00550000aa0055 5, priceOn 0xc000300000c00030 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 26 (pickBlockF k 13 (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0x5010d0004040a0402070014010e0106000004000f010701050001000001000405010105020a10020e09010b080c0210090009010003040103000402000806 (pickBlockF k 2 0x40200010a0004000400000b011e0009060600331f00000e0004000001090009080b1606090107010003071108010d0002010500020a00000301021202000600 0x1602000400030101060f040c020001090c05020200020000010501000509050502000300040609080104030d090201060a090b03000202030414060800010001)) (pickBlockF k 4 0x1000208000a050500050000000000000100050d1203060408000c052400090d03250005060702040100000701000000010607170c0a03060106071104080001 (pickBlockF k 5 0x1010801031300021a0e00180e07130a002507051505091714040700030002000900020904110601060300020105060d0303041a050b11000620060707030204 0x70a2b000f081f000100060a0200220a1100000b0700030b0502000c060103020101181b13090002001100040d000601310001012402050409011b1503000701))) (pickBlockF k 9 (pickBlockF k 7 0x30b06100a11000c020002050b03040001112c0e0200000014060000020401030065041302140005110a0220020002041708030018013c0e04080117040200 (pickBlockF k 8 0x10108070b12060c0b080102000900000402011e08020002020001000039060100020007020000001d070a01030d030601030b00040a0e02021100081300230b 0x406000216040000420a0000030100000500010605020b05010409000402090001020003020104000b012a19010001040008030000061200000e060207141505)) (pickBlockF k 11 (pickBlockF k 10 0x80002000000010000030607000200021a010101010a0616030c000003000030160000051300000900000204180402090012000709000503000210040208 0x180c170500060c090e001d00010806030108000a0d0f0107190f0004090011000501000c0002010a010300410a02030308080b0201011515012705041a090403) (pickBlockF k 12 0x50a05000122000e090100020003000301040201000100000407030103060000021b0501030903181000020005000a070009000e03020000030b0f030a05020b 0x3802000004090100070306071106000601020509080302040b08000e0502000005010b02021802100000000200070a04100104090b0701010a00000308060504)))) (pickBlockF k 19 (pickBlockF k 16 (pickBlockF k 14 0x2161a000109030f0100100200040001000000000012050003040f0003040d050004030003220c02000d01000204090408030b000204040106020b110113080f (pickBlockF k 15 0x3061c000303080501000603060901030300020500020002010c09030001042d010c010e00000109000c0c320e00002101030002000c000603020c0207040400 0x100e0502040f0805040005150802000007000304070c032200050d1509000000030200100002032a020a0c43010a0103010b3a262c100004080007030a030207)) (pickBlockF k 17 0x20400100a23001707070c011201010f01050a0300090001000c03000003200e04040637021802000204060007030102000f0107030d000d0005040201050000 (pickBlockF k 18 0x1000501020d0002030002020001001f010a01040100050001080a010705090106350c1b000b070005080604000100010202010d030001441d0507031402 0x1403000c0104050204020213001601110c05000604070100010f0b000b07070000070b010300000800060f001128000101070b010101000100090004020a2201))) (pickBlockF k 22 (pickBlockF k 20 0x804000c002702122605050703000402002c01120505030909010100040301020409050b010000080031030100021f000000012101000308040506000706051c (pickBlockF k 21 0xa010112010c150104030412020605170906040903000a1113010015160902070000000104030600093001000101040300000d00051d06000a050c030202000b 0x4460f01131204020a020c0200070400110902000d004d0f01000900050009020002050207020113010b0100050a000002001c000701040009002000022d0203)) (pickBlockF k 24 (pickBlockF k 23 0x11020d000e04001e032100210c05241407090a0c00001c07020f1305010a0c050c0405170d0501010c020501050d010006010f0606030906000201000b01001b 0x90113000007080411030b240e03020100011c0900190d01002100020137010300001a17000905000231023d0502120d0009140105040f3203010400013001) (pickBlockF k 25 0x10100100801050000000201010104090403020508012400000015020f0900020e300704002e04012506001000000603051a0f07080d0904060c011906070106 0x1a031a05090606011a1007181300060e0002100d06030416110600100118040d12011c100e0d0216010007061b051d020800100a000701071401003c00010c03))))) (pickBlockF k 39 (pickBlockF k 32 (pickBlockF k 29 (pickBlockF k 27 0x207020d0000010c0400010d03000008080000090e040503030301070e2d01040011001302040010040605061d03000c060c0002000100000f000100060f0907 (pickBlockF k 28 0x817000100010407164700000004150105010405000600110904000f0c020200140d000200230024040b060e141a00020744040c02020901030b010108080511 0x23b07020200040500020009081101020602060001000109010704080e031c00010b07070002113c0402010c0009080207090302070700080b3408030210)) (pickBlockF k 30 0x150402440000020f04070a0b0d020100003731030500011310021623000208160015010200002802020209070a10040104031401110b0105011004043d090e (pickBlockF k 31 0x109070005000f060703150802010602050703020402010f05000101020015032615070024080703030e0f1c0b010201020000030c01021f160d010846011b05 0x705011300122d001807020100040901030c0702020900060001031300001d08090f030e33080203060d071111021604001500030200060b0702000c001d0026))) (pickBlockF k 35 (pickBlockF k 33 0x162401002e0a00010c000301180711000000010427070d0000020a01000b01000d001403000202200d0007040105021d01011600000b02000104021609080309 (pickBlockF k 34 0xa2501230105032c14134503011f1b0c33011606221b1909011b0b1a001208071c0f180d1306024b012c060016000005070d000b070124010323040000000407 0x102021c060601031c060b100000000005060714150c1600460411083103080600050b032a320704020d332204091404160006000911000600010019040b020f)) (pickBlockF k 37 (pickBlockF k 36 0x80d10000f0a09040104250b0d2437280226031b060c1316030304000737020b030005170700270e0313000400330c081a0718030e0918000244380a03661c1a 0xf160025830704002a4301000000060902000010133300140829030005090c0401240302000d0f01000a00020710001e020e000101030a0b050f070a05010a09) (pickBlockF k 38 0xd1d02041902043a00140002070304122f21080f0f06020d0000122c080a1100001e025700000d00060c14051c010d0a0917002d05030e090601022f05010502 0x4020a000d1848050738010c001809100202180000150003032b01060e570a000239090000150d08000b33191b03071c0e0f0200001d270001000e02050d1700)))) (pickBlockF k 45 (pickBlockF k 42 (pickBlockF k 40 0x32b121302121100012f0110292902311b1407003337020105003a1a03162015040622012a0710060100014000094402000000040003042a1100170143020a04 (pickBlockF k 41 0x5080519000a280f000304120b063e1100010c020201080d05000003073b071607040a0e010105090004060301016204050e000000021e102d08010a00010d01 0x3a022d121300310e020c130100000719130007080d0101050d031e0000071433061e0311000f023301340411122f07060608000205160539570604320d07)) (pickBlockF k 43 0xf03082104002f000001240155000b182a00110007020f00040011001c001311003a01020310100200014f0004070724092a011c31060009011b0028040001 (pickBlockF k 44 0x1a0918278141120d01024e030843070b1b16000400000804950400050b0400260200020346060f00050a021101020c03060001140a00106e01072532010100 0x601000b0f10010b000600382b310624041f010102191c06301f350328000b2c000b110000960a0a000003030110032500000907010043500301210701222808))) (pickBlockF k 48 (pickBlockF k 46 0x19130503030b0001153d07028126011f0410001d4634010118032e35070603120c0101000c1a000100030302080b0a001e010718001d1e074b02451117061002 (pickBlockF k 47 0x103000014297a020815100d0c142105295a120f3500092007011e272d6a101b0902051e3e001a0101290300380004040936003b000d5d4a03a6021e0b012a08 0x4901020451052127061c21195602085c0211771d02050d38080a1c0a180d0b0e210507162e0209010c3b010106010105000717020a0904021d07012f0f010a1f)) (pickBlockF k 50 (pickBlockF k 49 0x1c00280601024502031b290007002905004b0801175a00343c1f83210b07040b000e0910021d000e1921070b1b16042c0805340b011a021a0702110700011522 0x10702070319011a1d0000003800045b1a000f120810040900010f0210474012001201052e16020200020302120c0705002e04031700580505101a0314041301) (pickBlockF k 51 0x104582804024c0008340102002111052f0022244302170913022c001f000313523330233734040630090705110b140009010d05020b41180a01204a0f120a 0x301214340200))))))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 87 (pickBlockF k 43 (pickBlockF k 21 (pickBlockF k 10 (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x150002a1d5abb8c0ac0014cc21c2f101d6765b1a1845d6e4001ebf100b93a5c180a18042530352c1224a84b68f55971240022bb8000469a3dc4ac3f8182eca001100480749280065 0x648006e345588ce2cf4194934007b150a20022871d8b429be9fa00003610c00738957e20109a1ae6d0606d30d449a300278569d5e27d18855d8ef3b13830345724d76c63238956f4) (pickBlockF k 3 0x308286aaf002492000109f93c08519943e0677898583f0025cec815990436eb5d40142003e974a0b9001940050782c5a43f00bfd980f4201148385c39974880b29c20b7262180071 (pickBlockF k 4 0x33970aa001383ed604000107f2b80124f40000178cc7436446d97d101a60032001a22378a00c8006a0001eed370e4764870a002ef3083b05a6111bc8a6382d93918ad41b6d0a50 0x580e8f3c000869a6f155ea0041180867946aed8c57762c89e542c119345764bf1fc0025945160c1302ca2d47c0301c695ab7c28c26cb59e00a3a19950010ab4df47d39b596aa1))) (pickBlockF k 7 (pickBlockF k 6 0x749fc5ef13a1f1420038a197c0076b940000178995c780010d1e3942124d4031c9a52a55661e1389b233d478861986c0e2e5300862991c9e4568922a3400416a345d0ee7416d082e 0x520012000199680c0d4139476bf48a81aa440baedb4ff6a80160e95796142c5002f4b60070bac000851800d43300181cef4031a09a00003091ad11e8017a810c97406e8001c46a7d) (pickBlockF k 8 0x41358b825122c00086001e5d6003c044f4bf638015c256008d56dd40aecb291631f1e01b3d09902883e1fdba531c268eeed3d9e5747b5e0dd421f01275aa00682b9b200540c9da5a (pickBlockF k 9 0x46a1932616131132451f33900e153b346248218b1d84c169b94ee64d3fc00002ea647c586703400276c15878b84aa8c04003309ca4c06f3300c1d5ea1092de64b24905b218d400e6 0x5131800504ebc56092053cdce655c93cae3200259549d40ac59afb00041bceb533859e1a609ccd4002aa700693460c82ac04aa1152605f8b94a357607110010f9a0dcd4559cd2a0a)))) (pickBlockF k 15 (pickBlockF k 12 (pickBlockF k 11 0xb861c2b87a8e00ad2020b9ec000029c22a0088017ea16317cb40d2a2745af81283d3aa74aab03000051a8b8c0052985c13501b13cad08398880006380d8b10f1685000749800049 0x722e94295000b4bad6000bd9ed71c3302c33002b96e341f08000e21f8b5989c5fbe93edc6a848e250099fd4c002e000cce14cb0c641f000ecb0cb15b1d104b00a8166580aaed7aa4) (pickBlockF k 13 0x11cc041681596e4067b35ec005e2ddbce81635cfacc5cb24643908b98ce1e47048a0515e3655c9700140b4eb23b8484204a024ac8d4d8e024a675328eec12615916f57a824462e (pickBlockF k 14 0x3a820b604513cd746949bec0e745410d5e84000ac32ba2e1ed9a0051b759625569a42ac8360b85a001988c34710110d868869941b800209c15af621801f62f6b0ddec2910839f207 0x801b09af40f9c118d02e3d426be25304f489002d56c0047b609a003dbf92ee037184bafa00000b0ff08a8082090c8a544fb1fa70669c79868267b5c27d9c793c801b04170380f000))) (pickBlockF k 18 (pickBlockF k 16 0x2a05c805216098300b068013ca4002ec54871c990109322959cace4b00400290daa44a822980034000030998877e85d4200191cc28ab298004041611ad2008719496a7b4b32514cd (pickBlockF k 17 0x211700007002b400ce000d198c900000ee8e158cdc08d3722db8fa2e90dd241000fd86cb48325420c639cdc25c3cb49b4a93a9503e074580188265005cf0fd6d26c7ebc243e87270 0x2a8301c00318b438bf020b800d56c1f48c000019c00820011dd6136ca095cb2168b902bb120e4a41353b0ce20063b4400840c9750a3c3a09572756e078105f6d33d2a4018b7000d6)) (pickBlockF k 19 0x7fac95a62252448470270fd98a2393a49a117fa5400ff731017c262c001523e2a8002afa14801280e7c0bcc0d62f0f452df003ecf0776fa7d1400581adbc374bb359e21588d1f4dc (pickBlockF k 20 0x1b4141011c3c727d8014c4c7501902d61280c5c00003350a2d7b1707ca77e3fdca56001c5aed86f1b558d22c19c42ba043d4ecca011b8620113b4d181e279cc30fc0191800ae 0x588182c000015d149c0b2393c10708bdecfd6938134c6642781618003d800006e800b0786e3a1780c510f066f752801ce3c3903c0e6c29b550a0003178c45560ba4fc274c8000017))))) (pickBlockF k 32 (pickBlockF k 26 (pickBlockF k 23 (pickBlockF k 22 0x71ac59e2f619b4b4b305b3934000a95178aa3f0e0001d7295c00fd683485e202734890762a8e838bb74bf134806f8607c5d0c2a0107f780ac0004233108ec914810005a72324c42c 0x6707800285b820b00e4c3500000122c9f844473d1c6ce488e45ee079a68066a002b000902880194dc000ad10eb4d21824f91280136e85ba08343457b4c722400321667f2abbd14dd) (pickBlockF k 24 0x7088c00b300001162e2fad8b66000311d6965d00000b200309c68e523b534866b811ba325f801c0f2000c4aad74c94ca2c03026c18e800001aa056016800ee5a9b4002d1b1000e00 (pickBlockF k 25 0x6c800b8be2c064004130bfce82019be57647003ed9ad30025416005831950fc779196818473b9b29c4e9c5fe0000001701a7f821002b003b4c48f1a96c8afa60001249c7ab0dc056 0x491352c1077be554d23780122f24d000c45d2c834008c1e97c96f667a0cdc4b55169566c61821320100224ee5b000848639003191c8e26964e0b74500174b50017504e565a6dbcd6))) (pickBlockF k 29 (pickBlockF k 27 0x32270d87919b8c540064aac00a25881db8757809400601003400697e94cb4f241990047f338012cde00128f44f0c000b494001a8f83c603894cd4001d8b0a548345ce7a328edc685 (pickBlockF k 28 0x608c0f6e6188b400be7522d5c7c5d99d6c2d3607c006333001660a5e2948cde36074480f70bec54a3603bcd85b310000006161919a5d5a090ce6c00070a867510d1a6b30005c0891 0x234e4f1189b468525c17daa084389c005d30259f4007531800b9790b428c5659ed8238099d40084011c496902b0752a141423400862c02c5a000003d78e605801543b003240054)) (pickBlockF k 30 0x60016a500a87c00c6740f4626a000610aaf07110728e5f30dda24001742eed1babc569404815207f472b4406b560a80000028a8de9c43800447759294a8a50a8012a91351a9f4ce (pickBlockF k 31 0x12ab200d676209840061bbd8eaf01219f08f003dc280046a6806a8109d4fc0000879167177a048c0321a9c745534afcfcbb7e0510847540959ae03c298ec6968330169144130e400 0x2f3e8c4ae63064f849418b808316c8514e053900038730a801ea8d710f1d06d0b865cc830121000a4471400c0028164cad623a14c6c54d80944420407de26f053895c20418011214)))) (pickBlockF k 37 (pickBlockF k 34 (pickBlockF k 33 0x35a30d41700388d8170b8005c7d3e28d70f35111948db72acca8b6542a40200001d01a00760300040002e14a057228d70ae610ad304a608c0028112a44e6d75223954be3484d9cef 0x4248d2123f3e4b8b81236c00d22e309c071642d1a8db2fb89a800788008aa77e8006a7264308444956b6c00b172b61d200123b85cab4284d96ef7b134ca6e5a19994400ea3c00ac) (pickBlockF k 35 0x443645a62621e5ce0d792fdb6ea7d2754232269c5e4a43796c00b4752a0a62800104b26623089f2ba0000004510031000da10350160045818d006002697a1d0011d7ac86d9500096 (pickBlockF k 36 0x1a08a052590400970583cfa896390d1ada0338500401b275fcd81809c345340b892c47662f448004a8b084e611898009b792753e0000240002e7d13122857c17c66933b1b4fc39 0x533d820743184ccba322ec48db7c22164003e8005ae51ca54e02000018b618278e41c001ebbd747e00021a2747e3640099330d000002eacc008e0e92c005c1ab988245100c92663))) (pickBlockF k 40 (pickBlockF k 38 0x41a157a854297d8ed600310b4f24286880ea6312c1ee777a8816ca1d285d471023396a3e6d2d1789f2e38d342c4d24da60f3cb10a800473685800679b158950f2a9bac7001497216 (pickBlockF k 39 0xa1359c007585496c929a6c0096799c8960005a1d72e61a93cdef500315528e6cb50dec867b389a467e0105aeb000f8a62462a918ee523acc00a5003d508f42a995acaa040e120f9 0x300128d62a000dea43f80176590cad534f80217c54d879a49dceb443b10eee5f06cb0006c80da8000f80008d141a35c4e7409c52000460019ab3679b4d0003900106424300000bd)) (pickBlockF k 41 0x289d0f2005d1a1023c3fb5d230011895dce944a44c4376f949c29006389946d003b974f03a0e158000589546cb0bb019c8a79a14bc0070369fc5e6021d840067001f0275d24000c4 (pickBlockF k 42 0x2429400ea208012c1d13894323b0a13d30596110450a652344ec1b0037c6abd419444abd1a185624f26a69e8c8172d94e7b0600064dc681c5f68d5680022ef0c329ae15002b4224d 0x2236c020039ae0ec454bbf03cc60c000606258aa0fada6395442cd000000c001937d1898001bc426e2b1f58e726118c000027314aa2837a0d92f970af02c691f919ac9c1d0cdd4d6)))))) (pickBlockF k 65 (pickBlockF k 54 (pickBlockF k 48 (pickBlockF k 45 (pickBlockF k 44 0x351e43c5c4c82e00bf248d000ef5137c064c5081d56631f80156bf64aec2a0505a489000002ec9800009a20000160541c000810dce6e09254dc3451b740016698f570a9698f974a5 0x78ad0004f2533da400752e4f41a50099c400223804c0056a79f42928a7000031180122cd1e001f68e15001a8216704816000cb4000d6000e97a0456008daae5c8684c1c0c9a00000) (pickBlockF k 46 0x66ae55cdd6336d968c000e93e5a4418800686203126b053a11daba1c804eae05c3d516336e3687a1f26801e0546687d4a1d0a3f56ef93f39188ce0aa8c7a560003c1a2b3c0008c0f (pickBlockF k 47 0x3018c00c11500d5468141e1d0c629b7d18970e2b400001f801dae81d220a8d0372180054731e566bb188004ef33c1ec40580119400e2399a0b84d001d5a8694a800a0133f189ac6a 0x1406522eb09b787e75301f84661651d9e22c600007e70321ccf4ce322780000002d4ba022796d4480400e8f6435bbf40ae22a938002c060e410fb00275c62f002987cd90eb4c3486))) (pickBlockF k 51 (pickBlockF k 49 0x183e800a861000e44e3b95048ed0430d963e4ea28a44c411d9c4823c96006e75a0540c7b000246404792a8000075801b2af3422d908b7ca6c700012a1442f568001283c33800449c (pickBlockF k 50 0x480653c07033f5a63e751ec00005fa50780077914001d582100005373a90e663b3a896d4002595e6a00054e2b677015d60e002b95e2a32138005c43aaceaf73e038004f770857e7c 0x6e83000b709a1516103b031be513b34000002a24880000aa817c90588d08e6c00099521c6c2e5fac9001743c866703d48f2592ac0e004d01c5e00019000068070046e2f700a8f0db)) (pickBlockF k 52 0x64984b84226401b2a113801ee39238b4a49b75239fa2106001fc0a3d800f447582c13a004c9299ed918a4d2ee20a9153c9377ab404830402daa00089f43afd340dc3438130000c72 (pickBlockF k 53 0x5129c86ff2504974f511801728e27a8562dc34ae8004f0890c00d649b5cbe5142085a0c4619f188f61a34092b7003cc004f0035050920013546c664801268f14ab552db209480080 0xa1f892132280022f31a2500049558714cce699453456031cc8a590027c00ab00251428e001d97ee1368014ef1439f55402603bc5471003780000000103c7a5520df0002aa842e00)))) (pickBlockF k 59 (pickBlockF k 56 (pickBlockF k 55 0x5db38047b7c8e85652178dd705f4531d640052124d4a238210ca211f2a5c87b499c4d69e739308669603e8da7b8018536fb23001fa0e42800b8616b000007764001f85f66001843a 0x6915972a82fb7dd46a088a8005925800a02e178f44a007abf8eabb5d9c5427166000704c060f4985819a64ce402b1bd7287232f0303f561a0062a7a07ce435272c0247e08b99a829) (pickBlockF k 57 0x82a8547800354001d2e249a2c30000036852937de452322b9d0004618c1c9076a548eb06c961620000328ee045f9f044735a1848ec04e355de295102924386298d42a028b7c0013 (pickBlockF k 58 0x7db9994130032590580c1f83a006a2890a62002c9041b0a8ec6e542600800902d38c00ed00001aa4341800682a33030f84f7223400e60025c32000707c0027102fcba550481d6200 0x6a8b4741e01000026b7a130542656259949b721c182f7180a446a3001cc009f428e454ba442e4f644742649a0f6b3c8f6200a40072a900259e63f49b65c0fa00331109364800e06a))) (pickBlockF k 62 (pickBlockF k 60 0x7bbd83a512796c220a001945c002b0c4cc3c629b07ef46b129bef41b940961b3e2283804458ccc8ef37b51dae2430b000a24f350fec073000ea5a17198a6566f268340750b91568c (pickBlockF k 61 0x76b4436001a80136c600800b4e73c3a01ee14ea3c98ae000652225570e0147537925fc91441b940ab7810078fb0020820777e2c88479690708e5a002dc1c0531181506c353140072 0x7433582b62834dc4996a885e0d71bbec86a26f8392c2c56ad1944e0fa4d90e456340ca3000094900058af4800019809d8fe1521d2800640018e9e152dcf6004f8d9bae8003c44ed8)) (pickBlockF k 63 0x2000600582fcdc2a22001f2094397dce82560016a8d2b1ec3e282680000b143981c86d59000000b002fdb08c6a8b81a614d8b098007c001960406040043b57819beb37c38800f5 (pickBlockF k 64 0x7728502001210432ab002c872814e06dec7677bb8eccd002c5b0d9002c882f000001086d5a801e200281c83c376713c00111287d0cf1741842a4b0020c70000e18c5e60000017e6b 0x1b3bdf80029b7d10ac18af4a0003981492a402a3932d6000b050936f3a8b4973a801e439508a95a8e29a0976f208990005b3aae9b2007c2c41200719ccd83f003b9764b112357691))))) (pickBlockF k 76 (pickBlockF k 70 (pickBlockF k 67 (pickBlockF k 66 0x1c800cc0d6d80068041e925944f0c1b412860f001247f23b94948f4c969c08756a5cac264293df2e618364288b40970e86620124e43f7f13082922e960e6b5693cc802b5a97c0000 0x1b1c5944d63aacaaec788390c78002d000f109801049510188cab01d1fd6eac6780000eb00179808c6308c007e1733000cd0001de0353c180d0f517025ea2e1616902ed4bb34da60) (pickBlockF k 68 0x5b801b408263bc5400382b55a200c9c90ec94fad800005b2fdac1e4206d4c0035040de275188816db0020de2b8103940a3a443b114583d0ac24000038cc6830e00110f700200503e (pickBlockF k 69 0x80118884215d42112a000f8ec0033daeae088dc5e9d1ea5168dd7d8dcae8f60a9800377d11400003b8e8182b09b39e0813e981b814800f400876437c5eca61800f4eb419aca633 0x3f0f9a893500c8ca9d5aaf8aefb57374ee950d93d14f1001ede0e925af06aba043cdb6082cae552fa6f80df679563597ae86d055fcbd599cdce996b2eceace002a926a963b580841))) (pickBlockF k 73 (pickBlockF k 71 0x4480000327330c6660313f55ef72280cb200400988a00352a1d00001a1c464f23075ac00532391c2f000012232101cdb4511cb212830638688ee23800118c647a79228c5aa314e1d (pickBlockF k 72 0x6e84cb81e4500178006e0000000238a400ef57a3c00c26d968004009a9d8055559053a3b1da8d30da50ab9428a1fae4e0e6400a482f55480000bb5103914645f314e497401456cd8 0x3d3486a0026214d86c11a9c4c00742d086a22c0b9b63d3b2c476000032ce2725e3455a64128c85a410a92dc4da6d148429059868a4b929bdc003356aa8f0542eaac3ed83f0006ca0)) (pickBlockF k 74 0x2d36d2c7f5607400134dc01260008801a8c1432050ee162b00705c539e89a61611b596008000000f617861009873800d00075801f8114996558fb4a23c7ccd34001984b1700200f8 (pickBlockF k 75 0x7dbd53c21008b9c4002e0a08e0058371ea55539c8004f2b2f47eb44a8791e2d518dc90133333836ac1dad9b0106f2096af1588016a330f000f85f2f12822003a3c5860237000a0eb 0x355a00008b486a004e010f60000325a4851f3fd962b1d801fe564791d681709800420026be578436f151d43002858f4e83e001e60058a9040006ba0df8947abd96700092a5ee83)))) (pickBlockF k 81 (pickBlockF k 78 (pickBlockF k 77 0x8234f293189c5aa037db2c92ba003b9442853995d64a00965aa58001906cf275b10663d34800786c328e8d2e7502e83c617e1b45c243ea31bc0051b2976910037000ae4f8d17ec7 0xc1e844621dad474cf44b0118002984cc84f413e800005e9d85a2971a5c000f2720070180f1643c40501ed30c85aac400c60f35de484539c9760066a0d70ae7f1f80087390bcde48) (pickBlockF k 79 0x3501c00281cacc1c5700aec72000030000d17b375b4532c32918d026001cac4088a8b0197b1d1c88f2101800c720800a4901f001bcb0001e85c51000e526007715972ea4f9414cd4 (pickBlockF k 80 0x4eb10b2cb000a0b4b15a9ac945672068aecc3b2b8160042be86ee43e80000413b9a8ad001e0796c850038d241477895bc963d9ad44fc25938008a00049ca9a2a0080e20480d4003d 0x64020549e1bba42c3d0a26826ee341213f003a801ee237c8c5a60b5c315a4f73c08cc0fa4032dd671490b546c000191ee6d3092c227138001900d2c1093a0a5f81060904e3a5c49d))) (pickBlockF k 84 (pickBlockF k 82 0x200009ce229001c84129a45d0321fb05cc007599800e777000da003d380005c25001145f7524d5edc001f8180034b91f4d90f2e420dc7bb74003646ac9e4004c938946533a4d6c97 (pickBlockF k 83 0x30b49260e31040484d638157428368403a1a2c209820f3fadcdcda1b9a096007083062c75e2e800265b1a166da3c8ed6ae46f26528184ca4ca8003c001464000000d4cb2ca0cce1d 0x1895c82560035dd2bb29079b2e17221166182cad1c6e4719a000bc748c8364170a9832ae5fa99ae902f10800650401c8ced34bdd5c7332accaccb3630094fb148008c51691340cf8)) (pickBlockF k 85 0x789bc149b54be0bc8b0787001002dbf4d8001f8f480cf1a8095a138037500005405838000a9d4a40037800384e05139daa07f9dc34de3d0d45832570c136003106c5c84660400031 (pickBlockF k 86 0x21349aa0027124a8ff021543aa371b78aac201a95be984db890a622a9b902ec243793241502a0c43777ae888be108e1fcf3728986c005119c08e16d329fccb70b2cdea707bd15663 0x3a3c8a600299d8e4ea2e000ba4142000bef67e1886e25001141000002546ec83c1049e9403a5408ed6e9710a07003fcec3d4d090b8e64c33800db4a22400982614132a0292797c00))))))) (pickBlockF k 131 (pickBlockF k 109 (pickBlockF k 98 (pickBlockF k 92 (pickBlockF k 89 (pickBlockF k 88 0x20184000d92140c11c3cd0ed90e94d260048269e0112e1dd16bc72ae5f4304820cfe7d641541e4f03338d8f34da2448a36500066e62d27dcc8b192ec94006d24188c74eacdee38 0x3100106c04c354a6004c9cc00866e2413c384d1d9f6d537b359c4f6b13c2205411b1cc986b26924ca3a14c7223002e000b107a48c244708c8208743a5968dd00119e6c635980941e) (pickBlockF k 90 0x51075f80130180ac9b000e06c8615944ae00000000cd4479188a7676a113ac41509044ca6ca6da600339d0a6e4011980660713417600150150e00519282aea5c331b6fa66ac0666e (pickBlockF k 91 0x12862765b921ec000039894810007d4a002b000006e5ea1890003b2d1fae01da2daa79003b0cafe4d00000531da5db0de62260004c5385826c10392cc60115aac0029188a160df 0x721b834c85819800f8621886ed800165446f2b80110761f85000c709800a40000360a01976801e6e3002ec3a445a801220d14054c46403a51880325bb1f0bb55970f6944f801b08b))) (pickBlockF k 95 (pickBlockF k 93 0x761b17649303e04ab459b14be097624d82df66ba43c000b8bc0092509d15e351ab8600ae05170000044168ce5778945381978151120558104ea040000a00617e1a0a4b618338c6e9 (pickBlockF k 94 0x2c0f2bd001b000004f80018a93f0211613553040c431c9e510475036096a100401986b1e9bc0066493b0eea041ae456354aa591050272308cf121984267435001fc003d91cdcac 0x15b09462701324863c0a1a034ff179b0001e2f1801a0029b99a0e002959c0840027c2ab547bddb66f4f00024c139b4c0e53782582ef34e1bc582b1eb5da8f35a88c00f300210e8b0)) (pickBlockF k 96 0x2716d3a000013cc6006d97528f5000f000005b87d54aa7ebf000d06f29c001b760b9b65e0e321a2005f96878f71a19c00982e1c1280400394b43b45001f4c071874d8fc5f00000e3 (pickBlockF k 97 0x280fc6c7f602b44ae70bb0d98c223800380939000000060bb80226398b01a0056944d4fd0d881a4000033cb4e672920ccb944ba0541d6534c426d26801403927224f843139f1549a 0x7e235985650401ac9f4d8bc1c805200090e66c035ce7b001d0ea5000081ee0071bf53e5d57a89640807921de5759801d0266809912403338c9807593386a4c7a8009eee1ba841a61)))) (pickBlockF k 103 (pickBlockF k 100 (pickBlockF k 99 0x64959e819539dc36ce000c4447b18a056a7f162a142d54cb39d6cb73abc5802001c9cc371f351bed17115578fc499703c6822b407007699ad428d24b596a797f30970ed04968da31 0x449b5a60b003c800004091d46f210894d665308f13c5a08000c89646a4c00100036474af309d9cec6219b05e2f77959a8e51fb0c6e87689b9200a5c0c5ee680f0a95c8f5f018fec9) (pickBlockF k 101 0x7814d8000319d8cc463a2c1e0787a201ce575a2304edb0c36990ed7e0d000736821c2a7800001eacc0180084b46faf8647c37ae4fa874f365284a5a8017abd0f37cee4100111fac2 (pickBlockF k 102 0xd338348770908a8ce438c82c316817032ca58965aa5f3a13dc81666335e03614871ce364fa051a457b85df400610f8786b1e2e17ce548001ea0c0d3b06ac86f80120fa418d8c865 0x40a3400fb00334006a22a702c4d09801b28f000bd7891760e0aefd78214a85b1580000d61f1c95e004b3f85c2c218e9ce9f592e5180e29801ccc9191c0b6c67d1c998993198ddcf1))) (pickBlockF k 106 (pickBlockF k 104 0x4eb3000cb1e000e2007b061e0000022cfe00340002c0029b88cca273a680008801dcfe2725289dc00012a9c6f95995c5e556a26d96036c10400730ebbdec00000c1302c450cc7eee (pickBlockF k 105 0x2aa2d64a14cad1e20019068005f689a800801ca8d209b43055feaf4b81586601a3f0c0924b1a05a0000000ba3b653e0467368000440f00144a8006a904723634069a45a1e86c00f5 0x168f546e70038c707457801cca4350bdb4005f90090347240174d41dad1e6706511c58ad4d1855e4643910aea7000b12a355e309a26433270863f00001182f29801aa6f00074045a)) (pickBlockF k 107 0x46915fc3253a80f60021895a600199e1acd91811992004287cb0c36800014004aa70783034078007a58ae922bc75b7c0000003ed92170d145d0f67a96d2e8f690d400390d1b98cf7 (pickBlockF k 108 0x780006874001f0846e048112480368011c004b2d8e6eb4699000da5f9d55c84628b1e87243000f671531d5c4a72f0b4a6cf1a93400193799000000ea0ca48257bbcf64c00265c24e 0x3e351dc58000b56c030993424df353f126f105130dac60e289b400323a8a46376b95c0cd3c2819630003a4d0c6608017a1c5b978cc860c3f01c000037414d37f07d66f5779ac0800))))) (pickBlockF k 120 (pickBlockF k 114 (pickBlockF k 111 (pickBlockF k 110 0x652f00029003555e893dadd72003f98c003f4a23450e5229ddfa454c0c1168967b75c2d66815400c412a3530001a80116004a331b8d073a10c8717a8e8dc6857ab9160258800eebc 0x32b90ee731e9d8006575880b28759021caaf6a0a1500014b3400694c0753e9d36a2976753636442dc2392000002c32df2f253375223c00001ee780c8085a004e09434b726be1b82e) (pickBlockF k 112 0x5600142ce1cb500000798016e1933bb1fef76f3f070830009506ed651d088b13da2cbaee0896184ed318516a45001e194636186d2c544b2f4960073058001f5bb48225263aadfe00 (pickBlockF k 113 0x70a9e007e0015dd0d5002e59a220eaf86a1e48000ce8339139188c462646800341793aa55eb083c95382ecba00508fdea675425d5c4b6eb6450a17b02d7eff53001ec7f4b9d02600 0x36859920f068012e712faf1ea601739ce210502215827458000000742cc0031202c1a0fa78aa818dc8000154dd1491d182b7fa49ea86563dcfc2b7f080c84334258ee8605af92800))) (pickBlockF k 117 (pickBlockF k 115 0x28bbd245c47bcd38844922c127150800c80035100244b75000f05a6d001a4f13d35092d90012564f62c94800264c0007e8f17a853c000f80000fa1d800b00000171841f44931ea7d (pickBlockF k 116 0x7d9e8009064b7d288e69bd1e6001fbf90e400e801fe3f7c904b67a57801e06920361d867001053400443640099232803adb78a3c6cf77b8c0640032b79c8bb351855c006c9f09800 0x19a5d98003734ceea909b41ea11543486200200e110382e88c00f504910f8fd63ac020561022dbc4e373c800d01abf09ea07d1f5bc0a4e0cc347745000a6c25816dcaf742800d862)) (pickBlockF k 118 0xb09400e74916c9cdc551e01c9007a85ae4e47811dc0001a60d6320eab00c173c1cd9a0051079b67f003189600059c016a62704d6c974bad91660350f4347e718014400000115841 (pickBlockF k 119 0x593f42e1719898ea7466219b40007bf10a067c98d626b7211d08375d88c00a252820424200180bed26a979a44f2337940bb5102c6486273cde4006ba4438166b10952f61a1d5442f 0x713f13e00003841e00200c1a5003cbe834c100025a2692d10ca8605297866970722c004f24864680072279b0012880000aa0f138b6000784858834e02400f464800ecd3668b07210)))) (pickBlockF k 125 (pickBlockF k 122 (pickBlockF k 121 0x211c4dcb76698c00cc3b390d436002f402b03809800dd372980400720505a8a291f8aac420940fc3a001dc721a6da30004a718189a5924ad102ad709e4f2f55ab740a0064be8a6ec 0x7d89000490032c000056ad850871f37d9a0864235f8322839800f1003ac00b45e80146a71e1e93c592ca30004a8025cbe5929b3dfc5041884000016894980031a6000ed4780068d5) (pickBlockF k 123 0x4b18570bb542fd444c342d172660923dc4e82e3d868a01b39cac006bb00006527aad105174860ea00801480eac783502e777127018441d9d460d50032cd4224db317cd9652d0d600 (pickBlockF k 124 0x5ae923007ea0574ab21bc9a4ca003bcb4ce4f2596c0027ad1f00075a501c0506a34e6dd180008e472f0d0007f3c96860ec0016c2c042c11c346e4d800007d5429c5a9656800002b 0x321e580603532d406744bd0e8003c000f60001145624439be98c690038c7ee91231d06005f801a40c0b2006a7e411d4721572890c46945a354ce2613056aea03060ec70578847a17))) (pickBlockF k 128 (pickBlockF k 126 0x32e0f42274bb444dd651bd64d8000c92c00001b5445f00000008c00065b4474514160d5018f800770217d2eee21b4cdead13bc5ecf70006408be1eb550ed8573a4625430809d600 (pickBlockF k 127 0x33330567f4a818340e0032980907801c000053a9da6ec1a2a0b4002b9206ef4762804af74d089069e3f295801e56800f000021eca00670a35ec00669c8f8d05b8c5540f4b814009e 0x411c148c425b214a787ca047c0048135162d6a200aa100403ddc9c001509c8403801227e03b4c54001b8d000194f000001e4b801da2652b81ecb320b8910d137a6092df002d4965c)) (pickBlockF k 129 0xe8d1c4ee002f536000c83584471d2bc2c8769a14206b0c161b600003a0981004bb5c4e004009e06b53a3c128e16a70ce51383bc4ce06c12c008d3b3849c9f6a02c90044025446fd (pickBlockF k 130 0x2a8800000223c8180079990b2d5633096c7f6eba1aaaf33a997446391c17ee1000cdfaf66c000c442143ee00ae6c15c087f048000c135fa4872b2090f4a61a59b18bce87437c6abd 0x59320f484362e8509c003c5b05e1682596f4708008ee86212c302f6daecbe1e65008002a02badc2a7001a8c6d61384400f772961beae7f800c8005f82400d01115c1800513d4b667)))))) (pickBlockF k 153 (pickBlockF k 142 (pickBlockF k 136 (pickBlockF k 133 (pickBlockF k 132 0x6e3c94cec302b5206c3832ce200003893aa5278003abb6c850463722001221b688d9f8c75d30dfe006f18c34bc26370ced93cc0200cf261e8da542f2b0c8000001954007397cf2ce 0x163a5c67e2c8c070116200058507b1a4da86782d8000000040faf000285de0d020555cda490145e5666a55283a6ba4490474c3c1de4038a644220408083e961c1d122377c0015854) (pickBlockF k 134 0x7a800003d09b759a933c2c4f2005fa484ad579000f6fd70860444a7d39c00c35e9e800d23d31d7a006720562001d934d6741898c261c11bb8808e301383200170cc0a4a003bc7caf (pickBlockF k 135 0xbb291e6b208d0006e57001986031a6000681380024c45914c6adb16a1c00547d800ac0000001c6521636544d156375349f200000001002f40800392616809350880045260e1f43e 0x64ae0ca720004cd01346139026574a0508003caf5e411500f4ae477a0006e0061204840018191d2c16bb512ee70e9bc4ac12197d68e96631988427995c465a18990ac6a69a74f8fa))) (pickBlockF k 139 (pickBlockF k 137 0xca594a1d0031ddab3299a56a4e5424836c3090009a6244978f4aa072cd3425401a1e8ee0e2657ecf08b7830a711a242e4e000392066673edecca7f0491062539a8fed17b0ec1400 (pickBlockF k 138 0x719e5fa73560e13e1418ae1ea816bbe11ae76216cbc7310050c6647c22c8a4e54950d29f109486419172117e8400370ee7b49aa5c42d5d040ba5c439a51a8101a19360008a7c008c 0x160003c8f4b10c24de000a03caf6d001fe0053a44185f598a1e2e9259ec0090672bcb85514305ee690023c00bf7734c00c72e1c43a695fac16cba4e2184e00060d9aa2c52a34000e)) (pickBlockF k 140 0x1251dc70003a8983871ac514ea092a934be7f800c40f6585000535717cfa7d0038006cd2023dde004da6ca8e80027dd060750e8d2a56c219a6193c00158430011018590480028b4 (pickBlockF k 141 0x7c0006c3a71bb488310a3f598d24ab159a007a001124c0000046766d3a9fe0025000000f00270ca60309b8f0bd489dd149b362c0bcaa1d08c3a446aa90c2730000002167fb9472b2 0x3bbb8cc3f091bd14ee3f835f40004ac544f36fb5478ee1b8649cef2e8fdb8fa2f92576390011dd8004ca64ca9626981fe8d2f000c2f06da3d9600001f8007363b406e003517800c3)))) (pickBlockF k 147 (pickBlockF k 144 (pickBlockF k 143 0xd2b1243855001420f00390006f0bb9cbafd6e138b049309dd6a8e0029858f23b184be4925a44080540ae0e800251e000552b1a5d27a0181c160b643e988fd4712946391118000dc 0x711243e8f000b8522c4f3f1baa960a8074ce361b0c2c71785c0200608a82a6e7c95800966b0ac2600108786cfd36000a4cc78185b67e0000166154983954d437155d69a243f482f0) (pickBlockF k 145 0x33bcc808a0120caea838b953ecb4eaa852d51b1b860004a8092c00391d950461ba2890041915000ad532f000f019b44bc71790002c027901ca0006e338004d003ac00691a8f14c00 (pickBlockF k 146 0x560f0a827488bcc2e93780038b76610daca31b164009f4d08988d80001ca6872080190e355b7428ce51a94c2d107a91ae2952801ce620015c00f465800063f05a7800cc3e8010cdc 0x69b7c12cb51001128900265763c32918c00045b0022f46a04090000680032f80036402001db50dcef3e3e5781e5c279367508bfd92fd0b885027c76ae400f82581d0c4b3a2d84e6b))) (pickBlockF k 150 (pickBlockF k 148 0x4797000ac2b988f6d16e9cc007a4a9f83089002b05e6d11098bc84438012e015606826ec23a18745a469f1c8bd6b17474eb2d88178ce7b090744c7ea2d14465ba3000420c048024b (pickBlockF k 149 0xc28800cd00396008160ad5ec2d740c0007a471d4000b7dbd912933335db24109a455a2f49a087282579bd7e9b6b97d0e1c45184b46d028006609189b8e889482cd820025999eaa3 0x4327c3886551f0ded664aec08e2131fc1a004a001fcad7abfd204e182e00057161d828f00b2f996ac00204ca2f13ba5184a68ac00069400006e83003cdb2f03700016311fb183cc1)) (pickBlockF k 151 0x3e8002ec82b800002c7c0a5b8925415000aa0021186b7783e190d65a074f0007f228fa2e3119c280015bac007343adc00b70a3a0d8b9731457acb7a96000e104985aaee1196d5618 (pickBlockF k 152 0x6622074983b001ba493c3dc847c0f3cc00ef1d800604b32258f2dd52948bcee0eadd4a514d31000a20034882fc0033cbef211380a6855d95dda13089418a002436c880038001a2c1 0x2d88ddafd5318994f12b0d978ae781ad162300178d200701912ab6541f908c2340b5b8dd389a12e15281d8aa1c58b95e23b732e12200771f84e170037cce373f0254700360015a4a))))) (pickBlockF k 164 (pickBlockF k 158 (pickBlockF k 155 (pickBlockF k 154 0xf000227e0a14ab04e174706621b1dce191cae0000014881c097479ac000047271d8001039c64bc30801ea8a03351601550a457e236715cdc9b080bc5c440db60a8004b1d00081 0x111642b130010aa41f224e6e306bd0010003214d4ba7f110c2f40000084f42d24c2ec70011d2c567b144aaf873b65906d1288868520013ce629622e590d565001e8f34280190d0) (pickBlockF k 156 0x53b8cacf676abc92b21e2d96ab3000ede2735792860832f8000086342e8008e05011b88f0000000ab2e3f400116a1b56a5b33b015ea13d9648ae179b5dde1037bc1e8a5590016c28 (pickBlockF k 157 0x54ad40092001dd6efe083698a1027001bcc911000be005a99cccee002758030373b92400150010c9853001d0f45b8846a00688fc00c22ab3908ff0884470da6f000007f3ab41cca1 0x3e87c0000669bd489c3102000070b214d200528b4882c621351e2162ada00ee07319720427220c82f32294260f360019edc6fb89660924a141af116aa5743426320bec31d3c82a03))) (pickBlockF k 161 (pickBlockF k 159 0x5483400002bbc198001a049ce1c61ba890a675220fa6c6a0a97eb36d9f1b2b67fa7c0c001d8e9e24324200d09a61918ecc56aab502a47800cd42b2600000840020de87a002a08afd (pickBlockF k 160 0x5eb718ea13825850eb32054682f7bb8ce0ac6404820395080068e277815a8fb38190646a1b0080000393883c3633281c0be5aa5dcee360265da004e3e5ba0021bd1d6b8003f5deb2 0x308f4b2b424098d8907e1fdec801daf0144a4604cd25f0aaa166d537800084377c013400772e55600750000ae12882d127b28178f65325800000020040702832000001b16858f2c7)) (pickBlockF k 162 0x598702808769402841023f8848253b7dc4607fb99b01b1209c6866538d172ab001141c072d96e00a673938c8243f8b82e3c690b4763a1d1016a497498400f7042f53e00422d59a00 (pickBlockF k 163 0x13829c0db0035518352202c00956415462be000fce4476a328002a0e3d800bb6c1450aaa44b242a060a80152254b800c0df7007892842b001d800182b45a94752c534aa27939e28a 0x57bd8ae422d2482e6772ac9fe4242bb902463a8182294072cd24bd0614c7ab22da399aeb11bf4be00001498a00553112ed261a9972f54d05d4e221b1195c56650fc60fb00050006e)))) (pickBlockF k 169 (pickBlockF k 166 (pickBlockF k 165 0x422102400021ac1c006faf03c933419046000b000d200210ec447076321e2832d20596841183d42a25c03d84ce683f8009575801beef232f1e22e7303838f00001000f10abb000a1 0x74001e460152ecf09e239d836641e80000b680135d40f4d0d4b8f80a8b9d20056800706b773049cdd58b34942c5220486716081c8c2e788012a7477965ae7c000c406006437dda18) (pickBlockF k 167 0x70128f0964d03916823a801ece6439b5729266ba500141ea48a62f2e249a2260014cb2e02c05140ad599ac00005c2749ebe3abf598de298f498113d27daa70663d8fab9359798c83 (pickBlockF k 168 0x29c328238000b401239d5ae0223ac000060001808004315154a513800009456801def957bf860003480000b0003342c13578752a545f000a46a56a08e49844b54324731b9892ad 0x49bec3a0d2512cb2d6340018ea00004400ee7a94420372307416933f2402ee3173d892da003011e8f002fc01007606800fc80369a64435bad2c150480000901eb2068f2483adecc8))) (pickBlockF k 172 (pickBlockF k 170 0x55b58d44e02bf5b0c94f8e9aa781c801e4a860a9d043d1c991167b6aba504000c00080dd3b001e6143fbf0749560b09785b1fbf1dc00309d55895008f9aa7d499bc261a2ab31fc44 (pickBlockF k 171 0x50a44d8002497016000006594d94a98d6ef704bdcb8327a00000b70e1bc8c4d1fb1950005db5446df5613026000509cbe75520655a3a301dddeb63c188100e002cc7ee6103ac2cde 0x769ad02000000d58ad4984c001712a40a2008034910b07d379f8084280154470a84042cb5bb0454fc00174f200293ccb29e42295742028945768727398020033a100066201b18c3b)) (pickBlockF k 173 0x4c35800dd6b0c534fb5b2188464169f8c6ad5821102481a888a4257e1f0008979200900021bb47841262683a00003310abf640019ea4803610a95203f1f6bf3db35122c651b94093 (pickBlockF k 174 0x3823c2210000341463123188e1a03b9c2039309819c980006570090801d40e30000000e35d089489a1fa40147000001647b05819a0000bba0b8b000a4dd8892a8015c7d609e52676 0x42a668a640000090197e67191dc00473f9685089711f0b8982896980c002355f80025368dc9c000018e8d5a00006b072b79d0e504aa00095))))))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 25 6 (fun k => (pickBlockF k 87 (pickBlockF k 43 (pickBlockF k 21 (pickBlockF k 10 (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x825da38000001ed80b892947e01c9a5a1029b82bc8e0667928000000342d1ca13049050056f3ea5afa3939ed3738c88c9d6071422f07631f957224f3325703255aba4ac9814aacf4562d6296bda8d41d5ba3a68c66d35637559a1871c95c4b18ec848a6621ac23c2845109a9246d527807ac22ca1e79ea5b4692f7f57fa02eb706c252d2252480000001bd936c9a4578000001280846579cbe43071904b68bc4c7a7c7ddebfaf6d5bcfb0ce53c327c00000043f31f1b924a93e0461a0bcacd4a8d6c0000014ea269 0x3af92f00000000a0afc90936628e6b18ab118c5da2c4ea803970e6b5d39c9f11e6684000000aca0b2122adb865a4bc00000063da29cc491f283c4dd44ca6c6bd1374b271f54d24a80000000000002392df8a2b28e000000077a380a3b1b9cb28c68eac62a4c123bc76952aaf69c0174735fee2d43c09ae7af4762dbc7017c62bc35694eb2e4c48a026355c9b1a0a851093a8ce594a5e71b52a3c285f0f31afe93e46e58a8af460c551d868ae45b05d884eb5b8929b18992bc87037e2c2d2f2ae4d24a820f904bc63) (pickBlockF k 3 0xec53223c2db89466ac68257d00000004dc531ece4c80000006c8739bf340928c70dac2056b877c1748171f244d2512f5a3707b9b6857b14e2f3ae2154b4500000000ed1b991a8fcba7d636e551aa9515ca49f4a92188568dfda1a6a04911066dc000000a091a1c35c958e9624832d26e000000509093c0000005fcb6648feb8301009eb566e04b91498a8c2e392a5c2656ce51d4a335e5a35be0f9eda3b8fd5962685b6e3e24f253a306cef5a693653ae388e58d1d24f08827ea4759122c994d15c0000004d4b63 (pickBlockF k 4 0x56589906796c71d4b5b0000002ae48ce7414db47d34b75589b00000022210f8b5945796be318000000b968f80e38350000000000001d3e4bac46e7b93dd360cb45ad4e8ac60b2571228339bef91ba03a4b4000000418da8000000255b2b6cf746e132ca6364ed60ce98f800000052c8950000001d252a8a7456f81063827791f0a4d69349825b4abd32151ed1cd91ac15321366dfdaa088052026529e69eb7024b5213278168e9c69611b567219922184ad99bc06b100c36365f6372d64d3c1576c0a1c56e 0x13349989a96c25d4a4c3555b70000001b098db06ac69a19ebf09b917d0538dc00000040ad2a0a12dfa2c60ca2b5b5e30cda9992a09e4658b015b05e14063f1fb39ec38c092b2c8452b22b7cceb1b57914e295467f57082fcd255f27090a8000000355db000e51bc1046ae361673956cb1b7035a0dbb8a42f8b5aae75aa10564de2f3ac7597459a94db4568b5a90ae8e0a7fa5602809a32f51e962a02afa5d6b6f02bb1f4159cd064e2d5136414751b17055fa5268b326ca708dfda988d71f16b28a69eaa44))) (pickBlockF k 7 (pickBlockF k 6 0x105db01be11fa8244bcbd54640e3821a4f2d8930e6d800000059a5b42b76e006372f800000051c0a32e1e9500000000000008ba11a4316d8a35f4d88f09340000000dcf589388256c28d707dd9372a40d889d08def902543bde37c1aa4ad89725136635b42073f9bf05305328c45cee729d113808da4acb6d24f0b4254653ab92ae519884f8c2ddeb4b7b651dbde15bd8368dcc0f124014522c3799ce89d0882b602e31323341539c000000014a37e4c39aa38249d9cb82c8b8a8378ea537b1b19c517d6d13a2d6e 0x6605af8000002a138a60000007ea09b1e4f5ea752696ed4a3e04292a339697a0bcae159657e0a423e50815adf0d8de13ac5994c093074f9f9c2d49297757c08e2bb00000027b8ac7044b6e9c362c11851a1250ac6af3d7d00000026431f8488ac40000007bedbe3aacd9c00000070345f5a0daa00000002bd4c09b5c7e00000054295c420f8b2d2492820e1be43c098eb140680000000000003d6558e8592ae33cb6f5b4b3f00000025fa49832d25256373d016f1647c84ec11ac5f000000330358dba96f900c357) (pickBlockF k 8 0x5fb9ab91759c99dfce43be27c4e21b3a9d0d78000000221a38000000005c58a6732d80000007a4cbe43be0882410cb003468a6623100000006f62c4174934a482b12d2c5127526b2ed4b67628f3952da9526884e083ba7c2ca5af871cd0d541ce4aa1a4325d832339b9c61c36e492c3476ac922cdba5b0ff707207c45720aca7d33094e9ef8dc1ac26162f49da2091f955a8d8e0ad6e8244a20aab1f14538f948d93f825e2f8da297a671ce60000008179334f5ed8df0e69e0000008bd9b73050d3cf316a8ceb964 (pickBlockF k 9 0x46aeb4464cd592e4288bc887c012eb1cc345b8b114db31237c479ab5c33adad1c44a88f33523d3534194c9785e7ce53de56b3675afb6e91c197508c93656a29c9b01866d8db732cc9d0b685a15a3cd9914c0000000000005c3e2b857ad0aa278b291615404123937e71c00000004b847c720eb79b48df298948506924483073ba9fe9b9c50ade0000002516beca0cd79adcae24c494374deb1d172dc1e334ca6a13560af9224d4c93da66afc1d3b5539b5a44ad6dbd14d48941236b083da74030538000000378c71 0x2a6ab9412e8c8000000152d637f32bf28551e1f884e112db5b9d55ae40104d170f2ae96cb70755a31892f1c5beeadc63436e000000040e190ac82864d4a6f10b23e1e6891e6918e1054a3500000004d2d81e418c827e92a6aceb70a1f155d4b4ab2ad9674bd9b756e2d7a8248c6000000054b3f317a91d30f2a9017d6f21363206e692282f4a849935859fab480f4531d566b6c144539ebda9a3b759df886e04ec2594961a9c3fd59d8384a33d7a674da52380f8960a7a4ab5a63420af5a956e35bc5192b877bb6f)))) (pickBlockF k 15 (pickBlockF k 12 (pickBlockF k 11 0x8cdaaae9b189c5d8b69c4127915d33d50a8fe2168fc35356e48febe46875c1af248e0000000000002536d49c848e0349270a83a3100000014772b825d13497f92c14320d013e6bc798a566019b822f097801e6f94cc35220e5bf337f1859974bd0ee87c202c9aca924d09bb8c800000068c73f533098c509cfe39cb498d40b62fa24919cb04a9a3c699ebdadc21e55162aace3b9a6e2b22b3b87f5d26786a80000002d3dab1deed4e238918c5a56fa580b03744095b342f8000000442d20d3131a4000001160d76 0x68ef3d9990951ae40db4d927c0000000bb59fe01dae305b0560000004d82990d34686415c6fa0923595a75c12098ab0cea4b0000002af651de8649948a2439a463c3c7813400000022504680e92b0f909e8660ad68a015e51dca811dcd8cba44c840d1343f65b521ae1113b60acfe6244990d3850f49d26276c80000008884be000000039bac71edc7e4c8e301a871b4800ae23cfa5400000031a118d33f68a56436a6051a427069588386fcb7ec767591a5a1f6991438aec69ed7c616d19d34cd7a6436e066c472) (pickBlockF k 13 0x2cf2d49f4b6dc427b609fd929289b5a9982afc27a0452799b6a3cd5bd3f96e000000088843e80e4d7e0978b6bb63706e0ab13f849124044f942056f03e2b587fc9b90818d4ddcd7222c2b798664fdbc68fee72a4205f237cce093e19d6dec8c36c62f5ad9283189c86adeebd354000000111cd7d587ae0c45d6730222f988499a7b88dc0f736158502a9f84d5c82c2a8c2f36c0a2dbb54995bdc842e12f29347ebe370b0a9f9ae1ad53cb46a8b063f16d959c6eacfcab9353025d373c3c4d9bb9ae1002b72 (pickBlockF k 14 0x5fbab78cded6d2666dc07c45f1bd9b091b098c9d08aa166c5f60f2b14d1c5527528c64af946a68d320828159c044e0ddca7000000023e25c2b716a4b8bb4f0e8ab04bf35adfba4c80000005e712a51111f0de82a85b656b0cdcb5439edb10628cb017a5e1a40be3c3c5ba02f04e000000020f385234d990634a10feb494e209fa49a11065a6beb63c729f44b84bdd1b94be25600000021aa3305168e1b5d2ae496c57034eb80000000512ade8f336a46f13e3e384d0ac82b663647c12393e3ef11892bc4a836e248 0x3e1a918db1f0d4808819035e9b31af8fa31c0dcbac534db4125852f20ce9604d5af235d351946da353591f1d374dd0cea3300000026e958c5e8ad60000005e752235c254de374d80000009d4a2dd31f189d5669e119d6e917e3f395f1b093f4ec65356f00000000000006794bce09d6329452fb06c5110012dc4cca3eae762c3d5f5fc174262cafd692866b8b886d920d24fc2f4b5ba7d6b70db91da7520a876756f9d482b46ff5ad6b66f8aec87c140495000000086eade0899448062b1c5c2d41699250000000))) (pickBlockF k 18 (pickBlockF k 16 0x8dad2cb1a11bd8084bc0cfd713411afa6215c83fe6a6567b5e3ea5a78000001f4b69c5a047a0000004cb09602bcae002eb4860e2b01d7d5bc91f4b4c40b6837ca374db35c51d5ade6ab9618e1120401a190000000b6c560176db630c15f92098b312dc5f8ea5b18000000d15ae2000000000000127559e1544e14c7825765da7947314838e6a600000050f2b5a82717e0188c67cb4610e39a78000001ad7ac738f36280bd2f89689c169c48a11c56e13f6b58ec8df01d84660e1c6e3b7a37c2e49b00204a280a364 (pickBlockF k 17 0x6b86b197d55ec0000005350340000002ec695000000040037000000029b04d02354defbbb42000000000000076626312b35c3456b821225913f18e0167250aa15a79a7a9f12dd06aac4b5e7b6520aa0c91dd1e6e0227c5f000000301091c50f8b2f6e26f2f292c15911acb9f6c01ff1472149372ebb160b792683f1d7c2c4eb7c4b715c6bfac614da664b76b1932a9f1f3fce4fbbd732d8e3080000016370ae7b256e57493892be511f4b46acf108c25992c046a93e7b7ad090ca64781ab7a3b45503462fcff556f 0x41bab5bef95ae02f4d40000001702b1c74d1ac303afd4c7d7e82122fb7c89b800000100c16e55c89bd26094e2c1cf60000000000005728d1c00000000003f000000073d59c6c2cfe1af26670982b3c3a591f7b03155fd626dce33a7425912332cc90fa6c58a8b712651620742d85d0a4852c93b04335ac5b72e00000007e022c1c8e09c0000015383719fc13230d2dc9fecac6bc693457b42a132b1c197946ac5e95b878235a18cd2d8088b74c13618094abbe4c55066fada9e09643ec529c12ed6c0000009dd472)) (pickBlockF k 19 0x4131bf2eb29b2129ac5401a4003c5ac04b29a9e146e26abb6149a338135254d8bd8b6be694b870c3f4e12169a382bc76f34f6f8caa39e09b800000037b3634eeabf184b58cb504b94a18440b95b70000000bac8fd31c02651dd288000000a210ad479b707166b800000029d58a5017b6725e5ac33ef5c0f4e2ccdf24671a49be0cb4d9c46fae0963b7800000032461691e12dc6c946b973e31155f9ca213ace000000325635a550549c15488c2ec712b21ad573e57a1546f8cbed6955c9af9056d0d5ab4a8b9ac58 (pickBlockF k 20 0x1ce90ca236a4b1969abb0f09d9aa44f8f86c57350db80000000dfc8f9488d633db02b3e96d9866f6ac4f6a714c9ab74555185b884be000000000000329d9feb91ad6cba94b89e4aa36e85c0bc44d34f046c8595acd37015015bac75894600000004594dc19340b436de7e86752abe79191a494d8447367348d23abb31c1f1149c7a047e9c36391ee60d5ac68d00eed627219a6a7104bea540ac85747c2624a5a0a8950cd88dc5a4e705ac1be0116d797ac6dc12ca6410502a0fd55f8000000de357e 0x80c3391c8e13d5684c8000000000000377ad1c16aae6c0424e60393a53931fa9794bd3ebd6b964cbe4ba6d7a18f4b09d2959a1813b0e991ba9f38e017dd7817b6b43c955a647d7181ff34f0000003b469ac0000000000006b09ac00000018050c8025d6f5c1daa20dd58dc112ac33cb5b1c46393f309b0c964dcf6c93b9892b800000025ad6941376731054b6534d9ea18f6b0595e7f2f0637317ad7ca306f8000000269233ca60d3d2524e432d1439159342b1914d0794e0e9b927a4c2b580000000000007b9a6b))))) (pickBlockF k 32 (pickBlockF k 26 (pickBlockF k 23 (pickBlockF k 22 0x33bab8b172dc601846d5369340f333981f15bc3fe29e3389648ce7383a69140dda0680000007e692e12cb1c07138da826d705a2ab410a55a80000007fb94f6055b83050d84000000dac3611969a7a448d4d44c272be6d6e2a22b4942d1baa2caec7af56f0866b7b2b497a7c18fc4a2d635a58a409a75bea024a4a6fd6951dd2ec7029f85d20b4c54b4f69f53e11031fa45ead727d562635abeaaa8914000000f391572d0b3f04564d1d8126d10993b59e6372dd71bc00000095a5718cb63f158c999d1e8f8ac6e72 0xadc51ccfa29c0000001017a66825da7d18e92d4b3277148d7c2362b5994d59c0000000000000e7ab7846d58c6e74cc614c575b6eb4992adbaa81adc81fc623bde310a72d7ab452b8b63b60699d361ee250802cae506046f000000401519800000011aa4b737a3800000024b906b2ada6f000000573e97827fac75d2a6e8062b79678df20f34e24d4947097eb580000006dccf4364340606ab7a069588e532e09d1a69a80ab1a4b0d806d28c0be6d6d0000001c280547926d0c46c6e81a2c64a4c9526cc8b603d572) (pickBlockF k 24 0x96e31c71a968000000f035630000000000002514290ab946e559d360b30592a1e47a3e515000000024665ba6698f856456395963800000000000000b325500000039d35ee730cfec5ec5f62f5a182d45796ebac6aecb707c83398b2a8cdabfcfcbe8a4c9e5a2d0000002b2cac906a92700000007fcd8e55b24f3b45716f9012b38adb1fa88e0e71a64a060b20498d79140ac67a05660000000000000b076c427a049377ab79a085f00000010da154a4dda28e5d9c80000012063701b723f15045f0ca68a6000000 (pickBlockF k 25 0x5f29a20000000eab2b86c425382c09b16e657000000146a1366d612ccea515d9388c8432d7147873f9a711a48b0ac6fa625400000015cb1f8a9acfe24957e0000003f129eab440a800000065f6b0d6e35acf982689dd15467053e169edb81ee2dab0f68c19453ea9d04dc793ac73ce57e8dfdb3a1265827d7ac600000000000000000012bc4c827eb5d2e9e3e572359d897249212b530000001e68528b998e2ee145848d122965ed750ae0f906f84f13d1220000001c854b30f617c3dc5b44f855f4ae44f9118134 0x391d2393265107f3248c2625186b9ab04b25ac46b4e023693348f1290000001ccfad23303572e873d80000004f869f048c7e333c92046b5880000007f356220ad2a9a931496db2e4b4f36c82a73c3c6fa009a96be06625e1abeb8372f58e5f9ace4d4a53056caf06c213d8bd6af024c630000003a3c5c046d05ee6196c0000000c78dc2097474a75c6d000000312e9b07394e64e84675b6e3f26e114df7cac6840a660563388000001d6f2a95a6b4f0000001590d8a20bb1853223f64e63856dc5b52848dc0e1d71))) (pickBlockF k 29 (pickBlockF k 27 0x69663756e2934b14ae23849431bd930a93edc40f40880000003b5238475296c000000f1e46a76952927b4dba078ad1314e720af5b006c299c0000011bfb5752ee373ab49f800000068317209ba3939311bdf0dad627ea6a1ce9ad87355f84d98f92542542186bc800000188d8fc284b6600000037c8959997cfc849e7060612f0000001e3c4b6e79e7800000004064986608cf162d7126a49dd6aa955da36d50ceb5900000024411c222ace607596e3b10aa382123176c4f8ef7025a739be8cb451ea134bc23a472 (pickBlockF k 28 0x946eb196e7589ab30aacd08188754ae3c8b588000000ac014430a62fc05c11046d8af18f3565d4a3541b11c82358b637b263adb8b6124ae000000008a0e7e07702e00000013d58dce4ab7c39a0a8054a9166d92f8766238299637c47516499904a8a0b542670a24cea11a1a2ad74d6b743bddafacb31b8711cfe5c0d7c9364b800000000000003305639d4a2a9c0c929f23482415a43a101a1018adb9d708fd33a84a000000105e55a29508a9dc56f0bbda2b2031b46a94e32ada41000000238693202f24e03d562 0x3d8e4c1097ade81694c9ab1b4274699e1e00b8ab915f6431bc0de49156378d34c8b6f478ab4aaf4d44000000f03856ac8eb1860b1ca1e02a600000049e4af02c09d000000027223648d83254e0df29156bd04bb677a55b72aa4d5abb22687260442191ab3ef95bc0000005ee3600baeb180995bd43eafcad0b7e1b42b7c03114c72c28ca1127e2b222b88dad5c000000b1545f178d4635c256d32168800000000000035c85b5ef22a892c4611a00ae00000011da2788db95c0000002a289c4000000d4fd69)) (pickBlockF k 30 0x9f0ab88000002097ad6c1b4663708afa8ec5100000005114640e7ab5c4011b8fd96e408f134000000508098c46d6a713436e4e552a04c314a2c16ed03d07c350dbe21269b1c5eae3060e7b00000024b89627f10bd3d1d6a8400128a3b5ca55b4a6abd4722f2dbe25bad5a4c94ba2d082552c631b5e450dfa7ac6783563896da7a38cdbc0000000000003c86bf07a451155d4b0be6b4902452a00000001bc4e0ad2348367631d3929c932b6e11aca5c060c22000000075b2690e4d6247981eb5c2d8834dce5109a39 (pickBlockF k 31 0x8774be37729c80b5adc6e126109463e25b3164f7d0880000005fac221a1a9169a38d2bcfe72a688ab891c9c4c33ac613b26c0000004e135f46f60d80000001f8d3611419fc38e6beed1b64a2a4ab85ea9544354f8000000481230c09b58934e2e071c93476f51f073c98d5308c04706721f213f2da454892dac63be67c7879bfb5c858257e8d111636322ca348ee48e609dce686d45876f53613331656834a8fef36e1d12b18d6158cfb127cad6c6055c931c0619f9c15ac47e136f9a9823ad8f9ca3068e4000000 0x78f13396575d8e248d82cd1564fca302460de12526920c6c7e2b222fa8569f0e4769636936c8fd4321ae896ea0e69a14947c7eb1b20000000e890d88eac5255ec2280000012798bf21297480e9ab89c415c32d2c8ac027e1a0f3bbeeed486f66decafb5e1df13ea53a1f00000000f726d26552f1e228d108104a00000072a62c4a7ed3e01d2f8a1313482a5b62d64d5ea8546f463a3b6cae2cbc8b5b8e6d28a1fe58c7765b0057b5cdaf268ef01d6b9ebd29b17a50e9cb4984739282bfe3e000000080b6dc2d4c62)))) (pickBlockF k 37 (pickBlockF k 34 (pickBlockF k 33 0x55c89f8ab11acd574c2a5f12700000005cb5be1256b033035b3dceb380000018ad6e10cea4f7e22be2c551be85a4bce72d6f1232370afd58c2a549a47924458aab188da17c42aac6b75c6712383e40d25913678d0000000000000457a199ea0ade000000526631a0ce1500000005379340000003b451f255f70088dd8c12653e34c01198a96974d125619bc2d56895b4f278da3f1d704719acd37096a7f14829e015c7b4d363e960ea8392f94572436f0f398a3adfa7a74b2d1c56f19b22f8abb630040ae54c7a76 0xa195b930df5b93376a8425b540fad2b12755be6072ac02a23510c12b19b0118000000f7ed6f0ff823aeac1929384d934eb5dacb93d44421c261a269432c6e7395204b5f58a55b0bc000000197a368000000c968b3017a673afab1800000188f4baf9057e5ac9a1b38ad52629cfd50dc61523caa16575f80000008a1b6280bd37d1be910f6c0a8000000a01027d6dc581e3c4d7069934a16c9aaa7295e3dfaf880f6731d7eb142015a5617afc8eb36cad102d26851982f104adfeb7c76a5a680f916800000108f67e) (pickBlockF k 35 0x649eb793895bd41eae0d44255a578a251f411826e8c477bb499c59be26d211e19d68ea83947364739303c4a27af8dcb5935362f527c12f1be8fb8f807c24a8125a9d18edb00000009a116a747a3897f2db8f684f94c116c00000004fa5505af0ad3e0e724b749dc9f118e4324a89412640000000000000223ce466c47c00000024b0d3c0000004abb707ea1b8d6bc0b92990fa0000004f1e312928d4a5af4ba1b0b6e0000000c9ad4242526ca7435f0000004c865c1a8c4928eac5a49a92255135a400000033cb57 (pickBlockF k 36 0x3574d90cd88ea6e1a4422c82b90815f8000000a5983748d12398fd9c124c6d11bfb6f4b75b7aa475c16808b34c7a7e8e00be04fedba5af0bb12db5360543e10db1c01e24ac11c67f0d7937135298d1c0cfe7c3a5e27ea3929271f980f47eab915330cda795979caaf0adc00000058a9afa9c05b1ed929ae1ae738dfca74112498000001596c70a674a399dc9c16c72bc000000000000138959c00000009f56f4bf02b05295da1024cafac924122a2f1e635fa02f4dc8de37c2f71b855ff5c0a39adf2af88c 0x6388a6c05e95d2242a6e3d57e843cab2f2b5bc66027cb31c761afdb74e3a9501c76a87c5a411715aeb7691fe55bad60000007c19278000001dee4cd02493680489a254e558c956c4f4796e0000001216d51c584dd048e772d31a2190b9c80726de0000000d633d3e1b58c65a4852ff05a000000500853d674ac659e47c2a1e4639c71ac000001024b4325182d51f412800000000000081463e2b468cc0000013b1c5d3ad123117358c00000144ab612624a3d12c9753876c8d48d7c5d134052f116886a02f0cec55))) (pickBlockF k 40 (pickBlockF k 38 0xa31d2f91c24da8c78a6efac5b7a5822513851c25f8dc9220350000003c519fe8246de7699541c0d3603ae93119e095024d6358a9b3b326d9237048832897c983ca215dc5f185d8fa92c35fa89e31a90c51e005ce664ad6707882d53ab182ac42a0c2ea71a9f0ab213b58d5720dc47a8642525b835e4d3dc868dd5d4a4288a9b94f5f59c02e8c6c918547d2c9daa38991fccae40000005f3423b0d31c931e46a000000a4c125b6e85c62d309e152a67a8f738082815cbeace5463a3f00000014cb5ae1dd4e0774245 (pickBlockF k 39 0x363ab4ae38920733268000000583ab841a59cd7c96d4341e738126b7b9d95a800000077ba622580a23aad1bd5004a600000096bda19c419c2738d1949836e8e9a33c55056dfd42922368570000004f751816db8e096eb5a13f5af18acd01cec29838bc7e8af2b7c83ad719dfae42cad72056e2dd0eb230d744c73d7a6300000031469562c106b463a5355e9b1baad16c2e48b6d82b48825eb790709f8000001218037000000344d1c57fb6ad01d254adc9a239d35dda300cca45128a2ba2b85345d2929cfd22f56f 0xa31db0800000086a4c40d7124a5f12200000011e64a75a257ead25a480000013da6cc3b0944a7a4a7373b9c158c4a508f25c172ca70ce35e5507094fd414ea19d2225491fa4d7ac6d4026c1d89372c2f9ec6f64c42de248aa802b4ab65acc534ac0000009e8eb13a6f1bc0feafc0000003255370000000675ce415282f7d2eb19e6b9ca53f6a6ffb37e8ee5b25370169b718b000000011b5af800000157a69a9d83548c1b3fc8608dd53e492000000286eb90000000241ad26c8e7e9cc0a20000000000000b01260)) (pickBlockF k 41 0x4e212e84b6d0e3a98de000000ad9e3e12bc53cda48e07b9a35624d3e32d2114f40690dba37c2bb8b809c4151752ac4d7206026a521871c97c435afa793e7a511b39d6dc9b06e0ac74d115f885b39cea51bc7e24caa5bd8c0000002f7e5f082b49efbbd71825e33bb0c15aa89ac2000000648c2b4f2c94c5d1ce5463b532bb83e16699fe21306a43825452a9b653315ad3c026800000008b81aafff1d1c844e122bb554b6638ce2d5c4081afa000000aa822b00000017a76fc8649544bc5af49239c8000001088a5c (pickBlockF k 42 0x30ce37c3a71b80000002de67f527cbe00000020494dcaaa672895c32d0cf9cd5672d8a34369847cb22c42dd298f4cc6c425b26723f3aacd2d85b4aa275d785ea52f15dc9f219d6c686336000000030b25108148b27b9b5e2799b00f8b1b61e06d700c34320ccb206dd58c2594cc33cc6e796db75370958881ce46fa56f75da37972358eb44adc455b5f4a65388000002b558c407f1340ff9b7ca315ce82e8dc3f1a7c7af13e00000013886ded59b5876f412ac555ae56b8c4ab916b0000001db9140952ac8e8ec6b 0x3405aa2776d6cc238c600000075fdbf14675bdda96af218b56a1211fb534d504142ae128376946dab0000001b108f8a2d36881a9320098d5e70d6b056412f1365383e5cd8193a8b92adc62000000000000255b8a400000021a9b10d679f88afad244bc6e00000018851889570f93cb04d97e6b1b29c571be468f060e7f451e3e1dd68d000000000000003eb3f3f8a981e3cad601767304fdae02b6599388ad4ac017e06ceb704fe57a6974d80dd034867521beef16c533ae1296b746e21b131951b256bacf432b6e)))))) (pickBlockF k 65 (pickBlockF k 54 (pickBlockF k 48 (pickBlockF k 45 (pickBlockF k 44 0x1231a20e2714ebab4dc02d25408c73e8148df8c6dae207c25a416e374ad75bc000000a36d6fa19e3f4f919f80874c06d427014e62f1504dc202face5c7a6594603600000009b5696404827717e3e29a29f8b828e4e1ab6e17a2b3b2a019082b47600000000000010011c2014afa000000ae74acbfecdba89c48e00000012deb8b0b2d24bf96fc0000002524be3152d1c1fb28ee2cb716ace2bc426da95b546a045d63917dbf02d497800000033004f11b4138a7f5c51e64c6d8ab7007b9b049b25f27a36a23bf258 0x1ce522bd655bc000000a5f025917cb918c89c49a94da0000002f2c3e0ededc0793adea9915c19e5afa468d25c5d4bc00000065763f4536d8410a8b2000000041d324f5e8fc77eadc4159337498abbd491b8000000d1c46e8e01be00000005338f92d7a5171dc93000000072c6ae595e7b7880ae00000013628fce5fa44768ab8031b5a46474bc0000006a449b40924f8000001154157000000238c5b91438dd58325c1ce919a7109ac41c6b547817c31023e2d8e5b1fd428ad6c13473f42a22e4914000000000000) (pickBlockF k 46 0x881339ca00db88b146864aa6f045e341a0897a7520b4c893530000000e831ba8024846ab96c153ebd46fed1c0000006dc8371b16b1c3c0d3cd0d4b26ab9604711aa2bcf5c493f4bc547b4b1fe1ac00c15ea20d69722e2601c25a1a536d9150669273415c507ab03d629146c56dd4b7a547b65a980000006992aee5eb617011be094d5a0238cfae23a40956d1ec0f45c07590a807a86c84a519cad64faa2c08a08846e32562999779e98086da4564660000002332de211ece49d1b66ae9e390000000ef7ad6175d6f (pickBlockF k 47 0x80c4a822e44a800000042246e20ada79dfed60c958dee8cd6e8305b744271b8539ade326b605a1637c0835c23484f8d1285d5f3da58cf205400000000000096bd198000000b346e456426312dab6bfbcdda47e8fc2f1e809012bed71090800000104bc536ed23b959055ca654975b89571a952600000015086bc32d167820d2d9ebd58d6eb6cf448c7e8f04aa1ed8d680000010050454765ab2f9b5bc361adedb725e000000144295834e4db19237d486c328000001a168c4d7924b298237bda51f8c958be1b0c6b 0xadce30d236d242a805c07594482c2be8520dc0da86e00adb4304753209fa49e1114d8528a5355ee2f1e635f50cb0686b64604725a700000028024c106937e4b5e2d8f3e491be48ae1f0364450db84cbb5bc0000000000000000003cac990c952564244585b05262aa158c70909f179d7d27e93b417d58997528f25727152cdaf0ee55bcb2b6fc1d88255c68b71bae9500000010fc87c1c50b61e819ccba94dd5ac95b000000009959ea7c0b4122672000000125ad48dcb6f850056320ac9f90809646d0ad6ed4a5e))) (pickBlockF k 51 (pickBlockF k 49 0x28c12f41a51f800000158ab56729ab10000000714ce424247e1a6eb150491bc5c08c52e7a4c6c56b1412e94a06b4c1222c61aea6b180839fd9bfce559214467043e01229717a9ade5ccc70a8663e48bf1c9e140f91bf93e49a6b7873c9159cb8c227157e0000001e609110ae6f88335693aaeb136959fc000000000000097db100000008b9ad6780e738de92f413b5fa2d3adc3378574949b9a6985f130e6c80000008efa3628289a6111ce0564342496036800000237f02af0fa5a15fab78000001e474b434b25c (pickBlockF k 50 0x9e72332f949127748af58156f780db14818df038e4a65e5c7c4ba53824f35bc000000000000852a362c059c844c8d800000074dd27d3059c800000032d26701c9b38a12510000000abdc6e32551eb01e49c08a318a5d944a4c233d346d922eeae1309a54000000016b9f52384a85bd45900000018d75bc53f8f808247e9c252b479ad5122468b298461000000046b5b93018a85b236c4c40b60decd880000000fda4badc493b2729c07172886fa0660389a6b02a9c000000003e56e0d86b18968dc180849f5c8d6f 0x862d29ad3d1840000009dda5617c62da5bad5e9646f910b2547116bf2967585369296a5927e439c92405e94800000000000071e9ac40fe9a065d8dc00000037422d29d0d584238c4de32547559a9c0155bc46d4a751b17c00000010a55ca43baf9316066541c2210909641ba6c8f2aa4400000020cb16cb998f8d2b34441c4aa508117cef74d6236a4382c1b891c2dfdb4028e000000917eb72574dc20498de000000476eb7846613c0000010d1147acb2b41c5b1f94b1486b75b57292417974a951d0c6a2252563)) (pickBlockF k 52 0x2fe6bf36961904ce088bdb35b1d11af32475fa5ad28e523e7d834b3b8000000c6bac62dea4f7dd92654ad5f0d884c73f7c7c1749ab50b55a5f0d8ce0d956945a09200000021d326922fb723fdc25800000026d8e2d6e07d1d6ca2312e971e202a000000059793344268de097697107c6e1c25a7bafb1523674c80f712726a527b1ed18cbc56a84b4c713e193f0c6e5c253f4bed5596c1562b72f9a92d62a8ae0000000995272f12df1f592508985630f32b9bc1d9c9df6cff3b2e7768952e80000011b58b28cf147 (pickBlockF k 53 0x88f9a41d9b1f08d96c811ac671129221352dbd05b4bcf6c93f9c7a370000000c234853b2e7332553355d917e7860f81ff26f323ab48a86d8000000104bb5313f5b3bfbcdf80000003405703ca2312a2e49111b6a81573536002370cf2598cb98c692c36c95ada986651f94c32bc9ef0451dc9ab2c5516cb6d27e6c33680000002c6e56c000000fbb9520000002b5b16011c2b91c047c0000001b84981d290a87fb84350803680000029f505c30e5710768134daf1c49a929f1ed92426a4998cf449800000039cb73 0xa701aa0cb519c3c44d0172d636d4934800000248cad48dbd70202c9cb0109580000006ba035056d271ee314c26e2789c4343a27dac97ced91a578a6d4896c286d3b4f21589ae40d86e984f0000001ee6d58000000a03348000000296a511d932894c7a6e00000047ff9f1de4ae115446914e6b18000002b02ad66fa13646deb10dec188dfdafb024b6355ee2fa1431b9ccc6b06fc46200000012ee9d000000000000000000026f29904d46a8130b7025c42b4e8b9f63a94be00000037c339105699ea4cac6000000)))) (pickBlockF k 59 (pickBlockF k 56 (pickBlockF k 55 0x132379a1a09868d6bcab956b66aca20b160de5d68f8f1e462102ab5adb61f4dd36a69cfa5442e9a4954c8fdad6ac000000055ee3796f69c642408aaf0a61261dc038ef1b8f48ad2f7f1649ef2b3b6209c18bd47f05d56e325533a26159d09d6c6c5eb4b8b1ab454029510012fc64a8251e3d222af0d7246d248612b5e6b90b627e8dc6ac3adf5075627e6ab480000020c16a8619b470d90a700000011e66c4283c7e3cd02300000000000004592571769a8000000218fafc604d6f6ce9b20000001571269211b6c 0x82252d8f109b20b14bcb154677d1a39bfa2dc03fe6bf5530142b20a9bc795bc000000fc7e7a80601f00000014e84724e805570d5b314279f5d5ace400000081de34aaf691513c4bac01a4495adafa0951814b24f52d6847020db600000017b6460152d6fa16ab2a7e8df1ce96d15d4b527a5825011717a8c76969fa5715e173f56aa9046f68b2aff825834b3f9fee4d4d67ac4bfdc560206b8cd0a5b1cf306a4b85711426b9518e91c9fa04a7c324c0bbd288ec49717e34e09de4707449b4282714c6f64dca9423f) (pickBlockF k 57 0x34c43200495f807c8b002612600000049720d000000121b3719a213896df1b0d220888bfb70000000000000082eac4d9857020f5b833b21917cd48a02056281deb450cb5c23a94ae000000aa723145429113882c70de562435eba514e492a72492dc134f37792baa871669c94e000000000000051329522a84b6e79b6c80909a192adbce170c89b484a0cf8add34cdb077269d1d3451944a2c21e31844ab6acb5b3701fdab83b5318a6728b2aa39246b91304bb71f282426c0166724206291c8f17c000000e0c124 (pickBlockF k 58 0x9dbf3f5088d569304de909164000000169cdc902dae1148359678caa435692679c08a00000034d13025695f40feae51c6b5a00000026de9a218b8dd5a20561bdda888295b49490f8f91a6d162da3d0095b80000005fbb524811360716d64000000c0fb5e00000000000027116dc1c72433ec51f80000012446a876a370383da51b5318d141cfaea035420e13e10701c8000000c51a4500000008d69c47732480000000d8631a44e9a000000096cd7c49622f8cb419997d6fe5350359a10adb5ef5b0102088000000 0x3096b7b94c97067927cb2a9249df1ba00000025468e01ef3587abeb98b84911fce6dc5f117ea9e6b1515d14dd37257060d762fc09a275b5888f52c929fa5748cdb74030d1d901ce55b8a570000003da4d20000000c7ed7810522b43451bc5a38a231f56332dc2a209b582a540b4a5f26f7432b84f5f19a8a92b6b8d67352dcaa4475144fc24b6155c6133663e51a8d842ca6e026c87d0000001ba64f94b2489024b574442b834c091c1ff2c92b5b570000003f129b2476ac7364d63a4e0b600000029346d89ed67f))) (pickBlockF k 62 (pickBlockF k 60 0x8c52b801f158db830a86c895c5c492b369158dd262b6ae957000000008da93eba246a0000003159a114451969812d8c1406d1edc2e19779ca5aa268f91b60787a391f0d148f736cd08785a08d62cbb325105a1498d5ec7c2799b0cae79f4f6c4ac48f9568478172c1317e7af48a152d6e8abcb22f9ad2c46d8bf0d41248675b396699ec000000c144615b6d393224d7e848466a7435755d93e0000002b718c5060b76825db5837d1f8fceac6ba6a3376a52b282691d38869f243670787b39cd5b1f24e8263109937 (pickBlockF k 61 0x479a29a1f0d60969af80000006a5e4600000001d96c04d03643692b080000020006e05d60259ebeb1b6959cd9736b2df256313f635a9fc554ba924868ad7c00000023c51f9ef06bcbb7d7126a49b9deed5ce9c28712db4720b22d8d2758e246264df235f1a5ab027ab9cd3c02885bb46071b8aa1789595fa78c54a3c5f0000004aec1508d88ccbe6c662b96bf50d19dc2354dc082037202d1a8233165d584c8eab34700000009989719f24a0211d622d51b74f6e571a3b690701d7c41ccb34472db80000015b895f 0x32ceb1c604950bc46c912dc5318e739484ad7dd354d0d7226da328b248be5ce56bad60d29644da42308da4fc0708fc4159276d1e293b1f5b96b64e0d128513256b191611b92208f8a2fb68329a33959048e6e16e448d8458c99af0cc090e7864e00c4a5e000000220cd50c2569c000000884eb7aec55c89d34b000000008c6b7021d58c0f88cf3a93570ff0aa1f68d6a2004fc000000769531000000015bade4016714ae93850c09708e12fc0000009ebd378f0b5a677c2e8bc2a4900000002035be6e2268ba4244)) (pickBlockF k 63 0x14b45504170d80000008e4a30aaa15ac627adc4ee4698e853e0000000df827849d5630a96b11c2e9920708e13d79623b79a38000001fcf8b3219945837d278cc24a007c0ad04ba621bdda80000000000000627b6d91153d21e6db24c9692cb326c8dfdb580000000000009d62500000004a305b033e4b704ba6a19e5b59e51148d746cd2c99704679258860d69bb448800000051b6b3800000157b8bad10b54ae12392af4531a4924929b47e34f43e90d44c51e64b727e35eaba33f321ad8c000000f7c936 (pickBlockF k 64 0x86f33fab5b1a1f9a4a80000001ad5af48be5f1baf4d21c21540000002af6118af72c800be7a80152c41404d29b14715cc274476eb5b5e453d195cff0c89350000001f84d259f72e044086c000000148158d4d1498b3a86d0000000000001f0629c17a1447a181200000010c66d800000047263f3d6b1f024b8e056414f665a3f2f6d58c0000003fb37c50e53209fb17de854bb40026c7509b7571ad20ebe6bced0b6400000004b2995b718d0000000acb132d048d7ce8dce0c25a4c000000000000015b4bcf5d864 0x6964a200589b024cae2000000494a39315a9c1bb2ac50b29361e8338096e578ac88c6000000718da410701fa0d84a901d257782ab59c56159427248ced2520000003cab1b8c3326ec416717f349a18471adb15ae0b4027e36512a00000028de8eca8b928264134005d5fa04969e32d15bad76b62bc0d9c0b668680f47e2e7f3903f652c0000004e846b959f39abd04d1d568be0000000f81b628561f27526de000000312630c8bd58e7fd8dcc1ed700000002728db8d2c8f921958c75409a00484d1ef848832d13b))))) (pickBlockF k 76 (pickBlockF k 70 (pickBlockF k 67 (pickBlockF k 66 0x2d9a580000020d2cf6bfdd7d2882b8800000204e4c122f5670132b1992b19d4998df18a57c974493cf795bcd8eac2f7f5731f20138000001475488b05b4920b02d00b609480924efa747c21912b081558d2798df04bd639a9827aaf44d8ef7adf5a23564fc6b8c05e95a29d6f8fbb94278cd323e1a908e698b14cc1660e8a382db15c04dc69e0ec2690ff8a19ae89ae18fce743056245012dc0a31b21c34e0af0c76704da9cfec4c65af46e4081346031b01ca69c682427ca9ca5f40e52c29d08dc000000000000 0x9c7ab1baad15d8748f8aaec58369ab7a3c4d7970f4aceab5634f51b04d0915cae24c8ffb37c00000012135c80000013f2c7479f5370000001be4acf116a5e0132b5c8608ec2ae6b62053623418b148be5c29646e1488b5e4f5130000000000000064ac6300000050c15a0dd308632d05e2d323f08f0d54000000caaa7e28a52a35b8dc000000028a964000000301115c2354cf18357e6ca0924ed8958b3a8c6f594535a9ca94c495c5b1f4bd1d146e2885ac09b91855b248e5f724e65e5af44749d574d69a8f326b) (pickBlockF k 68 0x9e4e3e80000027b72a047ad69868ab18f915fa3a968e0000003dc6b9c74d1bda932d85d7c620789ad27108fe2a84af3fb12d52c52fadd75bc0000000000004a6eb4c63295119e8da58a370550a2935e490c04c8ce0000003306322e9a8fe85dce52d7a3b5e41a9c55b5b9320ae012c96700000055af5a65814dc005a681ce63f0cc118d5912d203956b2624a7b92b1c5422afcd4d56e1f28ae43191f947029c0000000000004ea4d8de642d8d709632595be00000018bd4ae88857c000000285a921388486d30844 (pickBlockF k 69 0x56ca700000008380f90d14675f35a3c268d884836c94c62643bde33000000282429c356e7200000010049298e94c8ad1c5b99c5222c9c15c10446ce4e46aa580b621ce91043faf9544a7217982234cd59a2d349f432a3537de3419b09f8000000eb234f350e38cab6d880000000000003ec5359a0cd8cbdf4b15965723afa3711e9594a9ace69fa370ac1ab10cc011d7914e11b88272515af2aa99e8000000fe645d32552752865115722464aa47e7c1f3980000027af6d719cb6c42742faf588e03a16c82f9a6c 0x2bb9be43869c9269ac70c2671348e30d0cb1f9a3b08ad7657d53ad38b5c25ade86248604d63596633250e4d09574e01c723f9f08be0140db96b28b6fbbd6f0000002af6d2601c6f822756d0e792d80511b801106808267e870eb740941b01ccce730d673ab48b03ac8d1e70d8c454d56a8d562db11b9ce0b0ae2819b7032a5b7a9629795398a6c5b4704a6eb29b18d51422cfc82cc6148952f16f71f0dd3486e9bc632a6da91d340546f18f84b287c0000002125165e934f839d3532cea2c9352d3d97a6ec96ed6b))) (pickBlockF k 73 (pickBlockF k 71 0x196a318000000000000e08854738e33a7aad11304cfd06aa4f7d692e9352d1cdcb6e0c0425f717231d54e4d48bacfc0000008071b80293191338afc000000704db1aec59cd0568f8000000749a2cced11b9800ce24375633fdd1a8896df066a8f800000045dc9e54f8960ef7ac70f035f00000000000014436b2d59d7d19689392e255a866cfcb1534f4cad380b7a91d4f72f8c46c76176db249ee9705854ed35334ba72c940000001cd9ce667737028a12a2d611f0261ae3130c53833d3748ae9adffab01483e73 (pickBlockF k 72 0x6181aaadd251d7122a93a0d7e9da23e000000261acfe0000002e75bb0000000000000000000aabe2ca2809ac00000122f97e5781b5b9e68e000000153857c65d237177499000000030746e8a6ca0b11a9c846d24f5530187851be175ed7eb712de32d14baea52941e6df1da22f8328a7ca63d263c7893691b266a40d7153b82b1002d8245e8ccc5ea371f209513b91669c08a84583534e22b100000000000005d626c27423185cb59d29d4f833cb53125e3e26ae1815722c71afb606f922fcab696e53f8b6fbbb62 0x7fd91ac5e6d7858b2760000002408a011845a83462986aab6617a2b1d0cf9dc6f2ce400000026a631b0104acfc24d7544e7e7c1f3fb72f5ac9574f84812629869b7105698d3a20480000000000000b799cda6028e4d4a3b55ed23b9769920ba4a8acf1469b092f071cd5ca13adca7725627b5384426dbe67528e79a24b4f60b607fd1bd7ce26811b56f9321a4003c5f0d74ade27aa568211a3a5289900000003e402557f2b8bd5a5121feac6832a5a28b2b4484d1f03a746d45485716553880000004fd49e56414b)) (pickBlockF k 74 0x355cb6cd849f101d2fcf6e56b4e1a34ac1c9700000008f316a4712bf46ff17df118fc00000049e40a8000000d8e4bceab363a7713b51d15f8e892d88ead631745b052f31843498b6efb144847ab92ac2da491e4bcf1427e247c2d23ce9129556b2000000174eb8000000000000018956f2884ad223f149c260b4e0637011b52b8000001e284ec000000a52db480000015724bf06aa4e5e69261f681582908e0a3bc632b20b7ce7123228629cf80a44672d368000000a928b129fc533bddb18000001e84cf021825a (pickBlockF k 75 0x3b6d1a9bb4df0d20268259a54a4c1318fd455134c26c0000001b542252b11864ef6c80000001b093b0112939eb48f819bb6860223190564bc0000000f115a263dbe1aaedb17382a8b21c5819689b803d5c53b06d8119b5d3f09afc5791ba5496e8c95856a5c0b242651429cd4aef1e5672ef23a10568fc4048c9109b67016f393a9011091f0ac73f56808d6b780000029c80a926ca7c8a563200000022bcad6f0f17e782ab3889e919ffa9180000004eedab986eda66e1ce435d13313f5270000001370adea8615e 0x56ab1caae6d180000007fdab808c49708358c80000007fd9a72a508ccc0869600000000000052db1f94384b35b8b6a95ed2a2cdb1603cc4ed542a4f67309b00000009728a9069276063432430ad807d505e76d35b94042500000019cd268000000a6d5b729e0950c098dc236a3f84eab80a039ccaa66dd463b5f3ea4af3e960d14be49ed55e703c1ab58000001a040a8000000664a3094811bab146ec0000008c7a2b018f185f884f8d2d9682996b79fb39fc8548d91d4b5380c122d0911a4d9dac714637c)))) (pickBlockF k 81 (pickBlockF k 78 (pickBlockF k 77 0xe3122b5669585e94aee4335765d5239a36511dbdce0ad1a3f09b8b70db8dcaac34bc8cf0440000002786d1e87f48a280a6f51d63f48ccdf0e066c462ab4755ed24866f19cfd969091592400000049591b8ac8ad73a936b153d2827104dccdf09b509c5ba19631000000082b6c6f79054470339add71b8dc9ac7076b681ce92faf5051094c8fc9c357332991f00819cd4be8b33de36277da3309c41688b06c60000004890afb5b95bd9e2518912a7c0000000f90dc8000000c0b1343f65b10dec5b04778b2330343 0x73b5380af4110b42490bdc47c7211b8572358e75c2e832d56f1bcd223d645494138b6000000adc52284a11fa0b60b47bb45820ad2c91af5bc0000000000008551b8192b16c9e88b0a3bd6225f82513f59cc000000eff95484f0b244755c87448a6e2824988e04609b8d7da096d137ec6042ac9247435f14b18b6f2aa666e32288718d14000001002d7ea41e3f036118583d0fac9d47e16d134d4e11c5ae1ace00000026a4a593f49f85bb4f8d12a514c1daa0bd0db80000001d8a5e09301a1e035f8076adf0f4924) (pickBlockF k 79 0xa688a9bc7914800000024cd711981b3b5235c20188beadf9569ef0af22ac111a38ac600000000000033a51940000007749549ee1b19a2adc144c02c0eeb706acc2b48604dc0558dc19125974dd2380000002522687b605a0866b19ee75be0df48753e57e89cb39443b58c2496f95c216e6dccb249929440000007eba58196927000000240bae2c5a5635e41b180000002c86f8fa893400000006f514a1bb6d044bb70000000539c9c1d3faf200000011b423994d1bc65a2df00c93422c1add2c19caad24d8b2ce73 (pickBlockF k 80 0x52c922b984db1467486fa346300000028ef1ac39e6dcfa7235a446b78b6e1f20186bf49946e55c933a6e09794b14aedf23672e15ae089d5c61304880000000d863389c4d6daabcf04a667a1cb1b78000000000000840c6203a82a32cc97956248a36127e8a14af40415bc2358a7367825000000153b58c15b6c6dc6d7859392b9442d686608d6df246338989b48769c285b26f08f25d10512d896edc4000000184d61000000515d16c971afa32b56f8d0db8565adc03a2ae02e5a4f42a138d72918400000005257e 0x87ca2b2a8693d2dd6be780b7e4b75a911e2d48f042b106c57e3dceb58cc11ba089ad6baca6070e6b397335c59da480665c6f8ccda280000017cf48e35846308149a046b59d201cff3a0b614a75b844e296637f6c65d7b5764f22d99a8d48c954bf4dc3580cf8aba1e79c8f278ec28f249644d223e968e526f2c8b5b47c00000019cc9195a246a7f69409ebeb7bb524904b526d5531342db2b780000017442d83f1a709c4da2c4935c0f3408f001d703585b43302d9c1298c41ff34358a91b39d9588d3b8e226c570))) (pickBlockF k 84 (pickBlockF k 82 0x7114aa0000000ae6488dda5725f3d1f8000000d888c51c0a545e7b3808dad1de838c6df245b9d482bb42d1e967a6c000000013f49328719f800000038895467dcb600000007392e40000008596bf0e271840000005e0b626599b60000000eabcff4388545feebf01f11bc970afac069640000004b5f1acc4cce6000000056da9a88c5705bb8e09b494719be2b9e02dda4e869141e02589f93829a85b00000003792447b641914c59c0b3c2fa000000a2a52b91b158d62a68f55d6729c00a2504958d9814c4258d76 (pickBlockF k 83 0x79c82b25b719157b496764a6c2d3eb7d048d3d5652a8124c7c3a71a1896ed7e3d64c8b878563131b94f2d188f734b6fbbb700df52c50651b222a6b0cf215c3481ae2ce8d4a5af47e33034fa89da3bfa8d25c6e6b0000000457eb002d59c996909552a15633a01f2db61f80000005d625e5e55af465cdb82bc6e0f57a640d85b1404158c51d26c729b7c278cae1b3b14e2504aacd7d6e9a9923b822169b5428a000000a9e635800000082b496ea496c000000000000058b8a713947e3fdd259bc514d4be49c4d492f 0x71c1a301049c3fe09eac0673000000353e5908ca8e02cad628d262c1e9d19c559cfd4eac70868ab78fff5861f66a55c456f1b42b19400d78df4ac75c916c4a5dac935257c000000f07d7c11b5adc48f5bc6524a899656f75d92acb035ca860ac009792503f9b315911bd33bad63a294486751bbb795a40000006109647045ac918c93cb496d875f462973d3303d35c6a9cac742025b3a37393246951e06ad6368a64915d278d925a022028894b148976d3e000000174f4e237056b9596b889fa4acff78bf156e7d)) (pickBlockF k 85 0x5a308dec582930ac702736073cdae52db9cc0fa6caed49287046be9cfd59000000122fa7037e3399c4b1fa0c308a0000009fd9a54074956b45ae423a462aad8a6293edc1bbd28e0be4638124ab0cf25598ca0d8000000a1a33dd65b14a3328b0000000427413cfa21f1f9a4d80000006d22b78000000553ad08e267f4119b74f2c98c364cfc62793f96bdb398ac9416deae2c37e7d85d0b23ef09f81e98e0c3227a20ac91c3871c84116b000000020adaca4b114c9a98a72b99548ea51daacf9c800000159b854 (pickBlockF k 86 0x1968a985cad58dbd692000000585db908db14e55b2a6f53e7296bdb1c4af1914b14a6f6cb41ac0ab3d22892c46d09ebdfb712385b99f9cdba2f826936b87d3b69ab8a875caad7aff06157986751d992b15db348f8284b6e9a98a3533f1bde1e4dceab56f9e733fa9029f2938ce003e05a1982b7d5f6de21e0ad6dc63430c423e176ed5595a2a8aecc7c4e20a7d099182ac3ac60000001dc91abdf11b8f3449233d93466beb100f896a96cadf41256b92b0a2073c9ade03adf2b1c6190d8be0cf25b89e32988f3457 0xab49b6465d5c18f14dc0000009205223e0f9de6244f944b562a7709200000002138f8f4b0463b3ab18000000eea8c220fb484dbcb406c211eb4e6a4e5326e00000051bc9c90450a80000000000001b3013dfdece74b7b58863e392af6111af268684eb534dec2a1b115bd04b8c29d6248a29d3e50895ba9cb249018a7000000021b79f82b66a307d47160a5b8280f1f0d216a64af04f7d6122912ed880000012d7a4f6020128fdadb800000060435321b6be17589d9e114dd325458198492417c930e2a0d8000000))))))) (pickBlockF k 131 (pickBlockF k 109 (pickBlockF k 98 (pickBlockF k 92 (pickBlockF k 89 (pickBlockF k 88 0x500890cece46a00000012dc9b3080d7a8bb68e172453467822975f1b9a786c12fcb5e4061ad038ed915ed0aa0000001b98a700e4d8c92dade11ad6301e9a82e345310c048913e47e95adad82b719cc338bea09a4f7ea23e256293dafa2a93d7b5719e6b7ce55185e244894802351575aa05175da4e48e40add67504d2f8a125f8d068dc532d63138abe80000020b02bcc0167e9824aa179e191370ac75aac7a880092149294cb818d800000090ee3e01c45701198aa3fb134020d3641be11c9b548d56f563 0x8409208000000cb66b27cdc638cb5aa0d14d6282402a0000007b4c361def1b800000147db7c18babc40f01951218f88843682a09be2f9a92594008af86d6f6ddcb62fdd18c46d24679a46e7991b01eb89a5eb44e2c9585a407b3f8ade910fab8c28e4e7f563e3e471ad60945adf38ea563dc6bfb92a5f073a4b6849e720000001dee52c000000c93d6308d6b59b5e4900404a10ead70709a2cc88a9b1e3c4c75d3b62a2b8979058158dde4be389a6d00000022615be0838b275fb521cb0a547a31842bd2a47cc366) (pickBlockF k 90 0x9ebd2d89a758c23505f1c007c223ab18ccd5f18a924ca740350000001ed8d512096aa19f2575e25383b2b9fdc458e40000000000000000001592068ea803524ea37d33a11d9916b0e74d7f1d6c9b56b2d5988f0baa58c53042abf1deed1df340953112688029b11e4f9c92332bc0000009b45b44e12d5d24cad28f3463a17436003c5788b9adece097062bc2a55984965842a80000005395b24b9a9606f64d80000003dde464ed0dc0a196f8d464546605b7b224d6c6fe6a10fea49056cb7342cdc94b1ac6b42c6d (pickBlockF k 91 0x1598dc11c48e4585a6c72563e3a3d1c262caf20000000000003a319fa8c749f4f9c71000000409316cca62480000005baeb380000000000002511441d6ca6275495082b2c60000000ff9ad93344906606be80d36e2995238d1f1ea658afce79e700000002fdd14e7414b23c2c64802ab18000000000000ab923b374d20abc61129b80ad1c4a4400b9b109631b000000040b37c1bc6381bf11c8f5bce2846c7e55c929a96293cb9d8fc8cc67f20adb594c2db8000000c5ec531f9d2a3b5358cf718e668dc7e 0x1051ab2edf5f4d702693d7a576715b21a7a9c0000000b5b46e25d8b24b5ed3ceabae551647600000048be1f10c92c864ba582af82200000008978f8f47d7e1b453a37c89780000006e126c5419228000001a2c8c400000000000021039cd99a91880915407991a80000015726cf3d195d00000023cd59cdc308823f25e56363b0000000852ae100e07c4c71321ba64c9ce9ad25a10457e9eb7aaf45705e44a86631745c4abe928adb90e36b8540164a3edb8057a509d249193889345f9c250000000bca2a932c259))) (pickBlockF k 95 (pickBlockF k 93 0x695e2fa2f71c0332490ce0c70721929116c9445d8adf432b7c7a3f39b45d58de176906c61354dc2319c571589a98db18a27c4fc63e40385c0d8e8d200000072553e228e9100000007b635736923e44b6d0ced569e92934b4274b7324b1697a828c34c85aa867c0269c9c000000000000007882b2ecada0ac82c6139c6e822535d4e0dc15722cf463b606f98943224559279ac74194643d02bf0cb558e1e0adcfa9b6800000043451b9da32ce81ba715e26b796579ce94b27c82a14c7f323f26b2d72a2c6e47d847a (pickBlockF k 94 0x122ad996a76bc7ece7700000052fad98000000000000721a310000001b340f895882780589509c495895e2b2ef627009f42a3eeedc81046fd1fad68416eb385f6de06c5adef9b26d4678a5cce39ec12047f54e56f0000000a129b865a68e919b6602933dd38e4d0000000bfd85a0d86b50e4b5c5ed12d84c00541a49b803895f04fd6deccd38c7de0920a86d085e88ac28956b2b181293524fc2904e0eab156329d3298665b8de54a11975714c522d8000000aff08800000082c1abc3a918a72c4710ac672 0x441a3f504919e6212d8d90a7e70fd3a56415a5ea36c809f5634a92bb39311656590881b984533f51c00b69780000014e737c9404221c0c578b704a8000000825db1ba81632730ce70cea59391e29be964de70d8f5129a7000000020665f1554692e74d731bdc1fcecb59a8958e4287c6332ce3700000011e64964efa64223931105855ab2e4a8b1514e0596b593399ecfb0cf50cec673bdc22a8af58c4e28b743ab8071dd33b15e960661ae24d4a3f2cbdae470d1600000013d7d6b0000004ea456e83208a2d395e)) (pickBlockF k 96 0x511ab91e819fe79cce60000000000001ae958c2928e00000006e1db72b460fd7178da1e6572000000485558400000000000033752b1fde915d5602ab4ca6e4836bf07081580000007a067b956d2b9d37144000000d59b5a55ee36cd108d542b8e019105580eabea0c758a1e0492000000112a3f2a7695029b2489ad2443622b19dba9580000014d907d01052440b99faa89ce456425b0000001f3257a018696236c5b7b049400000004fd8c74cc56f79c9ab463d5f9c0b08904234f4f573f800000000000033795a (pickBlockF k 97 0x6f91273a2c4d21a2acf0f036745022b40b31e17da6a45bed713fdca398ee59962a8c718367b4c3abe0000000d1c8c516e56143cda900000000000000000001190be45028f574fae2626476056d3311b15bc711ce6000000860b3e9eb8d90e9c296e02944adb8b0994c9392dd4c600000000000032bed92b7146b58494420ad35cd0a58025269d4205670596b18f109b9b3aad2a2dc6cad11aa03dc981878cfe284e7355e01a80000019436f8d9a37c11b52dcc861f1ce9aca27ea6fa1c62c27469ae94b26d387a5e 0x22833dc8be9ca8884e104bb5701f2b6bc0758cba051914aa49325527d46d1f16b26972e9d7188593b0000002aa46a910d3685c55a380ed5ae03a2aeec4354000000203a4d1345ac8ca716e0000001ee29a1b484bc00000008d52389fb58d743088e6e2353d393350cf9ec99a4dc4d496f52ab3946fe9b8c4cafc7988565d51a90000002580ce636015456449aaa0f1f50776f834815e655938803d5f4e964fcc3c37e55e01a356696d3266b04691609d49b380000022174d82462441052be86265b083e49d41e124)))) (pickBlockF k 103 (pickBlockF k 100 (pickBlockF k 99 0x229e3f01175bd037ae08f303c336538431f5da7af6cf1bfd6700000036ba95e3a946e79447080bd2692031493a56a903b86524512a1c0d58ded1ce14204675852b61a849593816d100c166619230311e9440cb8b29ec1600000001898d88aa96bd11d57e28852d19b0d2e7526b6f86a5203f9b70693185abeac75c426a1bdc19a71098c6604966d136e1e14b24e3d59e7b74a03ee3705bf4362af6d1cd9828677b94772563801484d10c68dad7a23429463724b11b68ae49742d83757f1b84f825105daaf4543e80 0x6ef4233e499f876e8d8bb167f00000022e8d8000000000000024549a3f50df015b02a7a716487e5382dee9255398be8f335a3709369f2f5c25cdafccbe87d4cd4198000000db96bcf1447e9c7ab59fd71b80000012fd24e00000056f05f04ce288932258a12121c582dfa96cac63352705f3da3b52456eaa62bd4cfc634aa23949f45f12dd6cee71a664ce1b447c0510d2c8e0124b708bcdbe1aae9b28fa68e88b568495ab0abf21129304ae08e34d1c50b056e4910cf58d93421574942b7d53c5716632c0d76370) (pickBlockF k 101 0x3b7a35cfe35be20b4a80000000d26b0c6d61543fe6970e19728305bf3c0e96a9146968ad844333b3926f31a4d91ae4780b6e5f24b345ec8e170f8b21e946ea8092dd0019c075b2787da15430252f0a02910000000bc4d717aca3180ed58c49dafad7934b00000000000012fc2af2b3b7e0389a880000018f68b74d367279553711b096ea14adaf958543ea9a450c15c934cae152d57c1f9caa4a7ed0e4c86953a9055a9f2be8000000f310a81b0c6f07333d9e62d5e1cf268d72d700000000c0916c0606fc9c424f (pickBlockF k 102 0x7fa5b83ebb1f0ea9ce477bc67042fc034949c1f4b46e4d4b53439d2605935c0a884caab9563301a31c060111195ce756bd73607937240253027569d1cfc6d15edb426275a1f0e09e76f46393e235d498979388467560b5996513591ce9782e5ad6429562a688adc33a8fd6012d83a245b1969b7981114cf986dc000000865eb127d89f0a658ce7e125385523e0ad19cd90d8de415b6f80bdb7800000255b25722fa7e6896b117c51f8a47adcaa835262e5be000000274daf547437242e42a3db89acd43af855b354 0x9b63e8cb495c00000094ec700000002c1314c000000a5bb801b422f03ba542765afd02256316dd3e0000000ea98fc203e7e000000080e11185b6b2a3816e2e7dbd186718e9466e1168a64512036cd9316d35faf95d19745b4c0a000000000000039d1534195abb224d5e42f4c00000006ea0b233969b245f2fe9c32526b3d323dfd5a4a9aac4f873433482b934595bd10c8ccfbbd631b733b0000000440088636c7089903e3714940c976b00393539ef1a92fa24a09994a8a4646c99c73fbfd558e21604a64aa5e))) (pickBlockF k 106 (pickBlockF k 104 0x417e3501c44d8000000d59d7e27ea3100000012122cc0000009bfeb108aed49c96ae200000000000048ec979cf30680000006b5ab800000001c36e00000004249b804ca9b8f998a602dc614eb1a4955a93000000148d36ea091a3baad5ae216cee46bd6b1b4936046b15de736c40000007655332aa89ee7f602ef1e26f884d1aa0bb5f52ad4b147ed6f1c473b964358dbb4afc203845476daf33b31a0000000eab36b7851b84b5e9adf9fac60000000000003af11a1eab8fc330363460d362b1b1b1063ae4ed4d67 (pickBlockF k 105 0x45023712c8d60717afc95e26c768cb5a3cd16cc4ccfe000000825d212e04d5000000084957c279936d380db000000051cd6bacbabf41ec9608dc2a929fb578029249eac9c23490a8ead67e61fe382052da0e470bf0f005e5a15253a909249724903b956b7a652250b68e4189ac60000000000000000000690ae353ec6e2580a42480dc255b4be629a5548073980000005f34c89fb37200000007995f88c68b200000064d0ab2e3851106c8b2fbbd7d26563e51db589973adc025d679b312f8eae55000000086496c 0x3db0ab927f1f9f4e8e120225e0000004e80511a4a2e07de14793a0a28000001f4b06a02067f292417252c1123d526c0000004495b83dbd1c17b14af3a0a6125f82241e69c1150ae0cebb6889deb1054a9ae0498a677446e595e3e04895c97a9ac7542c51752ebe56dc980104ce498a4530931be4fbe4990332fa0adc6b0000000e261b569029e6b0c7e917eb48cc09ac25e28801606c5a011f099c925ab34b0f4c34000000000000008d7ace9c423b6e1dbe0000001ff6ae432b15e0000004f0b1645e96aef0767e)) (pickBlockF k 107 0x76a5afbbed1b97624b8026367412d2741759f619d68600000005263a0326094c772c80000000c81ab23cd58dc110ac8ba8563c36b8240318a992ad8000000732abcbaacd5c2380aa0f7261042dbe00000018024d00000006f1a33b33613d43cadf2af98c7365b146ff1bc000000b4e0448a75bed4e8550c95ad6eccc666a223118db16c000000000000000000046650e8962b84d49437f24af17a99f92054c2e08d7e3cd02530c61505a76a510ba600a963711b09ac000000f4b24714cab199829206606d70f056a (pickBlockF k 108 0x60c1b6000000023f8c48b12580000003d14d60a5d8df53936962a5b00dcf18a0e608a5711282b1a2900000009a98c20000005d65b0d68b5c1c648d6cb494a34109b20ab1640000009826722d59bc1e6316d3424c8958a471bd8371450150739af54cc15e6735b70000001e3c8b4e05c7c479a3393ed5caa024a73a237c4049ac8ee40d54aa6ed21296426a8a724ef1c800000065345ba2a634bc155bc00000000000094a5ae1090d508856dc4206730906322e2a8ed2a8ce691926e00000019b11f85f12af298360 0x16f630cf711bca4949688656700000057085f8f734defe49564da23e2746d900f56d8dcab64755ab3d65b188aa6ac41b9b48a851af327915e7098b32d7d6a41deb8d44edbdfcf2b000000005f935a2dba319408bc5bdd710e652a2c16111da56bc96ea531fe339a3c25f882a6b5561b5e0000004b26dc0ad06c0f14256a9cab48000001c948b52d7a6782f92e31471f861caf92652642996b3ad009d8f777000000000000003a1958a886af84d4a5f2594be16d2df06c2afd00556bacb032d4a815143eaec000000))))) (pickBlockF k 120 (pickBlockF k 114 (pickBlockF k 111 (pickBlockF k 110 0x8422b81fd758c00000053093400000027715ad8a98c2e4a15e79551f27105aeb784e0000000917c392c555bc0000004f196e03e131163c98082b4675a5c589595b832815f838c08a31cb6051c1218894128cf8918388e7b8c1b39bd0adbe276ac4c4146e2dad2f52aa95400000037b36e27ba3e46e28feb0e4c80000003b692b8000000eff4b00000009fd827aded9c5f4b6dec86b4b7b72b1d6895f57a76ec28ed7e561230baacdbc15b6965a7d6327412c8ec4931446ad4d7924f24fab600000008b4ad0b8b571 0x78f12fbc98961a30af2166a5e19d6bd290c1100000006832459898921c5695d33569261a47c196a29bf309928c768e00193472c237105651d0a148800000032e635aff6158000000a838468061b7bb93165cde4f8c1f17c2cd0aa31a491a8a94b6337b5a6ceab29c7b58cda1ac6a93a6baebcb317435f800000000000074633928ead11c442a8415b4badce36bae59c8ca68be9dfb6e0000000000000baf2a549846f86742ab3fed4011c26c000000a254b624b0d2ddbfac8832a586079333de158e0974b50cea47) (pickBlockF k 112 0x9cf4aa000000007c6ac66c34919443e413b1f80000000000004432b78000000833ae728dd6f1746bd13cc49c0616bcc91a568bb4ae39771a27528b358146200000032659c1bf38f842067b7c191f980d58d4e84765c8b6211b497b82215e6ceafcd18d7602f4b2233c92109d4be45ac8c49901e30fedc0e064c484402e0000000f18d588382e4a5946e9d94a2146205c8e7ae241956462a5a1c3c0d4deb28b600000070493709449200000005f167fa9e2b1906b5a67af4d6c5cc7ca4dda48cb493d6ebad6000000 (pickBlockF k 113 0xa1fab98f911fd398aceef0c68000000290cd1419a6848e493400000035225f142105d01792b52c6b7c7009c0ff74726c70276d509880000003370ca1cf56330cda5ceb91e2b154ac130c708e05362488d91da94dc0000007219af874c51205cce415dd619652b104302324d08c93b62540e9ebf1e1a57082b48e000000290131194d5ae03aafc152c62a979a4cf5e114c9548e33cd6331b629a87959cbaa268daa3485ad93109b914e303afa569d60560e2d00000020bead51bfc5b3b7a33c33b1adda5ade000000 0x9f7d34b5675b567228801757a0995230000000c4c8dc42992f7341a10a3a4d0eabce7048d7eac273f8c9ad09d4808b42d9410ac1a20926951e838de280c6e54f82200000000000000000000151b7028819000000090f9602fa9360bb55a8c106a835686c5e1637086d164be26fc32d26a13f41280000023f87189c42673f0931d4f8151eb149aad1c5f147922838edb8e2b2aecffa508124a711e95a459d8d04ce67357bdaa1b1d184aae8c4280c664a31b8123e150ec94b9024c5f3e662fa3935f84d4ae8000000))) (pickBlockF k 117 (pickBlockF k 115 0x1f1ad378d16674a2d829f944acbb3dd31f9cc497ae327745220ac9d812e9985af4ad3b2e7ba2223e8000000cce2d80000008781a8846653d79faf4da347e0ec6b480000014770bb5aab722fdd2b000000255b4d61e54588929b8127f9c807cafd39846e0000000c0914ca916b12c0d6a884e2b1ca71c00000010732485d3dbe0000000ac88ce32d567676938539c9c51cc0880000002942b4000000000000157867d8b822b0000000ec70b8000000000000124519202f04b0cec6f956eb3a3809102f147c8b3855 (pickBlockF k 116 0xa2552f565b5c40000006535635e26b1c648dc0cea6bc56367f080daf24eed64f996be0000006066b7c3c0d8e1a74ba19bc6b2b212180000007c86fc46c567956c91a3275c0f488c88f346f1e5c0b80000002a504ed59854265638b7c95bc2902e0a2b2460000003b935b8c956ce000000521823288d588000000ab923f32552ed6661700732a8dd25634eb0a40528dd9e1b2d8c0446f8dc493a13a1bc3568b20000002006b89d3c9501ccafc27e26c29c0b2042454a6cc49e000000a2ba2f89c515e5af6d6000000 0x3361b18ff15f9af228e0000008349b918db1c420b28911056023853f1590d4a9628d0cbd37e99292a969f189e286e40000003ca2b8a8e0599a8c29078b261202db3286518400000059a67372113e2cf81112dd6dd024b5f20e13fbb2a9b95164b150125e00052a392cdc16db0e4595b541c963837cc4900000009cc56b5e6a31070916d48f6b22b5d63070e3e3af4096536ce4c6fc7419eca222875c6b4948cf11a4f26a5238000000bc50a90c125420adb3833558c512acedfdd798991380000002091ce61e647e)) (pickBlockF k 118 0x782e370cc0d2c000001109c62653a3918851a823548728da5e47312292fc91eb718dc74696c830ca235d95c5617add59b95456322dbaacd7d1368dc00000001cab1b02b1f29428d2b1b9573b523e115f5fdd25afc7da3561969333a0098510606a0000000fcd1e9058d5cdd368688516e0000001ba6d068404a6000000ad553dbc3b5a446d2a644756b0a40be423d1ca9b24e00c096c4678234bfd5f45654aee811644bdd36135317e277ae09c413b8676318000001cec2b800000000000027b59cccb34bcf42827 (pickBlockF k 119 0xa674a5c752dbc8dcce72d7a63806237b31b15ccb96dc62647e5229323d824916b26be0000007d1b39a0cd59416dade4b29709031b89bf09faa8f8dc04ce729dd12f5540d5a37e4dc236a3b140533d65d9cc0000012ada4d0e2eb725bb5be8246cf01d15b00000046be581d7cac42ec5635780b212161503096bcb1546b7879acbf50dc0dcbae096ea6b2a76b7a3931c9e2347e800e73260238c33b165e1e6de0000009d3cbe38605128e6688d70d6b8af2b1986a948c33ac4aa086d6ac8224a02510c424dca33943 0xedb41b184e55474dc0000000000002e2b17d57aac4000000658eb8069314c15b8c632d26f1c963e1bdede1b9d4d8cb48460000001f34095f4b06c435a4b4502b3817f1ca3a94a720597c0d61b6236e5408af4d14feb492ded22b3c95800000013cb56f2889a4d54a13e2852ac00000069d53c0854d498b98e144a9362c4d2f0000000000000f47a6e8d25ac2dd611cd2506800000083e6b40fe69f8b348fc27e672a2eda581e892400000032d56b02ae2c8000002b09ce6182a3563eeb121b51a1da9ad6f4b347)))) (pickBlockF k 125 (pickBlockF k 122 (pickBlockF k 121 0x2f72b0d4e11b54134ae79396011b49bb1749c40000011e98259c7ab78b2a9ceafe0688cf455000000192b5be5a029cb6dc7f71ddaf1cfc1900000013a946b870e3849225b20e1ac400000032549381079e09c4ac753e25616ee38d04859a20d6865ef85420ada3b0fb9c957226742046f00000007fcd5d4860941e627e9e8ca8aa7316c0000014a3c5319e6b3a59119082cafe56426ba355c0512ad7e0894a7087a5635b630c57917a7bc4a4a59d699130c6488b9c8d746bc0000003412b8cad64d856badf00de72 0x74d5bc42b0d38000000f83b7a00000010168e40000000000003ec4934752d3eb448b4f91c608051ab0d8a97ab71ac6e76a7153a09da6d6911f468b2816c58a6e12c00f494000000017785d0000003e0c8cc00000039d23f49e62b8000001cd1acaf4267088e932ce3005624a0f85a7a5e1134af11025b000000085d3457a82b1bf9e960f86ce67b9a638e2b3f1874d6804c8dc67d3504a3524ba3c9c0000000000000425eb1a83758ca8804a0000006715ae4ed59c800000101824434d1b000000004996f833036f) (pickBlockF k 123 0x821a36c2b85800178fcae947c0ec6b2b7c8dbe09d6901a0b624931a93a6f17c238cfd5ca34f3410af1ba89d204902abe4b6895acb70cb51bcbc4ad353e056aea2373e968ed2246a20000008a8ab844244d8000000ac65634e21a891cf5f52af6c832b16eab0da716e758068f8c00000001981a9cbb358e865af88cf0475dcda2d1fb58d7158a713926c634637054b59ca4904415ee725161bf2ae44ae0314a05cca7c000000520ed24457ae2e07a705c48ab4a7e93c2a54c676f242a865a453311b86394c0000000 (pickBlockF k 124 0x1129254bfc15815b8deb2ca481cb1afa8449daadf2891699436f9235bb1015203049020ab500000001ad91c256bac6125a704961b0cbfc15063cae20000007c592e0d7f5bcc97afc0000008076384cbb58dda5ac653ea7889792f5080d882f14c91012551df6b9000000270daeccd08145505b02c9c55c0000007fb83554e523b5561b0bc04c10cea6f0000002a7315cac88b67ccb579b31a1a9b91a1da9adf53d265a198a90000000000000fd0c5881e8be27585106130f833023b34009a000000000000056424b 0x65d522d08115e1028d08438470a2e3f3b60db1e28ce6030d6d3a263003b11905652ae000000034eb0000000046a4e80000008d21b80cd91865cf4dc7fbc5378f9b045839ce8fb0f8aa3a5400000050051840246dcd3ec704702374ab655c2bdcf4000000196a2f80000013570d95c45630ff1c0531f1caa7c4b4dd93707d2db3bdfb58eb554c6e285635f3c230489145198ce6ca75625b6d38194c9b84e22a91bf93675409c1b9298cb136bd4d3c784fd8aa159051e8242dcfc4a6d8ea4b72abad616dbadc5eba69))) (pickBlockF k 128 (pickBlockF k 126 0x7c833dad38d22aec8af4eac6201da2f1fee50d1f14f89eb46ca6612d935249e8404d6f4797e00000031751f0a452dc000000000000329a9f09994dc83c0440000000000000000001348c6800000017ad1914dfae61c42668b293852321593d58ccce5e701944b83c415a000000102734f28c13e4e6c986a544ad3cb25b519ca7b1ed58e895ce421b5700f192a35b95f61ce46ad48b710000001be49788384e474f359a9502b88dad2d5672c0801c6e7432b91f3315c65a4bf0c7e7f4911b7037d5c9c39ade000000 (pickBlockF k 127 0x6c9342b195bd5626e424ed71a9e631a4f15e66c2afa1b094f00000037879fc94c8e533257c21b0a3a670d800000000000009d373943795c9369497438b5817a2b78e8c924de14c80000001bd8b1bb5209570f4ae6d82697765a9465adba7b86de5aa563144ab1d15c0bcdf18c72f724883889a48ae8fc2354c60a9b641981318000001a31adc000000aeb0b227315bdba46dc017342885b3d86c251e5fe6b00000001702b7affcda1046ac72d7a4320ae338d3256cc806c122ba439fe49a0718d24000001211934 0x3ec53389f11b435e24ad1dc765e5a31c4545c88384e6d70d6f14073fa9035f49a96960000000facaa4bd64de0be6b90c7e773361374a7a9c239c4d280f46614249a4b8e4d8b1369c7a047600000011b95f90734d04f8d624d383e00000014b326ede4b745452b8402915ab714be000000adb936ad64d6c00000125cb645f34a380000000000001ab57e55ec250000000b2926c01757651b6b1b56616a7968a541234b602229991d595a3c278c5e93313eeb089c55fd345ad147995c00000014c4db23a94864c057c)) (pickBlockF k 129 0x13f533c2a91c104668c2a7d72000000199716602fac60000005c6b3fb9f31e188badf12527c07ed23c8775c0d1bce714d81708d63188da8ce1e08c702ca74703c3e54d2d001640ca000000000000233c929ead0884f336c14563423e2df0227088a3384f5e54931dbd5884dc4a52b5b679d4a339f0d1891c32512b5b6311b40fd3a95a48384e1060d7e5e56b1c0295fa37f6972cac525bf73d31e3588000000b1536f6066b186fad6046d69e6ed36e5781b4d3ea90c5f12b704bb5f2712b5950ed2134e8f92d3044 (pickBlockF k 130 0x6acebf92bc05c0000000000001c95382b464fc361ace00000096bdb79dbcdbeb2e2e4870a6c03adb30636921c2d28906fa470d262fa4149617cd08a92657f72623183ba5703a7ce4ce097c6b72b1b0c89d8bbaad2e2a95500000038ef18a7532c92bf35835feb8800000050148ab2ce7b2b1a314c865f1a8d2c94c7e7f6cd1b8362adf28b98e333247c57a4b2000000182a8b4cdfc735601b74a145b28402ccb15156508b3900975ac36148e23695b19b229c2b0dfa0496df29fb5b56009a3b7f5a1c2d088333459 0x2515be39b71fa55b25f13247c0a9537cd9314e02fad681147c000000554a93c4fd4dce1ab7e7e6812a3c39cd5724df3de26a26a4b180000005436a143b67302762c955358632d06a9c43636b85b7342d168a518c4a68e727de12633599c0000000a3ae7b09ba355260d886e74d456445300000053ea92d0932d87e10455aca2f88da05c00000032b563a645b1b081159a7f4c80adc5303ed370000000a0f6c00000000866b3b7ac9c40000007b99522a8b3f293e5c2930acc00000060a1b01ee6db8b7a6b3540c6e)))))) (pickBlockF k 153 (pickBlockF k 142 (pickBlockF k 136 (pickBlockF k 133 (pickBlockF k 132 0x8d53595035f2a2ccec1b0a6f9892be3f4ed3653068e9c426f3d8893066e9ad9daae2000000000000457959c744ade56425323833f0000002ab62dcaa856f5e42b1c2ca5391dcac70bd47e97882a00000005f10ad1a337268e9bc56e95bda9f6d344b24106142ab822552a2ccf40000005764be25499dab716dcd2782460222fae2cdf1b104f876d25b80502b2e35188f734a64cad715506b9aae44be8c78daba84620291b730fa9818ec0a800000000000044259c88016e00000008885384074158ba18fc7b9a5f 0x95753f11ae5aa13c6d2840c72a48ab7af135f4ea96ec7a746b46dab10000000ac82ce0cfc7c1b15af32e7589ed926e690b5f3ed0ab496c9500000000000000000003bda09699802a0ad9560000005048d8c4f9ce5123d631eeeb822f891e865ae290da6912ad2b44f95f85da6c511d27d9971a82af6d2dd247187a736b0d5b39c8ae97d644486c32672016d36554ad0d46749f094a6b68ec2250fd9ca7b84760f726c51deb531301b1c35afc0eed70a699bb527e9525fe4b52aee723e9136000000255b2df1c4c5e) (pickBlockF k 134 0xa752320000000000000912d712516b8b4cc511762ac488214467f5b406c35ad6b00f80000008226b7871c96eabf4668ddd6383491f00000013b62acfef47e1050adc75213c9b82cc4bf47d341919c7bf5c0000000abd94b33623e986714c0000004e9b585418a3c4209729c36b800000001c9a39eb71b81bc8f80000008dfdad8a171f14344f8ff8b80825eb3c22158cef74dcbbeb800790aa1ee2549084ae0ba6a6b694d2e2d0a91ce4cae800000065d5a4d1e8d627678f835696c00000038b2df0a5d8c6cca354 (pickBlockF k 135 0x28c2be42b8dca38b0994e4c7c196923ce71a00000001109b4d7b542a0000002581ac40eba7e82c1afccad9e8000000360156654132000000270fac6edee78489124a4880d21fead706946e822531c992514000000af01660bbe3700000012dd6bc0000000000000000000c956aa23695f48902ebe0ed403eb2ac415c6b6ace2d8cb4958f71acadb64524e2235800000000000114d83f00000023cd17e500ac40000001a0eb14ad6579fc26a86c9463255dbe434452c00000014da6e176ab90098dbdbe4ad64bf47c 0x35d129bf9891608946afe783c000000490c9b13cf6dc07c567a19f3fd0cb5c94e846a6fe97ca4642d4752d7c5014dc0000009d68aa112f5c40f56c072457c22b2b3873cd89a268da0419600cddb5000000276a4c000000088a9b1031a5915d72bc00000011b52383c4d61fd44934cc567961a3630535c675269e82dd6b80591a8fe71b947025c7ccb4732992b4092d6d67c4908b3a594948231866d0d68548c94296c080eb790051b970f4b47fb94b07a9af2ad8984b3a8de0b25791bda2f147359c93aad7364d6f))) (pickBlockF k 139 (pickBlockF k 137 0xc15bf48aed7486a2be6ef56300000039b35d8f716a460434359673b891c5f1df58a63c4128527dbe15741b0da80f81280358061ad800000250128c798b5687802e928c958ac82bf44f95430cdaf833f1c0cd78dc8e1924a27f3eaa839e90332e122f87e172d23980d14e7d7adf017c62ac32288cd4dc1ad7adf26ad793b61389b961727af46753225c00000008dad0e8246a70c89510e391d8cb51ac5d20acc5ea5f6102b39a0c9cd0bf2d850da5c82773db21ad0c14c6c103f9684b741b9ea04907138be000000 (pickBlockF k 138 0x2c19a0ae9f5bce068cee0207c8dfe29c39c8e53fb8d93a568032a09b1c8e11c5da8e4dc116e1a3d2924a55ea02f6aeaf0266a176b989f918407a2b85e7b6885b2321ee316c2072c8c0fc56825da1baa0d5253dae2120c657c36b3a2195ac73a4ae9c42516a46b8c7031fa19d4d703857c1a3e39194c4a0a9bade8a1c7c000000111cdbc2ef49296bc5353a49a20ba5789658f836e04580be372ae49267658fc97746c0941bf00f95f4076ace4b4c5905162935b89c19690880000006ff6b88364da00000007ccb4f 0x341a3f00000001fb6dd1c4c7e9ebda484ca99a11eac0bbf96c000000082edb2202af84b8b57346f3d8000001245088000000416eb7b29d9cdbb98e26ba56b6ed33da954d79da94cd0dcc6e802a373ac91840000013db3665099b72f9a91cd3b8b29b845b11d2bb28aa97548e6a0b6da7e00000027101980000014e40558a6c9f80d89500000010ceb4fa9b23a3e2d5a0a9b2bc124c6ea52f3f32039e825fac699dd6325f82338b04925362840000003c94ae0de59e9859488c5e95353a23717524a0000000fe6344)) (pickBlockF k 140 0x6ebd2ec3bc939cde8f8e324630000000ba55f6a02ade82aa540471a88cbb199258687169a4353fd331ee699c6d14f85eb8650de52a00000028b98b2f6c9337495b949d4990000000cb4c5e9b31a9988811109c4c9552054000000084a9503058fc435a478ea51fb44b5a89708e0000000956e3538355a15806fccf58540000001db4964a494863d026c20bd2b13a116698f8d448f56f37c63793564d919528917b37ca4c2b500000021c30e44c0370000000221917a1e06df463b439574170000000df40bc77bb4b (pickBlockF k 141 0x7b052600000008388e555d45926c1b6221958e13e6a89c436b4cfe37239adb95d2af903c269178d36410914e0be4dc00000033482a0000000e4768677bb6b00000000000022c56dc7e1466626e3731775858bd6a60000001bd93780000000000010b458c000000127f9f9840ac67ba13599d4221aae9b4edd4ab12846f07323938ed5a124cae6309a704175a930815bca30ae24452528ea4238da91484884dd10b67f7a49214a0d5c67eaaf83e2c61000000000000015b8bf48084a1bc5273010dbe7b8466328b70 0x3f0ab388da50d2a88a40e3b6c5430b228db5ad05d6e03e8a7c24b529554c4f01b06c0000000ad562c0bd45d1fed2d837b260894231a84208a1366e13c347c2ca4af0ee558e6498fd154057060739475298e05e4dcc91d7d9075283b2e8d9d646c14fa822000000282715e16527c0000001ca1ae24388d5386ad21ff14b77b93723b2958af4af26d0a3451d73980000028a7250b8c26e80622b987e990aafaf400000000000016925b00000013cb5631b42b3a166d5293008e0000008782b1cacb148000000aeba5e)))) (pickBlockF k 147 (pickBlockF k 144 (pickBlockF k 143 0x75da31d2db5f82234bcf69b608000be00000021da8c93a93430000000c569b0000000eb2343a222b88dec1b6aa569e11de7e143e3796f456491369278b36c223a3745ed1b839badf02495e0000001b951889d04ab130b6e44d8af46c84d211ead0aaa233ae212906c3599b642a9493456a52ca7053718a0b649e000000a05cb22914490000000e6a844a6c8be0fb51892dd6cc66f2388b06bf192d5fa8f3ac53ce46e5c6092071c8ddeafad232d45b7a193639651ae796ad62252454eb024355f9c8000000330233 0x9b65b830c95c9c504b6c5d5710000000b809791f34cd041a572caf3bc58b1b9a75af12d7a6f9bb52f0de411161c6d0c83a6c3306b443f11d061c2f88f8134350db8c5b8d78cf58f8000000ad102bcb261f203a0a85aa56f9e511aa548510000000af0e7a755a29d0cb1c838e6b60000008c9ab1873c94c1ac6e0280a66a56d208000000cb3ade41594b885937116496e4d7ade8a1c6c00000000000013810c867e36307612994955a167f6b43f1c591be6b1bf105f28248a6cb4c5d87c8a94e1f5bc36128604196c) (pickBlockF k 145 0x86d2c61bc09f0137af900e17c883d224db25780a4ce6bfc57c74a4aa243e18237f8cf552a435f362f03f611cd064c6101d631bd9b035c359a8deafc00000048d0a3b31b17db214ec00000043cd3015a2db0d2349e415943a01127b704d0dbdc29084907d476eb1d74e5b800000122e8644ba6b084b7588000000cb9b5109063b9bd75ac04b6c465b1362870a200000028c58e01ecc628c0c322ad89b4eff0a80000004e20b39f84d9c000000ec345b000000093d5c0000000832c5726a519986e591a888dc000000 (pickBlockF k 146 0x3fe9365672db2a2769e052677204b3d12124d28f94d8ca29345401248000001e3c4829ba56f34f6b851fb188c9547c79f35e824eb12def1b0000000ef22709b3a3928b19ce60d2ac1f494e0000000da11b97896a4e7616e718f390000000250aed00a05aad16b125bb59e84029cd1de736d61aad6295d8beaae638494f355738baac57a0976df161563457eb800000020faae0d903580000000430e30000001109a3b47273b8000002589ac4da02478986318b5e95400000032d15716dcbe0000002ba7afc02aa66 0x47189b55261506f28fc889c726705be0000000ff72730ceb4b00000019b15c505bac718f056183d24994d1ae3a96860000000e3124bb1c552089acef0d9608dfe35cf4cda1c058fc000000266a37000000190169300e2700000000100db89594bc0000001a0f3f8e728cdbafad0432d7d417eb11642db8f762a8951c5908e1ac00e4daddf10706541347d652e56491f8a49ad7024c5719be2dc5ea9b18d6ae2b5b57101d92f298011400000121b5716b913085ded468964d6d9d0640a49be4c549b0964078e5356a))) (pickBlockF k 150 (pickBlockF k 148 0x956e2d32c89b00000013f2c64adc537ce8ed25efeaca23587ca1f8b648ae8cc0000005f16739ee129b03558e31e0b46199470000002e1e56c82b8ab16756f1051aa14455a5864cfce2c25421a82f80000013134d04c216c4aa0b10a9ad50568cff3dc34b5aa89b0792d62b444b2ceda7c91212232135e087429b00556720bab7203c5102244d911557e1bd9b6426d1c04576e0fb08575badb79ac2d809574e2b71c6819f9af42b99c9bb4ce6abd8479fd8a7bdb899c000000aaa46c7c47393c069686c58c4de312a (pickBlockF k 149 0x62e83e89fa4a000000136ca5e0000003714d4236b0a8e9dc6e896e2d9d5ad805daac40be04e064c924426d3800000060335f58a8b3321b18c0000005fce7fa1d8bf47931f25814b91d4a4b74deb71510990f310b50c7e7b0239b420a4d6111568a9cc35e612e3417599c9da56dc45d1348b06373aac4f9bc64dd53d25158a9ab956cdb02388b65d7d6341942b12e21529d5ae26365708c9dac00000011bbadf0b28159232b322e95caa546ae3b15620c4f392ee6d46b712ce00000089ff464692960b3c4e07e1563 0x6f91a789631f84234dc13fd6f3c073dd2609ad30f8b2786d781f5413a38697143cac699ab4b42b93e02b75ad1754ac0000007619ab80000011c4ce6f7c466862d3588da4eccbb2d86d11347272b102b6d6c0000012ada67660637270c990abe28912db4b8ea5ab96699dd878ce695446200000008da0dd95facaabb25c90c62b2f6cd4cbf74ece6803c3898b6233c91800000139867b8f39280000000bbc8f8dc383400000020c851238d8fca2c67f65e6b68000002823aed2c9b7c3a343650cadfa6c2ae2250d62)) (pickBlockF k 151 0x414d330000001f89ce4f6e263685a2c0000000000000161c6c5959b2156b1f00eb268cdbb6042483e315a5f00000012c9a7000000008da51c7f66dd3fb46157bdb6524cd790bf6c2dd256b94fdafc1e61f23a949e0000004e363736e71ac1ba470aa92561ce8adbc831a008907c00000054551aa7e35f400000076636e77b892c8bedf0000000e5324c95acab1def59d0b96b2b8ab4f09aeb4315b5c49840d8a6a350747631ae11a30000000419d651d6dacc4b6d5df240bcdba270407a372aa159cd2f05d3cb26b (pickBlockF k 152 0x9bce3e544f1be7bcac6e6225972142a80000009d80a9017a4e3585ac1fee11ea546b220a45aa6c83e022cd50000000f326725f962c80000020978d6e1cd63714131b5aed49b3a6bd43dd703e193b33979c9d998dc7133617805b24f635f1617ce750703e031db01d9158800000149326b0000003ef959c0728dc4fd24c00000050784a27686c41b0a4f3b692ad6e299cbf74fc6aba608034b253309ac61c8e0f86c5f7e3dbf190b5e8532ade000000739122154c4cc41f8dc000000a72d2e00000004168acd9a371 0xe5d3209d65d01934d87e885a955d1c0ac51f232d470068a586b9030914f5f8b73ad0bb5264ad122b3e9cdf2326ade45ad80000000449d5e5f208e40000006ed23f1204900f318ae3612666ecab817f39ccfb1466128c7da31d21887a964ba1ce61c24570dd8220c795f63558a6fea45eaa253f52c09b065a2c6a433471238b82a4f58ab4f8e0cf9251133d2f4f7098c8d7ac60000004758b013c75a98274d2a025630000004b019fcb6cac744fd6e5a15a5c6a19ca3f3ac535e1345f24b200000002056dc01ab64))))) (pickBlockF k 164 (pickBlockF k 158 (pickBlockF k 155 (pickBlockF k 154 0x30b693c000000ab813401ca33d228d0cbafadf1fc08c79c92bb0b690cb504d869a4511981a3b822d5ea13ac632d14f13f53300839cc00000000000002da29ad0a911b6e4c946f5762d1ab432384d000000000000052052f1bfb5c5f62ae40000003586bf4e908d67cc48a389a619d05aa80000015278d455356e6accad1b0c5aa1e02bebc8b70610237405e96a108ac02e957ea8b124aae51a88e64e87ccc5b5c3e2daa8653a55bac636126ea8be3450b64f4bbc8c8000000278eb14f2d59c00000033046f 0x42d0a3222acf717b5718061a980000029dc4fc86346130ceb73e0855549f0e1411c72693ab78bc9160000000b6dc736606b590d44b433e0ae547b4f07c2b7a7bd5913d6af8349d6f0000000000000e478c290815c89a11c35bcdb8a72ce532ea5e00000019b09c9e042a8e2cb709bf8af3fa89166438e156bd655a1637154c8cd7e88c0b1d463768a381300df0cceaf6415a37000000442d5f83a68dc6c35795910a712935f103669125727007b89f8000000313af41ff34774deb100000027638c2af0e72) (pickBlockF k 156 0x2dceb92ae49153b82d5394a653f0ab794731887b46d953e154a8d93850d19fdc638fc21156e00000019b1189b836a93b846c17a23715fe91529d4e064aa6a2494c60000000000000dbb95e5ace3f1e4e5b0000000c51d7e3cc5ad1328db26a66873dc3470000000000000000000d2cc662ca4b240601140000004d492b9b5b391dbcd9e867acc0871525c1c2a2a281f472c8de2ed6731959b1433a98c5092dc06293413f4923d2cd157166e2653025a4c237156d150e4f2485636737f3dac00000028c746710ed6f (pickBlockF k 157 0x3ec52f88c11640000004b885a000000329adf0df82fcc3c27e7dde2987b71f28952bc357d7c9a251a80000021966e0d882718dfda780000006668e20000007d2db53b52dbcebe6cd2add6f000000455f5a11478d8fef57e8e2c200a7f1ba1006f8000000ac31b000000018bd69f202571887e3f0000002ba9adeb22233a010a1adc6990d0669200000061d91a2e2cdc00000012b5b6b20acb79ee68e43644d33d7a37341ab89f0c0945d28acc0456316bc2d00000000000005711243251b722bb1f98b68b14fad69 0x47133bd1a99c80000000000000412bfb5a29128966a295846eaa15b0433c9700000005ead697c3535039896225604a0000004e223180831b85bb8f926ca7d247ab1bd7ed8a0978af3c3271a31da79a68d3e9f38fab154536b913654284d0a608c68739282881383c069897686b0c5e94b09bb3fd6dc9841f0ac6a9826c7f49a900000023d52c812db63a5c5be4e611f846d4be8edb6e2f7dac56e359df46afd048d6604582a50cb5f8d046ae79a45529909fb278158840aecbcad6b22e6b3d4b95a564e4b676d157))) (pickBlockF k 161 (pickBlockF k 159 0xadc5b33b46d9800000000000019e49b52c91c538846e0000008060af4ea4d1d6632d95cf9649ee1a99366da5d53489463c5f90c09d88da53c38e466839b68a6c8b84874d9122b250b3a56f7e46bf411358ce068defe124c36a637c3c014858b69e0000009f4ebf2804d20e4749eb41348479a35b4a69b01286d0aeaa495fbab1bc06d4846d46e9dc152394d382db71c960eaf0a6a36029c9a82bb01508d46a0d2045575c9bf00000000000005414700000001052df2930ace45cc6e0000004ce39dd9d86c4140671 (pickBlockF k 160 0xd262b9db41545e06dd1bfc636495ad05245f1113ae5024b4bad413e48771c255b0cca61b7e715d202c5a9a28594acad183313f637d26099eb444b6c3205d447d1a8000001541af641c56e530122213b1997d84b158a37e5e1422833e5f2aa728b28c672830231a7465a80000000000005acca23ab15a149f4e0fbd81474de298d06972ba96c441c5699a3d32125b17c0192c89dc56777edaac6e28dd130ad600000020ae318d079ec8ac26800000040da372c9119227e6e041c47e00000042009b06796ceca756a 0x4798a94b7a9b0f3408af0f57e3bdd31b1b09b8da4ae20c6d6547e2b83c1558d8964fcd18e7d8b3ab1ad8ed482358d641746ea8162cc07416aa138c6abc36c7b9daa0708d5e51f4a80ec569197a308000001bc604a8ee56f11b4a5aae48dc2808dc0000007fb2b7a0bb5c4fd10ac0000002681348000000c3329f1b3a6c77db3996695faa2c8fcde747e7a4c3e51bd1f891d4b0a0256f053339000000000000000000082473d90571667ee8c92c187c9094be000000000000001db581dc9af4eb41519da280d29a64)) (pickBlockF k 162 0x6aceb7c5a653c15b8aec1b67f341a3e0cc29789facff1af86c03adb71fd75ac65a257398677658ebe10565ad7ee6bef1e56381c12a197a97672b0c8d29a5412393814a1591a668fcee12544b749bb7c914cac64dc4d4b4300000053e71f0a9b8c52a467c78f129aed4d91f9b6d8df2357a9c932b5e4118f7168519237c71f5ac24d51f157aae4bcbb459231b71e031f803b6c0532c6e915d29ad32491b098e2bf2c5578f12bcfe2098000000756b6c8dfcb74bfcd6a0686b00000000bbd2ec980961cf62a8000000 (pickBlockF k 163 0xa1b095b06d9cdc506bcb6d87c000000151f1842d54c8c1435fa1e0aa3e7ed80000000fa727d4813391d8d1b2a3d4d926c87c0000001f695b4772069110b704786b904a6500000001109b6e7e21be135292c000001503c6104963c10595f5a148d069b36e1f46b88cf35acdb04ca9dc563993e2f0000001bd64e1384957721ab1800000237f4ac9c4133a4c12fa8af5bcda72551d4b4b285a310000002ad26c00000007b4cb631691ba94e488c1f1703bddb399a8d0a87eaf7368d683c8739d39cdc1795acf43b67f 0x4809fb718d2c8afae72b58151ea0368cc159c3494bd5ac9577055229b9cd807d28e0109d7071f6b73050d1e55dcfce6a240755a3386ab9c1eb04870f024e1d441a1db4d6448b2dd394c688dfdafc89a490ca68c6a6fb68705d2a078009c36e8dc91fc7c47133d9a591c67af4be0000000000000098d7df2d28a000000465d22b4785121368f87a06774e20a189635e8358ce4d9a470717629cfdc912b4b8e4ea92359d973fc368e026d9afa14907c59ea3088da55e8f3ae04f323f00000035c8584000001364c63)))) (pickBlockF k 169 (pickBlockF k 166 (pickBlockF k 165 0x6b45a2345958e8732bc000000aeb1b49c0d5ae0b649c0000000b362b89c4558a472a8328a709b312bc3fd5bc683ae400000019e4af0000000d7f4f800000000b9b91d70951b67488f83b6277252a4bee945d5629cd57e7e0a2c1aad2c9206798c4595b6eadc5ab1e9019211926942001579c9ad1e6811015b6d6c0436e87249f4d98d3c00000005b3531656b800000010ab2513d7a493621292dd6d7df0d6c4222124622eb1a21a9502234d93fe9440000001dee11c000000a9cb520adab0ca6d9f800000089c451 0x3e809a00000012b08cc4d22460b362dcfaf59d1108f8c0425765e6b8a88d9fcf6c6ad3663572a6eb180000000000006e1253472739b56615e79c691017b5f5c551b8e28d80c9604a990a44a08e313b304d0fb40b4000000867533800000179ace63fc472196a2bb7811627090ac145b7e3a882244260de6d7ae150fd6195acb3089491a05c46a4d4c6f7d1f3806725700b68bf4dfd791b202e800000283c8b22423727810ab1db456e9424cc863343000000464c8d21c36fc000000061a3e09c4159808adf0c7855) (pickBlockF k 167 0xad112b8e235f861c8f95323591355b44c935f99248dc554d69a102b18000002a19f10ab936bae31aad390964772aceced45a9d48aba870d5284c0d8e1ae7f2cadbb20039feb276d83ee570247a372f359fcf734aeb9a24400000054275be8a7ae0de32559ee1afd5ae991d08af90f056266b1362a0c1180000000000004798a11b42db8f314a8c34c5885d134af229f0305af41c704f98923823cc90c1e24b508f24d765739b81edf1f984a80ec24597fabf071c93c69d2d890fa604d1230a06d9fe37f8ae9c4123 (pickBlockF k 168 0x475291d2ed8f81c215662e43e0000001b718c1542b439d55b612c75869a60d8b6db708cd5362db6dc8000000eeca600000002b1918ddd9ce400000088593f36c2d60833aff1b892ba991a880000000000014feb4561b9360000001e1d6d0f593571acd2f3ab09710734d40000004b752d800000000000045b568000000270d5fe4b34884d4a379ebdb79db60d16fdce4b67a5333613100000006f62de0f736c9b9db34ab698e3814c82caa5d884eb1a698dc47f8cf6203e72043ab7c1be92cc4f47e7d5248 0x5c41b43702170101ac6fe656613d0a228861512a4cf52fcd6f108eb50000001e06aceb1412e0000000d744fc000000b8e2507c19219ed856d7a16b0f88e7e9ebdaf9c088d1cd1ad2f5935f5f9d23d18e9b614d4b8c45d6b20ad37d2539c88d84928a035e00000026e9189ab34b520237c00000014609b000000015ec73960d38086b5c400000153d568391da993529863dc4a8c3725446b1b752ef5e2a9c6a55a5c6263c62880000000000013a7a7cad7897244a4a0da1ad6aaa26188e1c05364df108149911537a))) (pickBlockF k 172 (pickBlockF k 170 0x89c836199718c4fd47c7e156ba662b1c9929153882dec5eb4705a8b6560558c8524b947837195ceb700000015722df569d7e20acb3bf105c06af8f8e08b5b82473fae1ed5e7116b87a00451dbeb804935c5438cfa0000006bc8a5800000268924d0e1d6916de3e000000066f0acbc8b7c55c9b789a6d4a2f36dc611b6e1266bed0ccd818288bf0c525c8dfeb19fb39ce9346c00000008751a6a7fc9b0fa06dd07e864a31d30beb49247418c430e57085609a25619c689a46a7d82607e69264c9a511e03acf466474 (pickBlockF k 171 0x67311b403055810e46c0000002625239444d2c4fd6be0000000000003a96d64ac82d716547078fa30d1101f67440f841c27144d93592d2dc07934bce4217c13f6298000000000001116b45915c279fee13d5a3267463c61830739c0b04d8cceae60000004e62b183264a14b508a3584531769280f104904fd4ac0000000e213708555bd5e1af5060a72a41d3956e958d2524fcf7fa485d3ebe917317a476ade28946299522ad692d8e3298a211a82700000044b6d7c73a4a71bf9669e7ab8d2021186354ac11ac51 0x8c7d3209b8d1c8ab6a60000000000002cb39fca8f686347c528c0eb8afce1180000012fbd6032ecb0335a152b1fae00000004502b5b9b35fa8d511841657e125e3848af5ba0da8b220a35a20ceb480000022f3ade2ddd7048d1a5c24e4d1bab690c51e7e53a01bbaad1ada3b490706c6e00000021251f240cae0000000247d2c37c91bdf19ac5130d63582634d0ec5b98bd8af41596c4911b62100dba6848b70c156e382017a1235e6ab627800000017c5ac4254548000000829a6e5ac9a3c0304fa136ae341245f)) (pickBlockF k 173 0x63dab7c08c1900000014dc35a3dc6b4ca2cd2142b8f90f034341413f524558d2882d86c6038640636099c9145956a20fe570a604af3f4519065a2bf463a3708d637899edb082c0a820024449debf296296c000000ebbc8c80622dcf70498e0825e00000024b6379432d788a0cee267a6c08dab5b21b1451272d8000000000000390758decdae0589d633bddad8000000e4728c373d6e2de8aaac971b8b4cafd44e948884db30c0659046b2f900c34f08e22bafdd16cc956ad4ea0650b26b03e8e5b200a48a8f4461 (pickBlockF k 174 0x40db39d2615be9496f89e685400000025f895c1296812e6b5835d2b3c4d6d2231eafa166c53162c9b91ce49224f8c623683f69f63e4ba28fc6f62dcede1640000005286d2585b47e1b0c6e54d2340db95d81d8692a83c7c0000000000000000000a9ca4f2475ac1c5716a1dd6e0152d6b34b51c255e97a3abaf85185700000000000001ffa4892ad95faa25b953649c63528c000000013f633af9e8dc26e2fcc5cb70ad351b329c9b8c336de66c27018fab7800000048b8c5024b473dceb1ad061510928e00cea58 0xd046e22269565ed91922815bc0000000000008dfeb7aae49ad21f0d900c1361d1231805c5080000007ecb7aa1a33981499fcaa627f36b57a0a501a10564ad2240be20a05a43863053b84a016dac6a6646c6c873fc53a9c0f348da0000006f9133458adf082c8aeb2cb4800000000000004078fcfbbc63162e2f800000164e2b6b63a60825c9d29bf5fd3f6afc62156255c89dba7cd4400000122e350))))))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 11186 3270 shifts tags
def states := dagTraceF m stock 11 forest
def reference := checkedAddress 11186 states address
def choice (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => (pickBlockF k 87 (pickBlockF k 43 (pickBlockF k 21 (pickBlockF k 10 (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x15068007216448841e070000184020c00034a92430900c1 0x180030784c00701000d0ac025040ea0e0002e8681e40010) (pickBlockF k 3 0x2b3010a4703844904018060860814322b0cb008243242080 (pickBlockF k 4 0x740200102090000c5e6800001021808408902114158ec85 0x6042002070000191490c00190450170c96042ce6ba6c9))) (pickBlockF k 7 (pickBlockF k 6 0x6cb6004084002080422100c1209ed801a3d9080201080040 0x400a8024005710c20326b02040240c0003a000b020009133) (pickBlockF k 8 0x100004000002e03a21a00860205a201420688028240c08 (pickBlockF k 9 0x1010012490001683a0a40a09c4300107880d0a6018283004 0x2000001aa1c408044001428000005c7a8000204c01444002)))) (pickBlockF k 15 (pickBlockF k 12 (pickBlockF k 11 0x501c0920000300800545b0192c0b870082990c05c8000000 0x208050000681040000a594032c0440c290090480ac16a250) (pickBlockF k 13 0x30014402802c102000900e20108d000098004048020008 (pickBlockF k 14 0x12fa2e401490001c8090232000cc008001802a4082c0802 0x28447311581010088000a7e0082c10890ca2000cb20a040))) (pickBlockF k 18 (pickBlockF k 16 0xc40050210058a280d32c6003008000640e40000011800801 (pickBlockF k 17 0x10c118f00168d440e2808a001201039e010000010500c0 0x2400010402c008010846842200023004042b38181326b000)) (pickBlockF k 19 0x6011800814200542320840a0160205901504200d9800408 (pickBlockF k 20 0xc00a001a2801800d00865c0010800d92060292c3242e06 0x4808743038b00901a00002322b4312100494808b3001601))))) (pickBlockF k 32 (pickBlockF k 26 (pickBlockF k 23 (pickBlockF k 22 0x2c00080003201057c41402102c703003a0cae05003041049 0x16f80801210bd000000200800077901000923c039248) (pickBlockF k 24 0x4000042800000204920ba488110020591b90038004c04b0 (pickBlockF k 25 0x808088000c0048c1848fc71ce802004017a008a330e0 0x1c4b40200304106c05000620004300900aa2900300fb17))) (pickBlockF k 29 (pickBlockF k 27 0x60b0483004c918360164580800b1020080004210ab001240 (pickBlockF k 28 0xc8b04010000d8050086402087414504038886c500c200009 0x480610412c002024100019fc001384ce402200110000042)) (pickBlockF k 30 0x60320024b1804000800180007000c140020741a009800070 (pickBlockF k 31 0x207018000600140007200102390271020202390048c02010 0xc0003b441203a12010ac9011244000093010000050200000)))) (pickBlockF k 37 (pickBlockF k 34 (pickBlockF k 33 0x3010042010810596014b00000020c8200a5101b4200c71c1 0x10610201010280240438028208a4008010b1bf819a0a400) (pickBlockF k 35 0x230a1f0090c802a6412f00006ce00008160000a10708c003 (pickBlockF k 36 0x41040003e79200209000003000608e402800c7902071248 0x6291ca0080008204f01c001020007a3032000001c32f3204))) (pickBlockF k 40 (pickBlockF k 38 0x2000582ebd1204ed442110030802477800006c0008049 (pickBlockF k 39 0x240d4d6c601823a098008880e096f1000012140000040027 0xe00009e20f002352000280088b0c008000404181c0014601)) (pickBlockF k 41 0x20c0100d6c00b8b18228081148a804412400425c0008004 (pickBlockF k 42 0x50020914b408600c011490c342301b008e0e4012012c3021 0x10029028088210000506188e080800480002002400d0)))))) (pickBlockF k 65 (pickBlockF k 54 (pickBlockF k 48 (pickBlockF k 45 (pickBlockF k 44 0x18c00832004846310130100406001f00883c7a030c9080 0x200a006307c0038a402002006010066c000100480800ac40) (pickBlockF k 46 0xe880400000800802c0004001c010102480c180a1c414c000 (pickBlockF k 47 0x2405102b9a01000230a30800e498001c2540020042000010 0x4060324e04660998b000059c0126940904404310018f07a))) (pickBlockF k 51 (pickBlockF k 49 0x46000283c0f0804b035803b00870003d011000060000201 (pickBlockF k 50 0x2044032400200c000481b60014000ba13056747200040b42 0x5c11c90910002181010b0198c41000440608a1000120a038)) (pickBlockF k 52 0x6290032006031c121da01000fc0525012cd841081505343d (pickBlockF k 53 0x84b9405006640c0008960a4208da00100310500b009600 0x227038700240780441040001002e0055ea03040008b58000)))) (pickBlockF k 59 (pickBlockF k 56 (pickBlockF k 55 0x600201040430a4128a04d001400e401c160a208a0000f211 0x800011040600748001468c08808a40268808003601a0106c) (pickBlockF k 57 0xc0904308000024022038000c208050002042431039000e01 (pickBlockF k 58 0x41003008071015140e042c60120010203400581c0c00008 0x80261059040169e680000bc542e0000216e800b00204000c))) (pickBlockF k 62 (pickBlockF k 60 0x391800004001d01c02c80ed189021003a07000004893189 (pickBlockF k 61 0x230011001341e010792824092000401c51cb000000048801 0x307215244104b04ac00258040800002000c18640249006)) (pickBlockF k 63 0xd8c282002004080018022006050c0643c00000001008000 (pickBlockF k 64 0x5080481500072601c300800b008600040c8a4410002d9009 0x700045c0015500018048900a05b1000c268065001a001a08))))) (pickBlockF k 76 (pickBlockF k 70 (pickBlockF k 67 (pickBlockF k 66 0x760020a20fa01008025309801191649e0a0080421c0 0x80680000040087c80c900004800064008b230441040011) (pickBlockF k 68 0x2130502302003000a8e18d090010500483c5020008804000 (pickBlockF k 69 0xe0f40003b00800a0002802020000301e8808040edba08233 0x4000c20738acc11d08431282890192128214c0204044087))) (pickBlockF k 73 (pickBlockF k 71 0x3440688000000148005408062019343219880000340008 (pickBlockF k 72 0x4d400200fc560008004b60a01a24918238a0015cb0c1219 0x1983040000c8008000002a40000bc1301008e41005008220)) (pickBlockF k 74 0x241e412800080d23c3a01078a03216c0860420204620b001 (pickBlockF k 75 0x55c406182c10012002c2440011007c4083a2381c86c1e00 0x40108500008db8030634600007010280208000180303000)))) (pickBlockF k 81 (pickBlockF k 78 (pickBlockF k 77 0x560af20040012020400c020000204e401140740a48180249 0xe4000000804200010214000208020100004220864c201c7a) (pickBlockF k 79 0x410d02b80000ca24640506900860000000308204018a008 (pickBlockF k 80 0x240089998c0e0000c00000012080354400c0000028040003 0x239f46209a400007242700012132290002420081408080d0))) (pickBlockF k 84 (pickBlockF k 82 0x410e01081000842000080001098048089240c013d81d04f0 (pickBlockF k 83 0xa6a0c10250884425ca4000cd0416001e5000140200000a29 0x2430814c0830058040e461888182c17802811c801800b0ed)) (pickBlockF k 85 0xe918a6c0008800048918000208c1818d385210048183480 (pickBlockF k 86 0x6b8c002408030105902830182008201c2240049343645401 0x20880b20d000000050068200101000039201181000040018))))))) (pickBlockF k 131 (pickBlockF k 109 (pickBlockF k 98 (pickBlockF k 92 (pickBlockF k 89 (pickBlockF k 88 0x4a002040231003412601638003400601a41240600431 0x200040402050404019418f0307823a00120043014010e203) (pickBlockF k 90 0x20920000000001100902f0871381812fa000c80280400005 (pickBlockF k 91 0x1480400410c880000099020800a402e080400c00490c108b 0xa417406591c101304400004a00104820800801002060aa01))) (pickBlockF k 95 (pickBlockF k 93 0x20400190a02c80050c00000002006016092220091e010f (pickBlockF k 94 0xc0100000347059005c380530c1000781010244400000103 0x206207009301250018048041080008d4700115b130881000)) (pickBlockF k 96 0x648058c4000000014704580886014aa00008010001a0f405 (pickBlockF k 97 0xe20405a00a200006091e83009f004008400921020008c261 0xf500010082003ef0080503209c124d0291922c0240008a69)))) (pickBlockF k 103 (pickBlockF k 100 (pickBlockF k 99 0x1c164b150060000a005420102006280202102910e6d00088 0x1000400c3c544006090800480011802bc0012060a0000800) (pickBlockF k 101 0x2082002017e91bb0000401e00066013c001e0c0008148000 (pickBlockF k 102 0x20000000806a0100016038396680181090000058e8606081 0x118059dc0705c22d0082060000488cd10140000a0083c8))) (pickBlockF k 106 (pickBlockF k 104 0x801200000040210307203408240801040610240640080042 (pickBlockF k 105 0x418248041841018591a0cbb000001000101e030039d03200 0xa08041000240e8c010098670118c4b008a002c8002c01091)) (pickBlockF k 107 0x4c01088082680800086002230822c30000e3203b017c5078 (pickBlockF k 108 0x1f008c00288040ab9a490092020080061000405e802f 0x400c048007040188643350a0012900101884800038a0f8))))) (pickBlockF k 120 (pickBlockF k 114 (pickBlockF k 111 (pickBlockF k 110 0x218ac0c0014880ba41605c1083000024b010418000 0x2000002061004400067f77c52048002403910000001a09e1) (pickBlockF k 112 0x2f400e1616da020080382c60061f00296c010040364b408 (pickBlockF k 113 0x421fb0002c1209400710008408080da021311803000b840 0x241408eeb9c01492000c0243a18008c44040fc040c0224c0))) (pickBlockF k 117 (pickBlockF k 115 0xbc0344007010e40200202e231c4440000050405008001008 (pickBlockF k 116 0x86f210c080100f109201c47170ac00c0262278240048148 0x8c0023600030f0000432012290474824000a0039008028)) (pickBlockF k 118 0xe00188403a18010a41280008d68008244000a2fa00200180 (pickBlockF k 119 0x6a9401008023038002240bf10807f36c8180040032e01a43 0x848010000021001e180020c2060018003408018440e38315)))) (pickBlockF k 125 (pickBlockF k 122 (pickBlockF k 121 0x3224004d1218c0298380e004010a8680668248042658611 0x8c10000a808070024500242003acc2e4e000240208201e0a) (pickBlockF k 123 0x60184028a001488028100009080440000209cc00070d1040 (pickBlockF k 124 0x11e033cf094e003c04072c8011241409080250200242002 0x40405408c0880521b00204840800200f003218c0200120e))) (pickBlockF k 128 (pickBlockF k 126 0x8036b05804014b00001000940102a20504302b0900811d8 (pickBlockF k 127 0x400021001000011400a2e1d0040402c00617260041008400 0xc0100824064907b0010f0009200441200a01052ec1140100)) (pickBlockF k 129 0x810000187018021e0014008a276046649e17243a90600003 (pickBlockF k 130 0x24002028110840138a254002008ca90410086c40230db0c8 0x202206033143020080201600600048200253000201040040)))))) (pickBlockF k 153 (pickBlockF k 142 (pickBlockF k 136 (pickBlockF k 133 (pickBlockF k 132 0x82100401c00001682000590c860040c00e260600008f41 0x4610300004800000418120708034ba010142d41020a9200) (pickBlockF k 134 0x202200a08820200220205000280400681000004140e1301a (pickBlockF k 135 0x8095c0200040006c01c042380010183080010502802c0288 0x18504000208808e6062002c088005220a8e602be2d130a40))) (pickBlockF k 139 (pickBlockF k 137 0x8000024028160500b00064d8200402091d8001e52001040 (pickBlockF k 138 0x41610041004dc72521829c06080e008c01041e23e048e00 0x200f10080618001044406600205000001006a0018040e007)) (pickBlockF k 140 0x90f0380001c0008000011801c0060a0006000090018 (pickBlockF k 141 0x2f3c0019000600000200a0003a0020081c0121048015a1a 0x8f90010081c000501878804106800b801019400102e00980)))) (pickBlockF k 147 (pickBlockF k 144 (pickBlockF k 143 0x3017040010000383000201002830a000001812800d6200 0xb9000e01041c1b02810004100004902020000800001825e) (pickBlockF k 145 0x22901e0c1a0f008000000100200001000a38100000005080 (pickBlockF k 146 0x310003210426e400c50b80077c9501cc0410047000001c04 0x2040100038002469800000000085120040a2b824214960c))) (pickBlockF k 150 (pickBlockF k 148 0x88401940363a0e40010006400481420c0408448028080081 (pickBlockF k 149 0x2c10000cb2800040530690900504096080d0020068000081 0x2100380382c00294888c0003400021049143006003012608)) (pickBlockF k 151 0xa0014432440400005c05000400408009072483c3000622 (pickBlockF k 152 0x18002235d040205c082582002800410c21886da648000000 0x43020061ab500000295400050400057001802c1105088218))))) (pickBlockF k 164 (pickBlockF k 158 (pickBlockF k 155 (pickBlockF k 154 0x40001a485410000402802d0200220a49200200441200680 0x4663000828180228000104a018011000618042201a02001) (pickBlockF k 156 0x608841048150408600040ac2003003008241d983f8a46000 (pickBlockF k 157 0x5180e04800610ab0038400010000678202049240000799 0xc079860000800a00008b0001801c20044c180300534f811))) (pickBlockF k 161 (pickBlockF k 159 0x10004008040067e0c0053338c802c109137084c002062040 (pickBlockF k 160 0x4100c24c331358800d00420b10060d005290e80018095073 0x20bc03205a08f41d4940c680800e030c8043200e0800100c)) (pickBlockF k 162 0x2520096c70010d190224804020100421a449001203008ac0 (pickBlockF k 163 0x6111800810120070000000c04e800b008703008417001c78 0x2101000102010041c0670c011c808004100804061b205000)))) (pickBlockF k 169 (pickBlockF k 166 (pickBlockF k 165 0xc8062055ad002002b1038001858a58080018081a83000000 0x624008028a05a48e02000c0846d408030000030727040341) (pickBlockF k 167 0xad8042200e0024820104e001444340208041248148080090 (pickBlockF k 168 0xdd600009d40000213002010060001072208c0cc20ec1068 0x242ac78000018d0380060012008001dc0001010200081209))) (pickBlockF k 172 (pickBlockF k 170 0x1202008a08015151048600c2943324060841a0c3004203 (pickBlockF k 171 0x300a20005239eb0800141a18ec9220209040280800080141 0x480040d45728e0b0056010c0008040050c08005200000402)) (pickBlockF k 173 0xc124c01903800845e640038c3801014082029000b221084 (pickBlockF k 174 0x1020020002000281cd68600201a03000900000320080228c 0x193c0608041e082052e894806901101909f5c2))))))))) i
def preferred (i : Nat) : Nat := getDN [0, 1, 2, 3, 5, 12, 7, 8] (choice i)
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 11 = true := by decide +kernel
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
theorem block159 : treeBlockF 11130 11186 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 11186 → node i = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (joinChecks (certBlock block3) (certBlock block4)))) (joinChecks (joinChecks (certBlock block5) (certBlock block6)) (joinChecks (certBlock block7) (joinChecks (certBlock block8) (certBlock block9))))) (joinChecks (joinChecks (joinChecks (certBlock block10) (certBlock block11)) (joinChecks (certBlock block12) (joinChecks (certBlock block13) (certBlock block14)))) (joinChecks (joinChecks (certBlock block15) (certBlock block16)) (joinChecks (certBlock block17) (joinChecks (certBlock block18) (certBlock block19)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block20) (certBlock block21)) (joinChecks (certBlock block22) (joinChecks (certBlock block23) (certBlock block24)))) (joinChecks (joinChecks (certBlock block25) (certBlock block26)) (joinChecks (certBlock block27) (joinChecks (certBlock block28) (certBlock block29))))) (joinChecks (joinChecks (joinChecks (certBlock block30) (certBlock block31)) (joinChecks (certBlock block32) (joinChecks (certBlock block33) (certBlock block34)))) (joinChecks (joinChecks (certBlock block35) (certBlock block36)) (joinChecks (certBlock block37) (joinChecks (certBlock block38) (certBlock block39))))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block40) (certBlock block41)) (joinChecks (certBlock block42) (joinChecks (certBlock block43) (certBlock block44)))) (joinChecks (joinChecks (certBlock block45) (certBlock block46)) (joinChecks (certBlock block47) (joinChecks (certBlock block48) (certBlock block49))))) (joinChecks (joinChecks (joinChecks (certBlock block50) (certBlock block51)) (joinChecks (certBlock block52) (joinChecks (certBlock block53) (certBlock block54)))) (joinChecks (joinChecks (certBlock block55) (certBlock block56)) (joinChecks (certBlock block57) (joinChecks (certBlock block58) (certBlock block59)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block60) (certBlock block61)) (joinChecks (certBlock block62) (joinChecks (certBlock block63) (certBlock block64)))) (joinChecks (joinChecks (certBlock block65) (certBlock block66)) (joinChecks (certBlock block67) (joinChecks (certBlock block68) (certBlock block69))))) (joinChecks (joinChecks (joinChecks (certBlock block70) (certBlock block71)) (joinChecks (certBlock block72) (joinChecks (certBlock block73) (certBlock block74)))) (joinChecks (joinChecks (certBlock block75) (certBlock block76)) (joinChecks (certBlock block77) (joinChecks (certBlock block78) (certBlock block79)))))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block80) (certBlock block81)) (joinChecks (certBlock block82) (joinChecks (certBlock block83) (certBlock block84)))) (joinChecks (joinChecks (certBlock block85) (certBlock block86)) (joinChecks (certBlock block87) (joinChecks (certBlock block88) (certBlock block89))))) (joinChecks (joinChecks (joinChecks (certBlock block90) (certBlock block91)) (joinChecks (certBlock block92) (joinChecks (certBlock block93) (certBlock block94)))) (joinChecks (joinChecks (certBlock block95) (certBlock block96)) (joinChecks (certBlock block97) (joinChecks (certBlock block98) (certBlock block99)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block100) (certBlock block101)) (joinChecks (certBlock block102) (joinChecks (certBlock block103) (certBlock block104)))) (joinChecks (joinChecks (certBlock block105) (certBlock block106)) (joinChecks (certBlock block107) (joinChecks (certBlock block108) (certBlock block109))))) (joinChecks (joinChecks (joinChecks (certBlock block110) (certBlock block111)) (joinChecks (certBlock block112) (joinChecks (certBlock block113) (certBlock block114)))) (joinChecks (joinChecks (certBlock block115) (certBlock block116)) (joinChecks (certBlock block117) (joinChecks (certBlock block118) (certBlock block119))))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block120) (certBlock block121)) (joinChecks (certBlock block122) (joinChecks (certBlock block123) (certBlock block124)))) (joinChecks (joinChecks (certBlock block125) (certBlock block126)) (joinChecks (certBlock block127) (joinChecks (certBlock block128) (certBlock block129))))) (joinChecks (joinChecks (joinChecks (certBlock block130) (certBlock block131)) (joinChecks (certBlock block132) (joinChecks (certBlock block133) (certBlock block134)))) (joinChecks (joinChecks (certBlock block135) (certBlock block136)) (joinChecks (certBlock block137) (joinChecks (certBlock block138) (certBlock block139)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block140) (certBlock block141)) (joinChecks (certBlock block142) (joinChecks (certBlock block143) (certBlock block144)))) (joinChecks (joinChecks (certBlock block145) (certBlock block146)) (joinChecks (certBlock block147) (joinChecks (certBlock block148) (certBlock block149))))) (joinChecks (joinChecks (joinChecks (certBlock block150) (certBlock block151)) (joinChecks (certBlock block152) (joinChecks (certBlock block153) (certBlock block154)))) (joinChecks (joinChecks (certBlock block155) (certBlock block156)) (joinChecks (certBlock block157) (joinChecks (certBlock block158) (certBlock block159)))))))))
theorem lower : LowerBin m stock g 12 :=
  lowerFromAddresses (forest := forest) (fuel := 11) (count := 11186) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Root

def witnessGates : List Gate := [⟨.or, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩]

theorem signedLower : LowerBin fullMask rootStock (canon fullMask (4276808424 * 2 ^ 32 + 4270377096)) 12 := by exact Root.lower

theorem witnessSize : witnessGates.length = 13 := rfl

theorem witnessMonotone : Monotone2 ⟨witnessGates, 18⟩ := by
  intro g hg
  simp only [witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨witnessGates, 18⟩ (List.ofFn x) =
    Nat.testBit (4276808424 * 2 ^ 32 + 4270377096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end PEqualNP.Outside.L_meta_43368

theorem PEqualNP.Outside.L_meta_43368 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808424 * 2 ^ 32 + 4270377096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808424 * 2 ^ 32 + 4270377096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_43368.table2_from_lowerBin
    (4276808424 * 2 ^ 32 + 4270377096) 13
    PEqualNP.Outside.L_meta_43368.signedLower
    PEqualNP.Outside.L_meta_43368.witnessGates 18
    PEqualNP.Outside.L_meta_43368.witnessSize
    PEqualNP.Outside.L_meta_43368.witnessMonotone
    PEqualNP.Outside.L_meta_43368.witnessEval
