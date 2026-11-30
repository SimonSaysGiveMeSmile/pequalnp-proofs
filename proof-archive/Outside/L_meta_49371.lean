import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_49371

-- The monotone circuit adapts willakone’s L-meta-48298, PR 53746.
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


def tableWord : Nat := 0xfee8e8a8ea88c880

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

def m : Nat := 0xcccc
def g : Nat := 0x44c
def stock : List Nat := [0x4444, 0xc0c, 0xcc]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x6e) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x7) i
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
def records : List (Nat × Nat) := [(0xcccc, 0x3ce0002ca0001c60000c2000), (0xa0a0a0a, 0x6d90004d10002c90000c1000), (0x28282828, 0x6dd0004d50002cd0000c5000), (0x3030c0c0, 0x3ce00075c0001c6000554000), (0x44448888, 0x3de0002da0001d60000d2000), (0x5a5a0000, 0x6de00065c0004d6000454000), (0xa00aa00a, 0x7dd0004d10003cd0000c1000), (0xa0a00a0a, 0x7dd0002c90005d50000c1000), (0xa0a05050, 0x7ce00074c0005c6000544000), (0xc0c00c0c, 0x7de0002ca0005d60000c2000), (0xc3c30000, 0x7de0006580005d6000450000), (0xcc0000cc, 0x7de0006da0001c60000c2000), (0xf00000f0, 0x7de00075c0001c6000144000), (0xf0000f00, 0x7de00075c0002ca000248000), (0xf0f00000, 0x7de00075c0005d6000554000), (0xff0000000, 0x8210008a300071d00079f000), (0x330000cc00, 0x3ce0009640002ca000860000), (0x33cc000000, 0x7de0009640006da000860000), (0x5a5a000000, 0x9210009a300071900079b000), (0x6666000000, 0x8a10009a500069900079d000), (0xaa000000aa, 0x9e50008e10001c50000c1000), (0xaa00005500, 0x9ce00094c0008ca000848000), (0xaa55000000, 0x9de00095c0008da000858000), (0xc3c3000000, 0x8210009a700061900079f000), (0x228800002288, 0x9ed0008e90001cd0000c9000), (0x33000000cc00, 0x3ce000b6c0002ca000a68000), (0x3300cc000000, 0x7de000b6c0006da000a68000), (0x444400008888, 0x3ee0002ea0001e60000e2000), (0x5050a0a00000, 0x7ee00076c0005e6000564000), (0x55aa00000000, 0x9ee00096c0008ea000868000), (0x606006060000, 0xb6e00065a000966000452000), (0x882244110000, 0xbde000954000ada000850000), (0xa00a0000a00a, 0xbed0008e10003cd0000c1000), (0xaa00000000aa, 0xbed000ae90001c50000c1000), (0xaa0000005500, 0xbce000b4c000aca000a48000), (0xaa0055000000, 0xbde000b5c000ada000a58000), (0xc0c000000c0c, 0xbee0002ca0009e60000c2000), (0xc0c003030000, 0xbee0006580009e6000450000), (0xcc00000000cc, 0xbee000aea0001c60000c2000), (0xcc3300000000, 0xbee000964000aea000860000), (0xf000000000f0, 0xbee000b6c0001c6000144000), (0xff0000000000, 0xbee000b6c000aea000a68000), (0x3000c3000c000, 0xc310008a300071d00038f000), (0x300300c00c000, 0xc3100069b00092500038f000), (0x300c00300c000, 0xc310009a700061900038f000), (0xa0005a0005000, 0x8310008b300031d00039f000), (0xa00500a005000, 0x9310009b300031900039b000), (0xa00a005005000, 0x6310006b30003250003a7000), (0xf0000f0000000, 0xc31000cb300071d00079f000), (0x11002244008800, 0x3de0009740002da000870000), (0x22004422004400, 0x8b10009b500029900039d000), (0x22008811004400, 0x9ce000d5c0008ca000c58000), (0x3300000000cc00, 0x3ce000d740002ca000c70000), (0x330000cc000000, 0x7de000d740006da000c70000), (0x42004242004200, 0x799000db10003890009a1000), (0x44004400880088, 0x5f60004f20001e60000e2000), (0x48004800480048, 0xcf60008e60004d60000c6000), (0x500050a000a000, 0x7f60007740003e6000364000), (0x5000a0005000a0, 0x9f60009740001d6000154000), (0x5500aa00000000, 0x9f60009740008f2000870000), (0x60006006000600, 0xd7600065a00096600024a000), (0x88002244001100, 0xdde00094c000cda000848000), (0xa0000a00a0000a, 0xdf50008e10005d50000c1000), (0xaa0000000000aa, 0xdf5000cf10001c50000c1000), (0xaa000055000000, 0xdde000d5c000cda000c58000), (0xc0000c00c0000c, 0xdf60008e20005d60000c2000), (0xc000c0000c000c, 0xdf60004d20009e60000c2000), (0xc000c003000300, 0xdf60006580009e6000248000), (0xc000c030003000, 0xdf600075c0009e600034c000), (0xc0300000c03000, 0xdf6000b6c0005d600034c000), (0xcc0000000000cc, 0xdf6000cf20001c60000c2000), (0xcc003300000000, 0xdf6000964000cf2000860000), (0xcc330000000000, 0xdf6000b6c000cf2000a68000), (0xf00000000000f0, 0xdf6000d740001c6000144000), (0xf0000000000f00, 0xdf6000d740002ca000248000), (0xf0000000f00000, 0xdf6000d740005d6000554000), (0xf0000f00000000, 0xdf6000d740008e2000860000), (0xff000000000000, 0xdf6000d74000cf2000c70000), (0x101404002028080, 0x3ee0006780001e6000470000), (0x140014002800280, 0x5f60006780001e6000268000), (0x202020208080808, 0x6f90004f10002e90000e1000), (0x3c003c000000000, 0xdf6000e780009e6000a68000), (0x404040408080808, 0x6fa0004f20002ea0000e2000), (0x408040804080408, 0xcfa0008ea0004da0000ca000), (0x50005000a000a00, 0x6fa0006780002ea000268000), (0x50500000a0a0000, 0x6fa0006780004f2000470000), (0x600006006000060, 0xe7a00096600065a000146000), (0xa000a00000a000a, 0xef90004d1000ae90000c1000), (0xa0a000000000a0a, 0xef9000cf10002c90000c1000), (0xc00000c0c00000c, 0xefa0008e20006da0000c2000), (0xc000c00000c000c, 0xefa0004d2000aea0000c2000), (0xc000c0030003000, 0xefa00075c000aea00034c000), (0xc0c000000000c0c, 0xefa000cf20002ca0000c2000), (0xf00000000000f00, 0xefa000e780002ca000248000), (0xf000f0000000000, 0xefa000e78000aea000a68000), (0xf0f000000000000, 0xefa000e78000cf2000c70000), (0x1008100810081008, 0xcfc0008ec0004dc0000cc000), (0x1010080810100808, 0xafc0008f40002dc0000d4000), (0x1010101008080808, 0x6fc0004f40002ec0000e4000), (0x1100004422000088, 0x77c0001e60006780000e2000), (0x1100008811000088, 0x9fc0008f80001dc0000d8000), (0x1100110000880088, 0x5fc0004f80001ec0000e8000), (0x1111000000008888, 0x3fc0002f80001f40000f0000), (0x2020404002020404, 0xf6e00064a000d66000442000), (0x2040204020402040, 0xf76000b66000756000346000), (0x2200002244000044, 0xf5e000e5a000946000842000), (0x2222000044440000, 0xf5e000e5a000d56000c52000), (0x2222444400000000, 0xf6e000e6a000d66000c62000), (0x2244224400000000, 0xf76000e72000b66000a62000), (0x2400002424000024, 0xf7a00096200075a000142000), (0x2400240024002400, 0xf7a000b6a00075a00034a000), (0x2424000024240000, 0xf7a000d7200075a000552000), (0x3000003030000030, 0xf7c00096400075c000144000), (0x3000300030003000, 0xf7c000b6c00075c00034c000), (0x3030000003030000, 0xf7c000658000d74000450000), (0x3030000030300000, 0xf7c000d7400075c000554000), (0x3300330000000000, 0xf7c000e78000b6c000a68000), (0x3333000000000000, 0xf7c000e78000d74000c70000), (0x4040404002020202, 0xf99000d91000b89000981000), (0x4040404020202020, 0xf9d000d95000b8d000985000), (0x4242424200000000, 0xfb9000db1000ba90009a1000), (0x4400002244000022, 0xfa5000ea1000785000681000), (0x4400220044002200, 0xfad000ea900078d000689000), (0x4422000044220000, 0xfb5000eb1000795000691000), (0x4444000000004444, 0xfba000db200038a000182000), (0x4444000044440000, 0xfba000db200079a000592000), (0x4444444400000000, 0xfba000db2000baa0009a2000), (0x5050000000005050, 0xfbc000db400038c000184000), (0x5050000050500000, 0xfbc000db400079c000594000), (0x5050505000000000, 0xfbc000db4000bac0009a4000), (0x5500000000005500, 0xfbc000eb800038c000288000), (0x5500000055000000, 0xfbc000eb800079c000698000), (0x5500550000000000, 0xfbc000eb8000bac000aa8000), (0x5555000000000000, 0xfbc000eb8000db4000cb0000), (0x9000000990000009, 0x41041041041041041041041041041041041041041041041041041041041041041041041ffc0418e00417dc0410c0041), (0x9000900000090009, 0x41041041041041041041041041041041041041041041041041041041041041041041041ffc0414d0041bec0410c0041), (0x9090000000000909, 0x41041041041041041041041041041041041041041041041041041041041041041041041ffc0412c8041df40410c0041), (0x9900000000000099, 0x41041041041041041041041041041041041041041041041041041041041041041041041ffc041ef80411c40410c0041)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape1.lower (by decide +kernel)
end Shape1Images

namespace Shape2

def m : Nat := 0x6066060
def g : Nat := 0x2004000
def stock : List Nat := [0x2022020, 0x6060, 0x60060]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x6) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x8a640067a035457f0000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 12 6 (fun k => 0x62492d00081a925f2c007816000000) i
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

end Shape2

namespace Shape2Images
def records : List (Nat × Nat) := [(0x6066060, 0x1a64000000001244000e340000000006140000000), (0x6600006600, 0x2694000000002284000e34000000000a240000000), (0x33003300000, 0x29940000000028900019540000000018500000000), (0xaa00aa00000, 0x25a40000000027ac00156400000000176c0000000), (0x3003003003000, 0x31940000000030900019340000000018300000000), (0xa00a00a00a000, 0x25c40000000027cc000d64000000000f6c0000000), (0x60006060006000, 0x25980000000035d8000d38000000001d780000000), (0x600600006006000, 0x19680000000039e8000d38000000002db80000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape2.lower (by decide +kernel)
end Shape2Images

namespace Shape3

def m : Nat := 0xf00f000
def g : Nat := 0x5003000
def stock : List Nat := [0x5005000, 0x3003000, 0xf000]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x3e000000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x7000) i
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

end Shape3

namespace Shape3Images
def records : List (Nat × Nat) := [(0xf00f000, 0x6da6580000000000003ce34c000000000000000000), (0x66006600, 0x79a38a000000000000759349000000000000000000), (0xf00000f000, 0x9e69640000000000003ce34c000000000000000000), (0x222222220000, 0xb69961000000000000759551000000000000000000), (0x606000006060, 0xba6386000000000000b65345000000000000000000), (0x22002222002200, 0xd71961000000000000759349000000000000000000)]
def data := transportedBounds tableWord 3 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape3.lower (by decide +kernel)
end Shape3Images

namespace Shape4

def m : Nat := 0x6006006006000
def g : Nat := 0x2002004000
def stock : List Nat := [0x2002002002000, 0x6000006000, 0x6006000]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0xe55f36025) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xe007d006a0018d200d44e9fa8b21487fe8dd78b2e154e00fd0070f062ec007b) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x4270000042f00005d2400005230523800000413042b052b04173420041f0523383c383005274634041b052f04230000813c00000d2071208130293400000007) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 32 9 shifts tags
def states := dagTraceF m stock 4 forest
def reference := checkedAddress 32 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 32 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 32 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 5 :=
  lowerFromAddresses (forest := forest) (fuel := 4) (count := 32) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape4

namespace Shape4Images
def records : List (Nat × Nat) := [(0x6006006006000, 0x32c4000000000000002694000000000000001a64000000000000000e340000000000000000000)]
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

def m : Nat := 0xffff
def g : Nat := 0x377f
def stock : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def cuts : List ReplayBound := [priceEntry tableWord 0xcccc 4]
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

end Shape5

namespace Shape5Images
def records : List (Nat × Nat) := [(0xffff, 0x4104104104104104104104104104104104104104104104104104104104104104104104103ce34c2ca2481c61440c2040), (0xf0f0f0f, 0x1041041041041041041041041041041041041041041041041041041041041041041041046d96984d14902c92880c1080), (0x3c3c3c3c, 0x6dd69c4d54942cd28c0c5084), (0x5555aaaa, 0x3de35c2da2581d61540d2050), (0xff000000ff, 0x2082082082082082082082082082082082082082082082082082082082082082082082089e59a48e18a01c51840c1080), (0x33cc000033cc, 0x9ed9ac8e98a81cd18c0c9088), (0x55550000aaaa, 0x3ee36c2ea2681e61640e2060), (0x3300cc003300cc, 0x9f59b48f18b01d51940d1090), (0x55005500aa00aa, 0x5f65744f24701e61640e2060), (0x5a005a005a005a, 0xcf6c748e68644d64540c6044), (0x30303030c0c0c0c, 0x6f96b84f14b02e92a80e10a0), (0x5050a0a05050a0a, 0xafaa788f28702da2580d2050), (0x50a050a050a050a, 0xcfac788ea8684da4580ca048), (0x2222222288888888, 0x843947a4bb4fc53d57e5bf5f), (0x2222888822228888, 0x44364b54774fc63e6bd67f6f), (0x2288228822882288, 0x243653347757a63e73b67f77), (0x2828282828282828, 0x14396334bb6b553d7375bf7b), (0x3333000000003333, 0x82082082082082082082082082082082082082082082082082082082082082082082082f7c34ce78248d74144c70040), (0x4488448844884488, 0x283387693797aa3ba7eb3fb7), (0x4848484848484848, 0x18338b59379b9a3babdb3fbb), (0x5050505005050505, 0x41041041041041041041041041041041041041041041041041041041041041041041041fbc698db4490bac2889a4080), (0xa0a0a0a00a0a0a0a, 0x4396724bb6f453d7765bf7f), (0xcccc0000cccc0000, 0x4964d769e6dfcb6cf7ebeeff), (0xcccccccc00000000, 0x8a68e7aaeaefcb6cf7ebeeff), (0xf000f000f000f000, 0x30d38f71d79fb2dbaff3dfbf), (0xf0f0f0f000000000, 0x926967b2eb6fd36d77f3ef7f), (0xff000000ff000000, 0x61a65b71e75fe3ae7bf3ef7f)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape5.lower (by decide +kernel)
end Shape5Images

namespace Shape6

def m : Nat := 0xf0ff0f0
def g : Nat := 0x5073070
def stock : List Nat := [0x5055050, 0x3033030, 0xf0f0, 0xf00f0]
def cuts : List ReplayBound := [priceEntry tableWord 0xf00f000 3]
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

end Shape6

namespace Shape6Images
def records : List (Nat × Nat) := [(0xf0ff0f0, 0x6da6580000004d24503ce34c0000001c6144000000), (0xff0000ff00, 0x9e69640000008e28603ce34c0000002ca248000000), (0x666666660000, 0xb69961000000baa9a275955100000079a592000000), (0xf000f0f000f000, 0x9259a7000000d35db730d38f00000071d79f000000), (0x660066006600660, 0xe69649000000eaa68ad65545000000da6586000000), (0xf00f0000f00f000, 0x61969b000000e39ebb30d38f000000b2dbaf000000), (0x6060606060606060, 0x18e9ae00000059edbe14d96d00000055dd7d000000), (0x6600660066006600, 0x28e69e000000aaeebe24d65d000000a6de7d000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape6.lower (by decide +kernel)
end Shape6Images

namespace Shape7

def m : Nat := 0x3333cccc
def g : Nat := 0x1133044c
def stock : List Nat := [0x11114444, 0xcccc, 0x3030c0c, 0x3300cc]
def cuts : List ReplayBound := [priceEntry tableWord 0x3030c0c0 4]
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
def records : List (Nat × Nat) := [(0x3333cccc, 0x75c0006580005540004503ce0002ca0001c60000c2000), (0x5a5a5a5a, 0x79c00038c0005940001846d90002c90004d10000c1000), (0xf00ff00f, 0x10410410410410410410410410410410410410410410410410479c10438c1044901040807dd1043cd1044d11040c1104), (0xff0000ff, 0x20820820820820820820820820820820820820820820820820875c2086582081442080407de2086da2081c62080c2208), (0xf0ff0f00000, 0xaea0008e2000a680008607de0005d600075c000554000), (0x33330000cccc, 0xb6c000964000a680008603ce0001c60002ca0000c2000), (0x55aa000055aa, 0xbac00038c000aa80002889e50001c50008e10000c1000), (0xf00f0000f00f, 0x104104104104104104104104104104104104104104104104104bac10438c1048a0104080bed1043cd1048e11040c1104), (0xf0f000000f0f, 0x104104104104104104104104104104104104104104104104104b6c104964104248104040bee1049e61042ca1040c2104), (0xcc330000cc3300, 0xcf20004d2000a68000248df60005d6000b6c00034c000), (0xf000f0000f000f, 0x104104104104104104104104104104104104104104104104104d74104964104450104040df61049e61044d21040c2104), (0xff000000ff0000, 0xcf20004d2000c70000450df60005d6000d74000554000), (0x5050505a0a0a0a0, 0x5f20001e20005700001607fa0003ea000778000368000), (0xf00000f0f00000f, 0x104104104104104104104104104104104104104104104104104e78104658104860104040efa1046da1048e21040c2104), (0xf0f0f0f00000000, 0xcf20008e2000c70000860efa000aea000e78000a68000), (0x2244224422442244, 0xe72000652000a62000242f76000756000b66000346000), (0x2424242424242424, 0xd72000962000552000142f7a000b6a00075a00034a000), (0x3030303003030303, 0x82082082082082082082082082082082082082082082082082d74082964082450082040f7c082b6c082658082248082), (0x3030303030303030, 0xd74000964000554000144f7c000b6c00075c00034c000), (0x3300003333000033, 0x82082082082082082082082082082082082082082082082082e78082658082860082040f7c08275c082964082144082), (0x3300330033003300, 0xe78000658000a68000248f7c00075c000b6c00034c000), (0x33003300cc00cc00, 0x28b00069b00038f00079fa29000e39000b2d000f3d000), (0x3333000033330000, 0xe78000658000c70000450f7c00075c000d74000554000), (0x3333333300000000, 0xd74000964000c70000860f7c000b6c000e78000a68000), (0x4444222244442222, 0xb69000961000349000141fba000db200079a000592000), (0x4444444422222222, 0x755000651000345000241fb6000eb2000ba6000aa2000), (0x4444444444444444, 0xbaa00038a0009a2000182fba00079a000db2000592000), (0x5050505050505050, 0xbac00038c0009a4000184fbc00079c000db4000594000), (0x5500550055005500, 0xbac00038c000aa8000288fbc00079c000eb8000698000), (0x55005500aa00aa00, 0x24b00034f00065b00075fa2a000b2e000e3a000f3e000), (0x55550000aaaa0000, 0x45300055700065b00075fc32000d36000e3a000f3e000), (0xa00aa00aa00aa00a, 0x453000c7300075f000f7f04300086300034f000b6f000), (0xa0a00a0aa0a00a0a, 0x24b000a6b00075f000f7f043000863000557000d77000), (0xaa00aa0000aa00aa, 0x147000557000b6f000f7f043000453000a6b000e7b000), (0xaaaa00000000aaaa, 0x14700034f000d77000f7f04300024b000c73000e7b000), (0xc0c00c0cc0c00c0c, 0x28b000aab00079f000fbf0830008a3000597000db7000), (0xc0c0c0c00c0c0c0c, 0x28b00069b000baf000fbf0830004930009a7000db7000), (0xcc0000cccc0000cc, 0x1870009a700079f000fbf0830008a300069b000ebb000), (0xcc00cc0000cc00cc, 0x187000597000baf000fbf083000493000aab000ebb000), (0xf00000f0f00000f0, 0x1870009a700079f000fbf10500092500071d000f3d000), (0xf000f0000f000f00, 0x28b00069b000baf000fbf209000619000b2d000f3d000), (0xf0f000000000f0f0, 0x14700034f000d77000f7f10600030e000d36000f3e000), (0xf0f000000f0f0000, 0x49300069b000db7000fbf411000619000d35000f3d000), (0xff0000000000ff00, 0x24b00034f000e7b000f7f20a00030e000e3a000f3e000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape7.lower (by decide +kernel)
end Shape7Images

namespace Shape8

def m : Nat := 0x66666666
def g : Nat := 0x4662666
def stock : List Nat := [0x22222222, 0x6060606, 0x660066, 0x6666]
def cuts : List ReplayBound := [priceEntry tableWord 0x6066060 4]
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
def records : List (Nat × Nat) := [(0x66666666, 0x1e74001a64001654001244000e34000a240006140002040), (0x666600006666, 0x2eb4002694002aa4002284000e34000614000a240002040), (0xaaaaaaaa0000, 0x214400255400234c00275c002964002d74002b6c002f7c0), (0x33003333003300, 0x35740031640034700030600025340021240024300020200), (0xaa00aaaa00aa00, 0x212400253400232c00273c00316400357400336c00377c0)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape8.lower (by decide +kernel)
end Shape8Images

namespace Shape9

def m : Nat := 0xaaaa5555
def g : Nat := 0x221555
def stock : List Nat := [0x5555, 0x22221111, 0xa0a0505, 0xaa0055]
def cuts : List ReplayBound := [priceEntry tableWord 0xa0a05050 4]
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
def records : List (Nat × Nat) := [(0xaaaa5555, 0x410410410410410410410410410410410410410410410417c17416c16415c15414c144104e04c04a048046044042040), (0xaaaaaaaa, 0x4024014034044064054074000300b00700f01301b01701f), (0xc3c3c3c3, 0x820820820820820820820820820820820820820820820827c27823c23825c25821c2182099098089088091090081080), (0xcccccccc, 0x8018048058028038068078000300701301700b00f01b01f), (0xf0f0f0f0, 0x7c07803c03805c05801c018001d01c00d00c015014005004), (0xffff0000, 0x7c07406c06405c05404c044001e01c01a018016014012010), (0x3333cccc0000, 0x7c0b405c09406c0a404c084001e02c01602401a028012020), (0x5555aaaa0000, 0x7c07406c06405c05404c044002e02c02a028026024022020), (0x55aa55aa0000, 0x9c0b805c07808c0a804c068002502c01501c021028011018), (0x5a5a5a5a0000, 0x6c0780ac0b804c05808c098001901c02902c011014021024), (0xaaaa0000aaaa, 0x40140240340840940a40b4000300700b00f02302702b02f), (0xc3c3c3c30000, 0x7c0780bc0b805c05809c0980019018029028011010021020), (0xcc33cc330000, 0xbc0b807c0780ac0a806c0680025024015014021020011010), (0xcccc0000cccc, 0x80180880980280380a80b8000300702302700b00f02b02f), (0xcccc33330000, 0xbc0740ac06409c05408c044002e01c02a018026014022010), (0xf0f0f0f00000, 0x500580900980700780b00b8001501702502701d01f02d02f), (0xff000000ff00, 0xbc0b803c0380ac0a802c028002d02c00d00c029028009008), (0xff00ff000000, 0xa00a80600680b00b8070078002902b01901b02d02f01d01f), (0xffff00000000, 0xbc0b409c0940ac0a408c084002e02c02602402a028022020), (0xf000ff000f000, 0x7c07803c0380cc0c808c088001d01c00d00c031030021020), (0x550055aa00aa00, 0x7c07406c06403c03402c0240036034032030026024022020), (0x5500aa5500aa00, 0x9c0d803c07808c0c802c068002503400d01c021030009018), (0xaa00aa00aa00aa, 0x40140440540840940c40d40003007013017023027033037), (0xcc0033cc003300, 0xdc0d807c0780cc0c806c068002502400d00c021020009008), (0xcc00cc33003300, 0xdc0740cc06409c03408c024003601c03201802600c022008), (0xf000f000f000f0, 0xdc0d409c09405c05401c0140036034026024016014006004), (0xf0f00000f0f000, 0x500540300340d00d40b00b4001601700e00f03603702e02f), (0xff00000000ff00, 0xdc0d803c0380cc0c802c028003503400d00c031030009008), (0xff0000ff000000, 0xc00c80600680d00d8070078003103301901b03503701d01f), (0xff00ff00000000, 0xdc0d409c0940cc0c408c0840036034026024032030022020), (0xa0a0a0a0a0a0a0a, 0x40240840a40440640c40e4000300b02302b01301b03303b), (0xf000f000f000f00, 0xec0e406c0640ac0a402c024003a03801a01802a02800a008), (0xf000f00f000f000, 0xa00a40300340e00e4070074002a02b00e00f03a03b01e01f), (0xf0f00000f0f0000, 0xec0e406c0640cc0c404c044003a03801a018032030012010), (0x1111444422228888, 0x3c0b80740f002c0a80640e00007026015034003022011030), (0x1144114422882288, 0x5c0d80740f004c0c80640e0000702600d02c003022009028), (0x1248124812481248, 0xcc0d80e40f004c058064070002302602902c00300600900c), (0x2222222244444444, 0xf40780b40380d4058094018003901a02900a031012021002), (0x2222444422224444, 0xf40b80740380e40a80640280035026015006031022011002), (0x30c0030c30c0030c, 0xdc0d80f40f005c0580740700023022029028003002009008), (0x30c030c030c030c0, 0x300700180580b00f00980d8000d01d00701702d03d027037), (0x33330000cccc0000, 0xc00d00480580e00f0068078003103501301703903d01b01f), (0x33cc33cc00000000, 0xa00b00880980e00f00c80d8002902d02302703903d033037), (0x4242424242424242, 0xf80e40780640b80a40380240036031016011026021006001), (0x4422442244224422, 0xf80d40b8094078054038014003a03102a02101a01100a001), (0x50505050a0a0a0a0, 0x900b00140340d00f0054074002602e00700f03603e01701f), (0x5500550000aa00aa, 0xf80e805c04c0b80a801c00c003c03801501102c028005001), (0x6666000000006666, 0xf80e80f40e40d80c80d40c4000e00a00d009006002005001), (0x6666000066660000, 0x480580440540c80d80c40d4001a01e01901d03a03e03903d), (0x6666666600000000, 0x880a80840a40c80e80c40e4002602e02502d03603e03503d), (0xa0a05050a0a05050, 0x100180900980300380b00b8001501703503701d01f03d03f), (0xaa00aa0055005500, 0x20028060068030038070078002902b03903b02d02f03d03f), (0xc0c03030c0c03030, 0x100140300340900940b00b4001601701e01f03603703e03f), (0xcc00cc0033003300, 0x20024030034060064070074002a02b02e02f03a03b03e03f)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape9.lower (by decide +kernel)
end Shape9Images

namespace Shape10

def m : Nat := 0xf0f00f0f
def g : Nat := 0x1070070f
def stock : List Nat := [0x50500505, 0x30300303, 0xf0f, 0xf0000f]
def cuts : List ReplayBound := [priceEntry tableWord 0xa0a00a0a 4, priceEntry tableWord 0xf0000f00 4, priceEntry tableWord 0xf0f00000 4, priceEntry tableWord 0xc0c00c0c 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xd0607030200019a0f020100010000) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x66fdd82d00e824ebd7fa005f658d00b831df32c3aa5800744b7c4fcfd20000000c90f5e7cf00f242c34768b8b86260eb320000f311) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x4a376f489b4a224d00004434d44da93449273e4a0000b54699256535000048273934654d664d204db7463e3a000022353d469b463e36844c4837000000000000993d3d363024000f3c46000048179846b6463c369a4666353e464937b43db74ad54d00000000264c714c) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 53 15 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 53 states address
def preferred (i : Nat) : Nat := pagedUnpackF 2 6 (fun k => 0x101480204400090104b0000) i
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

end Shape10

namespace Shape10Images
def records : List (Nat × Nat) := [(0xf0f00f0f, 0x1041041041041041041041041041041041041041041041047de75c1041045d65541041041041042ca2481041040c2040), (0xff00000000ff, 0x208208208208208208208208208208208208208208208208beeb6c2082081c6144208208208208aeaa682082080c2040), (0x5500aa005500aa, 0x9f69740000001d61540000000000008f28700000000d2050), (0xf0000f00f0000f, 0x104104104104104104104104104104104104104104104104df6d741041045d65541041041041048e28601041040c2040), (0xff0000000000ff, 0x208208208208208208208208208208208208208208208208df6d742082081c6144208208208208cf2c702082080c2040), (0x50505050a0a0a0a, 0x6fa6780000002ea2680000000000004f24700000000e2060), (0xf000f00000f000f, 0x104104104104104104104104104104104104104104104104efae78104104aeaa681041041041044d24501041040c2040), (0xf0f000000000f0f, 0x104104104104104104104104104104104104104104104104efae781041042ca248104104104104cf2c701041040c2040), (0x4444444488888888, 0x883987000000c93d97000000000000a8bb8f000000e9bf9f), (0x4444888844448888, 0x483587000000ca3da700000000000068b78f000000eabfaf), (0x5555000000005555, 0x41041041041041041041041041041041041041041041041fbceb804104138c288041041041041db4cb0041041184080), (0x5555000055550000, 0xfbceb800000079c698000000000000db4cb0000000594490), (0x5555555500000000, 0xfbceb8000000bacaa8000000000000db4cb00000009a48a0), (0xcccc00000000cccc, 0x83187000000cb3db700000000000028b38f000000ebbfbf), (0xf0f00000f0f00000, 0x515597000000d35db700000000000071d79f000000f3dfbf), (0xff00ff0000000000, 0xa29aab000000e39ebb000000000000b2dbaf000000f3dfbf), (0xffff000000000000, 0xc31cb3000000e39ebb000000000000d35db7000000f3dfbf)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape10.lower (by decide +kernel)
end Shape10Images

namespace Shape11

def m : Nat := 0xff00ff00
def g : Nat := 0x15003700
def stock : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def cuts : List ReplayBound := [priceEntry tableWord 0xf0000f00 4]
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

end Shape11

namespace Shape11Images
def records : List (Nat × Nat) := [(0xff00ff00, 0x7de75c6da6580000000000003ce34c2ca248000000000000), (0xf0f00000f0f0, 0xbeeb6c9e69640000000000003ce34c1c6144000000000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape11.lower (by decide +kernel)
end Shape11Images

namespace Shape12

def m : Nat := 0xffff000000
def g : Nat := 0x5715000000
def stock : List Nat := [0x5555000000, 0x3333000000, 0xf0f000000, 0xff000000]
def cuts : List ReplayBound := [priceEntry tableWord 0xff0000000 4, priceEntry tableWord 0x33cc000000 4, priceEntry tableWord 0xc3c3000000 4, priceEntry tableWord 0x5a5a000000 4, priceEntry tableWord 0x6666000000 4, priceEntry tableWord 0xaa55000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0xc0406) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xade092001cd800575e000016b400e3965da9) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 13 6 (fun k => 0x224701f819800247712700044fe05e00000040de47e000007c4ee05701b) i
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

end Shape12

namespace Shape12Images
def records : List (Nat × Nat) := [(0xffff000000, 0x9e69648e28607de75c6da658000000000000000000000000000000000000), (0xf0f00f0f0000, 0x61969bb2dbaf4114939259a7000000000000000000000000000000000000), (0x3300cc3300cc00, 0x9e6d748e2c703ce75c2ca658000000000000000000000000000000000000), (0x5a005a5a005a00, 0xd36c7371e65b92686330e24b000000000000000000000000000000000000), (0xaa0055aa005500, 0xde6d64ce2c607ce74c6ca648000000000000000000000000000000000000), (0xc300c3c300c300, 0xc36c7761e65f82686720e24f000000000000000000000000000000000000), (0xcc00cc00cc00cc, 0x8a39a7cb3db7083187493597000000000000000000000000000000000000), (0xf000f00f000f00, 0x61969bd35db720928b9259a7000000000000000000000000000000000000), (0x30330300c0cc0c0, 0xe3969bb2d38fc31493925187000000000000000000000000000000000000), (0x50a50a0050a50a0, 0xe3ac73b2e96761a45330e147000000000000000000000000000000000000), (0xc0c0c0c0c0c0c0c, 0x8a3aabcb3ebb08328b49369b000000000000000000000000000000000000), (0x1111111188888888, 0xc13d17e1bf1f803907a0bb0f000000000000000000000000000000000000), (0x1111888811118888, 0xc23d27e2bf2f40350760b70f000000000000000000000000000000000000), (0x1122112244884488, 0xe3cc7569e4d7a2c86528e0c7000000000000000000000000000000000000), (0x1188118811881188, 0xa23b27e33f37203307613717000000000000000000000000000000000000), (0x1212484812124848, 0xd3cc799ae8eb51c45918e0cb000000000000000000000000000000000000), (0x1818181818181818, 0x923b2bd33f3b10330b51371b000000000000000000000000000000000000), (0x2222111188884444, 0xa3929bb3d39f831093935197000000000000000000000000000000000000), (0x2222888811114444, 0x6392ab73d3af4310a35351a7000000000000000000000000000000000000), (0x30033003c00cc00c, 0xc3cc7d49e4df82c86d08e0cf000000000000000000000000000000000000), (0x3003c00c3003c00c, 0xc3cc7d8ae8ef41c45d08e0cf000000000000000000000000000000000000), (0x303030300c0c0c0c, 0x493d3569bf3d08392528bb2d000000000000000000000000000000000000), (0x330000cc330000cc, 0x8a3e399a7f3d08361918771d000000000000000000000000000000000000), (0x4141414182828282, 0xc36457e3e65f826047a2e24f000000000000000000000000000000000000), (0x4411882244118822, 0xc3a86bd3e96f41a04b51e14f000000000000000000000000000000000000), (0x4488112244881122, 0xa3a873b3e97721a05331e157000000000000000000000000000000000000), (0x4848484812121212, 0x53647373e67b12606332e26b000000000000000000000000000000000000), (0x500a500a500a500a, 0x863b2ec73f3e04330e45371e000000000000000000000000000000000000), (0x5050a0a005050a0a, 0x63c26d6be2ef4340654b60e7000000000000000000000000000000000000), (0x50a050a0050a050a, 0x63c4756be4f722c0652ae0e7000000000000000000000000000000000000), (0x55000055aa0000aa, 0x93c15d9be1df8380598ba0db000000000000000000000000000000000000), (0x5a00005a5a00005a, 0x93c8799be8fb11c05919e0db000000000000000000000000000000000000), (0x6060606006060606, 0x4b64756be67d0a60652ae26d000000000000000000000000000000000000), (0x6600006666000066, 0x8ba8799be97d09a05919e15d000000000000000000000000000000000000), (0x9009900990099009, 0x41041041041041041041041041041041041823b2fc33f3f00330f41371f041041041041041041041041041041041041), (0x9090090990900909, 0x41041041041041041041041041041041041823d37a2bf3f00351720b71f041041041041041041041041041041041041), (0x9090909009090909, 0x41041041041041041041041041041041041413d3761bf3f00392720bb2f041041041041041041041041041041041041), (0x9900009999000099, 0x41041041041041041041041041041041041823927e3bf3f00310761b71f041041041041041041041041041041041041), (0x9900990000990099, 0x41041041041041041041041041041041041413517e3bf3f003107a2bb2f041041041041041041041041041041041041), (0x9999000000009999, 0x41041041041041041041041041041041041c33d37e3bf3f00310720b30f041041041041041041041041041041041041), (0xa050a0500a050a05, 0x4104104104104104104104104104104104141949bd3ddbf00908b92d9af041041041041041041041041041041041041), (0xa050a050a050a050, 0x92d9afd3ddbf10d18f51d59f000000000000000000000000000000000000), (0xa0a050500a0a0505, 0x4104104104104104104104104104104104121929bb3dbbf0110939359b7041041041041041041041041041041041041), (0xa50000a5a50000a5, 0x410410410410410410410410410410410418258a7e3debf00508761d69f041041041041041041041041041041041041), (0xa500a500a500a500, 0xa2daafe3debf20d28f61d69f000000000000000000000000000000000000), (0xa5a50000a5a50000, 0xc35cb7e3debf41549761d69f000000000000000000000000000000000000), (0xaa0000aa55000055, 0x410410410410410410410410410410410416396bb73d7bf0210a31251a7041041041041041041041041041041041041), (0xaa55aa5500000000, 0xc39cbbd3ddbf8298ab92d9af000000000000000000000000000000000000), (0xaaaa000000005555, 0x410410410410410410410410410410410412392bb33d3bf0310b31351b7041041041041041041041041041041041041), (0xaaaa000055550000, 0x6396bb73d7bf4314b35355b7000000000000000000000000000000000000), (0xaaaa555500000000, 0xa39abbb3dbbf8318b39359b7000000000000000000000000000000000000), (0xc0c0c0c003030303, 0x8208208208208208208208208208208208243647763e67f02606722e26f082082082082082082082082082082082082), (0xc0c0c0c030303030, 0x53657773e77f12616732e36f000000000000000000000000000000000000), (0xc3c300000000c3c3, 0x82082082082082082082082082082082082c36c77e3ee7f00604720e24f082082082082082082082082082082082082), (0xc3c3c3c300000000, 0xc36c77e3ee7f826867a2ea6f000000000000000000000000000000000000), (0xcc000033cc000033, 0x8208208208208208208208208208208208283a87b93e97f01a05b11e15f082082082082082082082082082082082082), (0xcc003300cc003300, 0xa3aa7bb3eb7f21a25b31e35f000000000000000000000000000000000000), (0xcc3300000000cc33, 0x82082082082082082082082082082082082c3ac7bd3ed7f00a04b10e14f082082082082082082082082082082082082), (0xcc330000cc330000, 0xc3ac7bd3ed7f41a45b51e55f000000000000000000000000000000000000), (0xf000f000000f000f, 0x10410410410410410410410410410410410443c47d4be4ff02c06d0ae0ef104104104104104104104104104104104104), (0xf0f0000000000f0f, 0x10410410410410410410410410410410410423c27d2be2ff0340750b60f7104104104104104104104104104104104104), (0xff000000000000ff, 0x20820820820820820820820820820820820813c17d1be1ff0380790ba0fb208208208208208208208208208208208208)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape12.lower (by decide +kernel)
end Shape12Images

namespace Shape13

def m : Nat := 0xff00ff00000
def g : Nat := 0x75005700000
def stock : List Nat := [0x55005500000, 0x33003300000, 0xf000f00000, 0xff00000]
def cuts : List ReplayBound := [priceEntry tableWord 0x33003300000 4]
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

end Shape13

namespace Shape13Images
def records : List (Nat × Nat) := [(0xff00ff00000, 0xaeaa689e69640000000000006da6585d6554000000000000000000000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape13.lower (by decide +kernel)
end Shape13Images

namespace Shape14

def m : Nat := 0xf00f00f00f000
def g : Nat := 0x7005005003000
def stock : List Nat := [0x5005005005000, 0x3003003003000, 0xf00000f000, 0xf00f000]
def cuts : List ReplayBound := [priceEntry tableWord 0xa00a00a00a000 4, priceEntry tableWord 0x3003003003000 4, priceEntry tableWord 0x6006006006000 5, priceEntry tableWord 0xf00f000 3, priceEntry tableWord 0xa00a005005000 4, priceEntry tableWord 0x300300c00c000 4, priceEntry tableWord 0x300c00300c000 4, priceEntry tableWord 0xa00500a005000 4, priceEntry tableWord 0xf00000f000 3]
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
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x1) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xf36d00000000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xb30f00000000) i
def forest := unpackIndexedForestF stateCodes 5
def address := addressOf 0 6 1 shifts tags
def states := dagTraceF m stock 5 forest
def reference := checkedAddress 6 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 6 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 6 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 6 :=
  lowerFromAddresses (forest := forest) (fuel := 5) (count := 6) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape14

namespace Shape14Images
def records : List (Nat × Nat) := [(0xf00f00f00f000, 0xcf2c700000000000009e69640000000000006da6580000000000003ce34c000000000000000000), (0x66006666006600, 0xdb29a2000000000000d7196100000000000079a38a000000000000759349000000000000000000), (0x606606006066060, 0xeb2692000000000000e71651000000000000ba6386000000000000b65345000000000000000000)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape14.lower (by decide +kernel)
end Shape14Images

namespace Through4
def data : List ReplayBound := (((Shape5Images.data ++ Shape6Images.data) ++ (Shape7Images.data ++ (Shape8Images.data ++ Shape9Images.data))) ++ ((Shape10Images.data ++ (Shape11Images.data ++ Shape12Images.data)) ++ (Shape13Images.data ++ (Shape14Images.data ++ Through3.data))))
theorem sound : KnownBin data := (joinBounds (joinBounds (joinBounds Shape5Images.sound Shape6Images.sound) (joinBounds Shape7Images.sound (joinBounds Shape8Images.sound Shape9Images.sound))) (joinBounds (joinBounds Shape10Images.sound (joinBounds Shape11Images.sound Shape12Images.sound)) (joinBounds Shape13Images.sound (joinBounds Shape14Images.sound Through3.sound))))
end Through4

namespace Shape15

def m : Nat := 0xffffffff
def g : Nat := 0x1577377f
def stock : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def cuts : List ReplayBound := [priceEntry tableWord 0xaaaaaaaa 5, priceEntry tableWord 0xcccccccc 5, priceEntry tableWord 0xffff 5, priceEntry tableWord 0xf0f0f0f 5, priceEntry tableWord 0xf0f00f0f 7, priceEntry tableWord 0xf0f0f0f0 5, priceEntry tableWord 0xffff0000 5, priceEntry tableWord 0xc3c3c3c3 5, priceEntry tableWord 0xff00ff00 4, priceEntry tableWord 0xaaaa5555 5, priceEntry tableWord 0x44448888 4, priceEntry tableWord 0xa0a0a0a 4, priceEntry tableWord 0xf00ff00f 5, priceEntry tableWord 0xf0f00000 4, priceEntry tableWord 0xcccc 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x8104c0440) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xe0001d682200a5acc3f026e1b9a2961014c000adeee543b019d9894e007c00000000c2dc124a) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 17 6 (fun k => 0x16ba000024ab044ec14740000691b18574f2ac4b56089b82d14003f2244892e22519a4744c56000038131a08cd14b2421344ecf4ac4c5a69a3925680000d1370000000000000000045a502949a094d147) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 38 10 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 38 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x300070103a9b00027200002102000100000300) i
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

end Shape15

namespace Shape15Images
def records : List (Nat × Nat) := [(0xffffffff, 0x8208208208208208208208208208208208208208208208207de75c6da6585d65544d24503ce34c2ca2481c61440c2040), (0xffff0000ffff, 0x410410410410410410410410410410410410410410410410beeb6c9e6964aeaa688e28603ce34c1c61442ca2480c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape15.lower (by decide +kernel)
end Shape15Images

namespace Shape16

def m : Nat := 0xffffffff0000
def g : Nat := 0x175715770000
def stock : List Nat := [0x555555550000, 0x333333330000, 0xf0f0f0f0000, 0xff00ff0000, 0xffff0000]
def cuts : List ReplayBound := [priceEntry tableWord 0xff00ff000000 5, priceEntry tableWord 0xffff00000000 5, priceEntry tableWord 0xf0f0f0f00000 5, priceEntry tableWord 0x666666660000 5, priceEntry tableWord 0x222222220000 3, priceEntry tableWord 0x33003300000 4, priceEntry tableWord 0xaaaaaaaa0000 4, priceEntry tableWord 0xcc33cc330000 5, priceEntry tableWord 0xf0f00000 4, priceEntry tableWord 0xcccc33330000 5, priceEntry tableWord 0xffff000000 6, priceEntry tableWord 0xf0f00f0f0000 6, priceEntry tableWord 0xffff0000 5, priceEntry tableWord 0xc3c3c3c30000 5, priceEntry tableWord 0xff00ff00000 5, priceEntry tableWord 0x5555aaaa0000 5, priceEntry tableWord 0x55aa00000000 4, priceEntry tableWord 0xaa00aa00000 4, priceEntry tableWord 0x3300cc000000 4, priceEntry tableWord 0x55aa55aa0000 5, priceEntry tableWord 0x5a5a5a5a0000 5, priceEntry tableWord 0x882244110000 4, priceEntry tableWord 0x5a5a0000 4, priceEntry tableWord 0x3333cccc0000 5, priceEntry tableWord 0xaa0055000000 4, priceEntry tableWord 0x33cc000000 4, priceEntry tableWord 0xf0ff0f00000 5, priceEntry tableWord 0xc0c003030000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x155b39004214428ed0328020) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 1 0xbd400de31990f8cc752a8326a3ca38006d4c00122fe71ac4ec6e2e80148441d8cc00860001c54ba0000180a9000b4301577101f6917ca84c6c00011886005e2120078001c11a3c 0x1fe7664bed6cd005a49a236)) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 18 6 (fun k => (pickBlockF k 1 0x1a539b23f00002423f7a4d63b5168906323f3ed455b5090129a03790119194500001b2479049c00007b159a02f84536324790d0c404e9093c00009053dec5a90d1e434f00002434b0000241473e975523500000000046914884700001215d74499eb564897141450209a403e4c9164137904fc8a46000007456548d000008c11872351e935215c00001225d1cd59b03e 0x544d2395d0007e4247900c8745a32d415135908dc883f)) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 74 21 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 74 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 1 0xd00c803802078000701a0014601000319804000000000500003b000901ce801c602001000064 0x6000823001a0)) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 74 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 74 → node i = true :=
  (joinChecks (certBlock block0) (certBlock block1))
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 74) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape16

namespace Shape16Images
def records : List (Nat × Nat) := [(0xffffffff0000, 0xbeeb6caeaa689e69648e28607de75c6da6585d65544d2450000000000000000000000000), (0xff00ff00ff00ff0, 0xefae78aeaa686da6582ca248df6d749e69645d65541c6144000000000000000000000000)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape16.lower (by decide +kernel)
end Shape16Images

namespace Shape17

def m : Nat := 0xff00ff00ff00ff
def g : Nat := 0x1700570077007f
def stock : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def cuts : List ReplayBound := [priceEntry tableWord 0xcc00cc00cc00cc 6, priceEntry tableWord 0xaa00aa00aa00aa 5, priceEntry tableWord 0xff0000000000ff 7, priceEntry tableWord 0xff00ff00000000 5, priceEntry tableWord 0x5500aa005500aa 7, priceEntry tableWord 0xf0000f00f0000f 7, priceEntry tableWord 0xf000f000f000f0 5, priceEntry tableWord 0x55005500aa00aa 5, priceEntry tableWord 0xf000f0000f000f 5, priceEntry tableWord 0x5a005a005a005a 5, priceEntry tableWord 0xff000000ff 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x4) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x54222500cb62006f00000056e267) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0xdd69c27a174000791ce5d000001f00000000001c47d15b656) i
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

end Shape17

namespace Shape17Images
def records : List (Nat × Nat) := [(0xff00ff00ff00ff, 0x208208208208df6d74cf2c702082082082089e69648e28602082082082085d65544d24502082082082081c61440c2040), (0xf0f0f0f0f0f0f0f, 0x104104104104efae78cf2c701041041041046da6584d2450104104104104aeaa688e28601041041041042ca2480c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape17.lower (by decide +kernel)
end Shape17Images

namespace Shape18

def m : Nat := 0xff00ffff00ff00
def g : Nat := 0x17005715003700
def stock : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def cuts : List ReplayBound := [priceEntry tableWord 0xff00ff00000000 5, priceEntry tableWord 0x66006666006600 6, priceEntry tableWord 0xf000f0f000f000 5, priceEntry tableWord 0xc300c3c300c300 6, priceEntry tableWord 0xff0000ff00 5, priceEntry tableWord 0xf000f00f000f00 6, priceEntry tableWord 0xff0000ff000000 5, priceEntry tableWord 0xff00ff00 4, priceEntry tableWord 0x5a005a5a005a00 6, priceEntry tableWord 0xf00f00f00f000 6, priceEntry tableWord 0x3300cc3300cc00 6, priceEntry tableWord 0xaa0055aa005500 6, priceEntry tableWord 0xffff000000 6, priceEntry tableWord 0x33003333003300 4, priceEntry tableWord 0xaa00aaaa00aa00 4, priceEntry tableWord 0x22002222002200 3, priceEntry tableWord 0xcc00cc33003300 5, priceEntry tableWord 0x550055aa00aa00 5, priceEntry tableWord 0x60006060006000 4, priceEntry tableWord 0xf000ff000f000 5, priceEntry tableWord 0x500050a000a000 4, priceEntry tableWord 0x6600006600 4, priceEntry tableWord 0x5500aa00000000 4, priceEntry tableWord 0xff000000000000 4, priceEntry tableWord 0xaa000055000000 4, priceEntry tableWord 0xf00000f000 3, priceEntry tableWord 0x330000cc000000 4, priceEntry tableWord 0x6006006006000 5, priceEntry tableWord 0xcc0033cc003300 5, priceEntry tableWord 0xc000c030003000 4, priceEntry tableWord 0x5500aa5500aa00 5, priceEntry tableWord 0xff00000000ff00 5, priceEntry tableWord 0xaa00005500 4, priceEntry tableWord 0xcc003300000000 4, priceEntry tableWord 0xf0000f0000000 4, priceEntry tableWord 0x330000cc00 4, priceEntry tableWord 0xa00a00a00a000 4, priceEntry tableWord 0xc000c003000300 4, priceEntry tableWord 0x3003003003000 4, priceEntry tableWord 0xf0000f00000000 4, priceEntry tableWord 0x42004242004200 4, priceEntry tableWord 0xf0000f00 4, priceEntry tableWord 0x22008811004400 4, priceEntry tableWord 0x66006600 3, priceEntry tableWord 0x300c00300c000 4, priceEntry tableWord 0xa00500a005000 4, priceEntry tableWord 0x3300000000cc00 4, priceEntry tableWord 0xf0000000000f00 4, priceEntry tableWord 0x3000c3000c000 4, priceEntry tableWord 0xa0005a0005000 4, priceEntry tableWord 0x11002244008800 4, priceEntry tableWord 0x22004422004400 4, priceEntry tableWord 0x88002244001100 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x560c080000000006086071e0040700540010220586000c307080068106a8006060010c042000904080800a140a018080071e240000e08002 (pickBlockF k 2 0x43400404003800c0468a060481c361938002742841001182165c1191c0c5012e2c400000c905241018b025800100148813604007120c782 0x21438d1e2490b0408a8e042c9110a10000002850312147860004e0f0004e01021000d0400281000c0003024502160010902001001419181)) (pickBlockF k 5 (pickBlockF k 4 0x108400103803d0c0a514092031c2410608803a2300028002010880400a1a0a0c412005000304044280c180120a0868f00345830055691 0x472d597660c01a081c007060162d0e88d0664200001808b0104040e2080004e021421c480843500004842c0c1890a68b8a001c0010214285) (pickBlockF k 6 0xc2c0c4003004e1c000222a20015010910008103802a26f00063830e001c01306fc30b0600380060400b0c8451a0218202143001a3220084 0xe2a2830000c880756c101e015eb)))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 11 (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x5dbc098000c301a61614800324237ad19a910006cf21e5fbf0b2003cb2400cd0192cb0f26b15c0052102ecf29e7294402000015840ef1d3e0000058801321f2c800c2d8003d9b4fa 0x7d9f86ad058abc1e5721a5800da1193cd04f18939ec4442825c6eb289105685298cc54742519d8a57423716a182301dcc6700298eecc23ab4e43a5d8d800437304466005e001a697) (pickBlockF k 3 0x2a0d8baa21b80084762593c003c2da0cfe9b7b21c1200622fcd09d531c96c000008916d30d801848b289b888501d9502a00228009a004cb056807093f570007523c0020092c800c5 (pickBlockF k 4 0xf43268915b6a90016dc21123bb04899000285a9f6cb1d187d2cb7d368c5820c9e292abecc26f1f2155c5f43bcc007700001ea5a6e801dedf06aa4f0430027cf67d7b2852c05 0x2b86c82321b0287c694527000a44b1647ea7610c882380b3b54622430009ae31e2d8a21b00064d09600150c84b4db5dc8f14c94c08f600264688f758c91a922733404e7102e01e9c))) (pickBlockF k 8 (pickBlockF k 6 0x70010ee314aa8009d5cb5c262f3b0acc6f8001d95a6426b0176090039868cf57878600063258be27518003a5c16a7c0000121a53e631393c1c95002f9ea003c360181d349801e19 (pickBlockF k 7 0x4131c005e7e3a1e0b3233f574587ba78a469003e0f2cf410a14065793cce4b844bf83ed75e2fcfa0c31b71f627071fd6c2c509ad5e005a1fd00c7000c86041078d9a800002c4ca00 0x728b50eb677929289e2ab01a3005b2d87c00382b08a4e642801e0077a6a003334190405d0038c5600470212c105880150e71c17d3c2e0001408a1648e8002543800da516f910a845)) (pickBlockF k 9 0x2b8fdd24e101dc3e830032888243f01108c62b08d2a475d925f65128b9816cc3327c8e0176ab9d027242500698219ad5c671b800d2ea00070f400479210e83001752c71793d92e74 (pickBlockF k 10 0x64bc03e381b3e4b8ad5b9c87893002f800d7238440ed7303116620000d800300000192f525880003c2ba582096608007274058cc1c5065119a40e26815aa32520e800be1487cfc39 0x1d83c00d85f3d50ae86e0001c1300000c630530bcd0f20c834622c4115886ef4ea98000029ab08cc45e3815a7609a58d80075ac9e6794d1d92000469e0d6182bb85ec006e1206689)))) (pickBlockF k 16 (pickBlockF k 13 (pickBlockF k 12 0x1f64600178fa850023ca82a623a0005e4d1a042b1428d10c8759b85363a3c8e17a635a159e02b0bbf0c2d1582f0f26c5b8ed6c982f2e970e824884ee7d21880008642a7cfee2 0x1b01c526e003b92400771b0124c00045b24826000de086c15d2200450c16462738b51e9f351bdeeed7381554002d15d2e30258b8e63b21a9c9c3e4ba28005f003dc1a80103051cf5) (pickBlockF k 14 0x27001baf300191dcd92a2a518325f120207b7284874e14eb79867465b8c0005369c128af372c0e8b8073dc56ce0000004c334369ee076f8a598bb5a94530b30e850007b269401ea1 (pickBlockF k 15 0x7a0009073440f0b09726359de90002d14c000a00186c44800096676294c1a861489454bd5b2e57a6c1e0dc48330035000f300344b2007b18490ea34815f400381ac40cf0f155ba7f 0x10ba5b0006ab88ae0033bf036676f238f06e3a104daa5508080039520352c5b13259c0007b9a5b4824b800007d7813400c31e214c2db3499cb6813c38c00a3110f0b8d35f91836a4))) (pickBlockF k 19 (pickBlockF k 17 0x232cba942722064b00c8857c413080178242aa10003d00251c81c000a84e3122195545c6f0207e432f001943200001eebd440f82686403dddc7b15291f2ae12a99848471aa85ca7 (pickBlockF k 18 0x27badf0760bb7cba8e3da61dc34702b8e2b65800084d903a91c8e76c3396eaa26160468655955a69d679d9b4b47292992004e3a0701f001dd3e4a3ea5400ef5e1b58e002db190200 0x27440c93d001181001835ccb9000017e8531105703f111dc3c48473e4f03c6a80c464d310dc00116c05102565a001de807b1dc000001b104239000954e54318ace6f31792c0067)) (pickBlockF k 20 0x6b39dc63d00259a8261e101dc7126881b2007b05000a2003b0004053be1c0fd00338cec93a3485c6045be19e000009d729d4e36deacb793adaaf0159d9983c24830be0c21a0cee99 (pickBlockF k 21 0x19b3c46b5488350032001a8e22378a0c00eb3f281f8aa001cc006b34b715a0b6e11962db000514678570e4b0d0002a4c4dd788254cb71c9e986696c801729a0f369ece33400ca0ad 0x740076368f88c1881c8267283c49a5663a99ea84679c0b8a70000042e1730e90200)))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 22 6 (fun k => (pickBlockF k 11 (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x2de8fd38a3f4be90c000005c253e27b4b47a5100305e5f60d0000007460da3386c8768d11814f8f209227c5b0000010b1562d48c57524d25691e7cb512a116c0000017493cca13d00000122254656d790614e926d2e99b425f2d3db685d0000012d154250d223524d24716d07b6c349179f5a372de0cc0000000000141c5b218d2e2783c85ad7c38a47000000000006e0934000009ea55a7ab4315e91400000246d591835d00000078a578ea97995a34 0x264519e39361e255cb783554d16d6205414493065a5287ed2a9d15600000153a4c702d50e304863914a8682c54c9380bb5687812a883562ba4e1639341e2d2c7e25a8e316e12154116175c6c608ea91a1124d118d242b45b0aed6906136892072a2846746d7e868246240f28685e1e69342b24e7d60be2795e000000008274560d136a4515497a86b57102d50f334f24651e1f95a0000021024229e8fa7c456622948000003bed500000087e95c78b52) (pickBlockF k 3 0x97e9428d4523ff1697185ca14158000004605415334fa68934562340000002b2562c4490de85e264939f593f26516d5315ea9851c0000011ed44d0b4f89e0d9f5a3b1ba910d7944596d58000000000017092f7d690d54a4f42c968000008d24d1532569268dcae8384de0e038a3f746d1cb996c87cd1000000ab00900000000cd240000099696918152072570d024b7d693c54b565f2d2c00000460578e2a560000009195fa8ad4e29a4b000000e323f (pickBlockF k 4 0x304111dda5e87ed0a5534f78ed3686b4f00000091b5a022d2d26a348a691d419462a1169f58270000002a8449ea959ddc573428fc99256436930511245245b0cab5a898db0d025b87851cb7a331e257c64824460d44f596ca3e9707894f8e2d5c3f36069ad118124589ed1c58a4f000000e73600000000000024691de196c45e4f800000776579c0b5c187180a8035460d1e248360000009d04c9f2d2475b5174715db6b4b3045109715e 0x54cd6d5c1502e317d6c1443fa0f00bc5a4a01189194f2089149193a00000118127656d3a7ab4f7d64ad5314e2461788235aa8a138a083432a519968404601391625c24649c0000049657141b5f1524a1f583f593150e3044000000f7a3511811c6516c0000012fa33464d1107934a944d22785e246d78c7934506d0d03043374d912fa4d000001b6a37144094788427d691ca825fa14948cab5665b1688f15c87f16d0d8258e2139a824f64e4e0e2a4e))) (pickBlockF k 8 (pickBlockF k 6 0x38cd240000042c9093624c2464de4035e00000169351196d68549244928f558c587fc0d1534574f0915f5a33000001f5b4b54cd2d96a4d108d50dec5f54c51a32458000000e9a5e0ba935f634a69a11189c5e1e2d4c000004a09444425d9268fc86343263158000007cc915f8a348421814b24e0000000000025cd583835685ad3e25b567d68fc78a4a4eb152ac3460000021096c460d4c0000054cd5d8f46ca668f91782687ed683d033900d1a5534b (pickBlockF k 7 0x14493a16b47000001f582387cd20fc85424697e550462d6150cb83434ad728d231464d20b9b60898d822616c000000d245217491cb8a5e8b6d71d1956a8ad1e3c04462297839a47506d1c91a571e2d091834b19c916550347d613d2935c2ba4d1b6a3f6da9750b14e4564d07135816316e8d04e8e2d7ea294e4be159fb9442468d4000008b05225d35b73a1522994b000001b6b5dabc179dc4608ea93a1484e63e4d00000000000058b5674714c00000 0x552d2d7294e21f181a793616295c8da5c4a6d0627b5f2424fcde8469c4118d2b548cf18046345316914000006941112fc52626d6a16c5b776d7c91c5726316800000154969aa9340ac4914906c8e60940bb5a16ad3530a5c00000141b5325c498000003fed6858c5f4be0f89092f77114000000456d712fc5e1449789193687ed48d0247000000e3345a8b15c4a24ea6e4ce6d144000000cea6c506d2c000007d653d5303e2ba8d2ac24ea35178b7134)) (pickBlockF k 9 0x86c911e39261e2d2941b4f33adb172814926d3c6526c000001f135a02c0f10b2564a0965c324595514e299477d611d530566560e153156174d1e27b537611821282626517c0ba564a44d08635122c915dd9568c518149060954d6ea2b4f1e293e47b541f61100ba5a26457878a5f4bf16a88b4954c4d9ddc5f2089340000092691c78c5b0000025534302c0d0000001e2159f20364de4e1649340000010304f570970aeb6c6aa0d06eb5045ed44b7c5d (pickBlockF k 10 0x16291c9945724251db6a4764e4d1d185ea348e476b6ca8a9796d134954d7dddb4300000227b4f000001f2024852098a84536a64dd9684d55290d1824f16a8d932946000000e32570000007884e000000000009300d154b476560d5f5837000001bd0447c8d3e4404c54cd7d27a5565a95c0000037b16ca82572080984604554cd4db1a6c1e29795c05d5ca51a7cb41418d45533471da5b1d18464fedb186a4d000001a7b513408ce844608ea0968416c 0xa34d5960924000001a29546d45b28d35a7c516a8895e7d6d1c000009ce978c445a00000000000ab0d78d023f9931b086856340d165b3492e6db08635d97453a278349c491c552527d607df9a5c1fa915a814f0000000000026ed7941c57a66979534530bed412c46087a0caad06c954d1e10a6c1e2d68000002de4fe29847218d1c232441e2d0c2fb400c2d1000000306d2511a4d67c4991815f8b0510e9a568d48f400000900969f594b4ab1b2ac256)))) (pickBlockF k 16 (pickBlockF k 13 (pickBlockF k 12 0x754d42a2c5b000002a2b431f65125503c0000018c36c89f15d54b4f99c968a845f00000273a46264d3d4395ca5ad114fb6c34d5a02b128a1a138d0a3710316239c5b6564d1f5923324958d0b47a0e4911815c738099f204678ed158f460a2053915b5424714ddb24d746d3cd22563aa9140b943804111d2c6c2645589604c50714c02a4578e925dc4587c81789914e77714e27b432e2d1a7ab5b00000003252a8b17cd025742291044251 0x5549353c345162549283450000004604b41ed9000000a6e0cde92540fa8f4d356000000169a345a0d11a99476988d000000152919f5937854d2df5b43196978000006564e0b783f9744d85d23f264d7e5545f1b81b07603457097553343776d5e8035ca8a91a2784e5bc94000000460d0e1e0322905b1bd244776d3c2b3468a612c7885a2d49360436c7c815a298453f8db15c15c000001499500000021e34b1dad80a835e848150872422df178a8252) (pickBlockF k 14 0x2824d0000008cf1b05102800000229a4532a578510243428ec5d34b7601b078b5b22e9140ba5755c976a2b4b8e2118d0b4b8dd1b1f5947a8ad7d7b06c746d5e32450218175c09340000009934757014091b5753ad203d1339fad109ab605301709735a0aa9154eb4440c50ca7b5a0000000000026051627b5b5d6d2d9684ca14978789472464d2a2956a688f6a2c5300cd05378348e2d3c42b54a9c0d21b0240000015345f2a0d5a8a24d95516d89a4e (pickBlockF k 15 0x776d1c0000093a95137934840929f59335ca558a7a5e4608de7923865a5694995c000001f1a4da14928000007c8d5c00000476d2d1385d87c51000000a2055858a3589209a9385c3729351834f0d4491f582b4a01292ab5c41e0d274a350fc9b227c5f8e2159bc9332a115a0e12f0000021523f0000028d25a00000141c5f954138000005c292e612423fad41181379d04d1a992f2ba0d0000008e717d18147a8a17a16c5f5a0d2078b5e880151ddb53 0x5ca0610b24e69e53800000310d6886a465c293c000004469165d34f416158d505c3c8d7a49b47786d805d3430b691d6d234636d582bc5aa8a8d80001f00000070236a94d59b883402f1790f8447d60ed2f85a37a13800000aaa9104a2368e693a3736c34c57000000000000dd354103151f63520000017295ea3a4d07c8440ad17c7023a784919a81271e317da6b488109b0e706c0000020124513ad46a28562284d22493678ed4478c570acd793295e))) (pickBlockF k 19 (pickBlockF k 17 0x8e317df592789f14e99a4487e0f249b438ce5b21e13f42c0f87783e21a948b79336a2d00000006e08f42ba5e209179b6054000001f581700000154a4b87e0c10605c000000b8c5ba7f1b13283474717c54a561e2d18a84579540da71a441e249d37b5c6560d00000019c95458835000000000005c249c461474604fd491608421b23893662213954b430024ac4235c79cd62152471520a00325e4608fc08b4f8ea95941b5ba92d60d5b519ea57a86836 (pickBlockF k 18 0x2e20968802626ed59282326a092ddb14c562d5188a4a21a9789f2547bd169f592f11852df5a4b164d59f581b2568fc0000024655d8f16c56315138a47974519ddb4b4c08f627b57782910e7a5d1748dcc505c4be95e388361fa5113da55246d7dd1c5b28916596a3f8425811835f02e13e1024e6d0d64000007244d9f5b4f262d58f985c000001f5833340d254194e95515dd184e0000009185293e5b0e413434adb0000006568d63504c38ad7800000 0x1a79262de8d56534487e0f4000007d650cf22423d8552078342e29587e844000000000007c61320a36c6a04bca7a461bad214e94439cdb1a984a7d612c4004c38c9155c2503489682da3f02e10d95a3895415a3ac5b5c251e553570000023ac5f984939b6b519b491065350a8ad6c0000087e50a8504e3565709193800000000000264d5c58a5fa00d50de85600000288b513bed706216c6229197b3604be8fd8e24d3ccd2d6624500000172c5b)) (pickBlockF k 20 0x954d4d41b5734718099453000001c945a24693dd185602e1340b94f5ecdb1f593b9640d91825d32a498000000ac97882a300000000082b000001a8b5000000196c52974d0e1683672a8c1a8147000000b8b5e7c80b078a47a4ed7054a5e974d5d32b5638ad19890341e314c000000000002ba3699695918247594d2239a4682291a99a4623c5423f25c15209616b57800d2ddd93677716db6a4f152092af15e8e2d1d8c23434091639b5e5064d8cb054 (pickBlockF k 21 0x162d79b6b4f342d0e08a5e24717d8e04c9ea4d85aa4e0000005124475295847b5da1a11878a5200000116b514e6510a01340ac918d0a33000000213500000006206c188db154a477869b15435084a13a8524699052c512460000012fa5b6304d1ddb5b4a85126d3481e29192fa4f000001e0a541444a1c1a4538c1145c9448e217a2785654c13a8d042a24915f58430e68fc00000a8a0d8f5a6c9ead5c70036218d3ca825e174d3d0d04415495917946 0x7c8558000001080d210246a8ad5e6305ca8a4f886a4a8dd181e3a412948d27123f214910c1344a809154fb6002f149101345701716025074653a1fa4f0000000000009e1b1f581392693d3c0444a4d5000000)))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 1374 401 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 1374 states address
def preferred (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => (pickBlockF k 11 (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x4801c001a01408014200700100900100104000000004500300c0002400420cd3c000104210000000004d0000410052c1 0x24c1013df0832800000042c01012c20004c010c00a0c004f08044a1440110021400250cc0c00001c90000c814000024e) (pickBlockF k 3 0x324014018300000200810464b0001c00c32400400002000000c40000000c14c008024001100738300044400708d009 (pickBlockF k 4 0x4a0c301101000034104501611a80408200c4c000f1004040041040003490140001402c004124306100005b04100c 0x8634000100a01000904918a1cc2837c44402400091800c4000144000482141040080083009140203191040240100004))) (pickBlockF k 8 (pickBlockF k 6 0x4000030000108200100100200f1c908d34000000a0404c00004081c000000100005e3010c30000001c01c02002020c0 (pickBlockF k 7 0x4400214438100000020d1540034410053004c02470c10001c000424914b04024c1c00c000010d001587240300004040 0x92c010004f3031850cd24000e00c38704000208014f00002230000a4004400472102c700a0400230091002c50020c3)) (pickBlockF k 9 0xb34300201500001300580d00600b28000018820300b0122030ca08f24504924a0801c70020001c50020003410c3081 (pickBlockF k 10 0x2410090080c02c4a8900300400130c58548500000700009a1c70000001c12403cf3071c01470e09470432400101c0140 0xc000000004b0400010000072c43490010403561800000000011410000003c02001070400c000024000c00700014b002)))) (pickBlockF k 16 (pickBlockF k 13 (pickBlockF k 12 0x40020020046800430002400002460400411090560043102892830400c10091812c06812c10430430c90143050c7 0x24a1000051400c200b0000000000ca00100018f24726a0002021082900001ca0002451c04c0047004000004001001048) (pickBlockF k 14 0x14000200100280000800300228010430114020b00900700024910a0000080000020042c410c00140010a00001f20c040 (pickBlockF k 15 0x24000080a2c814028000018034000094028900000700500014924d10504000902800a00000000700000038b2c4013304 0x937c001300025e01f00704701520124000244334000008000008a6c000700b0080000e50004c004100070b00c041140))) (pickBlockF k 19 (pickBlockF k 17 0x34905910a0003000151c001201f00c0001140010471414c31402411c000c0000091120041160001490820c0249010045 (pickBlockF k 18 0x1401e80000000012422426c40001000003620400000001c90001cf24000714108028d04000004a0430002030000c6000 0xd53001836c008a00084b00310100a0062420c014244f00800d044054080245146000249205001000003140005009)) (pickBlockF k 20 0x8092410090c81c948600800020000e00a00b24c00000f00300824200004000204800100300014c00304908c25520824c (pickBlockF k 21 0x4a8001c02420022404080010cc0c000000105a0400031430071020010c70001803002c01800000001553650c300604b 0x2c310c1451060000010003821c014900000c000080)))))) i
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
theorem block19 : treeBlockF 1330 1374 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 1374 → node i = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (joinChecks (certBlock block3) (certBlock block4)))) (joinChecks (joinChecks (certBlock block5) (certBlock block6)) (joinChecks (certBlock block7) (joinChecks (certBlock block8) (certBlock block9))))) (joinChecks (joinChecks (joinChecks (certBlock block10) (certBlock block11)) (joinChecks (certBlock block12) (joinChecks (certBlock block13) (certBlock block14)))) (joinChecks (joinChecks (certBlock block15) (certBlock block16)) (joinChecks (certBlock block17) (joinChecks (certBlock block18) (certBlock block19))))))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 1374) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape18

namespace Shape18Images
def records : List (Nat × Nat) := [(0xff00ffff00ff00, 0xdf6d74cf2c700000000000009e69648e28607de75c6da6580000000000003ce34c2ca248000000000000), (0xf0ff0f00f0ff0f0, 0xefae78cf2c700000000000006da6584d2450beeb6c9e69640000000000003ce34c1c6144000000000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape18.lower (by decide +kernel)
end Shape18Images

namespace Shape19

def m : Nat := 0x3333333333333333
def g : Nat := 0x113131311333333
def stock : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def cuts : List ReplayBound := [priceEntry tableWord 0x3333333300000000 5]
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

end Shape19

namespace Shape19Images
def records : List (Nat × Nat) := [(0x3333333333333333, 0x82f7c082e78082d74082c70082b6c082a6808296408286008275c08265808255408245008234c082248082144082040)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape19.lower (by decide +kernel)
end Shape19Images

namespace Shape20

def m : Nat := 0x33333333cccccccc
def g : Nat := 0x11313130444044c
def stock : List Nat := [0x1111111144444444, 0xcccccccc, 0x30303030c0c0c0c, 0x33003300cc00cc, 0x33330000cccc]
def cuts : List ReplayBound := [priceEntry tableWord 0x33330000cccc 5, priceEntry tableWord 0x30303030c0c0c0c 5, priceEntry tableWord 0x33003300cc00cc00 5, priceEntry tableWord 0x2222222288888888 5, priceEntry tableWord 0x3333333300000000 5, priceEntry tableWord 0xcccccccc 5, priceEntry tableWord 0x30330300c0cc0c0 6, priceEntry tableWord 0x1111111188888888 6, priceEntry tableWord 0x1122112244884488 6, priceEntry tableWord 0x2222111188884444 6, priceEntry tableWord 0x30033003c00cc00c 6, priceEntry tableWord 0x303030300c0c0c0c 6, priceEntry tableWord 0x202020208080808 4, priceEntry tableWord 0x33330000cccc0000 5]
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
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xff0000) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x7c00) i
def forest := unpackIndexedForestF stateCodes 5
def address := addressOf 0 5 1 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 5 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 5 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 5 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 5) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape20

namespace Shape20Images
def records : List (Nat × Nat) := [(0x33333333cccccccc, 0xf7c000e78000d74000c70000b6c000a680009640008607de0006da0005d60004d20003ce0002ca0001c60000c2000), (0x3333cccc3333cccc, 0xf7c000d74000e78000c7000075c000554000658000450bee0009e6000aea0008e20003ce0001c60002ca0000c2000), (0x55aa55aa55aa55aa, 0xfbc000eb800079c000698000bac000aa800038c000288df5000cf10005d50004d10009e50008e10001c50000c1000), (0x5a5a5a5a5a5a5a5a, 0xfbc000db4000bac0009a400079c00059400038c000184ef9000cf1000ae90008e10006d90004d10002c90000c1000), (0xf00ff00ff00ff00f, 0x104be3104b61104ba2104b201043c3104341104382104300ff3104f71104fb2104f301047d3104751104792104710104)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape20.lower (by decide +kernel)
end Shape20Images

namespace Shape21

def m : Nat := 0x33cc33cc33cc33cc
def g : Nat := 0x10413441144334c
def stock : List Nat := [0x1144114411441144, 0xcc00cc00cc00cc, 0x30c030c030c030c, 0x33cc000033cc, 0x33cc33cc]
def cuts : List ReplayBound := [priceEntry tableWord 0x33cc33cc00000000 5, priceEntry tableWord 0x33cc000033cc 5, priceEntry tableWord 0x2288228822882288 5, priceEntry tableWord 0xcc00cc00cc00cc 6, priceEntry tableWord 0x30c030c030c030c0 5, priceEntry tableWord 0x1188118811881188 6, priceEntry tableWord 0x330000cc330000cc 6, priceEntry tableWord 0x30c0030c30c0030c 5, priceEntry tableWord 0x228800002288 4, priceEntry tableWord 0xcc330000cc3300 5, priceEntry tableWord 0x3300330033003300 5, priceEntry tableWord 0x3000300030003000 4, priceEntry tableWord 0xcc330000000000 4, priceEntry tableWord 0x1248124812481248 5, priceEntry tableWord 0x1144114422882288 5, priceEntry tableWord 0x2244224400000000 4, priceEntry tableWord 0x3c003c000000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x1810) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x41c248100b90060007dde00e6864500c37cc0400df00031) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x793ba846c015781f0000235d00007a4a0000001f7b4700000b560941a9460000792109390c5a08567847705d00007837) i
def forest := unpackIndexedForestF stateCodes 11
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

end Shape21

namespace Shape21Images
def records : List (Nat × Nat) := [(0x33cc33cc33cc33cc, 0xf7c000e78df6000cf2000000b6c000a689e60008e200000075c0006585d60004d200000034c0002481c60000c2000), (0x3c3c3c3c3c3c3c3c, 0xf7c000d74efa000cf200000075c0005546da0004d2000000b6c000964aea0008e200000034c0001442ca0000c2000), (0xcccc3333cccc3333, 0x82de5082ce1fed082ee9082082da4082ca0fac082ea80820825c50824c17cd0826c908208258408248078c082688082), (0xcccccccc33333333, 0x82ed9082cd1fdd082dd5082082e98082c90f9c082d94082082ac90828c1bcd0829c5082082a88082880b8c082984082)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape21.lower (by decide +kernel)
end Shape21Images

namespace Shape22

def m : Nat := 0x5555555555555555
def g : Nat := 0x115155515551555
def stock : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def cuts : List ReplayBound := [priceEntry tableWord 0x5555555500000000 7]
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

end Shape22

namespace Shape22Images
def records : List (Nat × Nat) := [(0x5555555555555555, 0x7e07c07a07807607407207006e06c06a06806606406206005e05c05a05805605405205004e04c04a048046044042040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape22.lower (by decide +kernel)
end Shape22Images

namespace Shape23

def m : Nat := 0x55555555aaaaaaaa
def g : Nat := 0x11515550022222a
def stock : List Nat := [0xaaaaaaaa, 0x1111111122222222, 0x50505050a0a0a0a, 0x55005500aa00aa, 0x55550000aaaa]
def cuts : List ReplayBound := [priceEntry tableWord 0x4444444488888888 7, priceEntry tableWord 0x5555555500000000 7, priceEntry tableWord 0x50505050a0a0a0a 7, priceEntry tableWord 0x55005500aa00aa00 5, priceEntry tableWord 0x55005500aa00aa 5, priceEntry tableWord 0x55550000aaaa0000 5, priceEntry tableWord 0x55550000aaaa 5, priceEntry tableWord 0x50505050a0a0a0a0 5, priceEntry tableWord 0x55000055aa0000aa 6, priceEntry tableWord 0xaaaaaaaa 5, priceEntry tableWord 0x5555000000000000 4, priceEntry tableWord 0x50005000a000a00 4, priceEntry tableWord 0x4141414182828282 6, priceEntry tableWord 0x444400008888 4, priceEntry tableWord 0x1111111188888888 6, priceEntry tableWord 0x44004400880088 4, priceEntry tableWord 0x50500000a0a0000 4, priceEntry tableWord 0xa0a0a0a 4, priceEntry tableWord 0x1111444422228888 5, priceEntry tableWord 0x5500550000000000 4, priceEntry tableWord 0xa00aa00a 4, priceEntry tableWord 0x5500550000aa00aa 5, priceEntry tableWord 0x5050505000000000 4, priceEntry tableWord 0x550055aa00aa00 5, priceEntry tableWord 0x404040408080808 4, priceEntry tableWord 0x4444444400000000 4, priceEntry tableWord 0x5050a0a00000 4, priceEntry tableWord 0x101404002028080 4, priceEntry tableWord 0x1100110000880088 4, priceEntry tableWord 0x1100004422000088 4, priceEntry tableWord 0x28282828 4, priceEntry tableWord 0x140014002800280 4, priceEntry tableWord 0x1111000000008888 4, priceEntry tableWord 0x5050505a0a0a0a0 5, priceEntry tableWord 0xa0a00a0a 4, priceEntry tableWord 0x4040404002020202 4, priceEntry tableWord 0x4040404020202020 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x210010006040704000a05000003230b00000a00000000050201001102070802010804000309010b00190005001800070604001501001102010b01020302 0x10000040007020b0203000507000c00010f010204000808150702010a0e0100010313040009000304020607061c0f03080c040002270a1001170500040e00) (pickBlockF k 3 0x4084200530f031d03000f2417060a002802000b03002c000001080100100605110c0009050f00160001041d000e090113070301000d08000b0006013a290805 (pickBlockF k 4 0x3000d008203050c3e0f0500010a2b1c0f010e000508170100281f1b011a0e2203005324030016080c060c00192d420104231200030216050004010b1a110000 0x910130905310512428e092c005c05051c360003000402210e0101000d0f1816057a4b01171202096e11680224010001000403020000100a00051402010803)))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x68a9c567f0db3dd4394fb58c6747aa60465474104c0e95b8fca0ca2a364a27a2c9fca2b972800e4310026c40077e9e954c225b9560956e320621a2b80000634db9c08fd52b286c29 0x42800be820018800005004102e100228c4db1115026463930986c921ac510df783212e0c3c2a5d807061ec52665183c00d7001c096180c36c00944d38830583cafde000518000000) (pickBlockF k 3 0x3b9ceda4e201e02e63400589f4d04d30005dbd974a34f1d8a2f2733a100ab520010ab0299b4001e6891df200138598481788dc006f0e2dd74672392d0e9c0009846980002cf253 0x7cb15c6da12148daf549ad4007c723a56aa82083400293d001826231000aa005933400f801928003f621bc220072834fef763000008e7f001f29b65bc92e6400260bc5a57b41ac64)) (pickBlockF k 6 (pickBlockF k 5 0x2421caca05b8a9f6293cb10be2f038e4ea007f36c00c13f0200e2956801b07d710e8c68461b14b8563b9697a9f002b844b50a3b80000002ece8147a80010c97f2e10e0438248005d 0x3db88ea6e318007672002f5fcff2e800f251020ee004c473002800002cd66f76d35018c00697d1a4a003c018e0582b9fa12341ada2f405238002c0000048dc2380064c54fa61b200) (pickBlockF k 7 0x82c816002c235c4307305c7e79330004ef94c17c7cb37b87c0000541a0843473a1dca240839836e76d2bdf0ea2d921909c09000e08a33a01f0c6172ad28c91c001704e5c8049803 (pickBlockF k 8 0x619814a1000231849663889567d003540c4a38b41663c54ba9ce6d00054be116a2e9540575ac4fe8940360d46b2cb1cf69f29230f8003e800786e0731c9c0763298fa1b2e0003819 0x7400038c7741e8129a28a2000d12a335c691439245285123c8ccda749bd16cc72b3d6a053aa90ce0e09800a0c87430ce484611b4001900159f07722b3c24be1fa3db0e62fbf9f6cc)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0x1f27120e2541cc00007b800d6710015400fe00370007b6f310080252004ee5b15b29700037a25a2ed753342c7d0206dc4004aa2c005d29848de81001f4e05b5c948f05a71314d09c 0x7baf144c45d0b0586037299b4ec0018d26002584db2f12636da00245bc0441522bd81ea6351d420ab2926d08003800010ce2787c100c5a160f6ff37bf80ce800348c68f0900000d3) (pickBlockF k 12 0x3523000690b13d4ed30001458d25b3f43e6a0000552956eb7cece5093a514e060084b48843329544c561d82014489f1224956b600a006a189bc00092c09816002e400e53d99888ba 0x8001d48e7228cd27c7e0edb2e0300d800031c3ddd88e003d864a5002c9a48e08a647400001a9e28d0ebc810c41d16528422b27d16d73736c2c30001496c3a0e0615a8f003106417)) (pickBlockF k 15 (pickBlockF k 14 0x279b5245b6b0015e007834c2e6942281dcb956800cc00002611c205d2e18e2100358c07324b0c1a2b453dce0e8000002a60602bc9ccc043b9faa50ea21ecc728105ce0805c008e47 0x6b80c647d081adaeff4eb08e0651a29120003b3a978915627416a9408c40cbd7c06000400c83c0000629e108e200001b03a0b0000cd20d0ad7aef6f0c10c560017c58567fa919486) (pickBlockF k 16 0x79c0002886a9bce21a48b44688c5b3c8f2c457179c460000d162732d000fa0e249e978b4530007aeb002e0407f488ececc15022400ae1707062b075255529a3f15c0037010b0f69a (pickBlockF k 17 0x662d0827c6037400113b900aa6852a9c00002924d6eb7449d5cc1d3caa46e00422444e00520015a32722b000da5d0007a6d7bb69f05276bc4c02347148aaf51bbb0acef528011654 0x3a28bad9)))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 22 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x57449c0c45a194db05e95352093a0745a3be9b0331285c0988bbb4300cd99de8455169344315662815c5785677cd5cefa6565295cc0c6c574d694983574c1b9c7235478969769462ce49194a5f6111a9c2a3085a98894a584c8d10000001d05b11094e000001122412d64d8fda425da5102034a74cd89b3b6c27c8fc27925080d2616b4258ed681706c6929b148242130d8000000000001338153be9553f9605748ed0d36c004551e814334c599af357 0x4bed8800000678524b2b540000017016d0000000000048e578b392868094df8c5a0000012fa6d67a4f899b6c370db1109365164a40a03504e4905635a31055091a474e605e21a6009e909da04549c9b132346604d6d4592b6a695a08242820988aaa564781599e05f42693a063668209b88a1360000017a26c0000018eb58522550dc3547d24c09f02f00000027b574609b17016c5f2d6ccd146604490faa6c3a0d600000077c5680000000000000000) (pickBlockF k 3 0x1434310c50d5d3560b69856eb6c4788c994a5b6484d945925448d59f8a352ee4f91095a17a55c000004725b09f02709e9593e36c22851173a4e4488e499a5447ad256996215ed58202465ce094000007511992fb6e5f2559579520000014d45a0e4d589a8344009500000068095c5782e2c6da8ec15665294c9f24b0000012fc625aa99949b6e14091500a5610c4a52e144678946161380000010b96627c49da025b000001af35b5300902db59 0x5744ec2db615288d4a335233cdb44312e81e115dab456b25745794300000110942460991fc96c3105582794317ed902f24c0000005735317a57c000000cc959c7166332d5c000003c605000000168958dcb6d000001d9b6a836915eaa5c000001dc26c43a57843256229198000006a68f9153575b01b0ef92881c5580000000000133c6115ed38000005a8598801665209690182516855d4f23f000000bb93a81c15c2034871d5997713471a8d0c225b)) (pickBlockF k 6 (pickBlockF k 5 0x30895d4a23900007da9b5a6d2d700c12410c90d4a1357e20d5eba335db1993981b7325b12fa416b21740000066e91a1f85f000000279372365b14f25d09e95dd9a6681c8d0000006a29b0e515487ed4d709547729120826d1b45b12526c09a5b4b5835716d6110a5771c9759213e000000b315e67a4fdd33555744adbaa4e000000000000000020ca56820d88a89341ae9b00000080adb06226c334d24242434ce538789345344d1629340000009da4a 0x2291a94925d26e951b396c53496c00000434d514f3510000009f01f168d5945a570284e4000005748e56d25e080d45c736673e4c55d23767817592343636944000000000005ea53442959d316d45c9505794f128090edb544788d86a35a200998efc620000006236c57516822234596d5d9e25d544db1322442dc5503715615cd6d10b43624d54bbb5b00000136b56000000000002ee4d82046a4f89500000009e56cd635118cdb09516d7e2d6800000) (pickBlockF k 7 0x42ed997696600c494000000d0961f8b5610c0fcbba57080598500566a6d5874a540bedb00000084c5552fa393be4a891a4f2aad68fd95e5d88d1b1461000000000005ec989ac95f09e49d0bb6a78a490ca82515ed097b162520d699e94d67a95c1bb660cc491ecb4857456d5d1395c09b85793d5c24f043343408558000002764845715f836924bb9572669b14a13977c4b90396c292d218436a77c508000003f2d149c25b2ee538dc1383dc4d57cb57 (pickBlockF k 8 0xc25986326c7169502016a0000020825407a4d0bbc5b48ed09d3a626808fd8a15b0000002036a77c05510a5a74cdb9f903467ad6d63b563a68d149a6283a5584325a0000015701441e9b4fea483a8db1701623751484825477c8d19e233126938f9d6809e53cee2663b91984992515e4c54582518a9599e9364c8d98ccb5b620514000001ee5980000011cd70da2440284d5acb533be4987eb64228911df12d6ea909843660e455c00000780940efb6c 0x2ee568000000809299e25f27c05dd695465b5a0b305f53c4fc4345b000000f9c6815915938c5957ad51dda6c6808ccd38555aa5991e01e2805b05d15609e4a505134680d4d65b5b3de051974665da8d18b93820ad689f12b77d16c1434f172db1152563f693800000080d98ac26c7e0d219e93777c8d8a335e512950f002f000001ba3500000015d3570711819314a67c0d60b2544e607d1e8450be9b10bc66460951ac85f4424b8f0233276d2843342)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0x77c95d7b06e87cd611e24e22c5997325a0000000000009f16c000005d918502b610000015d0560000004335a00000176c6a0000004303d6e81700a3566a29515c952454559ac9530b69b443a545744bc7bc6a3708e0000002e85595d1575ec9b92c26c6aa158aac5627095e0496c5aad9828a50516d5c000005e51619ba4a000000efb627ded502fa540dcd5d1c26d0000014915e4c9199379442ea5b52fb5434c5a8b33535a8d997016e37edb11e256 0x5b2930d825410adb1322662011998b93427c0fda024522d198202666ce1b17ea6c000001521347ea9b00000008119994a4562854df0a384491695d25b7f0921e814707a4f06a95e34ed659214e09e4ecfb3542db599d3962820db18a15f27c11c0c4564401145ea5b2ee138000003be988000005789b04315a27cd2d9e23f33295a1a36d27c4bd4d2415b4d085795b4788e89f2332e4958b6a6600000043b5874cdb16a466604d4c00000000001a8256) (pickBlockF k 12 0x40a584d346a0000020824e5729394f1517a052d5d141000000b1c662eed5caac5a34d1999c96c2dad98a79350000019e95a52050d5d12353c48e0e9543a8d514db6c5c2d6d9e25306e4d2082557120d40c35a3be9b4bb94267ad5c8ba518209b0ef82553c945a035b74cd506315462855c498251649b02792b2ee4fdf8a575cf1840000009e93897a6c4e64c40000015c54d9e81563b1861725c000000201480000011235a4480b82056a5a6db83495c 0x2ee558000003c0d2c9f13327c51e1b35477c8d570b57342531aa82410cd39559256c05746d9500000010296d8869b145a5a2eed3c20346000000c0a6c5209599e9560000015116c51e0905615627c52d3f96c65217c00000000001cf945080d054f1273829161fa5e31ed559e351228518201463025b0d8a6c51695902b5967a55c9b16c15f16dc0c613fad20c40140000001995066a92155a462ee4de0e94c63c93119845000000cc36077c55940856)) (pickBlockF k 15 (pickBlockF k 14 0x77c8dc5ea5f054910b6d6a86cdb0000004bedb40000018c5b11e35b20ad58efa5410cd58cd3515409153e35480e910000004f051400000000001f126c3964e5c72397e09214d257572579bab42000000a313653c4adb724c2e4d596614c4789095ba3871d5a8b5a366c09789f24700000000000820dba0704106cd502024851e95878966574905cfb5a0b6964c7b6d2671b0bba373bedb830b661264a5df13e13897981057812581a736c388db1df13d 0x56ed51c4a3927c48d9234f0e6d514835702c4e13246a17a56d2b16d7a053d1e45b52116d4592715ed68000002295a9108155ec5b19ca6c7ae8fe0705b7e4490b7144478d3d1e35757495ce5835694d80c314c00000054b4c1649814d056000000000006b2d45e3b548824d18446600000000000560d80dfb544bedb0000007ba5542003e0291694a0355744dc8034949e931841660e6d919e3530000018a05f2bcd515d2354c95a8efa6e5ec5b54f12f) (pickBlockF k 16 0x4bed548013616c941f1a3485ad883925688651078b66080529df14e2289185715b19cd51d336d4e604c9f13f3344d88a16624692d8936d000001639564a31815d13555ed480000022cd996393e15c55ddf15740a5651eb6156edb0000003325597026c0000017b16e7c8d802026a5721794f15d374d78df92415916948025000001ba95e0cc951709341008e09d81e7e296dd34627f09114f23309e968032660000018105f6b2925322465309b0b695d (pickBlockF k 17 0x58e9594835634c999aaa5671c5a8b7c5800000157a4e18a96829c512289986725453c4cd63a5a000000000004e60c4ce96c200d145795734ed850796d7aa911ffa4838e8d176d6a5ec9b0000000ec931920152cad900000051b148000002da9a8bb932028d6970956000001f8a3963c990000004488c50bc6a6b25446736c5c11899485709e55d10c5b09e1391e23e478d0d8fa5c19ad505ea5768097d2f86e442558034662ec9780000055e578c0144 0x24690e0806e46e114bba3f)))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 1092 319 shifts tags
def states := dagTraceF m stock 9 forest
def reference := checkedAddress 1092 states address
def preferred (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x400000870811011c90c00400040860090810017040014800801420011410410060812070040021000010c4041000007 0x1400020000000000040840c40810400821120c800708214900000000600400000100004100000204101b3000c0000) (pickBlockF k 3 0x914004004400210204008000100004220f084007040280042007080000040400000001544342003000000004011001 0x4100510020900100208000130000248000010000000400030001b0002000c56c20800020400000000c0001081042007)) (pickBlockF k 6 (pickBlockF k 5 0x1c00000010c00460c20010000810030000000800000810010c31890050400000870430000000420000010c2081080001 0x3000060803000010000800401000c100200000000600200c05e1d2000000240001082082141000000044000040100000) (pickBlockF k 7 0x118018004000a2401800030c000000800010004504104000500504004110104200004e3000402000050c01090430c1 (pickBlockF k 8 0x40040016c168611200c0400020890120000000030000550020060863400410821035c038000008000c0830800c0002 0x1c00400410000124823000c100500004008908f0490002c47c00c01c00020c70010000001000000810063000c2002)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0x40060000000401c100000000c0010003010000400490000001000d224000000000000230c14400020000c542000000 0x370c0070411400800018001020000010c200008004c044052008244080000000000004007500042000000005080001) (pickBlockF k 12 0x4000700000100d04010000300008128101c0c005504208508004900230f0800010400800401c0001100005003084180 0x20001440071060000011800810060000011c000404000d200000140047055001000008002000001041000004023)) (pickBlockF k 15 (pickBlockF k 14 0x20450000004008008210100368018000008300214000500000004000300000048724314905e040105480008001100008 0x200048300c4860000020000410441020835000011800006c200000e04600000c000002000048000000001241040040) (pickBlockF k 16 0x1c42005c20051c21d254108210c0000030810000030400421400020008060000410010000410020012410000010c1006 (pickBlockF k 17 0x1400051c00000001800430001c01000800000010400004804401c3000002000000000101040081040382102000000140 0x12241)))))) i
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

end Shape23

namespace Shape23Images
def records : List (Nat × Nat) := [(0x55555555aaaaaaaa, 0x3e03c03a03803603403203002e02c02a0280260240220207c07406c06405c05404c04403c03402c02401c01400c0040), (0x5555aaaa5555aaaa, 0x3e03c03603403a03803203001e01c01601401a018012010bc0b409c0940ac0a408c08403c03401c01402c02400c0040), (0xf0f00f0ff0f00f0f, 0x137123117103136122116102135121115101134120114100fc4ac47c42c4f84a84784284f44a44744244f04a04704204), (0xff00ff0000ff00ff, 0x23b21322b20323a21222a202239211229201238210228200fc85c8bc81c8f88588b88188f48548b48148f08508b08108), (0xffff0000ffff0000, 0x1401503403501601703603701c01d03c03d01e01f03e03f400440c00c404804c0c80cc0600640e00e406806c0e80ec0), (0xffffffff00000000, 0x2802903803902a02b03a03b02c02d03c03d02e02f03e03f800840c00c408808c0c80cc0900940d00d409809c0d80dc0)]
def data := transportedBounds tableWord 10 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape23.lower (by decide +kernel)
end Shape23Images

namespace Shape24

def m : Nat := 0x6666666666666666
def g : Nat := 0x6064604662666
def stock : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def cuts : List ReplayBound := [priceEntry tableWord 0x6600660066006600 5, priceEntry tableWord 0x6060606060606060 5, priceEntry tableWord 0x6666000066660000 5, priceEntry tableWord 0x6666666600000000 5, priceEntry tableWord 0x4444444444444444 5, priceEntry tableWord 0x66006666006600 6, priceEntry tableWord 0x6060606006060606 6, priceEntry tableWord 0x606606006066060 6, priceEntry tableWord 0x6600006666000066 6, priceEntry tableWord 0x66666666 4, priceEntry tableWord 0x4444000044440000 4, priceEntry tableWord 0x666600006666 4, priceEntry tableWord 0x4444444400000000 4, priceEntry tableWord 0x660066006600660 5, priceEntry tableWord 0x606000006060 3, priceEntry tableWord 0x66006600 3, priceEntry tableWord 0x6666000000006666 5, priceEntry tableWord 0x666666660000 5, priceEntry tableWord 0x2040204020402040 4, priceEntry tableWord 0x2424000024240000 4, priceEntry tableWord 0x4242424200000000 4, priceEntry tableWord 0x2222222244444444 5, priceEntry tableWord 0x2222444422224444 5, priceEntry tableWord 0x4422000044220000 4, priceEntry tableWord 0x2222444400000000 4, priceEntry tableWord 0x6006006006000 5, priceEntry tableWord 0x2400240024002400 4, priceEntry tableWord 0x4242424242424242 5, priceEntry tableWord 0x4422442244224422 5, priceEntry tableWord 0x60006060006000 4, priceEntry tableWord 0x2244224400000000 4, priceEntry tableWord 0x4400220044002200 4, priceEntry tableWord 0x4444000000004444 4, priceEntry tableWord 0x600600006006000 4, priceEntry tableWord 0x4040404020202020 4, priceEntry tableWord 0x6066060 4, priceEntry tableWord 0x2244224422442244 5, priceEntry tableWord 0x2424242424242424 5, priceEntry tableWord 0x6600006600 4, priceEntry tableWord 0x2222000044440000 4, priceEntry tableWord 0x4400002244000022 4, priceEntry tableWord 0x600006006000060 4, priceEntry tableWord 0x606006060000 4, priceEntry tableWord 0x60006006000600 4, priceEntry tableWord 0x6666000000 4, priceEntry tableWord 0x4040404002020202 4, priceEntry tableWord 0x2020404002020404 4, priceEntry tableWord 0x2200002244000044 4, priceEntry tableWord 0x2400002424000024 4, priceEntry tableWord 0x4444222244442222 5, priceEntry tableWord 0x4444444422222222 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x1150019010a0516000203000108000100100002070101110801090d060b0202000102002a01021b030c000f010118001713100606100006030d000201040005 0x200000c0609060d04020007000c0404320001001f070b05170c0106011d0300060b04021201190302290600090200120001010708280003000504090003) (pickBlockF k 3 0x124044c17090b3c330f02152e02070719020039063607010725010040350b120c06030612430201000e000005050b0a070308002100030306120a0400000800 0x3010b0400020027090b63001c0e030811219d0101))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0x46b20b0632e2a90000238ed90320020c16537299cc600738008e7c160cc00ef371b8fad32c3f01e887999c00bc5eb58b90067b4daa715300134a8033059400143e84e050021db2cb (pickBlockF k 2 0x7331ee4e6a95c8c9d0b9d15ad6132b578d841978446e65828e81c5a3fdd46b578ddc6a0001ec7ce905bbc2678548004ac4038011abd15a3dc08f048e9de7b001b0362515b60a64a 0x2e908ea27af4008f002b4800077141302b00240000000348d0115f2bdd81b77a4d8cc9600601e0c001a4e45f213cc26a22e94dc6984e0c5306d0027c3000371b14a5846000b4bf)) (pickBlockF k 4 0x302697a1300000e06e4226dee583200000be15b24c888682a04eea2c345dcf30220d5cc1640d1a82500351d6c03eb7806000f3e912903f1b084c121b8994eb47199d6113d344002b (pickBlockF k 5 0x592c1c000140e57e0000208ce802b0b1b20062991a6006b15caefa708e1240067801929a41921b66b1227d92045e80000161180004664b089feed7682472fe631f1e68f4c96dc085 0x5a01dcec04b94502bb58320f83e39144003508318c67141a080206123e0509c6cb0900b0590ec34a6183155c8e2911480142c3415261001e000627e9d4e2cb57124be00079613c93))) (pickBlockF k 9 (pickBlockF k 7 0x29b5564366e01522e8000ade2c911800c4c70017d503f0022c3800570f566594796438740100030b47e00000ab00220fa2f4c3e032736b9d9a0296c96ca24a01009c8000f1653c5b (pickBlockF k 8 0x34800da9b0000158e32f1f5248c50ac028724b974401519a71f0b10035d86135f80114301cbf9c800610dd304248ae0a2bb02318f24f5db051255120600090339a0fc0900310a226 0xcae922137b941f62450010f877260018200708c840d736a997a0000bdd12961221834717fbbd4eea713f86c6a2500000006d121c25f320003acf33abcac0f141a8fe003cbc50824)) (pickBlockF k 10 0x77801142872279bedb163e000364982cfce96b001d86805801148e66104368f71801b24c378280c8250388004c538010c08071e5780076248c26b1b36c4a7d530f980fa6b3855a02 (pickBlockF k 11 0x7bb0c706f3c0f1da00331f554b7730900025213bdd4b24c14d2815461a5feb519b4d0891002c0220056138fa1a003a5f2c85c2fc04744c114fea96c064dcfa768016c0a510007100 0x139e6970022c0005510794856000005c9e538744ca700195526979b39225c))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 21 6 (fun k => (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0x295aa37e911bb28ce825a4222983891d7968e00000988ad91449d9908862a37000001564e9322ac8435f30526d53154ff4b80000097d188000008668a4014b4bc12ba0928000004225db452e8741716f497580340f91e91450dd08ae3994f5bc159148d400000ccc55071a3d86d75be4b41f2557f4aa0388dc0e29963924550ae0000017946eaf13b7bdb04c4d50e026c000005bd19d529193f256ad358000005580901b8b4b7847 (pickBlockF k 2 0x7412c0c64e9a06c09134b8189a21050d794b2b79330edae1340d1f146b2c15a330a32de0bd976948404f934260940e5eb4baa7a379a9273deda0c14aad314440d1ac241192948cb7b4354d2bba01296746e47a4500000480d109d06ae4834af01a1004ec4148f292549f9250000016f09e20a3754c1f8000008a6b4f2a4d762302f209ab0268408266bc1599a540492b0e8046000002ce0cec368a1e35c5b4a80669611f48c9fb58 0x17b1691f24839a46871a5524d5000000d2c5a000002ce8fe6246a0000054d23cc4d70a28ace2a33000003e256400000000000000051409a6a6949f95b4fda81c05126a484f8826a8daa21013553695313563c09c8f20540e098b7a3f000002f28fea5687472354bd2b58ad748508c1425854c19aa6528d28c09f93d4da342ded3e3b0b811125000003044f16f06e00000ac11a2a69696f28e408365bda3800001de48cb781b)) (pickBlockF k 4 0x4222b244d1c8a8ac70a4a000000000005646e39c5b6962821e511bb26c4d1346f02600000000000641366f92c03a9125f47262b457b01a9620928a466e813ab2cae1d2961328b04524d63c2737e495242732902537c0a2a65687f4b040b470000011516e662882504da71aaaf2d2c0b49e00000a8e302de93da54ae4523751cae376054224ac24b565bc959f29100147e0e23b5bc9dd4ad1c8028ebc8245e0ac13a97c0000152946 (pickBlockF k 5 0x89232de09ec7048000004549301cda08002c00000000002980908a2b63c936a711ba36d155328c00000b15a6ade8edfd26800000429224d28f48a47abc836af11a1f2d12ae29400000ab0230000016f026d284d949232de90cc72b8b193a200928ac954cf294dca5051a2d000000000012a946762340000016a6ad2694c4ca2d54b164112b14315c3151dd88d181c4863e8345bd1bb7cd59086ae9fa577c5aa1145361246e1bb50 0x675ae892568318d00e24b2a4a62a6d58cc69eb784b3200ab8a8fe608b14e245665a78a48d400000041258ecae00007cc86972c25665d2331e8d56f696aa95c6ec0c376050080509b15c229abc2409aac0580b35413d1d25e496ac0890923b8792b5581309d26a40137a512a06c8fe13248ddb47849a3ade49e3d02b2a9360000034b160000001ba44a291d810491bb6ab2fa4d52ca1caad1e6248a000009862c2531543e46aa914a))) (pickBlockF k 9 (pickBlockF k 7 0x8d49ebe20513f08cad35a0d91bade52cd36aae8347000002c68e88a8b48f928020128000013a294eda60000000f24d01c08c9f84a000002ead14842ba000001e40c210535bb69eb793737d2a55892c3269031a3a54e2b800000e54ad2935690ca100000000000b7843000002440d80804934a352102fcb20d00124f3935d3a81210251a9646a9d0255fdaa252564ff2b946c6840cad0f2050df27c000007cca247a519d04a2f6356 (pickBlockF k 8 0x74128000000ff0b86f946000000000016a46a661364a9ab2388e9088b47b246275ab54ad3c3d28c4505a949a327e91c084a83d2565bc9fcc515a9e8b49134f000004ee970fa8b1311359e81a0000017948ee825b9501a5581725546c0000090e2d3a0d5d3f8af4ab456951b98a4add04b300347a91ae838519028b0328345bc0ba5e91a8f47a0093f54cab38a8ec00000ccb4b3a52532c04ed10bd52934000003e116ad246e63a5c 0x8a2dd38d16a56aab7923b2dae332d1d814ba1eb551941c10c8dcb946b2c158201a38000022d288000009492e4391547324b2ab4f9cd234a84d1e20b80000059d229569614f47eb423754dad87b154c524631a58849258ea951534941c1446641b00c9326949a042567c427000000000000000006c2106c8cd6f076b5035b0caf000001084ae43a4643da294c09102098de14c07127a5f17ea5696000007412b30c550dd0b81425a)) (pickBlockF k 10 0xa281b0000002204a0f2605d0222a45608169762b47228a7998d1c0000007268ab02a2a6d68734accb143b14af800001ad6b020a4b0f49b000002a526c91046695268f24f2622561b23b020940000016f07e9f94b331233321193f6943c9545e62aaba49000000ccb597409b000000a14bab781f8491fc309516f25e000001ccabcbe8f54d460e2a37ab013252928084b80e34f7a4224d492ac568b6ba588481b2a6919da6c16295d (pickBlockF k 11 0x5e5ac8f257086476a7b47665a18584906546a00000849a5b2495197494ae824af09a1ae0d00000069458489a1d4a4f0cc02a2b2455bc11914159348b09fb5a34da2d80d5999098b79439492b11495e596ac00a370000029604dec46a000005bca79144ecab474b383b000001cc4f88108cddc597b12dcd49188a2ae2cb4fb142ead44d57908c8425f545230acd156f066840437411d0000021248e00a45a5122000000840bad2b57 0x36c8d50829f3324400000038098000004d8348d494a1116d790584535600000000000c868f2fa3537d231144adde27c52934000004248cc73296b7a4754c1eaa6959406b44d234))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 732 213 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 732 states address
def preferred (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0xe08a3473402450c000000d0050006c04c200700d0000060092460cf0031404800052c00002c014100000514b00378c (pickBlockF k 2 0x8020020808714078f1c000600e00022b6c114604120600d0001411820000001002c00401cb011000389009080000000 0x1000030010001402011d800900000b20510f6050c51c100644100b08500d0092c21c8004048015240000285040003)) (pickBlockF k 4 0x35154000024010c208000008480183180148008a450001457c200b0090061000001841c600900c2003c508224309a002 (pickBlockF k 5 0x50000003c00002482c01c01000001400430400001800861c000038440f000007a400408410000053c00403450c72ce 0xe00e4561c32402c405d0080001ca1c00400820511870004070064c104f00000d14b24500100e1c1086209180140000))) (pickBlockF k 9 (pickBlockF k 7 0x22214078210f0001801800110011850001c004704708e0001c014800000300800518a2c0003140180000242200040441 (pickBlockF k 8 0x1000070000485000470411c32050000460010000070001d10000804c914e1c04401c314408d0092000000001820004c0 0x4708014300204e1ce3c000001c2051c04400810132032c61c83910c000118000001b1862003610000403d2000440000)) (pickBlockF k 10 0x4001118014024700b0080062002401402062001400001851c61810c00002c01421402002c039820000500048314e148 (pickBlockF k 11 0x13800c004074200018000744014514600034f04200500f0001c01070000001c104724014118d1440461401de000187 0x520000b0113cd08c0001c54c900000538014a008))))) i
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
theorem block9 : treeBlockF 630 700 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10 : treeBlockF 700 732 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 732 → node i = true :=
  (joinChecks (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (joinChecks (certBlock block3) (certBlock block4)))) (joinChecks (joinChecks (certBlock block5) (joinChecks (certBlock block6) (certBlock block7))) (joinChecks (certBlock block8) (joinChecks (certBlock block9) (certBlock block10)))))
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 732) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape24

namespace Shape24Images
def records : List (Nat × Nat) := [(0x6666666666666666, 0x3ef4003ae40036d40032c4002eb4002aa4002694002284001e74001a64001654001244000e34000a240006140002040)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape24.lower (by decide +kernel)
end Shape24Images

namespace Shape25

def m : Nat := 0x9999999999999999
def g : Nat := 0x111111111111119
def stock : List Nat := [0x1111111111111111, 0x909090909090909, 0x99009900990099, 0x999900009999, 0x99999999]
def cuts : List ReplayBound := [priceEntry tableWord 0x9009900990099009 6, priceEntry tableWord 0x9999000000009999 6, priceEntry tableWord 0x9090909009090909 6, priceEntry tableWord 0x9900990000990099 6, priceEntry tableWord 0x9090090990900909 6, priceEntry tableWord 0x9900009999000099 6, priceEntry tableWord 0x1111888811118888 6, priceEntry tableWord 0x1188118811881188 6, priceEntry tableWord 0x1818181818181818 6, priceEntry tableWord 0x1111111188888888 6, priceEntry tableWord 0x9000000990000009 4, priceEntry tableWord 0x9000900000090009 4, priceEntry tableWord 0x9090000000000909 4, priceEntry tableWord 0x9900000000000099 4, priceEntry tableWord 0x1008100810081008 4, priceEntry tableWord 0x1010080810100808 4, priceEntry tableWord 0x1010101008080808 4, priceEntry tableWord 0x1100008811000088 4, priceEntry tableWord 0x1100110000880088 4, priceEntry tableWord 0x1111000000008888 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 1 0x2e00305160d10d040518d08080013e00a80261030d12086011e74e84060c48416085800800400080020012107001c0400002041000400102 0x3a2164eb8e140241300000020e1539f)) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x72e98100007900290085a9f91f89093000a359800cba3623008f60350ee94a6bf7d98570a9360cdf6616236c00fe56da0051008a9f001c2e66229ca58b586a3a 0x1ba6e1268d53f2ff4b6968008481dc12712f754d7ae90018988dc8f3c961d0447e006cdf4111087e8f5e4e85007caa0096eb2300d3d0ca3498cbeb8e595d25a3) (pickBlockF k 3 0x93078aa1892ceede8cbd71740014900700cf9eae99fb7fb5f6ab733ed800ca3c4630d92c00f5bf2faa00c200001a0f64d4690e8cdc345fa4a111d5ec695adb90 (pickBlockF k 4 0x6ff2f804c7a90091009c88b1c7873dfaeac1142df96e0ccb00bf00f8b27696397e160000be009c0db9b6f5120bdcfc97498752e5380038a800463e92003ea0 0xb9fe002e0f35296aa332be8e00798b11c33ae51d00641d36660042)))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 20 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x13b462c15a2c13e00000000003d2450000029945000001d95c8b238101422c019010426d934711380000032b507704d0905c4f45e7614c7ea4d0c95e0000026127012355225a7745e0f9297a24429845260172623375b500c85a211341383d10246260130fa56740296493936a5000000368505b34546024000001015a000004f14d13b52000004002c7d14e06a34328501db5c64a392a9280b82c2602374129 0x648392e34c33b454f2313204c3234c2604f0c8425f14c3f25c0ca4600000521212604b4714c1503433a454f35a2c45e2c1560b0181005a000005205a2782c2614f4704c7d1565b145171444c124338453805c000001094c0c9365b0452cb503d14501056261330115e1023a4883e000002634f13942000003984e0f8298b038000000001f1f028211442184c7ec52029284003c5235e0104e7d0191025248a45) (pickBlockF k 3 0x2c25e8a2343982e4193e1024a7d35e59a387e84d2b144719502624f4924c000000c84e7ea310602400000679240624475044013462403400818011466d8344f93c13a5a71a502602700000282381025e0db444882e260373f05c000005f13c0c83e7e95a5234a000004f1310000000000118183983e260337d3467d14229a450915c13b4a4d24c5ca444895e13b5e522420fa5a0c94648c5e2614b7d25e10a4c (pickBlockF k 4 0xb84c04838261372d35c0fc5e261230000049128000000105a5e1345213d102363d34513a420094c4f24d262372c9500102e0c8567714d7925c2624b000002c3450000071038488567424e0b13c0c8320135e6083c0000000000774520000030a4c242347eb5a0ca5e7ec5e5234675a504f05a7915c1ca4c523520ca360c0505ea4c5e828000002634b2213800000100426084c4885a000002e14c41819 0xfb5e48b45000008a134281384194e67a444f45230b4c520427793410132000000c1507d2463835c100327735a1395a2d25c000007725a1a03c1c84c7d15a0000002828)))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 283 82 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 283 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x108001c060000c200000140010c93015b200068080210888101cc4010e504c02480001140710066 0x400cb00124001806a404341e904c1201809300660000d38cc324822021404000049025480030082c) (pickBlockF k 3 0x788c60c424088e00054500ca05900b00a2218001288400002f00180000e2500e0004902ac0c81a20 (pickBlockF k 4 0xa4038a0000611950a008031840038140008e02c8000000023e640060000da0000081818010006 0x3960100c3101626800a035d1001c401400)))) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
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
theorem block4 : treeBlockF 280 283 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 283 → node i = true :=
  (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (joinChecks (certBlock block3) (certBlock block4))))
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 283) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape25

namespace Shape25Images
def records : List (Nat × Nat) := [(0x9999999999999999, 0xfc107cec1078dc1074cc1070bc106cac10689c10648c10607c105c6c10585c10544c10503c104c2c10481c10440c1040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape25.lower (by decide +kernel)
end Shape25Images

namespace Shape26

def m : Nat := 0xaaaaaaaaaaaaaaaa
def g : Nat := 0x202020022222a
def stock : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def cuts : List ReplayBound := [priceEntry tableWord 0xaa00aa00aa00aa 5, priceEntry tableWord 0xa0a0a0a0a0a0a0a 5, priceEntry tableWord 0xaaaaaaaa 5, priceEntry tableWord 0xaaaa0000aaaa 5, priceEntry tableWord 0xaa000000aa 4, priceEntry tableWord 0xa0a00a0aa0a00a0a 5, priceEntry tableWord 0x2288228822882288 5, priceEntry tableWord 0xa0a0a0a 4, priceEntry tableWord 0x2828282828282828 5, priceEntry tableWord 0x2222222288888888 5, priceEntry tableWord 0x28282828 4, priceEntry tableWord 0x2222888822228888 5, priceEntry tableWord 0x202020208080808 4, priceEntry tableWord 0xa00aa00a 4, priceEntry tableWord 0xa0a00a0a 4, priceEntry tableWord 0xa000a00000a000a 4, priceEntry tableWord 0xa0a000000000a0a 4, priceEntry tableWord 0xa00a0000a00a 4, priceEntry tableWord 0xaa00000000aa 4, priceEntry tableWord 0xa0000a00a0000a 4, priceEntry tableWord 0xaa0000000000aa 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x5c002f054e1014066802120800) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0xcbdd64e0756b00d30003df008b000031c7cb293900c3aec200d99595d4540000e28067e93c662142e5aba18ed900e8f41b5f9c84952da34152baa813d1e1d851 0x3daa00b8879fdba900)) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 18 6 (fun k => (pickBlockF k 1 0x76548893c86978693c12179201300000485a000012043085380000620e0000000002414e48d0e1b523494a1a5a00000d15a084f1d85a00000e029604e4d4520007d234b00000000008066203e34579d85e4892d8239484cd224386958d15612d4a1c521254800003e4a119396e0f9b84c4e132202e1215a104c3293920230c4a0e24e468e5b82e4850dda52600e03838 0xc9284852c000076158c8294812d2233900640000)) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 73 21 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 73 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => (pickBlockF k 1 0x3000030002000002130000000102010003000050252200000000d00002303200 0x30e02010)) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 73 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 73 → node i = true :=
  (joinChecks (certBlock block0) (certBlock block1))
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 73) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape26

namespace Shape26Images
def records : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 0xfc0f40ec0e40dc0d40cc0c40bc0b40ac0a409c09408c08407c07406c06405c05404c04403c03402c02401c01400c0040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape26.lower (by decide +kernel)
end Shape26Images

namespace Shape27

def m : Nat := 0xcccccccccccccccc
def g : Nat := 0x404440444044c
def stock : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def cuts : List ReplayBound := [priceEntry tableWord 0xc0c0c0c0c0c0c0c 6, priceEntry tableWord 0xcc00cc00cc00cc 6, priceEntry tableWord 0xcccc0000cccc 5, priceEntry tableWord 0xcccc00000000cccc 7, priceEntry tableWord 0xcccccccc00000000 5, priceEntry tableWord 0x4444444488888888 7, priceEntry tableWord 0x4444888844448888 7, priceEntry tableWord 0x4444444444444444 5, priceEntry tableWord 0xcccc0000cccc0000 5, priceEntry tableWord 0x4444000044440000 4, priceEntry tableWord 0xcccccccc 5, priceEntry tableWord 0x4444444400000000 4, priceEntry tableWord 0x4488448844884488 5, priceEntry tableWord 0xcccc 4, priceEntry tableWord 0xc0c0c0c00c0c0c0c 5, priceEntry tableWord 0x4848484848484848 5, priceEntry tableWord 0x408040804080408 4, priceEntry tableWord 0xcc00cc0000cc00cc 5, priceEntry tableWord 0xc0c00c0c 4, priceEntry tableWord 0x48004800480048 4, priceEntry tableWord 0xc000c0000c000c 4, priceEntry tableWord 0xc0c000000c0c 4, priceEntry tableWord 0xc00000c0c00000c 4, priceEntry tableWord 0xcc00000000cc 4, priceEntry tableWord 0xc000c00000c000c 4, priceEntry tableWord 0xc0000c00c0000c 4, priceEntry tableWord 0x404040408080808 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => 0x5f161020b080008fcc0438002240060e0400c0a50015260c3840400380044c0820600180040071004004800060184040031b) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x3fb27f0f002e3058008664d3ca5ca007c228dbf454006e00be104febf3c95797d1d2d7506d5c0e036f8063576b00fbe1d4f17c00e100d2497e71d1245317c893 0xa69eff4c0c00174890ac6c00c6d9a39d80050f65ea00b535dc336660431633abd50c649075006fdf00ce49003f926cdb44f0e7c059c02adf8b9500d64000ff00) (pickBlockF k 3 0x92d5cd983502e192a0712ffef0a582541cce00a6474254007370b878001d3dd98f002d0568c7420d00a3350063196a5abc0c009d7b28349fea25000034477a10 0x5000d746008c))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 19 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x99279048ce0d2996a5300000340c1f9275ab49000013c904f5224f23904464084fa2921cdb6c1d0307a97164b04883f0227c000000629000009d488d4d4a0c11c225c7f4732248cc92655a4232048e093a0d2fc192b886a47c092e41f58a49c3484204f9fc1bc1c528325e000020c93e004e912673ad219a28000004e0580000008a70a02491486e88e5c4a73092487284221021d2943a42 0x878a722d0e45259f124144b800003012141827b9465684d19ca1000009169611145212e4894b9105ec690ae49901351c329c00000b51cb1a4e2349d224be0da928a4983246a00f99d2f4182f26268fd145852e44142b36a400001852641a57000001049c201380000a548914539fc9b96b5e9109710d0a0c15dfb43144981093a1da1b3452af466ce938000004459478a400002282700000) (pickBlockF k 3 0x870652204ea898a5238590c002d042229c3842834a43f14a01243825e716874e8e60d2f53b5ea5691220cc000055a4e028a2e24fabc1f0000063685224fc04af3845300001828ccf92e211418448800001402733c53506870696e1da9e014200001380d2ada10000070084c4d24191c8001f64469709780000032413e4984653a4411a4024874652205c000000000a74a7228ce4427b714c 0x2691c00000882bd0e4c800004894f))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 198 57 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 198 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x2a0c000000040001090014000004009686004660000210100080a1100480180000000080c018060 0x1002010020000400006608881200001080011434a000030000018a0084c020144100402000130000) (pickBlockF k 3 0x1906300403614014000028000018000000a00803000a224c440000000000b0001000200880010140 0xc02))) i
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

end Shape27

namespace Shape27Images
def records : List (Nat × Nat) := [(0xcccccccccccccccc, 0xffe000efa000df6000cf2000bee000aea0009e60008e20007de0006da0005d60004d20003ce0002ca0001c60000c2000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape27.lower (by decide +kernel)
end Shape27Images

namespace Shape28

def m : Nat := 0xf0f0f0f00f0f0f0f
def g : Nat := 0x1010500507070f
def stock : List Nat := [0x5050505005050505, 0x3030303003030303, 0xf0f0f0f, 0xf000f0000f000f, 0xf0f000000f0f]
def cuts : List ReplayBound := [priceEntry tableWord 0x3030303003030303 5, priceEntry tableWord 0xf0f000000f0f 5, priceEntry tableWord 0xf0f0f0f 5, priceEntry tableWord 0xf0f00f0f0000 6, priceEntry tableWord 0xf000f00f000f00 6, priceEntry tableWord 0x303030300c0c0c0c 6, priceEntry tableWord 0x5050a0a005050a0a 6, priceEntry tableWord 0x50a050a0050a050a 6, priceEntry tableWord 0x6060606006060606 6, priceEntry tableWord 0x9090909009090909 6, priceEntry tableWord 0xa050a0500a050a05 6, priceEntry tableWord 0xa0a050500a0a0505 6, priceEntry tableWord 0xc0c0c0c003030303 6, priceEntry tableWord 0xc0c0c0c00c0c0c0c 5, priceEntry tableWord 0xf000f000000f000f 6, priceEntry tableWord 0xf000f0000f000f00 5, priceEntry tableWord 0xf0f0000000000f0f 6, priceEntry tableWord 0x5050505005050505 5, priceEntry tableWord 0xa0a0a0a00a0a0a0a 5, priceEntry tableWord 0xf0f000000f0f0000 5]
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
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x9a00) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x3e0) i
def forest := unpackIndexedForestF stateCodes 5
def address := addressOf 0 5 1 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 5 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 5 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 5 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 5) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape28

namespace Shape28Images
def records : List (Nat × Nat) := [(0xf0f0f0f00f0f0f0f, 0xffef7c104104df6d74104104beeb6c1041049e69641041041041046da6581041044d24501041042ca2481041040c2040), (0xff0000ffff0000ff, 0xffef7c208208efae782082087de75c2082086da6582082082082089e69642082088e28602082081c61442082080c2040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape28.lower (by decide +kernel)
end Shape28Images

namespace Shape29

def m : Nat := 0xf0f0f0f0f0f0f0f0
def g : Nat := 0x10105010703070
def stock : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def cuts : List ReplayBound := [priceEntry tableWord 0xf0f00000f0f00000 7, priceEntry tableWord 0xf000f000f000f000 5, priceEntry tableWord 0xf0f0f0f000000000 5, priceEntry tableWord 0x3030303030303030 5, priceEntry tableWord 0x5050505050505050 5, priceEntry tableWord 0xa050a050a050a050 6, priceEntry tableWord 0xf000f000f000f0 5, priceEntry tableWord 0xc0c0c0c030303030 6, priceEntry tableWord 0x3000300030003000 4, priceEntry tableWord 0xf0f0f0f0 5, priceEntry tableWord 0x5050505000000000 4, priceEntry tableWord 0x6060606060606060 5, priceEntry tableWord 0xf0f00000f0f0 4, priceEntry tableWord 0x30c030c030c030c0 5, priceEntry tableWord 0x50505050a0a0a0a0 5, priceEntry tableWord 0xf000f0f000f000 5, priceEntry tableWord 0xf00000000000f0 4, priceEntry tableWord 0x5000a0005000a0 4, priceEntry tableWord 0xf00000f0 4, priceEntry tableWord 0x3000003030000030 4, priceEntry tableWord 0x3030c0c0 4, priceEntry tableWord 0x5050000050500000 4, priceEntry tableWord 0xf0f00000 4, priceEntry tableWord 0x3030000030300000 4, priceEntry tableWord 0x5050000000005050 4, priceEntry tableWord 0xf000000000f0 4, priceEntry tableWord 0xf0f0f0f00000 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xd7361e012c0f10120d13000702030a0006170a0103000203080c00090004300c000300010d020e1b07140123000504) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0x796022276e5e4fb000bd00cf0dd4eb9cc386b100fb7a6e95004f000cd904008c184f00740000cea4c4e48b64c0738fcc5b71e56ecb370044338e00b747184767 (pickBlockF k 2 0xafbde7058900cd0752345d001d79d5f5a81f4ed2460b000df37709ed6b3aca46b5635b48980000a605272344c249f0d700f5572d45ecb610fa31b685cf9ab6de 0x480065f5a16f40e7e0fd12008e751a00e61efc76c286b6c54a00b64f6a2300e61f3d006253))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 19 6 (fun k => (pickBlockF k 1 0x1009c0e13a4829218187d47e6ad418230494530000020d2c00000aa5c7346f30d25cc11a6a37184686916041a1800002e068f052d592f3e15c000000ed2c0000190246447ee6d1c000008a6c7304e69140000039a330000000001cd1fccc5007686af5808c2e3e233234b8e690dcc15be23b73096c88ec1c121802c7306ee68ec0000268377c47ee610c000049a5e230a03e0fc38919fa45 (pickBlockF k 2 0xe266ae97219a73984f7308e00000389dbe25c1d24930d4d941200000292560007c8d283e250232b8e691dcc19bea336749d2714800003e2376f6a240d487c19b983b7c6a05c8d285aa2e3487d46efa8eda63022560208a60000000001b8343408020d1dcc17a512829246da9b25c921a14c0000088970f80a39b437c6b8e6d3c39199a452570b803142009e322330768ef050de0098ea5e 0x834f000002a9b022304925f7849c300d0563005a5e440b83e0ec000034b607349ee692c000003b4f3f49a40d09cc1fb22371209c1c8ec7c1b8eb5e00000d3140463033c510c8a400001cda59a04c7c6a2000009c1a4935e))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 165 48 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 165 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 1 0x2ce0480a7014010180560040004240040100c0f0000000000000000000110040004073000000182 (pickBlockF k 2 0x80000000000946000000180120180029420018004a4a54800000820b3c23030e000d85780020498b 0x6030a52b0e1600140001079c143a625044091800038007))) i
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

end Shape29

namespace Shape29Images
def records : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 0xffef7c000000df6d74000000beeb6c0000009e69640000007de75c0000005d65540000003ce34c0000001c6144000000), (0xff00ff00ff00ff00, 0xffef7c000000efae780000007de75c0000006da658000000beeb6c000000aeaa680000003ce34c0000002ca248000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape29.lower (by decide +kernel)
end Shape29Images

namespace Shape30

def m : Nat := 0xffff00000000ffff
def g : Nat := 0x11700000000377f
def stock : List Nat := [0x5555000000005555, 0x3333000000003333, 0xf0f000000000f0f, 0xff0000000000ff, 0xffff]
def cuts : List ReplayBound := [priceEntry tableWord 0xf0f000000000f0f 7, priceEntry tableWord 0x5555000000005555 7, priceEntry tableWord 0xcccc00000000cccc 7, priceEntry tableWord 0xff0000000000ff 7, priceEntry tableWord 0xffff000000000000 7, priceEntry tableWord 0xff0000000000ff00 5, priceEntry tableWord 0xaaaa00000000aaaa 5, priceEntry tableWord 0x3333000000003333 5, priceEntry tableWord 0xf0f000000000f0f0 5, priceEntry tableWord 0xcc3300000000cc33 6, priceEntry tableWord 0xf0f0000000000f0f 6, priceEntry tableWord 0xffff 5, priceEntry tableWord 0xf00000000000f0 4, priceEntry tableWord 0xaaaa000000005555 6, priceEntry tableWord 0x5500000000005500 4, priceEntry tableWord 0xc3c300000000c3c3 6, priceEntry tableWord 0xaa0000000000aa 4, priceEntry tableWord 0x9999000000009999 6, priceEntry tableWord 0xff000000000000ff 6, priceEntry tableWord 0xcccc 4, priceEntry tableWord 0x3333000000000000 4, priceEntry tableWord 0xf00000000000f00 4, priceEntry tableWord 0x4444000000004444 4, priceEntry tableWord 0x5050000000005050 4, priceEntry tableWord 0xa0a000000000a0a 4, priceEntry tableWord 0xc0c000000000c0c 4, priceEntry tableWord 0xf0f000000000000 4, priceEntry tableWord 0x5555000000000000 4, priceEntry tableWord 0xcc0000000000cc 4, priceEntry tableWord 0xff000000000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x765a3889422404c30483170091140003912410981c014000b24900200e00004610e1012512860002c8) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0x69ffefdb2ba153c7c8d400f9232f66de57232405fae400008652c0e00000b34af8bb742f70532e5ab700b19400cfe64934bb24344144976500f088521473b39c (pickBlockF k 2 0xa7c2f46a180ef0d8cda000dcc3f0835231bc5a9900000300f3b0d70057ad00b12700374ed06646d8a6fd36b0efad9e10228a4976d73f1c535478790700599216 0x14586fd541577e63b3b0d2b66e14473201b67035000002cbb9df44005e0c5c29006660c0cb007fc300fce8fa0000687f0074c70010d729264dab52c00cdd00d9))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 19 6 (fun k => (pickBlockF k 1 0x3c02a1a91ea12f46562c02867851ded2946262c069e0a54c00000294b0102af0511eca282a522d2a430095f129bd95c8c6a2304a40000000000b2d9444ee89aebb94a000000000270a2ab15cbe4dd38572891dbb8177b02c0a4a5ecaf3e95cc04760000289a2bb815000015097206298093eb02505a949c12e602437728cf6549c1b04324a000010c4f83412e002fbeac473581d6b06013b (pickBlockF k 2 0x9c2bd029061dae3d9628628d0248ce12482a5ea804d8048c00005f362774a4bc175601ac31527b4c478d46f894bd95d0000000000ec2e80000184a40ad2a71b0800000a6b81a09c0000512493808a00001dca3aaa5a3829303179dda93b9523c6961a91a30b11e017a825338574489c8ea5a346a6ee57a7c224315e59289384f87d28ab13c818a54452599b602a4a000010cd4ec12e31b5a 0x3e1a4a60521c613e8c2dcef17e04a09e146552acc695a4a2a82c5f184bd5158405a982a46be4c402549eda93a35000000000021a2fc3132814a6b2051ecaa80000a848a784fb0027d425d0000138058c1285d855812a60000218a54e5610000016570491c9f85d00000000028891ce155000010cd2c74ab000008128602579ecb71d350376acf6d8b000f87250a84aa38110000060037))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 192 55 shifts tags
def states := dagTraceF m stock 9 forest
def reference := checkedAddress 192 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => (pickBlockF k 1 0x1021110110002240107000002120004001002022001000102100020200000102 (pickBlockF k 2 0x20372000200102b100000020020000001002111000215112b021080211300302 0x1121227000002130001000004010020b1023000200110020216071300202))) i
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
theorem block2 : treeBlockF 140 192 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 192 → node i = true :=
  (joinChecks (certBlock block0) (joinChecks (certBlock block1) (certBlock block2)))
theorem lower : LowerBin m stock g 10 :=
  lowerFromAddresses (forest := forest) (fuel := 9) (count := 192) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape30

namespace Shape30Images
def records : List (Nat × Nat) := [(0xffff00000000ffff, 0xffef7cefae78df6d74cf2c704104104104104104104104104104104104104104104104103ce34c2ca2481c61440c2040)]
def data := transportedBounds tableWord 10 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape30.lower (by decide +kernel)
end Shape30Images

namespace Through5
def data : List ReplayBound := ((((Shape15Images.data ++ Shape16Images.data) ++ (Shape17Images.data ++ Shape18Images.data)) ++ ((Shape19Images.data ++ Shape20Images.data) ++ (Shape21Images.data ++ Shape22Images.data))) ++ (((Shape23Images.data ++ Shape24Images.data) ++ (Shape25Images.data ++ Shape26Images.data)) ++ ((Shape27Images.data ++ Shape28Images.data) ++ (Shape29Images.data ++ (Shape30Images.data ++ Through4.data)))))
theorem sound : KnownBin data := (joinBounds (joinBounds (joinBounds (joinBounds Shape15Images.sound Shape16Images.sound) (joinBounds Shape17Images.sound Shape18Images.sound)) (joinBounds (joinBounds Shape19Images.sound Shape20Images.sound) (joinBounds Shape21Images.sound Shape22Images.sound))) (joinBounds (joinBounds (joinBounds Shape23Images.sound Shape24Images.sound) (joinBounds Shape25Images.sound Shape26Images.sound)) (joinBounds (joinBounds Shape27Images.sound Shape28Images.sound) (joinBounds Shape29Images.sound (joinBounds Shape30Images.sound Through4.sound)))))
end Through5

namespace Root

def m : Nat := 0xffffffffffffffff
def g : Nat := 0x11717571577377f
def stock : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def cuts : List ReplayBound := [priceEntry tableWord 0xffff0000ffff0000 10, priceEntry tableWord 0xffffffff00000000 10, priceEntry tableWord 0xcccccccccccccccc 9, priceEntry tableWord 0xf0f0f0f0f0f0f0f0 9, priceEntry tableWord 0xff00ff00ff00ff00 9, priceEntry tableWord 0xff00ff00ff00ff 8, priceEntry tableWord 0xf0f0f0f0f0f0f0f 8, priceEntry tableWord 0xaaaaaaaaaaaaaaaa 8, priceEntry tableWord 0xffff0000ffff 8, priceEntry tableWord 0x5555555555555555 8, priceEntry tableWord 0xffffffff 8, priceEntry tableWord 0x55555555aaaaaaaa 10, priceEntry tableWord 0x6666666666666666 9, priceEntry tableWord 0x5555000055550000 7, priceEntry tableWord 0xff00ff0000ff00ff 10, priceEntry tableWord 0x5555aaaa5555aaaa 10, priceEntry tableWord 0x5555555500000000 7, priceEntry tableWord 0x3333333333333333 6, priceEntry tableWord 0xf0f00f0ff0f00f0f 10, priceEntry tableWord 0xc0c0c0c0c0c0c0c 6, priceEntry tableWord 0x3300330033003300 5, priceEntry tableWord 0xf0ff0f00f0ff0f0 9, priceEntry tableWord 0xff00ffff00ff00 9, priceEntry tableWord 0x3030303030303030 5, priceEntry tableWord 0xcc00cc00cc00cc 6, priceEntry tableWord 0xffff00000000ffff 10, priceEntry tableWord 0x3333cccc3333cccc 8, priceEntry tableWord 0x3333333300000000 5, priceEntry tableWord 0x3333000033330000 5, priceEntry tableWord 0xaa000000aa 4, priceEntry tableWord 0xffff000000000000 7, priceEntry tableWord 0x50505050a0a0a0a 7, priceEntry tableWord 0xa0a0a0a 4, priceEntry tableWord 0xcccc 4, priceEntry tableWord 0xff00ff00ff00ff0 8, priceEntry tableWord 0xff00ff0000000000 7, priceEntry tableWord 0xff000000ff000000 5, priceEntry tableWord 0xffff 5, priceEntry tableWord 0xf0f00000f0f00000 7, priceEntry tableWord 0x5500aa005500aa 7, priceEntry tableWord 0x3333000000000000 4, priceEntry tableWord 0xf0f0f0f000000000 5, priceEntry tableWord 0xf0000f00f0000f 7, priceEntry tableWord 0xaaaaaaaa 5, priceEntry tableWord 0xf000f00000f000f 7, priceEntry tableWord 0xaaaa0000aaaa 5, priceEntry tableWord 0xffffffff0000 8, priceEntry tableWord 0x5050505050505050 5, priceEntry tableWord 0xff000000ff 5, priceEntry tableWord 0x4444444444444444 5, priceEntry tableWord 0x3000300030003000 4, priceEntry tableWord 0xcccc0000cccc0000 5, priceEntry tableWord 0xf0f0f0f 5, priceEntry tableWord 0xcccccccc00000000 5, priceEntry tableWord 0xff00000000ff 7, priceEntry tableWord 0x5500550055005500 5, priceEntry tableWord 0xcc330000cc330000 6, priceEntry tableWord 0xf0f00f0f 7, priceEntry tableWord 0x4444888844448888 7, priceEntry tableWord 0xa0a0a0a0a0a0a0a 5, priceEntry tableWord 0x4444444488888888 7, priceEntry tableWord 0x5050505000000000 4, priceEntry tableWord 0xaa00aa00aa00aa 5, priceEntry tableWord 0xf0000000f00000 4, priceEntry tableWord 0xc3c3c3c300000000 6, priceEntry tableWord 0xf0f0f0f00000000 5, priceEntry tableWord 0x3300330000000000 4, priceEntry tableWord 0xff0000000000 4, priceEntry tableWord 0x4444444400000000 4, priceEntry tableWord 0xff000000ff0000 5, priceEntry tableWord 0x5500000055000000 4, priceEntry tableWord 0x3030000030300000 4, priceEntry tableWord 0x4444000044440000 4, priceEntry tableWord 0xf000f0000000000 4, priceEntry tableWord 0xf000f000f000f000 5, priceEntry tableWord 0xcccc00000000cccc 7, priceEntry tableWord 0xff0000000000ff 7, priceEntry tableWord 0xcccccccc 5, priceEntry tableWord 0xf0f00000 4, priceEntry tableWord 0x1818181818181818 6, priceEntry tableWord 0xf0f000000000f0f 7, priceEntry tableWord 0xcccc0000cccc 5, priceEntry tableWord 0x1188118811881188 6, priceEntry tableWord 0xa050a050a050a050 6, priceEntry tableWord 0xa500a500a500a500 6, priceEntry tableWord 0x5500550000000000 4, priceEntry tableWord 0xaa55aa5500000000 6, priceEntry tableWord 0xa5a50000a5a50000 6, priceEntry tableWord 0x3000003030000030 4, priceEntry tableWord 0xff000000ff00 5, priceEntry tableWord 0xf0f0f0f0 5, priceEntry tableWord 0x3030000003030000 4, priceEntry tableWord 0xc0c0c0c030303030 6, priceEntry tableWord 0xcc003300cc003300 6, priceEntry tableWord 0xff000000000000 4, priceEntry tableWord 0xaaaa000055550000 6, priceEntry tableWord 0xaaaa555500000000 6, priceEntry tableWord 0xf000f000f000f00 5, priceEntry tableWord 0xffff0000 5, priceEntry tableWord 0x6060606060606060 5, priceEntry tableWord 0x1111111188888888 6, priceEntry tableWord 0x5050000050500000 4, priceEntry tableWord 0xf000f000f000f0 5, priceEntry tableWord 0x1111888811118888 6, priceEntry tableWord 0x33330000cccc 5, priceEntry tableWord 0x5a005a005a005a 5, priceEntry tableWord 0x50a050a050a050a 5, priceEntry tableWord 0x1212484812124848 6, priceEntry tableWord 0x3333cccc 5, priceEntry tableWord 0x5050a0a05050a0a 5, priceEntry tableWord 0x33000000cc00 4, priceEntry tableWord 0x55005500aa00aa 5, priceEntry tableWord 0x2828282828282828 5, priceEntry tableWord 0xf0f00000f0f0000 5, priceEntry tableWord 0x330000cc330000cc 6, priceEntry tableWord 0x1122112244884488 6, priceEntry tableWord 0xffff00000000 5, priceEntry tableWord 0x55aa55aa55aa55aa 8, priceEntry tableWord 0x5a5a5a5a5a5a5a5a 8, priceEntry tableWord 0x5a5a5a5a 5, priceEntry tableWord 0xf0f000000000000 4, priceEntry tableWord 0x9999999999999999 8, priceEntry tableWord 0x48004800480048 4, priceEntry tableWord 0x4848484848484848 5, priceEntry tableWord 0xcc0000cc 4, priceEntry tableWord 0x2222222288888888 5, priceEntry tableWord 0x2288228822882288 5, priceEntry tableWord 0xff00ff00000000 5, priceEntry tableWord 0x408040804080408 4, priceEntry tableWord 0x6600006666000066 6, priceEntry tableWord 0xff0000ff 5, priceEntry tableWord 0x55aa000055aa 5, priceEntry tableWord 0xc000c0000c000c 4, priceEntry tableWord 0xa00aa00aa00aa00a 5, priceEntry tableWord 0x303030300c0c0c0c 6, priceEntry tableWord 0xc0c0c0c00c0c0c0c 5, priceEntry tableWord 0x4488448844884488 5, priceEntry tableWord 0xa0a00a0aa0a00a0a 5, priceEntry tableWord 0xaa00aa0000aa00aa 5, priceEntry tableWord 0xcc0000cccc0000cc 5, priceEntry tableWord 0xc0c000000c0c 4, priceEntry tableWord 0x3003c00c3003c00c 6, priceEntry tableWord 0x3300cc003300cc 5, priceEntry tableWord 0xc00000c0c00000c 4, priceEntry tableWord 0x2222888822228888 5, priceEntry tableWord 0x9009900990099009 6, priceEntry tableWord 0xf00ff00ff00ff00f 8, priceEntry tableWord 0xf0f00000f0f000 5, priceEntry tableWord 0xf000f00f000f000 5, priceEntry tableWord 0x9090909009090909 6, priceEntry tableWord 0xc0c00c0c 4, priceEntry tableWord 0xcc00000000cc 4, priceEntry tableWord 0xc0000c00c0000c 4, priceEntry tableWord 0x30303030c0c0c0c 5, priceEntry tableWord 0x30033003c00cc00c 6, priceEntry tableWord 0x9900009999000099 6, priceEntry tableWord 0xcc00cc0000cc00cc 5, priceEntry tableWord 0xff0000ffff0000ff 8, priceEntry tableWord 0xcccc3333cccc3333 8, priceEntry tableWord 0xcccccccc33333333 8, priceEntry tableWord 0x3c3c3c3c 5, priceEntry tableWord 0xff00ff00 4, priceEntry tableWord 0xf0f00000f0f0 4, priceEntry tableWord 0xc000c00000c000c 4, priceEntry tableWord 0x4141414182828282 6, priceEntry tableWord 0x6060606006060606 6, priceEntry tableWord 0x9090090990900909 6, priceEntry tableWord 0x9900990000990099 6, priceEntry tableWord 0xc3c30000 4, priceEntry tableWord 0xf00ff00f 5, priceEntry tableWord 0xcc3300000000 4, priceEntry tableWord 0xf00f0000f00f 5, priceEntry tableWord 0xf000f0000f000f 5, priceEntry tableWord 0xa050a0500a050a05 6, priceEntry tableWord 0xf0f0f0f00f0f0f0f 8, priceEntry tableWord 0x33cc33cc33cc33cc 8, priceEntry tableWord 0x3c3c3c3c3c3c3c3c 8, priceEntry tableWord 0xa50000a5a50000a5 6, priceEntry tableWord 0xc0c00c0cc0c00c0c 5, priceEntry tableWord 0xf00000f0f00000f0 5, priceEntry tableWord 0x3030c0c0 4, priceEntry tableWord 0xa0a05050 4, priceEntry tableWord 0x606000006060 3, priceEntry tableWord 0xaa0000005500 4, priceEntry tableWord 0x66006666006600 6, priceEntry tableWord 0xa0000a00a0000a 4, priceEntry tableWord 0xc0300000c03000 4, priceEntry tableWord 0xf000f0f000f000 5, priceEntry tableWord 0x606606006066060 6, priceEntry tableWord 0xa000a00000a000a 4, priceEntry tableWord 0xc000c0030003000 4, priceEntry tableWord 0xf00f0000f00f000 5, priceEntry tableWord 0x2222111188884444 6, priceEntry tableWord 0x2222888811114444 6, priceEntry tableWord 0x500a500a500a500a 6, priceEntry tableWord 0x5050a0a005050a0a 6, priceEntry tableWord 0x50a050a0050a050a 6, priceEntry tableWord 0x5a00005a5a00005a 6, priceEntry tableWord 0xcc00cc0033003300 5, priceEntry tableWord 0xf000f0000f000f00 5, priceEntry tableWord 0x28282828 4, priceEntry tableWord 0x5555aaaa 5, priceEntry tableWord 0xf00000f0 4, priceEntry tableWord 0x228800002288 4, priceEntry tableWord 0x33cc000033cc 5, priceEntry tableWord 0x55550000aaaa 5, priceEntry tableWord 0xf0f000000f0f 5, priceEntry tableWord 0x3300cc3300cc00 6, priceEntry tableWord 0x5a005a5a005a00 6, priceEntry tableWord 0xf00000000000f0 4, priceEntry tableWord 0x30330300c0cc0c0 6, priceEntry tableWord 0x50a50a0050a50a0 6, priceEntry tableWord 0x2040204020402040 4, priceEntry tableWord 0x2400240024002400 4, priceEntry tableWord 0x4848484812121212 6, priceEntry tableWord 0x5555000000000000 4, priceEntry tableWord 0x6600660066006600 5, priceEntry tableWord 0xaa0000aa55000055 6, priceEntry tableWord 0x44448888 4, priceEntry tableWord 0x444400008888 4, priceEntry tableWord 0x5000a0005000a0 4, priceEntry tableWord 0x5500aa00000000 4, priceEntry tableWord 0xf00000f0f00000f 5, priceEntry tableWord 0x3300003333000033 5, priceEntry tableWord 0x4411882244118822 6, priceEntry tableWord 0x4488112244881122 6, priceEntry tableWord 0x5500000000005500 4, priceEntry tableWord 0x55000055aa0000aa 6, priceEntry tableWord 0xa0a050500a0a0505 6, priceEntry tableWord 0xa0a05050a0a05050 5, priceEntry tableWord 0xaa00aa0055005500 5, priceEntry tableWord 0xc0c03030c0c03030 5, priceEntry tableWord 0xcc000033cc000033 6]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 21 (pickBlockF k 10 (pickBlockF k 5 (pickBlockF k 2 (pickBlockF k 1 0x2020103010500120001000700050c09060a09110017010102020a020200030004010001010e01000105030a04020107010006011701000104010603011c0701 0x19000e2400080403010200020f000301020701020000050101040700020e01010001001103000701040100030005010d0000030f040000011400070002010000) (pickBlockF k 3 0x8020d041707090000000802040f010706000209060c07082801120500100f020c0802040203000300230307000301090009022002030e01040700010d0a0311 (pickBlockF k 4 0x1030e050203000000050600060811040600160104002c00001d17000417020204101f0600040700080505060a0c01010a01010101030b0a110106070b060401 0x2000c0009111d01071e05040007000206020006022e01000d0000060101020400000b00070b01110102070c0104060f150907010a070101150704000a050200))) (pickBlockF k 7 (pickBlockF k 6 0xc0019011f000f0f00050303060301010012000105060803010404030006080802010800000000001100010d010b0405150004010006110f00000a0900240002 0x70c0400010d00010409060306000000000b00021219040f070b06040101260003050000012400030102160d0002041c030020020200001c031b021003160000) (pickBlockF k 8 0x5708010002070306010103350104021604010c0201020b00000104051a03050300120300030003000501050f320003161708000105000502080c0401000004 (pickBlockF k 9 0x150003100e03050c030a06010104090400020d00001b0301010108010102000100040409000c05002c07041c02010403041d0600040704030218060104030002 0x3000b042201020b0d000302060003022d0a060d000704000a00120c080e011e02030c0101190a06050703030707080012010300021e01110001010105000001)))) (pickBlockF k 15 (pickBlockF k 12 (pickBlockF k 11 0x1f080000020509190010011000010502001f0c0f000100020105080704000a140102033609091e021b07190200090018330003021a0801140107042e25110d00 0x3020304010400020d03020005001d010d1803090003080903000002050800040614000211012301020e0500020d0200020200000007010000050105010700) (pickBlockF k 13 0x330b1c04000b020006011502023a00001514000413010000010616020012250c00121832040006000001050300020a01110200080230000400002a0001001e1b (pickBlockF k 14 0x100000105000b06010611010000060000040055000500010400041500011e0307100b000600030e2a0704000001090002151203010502140300010009120100 0x71403000706110223000b01040704041500002a02050a0300000006370007080d0301080c00010014080401040d002c04092001091303030209000205000600))) (pickBlockF k 18 (pickBlockF k 16 0x11140a1805081305010300082f0c010103072a00081f200119130710010a0502050003000c2c0b15000314160000050011000301020217001101030400010201 (pickBlockF k 17 0xd0313040207060405050b0003000e000c08100e06081c060a0509110302132601021902000118000002010c0411060101020a05030007040607000002020100 0x70414053709030002640b0008060a000603040200010e160c07080a0a1c0704010728040000010000010b050016003e050100050301072b15000b160b1f0706)) (pickBlockF k 19 0x12000601000a460215000407040102001208000001040250380113010f3a0021082900442104090b0505260501020c080500090e001104070f11091109020b0d (pickBlockF k 20 0x80106030003000117032e0405140406010302080f0a0a2b0d00080224061b09131a0025560309051400090202000f0e000134060602050006410100000f0402 0x4060e1a020b150600031c2900240300273c2d0222020809020902190204000909210711032106070201011410010012050a1e010101001d0001010000050401))))) (pickBlockF k 31 (pickBlockF k 26 (pickBlockF k 23 (pickBlockF k 22 0x1073305000200392800140c06030106000200000f340f0304000c000f002100071c0700042e093a002a0b0600020900000a00091e000b2b3300010501021902 0x1108030302130000100303070614140804000e0605010a08050b26000102410732480e001300000001020014000c3b030b000503093c040b0018100406040003) (pickBlockF k 24 0x220003804200209010010110b0630070c02060701030602270903020d010402062a05020d030b0c00010e13000e0201170200060034020700010b002f020100 (pickBlockF k 25 0x6021d010002061f0d01060006130c1008000f16010207180c00330304020a010a0d011c1504012a040606160000050503010102100500311705000700010300 0xa020d0d011c0300183912020c00070104081404190b05080301020401001a11040a0602020300003202230b120502070a11062800041c000c000704041e0634))) (pickBlockF k 28 (pickBlockF k 27 0xa0b00072522061c08061e0206040d0901220002092c020400010e0110050135030e0100050a0200000b0511030311070203081800060b0004060119030805 0x1010e030f0f2900000a050705000805340d04010226030000000d13033c0001000f171f04010915050502120f0c020809010009000905110d03020009010203) (pickBlockF k 29 0xb0000070e000514131e0a05280d0012004800071a0400090d0606090a160029370017250c0813000601183f060a1517020008000600010e0007301d02040116 (pickBlockF k 30 0x80a0e060a03190e060a031c17000117000104170b0005120702010b04002a270d28210e0600000003100a0702104116000a0101061f080400001c000e000e01 0x615002307300003071b031f002604020013000b00030301080108010500110e1603040005010006060e0638010b02013300010009085306001c05001a010002)))) (pickBlockF k 36 (pickBlockF k 33 (pickBlockF k 32 0x40412070f02120b0e000b010802131b000d3410090702000d0712001941080005020101010f040b081d012c1b0e030411043c08190200340307020101040b02 0x602201e130a340411022100010050000101253003000002440a101d000007300d140c01070100031301040a002a0408131a120c02241c060619020409000804) (pickBlockF k 34 0xf1200000a04080d0003000111341447120d02590046650c1c0120060f0206000803081504000408000a01021100000d0e034901070a0a010841190907061945 (pickBlockF k 35 0x30906160169009c1e2e091b132c0e0c10092219000d0e0010010319060400000724020703160d007d024a001a1f09071305021f130207460122000001061101 0x29450b0c002e041001011203020c029e19212a710a02130004001c0f0500041e002c270000140216034c0c091d0a001200000e03020b02070a3e0c10003a0d00))) (pickBlockF k 39 (pickBlockF k 37 0xa050007272800191404040761120e480f4200072a1b0a071f38070608000504060301040e0414010b370e0107131d000300060215093e3518066a08060b0268 (pickBlockF k 38 0x20a0b291a0213004d0208000203000c300b0888081e0905022e0705084601001a07040308340d0b002c011a020a0b08052001050500070220182d010a090f04 0x1b1f2a022f0b2221020601070507060120000201000009380c000003003e010040070a1f00070500290c510000060400000e2e02120e44000609290d25010e16)) (pickBlockF k 40 0x3b2d0105050000183c00183c100e010608071a080a030000020d0d142405001c16151c2a08260300070504040215020210410001111829061100000020140e (pickBlockF k 41 0xb0601000b05050c00030d0006100101076008030010020200120c1c03480b15091c070003081b090014038433001001221d0c3718054b1300050215000d013a 0xb001d38))))))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 70 (pickBlockF k 35 (pickBlockF k 17 (pickBlockF k 8 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x16824021e541ac8a016280074fe6fb7cc63c062a52099393c53e4f250bc74e66712c983742890000626000e865140e4a2153814d4c00739e9ba007406cba7b069248c6b69895281b 0x1680000a92638d42c14415052d97709586b43e000b2152d0016e6e09045c200430fdfa3503000001e0b1cd7401548018425151ed8866002ba00007580112f11dae12658698b540b8) (pickBlockF k 3 0x740c562320bbb000b649380bebc7e95556bc32000f60071304000009a897612269a8bc1265010f6480eb0108900000050aa7490c004832b5d222074bc8002a2a800dcb817801da66 0x40015c0e36021e8c81680134400b39972a145ab0da2d662e11e4e4da2178d754b75f27e36058005b4728896fd0220db61b0e14884a93440000006bbb934180000cca00532645281)) (pickBlockF k 6 (pickBlockF k 5 0x1f10db84f39244000000315e2fe472a0066d05304ca577e80560ae55801b02538b21e8de0d3e8220717251cac4004005c27768e1bc764816938265c801dced4e1a08cee2f0a9e000 0x3a83150246e2683a9d0d3ccba987d871f2c8230004c4a6800de40044b6c00db6804400b73918de8f44e00012186d8008e0f5d37c70fd46a713a00003c404f7129e456416a3cdf824) (pickBlockF k 7 0x3a36500d72a18c68200012c16f51f98800db231a59c087dbc9ac076b388de613c130007d07af800c17d001329b003652a232113ddcd144ac40ea54b80000397f23124bb25be05a3b 0x1e8a01a5b348fd00680d20864002fa5d9a490c80142802d9cd8ebe7a3a54ef92db293a00379d9028c1e2d5e450138ad6e3a140f9486f001f0cef9671613c1f72011e2004f1e992b1))) (pickBlockF k 12 (pickBlockF k 10 (pickBlockF k 9 0x47194000015acda6f4778d55af558aad46887a88560127306090136f89ce68d001403ad115aa046003182558e773b9d64ae618f0b0001923d6c916b00048050eab5702b4c1c82247 0x4b0f94864333e9eb00330c9467c00349b6821e3cc1cc10cac444fd4e06c2e277938cce813b199386c4b29528ad6e855947c003354a985b29deedd6a2c810973eb9150d3000a4fa88) (pickBlockF k 11 0x5680068714c2b83e567282ca0020300000900000180cf303f5f8770f8ec549b0d9394a66358ad94c84035cccd8248e494990000122e00900194000b27d20231e8d8000d72a5cca71 0x392c007aaf800006b0c496156705122341a8a16a1a2a37512092e9098a304dbfe000059af1306b3fbec1e00350196e6f14288b8ec07058b20d37835c69f3e824004926ab57200)) (pickBlockF k 14 (pickBlockF k 13 0x52274001e11945486b21801146f6b36d748d7e064183c5991c7af34d280e02f30195e022279c1c0d30030144fa07234561d06340361f3b02d642d67131786c1c9b03400210293ca6 0x3bc00010652cd1abc0023000e3240000088613a82e51003d85453279404e010ab91ea004c05480de490003637002fc623e6badd26f33e16800d90000016c00e001b00004b9d1a6a) (pickBlockF k 15 0x7b3401e3e2f18c94032e214b89271168fc3a758014c706a04dcadd1089496c1748601c820d0184a8d3fa34040f668014a9c41a7cc0007201888914caf1d42c6d9759b00763403cb5 (pickBlockF k 16 0x2785dd413618b94f00320017a871500070f85501d8e2e558c4da001580010005410572c460864e2a539801e4840037000bf2495df6b60d9017a3c5c1b43a0017a9960003f8019c00 0x2e0b4a400802f036c81ba2578564f1e49a0000000003506000000a11a2928487d14cec001bb9c3c9b23000d2db121dc1c1f0031d12a877aa16a2660b95f2754497c64b707350f000))))) (pickBlockF k 26 (pickBlockF k 21 (pickBlockF k 19 (pickBlockF k 18 0x1a3c030e821274e04b582709009629cdaa214d2005afc3c8000a001fa8d687930bcdf26430898ea4d3a3e800d57291410ad3980010002ca1ceafa0e001c0935033d62001fb61f8a2 0x563f5c4b434800ceb73b0c89ede00bd152fe768ee00fe000e042546893dfcf504278f4fa00289fa39443a4f821048942afc300490260732f1e0ea6c1242c5847878b07c3a264aabd) (pickBlockF k 20 0x782b02a5b129a890700a018900974800deda560019a5a00178000c301f40050233fc12c62da38001172a7c749918a082eab0012ca4d3358dd26006aa18c0da7380000ba1f1011a7c 0x76278281d7704122000a07c6042348f0405f21b389a28708a9ba4069b510c195887d868b00000700b6b940bc00778808eb62d800ce0063088009b4c9792ef200000847d0035954b7)) (pickBlockF k 23 (pickBlockF k 22 0x70dc9e66800169c0000000b42b3b000e70000064ab509b9c8903d001f4fd0cae8165714801c4560dae43400002646424091e876fd0018c3a413b92400006ca44fe5000001240f 0x1a2415a035680cac454a961367376a9c7e936f24d603d003700007001ac44a432060ccf30014900fe0532dd2002f80144c41540156c1411b4785c3019cf4302036cf04c1ab29f21a) (pickBlockF k 24 0x43ec00536911962915a330002d7f0984ebd1f13c165f4934906734db3ce09939b801e4a0a20538477600010ac209b1f41b063e9aa7c55830e604288011a273ea99ee7c25a400009 (pickBlockF k 25 0x380da3d1938c00c500089f47b61920007462050001e6e3f082044f3957c84312ec4c4c4685c00852802d122600120526649135bc2464a64d2f45a350e81a273b50e74332250ab4 0x6603cf4d3510b58a965d958d00561b24f46e3324db61865864001973335720066a7098bf28919d050448d55a000c34c0021129a560207889d244c788a98e9700201b48c000000088)))) (pickBlockF k 30 (pickBlockF k 28 (pickBlockF k 27 0x305a2001782c365e48a69e48d4381800082b33400571aa5400f569b61cee0790857eb4402a1aa00612297400003ad846354b2400885f2f0ba3e3a0b4000006800e275292a57400 0x7f3d800e3001ed803f5e191ba0047a11d2dc07b1cc2391a0d088315718c38c13c19c007105bdc92dd3d0906c8c2d3d03268289918e005e1bc94ca2eb8cd605798ec0045003e200fa) (pickBlockF k 29 0x690003e1d55401bc38738c0900018981e23637ae4e8c011b2cde342c3ac9c9c6b9b00000030a03e8a3e928ca783d0000081470686e0043801208a501a06c0047265f066592dd188c 0x6000000480c93000bb1f1adae393412c82922005800002d8002a006f37c5cb30038c182753afc84910009c46a200a21940352bf4ba9418850441e000bc00876a000366b4f254ea65)) (pickBlockF k 32 (pickBlockF k 31 0xc082507a0008476413f886eb6e0a400c75f9498cdd1f9a0003051001da16640109c95520acf05d1d361184a30abdb4713a2004ee84482830f359200faa7489e8c0e300265fac8 0x4a97c2a3e5e800b6af4013170db0e104c6282c27cc81500120ee0022994823b650dc001e0030d4cf2241b5f0301397d5e0075a488899179b93e7e6fa5078d52d3696eff0a96c24e5) (pickBlockF k 33 0x73990f0511a078ac10000b98e41558d8daa00020ce4dc05801faed4eb2c70b3102443ac905ac00e7b6a2c16a0039274f47c003d150e92986dde053698dc6003e800ae87278408400 (pickBlockF k 34 0x34915dc4c3c00cdaa9003ac54512e15972d8002094a305a0843e61309008c8456b2088d268310c619478005ab50035c56b15f32d6a000014de68b6b948c6fd1f98974392b09d2aad 0x518ec0074000009a000cbbdd8343106cfe202c1a94e5342ab59cee20b7cd42e04359963f4f06c44463426cca93573c07c477a2052ec512125062558bd4a2db0000072e9381b92c57)))))) (pickBlockF k 52 (pickBlockF k 43 (pickBlockF k 39 (pickBlockF k 37 (pickBlockF k 36 0x1e1f88c00000017c9b0029cf0cf49bb49400103e416d9128ec08ec0f8e536ad2daa8000007995fe79282511ca246a5d22646aa9010cb793dc5a0a758007e93721047af546979bac0 0x1b04938f8510499800568601c57313d090b566349ea4030ac5a0580b298a8d64db617cda02300b66c4b81de60000268ca574a9b99ae51f00156d12eb10f47c65001aa7f6fa503835) (pickBlockF k 38 0x14926664a339045e69a9400300005cc61f71280f4442a08d7cb444ac52e2b02178dc4a0e9e13aee270308aa4399f1b4983f3388ca25eafc0071513f1507305001c200520012400 0x70af400621803d30446d3607ef7208010aea0013570890dbf84aab028d400a071aec008a450d03461619d97c7979960d6bd34bdd1e943f00068b0493a4d4847f0587eb8729082074)) (pickBlockF k 41 (pickBlockF k 40 0x3a36c06004e8552a8f6180156040932484294a19522d27936c000264bacb2b310849e8ff1589590c46c29108f869bc834840000180000b0018a5303bc99c310daf048614d80038c7 0x1690daec11991c420732b54bcb46a1d888527e84d4afb001f8e400002fd5e236d8b400003cb3056c02d29496d20cbf13005631c200de6ebc40000212c8a25a000d5b62102b218082) (pickBlockF k 42 0x100005c926221c008f000083208283c00032681b01e6c003680aa82a12c14003d065d4d72b2007cf008821cc8363a344a376bba18c934523d2c935e87d68fa2406dc4e36c2198258 0x13056fd453798c000b2a4a0a67c809b496000751c61001ed8aac41304984e7b1a924005c3ec003a28119eaaf2c1cc0048000c17e5f1b36054556e188004310130a897170d462d6))) (pickBlockF k 47 (pickBlockF k 45 (pickBlockF k 44 0x1d000df569515c3665a8c48161b199fa4a358019c7b4b2fcf08c0b3d46458001cd24890006400f543305a40019a60de48800616c25151adc8766e92800c606a8836007537000a3 0x26321c6003701400006580042cc00250549d001a1ea0800001ba411d808bc001aa08304d43a10002219a8c009b5413cb00e0e93d522b2e3d1c6e07b248000073800d442140b9e420) (pickBlockF k 46 0xb15cf200002c5a4346c80c1469672c5d08e1c93936af1c801e00023945c4167b26978005000000bb2e234b200173e57a3154b6d760005ab030000f09924ee47a95c0e05d2f86eb9 0x690590c13cac4fa5d243300000491403c8f26af9acc10027502850000066007cb19f2a8300f446005e145de270880100ff181dd223a7a145529a5f80000370600934192e24040e1)) (pickBlockF k 49 (pickBlockF k 48 0x2b179f23c3aa8196d73c1ad9282420b95c9821b6126d04f1a8ac3c051817e3407000b253001ddd6ba44b685211350b858e335a24005a3f2cc661012bec886a4a2c572490ab8000dc 0x582a976bc1511400fe543d156d65595832d134994b400461bcc400542c0b035649101a0905b041c10311ec420b6e901ec1c0011cac00459d4fc825c3246a5d731b94e8b00101ac1d) (pickBlockF k 50 0x7b800bac1733295eae0b3f9dad97007d6cef720b5d2b7661497e027d28c00ca73a0c00967f1c51400779484800090544cc70036c004411add340067a5530b12905a004000000aea8 (pickBlockF k 51 0x3b9c19e04000017ecc352b4460018b0c005b69b80cc00718ec5a87339e1de6b528000cd66b36c4ca91004030cb61be4366f772e026db7a97904967a380b2cb001a5a2c81cb709a53 0x1437c521071b280c0211928eedc0031cc647492e0d8006d3bccaba2e1d000006c801a0006980040001e8896e810228d76e53305cb4413a9255a923e29136b9028e186007b2e8005a))))) (pickBlockF k 61 (pickBlockF k 56 (pickBlockF k 54 (pickBlockF k 53 0x7827c2c007410098cc07aadbc360e100b05f463208e00003dc48383d000765b2b000bc6f12a60b2154f824d2b425b8c008420175ba8e7e000c2e17c3f412df31bc00100001a40000 0x369a58a1d649dc1c4b33a44a6150003cce2716058acfb01264e4e5331b5044f341a000e641b29269a5a06c462714904006210b5cf6bb000b4d8340032972d20cab48ad11a9ec1a12) (pickBlockF k 55 0x73ad400703f898a860000f53a0000229d63a02900b8936984902957b311662a64a39ce80759a12cb12e800ec54673c0d86b000011ed90d94d9ca300234840062844ea0408b3c2ec2 0x2593458d05d3f8c47d23089e46e49bccc8ef000d9d0190019200d9272a9fee11d20528ec1d00026c537148a261310704e0045a592cf0041ac0075000bcfefb6386940c432a042c2c)) (pickBlockF k 58 (pickBlockF k 57 0x60820ec0523001180d51bb182ce06000883829a7800ac0ab4c00074f1d102621e969c4e13ba6000000a0116454019619a4b00044dc002993800894437800e1001c9f4422f2a50ced 0x49bbc16856580000001e1fc72505888c08573e0009a003c0b96e9b09274480054ac4aa9115814f8517d801f8eb69bbd22cb72160d28358ac50ea0523a046e62e069f61b3397d7237) (pickBlockF k 59 0x22bbd2e1f612e122570036040262b2dc2c0b3b84810d76e2806c6135b6d68c52000000db75800b602050013eff1d1c0ea650211c00a12a00172ce741816aea489cc005c1daa00000 (pickBlockF k 60 0x1a000f0005f154beb81622400ce492a8787210981baf14e29000007680140f5248a1907a0b0a8aaa40006d34e00b000ee0813800bae71d175be707eb4decf26d87c4cdc35148005d 0x37b5810c87731c00db092520032221f8067c49304da12061d1e4ae3585dc2e915000f07109b65bc0059b29002e23848282e6eaa800e227241a65f519a14eb429bb944c2690d47900)))) (pickBlockF k 65 (pickBlockF k 63 (pickBlockF k 62 0x82a800a7530000000643e0006b77099c674152ec12f569bbd62792637ca8422eb75ce4c4107018ff3d078d0004e3259ee517b4458ce0002834a30797d98af0c2f916863dbcdc474 0x180b0d2db3d1b0ec4d540010e805203968167704800066f801d6002fb154aaf329f5b46f759f8a28d413244e0000358a8e0708ddc2fa6c00126436629d5c8f7e0cd76300d9e9a814) (pickBlockF k 64 0x4d329144c1e9580c4e3732814ed54ad096e338175564d09bd5dc510024c00987d06dc4ba6e33dce0f0c045c6757f8e1247e003f144be57a516c0d0fbc9aa8b139ed6e1d638b80000 0x1931400c41a829c4247f849f000003ec208c261744e6650800006f512b94a8662975f0c16c318465d29975060000099121054800bef520b84009a38070da135d01998195912c367e)) (pickBlockF k 67 (pickBlockF k 66 0x73a802cc409320aa5a4f9dc14bc75ab018133e361524c020e0003b3909592000007534556c1c57e0f001f5c0817c801629a5a0b0d8ec00374d293540000a002f84910f4573f8e6b1 0x17271ece95d948940f12900d4001b3240457693c0e6007b89cfcd71f8b4002d418e800be003340c005faa0ae8f05040dc4d11930008c0b23d5e777c8148c0e1d0a1d211672d04600) (pickBlockF k 68 0x42bdc88a12a3880008380a54a70612c18c2850a7c001b4900032b02f8f5d47478a6c8c3607bf1205974870d43e53b04c48e320012a596b1d5d47c28b400a2f168c45c3a7014c0025 (pickBlockF k 69 0x12818bc9c2e85da00a6e3b1343e1a34938f912000385f31990500024ab4b4eb7622800f75610c7e007535844b230a0400641a84ca2ae7e87400170c2f15e405532078d769000c897 0x34c7aae519e556bd0029896217d07d023221a21982816ad5440d4b96cc68e2b9459c00749a57e5903b70d26a132a896fe05270da080b991fe2b188005e47002e4fe001a3458c87))))))) (pickBlockF k 105 (pickBlockF k 87 (pickBlockF k 78 (pickBlockF k 74 (pickBlockF k 72 (pickBlockF k 71 0x60088b24939bb992bd57938005d0e1c000a55905c00084d39deeff2c0e8a0ba000050c055a85162c147801ee00011ac00da0830c00b742000f86d00af950115e261985e001a8702b 0x100e0b8129d8400000000fa0920bd5e0eb0a05cc4850012df2817a000b25c1100112560003d20f908171e00034ac46ebb45090a6871eb19fec063980462459a3800d8003089a82) (pickBlockF k 73 0x271387cc514359de480d93d1af708045040057104806100144423020a4de85e001b88eed4d0e5ae007aac494da4bb4800d2003b5cc7a000014ea811a5828e65793842f94382190de 0x18aa094954da29480f078e566d1271547e2e171c0928c50199266132800d08d6b39810d9002216a00343482ac732895be852436d8a1524bc030b80215432001baf150b614374064d)) (pickBlockF k 76 (pickBlockF k 75 0xc9da3a1c9188a3b001f846b0620a036121b929bc12001ec0e0e783e84c062f86dca8a4380cd03934b5d32ec3286000f7370e18ecb2b044a2001a3f5ea00343e9a89c3aa581e8e 0x5492cdac62ab212ec92d3b5acb026addfc0004001963d20964f2007c37c8e420caa48cfa0ba8cd681002bd301669354cc925b8fd523b6d00082ee2a08d94ab2b1fca4ba55b71f41b) (pickBlockF k 77 0x6d1c0de11468d14cc562bb976a03e89952aa5db78003e548008a730015038000e9f5106c090e4407676835e6007f1813cea032c122913791000e63a89c52db020012c7b7a171e493 0x332708c522e80116ec001e1ce30163f400005400172d841af0200b41390ea3a1d9302a7248035247772115acee1280020f02326c00334280014180c30408593e81092e76c88138f8))) (pickBlockF k 82 (pickBlockF k 80 (pickBlockF k 79 0x1e13a622100012a500219b06d2a814c200001259250021d55ec00007cc0d71f14096db55000b851002e4caa028175da2272378fc003d33504ea109854ad50039d06d707afda6b0 0x74af1741642811943940ad89ab401ad8aa0001001702e10800c83b290a17cb032a917e927094dd800468e1620c4f2053ce518ab89eed78334709f70910ae285e34dd200002101800) (pickBlockF k 81 0x7a8593c00093004016252109eb77294c58121e1d4646b4693828c56300096916338d22d54d0dd54fb72801a6380e0c5f4935f035fa7a3eabdaa00039d04ac92c000eca91ca8856d1 0x52945f89445af5f29109000d6c43908c4a005f00034fb4d9fc00915d19800f7000ddeef9378da00596880006666d87c003905aac00001d0010c7e003c47c7c418c200373f9853a39)) (pickBlockF k 84 (pickBlockF k 83 0x354e004c814de643e0780efe19124b0a73191140ab07bcd540000214001e6d3ad8cd9621dd68032c350ce41003896efd0f9b4b4005c1f0feeb6e0001cf1002c09200000019288 0x5585102f127bd8f047172114acb001a422306711456116607d248f37014d881020008ab304bc1d6d14a000564d003716c002f1cc74cc5d354b6004c800cc10168019cab43bd45c16) (pickBlockF k 85 0x19a71f6a55c3fd00c5058a004ee38b29e85a7f0b5ea1751afdf075718b00017252583ae468995524c3d90484763b188b622479b0f491000556ab760124beb252875a0cc643d88e00 (pickBlockF k 86 0x240ec00e6699d97eb327289b26c56921d4f6661d468002c3c812a400280006937a3478d131200584b05b003e46001b5b0bd35334005628c0066592698ce4ee1f0cc14005621c5800 0x4e36d14f1062190ed93d2e4d21c4a1610e000039c7c0043374ba7200169f4d948aa0d88c448a0b49a3507d86007e800661a3f3652e894425400002a21400352505000401498806a3))))) (pickBlockF k 96 (pickBlockF k 91 (pickBlockF k 89 (pickBlockF k 88 0x3e8b900001f245221500359803c0007d040d00220b8ac208a8000013b28dac943369b60037a8814df01bb5dafc7a8015600002000000743bc00101b381400000254445b59ac8266b 0x5c2e42c5a57a144cd800800beb542a39e0a1638c01c2a239459c0d4e90c007b0b9cc886b00188da700014d925b6fb4826d0740e0bc626ba4c006e5f0dde0d7311f592cb3524c1ef1) (pickBlockF k 90 0x78801580e0c2752e2a2bbf162884da0d8a671c1f0004f6e9a5621e0037c00013004cdec01700000c14300000b413bcd5a002a2d5c2307a371f68e571dc00b43a1b0008b272c5c800 0x1285de00373f936df509fc00374b21d94e3003217a3a721581607731550005111c54a002010da8fa66a71565b52989866c3c28000db0fb155a00138e0b600738609e951229c0000)) (pickBlockF k 93 (pickBlockF k 92 0x3185cf0a0568315a1500000d01a281307eaf5a2ec1c96449f5101d711290a23452e19acc643c000001c980da477a91cac003600186cf519610ef8498001e4829031dc006805402af 0x558844a781d800e6906bafc90a63daa5d6246996c007c00001ae1277001b43d26325640833a80006300030f6670b178d8b8010f5ec312a29d003c0d389845c17b8cd2d321b945400) (pickBlockF k 94 0x2813d12c1038a05cfc4f295684c6100106a603188108f66be9343f3808186625a2c088cc263e4681e4cb0846834fa59127130b3cd2517d1fdeef90003c0032610004a82398c5b04c (pickBlockF k 95 0x312f86ece6eb6178021c3f5a2f56c024feb0270492e681136400f40010d0c655539cec0057358406511af8000e2522c2a003316d2654568b9dc005c991e69602ab4001b2c3ed0a12 0x7cb600ce330809de6c000ad4cd0420d026e9000f9fa9a27a698407002341ab51f0e40006463b830037a3a062da002b47f0047b9c865b003dc5410553888e9e000002ae53b0911215)))) (pickBlockF k 100 (pickBlockF k 98 (pickBlockF k 97 0x2a59e3d6597c1a050730982897115c009000001eedf012c04a4d76b65982b6c9cd50c609b09a47e00a80040022a99707a1503daa007e18d460000269f02e7482094f820bb8b66f 0x2ea4c00f6410bd06f654958006b5a169f240341f49600062f58e001e29dbae75dbe108963f3e000546ab74da1b43169684e4937800001a02c00bb70359803b000a400006f3f51ad9) (pickBlockF k 99 0x733d56e683f00000321f9e986c20ca9c46335cacdd00005ba01acb002796abb6986c267a00298ec617f24c3c3834bb9cc3f569995ccf428010cf059000968d1b871a25b42014ece0 0x6a8005c3957001c2f2520958cde45a9da2596515000bf59b4c00a327824c4006f8516ab1443107c9358155cc03163a50a0026be922515f279c2500036dee050198800da001840000)) (pickBlockF k 102 (pickBlockF k 101 0x2f1656400001f0706d4c8dc8ec5343ed546100001ca3d7a210f6685fa1884307b8706e433d16566b6603b10a344280082ca679c8ccaa22008002c41b38848d7f92dc60c01a1c702b 0x481d800a71b1250cbc1924800ac21ba16c4f00139ba8950ac1b80036a0c00bc29a68888d610701e004520d3e5775955d8c431091c200009c570bc1334cf676460b9142a09a88d0a3) (pickBlockF k 103 0x6f03116674db148e032d880163a329f970996e1980ed21200092642a1a400776abc4002052039c0870001d28a5498b128474b1980600611c8b2be511c45a060fac4ba0014b213e8a (pickBlockF k 104 0x7b9114ad82817400d403000da4b51978207a56a053e0013a2c002b1da500042003f018920d3b8004a22328147d459ac346f19adc00000b8f8000059001ec2a6b9b400284e015e22a 0xfac1f80037ad06cc52f1187abc3480076b024ab46eb1160698a5d00000a400660f93a126ea89707935874008d7a265386a1e801e66c582f9b8f36d800000c212cd8800293f87454)))))) (pickBlockF k 123 (pickBlockF k 114 (pickBlockF k 109 (pickBlockF k 107 (pickBlockF k 106 0x4884785b35000dc7ab294a4700289044e00041ea095b0010a1452800c6e11580024553c9617c105721da4dc4e3c11a30011a10a4753300d896582619ee25e13110773c035b69a 0x542cae3b14d94e200029d0ee003d1bec2000006aa50fb895a047a82c1417171b0000332841e23f36b2028da4eac056690a801f0d70635086b3192c18e565d80032e658aac7448) (pickBlockF k 108 0x4e1a51c07208001a7044001f6476a2dcde4708b293c633cac5821e341d096b4273b000c10b17c2e543e930d66d480fcbcb3003b1ea5000085f82b0000140f00ab88002009bc826fb 0x3e4000e6b00001b8763115c980014a083ad60020d48e000388343263000c6a2003c4ae00753c9e68501274fa82168ec967345b79d65b398d82a4217a8c80c2711c1306e400cc00c4)) (pickBlockF k 111 (pickBlockF k 110 0x78b00044f7f1b0aa00532c50b004a0dc648b2c11c16bd479a418766600000005a0000e007eb61aa2a2082c5e4579a5c72da5b000c02a3c000d4ee512e138394bad960883f18592b8 0x6d074849a14a155e066b3c800765891d9eb53012976a87d9dde49a262e466260f31052cd360004a6404a64a0005b3f0164662801883136a65d473561b8f89853bd9e4db66ba42219) (pickBlockF k 112 0x47819a2d73c331b40034a8978260e9e05e6834aa1868d381edba00381dc00a40006858c20e361ea6f44b48e23d472305830789d8dcb10005d7a66433e1329f6082558c205181d809 (pickBlockF k 113 0x5a88600851e201ea705ebf4c47a6abcda610693ec001c122041a0f00064cedb452b5d28445830000a5013d7e4f2090800a114974f0471c0f5083b003f9705a011a184a3000006100 0x6005494144d931cc633215592617021cfedb000180000300b000660d36854b6470e03ca4000e870ce00394644435189e6fb07a788a3458bb07cf346378e4787a0c820394b8000000)))) (pickBlockF k 118 (pickBlockF k 116 (pickBlockF k 115 0x598bcf859002d40ee1621b11c9c0000090680a9bd101224aa980711117800a80994044112604964b856000ac16000ecc0b67e1f0281e6f34cd0626303dbec46087cd8cf71a2cbe69 0x5130846d7002440067002cdfc001a000b08025a1000896119dc627403b598ab6c0c98c7e611852a7a173bd46be118e9e00052800001b7a1d576420022cb2bd238fc32b0049242ebb) (pickBlockF k 117 0x292f18460230a53087051b10638112d4eeef6b9d9d0143c3c95c992d0982e2b1c884287a0fa5de2ed55a200472472a14ef721230c0a2599ac9ee84c825a8d438b812acd16add3ad9 0x2b02cd84c1729000fe5996018a91fa3c9e2a003609802538407855229b9304c0a000dae50d22d84006e001da002794dbab500040b2180027900e524a59e00d5e801da1652a3c3ae2)) (pickBlockF k 120 (pickBlockF k 119 0x60934882000051d01400000ee0036ac0dae4023cdde4b67b817014322c4f69f0000190bf0025c8ad4768113e8038989aadc5a9342254802448aa2369c46ebc2180000797322c400b 0x5b000bac40025556262c1614edf3e95c1c0004b14004822aad164515af0c87b0009c34482eacdf22d6832180b221800fc9b30a5026cc0b36452241f8a5164756bec6aa14e1594ea7) (pickBlockF k 121 0x593e0c4b53e2dcc0285514c16f006119c4e800144366b00001a400001bd2a9a59a2530356600c0e7520b4c1e445f059d62000334007264b6096e03d141da49183e0f0a710aedd8fa (pickBlockF k 122 0x51b3ce2bb43001743525001b8e258171002f0115508826cbd1e0465e1799849002f000b6268018cb20c0015a2c3c9c000047094cd8a71faf900ce3f15c0013003f40a8a5a3acda27 0x3aa504608593bd88ff20a31da5a6f015a430003d186f1302e8e25e00000ae2c3500076a64f0f5f8b9223287c747f9985c1315b5010d66e3844ab2148b172c7001d11cf055bd928bd))))) (pickBlockF k 132 (pickBlockF k 127 (pickBlockF k 125 (pickBlockF k 124 0x3a75d6ff002f578e3359840000760e1bcb3602b9d4cf49b792ca2309718836502602a52498b0c8eb1797942f3752e8729d779a996227121d524226800000908209ced525879129c 0x7306c6ed26f0119e16272b5783422ab4ec7e1682900004794de0ea4f338ce523400050fb26bf8da630b0f000fe09bb4a2de62001d68048801a4003934d1a954210c00063c9349000) (pickBlockF k 126 0x4e2e0026f002004ca7000140035002a01400512688e00251f9ea6359a1d9e460631094351b8016883330a994c84e961281a3ab391a0073a15e4c35db6cccea078001c004c3c5586e 0x119c80800121fcfa6419869fc070b2b43c3d1a3e15cbf7916d94ac24a90ac3e080688e532d9bd00326d384944f682c47c953b8a18e0000000001165a206c2057001f057723eda600)) (pickBlockF k 129 (pickBlockF k 128 0x6d801f4033507dae6522000808424aa12aaa001050c3b683a0a200532089c3909ba48a3f232d4e8b025bb0f06f763d8aef32c220b627049e188dc508919aef549f9e8fa0a9802c84 0x19af410633b1a072e734a61989b5dba8fe791424454c021859d6005700196006f06c00606f8b480f023000aaa100169e8f370820bec739aa5522b07075846d1fb25aa6d56354e20c) (pickBlockF k 130 0x3d8009a00448ac12fa6314ce46c000298aa2568c1c43725199c4243c300a6e84a9e0cc514d8ac00a61192c40a200151b8d031b80009313801727e591c8ca076d8d032ca3b8bd865e (pickBlockF k 131 0x439ecf2aa7fb71363352801ee0078bf0b8001314c860050a4cbab964ae0b4fd710f160d44215932e53615400e9138a86284001688e0063288566a28149be5c76b6424471abd4422e 0x38025fc9c1d80000be01135440a5f2b92c007691c90cd41b65deae290f400476293800b40a278268f42a91a23a070bc7a2e3facc004e1ab888e97031f574b26020d2c6d5db9cd811)))) (pickBlockF k 136 (pickBlockF k 134 (pickBlockF k 133 0x6f80c00b651b9c223a088017cf009c001c4777195680000309328d17b4c009a62ae0dc00150f9502d540f090050017c001f001ed14040c3f964810034c0c590029050a95d91950ef 0x288d8e42f4798d580162bfca8ad14800ced54b348ee1a45800008400029de2100164b214551449e4d2e994c6560029db8f6650011a740d1059a6135b652c323a869d0b0772c5ec00) (pickBlockF k 135 0x7a8014219473f1f29f4433496007280096002a0bd0edd000d98800708753ef44687d4ada2194912e4728f5d43576001340422a1cb650392d0ba1677aaddc0a5180064bb433adf87b 0x37b2800e20000084690a0013200119f4a04e03255c8c638801169b44b158a7e208015200543580000562f0f48b09300beb10c00c00157b9e5b2d712bb553002528536970e3900e00)) (pickBlockF k 138 (pickBlockF k 137 0x5fb44005e35000001c3e80842d30b0b4ee336aac5740007b5ca4c700059202b42009c00016960aed87b0691e0002b10ba0000000d2ee5ba10940a76000ca007ba3df40d3483148f1 0x5d9c800001480000111b1b57ace7a801967a099f4e6000caf83a80001c8ca676c1fd4e060622800720daf4cc007108400fa3a9e5aa432800074a83f000008c0002540847e2ec12be) (pickBlockF k 139 0x1c1dc7a5600159f63d6e865d2e571be8d63411001369d123cd24a607998980015a4c48b8363384cc52b2c972074d16460fb46000b600111fc5e9b6d88c50ec1fb309e7315048a0f5 (pickBlockF k 140 0x6495c00e46ba4946e8571e0ca6808141301c69000a0f07b9a404ee530a16a4434aac00920a964fa264a2e5dab9002880000468cd84a77b0ec78f64bb80ba9600144daac4a21d7042 0xb5609898e9f1f1b9564319310e800138c41c6b2c3b40ee3659fc1ad5072580021))))))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 25 6 (fun k => (pickBlockF k 70 (pickBlockF k 35 (pickBlockF k 17 (pickBlockF k 8 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x5ecd22a44e9b82486ece9c3714ee4be843318182dce514d5631069be000000092d4ac0da4552421a5b73d9e0926af48d2955835dc025a8d8d85a8ad09756f8aa6b80f7c91976c6a4ea5a456b7abb31a89f18788aaee705f0b0e339d6ba01cc46a8902c7f803abd09d3140000000661c587ca52d80000013c96acc79d686aa2333f90951c1cac6e6e4556e6ebf056b9e1027686000000886f3d13309519456b8000000206ac0331cd221456d8a1bc7219a73db3811e8e7f2fa8fe6774c2539456159051b8aaf2e561 0x7d65ab0000000000000f6cb548402bf44e39d1329d1844dd6a35363720d0d9da51adee713548aa5aebfb31808a7ae66b584567333d800000136d4deded96771900f00000000918d82e025673b1aa2cd3595f5a6ec00000082b2b5b9340d5e630cb08ac6b1181b28000000000000722b655c5136c29cd1d76caf4d5046f6ee2b28000001c8146ac97255332936ac9a4fc6956e10c257e000000204f16d9006fa00000043ce320000001090d0100767e44d1ad21a891d9e36c8e722471d1422ab2916841e91d0c037a) (pickBlockF k 3 0x413925b2e35f1ca58d6d39b7a64fa33c62b9c8000000eb7b4512d92e9a679ecc404bea77c681851be3bb358a2c7af831ed6b4116378000001ce26c8000000026db58cb4dac0000000000000c07462370a098e14fcf1215f5d56b6421d5a5d8b4a8431344529d3a0b1ed1d93e6de5c6c61369ebd309e9582de4c893b57d0000000000001c398ce28967b6f793e37b619c000000699e7380e7383dff1558388b065c16d8a093f305b1dc00000058a57e8325b40000000a5d2dabb626d1dd52d8000001d4d68e2e9a56 0x722bf0000001f69686db7b4414022fb04114de1aaf5004e7f1d8a2d8000000a6d6ee2c526c5c50978b1f19497c4ea83426b5b112b0bd6d945f38c8be7b430015c63422d91fa76a90d5d6f5d09b59fe6d918384aa9488352e6ab3a3f59f98cecf0ec10251349bf86a9154000000fd825f7b59b021cb17ddcc2fa2f5b641ed2b4099ed998946b8678d6732f52a240f180480ae0c3cc6c3cb5aa34985bc0000000000000554b2997b1ed4736ac029a35000000352e8ed6034880000008c5d1c15a8958b8dce50c256a)) (pickBlockF k 6 (pickBlockF k 5 0x47a822a11514205968b0fc92f40523f3cd4d6c000000000000000000387a1b49bc8f8475c60679e2ac09a9f206b26a311c655962b544931be0a628ad5d37e24211f8eea9f4ccace49b6d67544da2800000099eafc914b6b727a2f96d0d14d9f6dccf5d6f3f3d2241ecdf1205cf4461e8057812cb780d6d43ead433fb7c00000005111b8e894aca203637c0a331049160b1b8d8776c707bdd3e0b1ed4df5a6fd14823e8438af8000000b9cced10c45835923141588d43d98cf043a3f63d5199d94910f5f4fe000000 0x3509b23cb11a61754d8aadd707401aa42aa5b92af8fc4ecc705ccd2b01c91c9c2d4acdedb671b5ebb305518dfe68e50c25660bef380000000fe38e05dbc6422791faff3631eaf28a00000009eab3971adf8000000d520458bc92ba672154000000dcb56b62602694051c89e58c21e734b1e1a3500000017b548acfa35c5935278000001cb76d8d4bc6f8092320e831b16ea68f066a44188eb506175f97b2af00000000000004090d71ae68b47c2b6c67f11aa58a9784636810d968162bac635551b14f76d833486f) (pickBlockF k 7 0x4cdabb17b8d714e46b8b9205e47eb3905b5164b7eade048c7d00000012069145e9499022c707892371e82a3800000100737e38e2b5889d59d35e8f8531a3b17adbf0f0c135fb00ba05b6727d69ab0095185d7124ac26b4b34fd2f87a91bc000000c4d2566b149a141613c000000b18478861b398000000c2aadeb9157c0000001c2449423f6ecd998565de9b30ed514c66d8cc25a5781b592a25e95c07e324a9fba6c426739800000000000000145c8a49ab349d1d0bb08ae57c94e5bfdb297b2d1cb0e04a36ba55 0x40692334ad5d515d69694857922cd223ed2d2c3ef8da29e27068f1b4320cd91cd16f80000000a6daa30a8df20cb6de15d35619bdbd00000010776be5b9c5f0766c61e3f5acca16cc4e2c5515a6331f24d3d64d09eccb35605973d0b389ecd59ac60000005991b72e7495090d8cb1215687ef92440c55e9e248b6c7aa3f630e2d930ed7cd9f06a50bc641cba2f0a0ad5a2f28e48f6b7000000017399edca569f14367b6eb22ec4555c59fc26e5fde805992b1ba3f1b068e8d20000000bc5bf2be4d690e24db03c935))) (pickBlockF k 12 (pickBlockF k 10 (pickBlockF k 9 0x298d258f0d14c00000000000079623026135846452ad13383b73b11a8b9b5f9f2c068b2694f1736391fa6d1db128b41415648385c72cf2531e38afa81da6432453916e6d0c5a72aa2dcb4410dca3a92e914ee1ad22804570000001b85600f4caca61b27c462f3f3ac35c0696af400000005dab820351ac7e3ad4c462463a31b4343114229a4b70ce3687a7db1b0e35bd9e14d800000035aab3be06a31d9846889bb4776a51b8000000d6948c93445a4202323dcb1f1c76ad091bb646fc9a28ed15f5c398de71e34f 0x10822a2613580096af880d45b2aba3e254849465a07af7bd7c64d5aa329e9f5eff696f064640000003fb9155a79ae05e3368229ebfb1fc959a568b45e5c7c27c73d0d98df11d26a8e0cb78780ab89b2e99d083adf08ad6f5b422ab21b1ed25f8cb1793560c2eb510071b17426b6adf45a1009ab2ec7e0027a8de25ba5430ed21a160d90a63696c26b6b00000039d60d0dc8ce43f34550c2eb940f59cd4e10ca44e47004bdb51a9b1b1c94b002b437d4b501fa1649b05686bef21b700000003a5d1d203228ab0245f) (pickBlockF k 11 0x7739ad80000010016b912485f0355be43095cd8208d0fb245b3c81363418d51e5568c1f7c7f81c12a0000000000000db26720000000000001c7c8fcd0f4701640921c4c57cfbfacd16347209c1ba2ce95c189a8a6757b744d1d3e36849501f38aa2724646bfdab3d0e9fe2dc28a531b4384a93a46075adaca2ce10c256462eb903269103becf0cf75650000000000001a8faec50147a65d1aa000000046f51c0000003782b43d0e9dc6094c869fa57406a3394dd160000000e5fb7e196a3185a49d1c396de10035a 0x34c95a055448a0000004b24929a3694c0000000000002a6e3017351887a5ac0fb224648a8beb4a316858f69622735b4b1eb8913cd2c89b04a82f2531d8a2fa714950d4dcf481eb8c2e363f8ea35cc61748aa4c94410ce364200df91fc4b8000000429cae113d1f4b3b8def69d7259901aa8d71691e6cf60000005ba637b0af16934cad248f672455f3f403915d88c8febbb1552f2dbe0c1ad9d5d826ab2447c6d19ab10c6de168c8be5dfc64491da586169f80000005c6c6d446eb8c23ad69e58cfc000000)) (pickBlockF k 14 (pickBlockF k 13 0x6e3e2c38f29b0000001029a460df2321becdac4d26aaf1256f08d5a280000015fc6a0628d7165a13f12f51c1261068b79b548bcb3f3f83a01b5bce405f34560aa2d92445b12274d85b7a3519eabf10a4db521e0dd026a4607991d8bef1544958a81ed3686e3ebf21509103ef68c2c7b5f0000003bc6911b9b0aa869277310233a04f1947fc8d8a205624539bf057b5d8babd186b635a3481b285871bdeda08a0d81456bb6be210696d2478daa2368061351dc4925743ce8ce00000083c91a96fcd5888b69a698577 0x2a613208bed580000005cd3567cd93789a45b5a6a8e1016c7c000000450f1540000004b005d014db70000000000000b2ed767070af8218980b8d48c69d56f00000009568d62f26b47afa7716c11ab1ea8dd44a8fe5d347c3bd1be2dfe198f814a80000000386b7aef11b11246d6f19c5f167239000000089b4cc8caa5f0000003205169eda48877ba5412309289909b09e704f0e525659352198141f4000000255a6700000000000019326b318ac6e2fe1a48000000683ae000000012adbf0aa81156ffaca18c07d) (pickBlockF k 15 0x2c9a3eb4715c9f9c8aa8f51458b45383ccc9f618f8e0c4e0355011aeafbcd7202d6f87c9347821d219288d8118b6dab2c5724eb9320000001d4d6968d457066a1323a4f5bd89eae043d25476493211ff1b095f6c8b3bc6c890d1bb762958c1b8cc8474664c722da4ff1618864c0d1656769b233b1728d51008c0b2eb770f5e2a00000000534be34745b5e7231ae84dbc7754ae0000008a5c3288cc0d4b3b8ce52cb5c20f33d370ad9149f7186ae2567891ad3df49b82776ace36245566e2a86695a0deecf900cc70 (pickBlockF k 16 0x57e6b8046b19827a8d63b3b702f312343e490d20548c1b2c6f87c9a780000021b9ce4c8d0346fa23680000002fc4900f125440b62d352e49d3f32f8eb20353cde3328591e17144960000003b852580000005bb91800000059362ba6da98d21e6a4c4646d4371b087c8dbc3fa8c031ed7e0c0d2d800000176eade841c56000000031ed0c000000feb36c89252ea81099ca5bcf441bc606aba34309ad9d82a4ac010464567132410e93e00c4dc0000000dedbb96031fc0e1ace00000085122a0000001205cfc000000 0x1441a2bdb28d48db2880000007a26beb3744d5f5a0dc74a78202d939449358d4056b0237f82104a32199497612368600000000000000000000000000f34667ba13e800000000000103583512e89f314655606204b17da6d6931b121a899cefc6f80000006ee2b4acf25b03ef8c70ecd680ce634000000171427e8923675732b3c1e0931014ce45fc47c000000250e154e38adee9a85f4374128ca21949e48c0b1d0476f01b3bbe95f876a8ae8f367273f73c8b90095f6968f0baa545e9ab43a231c1f5a6d8000000))))) (pickBlockF k 26 (pickBlockF k 21 (pickBlockF k 19 (pickBlockF k 18 0x25e522a9ef9e0f376cc7e9b6366e9ab09669d0134cf06fd96e4189ab0630df50e58a6939a8e35f6bb40f48d42dcac6b2c25c7296338cd2d8d4f64d08dc28e34f2be8000001ce449e0000005962353846d91c22686a9d4744656b38f14d50a5d6aaa3847e261caea0bc9bc56948836cb620fbdb9c308da800000010a0352c71199dc2d2ddf528a669d6a3abdb200000015e08b200000080723393b35f564d02e1a6d8a33fa3600000007086cc045e8059aa2b450895836b8d4000000079897b31cd25c10cf2913e71 0x6bb9bf32ad594444afd03d67e84a92e0000000a2d08915968009ea2980a698d71428ef8136a4051bf35759fe08af11061d7c812ab23b36930b9acfe04115f0000003c4853dcadadd072375673092bde09492ca02a312a746af9bf89371560598cc2d83560000002e92dbd994afd172564390d222d1958dfea6f8c16b4a2e1ab6b34f5d04d68d80d5d63437136b8595c8406ad0162a5446b238adfe998e124dc86a36f079931a4b2970357af890f4764306b8018e9b1f364c6a312545aa4b73a5b9e11e62de52eb6d) (pickBlockF k 20 0x341db51d9b5fdee8ae28b2b4728af3929b29918208d21cb376502eb886d59ca314ce4520a4b62993e800000045bad08d64703cb4ab8000001e2aafa4c3d6900000025175880000002e69553f1b4023ca11400000082f267298da7ba70d5a03a0fa083d677bb1a2c10b150000000ed0c7e783e2d35e51bc75dce513557a196a2f9ba31d0d33ae457bb5400000046191a0df60be7df570886f3b419a950c91cfc0000001853c10e385f52be2bc945d6a4df5ab8000000000000c3348026612a81c358df9c8fa042244 0x7dde3ba2d2df5c6824a7d2c632f1233c500d50d6b8f4000000595d3201e915d63a09f0c246a5412be132d5a1a664d8648d7f74bdb28edee30ab88b0cba05538a636c22b1bc44e8b61bcc554fc1222c1ba01e58ce46d2c66191e3243075c0623ad2a9dc7c0000000000001fc048c1b3d8c7cd919c03855c9706c0000000322e2aa63407c4374960ac3675962330000000cf12ae00000059362dbb9c55c000000df94661ad1b73eac9b137d6be102a53000000000000100229ee1123f000000397ed99b8571859dd63)) (pickBlockF k 23 (pickBlockF k 22 0x1a21e09e766d85b7935749cab800000067a4fc92fd690000000000000000000306b57845d2f391a950000000b82c6400000000000010d46cf091b4b869ca2a29d9e583591838437203d1ab000000104c918dcda5400b634059f5f0a8caf44ca2544a4d368000001f6424a281c5848dc1a971a9f8d698c6000000000000039ad90d4d6fc59db5f7089a7bbe99fc67cadeff3a640000003cbb194ca12cab0985e70452a1a9a8d40000000000006a6eb8ba789b082a296a05d700000000000001abe6f67f0c65 0x242119a43c5b51650be84f675892529be059dd49a6f8d5d56284ba2d2ede495dd9af4f6337e5dbebe96e65593a1af4b7d16c6a5db588195c15884769eb57200000024c85f40000002e427e00000030415adcca8e062036b4b19aa41891561d0b00413a8e00000025071506854c29afd7c6a5c9baede9f0f924da00000012aebd00000022228de3b41350e4b4036d24d5b2fac04e4a6e46552998809bde4e4ba135b6f2a56b7ba70dc17eb8ccc4d45b60a892879c55c89e68eb2035b4db6b59810d1436a8c0bf7458) (pickBlockF k 24 0x81adb30725230000000e758356e8122a3ccd69ca56aecb1347166e2aa48edb40000005aab5812aeb931735f448828e725a4f2d1d32139c9904f60aab1195c47a922a3cd1cc9776b033e263491cb6c4f8e3088b68ac10165549d3617d2db14dc0ca4b83504594af061457e0ed8ac55f26638e2b18000001ac34d038a85577251f9141a017b24ccb203576aa23f2c9a8ed2d9cf6eed68c0fbdb0c074d2d3486d0f1225f80b4be80000014308c90623551969a1a4ff1c868d4a918a46105823632051c000000111a845 (pickBlockF k 25 0x1d079c9ae768a2273471835b7a36b6300000003bad7d0000003698979df44e4b3524d21912a1a0ed28000000282835431d3545349ac0000010c9b45786a36387a5bde24ac608de7206a422c21c94865d9182e467f5ce5aa1becdbceb38d8dcb46681e89a8c7a978000000fff47c7ca52babd8dba1f2476981a6d00000003cc5bc43acf423eb548bc92db95ed50dca2c869f8272f1e3236be93060d69e22725a013da42904da1afc71838ad7e6a933d0a249dc1abade6b4d6f7b422bbb74958a5c8bb12bb8c 0x81e9bf1f24d2cd7d6fc83436b014c1ab6f55b0235476f9b237234dba31191de040ce0896c7171b1a2ae288fde34d0058a05544dd19bbe8999bdace50c2572324eb83be91e800000032d457149a2c1fa71bcd69af80000004c7a32bca75c0aa20ca11fb5c1ed7c02edd1ad93e294e0e35302953d890c91964d24e0000004682b18f2ed40000000e61c7c64c9a5c10e8ee1d92b880d46f57da460283e29a388dc49e5722c5db785811b0d2a4b81fb3480000003d0edf82358dc334e730000000000000000000038e7a)))) (pickBlockF k 30 (pickBlockF k 28 (pickBlockF k 27 0x4182dc082a494000000613e35c012d2080b08a14fb748511aa22375c1a444a89fa46a558a3d105411c0000002f434f31aa361754df00000007dfa7e5cd8b29d3294c00000111547c708927923b6316c96a873334b279c12ac449c091d4a82d836e4cb23829451917f1cf80000006cf5b408e35bc4b68fa00000000000035bc9100b668b08ec676e3caaa3179c8000000d4ba5f4654af8ceea31c2246e636c5f2e6ab99cc89b800000000000059c238000000186106a5e58344a91230fcc955027694000000 0x677f401384914000000097d6a0000002ed99c8dab2f80c9d8c497eb5060f19cc18aec0000005cb62d19705bc30b4cc337b58156eb40c109140e68a02ce24d7cdab387d51f5157cf507ea4f094d3089c75c1788ae48dc38e58122da5b39cc000001070a8e134b3d3c3ad520cd8fc31515587c91f810255d0dcce4d4bb5d604933449257d3f7ce416437c22e1b6274b9c13acae000000028001a88b95f5c226aa552d605c5121b0a8d59b4ccfc74a5824262301c4c97c000000714b4f0000003698dfc9088ba09ba64) (pickBlockF k 29 0x1320b080000006914e41530441d6b390ed0df06918e4112e701915ab32df17cb736ae0000008bc2b42e84d5cbc48c60e71455c51a1b10b178b0e4c8b77a56688e3e1756a3044e69eda6672279d2b839d1911bf8a80aad713c7eb394804d400000000000043511daf9b1b176ccfc2e1b57174eb3a3f4918774d18204c582401c600000000000002e9d6374b73835b559577fb00000000845eb300000001fa8e470b2546e09aebde2d519b06f000000033c49391d0d9943b8f6eaab6c727a31b3868d1b968d432f367 0x6005360000000000000964a7e1770a2c042d500000010c035801722a8a14155bc0ace678967679da5b97eda9d0a8ba0186702fa1331ebe9ec0000000000001945330000000f924a60000005c51a585b959d068476348a7e0000001d1819c44e6ce38e96d6a6ebf243e9951088c8bb74570000004504d910994dc2f5a360b01aa45fa90cad3718c4c46001f42f086f1b42f2cf032d3534dd52ba6bd5f2063ad4c1016700000018e6d5c000000319d6f25fdab0000000ca46ac32d46b1722bf25f6dc15a9ad02fd455)) (pickBlockF k 32 (pickBlockF k 31 0x13e6d15a974c693ae8c0ec52200000009174d8c70e7b16722b0c39188a514ba72347235ae3f42631f000000041b07d4fe2b0423b15d3826a861da3f7056be25f80d0000000607a4543fab8000000065a69494826517733a08e2d589820fa82f356026c2b9b0e9510e408ac5836f1e1a2b130f19582d8c6e760350593c1250f154d598a616e35a181e462cb95c1c22486558b4813c41b886e91450168abb657e7739ab9460d521174cc5cc35411d1be091b5a164d46e0b9b44000000277b9c9602ae8282d65 0x2936b1b05b9f8eb94b850037e487abd00000003576e0dd7945163eb52edd16cef848ae74a320d8c2a36e0d99fb46f8bf5c7e298e2ab63499176e6d6c46356000000287d9ddce0ac00000004b9921896e9117146befd2254656da23c489ac000000cb136f0000002ef4df94734c461da3b687ab8332d5be1b2902bd926a272629a86e9fa01308a00000074a6281384114d998c2f7646459b233b8e8db09c98a23b545b4e5eb8226ed4ca4149ebbd57e3d12bc2bca98166a8b49cd570392d21b07d63136dac621b945) (pickBlockF k 33 0x431cb31c911f0f9248ed1704571f1229d18da553a8c8683b5a000000425c95d6e98ce2e9d6b4df5a98956da8fc5d18eabb630000000b0da00ee46cc84ce7b4a40328000001e240acca7d7d7a9b3907ded2cc0f28a65f4651f8d3307df9cc575ce4029a6b7a7db5987692cef828abce46f41792da19e950e7f8de0000000d512c0bd7e0544047ea35c7000000043f29659026b5007135244e3ea3cc5b5143ad07c35688a6ab3ac9b14d0988f20000001c413600000009526fc419b5c031f3f1994db47156a8000000 (pickBlockF k 34 0x4485a20c6695879204a91034556fa2da41ad3df364d6b30d760000002cc84d52470da5ce16d17363d2f655e52d96fcf74b68000000439d58067fafa13d3568aea32889d14d7af6ac41036c8bedaab288595bdb6d6730a5e613e2f8ea29f91fcae60d5d6b1ab1b6422f58c2bd2dac15c5a13663600000011fc4bce4834b000000410ed3c59a8decfce7a39853e37651b2163900000000000000163ad2d6c34b8028b68497eb41b6f1b05c36acb54e725175b7c03855479c8de70ce7a70f5373e0fa00a518fa99eb64 0x641d2b3178da0000000c0a464000000000000194f8e200000046552db69a9f058f6ba5773540daeb52a4b5e9d2fad487686765d12a1f92db09044be8cf26c7049b208a55b01a8ae4b77a54895daa089cd4c876696f8467019774028e75bc2e84e87d2c5b12d925b92d155a972ceaa5c5a0802b3a1069ad68a4f882434b6a5e338e929916614885c757e0d36b9218e999bde8fa239e7a0d9e2c448691536d4d69c3b4b76b53218da959742adeca7a5700000000000013d84a8d5d27e2cedb5b048d9134a8d8a61364)))))) (pickBlockF k 52 (pickBlockF k 43 (pickBlockF k 39 (pickBlockF k 37 (pickBlockF k 36 0x5d9a9879cd5dc568b000000000000000000018208ace205780000000e64921aa448aeabb6f6152bea4475c4d306cc00000024a5ae393d1bd12d2fa5eca337f15b192108dcc8c4f85ce36e0dae3d16775ade1ace49591475de9b9209b63000000000000077d422a40b1dda964b6b7e3700e512416e6d3c8b8ce503d46c2b052bbe32d59b336acee735363d51d85e35fc1c96a43f347d4ce62ab4bf1859cc4fc4fac6c75f2bc00000014d44d89be81f31c246149ed511f68c0698a547be9b53698ddd10a8f865c36c 0x592da7a0d08dcd598ae6fd9662cb5293a715f42236940000004c26b1bb8c8e0d1b2bf0b8370237f401876d2c7500d8ae61653fc63f21b95f8f4bae07afe7205d2b035f45b4bc5af80e40558c0eb1acf25510dc6aa303b8c6f9e2f02badf809b6ae444c802fc0a29cff5c1bc068ec7bd634846bc22111599fc4760000000000002fa7198e958bee92d7d1ebdb01f24d7e0b4ad0fd856116941a800000020a6b4683d6f20aa33c3689919474c916327e70882a8000000482f04e0736708ac9a2e2914c9604bce5697d) (pickBlockF k 38 0x6779c4fa18e008837212af3f89cb5f4e8548ab8a14f6194b68283e080000004eda3500000007deda60098ccb54b6d17213343711798958b49ba95f247c239bed599c5426a6b6b6c0a99224200d509044b6a90568469d2e2406db20432ba1ee254026da2b94ad0d09c4d8ef4d713c1c2ac21d1dda846b4630c724f0ebc0ca35943cf4fab024532dcab8a9889683ce6a6046a64087d279000d500000001e715f3ef13628a00d4e2dd18185d7a64a33d00000006f34f80000001d1633000000090849e000000 0x999328676db80000008a484d7495ab1fa6d9d0b448ab8ad706af89b92be0d610eacc9e626471663f8000000d7d26aa0416700000034d91ad9eb6ace8f254341db11994d7465dce45010556aea350474510000000eab37e6445b2930ed1c000000da5c6c4507403ed99c96e9ac678f85f0d49b518815a8cb1248c9b255279eb5a8e759dcf16fd0674604351319ad9594e77ad0fb245789dc2280000012aa6a81e3e78459a2c839493611dace413d8227e1b33dfe91de4b2aaa43c641549b440669b16406cec3dd68)) (pickBlockF k 41 (pickBlockF k 40 0x8d51f89ecd51ea68d800000029a5b780731510488daa1dc7320a92300000015f6718e938573061aa44879e9cc26a8b3625f4388aaa6bf5c15948e114d25319f2b1b462d74000000c26b475dbeb78cb4d8d171ae08a735443511b9ce55a10dc6e6f393567cb11a2b02db1ade8fce27a447cc11a3c491ae2978cd09726706cdbc3ec95945c568820d235000000000000224128e0000005022b48000000cbdafc5ce67e6f0eb00dbc991079d0071c46654722a38df1f11668b07c936d1da11a8000002249ad6ff5b43 0x561b59035a300c74ac99307d83dd26395a9f91988b4f2c4560c064609e0d503ef6b46fd81517a1a183272321806a008847e17223d055d5e1d3d6f8b464530000003cb1169bc08de00000000000016cf9e99ebace9beb5b4b263f4498d500000000000001835b19bed5a91d39183946768926b730249901e66de15ea610b51320daf5f901d688d6f3440bb5223ab5154f1f8ce6b4c6f04cdb1a3d51b80000000000002e6a3d1e0e9503032be2e3b540000001f2edf40ac6c8436b67673137184d9c90834be074134) (pickBlockF k 42 0x5db1af00000007086f638e47e30ed2787c898c000000cc0d70000000439a9b1c07ce472327c11f5b60e78d200000008fd27e434abf3822958f41f048c586d0000000d22d14c778c06aca563e11b44535159bcc6c80000007671b4089c9ba2854f8cf3b553a71b4204eda52036a8d4b25740693336981b8e388de7a4a550ceabd10ecd1d18b4bd115e808c0dbf04935a52766f8b8a3476ffe44309ad8d9e76fa2e9825471f4621e55a0b3cae84d206d75b9331a66d49898cfcb74a467be2b01a675d86626c0ac5d70 0xb56d1505e4c6e7204f3e463c2330d5827d68800000062633d262b2303efafea844542bcdae10c31510a8acd08ec6b000000362b15489e6ba5b323f000000226e1784d86b05b7e7a1b66b79e215e16872c8a041658bcabbb5dd1b065aade0000008bec3688e4d6000000117db59293d1a9c249197b46f518db477f463f0fcd5f0000000334b600000002732d51c348b4568b4a20d23345159c9f6969e61847c6f01abbb9cdbc0000005b9b5b0af5368b6edf21842ccb75a563a32b590c4d18bb351819de70))) (pickBlockF k 47 (pickBlockF k 45 (pickBlockF k 44 0x38c84cc000001001c6f4596b097611b51668acdac5702d99198a259ccbcf6f839026c3ec7393cd2d8c45d6ac201a33215ab200000001586c6710b7678ce2d8cf894c4e36fa12cb566659b3220cd11a50ae0a708670000000e519e903fac4984d7200000030b55bc00000043dc7c2581a72bc1155f778c600000067f11bbc3f5a11a0ae286a46f2e7339896c8fe0dc4b068396f115d1a8e1cd2489e46ef603664ed1303208d6800000040647c0b3cbe0a500dce99ae20000008155aa174d58c00000067896f 0x5cd9b2385b16d65d6c200000011c1beadd2d5800000000000080f63e80000013a1ae4c26a6700000032c15e1ddfd183bb47c0000003be6d50077ae02cd3470000000000001d2fad036ba6158ae302f9f1552476de000000031c92b32d58ded96acd3646f1d473f01c19e0000000683b6e7bfca7b6995e80000006ed364061b382e2893db968b4ae636a420eb1b6eed9060d8ce82f56f09f63b26c4d902354c6efaa441f352207b31bc000000000000475eb400000001eeaf8b01c8c7479461c915c21e04ac8fd025) (pickBlockF k 46 0x37e5ae1df9e2164d6b60000000000002d52988a1d4f818bd7d625a3f02ed5f11c9cf4b1296e431c33089c98904868e96ce7e30633f352ed4e0088a814c46c4835a18000000da58bc00000072962da7ee9b9eff2aae7eb62469a3e1f8d1b1902afa0000001ef9360000000000000c44c5a020ab816fcd988ff2d80000003849360258db01b18d0ea8f826c65b203619f09228d800000061c62f8b831c23126f80000006b69b40949a01c7c6fcec156b1ca13b2cb15f9badaf8a843567265ae9d1959d2c86d8125469 0x345eb237815bdcbfaf4636c5b748e3202e2d812be8c8f94c56611ebe846adbc0000000000007ca526997b1ddeff27eb5fb547295aa8dc6d5018f68e19647e000000329e96cbb2acac5ec7e0000000000000f924660000000df6b542555a095bd18c9f34b60709abfa2910e516ce000000406a2bbf9758065a07efd84653e4eb480000020e809f02135c8611a8c150dbcf166d832648c3e1832be5316844eac6d4ba536469be0000000000000edd264521c32a1a89bdca18ba30bb451aa1a292071f091f8af080273)) (pickBlockF k 49 (pickBlockF k 48 0x16f13f21669917bf8d8744d65512a2abc5515d531b187cbc7c0fbe3d8e391c89944d9111a7c71b1a586e3581b568e039547e341e31c22f1990384cce4a68c19f2b58b111ae08768f0f93432e6a2d420c1385c88e475ec7c0f39a3800000021b48832d467000000016d1ca0ed8a89e53703a51c12e5f1f1c894c8b8a16d7ec2b49a37194a8c0d862895f0721aa3ba3190000000474e7a39feb19876d0c1044a84f2c69890d30a48ed0c2882fac428453922be22c95bc4d8afcd7d45f1969ad1a71a30000000aaeb74 0x5934a3aed95ee30f4d8d90488120a38089c19800000071325365cf390b1117cb49aec22bc6c61c62b8552a30adb8b845c25417733b2e3a9c0673afa0000000c2c128a54d147086900000005fe62c26da99c59c8b4876b6657a232252b1b410ccf0181a5f7f622a25ee94045c4fa2c3e725129ac423b18e2432fc44c27d5992b591ba93c6d7cf431ed6a0000001a8718023fae4000000800e33b52f5aca0b29e66957240cdac2ed2d59e9f6cf1794733e4a299ebe09dcde04a8001340000004136950586b00e57c54) (pickBlockF k 50 0x17ea3e8000001c754d8b2c67f1ed23235415b914ece291e83587c9a5bbb31d9c926c8699d7a0769b9352e975b442a28d847c70b629aac5188b8e8aa32d362031d2319e2d99eec0ca998c7c32babc0108a30000000860b4b16951a90541bc000001070b7c0b8e322d521b8b87ad00000004f4db022c8d987be4dc00000053f9ac0c99a30d3c2fa65245b000000121a594000001016c565ba6b3a2a68cd4e16cc00000032823026ea94d1face69cb87d0b1e2d23d51987e3acc18cd8c00000000000002d8acf146c65 (pickBlockF k 51 0x459dad241ad2c51b4dac1515f0000000000001d764c825ba66613e2b9cff5f92154d80000004a66b230415940000004f2a5221deb5c58894c8986fa0000002c5ca29b4cd7455c6b118b47c4fcc3e3cea5740ed068e8ed607bfc978000001dc66d880d56f65a123095d5d4bc70cac6ba4646b7403898959c578d8df2d7078323a0b34d2ca34068ad5568558a2c1876d1c51246a32d35b8a62b3bcd4d0dc228aa6ec36c4a92b287df9ed98e91cb8ec7d00000016cc8ec2dbaf83f1a5e043dba0d9d1b51246de8a7356 0x43511fb72d59dd7b8cb12836c7ca5ad23db5f0200adec3358c732d2f3236554ee16cb12de8c00000044ab1f1dc0494b2683f82982298ef168e502be0000004c7133352c9553d94a899b1550ed529bc38054000000000000794ebe000000146bafa000000843ab40000000c0bae40000007c31b00bfb1f0730af8aef68c12e1a220bb1900c74dcee647d8611bf4308dca1844d4f7d26645a5b2978e9954084caf2014523a73925b24d5a9728e16457d618f392b02dd95e84900000005e41a731319c8000000289672))))) (pickBlockF k 61 (pickBlockF k 56 (pickBlockF k 54 (pickBlockF k 53 0xf903697c2dc176cae6000000341e33969215516406a51337c0faab7883de09f3cd003d325646b03e9becd1c2518d83b545f7295a595a2d59f774dc0000000000002dde9b22f24e6ddd25d202da28000001b968acd4dd7254aebe000000025aaca86ea56409d2b2bbd601d8d6c8d23e702502363dfed1d503af850d4647bfd198bef1bc000000e2a46c5f0eb40bf29812876b104e6800fbe37800000184d8cf0972634b65b70bc0974c0946afcc4642f12b72c9a09c00000009786500000024a51c0000000000000 0x773eb805ead6a1f24660f323f6039a23ed79e9e5c6a6029d670485b23ebb194ca18ca30e4600000003d80df886b68a11bc6848a93f419a491a0f6c8e8534359613f1becd7d16446a7c924b04bebc9ade5ac50a2b23ce56867f1b33684a30000000f9b56f1851471b3f9c8b66696ca136c31cd3141584d4e838d868393d3e9635aab99c80000008fd67a057daa401b1a21f249f18e3540000003a4f59c7996c062034b0000000bf79c9db3b18831d7047a0b68bb811d90d8aa1cce8053a1c623171d9f5acfcf11b54) (pickBlockF k 55 0x53713323f95c8000000da3565026daf9bfb1a16482faf1534a000000060695e2494be0000000000002d64095ebc6acea6c6d5db3399a9293c6512ca8fd67b453e362e8559c0f96f00ecb8c7a4636401c8d4ee14ca71c46a227925ba5f599ed926afbbc6f81e51a98808fdce66c80f326f0bc6bd8000001c39696fbba624001bf2e845587be4fcd56d7000000000000001daae4df445d1a45b0bb420d625071903c83500000032645545426f80000004c7f4029a99c998e8f821bc5734cdaf41531b1a346b4f29d71 0x7d6b3916ccd0cd4dcfc93456f60aab5a6fa4cccaf04afd3955043c1aa520d9564d48e5b2e780e763e08149b0d1b4ba1d967a0000000d195d9195ad69ccc54000000421c9787d98c819cc6651ac26c012d260624fc7f0c55806a36c32d1b12d96d86bcb7c298da38000000b29cfc9bb56878b5aa1e995f4eca4fc71f680479a3d266d9f88c3b000000000b21bf1ea75c4a11b1877ba7e75be3e1caf5f0000000ca457d000000178890cfa5adef3307d4654ab948d1a03b68aa83a86c6e5ab2bccadf2184cee4cf354)) (pickBlockF k 58 (pickBlockF k 57 0x60f9c6107318c4b668e6fb5627072b8000000075d6c0f0157c76092b1676d8d098cf2322b595deab500000010714a810837039833905b15940000001dac6f208dad3965580000000b74a66865136204e559afa8da15526c74bcb3b9bd5992514a896a13f1acdb006d79fc00000000000062622b3d8c5f49d98b4fad36e75f1ba10400d58e1ce6669a6600000021bb595a974d60000002ab5be2598db000000005636c1945322cb15ec0000009b6a5b0000000ec515e14e6ce8ec35d7e9e2a2dde9f837c6b60e936c 0x1cd8b61becd9e1ab4b49b846c0dc1c680000000000000000003a59321a665b5a380fa8fe57b36934008a4915bc06de09a46c0bc6bb80000018b16a800000007af3e11525787be8daf2c4615db23b144a0d584f6cc00000025c1bd16e6d2c1968e117927b02042b8f7c959ade8cc2ce46e7c1dc080000010e26da92fa6523812607df16da4c2da981e805692b80b389bd2c6b187d295632e1361e72d7ce8904a0ac3455bf23e876b5c5cbf4e4c27d6b026db386309f49e7ace652256099a3507d518c651aee4af935) (pickBlockF k 59 0x5bf5ac352f5b988cce4de4d672421a1a3a7a006cb8f84321550000000d5ad58ee1466e9c4578bca3d9a679c8a4e8ca6a6e7b8c5012c19a9fa31448c42fa4462c1b1aed81b5e858a858bc7c079a3709a4db427a8b6560a5b4e493600000000000005e2a5547ad32000000203a8facba45584763780000003e046a77a3562b0532b4f9180ef7afc1f236d479a31855d5a000000090f6722262b0000000220e6be07e254196a378db4915f88ce0e1124b250a361ad71c8000000b8a34f7962371e3e95c000000000000 (pickBlockF k 60 0x4c81b600000014308d00000001349b9a3d2950fc5b00d5267271f339046a8cc00000043bd633e49a996fd1b993b2aa8c847c5455b71fa4d69c934d8934567408eb2bd369100000000000005dedaa000000207acf61b357472fdb93815140be1afad4b96f7d65b22c635a175f68aae0b5400000006e91558718b698646d076abd000000203a68e2eca5c3e363400000010b1ac70c367b32e33c8fef1f966aaca3a88253c89b63e6cdbc0534a693825c7195b7b2911c1cbf8d46ec67163dd2b16e8150000000fb2256 0x43711f879d5ac3b58fa93767a209e450e395b8000000b8a46d62bda389569762978d4da33644c8338110b1a09d58e09d637d8101aa16e6d1c87669e2de6722e053a3d0ed509c58de78fd6f2189223eb51584ab4e6ca346c1770a380000007082cc8721455370b280a6d591e68f600000032f53f4550d140b98e0849a548612bd8c4619cf4f6d6db4a35626a2fa52b154000000520a47134abf00609b460dadef0d16c63debe8dae9b58b749ad1c37e3d4d2fbb0558c2a9f003b457c417cae8b669152beac2770c65)))) (pickBlockF k 65 (pickBlockF k 63 (pickBlockF k 62 0x2f1380c1b16c0000006b7b6e8b1bc080000000000000000004beab5a26ed2c00000082f5630ce4b39af59c192d6e8d5b84450ed39136eda093e4d81264646ceabe2f5d5a1eee6f8c115682e9abe999b1c128c488ec54662b05ab3e331687eb51897dd7d12dab88cd2d8a01c4aab348257edeb817c21f4ad4afa0000003dc12718e163075a6c096a56f2e6a290eeb159c908ca7eea5400000003cc9154596a8fd825d279d33bc04d145e86965bf563233ab441891b54788acdc0e7836dabf22a6d9ca2d68917926f 0x79023e19e298d0684ce129b6c44dd1da1e39e93c96b412368045963280000008640aabbd5727b1ab70c785901a3ac85e24572a76360b789d800000046f4655adeb8800000031a4b80000003462b2b1189fa18fae022723a890d1da1f75e83176e0f200453ad11aac611a1e388b61064701349bdc0f59c96c1cf00000000000003e6c99d26e8f4384349544c22c03896d64d2ae896a7d1eb5be0000001f366aeffd56f7f79ae19959cc66b4cd18dc55630e2b9789589e9f6dec9f36380263f1f4b19c0c9acec15563) (pickBlockF k 64 0x1835a1b5375ccd9d8c8f90b6c6b99ad2014510b738a6f9bc7214f4a214c31f5e0c690405c6e783dab14f75f5ed08c6029a5b117eb2a854df06e14d8551067332abf34bf1b4f8547046835000000023c4d500000010fd68c80e4b634a359c4136a02cd36f5686b29f035f9fc24ccce66738611bdb780dadd4b4961df46c59612f43df1b4ccacf6322a5a0000001a0ed586bc4882e284540501ab05514d84d4dee962547941ac226f1949916d8da3165346eb0a6129f883e696e0e36f70e5a3ac55a00000000000000 0x1c06b82cd8d78000000cf3b435feabc1f9f1f975568ad1d04512ad28add4d3d3b9ae000000000000007df9c99626d689ba5d58b134255f9f99628ce61da377239ab0000000000000415147890e393dfe49cd33af6ae65655049be00a69bc10451908b9252dcdaf84a39e17378a8744c5b7e72be41fa91d64d496000000000000096cdf47b7cf08d617d3101a98000000045ad04124601d15a4aa4a490000000334d773416b01eff1f860d8d680e356679e3eb665169ef7b1c5a4a541bcfc416d411d5b4ae0c9da55)) (pickBlockF k 67 (pickBlockF k 66 0x792dbf44555f02346a8b86d7e254a3223415f117a6ae44f247046dbf0d98492160488fbb86e31c1221a7559e21b8dc2056801ca2bb021d5a0c874f8e1657a3f7d3225f559c000000d7e6800798a299ed5c12054fc000000000000329ed59a2c6c50405705101198910d1de2429a19227e0000000bd29980f6b003df1250309aa0000000c81af0f5aa8c2f6521c06115536dadeee734b0000000576d200646a91436771c233b8000001af5d1400000070892a8c4759a06e244f124562be13e23f4db1faaacec5ea7d 0xe22b78a0116cb9a4d513235e71f33d36999cd636aca31ab566081ab44e0d9012f6cc00000043733d19701b50d44d62e99254b51b5be5293d8e148c00000088d92805900d612e4ded6526b33c497a01e58c00000111136275589a309f19c00000093d57200000041789f8b9aafe000000226eb32811195f44d00b2c3668bc93f963b155b4c6baf58d7d106abeb09a98c00000083b96120f9a3be04dc90e58b666515e7e253e10545addd98cc5a4e7e7ca5ab3bb895143b8b067824c4c70b32c9a4ddfc56d6000000) (pickBlockF k 68 0x2952ab0388d4f4f6ce2e3b647fca4631c2958000000f84c5c59493a1c5b6007a48d8639b6326eeb832acd598988fc71c15f0df73fc4795c0000000029d6f2b982380000002e74a914215789ab39240b9cded08deb4612580722db05559da960aea2468c16f0128d1d16833b8fce1123b31002fc064915e696ded7d26d09de2b2d7963169926ad1c37211392b00000001e626e69528e472d3205b15ae29f490821b6f35a6be9b6d5d80d54fa8adb5a1669b1889d5bdc9a8c8070d6b23b52b429cd2c000000d4ba67 (pickBlockF k 69 0x558a28315ed2c8398de0dd26572df4029af1c0d07ad6e3ac6d17ee303dfe51cbb3b1859fc8c05cd223add5a9f298d25003540c2eb300000000818def125674242c006dcd80d7e4ac00000019f2b3bbe809409b68e91527c0560a2ba17180000000d5d57a2379230b66d34082ae200000035bc9c9c52d1e04d04ac5ba7d6a91b92d191bc0000005ecb4f09ce3639c811e2ae4a875e36c0671ac33291ec000001124d626d333d94a35c083e6baf57c668a69378a96d803ea8b699b0553f4db7800000009b2bf0b6e8c 0x30e319d137ac28c9b6c134b3943f20b879c0b852003500000017e11f949a4f8e5fa7e53a4ae3dc316a0ed6ac4c3b652725b70c7a94979c8d6255a7f14563e06760d5a5f8fe1f226f47e9b723ca9111e6ce6e112475935a5958e53419569000000015f33d3dda9f1dbfaf8f1c27c2f651bc22e9f9cad6fcb0a2548611a918808cc5152fad2c25c19f12d846a11433b6ac5f26727e25231a679e8df66c6e13b4006ae2b00000002ecb1844b1370000001942195aa9ae000000020fab82ef4da97b2ad4c5ba57))))))) (pickBlockF k 105 (pickBlockF k 87 (pickBlockF k 78 (pickBlockF k 74 (pickBlockF k 72 (pickBlockF k 71 0x29a5b385e35ccb3b6a6526d6f7e9ebf09a55d91d351906d4608bc927a107188000001004e77798d331522958000000ba04558a693384371d80000006329351e1ab3bdd11f59028ac337b7263d5a28594554b6649e683d630000002732db0e8c6d42462542e992b218f194fbf8ccd21a6c4cda2c00000006068c80000003efd2a3dcf15c000000678b565db9a1904299800000037b37c6bea2980000001648e086927b7b512b188091d960ad0442c788af62d397e4d4e376d86885820000000384d9522a0fa9fac7d 0x306ba3102e4e103cb6e78912d876b58cc404960000000000000000000d0d4cc1f7b5635341ab2771512056dce8445d2a8a3582fa1396ffaceca445a000000178898d64d69e063e7a6a6c2f8000001e244aeb74c63491e3780000001e66d63aca640000003cd517d2478c6984d69349ab41f095d40c98b400000071b023bb42df8691cf513bc6d03d23e913c8cdf3647e85447e50489a282e11df61adef6dd7a7ec93e0f4d5bcd33cfc3489453b852e85115bc000000669c6a0000002d189183ce8de341256) (pickBlockF k 73 0x59a9328cf3161b688e0b2036b57601a9ab0510d2a4bc02e347869d22046ad8c0ab04a4bab6a1c552a3fd6d3d00dce0000000558b39c188d1dd734a8ad515c000000145a515d82ace80d256285ebc313515c8f38a886ea46000000248ed8d8bf26898435d890f39309adbda9768e0000000171b1bdd05f582d6e4adf46117a1a3b05ad5800000024645500000019a6971f778da66537f0000000000000b244c0c1526646e1c13f6c94a14e8de91cd685175b1c139601b3e8cad4ba4b8c11aa23cd1c878fcf4911b56 0x1aa022846a8dd21eafc1818572b7e3216d05151574ad05b3508bca3006a09192476a65d356f7b65b645e498c5a1710984c6e3c1caab1199ece380be76b5802a89b4352cd550e24b2817b64341da30000000d0d4b8a8cc7c079933c50cdf870e690de03530000001880dbde696ce0000000bc5ab31c39ea1f24962c836462f63e17d6d222988ae63ae702c71a2aed2db0e8528ab77c6d391ebc26bf1f04448aa2e026c4351a5ad792301766fa00000042aa2d2c9a95e251089076255632236114edf966128aff3576)) (pickBlockF k 76 (pickBlockF k 75 0x352f5896694ac8fe56a4bc3400f151b8e3c696d1b035000000256453c476088902e7b76a51d8a071e8c51ae003dc6c4c09b209a4d85fc46c011f8350000000c55161847ae215ab79214b3834a68d05a24940ed67e7bfd1d8664d50066ae2d4927c592da5846a99debe8db18a27e77c12e1a3049445f6c9143c6f59633b8b1715c00000100e25749923e201ae0011b6a8e1134b310237a2ae9b8836afa00000050fab90f0c13e1894c8000000832db58cb558c6736ac6b4c7d49eabd20299e87e78ac8fe46a 0x3f3ab230e31adb4c4a475b26c592da18b1119dd8224acae4701b2eb8bb8cd501ca46ae8534b30ed23941611d8cf8d000000012d91b8000002314cf41beb404b263b247ad50d6f6cc0000004759a29876d3cf53ae099c3405896310d8b1f1fac69654646c14dd36035f1f46e38a81c938c0000000ce09b20d16e0d4ba3f0556bc810319c67d6d804eb441e1a2d18e6d6d4654b849b6780b0e2c800000214e6de9f81455384b2a36ed5937d2b6678a5b1c2133086e91c673ac6d3768070b6be82e4d90ccacfc177e80) (pickBlockF k 77 0x4806380a20915827718fad16d86de361a661b63158fc32d56b0a10228c555f8786ad61b3378841daa164d155b856a8da657311612a21a88cc0000008fe1257ca6b28000000530ae033fd6f00000022729502356ce0000000759b00cf4094ebe4a851a36c8c563d3838d8d0a34f871e1471139b78db79e8caf0480000003ce52fba70968c1c8c607a45b4461aa0d5ad906916feaf32488b0ab2bb42dd8000000e8e464174d33462b158e276ca6fb4678bed2a80000003966a8d002444c72b2876a17e286ce69f697c 0x6cfa2a93ab1693096fa1a81248a2d280000001b3aae10c2b6c000000083d6390c16fb0563566794a2a786de0000000000000244e2a8000000e72ac867893505da3e13eb9e9ef3cf40c0a5077d2b92a775f18e104ad1c56027b1ac0b52da1ec0cf6746366365d37bccad59d646acccda7c821da5b234db0a9504ea62a466d32bd80000006c3af01ee36c4cbd363d491f8000000d424702be42780000001d7cf03cc4581e1a310674d41a9baf2e7635668ea3f419b1d982d6c489eb6c11123f99a91a0c4b6c832d36e))) (pickBlockF k 82 (pickBlockF k 80 (pickBlockF k 79 0x3ca89903fe688306c57558eb3000000067c4be41506700000025cc93c908486b7ac5a2cb42fb3f6d68f264ec0000000000000e611f0a63486b4d57074e12b01e29b06cc4d80932640000003ce85908566aaee7347752da287571900450b86cfb567736320000001c8e6a8a7bb7400000035e8d1445c4ac7dfa6689dda39880d9d88a6d8fb4c554fdc36997d1549ac8ae00000072962b8b1f5a4a7b8e220cc70821da1b4595bc7086e634b5600000002d189983394cede6b6c1382b40c3495a3148da9dd358 0x4adb2161c951662af8095b5603773c127f180e99ae09f804535ae3b2dd315c728af4c10466279d2b1c7159db9b6a8000000613e2980000008ffaf47d2d6775c62a8000000e5791c2ee46f815e283cd516ccb8ce2c43937700a3834949b221b8d8464c63194d2b10e55a1206adc00000072d9b825cc92cccaae4e1ee73312c9240ec9519684acc13d8c727a298e11198b8dcf46b5e7263adaa148f5c81f2ad036de7271a2bf3d8c1f4bcb06a3f1a5c0e393e0b399c921c6ac00000000000043099fcb3f488000000) (pickBlockF k 81 0x78922d0f2c91182a28e000000128d2e45e49b514f8dc522c5a1e492341c29f02b9688bfea5648a9be1972d510d46d6826b8c3e4d2b39d8db9cf16ec59ad7c479abf890c9519baaca8d656e04bd32800000067c6b484c47803ec9a8ab49106948a084c6785dff403688575027acae363474a21b600000007868cc48d2760b209ab42d5c0b7b6c298e4534dd52f8d05595abe6e6f46c6c65292e341d181205ce400000083b81a1676d9d66cac621c2546a5db78000001ae68e016e56b4304bebc04d3569dd0115eb5a 0x3025be0c8ad68f832f8c26a47791d22b548df82bdcf50e0455558d2200000010594c083bb531f3123bc4893521fac800000020e62d800000025a6c8060e7e8bdab41f248dc00000103e37c80eab8b0c71e80000008a9a6b0000003f6d5a582a8be69527c496d2a209c91deb5d001f527c41163380000002c28d0834363168e2e38d095000000108ac635db9b1b5755a800000000000089dda58000001f166e8e3326c00000034489981e624e643a566a6e37a9a4d804d26ee03415e1622b5c52f1a17ea68ecfe135)) (pickBlockF k 84 (pickBlockF k 83 0x1e3e97cc504f80000004321b23cb9581f772dc7cf48c7ba6b2b4a6db90c18fab27a46473a34392e911d678a0341c5d2db1b64606d9815c6ac83e35c0b292a0894db20804be0000000000000ea35fc0000008aba6c0455b23dc21f5640adf124d66663eb43d819dc51008aa8d24c0216b4387b9e4e388cef3534f00000040391ac83e8fa5065672cb6b986bcd700fb6e800000044ddaec46b1f055a9182a414f79b73d0000000b2dad201a2350000002c80dbcd1b2ba0000000000000000000d3006b053244 0x8945243a5cde0aee06ad650670296bf3984db1ade28ab2c5660a2e2a2ed29fe2988deb6b45a0000001b10d520bd8d908ac5b0354bea2a6dbc195688f6cb7e7591be3fa5a01f4e6a0f35347229ebb9e871c22866cc44c17d7391258000001ceb8f8b3256f02e1be88b75ca1f66c45d9235760ab780000004716b48a9a6300000003ce114b9a8e400000060aa2bb77d5b867c4ae79795c4e5e3e8d879e20cb8de0000006e2da80000000d6aadf121a7f41cb3d000000005c6965b324b613c92c398951e4bafc80a235) (pickBlockF k 85 0x6f002fc274d51126cf0bb746f886f392d14959c684fcae6366395fc11e72d4d93e8de061c7c6fca3f3db2db99f24db026c6f27b52a24475f5b706babb734b4c72b59f2517de65afa1819576b3b4005b0194000000f1225310b2bc149b59d1b08acc4e35418f73da63959c1b0cfc2c827e74d52f9bb0db867c4d60d5d6768e5b62fdb1b10e26aa142466135b3c1bed5ad2376a88b23560000002c20d94c904e0d7e28c66522a8e631a02778b46fdc6e7d6b39c365200c65d007f8a7e6a6cae94a25750da8d0000000 (pickBlockF k 86 0x9d91abf555bc000000c10d784a54b6b1c09b1f07700b8a25f61feb407c85b5c8e4acf07b5a3966b03f60578aa26d310de7e65a922113d5c01336de0000007cd9adabeda01c0e6de0963560000001c7853c000001098c7008e1b019e29adaba4cce78b6c22581bb46cd5061a4f8e68a7d71dab4ae4c9587152aa3664630000002e84d8db5d8de6205627ae2be2e6c99400000072138c2b45ad1deb15142eae0db48354599ab14c68dc60e2881cb37e229ebdb8a99e059c8c40000008bb2c607ded885a78b0000000 0x8a51aa32b2d51eff46e28dc5944b6383beb19a07acf4d2bd7c3bd2be949ed90f828e08ef9546409ab1cf99e1f5acf600000000000016a719458f0ce0000002eaec024551f8e3c68e44f27d00000021e31e873026a948d6588d5a2a5175c9d8cafa38447e5d09b39544d98d376d078a2540d4237b1ee9f0ad168c00000047889a80000004886969b6a5778e123165b5a0e998f889ba4b0a213f363c91000000000000056f09bc3e4d1c000000ccb56b3fe8a222af9ec0000007d6b6c5869b241eb1b059c4da964a66))))) (pickBlockF k 96 (pickBlockF k 91 (pickBlockF k 89 (pickBlockF k 88 0x5455b040755c0a5c68e00000013602aa36ae0116dceaf70c56000000105405c5686a6244c60000000304116e0ac06a56c47a0000000590d581d96a83ba38c0cedb63f8459c0000000000002f1235b5d75c22988d6c9f3471edabe3be89f875b4b800000080702b97399e9c1c8df00957068b9a28319161072ce415ae795ed2bd0000001871ad600000000000035e518c0000000000003002bc0b1118c0000010f7561341e37ac7099100f2d600000000000017880bd6438f88a9a67566e319c8de0461746630ba3f 0x31012e91320d496acf00043590851b638ed5cd1a0ae02cdc6f62333f00000005888decf4c65317d36a1555948354a8f2c47e08fdbf06f8d944f98f865c6782f1237b8ea918cca4ee45b464324a303da8dbc0000009be93b7555b22b7d1586cc24ae6b3640000003c051f15ccad67e9c6700000012bedd1e87afc302e8c7a062d178892d0b1ad70ec347031f391a30959408ad48d5570409dab36509b00000007a9a53163db385b0999a568d03a3365403ca08a85231d4b28ab4d37d5a3012c09b18d0d98be5fe360) (pickBlockF k 90 0x64aa3e00000018bd6fd17526c261da99b3edb17824984151638bcabfc3279d1c314cc55136a163db2c4364d40ab4cce3bb5639fdb72ff320000000068537033c62b11bc495eff26ee1123300000038c84ec000000c70e7259351fa5f8db214e8ce1a84635bfcb300000000000006fb15f3d7a338000000000000709a7c789097a3cb1f97666cc00000024b4ab23591c8c508fb010b7412aeb5000b602017cf000003f6196c0394a554000000a844560799b3b5f0d9000000036cd6705c9aa079cd9d2902cc000000 0x4f49aa2c80d8db0d6d80000001d8a29913d5c603a6fab3656b2f122d8676dd800000016967884d2320290daa2c44b68fe57e00000041ba9305898cc0f695442aa344244db00726a822745705dab8b0551be27c9181c99644595ae8a371b46966a00000007960a6a53b5a1b006d81daa5f76a1b242c79c00f44ac0f33636e0d3e3440175afd4d8b74c537190acb2051c4000000df55683a3032b06d1b17f168a00000059352d92ccdb17144760000001e2a2a1f4b1bde5d8aa63ed786f0233a3af5e0000000000000)) (pickBlockF k 93 (pickBlockF k 92 0x456e2d089d1bc2ccad0ea8e82196ab3ac6cda0b738ae82cc6d0000000000000d84af485434452ab401b3f9e938e688bf54555102b7188098d21a4d8699d7e55263230545bd68c6dcb2692f707db229d35c10d24ab10e2542b463298eb1b027d8fc8de364558a303b2299000000000000034cf3b26c31b6170afafbbe725ecab895fada0b6646e0000006c01ba000000086b8fcf4105c1dd5be3ed79c86ed6d865c26e4c71350000001e2f8d4639b6b3d7d39ac4a05600eae4000000821d198594154b9cce48b2b5f 0x420e37379f5a082a8de496b5a80162a000000229a4c696ce7a744db83a6ad7ccf1ade145b5434aab817b28ed29daf014486d45cebe174c094000000a1f27e000000000000114e6dcae7b488bfdaa0000000c3b46607a27c1ef92a380e9b5e384ace7335672c9aeb1eb1f0000000e9c35a0000001fe2911aca4ce3752546aceba014d5a01588dca95b5559342b9b72958e6a4a85ecb4b62fa2c1f2649631c6c822745f63f1ad32b71992c98cc1f557d8bca3115dc4d42ccac81e756f72a1a28888d5172469a000000) (pickBlockF k 94 0x3a163e096c91ce48ae2a82b6419e92a368d5acd0728eb6b470026cab80ce9f0d078be7af82f25ae368000001e056a8e7eb607a253e2e288cc65a4b4eecd6a3101a385109f11d44c8d4b93f09d89ac492175cbfae4c1fe7a3b611a9d2962874b8d8fbbc7b455f390d239c92078c2afda453a0c360efad91887ade7e256c792daa13051f0f1f8df0624595844a7c4935aa10eac2e53b6d08a12287dedb89db26a447a50000000317a5f4000000cb426c0d49330000001fc76e0728b6f3ca63214c31b444e494355a8c (pickBlockF k 95 0x5deab321c4d65d64afab1137c4afab48c475a1428ac0c86d7e1770229a9290dae95188cad631e1a2d857b9c8df68deccb567653dad329f1c045bcfc5ecb4340e5a0407a9c00000003683580000000d1d184b6f6fc41ae7e81ea372c8b1f0b2d0ba0000006385373c491a8f856a832f36f0d409284cc19400000039247c1449ab3c055c213948a00000063dc1289571a8f07afc807c626081ad368d59c8352aa00000061c631b8ea094dd8ce0b160674b65ab21b8dfc0000009ba85f3e9eb406e1a017eb08af1547d 0x7072b894811fa2da48848423b6589a58490df9aa48fc4bca370000000f39581a188f4858a5a897dbf23cd1592a44acde056b0000000a8a13de58cf452eb59229dab2dd316c0f46f8f29d63000000425c9ac91f09e10d9455a41b041c3608000000c38c6f5f8e3e04ed5951536d7160c7073c5ab4556d7231b69eae7c660000002974d84c464d84fae7217362c30551ad1b8b14811b640000002dd29b86dc6acf9b25745b5b310c491977acee5e256700000000000004ab6e404d85f739e4620d09bc5a56aca20567)))) (pickBlockF k 100 (pickBlockF k 98 (pickBlockF k 97 0x2ed85b957968673fc7d0b22b7b05b1edfbc4f83372548bcb3992d6db009b6b6cf3b4f638ab4400c9b00000004bc5800000000000002298ade68395747f2b325171d964d05e98e46527262caaf2d2c73e4a8d7767270e5b5a8804fc0c74fd121c7e7891378b911a8cc16a87af45d7bfda1b6075a1aa48e40000006d6822b85f5a01056ac162b5411113f3fcc53582aade00000075b23221c69f1abaae4000000000000372ed908ffce4c5ed6e06a5a2c0255c5e6a2ac61525a81592c121ad9922a8f8fe1165 0x8a2122425c96c00000090637c71d52b20d0dbd0214a0741d7a1e1a37177cd9800000040ea6805934131311a5fb22fab748252580ae887ed81c68aec0000004656338cdcd516c68c8000000566e37b19f1900a54ee860b47444d269c7055cee14a605b36127a3461ab31ac0000010c034a16733f045092478629a2df37568333c2dd691856eae078537c5c51a9ba5f5a40000000000006dbab42c9a94c00000062005d15f339422b19ca8cce4d2e45500000035f498c0000000000008611af3a2da01a21ae029be80) (pickBlockF k 99 0x5285360c1adae2f2ce48b25671622b780000000000001f23637b422dae284ddaf591c838a5e3b8523930f584e70718e3e3721b313e309e9b944a8ee000000752ca38e109a94ba6db1286800000001d971919fc6ce99cb580189360b86d7c0f8918845458000000035a99041a6ac2dc56e48a5b1c196d1c65a6d41a247831011b9ad20947086d5043a370720aa9c6e8d08398cee3dc646c0eb2000000194d6b0ab1c666a5c9780000010a86cc410a446a122d23cd1814c48ae04db4d34fd2b38995f590646862f86c 0x7070ae80000007456905b637c61511a8000000dc2700f63c706add221f248ec3030be0f31676be9af4436df9a106a8097d7172a1a982b119800000023b3444ed936237d9c8000000322b5803e6ba3cd514c3284c80000004080aa3a889a0b1d68e62023b798e32ac275a4f3fcf880bd687ce12a10c6da1ff34a0744c6526b22dacb15cd643af80000001e9ab397aba022434db04546d462cb73770d58827b1c58a25500000030571802916a8fdc57c651032a3b0d140000009c5c640000003dcede0000000000000)) (pickBlockF k 102 (pickBlockF k 101 0x87d219a60d9065a2ac00000000000019e35ad37eaf0e4526d5d9e37b4705f62f2cf682f56b2324b729b2971ca50aefe326400000000000003e48be53dc7d5c35aac564e3185aacef6e24689dda2ad529b84b6ae113567a8c543686731a56a7acadc0d780a123f36d3595a846ac9a0c556d42be16df9c8e296863399354599ad00000009ac8be19ca651b49a1a1ead9059b8a61a826e729f38309b1bc00000022735f43d5aa0fc719a0bcce422e27c173f4019231e83ce6c7097c6c237413a274555e244ce5c0a64 0x2b1aa1b10d780000010aa966462ebd33dd1a0d006d8436b6f1975c61508154000000c2fa445ba6b5b05ad693424b81ea46700000007c89b41e78f8ddc13588aab841a69709ac8a600000060a8ab9c6ed50000000a50c6d4cb528097c99065a4ac13346602da3f2d2a9117e74b80000002916b384f518c2776b413d56350563a3cc25b1ca56d68fd46d0a5e3e0b169592b04b400000025712e3c4859c9706b0334e72843a32a81159899e8ab1338335c511ba7ef9f89876968a9a3f0561b795511920ac8cce93c67) (pickBlockF k 103 0x47f13324239e01c88a81f245e065e36a40b1b5eff47e64b835202d2283b69112a06ac0e70451d362d434e11405c6de2c7d6619a6bf8efad59b71ad05a44641a45b68000000d5e6ad05e36c613519997b1fc000000f6337c8a542a44b11940000007884645f72b90c4d5c8e464fa2a284700000006495d91bf6a900602562dac435e515444e6d66afb54341caf8b3717c57f6b000000039833d45e51f83ef8e6949e702f1cb2bb18df4b3b0be34745370f536368d15976ccf6000000890db6a4c2df8b018ee94fb45 (pickBlockF k 104 0x5496b9444518cd3026ae7636c789231a3cad100000009fb96e3f6db60000000b7e26a8825682356323c46db21846e6255d6206c022c5f29f11e6cfc0000000dc1b6a10693400000041b27c3c7c2b9f2497c0000006b5e7a0000001afb5fa2f28ac410c667d21b8410094c0000010372594b52b3b305a01f9dcf460db48880637a2e35c482a03e9ba9577b07400b911880000000000003cd636b23f1f00000000000006a5d198000001f366d670e06c65f2361e83e28000000364f802a2e3204d6d8d6ef4dce57d7e 0x6456302cbadb55a16d00000000b72b7863d18065a8a717da5989263398fa9d02356d613e9453a25230000001dce2be5b324704bcb2c0b55bcc40ad659db473101ae925f5e017f6b9043a4700000000000013944c80000002f85b8be6cd9c5eb474f5c255247ca3b11a9b21614cf10c4500a2dc62182d74000000c44c5612adb3259359993e6ce9675641e05be0000001f11ad028967e09eab5a1509f9dbf6a871f5806262390000000000000454b4d8261ad1ee09306696dc000000177236bb4c0d5227ce115434d)))))) (pickBlockF k 123 (pickBlockF k 114 (pickBlockF k 109 (pickBlockF k 107 (pickBlockF k 106 0x10680d4555cf4464a6a5da51ab8ea9b80000010c0b5564f9b5a1f75c8d30acace9b540000000ea2958066ae0dc8e7000000023cd184d698aeb21d700d40128000000388ace98fb6c040b4000000010a88cc62056e20f9be8000000c1c8de9a0b4721deb3971a494c5548841cc6b33c5b719235cd8ac48a8c767226782ab16f1691fc4fce2b47814aa3f2ac51c9bb94aac1524620a8b3b47158ccbd8e618505f341e2b9212dc10684668b345a28809a22cad4dada6b486cc6565a339096f1997696fcd7a46c 0x3d0e9551e68c473fd727cc1aa39e39c9e24486a7357a00000018db14de874e6f93b4c00000008a09f43398d458917c00000000000011c3ade63196506bdbe912d199b4c6dae9c156341e2db89d5a03078de0928353101af8cdad20000000c16b6e1d4526389e9b8a4e8aa79c568445eb2a48ed1e2f28c2eac46c56ed362c9a11d64d8be86a46735b22d00000016ebacb08ec5b1a382693ce97dfdc8fafdf2448b533c1796db005a8dc5b9c5b166a2a800000221fce48d2c557ca53288891eda42ad0c26a3f) (pickBlockF k 108 0x14493fb792d88482f1505346612d919800000164d6af09526459b2378000000ff18ec255a6b3674b2a30f5e86736f8d17b6808a12ead711f83ce6b7016b560bca3634a0929da126a22247717c63e2cbb9c876a48caff5712dcda9b958d58000000e0fb5c6931b70dd91f101a8c692726c3c79bf376e4d067c4defc656f635d2217351a9290ae2c7d25d00000004135b8f0a6ac10a354000000262a910cca6eee4516d000000000000201c8aa311c7720e6b7b59d600000000f3534b057db221635bd66a4b6f43c54 0xe49b62a4a971d824dc1f7e7e00000000000007756ac33be804319ae4572d814f8ae0000000783e2b357d9c90a84a8a0426b00000002aad948350aa32e264000000016c9f80144c8b7fd6b7f463300000010e24aaf8147e0000000a2a1f630b8f80000000d35c71d1959441a4b6365d704225320a795f19cccfca2036b76fdbe27dd1b05e24d84f3a666e5832b6b2d521f246f03702f0c912a3e5290d0736e07a7b630592304246d1cfdb6c902fc70821d25bf84991b4c8ecf9ed7039193f2046d58000000c57380)) (pickBlockF k 111 (pickBlockF k 110 0x1e2a30304159dfb20face626c5ddabf0ac51b19328b200000081e5b314015f8e42d18ddcc58886c1a89e24dd3f7cf68aba7e1e1a3191bd1a459c8fc1423495d812a0b1f5a10ca6e8d4b35b4c7daa00000000000000000004266310000000c128c800000016cd26945a1155bdad82c435a8c573f23cd16891f29e28926d6589b3b1311b9f61acec4f57c77d23500000005b06d863ac6e0ed42e800000140a48a41ad766a5d23b0c75e8b72ae0273a4c369ab81388dc0cf14deea1d6e346c2f047e4d4979466e5ea56 0x5ba52b26da94df618b4fbf9454c21b68c1b59c90868ef1256b7295adbcd4d4c000000cf446c7eb1a19ad316d5798aab202628a02c6448213e1484d881e83480702aadfe9a914ecf008dc6c0c96382390d96181af8266568552e3444869cc3ce6be943d7e6bea3180000019688ff07b57035662dadd317c02f6c80000007cc1b23872d8d0834de2de125462ebf00000014e16c831ed661032be0f0d58d0968d8c8117d16c09a9a6f59118b4a4ecd36c86dabc352c1561eeac058bb6337b9229ab359c3504cc66527f) (pickBlockF k 112 0x14aa331d28e397678cecf4672353e3e1cff5cca2d48800000041dd3601f51b168cadef8cc5612d63f28e817444e8c6ac423724a1aa12c1584ad3d007cf2442f2c9ac2aa0544b64fa000000146d2ac22f1a80000010f9247000000141651d04d918e4eb6c4c6809879d59d84faceda657e1f623e394b15566c4a6f70d7d0505b84158db98fc6e0f19c573328370ba6918989af908ad6700000023cd1f9fc348813d45709eab79a671d82ac4a86fb35d4c0d309ad6df8bad4c8854266431db2af64d946bc8ccb49b66 (pickBlockF k 113 0x1a463f16fc0d4a47af4b464573dd5aa0610990a252726fb05d32b23821c45b41686f8814b602b051a9c0d5f1a06cf4efa47261b93e3920d1c000000b8a25367312b3fcd16009fcf0cc746400000040121153338d9016d7d5a2abea248d8d64d2bee8f58c2be12b22a6d8c000000bb4e725c5123911f5e8288afa68848e4a614603ccd14000000f1535a5782368ec55f4396afcc4667318f6b921b89844444a83e6047000000283cdc115346e322a562d9a36baa2dc0bb70cb12e45c000000000000068eacabd3578 0x241a2c263ee30b1b8dce360456a5daf81035bc8924e8636c5783413a9c52d2dc1c6fa62026b3a262bc5200fc3ceac6948b560000003c96dd80000000000003102b1b1589740000009cc05d079919a5175e959c2cb026b7c814c9228115a148ace44863700000003d989120d7ce0906c6d00000006fada94d64ccc26a4b6be836a2cad2c0a54fe9fca4c74bda59bb4dd1d2f8ca1d13607a1d3d92e0dc982d6fc7d7d600fbdbd8b52de0b492aad54b7d68e13e8fdc95818f69e2cdc631695b70000000000000000000)))) (pickBlockF k 118 (pickBlockF k 116 (pickBlockF k 115 0x5780aabc4893c31f8ac48424b00000014c39c1a6c8c689d455519e3607d515c73046ab451250000000000001d2f2ca51f57256589a80a758d82d8deb325678311acb8391f591b8a876257c1231321549200000000b26a5f86ad2b16df1f8aa28ceec12663e4eb2a8955f8ba64f8770a3f7fea2d000000009b6a713b8470000001ab318c7758f8efbe72679da3961d1547518e4181a53406937016cdb53f7ce691556e79493e2e06d9da966aee1e96d639ca228a8958b8148843a3543999a392441b1a61ad01c446b 0x74d5a98f695e16bf06a813c5700000018d71b4000000b205670000000c7b58da2e48a0000000cc23400000011a5afc029a574f2a3e40a64940000007a7b6f3101b19f24d0e29b8d0d1d0448904a78e559dca6347f0cd5600ed6b828f116a14e6c636934f497c32a61f5810834c614eb6455e5bea9f91a15364d1166a548c51bf096c8ecd9fcfc00000029ada8000000000000105656700ae3011ba91d6c80482f5b750000003fc1a022bdacee56a725951221830154318ac0721b4472681a18e759e3158e42d9b45) (pickBlockF k 117 0x2aa62a1e89190607d0046f56581c22a8bcb1806777181ab35a5c5093c1a35f08de04a7c946d8bca37120895c9db6cc57bb56737232b52e9bc708cfe65c36e3ce529af3ed58a6349f1783648ab2362cc8d5851028b10de7389de2ba32b5bd286af913025c25c1b1453495c979476e8534731cdb7986ed618138a839837c1b6e3634311c9a9b2be5203545329b40cfe0d4aeb4990975676419b602d8e3200c4cc1e7d7c09f422b05ad19ca50aa0cb46064c9aa97e1198b9c0da0d6a564c5e3e8c6c9988478bab53a64 0x6d30b6c08e9b133aad0d40b6447f33fb5f49bc0000009da67858592c17d8d60bc44d650157e4c3eb83e6c8ec0a74f80f326b000000248f14c37d6f4e6be801cab3db4715861d76b85eca3f56f11b8c54954c2a4ac196c683e491f8000000ad1aca33fb5646563788475c0a846b00000008601b900000005d34dc0000005ed73a1ad29f060d6961e736b0000001a54990e234d81f7c5700000022f4d7cef704af7fa555cd9b3352f58cfb64b896395d44b23000000005038e4445164658a37c01cd7055baf0c8057c)) (pickBlockF k 120 (pickBlockF k 119 0x20a8b7bdef2098388b49a0b4b0000001d435c0a63466727c540000000000000c500fa0000003801aa321b1dc51624a6b64688761a5b22c951cad6f8e16c7d1395be3a111f4bc78cc923a5e1d463d2b7d1a52776d4c31e7a00000000000008d45186fb353000000191e4d07d06f8931d758476b7acc21155634ccade23b7195b1958695102707c25a5684fe2b83382d90d59adea3157e1385b845a8db0c828d10a736b113a339ab35ad4c48b6bd906573adbe0000000000000e76d683d06c145b8d1564d466451b64 0x832da58000001ceb6d9077c5400000030e358df9e09e89326c47a340107315da9b8fac27c5b1969a5a5b39c8318ac2000000454d1db7725540000005b334f6c7a463fa009433bcf310db764a7c3e825f5e05becf0cdac680000002dd716cbd949ee4506d432eb007d51bdcde4fc5e256f5129b93a9691d8f7ade3c314f6c7946000000165dcf4372c88391bc4853ed505144d8e97b5d4a652aa41ad1d68c4aca2547b341eb3b593a3121ecfc73326c2ceda5bfcd5f99626c6e5fd6a5701260bd6df61cc6d815db4a) (pickBlockF k 121 0x491da796e4175871ace2b45715bf1b899231c90e448a1fda7c60a8b3bd62df0277aca28856e12d9a5b09e0957cf68ee0eb540000004606d59e634c8520a430000000000000d072ce0000000000003838d2d8eb8a8f3c46859341ba1a8d8c80f8d06ceb4567c93614c691db156c4029d6b4df4a99df29151954aecd9455701a3620f36017cf696de2b7e00000004151c0000000f0137d3341b0422e9719896b8334b61512a39b5095f460e8fcff026c05b34045739c85986cc19de7318ceb3c1271b076a4ac2feb70 (pickBlockF k 122 0x56f8a6b0411a98736b8770a5f374632000000221bcf6d5414561351b80000022f249b120847183637a64d1f1e248c514038c5aeab4462b189dc946e6db1552dc5b23c089f044e4d40ac0452227402a10d51083ace029a670000002dd35bc0000007d2c572361b60000001dd9ae4c9936d242123800000188c4dc94595d6a5d1b9a1d5f000000070ce72356637aede958eca8ece1ee701622b1b4999f9e5c2bc60837068e2b499e297c00000090f35e00000021b8db48c98df0206788136be14f691a2d46a806a367 0x1139a5b95a1f5eff6aaaaca441449b6130e17a2e4ad00a925c5c522fba4f1bdf306fccb4477055532b0b6d718122ce13d4670000001a0f1adc48af043bd6f1c713e428adf9ca18dafd645500000000000021866c4556b565dba3180000003686c07e9b6b34fa3e046a9157924c874c3561a56be88891ce08a8f8a8ab627ec129989e97052826ed0c4587ba2b803261120cb8ce48434f0fb5b82d2ad101b18f113547a6729aa40b4d6a2f34c8c1546700000019e257d34c6ac93f84d0ce535a16359c68e8ac652246))))) (pickBlockF k 132 (pickBlockF k 127 (pickBlockF k 125 (pickBlockF k 124 0x202ca2ac9a17dd7b8faf7727000000038ad5d22c405e5e3b66188cb287ded0c0000000000007f2eb0a3cd1b9e3b4ac052c72381f4030e916179c8ce77bd7608d5378be8d98673ade334e7e6a5db39734df872e68a040d677265a2a0041393444e8841a67669d3a27e71f1fb26f845c27e4a62c0243c9b56e98d6d4bb632f652394189985888ae91537e623136311895a28f8c42c5c5b0fbdb035db5c125e8e04b86732ec92d80000000000005526702582b4869adf901aacf0c2466683dab27d89b0dff6f8cc5377 0xe4230263ad362978d289bb657071afa72f5c515704aa2056f6733392cb0999a972ba94fc7c0b0eb717b292d8864c45d93566f01b1b662494f392be0000003999a19738db141a8daf1216f5ed2b940d91500b88f8ac624d3885bf000000015cac228da592ced2f44fe511c9e8aa4bf8573285330ed55f40000007dfa442da02294579ea286cff14567a88c53e0000000e99af828937e8a409f00000007508d80000002a8a32ab405f10dc46ec9945579a9ab87df1dc00000012ab6449a9b6316e96cd0729e000000) (pickBlockF k 126 0xb6db81a0f14e021ae8939b8e0000002b52d745126dc769258000000089cd5c00000004fd780000000200d9214bd000000007212b82240da183e9180000006f002bb131169654490c1526e11923e08db9e20db4a4aab9347bfd25c13b9e1f648ca32d3460dad2000000000b6cf441b37c23ae2d1f7e494cf14aefe8a7e45b9242062d941738ccc16c6d61974028b2db103dd180000004351a3b276d508238aab09d612708a2b3cf5f1dce6be6a6e735dbab380000009e54bc00000016713b94b8d2dde9ae0674672 0x2d9f39044a9b11660ac0000003292b2a2b91683ef6950fb36070e5b3c196d9c12b8ac10d8452802bb2dde0943508ce9fa56a7089a3c62a1bcbb4acab4cb5470b53e19955cd0838b4c4c4614b252219e358dee78b6010e782c711d83035e92e648e876b640d9e40349c91114e6d8699a6e491dafb289190898ac2b32a5431ceb79bf89513750ae25597e5f3da79638914f5c09e000000000000000000000000062fa6145909ab576d503648aa5b32437971af80000012faadeb9157057092a2af31f4834272000000)) (pickBlockF k 129 (pickBlockF k 128 0x2e7e2b0000000c736ce433c6c5a323186951b0cf146a51ce702916b780000020cd24a93fd7e77382b87de559e2a8b63f1c6a0000002df81f61b2d003c646c6eeab042255c0ac1aca00000038492b2d2b1f81e646e5da356848da7a864db062f4a88a713578e22ba1811a12618c85c73557295b38a25159bc8518b77a467379333780d2e0cb6c6752a44063da58b0f1b118b6eec1514f1f3125be0fa05b338b506445e7886b40c46195a8fced184b48455f398b1159ceca8fcb4a8445f8da242009ec5d3aded4dd63 0x35adb9125ad582b56f01f5125261daea156dc0c404cef354573af11aa631150ab24d81efa654575a3b7ed195eff69ee4fb6837dab73f1959df20ac4678a6746b23f35bc1151856b000000014423300000022972ca00000008febd09cad5800000108027f7fd6340437198ac18ac4b9a4c5935af80000000536cc8c824500000023f51fe2988b6e7637e1d8a3e9b6d9e91656ca06a36f1bdebe316f5f5e248a68a9a6f8b10979c4c17df968d832d45b616ab1c4c5191eda8cd14d56b19fa323c48d58bef4d8731934) (pickBlockF k 130 0x2d99a3800000005a8d80000002bba3b39175c1a97696b26b4348063e2d355f0d598bee3e4720000000e665b1fd66a8c9946d08d535af115e895f0681ae36c38f1a18f0d1ac99e4a862592506902abd8c9f964b8ba142c7829743681569590834a6d5f13f6e793a3ff559c000000fbbe7e2682290bab1b0b7e46a22746b000000371e1554c48be82f25f8202b8bdfe90c000000a8b26d6758b600000004864c87c92433e05aa3780d7e10e2ba23323579a5b5994915cd10f1493fd7653e53641001780644aa3eea56 (pickBlockF k 131 0x17e83e8fcf1690748f88c5b5d3c7d2d9d31158a36ce497d5632bcdb200000011e66ac000000367dbf0d975f01b78e0000000583546019691040f4ac0000005935a99fe319890d6d4f7ba8e4815b62cd857d68c8b673334f5aa5b7b9bd5a8da5ade9cc5717bab462d7ed91cbfcfe68da5f7071a39c251b40000004933505f4d223d80d59df44d412736c00000038e59d11fcaf40000006af9bb98111f12ba8b818535f5c76be35f51bcd33ae6ef6c7c5122c01f241b47a68c4c2d56b3d51333daadf0f4a6ac62dc5d 0x7989f9e11a00d1bad2d721348b67390000000000000948a357b1a3e9c8c9c914e8ecda6572544ca28e551983888c60000005a5422bb439e8960684ed0e72420eb5951d1906838fa78e46439feb8a2cb5a400000046496643713f8f9b230000001179243241129b45a9b125f0cf0c23590c90928a81a021846cc20b45423eab407df5dd5056acf9836c1d99363922d90000000ca7c5a890dbf8f151883392ca678a537d6d240cb4d58de88f8c1045a2bb9b2448b150f1ef030fd48c7294ab907c17457a8c807237e)))) (pickBlockF k 136 (pickBlockF k 134 (pickBlockF k 133 0x2fae3324bf598000000d2b35a6d19b34456a310d28e482638016222d800000155a4b8fdd26c6f26b7bb8f1a03e14a8c23a56265dbe3a14d3c44e48c0000000000000e381f40a54e6af02556001a1999d580000000411b5862f43e8ad15c105e4ae0000002f99aa3ad2d5920524a22723662ae3f12f31f0db94f8cd94650000003c4898c00000080d02500000015a316c3ea4acd99c5645a5b891a8951ca568f08756a00000034371f1b00cf032896700000004f517d12aae0ac8b6c8701aa8daf9c9cf98f838e27e 0x2e69b321475f583cd18bb74675ff5362d52d8e1e906a526d6b08e8a43d42db14dd8b48342631e723380000005a56d87c982519f13399d0a3030a6a63b456f4c243e8000000000001120c5700000004b09b07ad6ac33194700000023cd5dc66329ec9f14641793585b09900a58b0fbfc7e3ea13e2c0915d92e6aa178b66000000391c950b6a28f16212374aa320000000839ace1d047405543332348d0df62ba4022646c11b823f51dc55e8ca6323607ff23337fd5f1a0c6d8fe8a6683b42b9d30df1b0d6a8000000) (pickBlockF k 135 0x113ab580000015c58e06beb5421d9a1a5215e1e32ad10c346e5a65b2243d5c93974fa00000061353580000022f24ee00000084562ba6155c1e6a6bee11b5c0000004308d401a68aa00000017723706a11acabe48859db6f7c20b6181ed140ed6c8d274643ab9b000b91bd3092fad18d7019a43681231b57b22ca3f8a6468e9a40000000a1a2ca89bb5f0fbdb9378158de338a6ffb248167131b4a0918b12af90b0b661852b80ffb19076a8fac70e7e45942e8000000708acc83423f789093a4c8d1620e6ae923c5f 0x6a5eb5234cd140000002f02510000000000001d388b623303439fc3e800000114e06a000000490638313118844e2cc6ef2648b09b42cc8d9964b68e08e2563c4e2e000000146d6d02c7b6b424d3239d2daca0cad66b796309d9ab000000188528a0000000a203ebae29500000000000006349a2b7700d51bbac0306b4739252a2b7d14da528a0d42456809a303f8a4f800000013bc6818f73bbe6f18058f0caace0654dd52dbff11a0284690f9b25b44a1b809329b102768c51f57a822a3eab229198718a6000000)) (pickBlockF k 138 (pickBlockF k 137 0x60d9aa0ea05b00000006db672653e2b000000000000047456a7962312c4a5983ef4ac7c924f2619ae0a389521844cc413a82423d222f315c8a1c8aa0000005cf9b4113c8ed2766ac07f36400000014a515572568f0d71543cb5ab1ab319d76e47c000000435125c62b16833b26afe95806651b91becd2dd354a60000004a2e3323871686dd8a0000000000000000000102769676b6803bea34a190d5879c2b8770b5d7e523200000010c1ae20000003931bc17355ac0abad6d26672403e350d0adb04f04a8bb7b7c 0x84013b8c1b18c0000000000000dc1b08000000000000ab192532e5b61bed58c9e9ad903802507e9ac0000001137ad278fd631c21bf020ed685c326e00000031d73883611b8e380aeec24580000003c380514dc4c908bd6a789f40159da0229aade8c736d39262a8c1ad6c000000a223587265a48d991bce1cce00000004591b712f28fc00000101d35d35373937bf1f1aba24aa6245310692b80000022436c2af1b787739b18000000000000b26b4700000021cb15d8a96bd14d25f01da34352e57c3ef6fcd4dd70) (pickBlockF k 139 0x58aac03d48d204c80dac27a4600000043011fd0276b41f7a5a0985a800389700f4afa6d2d636ad922320cd517694ee03e36484382e800000176fac67e9b4b5db2b93f4e954d9246a89ba6526b12b02ab5e16a08d8000000554db618155c0e9d4b8d4b1552c45b2453118d152ae09773547a4522aa4a9f908309af25c544068928f0d5bdcd751898e06673912180000010838d40000004fc0220710d39bc56d8813a5a6385362a4a494d334c42f5f89818ab92e28db444e68633d57670f7388627580f1f4a666557b (pickBlockF k 140 0xcb1220136d2c0000004c53704779a2b52c55ce166a865246583b02a863f16889e6fab54e7e40f64606495f9e242aea9c36849cfc1000000215f8bab92c5566523ba24f1e91e58ccd5fb6c17adbe1812df55feae051c96c0f39b7af68dc800000108bd6b33ea34396a9c14e8918113c687bfd27a87c9985008a717945a0000000e379e80000000000007962390468d91892af914c4674e292aac271921f9246ce667a18733ca6da97de834e02c1c7000000035361740abace8e8a6481e41a204ed85d388faadf565 0x650b647cd9b18ed49f0bdc6f860c15533a34039d2d8d94829a841a57310129bfaedf905eace00000007822abf841945004ac8fe4660326b7b000d3cad86ec2c44533a72b2b72ed517eb488a8d26616f33d089cd8c00000117db6d))))))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 8989 2628 shifts tags
def states := dagTraceF m stock 12 forest
def reference := checkedAddress 8989 states address
def preferred (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 70 (pickBlockF k 35 (pickBlockF k 17 (pickBlockF k 8 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x50201000a01000000000601000e01000013001500010001040002010d000404020000000400010201030b0b040003000303000002000007060900040c010000 0x11200000000000100000002010300000002000200000309000201040300000000010000000300030c0000000000030000030000010100010f000f0a01) (pickBlockF k 3 0x20202020200000900020000020001000100000003000000030a000200060004020008030204000300000103040100020001000400000000010000000f000104 0x30002030202010303000a000b000a00000702020200010004021a0100040801010000060002000a030200030001000004000000000e010000040f0000040401)) (pickBlockF k 6 (pickBlockF k 5 0x10000000000000000010c000000000204020001030300000500040300020000010901020100000000040001000101010003010200000c01020300030f000800 0x10100000002010000010b05000e020004000100030000000001000100000002010203010900050402000b01020504010600020000010f030103013300010001) (pickBlockF k 7 0xc0a2704000a0309000b0000011a0001030000040a010100010302000202000000020002080000000000020a00020000000000000a000000000e090400000200 0x40203000203000001010300030b000100000b02030002000702020000040000030006000a02010f000500000000000100040202010200000200000000010100))) (pickBlockF k 12 (pickBlockF k 10 (pickBlockF k 9 0x4020000010208020001020202160f010a040001000300010002000900010702000000000103040000000000030000000200020009000f010104010200010101 0x2020103000000080000030200090300020002020302000a000d00010002000000000001010a0000020003000000000b00010302020000010100060300000002) (pickBlockF k 11 0x3000101010a01030000030000000006000001000100040602000201020b0b000202000202030000000f03010000080200000800000202000405000103000102 0x4000001000001000103040401000202030000040200000002010002000001010f0500040002000306040002000801010002000300000104000100)) (pickBlockF k 14 (pickBlockF k 13 0x2000002000301010000000300010000000402020e0400010005010f02020100020000000001010200000101030104000000000001040001000001000a030003 0x10000010300010001000000000000010100000006030f0200000001000100000200000001000100000202010002000000000001002400010000010000) (pickBlockF k 15 0x90c0900000001010000010f020000040000030000030000000102000000160003000000010c00000000020000000f0001010002050b00010100010000000102 (pickBlockF k 16 0x301000f01030f000700000000000000030000020b000400000000000104000c0100040000000008000005060a000300010102020200000a010003000400 0x20100000e00030a0006010803000a00000000090100000102000000010001000204030001000b00060000000000030000040001000004010a01010001000100))))) (pickBlockF k 26 (pickBlockF k 21 (pickBlockF k 19 (pickBlockF k 18 0x120003030a00020000021a030102000900000a0100000000000201010102020000000108000000020100070100010009150008090003000004000002240209 0x70304030200021202120b1200040200000100080000030a002e02080a040001000000010b020000030e02020001010102000100020101010101040101040006) (pickBlockF k 20 0x90a0100010001020400000a0a000002040000010001000003010000020b0003000000050103020302000203000001000c0100000a0008010200000208020c0f 0x20300000900000b010000000000012d0000000103030208010c000105010000040000000000060204020400030002000000090102020000020300010200)) (pickBlockF k 23 (pickBlockF k 22 0x800000000020000000000010c000100000000020302030b00010000000000060000010201030000020000020800000001000a040000000200040000000a00 0x300010a041202020000000c030000000300050000020000000203030b0000080000020000010000000000000300010c01000a0202000003000101000200000b) (pickBlockF k 24 0x5030000090105000106000a0002010500000001020a0a0000080000000f03000800030003000001020002000304030400000002000004000002000000010000 (pickBlockF k 25 0x200030001000002010000000000000104020300060503030502000000000100090f01000203160000000002010300000103040003010401080202 0x10f02000001020000040301000b0001030004000000000001160000040100020803020b020000000900000103000004050a0c040b030000000200060000000a)))) (pickBlockF k 30 (pickBlockF k 28 (pickBlockF k 27 0x1020003000102010000030400000200000003000f00030204010301000f0101000000000000000003000000000001000000020309000009000002010b0000 0x405000c0000000200000c000004000001003300000403060000010a0303000a010002000f0000010100040301020000020600000b0b01050000000200010101) (pickBlockF k 29 0x20001000701010106020000040003000b02020000000301080200010002000004000001040003010b000002040a000004000304020000000305050102020002 0x3000000000101000f0301010200080000040000000b01000100060000090000000000000a032b00000309000203000000000100010300000300000005)) (pickBlockF k 32 (pickBlockF k 31 0x4030000010401080b06050400040900000000000001020000000300000001010102050103000a000201000402001f050500040001020200000e00000403 0x200000201000100000305000805000400030000000e000008000b0000040000000001000202290203360a000001030001040303000300000002007708020000) (pickBlockF k 33 0x1040000010001010000040203000b0300010a3e00000a0005000000010a00000000000000000900000a01000000010000000000000229000100070004000200 (pickBlockF k 34 0x1010000050200020000010002050300000000010002000000020329020004020002000101000103000200040101020000030100000301000400050304010100 0x10200020002011200001101000102000b0203000b010a03000000080204010301010200000004090f0000030100000f0000030103010901)))))) (pickBlockF k 52 (pickBlockF k 43 (pickBlockF k 39 (pickBlockF k 37 (pickBlockF k 36 0xb010000000001010000000403020300010300000400010200000149000300000104040000030401030105030f04080100030301040001010200020f00010004 0x20000020500080002000000010003000001000000000903020a0100040104000002000201010400000e02030000000000000f010200000800000a00000b0600) (pickBlockF k 38 0x3010700000b0b080800010000000000010a00010c080100001102000108030402000303090005000400020200010005010000000a00000900000000000200 0x300000316000000010501000002000003000b010103010108000002020000000002000100030503010000040100040100020a0a0000080a01000000030000)) (pickBlockF k 41 (pickBlockF k 40 0x20003000000000502000b01020000030000000200000000030001030000030102010406000105001a040000000000000100000402010003000205000b00060a 0x2090102080c03010304000102020039030102020001000000040003040300000409030806010201000000030004000400020000000200000000030101010200) (pickBlockF k 42 0x30c000c0000000107080100000000040a000001000000010000000000000000010704010203010100040000030b0a0300010400030106020000000c0001 0x40001010200000401030101000300080f030000000301010000000100000001000000010c00000b0000000100000202020c000400000100080002040203))) (pickBlockF k 47 (pickBlockF k 45 (pickBlockF k 44 0x3000100000500000300000203012b0000020003020100000b0a030008010c00000002040103000a000000040b000008030f000501000000020000000f0003 0x10b0000060000000000000000000400000100000000010000000900000201010001001602010000030b000102000000040202030f00000003000b0202020b00) (pickBlockF k 46 0x3030000000800070100020000000303010000020003000200000a000f01000100000001090100010001080103040002000000001001020804000301060005 0x30001030100000004020000000e12000603080e000f120c000003000004020300000000040100000200010200040102000102010000000000000301000b0212)) (pickBlockF k 49 (pickBlockF k 48 0x4010104010f0200030c00000300000003040000020000020000030201000300000003010a000000000100080201000409020f03000200010403000900010003 0x1080000000400020c010008010103000300000000000b0000000006000315000800000308010200000000000200010102000000000a0001000000010100) (pickBlockF k 50 0x5000004050003000f000002010104000b0200000109020101030001000a000a0000000000030100010200030000000104000300000400000002040000000400 (pickBlockF k 51 0x3000e00000000040901000101000302020100000000000300000104000004000a0104080602010203000b010000000003000b040106060000000100000002 0x305090b000102000e03000200000a0301000000000504000f01000001000000040001000001010101010101000000000c03010004000003000b000001000003))))) (pickBlockF k 61 (pickBlockF k 56 (pickBlockF k 54 (pickBlockF k 53 0x10000000103010004030b000102010203000000000004000200150900000000000b00030001000103060001000000010100000401080a010001000100000000 0x4020f0201000a0000000400000000010c0300020005030f06030200010200000a030009010000000303000000000f0000030000000300000001000000000300) (pickBlockF k 55 0x30400030401020f00030600000000010002000002000302000200020f010005020300020300030000000101000001000301000100000a00030e000202060201 0x3020316020300000a00000a000f05090008010300050c0100000005000001000000000100081200090201000300040202020001000000000100030800000000)) (pickBlockF k 58 (pickBlockF k 57 0x20300070100000003033308000000020104000f0a00000000080101000400000000000000000d01020004010000040000000002040400000000000101000800 0x1040105000004000100000404010001090000000204010102010a0001000101000100010300040100020000010209000800000b0400) (pickBlockF k 59 0x6010402020301000001030b0102060000030002030101010101030301000009000000040000000003000306010100010100020200050a040005000b01000000 (pickBlockF k 60 0x200030b0b000102000000030002000300011202000001000102010000000001060200000304010000010100003b0402000101000200020101090f080001 0x30100010604000104000201000100050500020412000000040104030000030000000a00020102000101030302020006010a00010400000c0502080300000300)))) (pickBlockF k 65 (pickBlockF k 63 (pickBlockF k 62 0x20000010800000002000000000304000401000c000500010300000001030000000005000000060004020402000f020300010000080f00020100010006000200 0x20300000400010b000001000c0002000009000403000000030002000400000105020f0903010000000002000104000100000001000000000a0000030000000e) (pickBlockF k 64 0x30901000f000200000f02070102030000010500000003000001000300010000000e0403000304000003000700160300010e000100000200010c030b01000000 0x10002000e0001000200000000000000030000040000020100020101120200020100030908040000000a0000000f0100010002010000090000080204000103)) (pickBlockF k 67 (pickBlockF k 66 0x20302000100020f000b00000b010204080100010100000300010100000f000001010002000a0a000100020002020003000a0203030000000005020100000003 0x1030003010100000100020000040400130a000000011504030800000004000000070000000100000001010a120000010f120000000400030100000108000400) (pickBlockF k 68 0x20100000000010000030301030000080000120a00020001010000020e010901000304000201050002020c0000020500020000000903010300030200000001 (pickBlockF k 69 0x10301030400020401000e03011300000000020100010f00000102030000000406000100010000000004000200000b000002000701010f0100000b0116000001 0x1080a0200010201000003010c0000000201000c00000500030000000000060000010c01000302000000020200020300010000020004010000000c0b))))))) (pickBlockF k 105 (pickBlockF k 87 (pickBlockF k 78 (pickBlockF k 74 (pickBlockF k 72 (pickBlockF k 71 0x3030103010000010000030000000000040008000101000f000202000100010f00040002000100030800010312000202000002000000010400000a00010305 0x200030400000000001501000101010300060b00000204010001030900020a0002020c0002000001030109040300040a080009020002000004000000040100) (pickBlockF k 73 0x1030a00290102020001026f07000a00000b00000302000002000003000000000100030000010000000400000000000000090a0500010301030104010909 0x2010100000001000203030104060c000401000006010301000001020006000000010000000f01020000020000000400000100030006000000000001000209)) (pickBlockF k 76 (pickBlockF k 75 0x1000400010b020000000103010100020100010001022401052e010400030000020100000000010400000601020003000004000001000003020b0400000001 0x301000200000001000003000202000b0004000400020006000000020003000b000300000000030102000102010000000000000000020300060b0404020101) (pickBlockF k 77 0x2020300010100020001020200090b01020300000000010300000200000200000003040b000002000100030b00010a0000090001040008020000000200010200 0x30b020200000000000a0103080000000000000001010a00000100020000020001000f020300000001000103000000000200021a070109000002000302000300))) (pickBlockF k 82 (pickBlockF k 80 (pickBlockF k 79 0x400020f0000020005000a000002020000000b0000000002010300000200040000000a030500000101060100050003000200030000090700000f0000 0x50000000109040301000300000200010001000a0301000401000002030a010c0001000104030000030201040204020000030401010000050000000b00) (pickBlockF k 81 0x1000e0002000c000000020003000300060000000200030c02000000000f0000000a00000000090a0008040203060201000001000400030001000002000f0f03 0xa060000000001000100000b0001000003000000010f00020002000000000e0000020e0101000100000100030001000003000000000802000900010302020000)) (pickBlockF k 84 (pickBlockF k 83 0x10e000c010a0000010b02000c0102000800000200000100000c00040100000402030002000a0500020000000000080002000000000000000103 0x302010000000006120000000100030000000100000a00020100000f0002030507010003000000000000000e00000000010000000002000300030000030300) (pickBlockF k 85 0x200030b02010801020c000108020003090002001200000400020101010302050301000b0001000301000205000200080000000005020300011200000100 (pickBlockF k 86 0x30000000000010b000004010008000302000000000a000000000002000301000200010302000002000400000b03000400000001050000020201000000000500 0x2700010001040100030000000100030000030500040c0b00000200030f0100000000030002000000020003000f000000040b0000010f00030003000400010003))))) (pickBlockF k 96 (pickBlockF k 91 (pickBlockF k 89 (pickBlockF k 88 0x20001030a00000a05010001010a00020f0303040000030100020100000001040b0000000335130002000002000004000000010001000000010002080202 0x80800060003040000000015020102000004000000000000000201050000000002160002000000000202040301010000000605000104012b00000b020500) (pickBlockF k 90 0xc000300000400000000000000000902000a010000030008000403000002010000000900000004040100080c040200040000010000030201000101010000 0x10301000200000303090004020102040000000000000200010e2a00000000000000000f0007000200000202010100000003000004b60b000400050400030000)) (pickBlockF k 93 (pickBlockF k 92 0x100010800000000000006000803030001040005000e04040000000000020401010100000c060a00050100000000000000000004000000030201020003010405 0x10207000000030000030004000001000000000000030003000000010a0f080000000000000300040002000b0f0100000000020b0a01010002010101000100) (pickBlockF k 94 0x1000200000200000000020402000300010b00000004001200010100050501030301040800010201010000000009051a0001000000000000010000000000000f (pickBlockF k 95 0x103000303020001080201020102040f00000200000000000001040101000000090802000000000000030000000301010300000300010a0100000100000100 0x10202000001000b0000000000010100000009030003000900000200000400000403000100010200000301010103050000000f00000a00000000000100000001)))) (pickBlockF k 100 (pickBlockF k 98 (pickBlockF k 97 0x2020303000300090302010000080000000004010e000c0b01010301010001000005020000000002000102020e00020104000001070c0000000000010300 0x200000a0000000005010000000002000001030001040100040302010e000400030000010000000a000000000b01000000040000000100010004000000000104) (pickBlockF k 99 0x90000030000000c010b000401010001010402000003081200000a00000200000000000003000000000003000000010400000001040003000501000200060108 0x20b000000000f010f09020006020200000003000602020000000016040403010003000100030401000000000900050800000100010201000000000000)) (pickBlockF k 102 (pickBlockF k 101 0x803080000020205010000020100010000000c04000000040500000101010e01000c010000030200070002010a01020402000002010400080000030100000112 0x3030002000100010b0a00000200030200050000020302000e0000020000000000000000000303000200030002002e00010f0000020104030b04030002010902) (pickBlockF k 103 0x100020c0001030002000001080205000201000801000000000e0002080200010003083f00040000000b04000201060001000300000001020401000000000a00 (pickBlockF k 104 0x20000000100000400000001030008000100010000000000000000020003000000080002020a0500030204000102000003020000030000000005000a04020000 0x10000000101020002000200000000000003000000000100000000000000070b0001020102010000000308000000000302030600000000000105000003020001)))))) (pickBlockF k 123 (pickBlockF k 114 (pickBlockF k 109 (pickBlockF k 107 (pickBlockF k 106 0x1040100000009030003000000030000010f010100010b0d00040000000000000000030103000701000102000402010a020e01010800050003010200000000 0x1090012010000020200000501000000040a0002010b0300000b00000000000c000404000001020100000700000001030c0a010200000000000200020000) (pickBlockF k 108 0x30300040b000002030000040208010300020101030200020000000400000000010003000a0000000400000a00010b00000b0000000006090101000000000400 0xf01030000000f04040002000101000600010402000000020000010000020b0000000b01020003010301010000000f0a01040103000b00010004010008000002)) (pickBlockF k 111 (pickBlockF k 110 0x105020102040100020304010100040005030000000001030b000000040002000001000000010000000000000000010c0000050c01030000000103010a000b00 0x20000000000020302000002030b001201020f01000300000509180004010002000e0300020000000300000000030000020100000600010001000205000200) (pickBlockF k 112 0xa01000309020001030401000103080204030f000000000004000f00020300040104010305030001030101000308010001020000110106010501030002040a (pickBlockF k 113 0x10102040000030100000002000008000202000b010100010001090304000004000000120b00040a0001000f0100120400000000000000050000022f00000001 0x80b0201010403000803010404040100000200000000000102010202020104020000020400010000010302010100010202000004000000080200000200000000)))) (pickBlockF k 118 (pickBlockF k 116 (pickBlockF k 115 0x1000000000302000b0b0000000001001200030001010002020005000107030400000301000301000300020f04020404000403000507000000020209040001 0x30000000300000002000000000100010000010302010002030300000303020003040001000203000b0300010000030100080a000e040c0003000b03010000) (pickBlockF k 117 0x106030c000004000b0001000008010306010304010b0205000300030201010202000b0101000001000000020200000001000200010001020101010804000001 0x40900010000000003000a02000201040202020001010002030000000100000001000400010000030000000100020201010101000000010000010100)) (pickBlockF k 120 (pickBlockF k 119 0xa030803000403010000040001020800020203040001020902010200000002030000010700020301020f00000300000e0301000000020001000000010a020301 0x3000003000001020101020300030000000000020401030202020101000e0201090b0000020a04001200000506000001050904020102010903010301000a030a) (pickBlockF k 121 0x2000000000005010f0001090b0100000000000800000000000b03000103000108000202020501050001030000000006030102000201000f0300000301010000 (pickBlockF k 122 0x1000a00000300000000010000010200000900030100010003000000040000000000010000000001000003000b0204000105010c02000100000803000c0100 0x403010b000a01090b02000e01370e00000302000400030b0000030803000103000002001602020004000200010f0002000001020003010e0002070204000000))))) (pickBlockF k 132 (pickBlockF k 127 (pickBlockF k 125 (pickBlockF k 124 0x109000002000c00030000010106020005000302000b000101000401030200020302070401030300000003000001030001010812000002040004010001000a 0x11205000b00000103000000000000000300010002020c00131f000000000200000000010c0400010101030208000000020003000000000100000000010b1200) (pickBlockF k 126 0x2121a0000000000000000000200000403020000000001010a2e0004030400000000000000031200050e000100020000010a03000004000000030000030204 0x40b0a00040000010100000403000200000105010b0000000102030102000f000202030209020100010101080200010000000004000000020a00000002010200)) (pickBlockF k 129 (pickBlockF k 128 0x100030101010000000001020f01000000040001030001040200000000000f01000009000a00000303000800001200350703010107000300020005120409 0x3080000010100000001000c00040200050000030c010a000c000000020000120002000006000009000000000002000000000200020101030200040201010100) (pickBlockF k 130 0x202010203000201000003010201020001050000010c000101000203000100000a0003030001020200020005000000020e0000000304060000080300 (pickBlockF k 131 0x10002000000010001000100000101000f02010003000108010003020604020303000a060b040000010000010001040005001f00000905000200000200030002 0x120f010000000000040809010000010001030303020205000500000b000300040700060002000000010100000003000f000100020000000102000a0100000001)))) (pickBlockF k 136 (pickBlockF k 134 (pickBlockF k 133 0x201000203000000000201000901020000000402010a01000a03000000000000000000000b0004000100030b0a030f050500010304000200000000000c 0x104030000040a020801000005000001000f030b0100000200000000000200020000000301010c00000400020000010007000001080000000401000003000100) (pickBlockF k 135 0x20000010200000002010000000000000100020000000000030200000001000e0005000001050000000002000000020004020008000004040100000000010209 0x900000300000b000100010002000f04000300010000060300000a030100000004010000000101000202010000000000000100020400000000000001050a0200)) (pickBlockF k 138 (pickBlockF k 137 0x303000200000018010200020000000a00000200020f090200030000040000000400000002030000010400000000000206050101000001000003030702020003 0x120300000000000000050002000000000303010002030115000203040300000a0400000001020000030b0000000100020b000000030000000000120201000002) (pickBlockF k 139 0x100010400010000000104020201120001000b160003050001010000010000000003020000010001000500000000000002010000000002050201030004010000 (pickBlockF k 140 0x103000009000404000000000204001304000000020004000a0a02010105000402000202020002000009000001010100030104030a0200000001000002000001 0x200000a000f0000000000000003010b01006f0a021601000a04040000))))))))) i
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
theorem block128 : treeBlockF 8960 8989 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 8989 → node i = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block0) (certBlock block1)) (joinChecks (certBlock block2) (certBlock block3))) (joinChecks (joinChecks (certBlock block4) (certBlock block5)) (joinChecks (certBlock block6) (certBlock block7)))) (joinChecks (joinChecks (joinChecks (certBlock block8) (certBlock block9)) (joinChecks (certBlock block10) (certBlock block11))) (joinChecks (joinChecks (certBlock block12) (certBlock block13)) (joinChecks (certBlock block14) (certBlock block15))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block16) (certBlock block17)) (joinChecks (certBlock block18) (certBlock block19))) (joinChecks (joinChecks (certBlock block20) (certBlock block21)) (joinChecks (certBlock block22) (certBlock block23)))) (joinChecks (joinChecks (joinChecks (certBlock block24) (certBlock block25)) (joinChecks (certBlock block26) (certBlock block27))) (joinChecks (joinChecks (certBlock block28) (certBlock block29)) (joinChecks (certBlock block30) (certBlock block31)))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block32) (certBlock block33)) (joinChecks (certBlock block34) (certBlock block35))) (joinChecks (joinChecks (certBlock block36) (certBlock block37)) (joinChecks (certBlock block38) (certBlock block39)))) (joinChecks (joinChecks (joinChecks (certBlock block40) (certBlock block41)) (joinChecks (certBlock block42) (certBlock block43))) (joinChecks (joinChecks (certBlock block44) (certBlock block45)) (joinChecks (certBlock block46) (certBlock block47))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block48) (certBlock block49)) (joinChecks (certBlock block50) (certBlock block51))) (joinChecks (joinChecks (certBlock block52) (certBlock block53)) (joinChecks (certBlock block54) (certBlock block55)))) (joinChecks (joinChecks (joinChecks (certBlock block56) (certBlock block57)) (joinChecks (certBlock block58) (certBlock block59))) (joinChecks (joinChecks (certBlock block60) (certBlock block61)) (joinChecks (certBlock block62) (certBlock block63))))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block64) (certBlock block65)) (joinChecks (certBlock block66) (certBlock block67))) (joinChecks (joinChecks (certBlock block68) (certBlock block69)) (joinChecks (certBlock block70) (certBlock block71)))) (joinChecks (joinChecks (joinChecks (certBlock block72) (certBlock block73)) (joinChecks (certBlock block74) (certBlock block75))) (joinChecks (joinChecks (certBlock block76) (certBlock block77)) (joinChecks (certBlock block78) (certBlock block79))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block80) (certBlock block81)) (joinChecks (certBlock block82) (certBlock block83))) (joinChecks (joinChecks (certBlock block84) (certBlock block85)) (joinChecks (certBlock block86) (certBlock block87)))) (joinChecks (joinChecks (joinChecks (certBlock block88) (certBlock block89)) (joinChecks (certBlock block90) (certBlock block91))) (joinChecks (joinChecks (certBlock block92) (certBlock block93)) (joinChecks (certBlock block94) (certBlock block95)))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block96) (certBlock block97)) (joinChecks (certBlock block98) (certBlock block99))) (joinChecks (joinChecks (certBlock block100) (certBlock block101)) (joinChecks (certBlock block102) (certBlock block103)))) (joinChecks (joinChecks (joinChecks (certBlock block104) (certBlock block105)) (joinChecks (certBlock block106) (certBlock block107))) (joinChecks (joinChecks (certBlock block108) (certBlock block109)) (joinChecks (certBlock block110) (certBlock block111))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block112) (certBlock block113)) (joinChecks (certBlock block114) (certBlock block115))) (joinChecks (joinChecks (certBlock block116) (certBlock block117)) (joinChecks (certBlock block118) (certBlock block119)))) (joinChecks (joinChecks (joinChecks (certBlock block120) (certBlock block121)) (joinChecks (certBlock block122) (certBlock block123))) (joinChecks (joinChecks (certBlock block124) (certBlock block125)) (joinChecks (certBlock block126) (joinChecks (certBlock block127) (certBlock block128)))))))))
theorem lower : LowerBin m stock g 13 :=
  lowerFromAddresses (forest := forest) (fuel := 12) (count := 8989) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Root

def witnessGates : List Gate := [⟨.or, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [17, 18]⟩]

theorem signedLower : LowerBin fullMask rootStock (canon fullMask (4276676776 * 2 ^ 32 + 3934832768)) 13 := by exact Root.lower

theorem witnessSize : witnessGates.length = 14 := rfl

theorem witnessMonotone : Monotone2 ⟨witnessGates, 19⟩ := by
  intro g hg
  simp only [witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨witnessGates, 19⟩ (List.ofFn x) =
    Nat.testBit (4276676776 * 2 ^ 32 + 3934832768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end PEqualNP.Outside.L_meta_49371

theorem PEqualNP.Outside.L_meta_49371 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676776 * 2 ^ 32 + 3934832768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676776 * 2 ^ 32 + 3934832768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_49371.table2_from_lowerBin
    (4276676776 * 2 ^ 32 + 3934832768) 14
    PEqualNP.Outside.L_meta_49371.signedLower
    PEqualNP.Outside.L_meta_49371.witnessGates 19
    PEqualNP.Outside.L_meta_49371.witnessSize
    PEqualNP.Outside.L_meta_49371.witnessMonotone
    PEqualNP.Outside.L_meta_49371.witnessEval
