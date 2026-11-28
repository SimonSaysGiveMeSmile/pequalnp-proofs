import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_49199

-- The monotone circuit was synthesized for this target.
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


def tableWord : Nat := 0xfee8e888eaa8c880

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
def records : List (Nat × Nat) := [(0xcccc, 0x3ce0002ca0001c60000c2000), (0xaa00aa, 0x5d50004d10001c50000c1000), (0xaa5500, 0x5ce00054c0004ca000448000), (0xa0a0a0a, 0x6d90004d10002c90000c1000), (0xa0a5050, 0x6ce00064c0004c6000444000), (0x22224444, 0x74e00064a000546000442000), (0x44448888, 0x3de0002da0001d60000d2000), (0x55aa0000, 0x5de00055c0004da000458000), (0x5a5a0000, 0x6de00065c0004d6000454000), (0x66660000, 0x75e00065a000556000452000), (0x82824141, 0x410410410410410410410410410410410410410410410410410410410410410410410417ce0416480415c6041440041), (0x88224411, 0x410410410410410410410410410410410410410410410410410410410410410410410417ce0415440416ca041440041), (0xa00a5005, 0x410410410410410410410410410410410410410410410410410410410410410410410417ce04174c0414c2041440041), (0xc0c00c0c, 0x7de0002ca0005d60000c2000), (0xc3c30000, 0x7de0006580005d6000450000), (0xcc0000cc, 0x7de0006da0001c60000c2000), (0xcc330000, 0x7de0005540006da000450000), (0xf00000f0, 0x7de00075c0001c6000144000), (0xf0000f00, 0x7de00075c0002ca000248000), (0x222200008888, 0x3ed0002e90001e50000e1000), (0x222222220000, 0x865000a6d00045500065d000), (0x228800002288, 0x9ed0008e90001cd0000c9000), (0x282800002828, 0xaed0008e50002cd0000c5000), (0x30300000c0c0, 0x3ce000b6c0001c6000964000), (0x3030c0c00000, 0x7de000b6c0005d6000964000), (0x33000000cc00, 0x3ce000b6c0002ca000a68000), (0x3300cc000000, 0x7de000b6c0006da000a68000), (0x444400008888, 0x3ee0002ea0001e60000e2000), (0xa00a0000a00a, 0xbed0008e10003cd0000c1000), (0xa0a000005050, 0xbce000b4c0009c6000944000), (0xaa0000005500, 0xbce000b4c000aca000a48000), (0xc0c000000c0c, 0xbee0002ca0009e60000c2000), (0xcc00000000cc, 0xbee000aea0001c60000c2000), (0xf000000000f0, 0xbee000b6c0001c6000144000), (0xf0f000000000, 0xbee000b6c0009e6000964000), (0xff0000000000, 0xbee000b6c000aea000a68000), (0x22002200880088, 0x5f50004f10001e50000e1000), (0x22110000884400, 0x5ce000d6c0004ca000c68000), (0x330000cc000000, 0x7de000d740006da000c70000), (0x44004400880088, 0x5f60004f20001e60000e2000), (0x44008800440088, 0x9f60008f20001d60000d2000), (0x48004800480048, 0xcf60008e60004d60000c6000), (0x50005000a000a0, 0x5f60005740001e6000164000), (0x55000000aa0000, 0x5f60005740004f2000470000), (0x55aa0000000000, 0xbf6000b74000af2000a70000), (0xc0000c00c0000c, 0xdf60008e20005d60000c2000), (0xc000c0000c000c, 0xdf60004d20009e60000c2000), (0xc000c000300030, 0xdf60005540009e6000144000), (0xc0300000c03000, 0xdf6000b6c0005d600034c000), (0xcc000000330000, 0xdf6000554000cf2000450000), (0xcc330000000000, 0xdf6000b6c000cf2000a68000), (0xf00000000000f0, 0xdf6000d740001c6000144000), (0xf000f000000000, 0xdf6000d740009e6000964000), (0xf00f0000000000, 0xdf6000d74000aea000a68000), (0xff000000000000, 0xdf6000d74000cf2000c70000), (0x202020208080808, 0x6f90004f10002e90000e1000), (0x202101008084040, 0x6ce000e6c0004c6000c64000), (0x3030000c0c00000, 0x7de000e780005d6000c70000), (0x404040408080808, 0x6fa0004f20002ea0000e2000), (0x408040804080408, 0xcfa0008ea0004da0000ca000), (0x50005000a000a00, 0x6fa0006780002ea000268000), (0x50500000a0a0000, 0x6fa0006780004f2000470000), (0xc00000c0c00000c, 0xefa0008e20006da0000c2000), (0xc000c00000c000c, 0xefa0004d2000aea0000c2000), (0xc0030000c003000, 0xefa000b6c0006da00034c000), (0xc0c303000000000, 0xefa000b6c000cf2000964000), (0xf000f0000000000, 0xefa000e78000aea000a68000), (0xf0f000000000000, 0xefa000e78000cf2000c70000), (0x1002100240084008, 0x793000f31000383000b21000), (0x1008100810081008, 0xcfc0008ec0004dc0000cc000), (0x1010080810100808, 0xafc0008f40002dc0000d4000), (0x1010101008080808, 0x6fc0004f40002ec0000e4000), (0x1100008811000088, 0x9fc0008f80001dc0000d8000), (0x1100110000880088, 0x5fc0004f80001ec0000e8000), (0x1111000000008888, 0x3fc0002f80001f40000f0000), (0x1111000022220000, 0x77c000678000574000470000), (0x2040204020402040, 0xf76000b66000756000346000), (0x2222000044440000, 0xf5e000e5a000d56000c52000), (0x2222222200000000, 0xf79000d71000b69000961000), (0x3000300000300030, 0xf7c000554000b6c000144000), (0x3000300030003000, 0xf7c000b6c00075c00034c000), (0x3030303000000000, 0xf7c000d74000b6c000964000), (0x3300330000000000, 0xf7c000e78000b6c000a68000), (0x3333000000000000, 0xf7c000e78000d74000c70000), (0x4040202040402020, 0xfad000da500078d000585000), (0x4400220044002200, 0xfad000ea900078d000689000), (0x4444000044440000, 0xfba000db200079a000592000), (0x4444222200000000, 0xfad000ea9000da5000ca1000), (0x4444444400000000, 0xfba000db2000baa0009a2000), (0x5050000050500000, 0xfbc000db400079c000594000), (0x5050505000000000, 0xfbc000db4000bac0009a4000), (0x5500000055000000, 0xfbc000eb800079c000698000), (0x5500550000000000, 0xfbc000eb8000bac000aa8000), (0x5555000000000000, 0xfbc000eb8000db4000cb0000), (0x8040201080402010, 0xff6000b640007d6000344000), (0x8080202040401010, 0xfde000b4c000dd6000944000), (0x8400210084002100, 0xffa000b680007da000348000), (0x8484212100000000, 0xffa000b68000df2000960000), (0x8800220044001100, 0xfde000b4c000eda000a48000), (0x8844221100000000, 0xff6000b64000ef2000a60000), (0x9000000990000009, 0x41041041041041041041041041041041041041041041041041041041041041041041041ffc0418e00417dc0410c0041), (0x9000900000090009, 0x41041041041041041041041041041041041041041041041041041041041041041041041ffc0414d0041bec0410c0041), (0x9090000000000909, 0x41041041041041041041041041041041041041041041041041041041041041041041041ffc0412c8041df40410c0041), (0x9900000000000099, 0x41041041041041041041041041041041041041041041041041041041041041041041041ffc041ef80411c40410c0041), (0xc000300000c00030, 0xffe000b6c0005d6000144000), (0xc00030000c000300, 0xffe000b6c0006da000248000), (0xc00c300300000000, 0xffe000b6c000cf2000860000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape1.lower (by decide +kernel)
end Shape1Images

namespace Shape2

def m : Nat := 0x666600
def g : Nat := 0x204000
def stock : List Nat := [0x222200, 0x60600, 0x6600]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x1) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xf000002d29edffdd009c00) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 13 6 (fun k => 0x309000000020d14b482d12c292800000e000) i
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
def records : List (Nat × Nat) := [(0x666600, 0x1654001244000e34000a240000000000000), (0x60600000606000, 0x15580035d8000d38002db80000000000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape2.lower (by decide +kernel)
end Shape2Images

namespace Shape3

def m : Nat := 0xf0f000
def g : Nat := 0x503000
def stock : List Nat := [0x505000, 0x303000, 0xf000]
def cuts : List ReplayBound := []
theorem covered : KnownBin cuts := by intro b h; simp [cuts] at h
theorem geometry : ∀ b ∈ cuts, m &&& b.1 = b.1 := by simp [cuts]
theorem targets : ∀ b ∈ cuts, canon b.1 g = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by simp [cuts]
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x0) i
def tags (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x2e000000) i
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
def records : List (Nat × Nat) := [(0xf0f000, 0x5d65540000003ce34c000000000000000000), (0x60606060, 0x796386000000755345000000000000000000), (0x66006600, 0x79a38a000000759349000000000000000000)]
def data := transportedBounds tableWord 3 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape3.lower (by decide +kernel)
end Shape3Images

namespace Through3
def data : List ReplayBound := (Shape1Images.data ++ (Shape2Images.data ++ Shape3Images.data))
theorem sound : KnownBin data := (joinBounds Shape1Images.sound (joinBounds Shape2Images.sound Shape3Images.sound))
end Through3

namespace Shape4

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

end Shape4

namespace Shape4Images
def records : List (Nat × Nat) := [(0xffff, 0x4104104104104104104104104104104104104104104104104104104104104104104104103ce34c2ca2481c61440c2040), (0xff00ff, 0x2082082082082082082082082082082082082082082082082082082082082082082082085d55944d14901c51840c1080), (0xf0f0f0f, 0x1041041041041041041041041041041041041041041041041041041041041041041041046d96984d14902c92880c1080), (0x5555aaaa, 0x3de35c2da2581d61540d2050), (0x333333330000, 0x759718551510b69b28961920), (0x33cc000033cc, 0x9ed9ac8e98a81cd18c0c9088), (0x3c3c00003c3c, 0xaedaac8e58a42cd28c0c5084), (0x55550000aaaa, 0x3ee36c2ea2681e61640e2060), (0xaaaaaaaa0000, 0x8658e7a6daef4554d765d6df), (0x33003300cc00cc, 0x5f55b44f14b01e51a40e10a0), (0x5500aa005500aa, 0x9f69748f28701d61540d2050), (0x5a005a005a005a, 0xcf6c748e68644d64540c6044), (0x30303030c0c0c0c, 0x6f96b84f14b02e92a80e10a0), (0x5050a0a05050a0a, 0xafaa788f28702da2580d2050), (0x50a050a050a050a, 0xcfac788ea8684da4580ca048), (0x1111111122222222, 0x77c36c678268574164470060), (0x2288228822882288, 0x243653347757a63e73b67f77), (0x2828282828282828, 0x14355334b75b963d73b6bf7b), (0x3003300330033003, 0x82082082082082082082082082082082082082082082082082082082082082082082082f7cc70b6c86075c45034c040), (0x4444111144441111, 0x41041041041041041041041041041041041041041041041041041041041041041041041fbab28db292079a308592100), (0x4488448844884488, 0x283387693797aa3ba7eb3fb7), (0x4848484848484848, 0x18338b59379b9a3babdb3fbb), (0xaaaaaaaa00000000, 0x8658e7a6daefc75cf7e7deff), (0xcccc0000cccc0000, 0x4964d769e6dfcb6cf7ebeeff), (0xcccccccc00000000, 0x8a68e7aaeaefcb6cf7ebeeff), (0xf000f000f000f000, 0x30d38f71d79fb2dbaff3dfbf), (0xf0f00000f0f00000, 0x51655771e75fd36d77f3ef7f), (0xff000000ff000000, 0x61a65b71e75fe3ae7bf3ef7f)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape4.lower (by decide +kernel)
end Shape4Images

namespace Shape5

def m : Nat := 0xffff00
def g : Nat := 0x573700
def stock : List Nat := [0x555500, 0x333300, 0xf0f00, 0xff00]
def cuts : List ReplayBound := [priceEntry tableWord 0xf0f000 3]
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
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xba00000000) i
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
def records : List (Nat × Nat) := [(0xffff00, 0x5d65544d24503ce34c2ca248000000000000), (0xf0ff0f0, 0x6da6584d24503ce34c1c6144000000000000), (0xf0f00000f0f000, 0x515597d35db730d38fb2dbaf000000000000), (0xf00f0000f00f000, 0x61969be39ebb30d38fb2dbaf000000000000), (0x6060606060606060, 0x18e59e9aedbe14d55d96dd7d000000000000), (0x6600660066006600, 0x28e69eaaeebe24d65da6de7d000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape5.lower (by decide +kernel)
end Shape5Images

namespace Shape6

def m : Nat := 0x3333cccc
def g : Nat := 0x1113044c
def stock : List Nat := [0x11114444, 0xcccc, 0x3030c0c, 0x3300cc]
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

end Shape6

namespace Shape6Images
def records : List (Nat × Nat) := [(0x3333cccc, 0x75c0006580005540004503ce0002ca0001c60000c2000), (0xc3c3c3c3, 0x820820820820820820820820820820820820820820820820823c90823880821c10821807d90827980825d1082590082), (0xcc33cc33, 0x820820820820820820820820820820820820820820820820823c50823840822c10822807d50827940826d1082690082), (0xcccccccc, 0x49300059700069b00079f08300018700028b00038f000), (0x55aa55aa0000, 0x9e5000bac0008e1000aa85d500079c0004d1000698000), (0xc3c3c3c30000, 0xbe9000ba80009e10009a07d90007980005d1000590000), (0xcccc0000cccc, 0x8a30009a7000aab000baf08300018700028b00038f000), (0xf0f00000f0f0, 0x3cd00038c0001c5000184bed000bac0009e50009a4000), (0xf0f0f0f00000, 0x51500059700071d00079f9250009a7000b2d000baf000), (0xff000000ff00, 0x3cd00038c0002c9000288bed000bac000ae9000aa8000), (0xff0000ff0000, 0x5d60005540004d2000450bee000b6c000aea000a68000), (0xff00ff000000, 0x61900069b00071d00079fa29000aab000b2d000baf000), (0xff000000ff000, 0x3cd00038c0004d1000490bed000bac000cf1000cb0000), (0x33330000cccc00, 0x5d6000d740004d2000c703ce000b6c0002ca000a68000), (0x55550000aaaa00, 0x3cd000bac0002c9000aa85d5000db40004d1000cb0000), (0xaa00aa00aa00aa, 0x863000967000c73000d77043000147000453000557000), (0xaaaa0000555500, 0xdd6000d54000cd2000c50bce000b4c000aca000a48000), (0xcccc0000333300, 0xbcd000b8c000ac9000a88dd5000d94000cd1000c90000), (0xf000f000f000f0, 0x5d60005540001c6000144df6000d740009e6000964000), (0xf000f0f000f000, 0x30e00034f00071e00075f926000967000d36000d77000), (0xff00000000ff00, 0x3cd00038c0002c9000288df5000db4000cf1000cb0000), (0xff000000ff0000, 0x5d60005540004d2000450df6000d74000cf2000c70000), (0x3030303c0c0c0c0, 0x3e90003a80001e10001a07f90007b80005f10005b0000), (0xa0a0a0a0a0a0a0a, 0x863000a6b000c73000e7b04300024b00045300065b000), (0xf000f000f000f00, 0x6da0006580002ca000248efa000e78000aea000a68000), (0xf000f00f000f000, 0x30e00034f00071e00075fa2a000a6b000e3a000e7b000), (0xf0f00000f0f0000, 0x6da0006580004d2000450efa000e78000cf2000c70000), (0x2222222222222222, 0x74d000649000545000441f6d000e69000d65000c61000), (0x30300303c0c00c0c, 0xf69000f28000d61000d207cb00078a0005c3000582000), (0x30c030c030c030c0, 0x1870005970009a7000db730d00071d000b2d000f3d000), (0x33000033cc0000cc, 0xf65000f24000e61000e207c70007860006c3000682000), (0x3300330000cc00cc, 0x5d60004d20001c60000c2f7c000e78000b6c000a68000), (0x3333000033330000, 0x75c000658000554000450f7c000e78000d74000c70000), (0x33330000cccc0000, 0x49300059700069b00079fc31000d35000e39000f3d000), (0x5050a0a05050a0a0, 0x14700034f000967000b6f51600071e000d36000f3e000), (0x5500aa00005500aa, 0xf96000f14000e92000e10bc7000b45000ac3000a41000), (0x5500aa005500aa00, 0x24b00034f000a6b000b6f61a00071e000e3a000f3e000), (0x5555aaaa00000000, 0x863000967000a6b000b6fc32000d36000e3a000f3e000), (0x55aa55aa00000000, 0x863000967000c73000d77a2a000b2e000e3a000f3e000), (0xa0a0a0a050505050, 0x5350005b700073d0007bf1250001a700032d0003af000), (0xaa00aa0055005500, 0x6390006bb00073d0007bf2290002ab00032d0003af000), (0xc0c0c0c030303030, 0x32e00036f00073e00077f126000167000536000577000), (0xcc00cc0033003300, 0x32e00036f00073e00077f22a00026b00063a00067b000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape6.lower (by decide +kernel)
end Shape6Images

namespace Shape7

def m : Nat := 0x55aa55aa
def g : Nat := 0x1502152a
def stock : List Nat := [0xaa00aa, 0x11221122, 0x50a050a, 0x55aa]
def cuts : List ReplayBound := [priceEntry tableWord 0xaa00aa 4]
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
def records : List (Nat × Nat) := [(0x55aa55aa, 0x1e01c01a0185c05404c044000e00c00a0081c01400c0040), (0x5a5a5a5a, 0x1e01c0160146c06404c044000e00c0060042c02400c0040), (0xaaaaaaaa, 0x50070150170400c04404c000d00f01d01f2402c06406c0), (0xf00ff00f, 0x10410410410410410410410410410410410410410410410411e11c1121107c47444c444410e10c1021003c43440c4044), (0xff0000ff, 0x20820820820820820820820820820820820820820820820821d21c2052047c87881c81882192182012006c86880c8088), (0x3333cccc0000, 0x1b01a0290287c0780b40b000130120210205c0580940900), (0xaaaa55550000, 0x2b01a029018bc0780b407000230120210109c0580940500), (0xf00f0000f00f, 0x10410410410410410410410410410410410410410410410412e12c122120bc4b448c484410e10c1021003c43440c4044), (0xffff00000000, 0x2b02a029028bc0b80b40b000230220210209c0980940900), (0xcc330000cc3300, 0x33032029028dc0d80b40b000130120090085c0580340300), (0xf0000f00f0000f, 0x104104104104104104104104104104104104104104104104135134121120dc4d848c48841151141011005c45840c4084), (0xff00ff00000000, 0x33032031030dc0d80d40d000230220210209c0980940900), (0xc0c30300c0c3030, 0x33032025024ec0e80b40b000130120050046c0680340300), (0xf00000f0f00000f, 0x104104104104104104104104104104104104104104104104139138121120ec4e848c48841191181011006c46840c4084), (0xf0f0f0f00000000, 0x33032031030ec0e80e40e00023022021020ac0a80a40a00), (0x3030303030303030, 0x35034025024f40f00b40b00015014005004740700340300), (0x30303030c0c0c0c0, 0x600700e00f900940b00b4001601701e01fd00d40f00f40), (0x3300330033003300, 0x39038029028f40f00b40b00019018009008740700340300), (0x33003300cc00cc00, 0xa00b00e00fa00a40b00b4001a01b01e01fe00e40f00f40), (0x4444444444444444, 0x2e02a026022f80e80d80c8000e00a006002780680580480), (0x5050505050505050, 0x2e02c026024f80f00d80d0000e00c006004780700580500), (0x50505050a0a0a0a0, 0x5007015017900980d00d8000d00f01d01fb00b80f00f80), (0x5500550055005500, 0x2e02c02a028f80f00e80e0000e00c00a008780700680600), (0x55005500aa00aa00, 0x900b01901ba00a80e00e8000d00f01d01fb00b80f00f80), (0x55aa000055aa0000, 0x11013015017600680700780031033035037e00e80f00f80), (0x5a5a00005a5a0000, 0x1101301901b50058070078003103303903bd00d80f00f80), (0x6666000066660000, 0x1101501901d48058068078003103503903dc80d80e80f80), (0x8484212184842121, 0x41041041041041041041041041041041041041041041041077072065060fc1e81b41a010570520450407c1681341201), (0x8844221188442211, 0x4104104104104104104104104104104104104104104104107b072069060fc1d81b4190105b0520490407c1581341101), (0x8888222244441111, 0x4104104104104104104104104104104104104104104104107b05a069048fc1781b41301073052061040dc1581941101), (0xa00aa00aa00aa00a, 0x1101301d01f0400c03403c003103303d03f8408c0b40bc0), (0xaaaa00000000aaaa, 0x50070350370400c0c40cc000d00f03d03f2402c0e40ec0), (0xc0c0c0c00c0c0c0c, 0xa00b02e02f0800c09809c001a01b03e03f4804c0d80dc0), (0xcc00cc0000cc00cc, 0x600702e02f0800c0a80ac001601703e03f4804c0e80ec0), (0xf000f00000f000f0, 0x600702e02f100140b00b4001601703e03f500540f00f40), (0xf000f0000f000f00, 0xa00b02e02f200240b00b4001a01b03e03f600640f00f40), (0xf0f000000000f0f0, 0x5007035037100180d00d8000d00f03d03f300380f00f80), (0xff0000000000ff00, 0x900b03903b200280e00e8000d00f03d03f300380f00f80)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape7.lower (by decide +kernel)
end Shape7Images

namespace Shape8

def m : Nat := 0x66666666
def g : Nat := 0x4462666
def stock : List Nat := [0x22222222, 0x6060606, 0x660066, 0x6666]
def cuts : List ReplayBound := [priceEntry tableWord 0x66660000 4, priceEntry tableWord 0x22224444 4, priceEntry tableWord 0x60606060 3, priceEntry tableWord 0x66006600 3]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x300e0) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xf300d4fe00009c8975890000000b7686d4887520a4) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0x3d24000088fd09f80000000d0f5a9ea03e426e00000000000001e88dd093b824686b28d1a9acd34) i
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

end Shape8

namespace Shape8Images
def records : List (Nat × Nat) := [(0x66666666, 0x1e74001a64001654001244000e34000a240006140002040)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape8.lower (by decide +kernel)
end Shape8Images

namespace Shape9

def m : Nat := 0xaaaa5555
def g : Nat := 0x21555
def stock : List Nat := [0x5555, 0x22221111, 0xa0a0505, 0xaa0055]
def cuts : List ReplayBound := [priceEntry tableWord 0x82824141 4, priceEntry tableWord 0x88224411 4, priceEntry tableWord 0xa00a5005 4, priceEntry tableWord 0xaa5500 4, priceEntry tableWord 0xa0a5050 4, priceEntry tableWord 0x22224444 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 3 6 (fun k => 0x64c7) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xc200456a88a1e200ec0029ca0035aedc97) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0x2c2f0002c3bb06ec3fb48c00f0002c2b0002e37b4cc000b07ee33b49ed37) i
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

end Shape9

namespace Shape9Images
def records : List (Nat × Nat) := [(0xaaaa5555, 0x410410410410410410410410410410410410410410410417c17416c16415c15414c144104e04c04a048046044042040), (0xffff0000, 0x7c07406c06405c05404c044001e01c01a018016014012010), (0x5555aaaa0000, 0x7c07406c06405c05404c044002e02c02a028026024022020), (0xaaaa0000aaaa, 0xbc0ac09c08c03c02c01c00c002d02902502100d009005001), (0xcccc33330000, 0xbc0740ac06409c05408c044002e01c02a018026014022010), (0xcc00cc00cc00cc, 0xdc0cc09c08c05c04c01c00c0036032026022016012006002), (0x50a050a50a050a0, 0x5c0780cc0e801c03808c0a8001501c03103800500c021028), (0xc0c0c0c0c0c0c0c, 0xec0cc0ac08c06c04c02c00c003a03202a02201a01200a002), (0x1111111188888888, 0x7c06c05c04c03c02c01c00c003c03803403002c028024020), (0x1111888811118888, 0xbc0ac09c08c03c02c01c00c003c03803403001c018014010), (0x1122448811224488, 0x9c0b80d40f001c038054070002302a03103800300a011018), (0x1188118811881188, 0xdc0cc09c08c05c04c01c00c003c03802c02801c01800c008), (0x1212484812124848, 0xac0b80e40f002c0380640700023026031034003006011014), (0x1818181818181818, 0xec0cc0ac08c06c04c02c00c003c03402c02401c01400c004), (0x2222111188884444, 0x7c0f406c0e405c0d404c0c4000e02c00a028006024002020), (0x30033003c00cc00c, 0x7c0780f40f003c0380b40b00013012031030003002021020), (0x3003c00c3003c00c, 0xbc0b80f40f003c0380740700023022031030003002011010), (0x4141414182828282, 0x7c0f805c0d803c0b801c0980019038011030009028001020), (0x4411441188228822, 0x7c0f806c0e803c0b802c0a80015034011030005024001020), (0x4488448811221122, 0xdc0f80cc0e809c0b808c0a8001501c01101800500c001008), (0x500a500a500a500a, 0xf80cc0b808c07804c03800c003c03102c02101c01100c001), (0x50500505a0a00a0a, 0x7c0f80740f005c0d80540d0000b02a009028003022001020), (0x50a0050a50a0050a, 0xdc0f80d40f005c078054070002302a02102800300a001008), (0x55000055aa0000aa, 0x7c0f80740f006c0e80640e00007026005024003022001020), (0x5a00005a5a00005a, 0xec0f80e40f006c0780640700023026021024003006001004), (0x9009900990099009, 0x41041041041041041041041041041041041041041041041fc1cc1bc18c17c14c13c10c107c07006c06005c05004c040), (0x9090090990900909, 0x41041041041041041041041041041041041041041041041fc1ac1dc18c17c12c15c10c107c06807406005c048054040), (0x9090909009090909, 0x41041041041041041041041041041041041041041041041fc16c1dc14c1bc12c19c10c107c05807405006c048064040), (0x9900009999000099, 0x41041041041041041041041041041041041041041041041fc1ec19c18c17c16c11c10c107c07806406005c058044040), (0x9900990000990099, 0x41041041041041041041041041041041041041041041041fc1ec15c14c1bc1ac11c10c107c07805405006c068044040), (0x9999000000009999, 0x41041041041041041041041041041041041041041041041fc1ec1dc1cc13c12c11c10c107c07807407004c048044040), (0xa050a0500a050a05, 0x41041041041041041041041041041041041041041041041fc1f416c1641bc1b412c1241076074052050066064042040), (0xa050a050a050a050, 0xfc0f40bc0b407c07403c0340036034026024016014006004), (0xa0a050500a0a0505, 0x41041041041041041041041041041041041041041041041fc1f416c1641dc1d414c144106e06c04a048066064042040), (0xa500a50000a500a5, 0x41041041041041041041041041041041041041041041041fc1f415c1541bc1b411c114107a07805205006a068042040), (0xa500a500a500a500, 0xfc0f40bc0b407c07403c034003a03802a02801a01800a008), (0xa5a5a5a500000000, 0xfc0f40dc0d40bc0b409c094003a03803203002a028022020), (0xaa00550000aa0055, 0x41041041041041041041041041041041041041041041041fc1f41ec1e415c15414c144106e06c06a068046044042040), (0xaa55aa5500000000, 0xfc0f40ec0e40bc0b40ac0a40036034032030026024022020), (0xaaaa000055550000, 0xfc0f40ec0e40dc0d40cc0c4001e01c01a018016014012010), (0xc0c03030c0c03030, 0xfc0f80dc0d807c07805c058002d02c02502400d00c005004), (0xc3c300000000c3c3, 0x82082082082082082082082082082082082082082082082fc2f82dc2d823c23821c21820b90b80b10b0089088081080), (0xcc003300cc003300, 0xfc0f80ec0e807c07806c068002d02c02902800d00c009008), (0xcccc333300000000, 0xfc0f80ec0e80dc0d80cc0c8002d02c029028025024021020), (0xf000000ff000000f, 0x104104104104104104104104104104104104104104104104fc4f84f44f047c4784744704123122121120103102101100)]
def data := transportedBounds tableWord 6 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape9.lower (by decide +kernel)
end Shape9Images

namespace Shape10

def m : Nat := 0xf0f0f0f0
def g : Nat := 0x10503070
def stock : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def cuts : List ReplayBound := [priceEntry tableWord 0xf00000f0 4]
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

end Shape10

namespace Shape10Images
def records : List (Nat × Nat) := [(0xf0f0f0f0, 0x7de75c0000005d65540000003ce34c0000001c6144000000), (0xff00ff00, 0x7de75c0000006da6580000003ce34c0000002ca248000000)]
def data := transportedBounds tableWord 4 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape10.lower (by decide +kernel)
end Shape10Images

namespace Shape11

def m : Nat := 0x33330000cccc
def g : Nat := 0x13330000044c
def stock : List Nat := [0x111100004444, 0xcccc, 0x30300000c0c, 0x33000000cc]
def cuts : List ReplayBound := [priceEntry tableWord 0x33000000cc00 4, priceEntry tableWord 0x222200008888 4, priceEntry tableWord 0x30300000c0c0 4, priceEntry tableWord 0xcccc 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => 0x636280600bc9c000e2) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xcc00a33000a38d0b000043c28900c931e81c00b203fee05f018a9abd629d00076e04754dd6c0a500aa7c004711008b94f91096c6a0) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 16 6 (fun k => 0x446000089371246000058365b454440000000005a45644a063500001934cc41ce4d58260000000f77440a340426654a054a4c2407461031881b294d0000883b134a6646044a284113466436a8340000643a7a4400008a37344400006446114666368927ce35653a882b) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 53 15 shifts tags
def states := dagTraceF m stock 6 forest
def reference := checkedAddress 53 states address
def preferred (i : Nat) : Nat := pagedUnpackF 2 6 (fun k => 0x200800010110044301040602) i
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
def records : List (Nat × Nat) := [(0x33330000cccc, 0xb6c000a680009640008600000000000000000000000003ce0002ca0001c60000c2000), (0xf0f000000f0f, 0x104104104104104104104104104b6c104248104964104040104104104104104104104104bee1042ca1049e61040c2104), (0xff00000000ff, 0x208208208208208208208208208b6c208a68208144208040208208208208208208208208bee208aea2081c62080c2208), (0x55005500aa00aa, 0x5740004700001640000600000000000000000000000005f60004f20001e60000e2000), (0xf000f0000f000f, 0x104104104104104104104104104d74104450104964104040104104104104104104104104df61044d21049e61040c2104), (0xff0000000000ff, 0x208208208208208208208208208d74208c70208144208040208208208208208208208208df6208cf22081c62080c2208), (0x50505050a0a0a0a, 0x6780004700002680000600000000000000000000000006fa0004f20002ea0000e2000), (0xf000f00000f000f, 0x104104104104104104104104104e78104450104a68104040104104104104104104104104efa1044d2104aea1040c2104), (0xf0f000000000f0f, 0x104104104104104104104104104e78104c70104248104040104104104104104104104104efa104cf21042ca1040c2104), (0x2222222288888888, 0x947000b4f000d57000f5f000000000000000000000000843000a4b000c53000e5b000), (0x3030303003030303, 0x82082082082082082082082082658082450082248082040082082082082082082082082f7c082d74082b6c082964082), (0x3300330000330033, 0x82082082082082082082082082e78082450082a68082040082082082082082082082082f7c082554082b6c082144082), (0x3333333300000000, 0xe78000c70000a68000860000000000000000000000000f7c000d74000b6c000964000), (0x4444222244442222, 0xea9000ca1000689000481000000000000000000000000fad000da500078d000585000), (0x4444444488888888, 0x987000b8f000d97000f9f000000000000000000000000883000a8b000c93000e9b000), (0x4444888844448888, 0x58700078f000da7000faf00000000000000000000000048300068b000ca3000eab000), (0x5555000055550000, 0xeb8000cb0000698000490000000000000000000000000fbc000db400079c000594000), (0x55550000aaaa0000, 0xc93000d97000e9b000f9f000000000000000000000000c11000d15000e19000f1d000), (0x5555555500000000, 0xeb8000cb0000aa80008a0000000000000000000000000fbc000db4000bac0009a4000), (0xa0a0a0a00a0a0a0a, 0x967000b6f000d77000f7f00000000000000000000000004300024b00045300065b000), (0xaa00aa0000aa00aa, 0x147000b6f000557000f7f000000000000000000000000043000a6b000453000e7b000), (0xcccc00000000cccc, 0x18700038f000db7000fbf00000000000000000000000008300028b000cb3000ebb000), (0xf0f0f0f000000000, 0x9a7000baf000db7000fbf000000000000000000000000925000b2d000d35000f3d000), (0xff00ff0000000000, 0xaab000baf000ebb000fbf000000000000000000000000a29000b2d000e39000f3d000), (0xffff000000000000, 0xcb3000db7000ebb000fbf000000000000000000000000c31000d35000e39000f3d000)]
def data := transportedBounds tableWord 7 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape11.lower (by decide +kernel)
end Shape11Images

namespace Shape12

def m : Nat := 0x66660000666600
def g : Nat := 0x6060000462600
def stock : List Nat := [0x22220000222200, 0x6060000060600, 0x660000006600, 0x666600]
def cuts : List ReplayBound := [priceEntry tableWord 0x666600 4]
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

end Shape12

namespace Shape12Images
def records : List (Nat × Nat) := [(0x66660000666600, 0x36d40032c4002eb4002aa4000000000000000000000000001654001244000e34000a240000000000000)]
def data := transportedBounds tableWord 5 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape12.lower (by decide +kernel)
end Shape12Images

namespace Through4
def data : List ReplayBound := (((Shape4Images.data ++ Shape5Images.data) ++ (Shape6Images.data ++ (Shape7Images.data ++ Shape8Images.data))) ++ ((Shape9Images.data ++ Shape10Images.data) ++ (Shape11Images.data ++ (Shape12Images.data ++ Through3.data))))
theorem sound : KnownBin data := (joinBounds (joinBounds (joinBounds Shape4Images.sound Shape5Images.sound) (joinBounds Shape6Images.sound (joinBounds Shape7Images.sound Shape8Images.sound))) (joinBounds (joinBounds Shape9Images.sound Shape10Images.sound) (joinBounds Shape11Images.sound (joinBounds Shape12Images.sound Through3.sound))))
end Through4

namespace Shape13

def m : Nat := 0xffffffff
def g : Nat := 0x1557377f
def stock : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def cuts : List ReplayBound := [priceEntry tableWord 0xffff0000 6, priceEntry tableWord 0xf0f0f0f 5, priceEntry tableWord 0xff00ff 5, priceEntry tableWord 0xaaaaaaaa 5, priceEntry tableWord 0xaa00aa 4, priceEntry tableWord 0xffff 5, priceEntry tableWord 0xcccccccc 5, priceEntry tableWord 0xa0a0a0a 4, priceEntry tableWord 0x66666666 6, priceEntry tableWord 0xaaaa5555 6, priceEntry tableWord 0xc3c3c3c3 5, priceEntry tableWord 0xf0f0f0f0 4, priceEntry tableWord 0xcc33cc33 5, priceEntry tableWord 0xff00ff00 4, priceEntry tableWord 0xcccc 4, priceEntry tableWord 0x44448888 4, priceEntry tableWord 0xff0000ff 5, priceEntry tableWord 0x55aa55aa 5, priceEntry tableWord 0xcc0000cc 4, priceEntry tableWord 0xf00000f0 4, priceEntry tableWord 0xf00ff00f 5, priceEntry tableWord 0xffff00 5, priceEntry tableWord 0xc0c00c0c 4, priceEntry tableWord 0x5a5a0000 4, priceEntry tableWord 0xf0ff0f0 5, priceEntry tableWord 0xf0000f00 4, priceEntry tableWord 0xcc330000 4, priceEntry tableWord 0xc3c30000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0x30102010903000020000316150b0a0f140107010a08000208000100000e0118040609010c0006020000050b00000100000201000200080206040c0a00030300 0x113905970003130b011702000e040e00010202010801000432010f1c0e060407061f03010d020506000a21012a05110809040b0f0410)) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x5b80016973134d44051f0a54cb14b801f6037217c3a006fb75cc78571a09a9b6da087e5f36800b4d13382826797b3b074005abc400001e98c4c620899dacdb180716e0078b1dfc8c (pickBlockF k 2 0x1aa5e4723800fa7312522f83c0d174006a0012c05728090cfc3f15000c200001c2811f178eadd172c0001605ac936170332c62a20329c32653a8f020ab7cb44eaf748208001d 0x7385c8a6624801008f0037052f6718341a52502180efc1c2f400e04621d2a360a3cc000b231f5e0eb1e38190a32887400411f298483f7d029ba6b000004e9201a89205c6002892ba)) (pickBlockF k 5 (pickBlockF k 4 0x5fa481e547f878d5005a18400f138b050e1b7c97ce6ea2a1f1a6000014ce8005726d68837f101788f0016c960000074626705a98000d4127c56364f389e8550024072dd41a0960a0 0x3f590a807800849d69898584b6210c00d502b74cc30620b49a005e0e08c00651cc30c24e95400601630c1a0b1a075a8d124000ae2d43b18ec2942919307f62800c400313f59eee) (pickBlockF k 6 0x35304b000260916c795a84568a95fb807c0c022a05e315600106fe79000985e000f5e60c3e82560d973800206b4531c44702914c0c2b3d9c19a31000f9e616001b0080045b6c4611 0x5588ab06218eae736ba4b8e7529fc14ce000f5340032a0ce6fa)))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 20 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x7f96c0000077939b0045611374f817b616061347099293093f9693a9335491924000008c04c50a3485a5bb114491a5c0000076a33ac84e56a4a8592f6112750a388ea341c156381571c951209354db5670a46000006ea4404a33a782e4a260999562293eb01528915c6112f000009e34a6102f000000000004b4bb003a06a45229561c2561e241482516104a9e1464fc5b61027000005aa37721286124b92154 (pickBlockF k 2 0x6503f758347a9466124300000a3a484a26c1434a8595f92144383474a36c2093d000006113b0000056946481236134b43354311564701438457613430000033a3400000000006101faf95082128b03452ab45bc96c99a5e2292e00000779274f94778932601296114fc3950ca924b013a6aa3d6123748a6cc8a6c722546114b52a5685c5a8601944a360cb565995c611333835b369540000010950 0x4a3b7d256bb844b00364f94f000006123f9a96c0000085a41b005e76a50b1b568592b85957382567fc6022b5777b56049234db5a9e12e000002cb483da4c3da465a8273113e9a14485927000006113fbbb4561123b1a56921345796c6123b3d9244fb4a0b14ab1b46000006f924779574494d2634309957610477892a611438914400000000006134f4fa46919286aa3577a5f5bb5e5aa3f5926c4fa4a4134a)) (pickBlockF k 5 (pickBlockF k 4 0x4f95785a5779a56c89284c1254714c77a39339384815165a3d00000af95165037612333d928b004485a5f6103f70019611472c234b00525ba5600000000002634b940370000077a533825a2814176a516a92b2c05c3813f7792f0000052b56ac842000000000076a5cac13e610465ea443696c000003b458c702ec3a40610174da574504458a503da444713c000002f85c1626c33a3865a35799290001fb023a 0x9a23436139519506112b000000ca563704c5d1344fb4650a3931357779238594100000b616c0204c5d1389b94d4f95656b4a4da564f94a00000471440b2467795f000007795385a5379a3e471344714622b5b00000859237882a76b5d59460b636c309376d0541e04c44a3aafb5d0000085953ba96c0493b4dc577d35609a566a94361037788323834b0a136000003d824000001e23b51b505eb5004846) (pickBlockF k 6 0x38137b815641346000003383467232951464fc57039446124f9213c38357aaa3a5d13972244b02524d929162541f2568913477a57000004f95a8e9445895d00000acb5659260000003813e7792b161286a813612478595b031311ca51000004d92b4f946049331db44acb5a4fa3458a5110951784581f15614a5c6a82b77a5b96a3a00000af95c6104f4d927000005e2347f960000002804c96b456aa3710a5d 0x8913c04b478e95c7795b9a1546195676a3b339340e9296a843381562a844362397212476238000001e2378813e0000091a449403f3081751a50)))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 407 118 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 407 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 3 (pickBlockF k 1 0x41002800440080012810010025089611100128009008262a04038000420c45900909800100e0 (pickBlockF k 2 0x28c00004a01000000125300051200100001010402b005108020002308020205000b4065a407 0x480251002000122694a2004a93841318c0028402084200804220000284c22886200062020a510021)) (pickBlockF k 5 (pickBlockF k 4 0x214eb10c030000109864280020a44003440290e238045034a0004040240000001290630002301802 0x48b0802008481280000042412140190a029541198050a000100a1400a1487202802a080a008123) (pickBlockF k 6 0x60420280a42840121c0501a622808000140028ab204a03814a4800408800010a20052a0040029100 0x10028022100a811c00004000800b)))) i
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

end Shape13

namespace Shape13Images
def records : List (Nat × Nat) := [(0xffffffff, 0x8208208208208208208208208208208208208208208208207de75c6da6585d65544d24503ce34c2ca2481c61440c2040)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape13.lower (by decide +kernel)
end Shape13Images

namespace Shape14

def m : Nat := 0xffff0000ffff
def g : Nat := 0x17770000377f
def stock : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def cuts : List ReplayBound := [priceEntry tableWord 0xaaaa0000aaaa 6, priceEntry tableWord 0xff000000ff00 5, priceEntry tableWord 0xf0f000000f0f 7, priceEntry tableWord 0xf0f00000f0f0 5, priceEntry tableWord 0x33330000cccc 7, priceEntry tableWord 0xff00000000ff 7, priceEntry tableWord 0xcccc0000cccc 5, priceEntry tableWord 0x3c3c00003c3c 5, priceEntry tableWord 0xffff 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 1 6 (fun k => 0x6) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x3b15f120b600890700008a0015) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0x2946b934537149ea460000d4dad280000000637000001f) i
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

end Shape14

namespace Shape14Images
def records : List (Nat × Nat) := [(0xffff0000ffff, 0x410410410410410410410410beeb6caeaa689e69648e28604104104104104104104104103ce34c2ca2481c61440c2040), (0xff00ff00ff00ff, 0x208208208208208208208208df5db4cf1cb09e59a48e18a02082082082082082082082085d55944d14901c51840c1080), (0xf0f0f0f0f0f0f0f, 0x104104104104104104104104ef9eb8cf1cb0ae9aa88e18a01041041041041041041041046d96984d14902c92880c1080), (0xaaaaaaaaaaaaaaaa, 0x510d31551d72592db35d3df0000000000000000000000008718f39759f7a79afbb7dbff)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape14.lower (by decide +kernel)
end Shape14Images

namespace Shape15

def m : Nat := 0xffffffff0000
def g : Nat := 0x177715570000
def stock : List Nat := [0x555555550000, 0x333333330000, 0xf0f0f0f0000, 0xff00ff0000, 0xffff0000]
def cuts : List ReplayBound := [priceEntry tableWord 0xffff0000 6, priceEntry tableWord 0xf0f0f0f00000 5, priceEntry tableWord 0x333333330000 5, priceEntry tableWord 0xaaaaaaaa0000 5, priceEntry tableWord 0xff00ff000000 5, priceEntry tableWord 0x222222220000 4, priceEntry tableWord 0xaaaa55550000 5, priceEntry tableWord 0xff0000000000 4, priceEntry tableWord 0x3333cccc0000 5, priceEntry tableWord 0x55aa55aa0000 5, priceEntry tableWord 0xc3c3c3c30000 5, priceEntry tableWord 0xf0f000000000 4, priceEntry tableWord 0x5555aaaa0000 6, priceEntry tableWord 0xcccc33330000 6, priceEntry tableWord 0xffff00000000 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0x802100) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xc90000de00423e2a7c988584b6009363fb0063070076192d) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 15 6 (fun k => 0x3e0000000623f0000f939fad165d7e85849df2b1a35c0640001eab5535c48e000309fe147000085770253d4e) i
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

end Shape15

namespace Shape15Images
def records : List (Nat × Nat) := [(0xffffffff0000, 0xbeeb6caeaa689e69648e28607de75c6da6585d65544d2450000000000000000000000000), (0x33cc33cc33cc33cc, 0xf7cb6ce78a6875c34c658248df69e6cf28e25d61c64d20c2000000000000000000000000), (0x3c3c3c3c3c3c3c3c, 0xf7cb6cd7496475c34c554144efaaeacf28e26da2ca4d20c2000000000000000000000000)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape15.lower (by decide +kernel)
end Shape15Images

namespace Shape16

def m : Nat := 0xffff0000ffff00
def g : Nat := 0x17170000573700
def stock : List Nat := [0x55550000555500, 0x33330000333300, 0xf0f00000f0f00, 0xff000000ff00, 0xffff00]
def cuts : List ReplayBound := [priceEntry tableWord 0xf0f00000f0f000 5, priceEntry tableWord 0xffff00 5, priceEntry tableWord 0x66660000666600 5, priceEntry tableWord 0xff000000ff0000 5, priceEntry tableWord 0x60600000606000 4, priceEntry tableWord 0x55aa0000000000 4, priceEntry tableWord 0xff000000ff00 5, priceEntry tableWord 0xff0000000000 4, priceEntry tableWord 0xff0000ff0000 5, priceEntry tableWord 0xff000000ff000 5, priceEntry tableWord 0x666600 4, priceEntry tableWord 0xff00000000ff00 5, priceEntry tableWord 0xcc330000cc3300 5, priceEntry tableWord 0x33330000cccc00 5, priceEntry tableWord 0x55550000aaaa00 5, priceEntry tableWord 0xaaaa0000555500 5, priceEntry tableWord 0xcccc0000333300 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x12433120cea400522030010c0282003) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0x86522e84950d98c6009472eb5bdead37f34b4d884300a31ec20066d3907000da863d4dadaed51ea95efe53b74ccfbcdf000ef718db31ed355481397600e710ba 0xbebc00a6614f000000)) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 17 6 (fun k => (pickBlockF k 1 0x251a7a8ffd04c6011b12f50d2e669feb4b0000368fbd48e135d300c868d4c04d5245b9a4fad3cc49fa34b311f80000c69e934f301500000c24c1c5e25a70493800001c5d3ca33716896bd735d6d2b188de6697a34f3c9f02971b6b5f136d123fa93cc255645a00006809a869f635a000f84d36c6bc6343c9a5b717b449f934f000018d2cc48e6347 0x1ea37d11b800012697a23ff8a70000000000000)) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 75 21 shifts tags
def states := dagTraceF m stock 7 forest
def reference := checkedAddress 75 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 1 0x20401200010302008000004010004000002030027800020001690100840000000000020002000802 0x10800170000)) i
def node (i : Nat) := clashNode m g cuts states reference (fun _ => some (preferred i)) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 70 node = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : treeBlockF 70 75 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 75 → node i = true :=
  (joinChecks (certBlock block0) (certBlock block1))
theorem lower : LowerBin m stock g 8 :=
  lowerFromAddresses (forest := forest) (fuel := 7) (count := 75) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Shape16

namespace Shape16Images
def records : List (Nat × Nat) := [(0xffff0000ffff00, 0xdf6d74cf2c70beeb6caeaa680000000000000000000000005d65544d24503ce34c2ca248000000000000), (0xf0ff0f00f0ff0f0, 0xefae78cf2c70beeb6c9e69640000000000000000000000006da6584d24503ce34c1c6144000000000000)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape16.lower (by decide +kernel)
end Shape16Images

namespace Shape17

def m : Nat := 0x3333333333333333
def g : Nat := 0x113133311133333
def stock : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def cuts : List ReplayBound := [priceEntry tableWord 0x3333333300000000 7]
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

end Shape17

namespace Shape17Images
def records : List (Nat × Nat) := [(0x3333333333333333, 0x82f7c082e78082d74082c70082b6c082a6808296408286008275c08265808255408245008234c082248082144082040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape17.lower (by decide +kernel)
end Shape17Images

namespace Shape18

def m : Nat := 0x33333333cccccccc
def g : Nat := 0x11313330444044c
def stock : List Nat := [0x1111111144444444, 0xcccccccc, 0x30303030c0c0c0c, 0x33003300cc00cc, 0x33330000cccc]
def cuts : List ReplayBound := [priceEntry tableWord 0x33330000cccc 7, priceEntry tableWord 0x3333333300000000 7, priceEntry tableWord 0x2222222288888888 7, priceEntry tableWord 0x33003300cc00cc00 5, priceEntry tableWord 0x33003300cc00cc 5, priceEntry tableWord 0x30303030c0c0c0c0 5, priceEntry tableWord 0x30303030c0c0c0c 5, priceEntry tableWord 0x30033003c00cc00c 6, priceEntry tableWord 0xcccccccc 5, priceEntry tableWord 0x33330000cccc0000 5, priceEntry tableWord 0x202020208080808 4, priceEntry tableWord 0x3300330000000000 4, priceEntry tableWord 0x1111111188888888 6, priceEntry tableWord 0x30300000c0c0 4, priceEntry tableWord 0x22002200880088 4, priceEntry tableWord 0x2222111188884444 6, priceEntry tableWord 0x3333000000000000 4, priceEntry tableWord 0x3030303000000000 4, priceEntry tableWord 0xcccc 4, priceEntry tableWord 0x33000000cc00 4, priceEntry tableWord 0xc0c00c0c 4, priceEntry tableWord 0x3030000c0c00000 4, priceEntry tableWord 0x3300330000cc00cc 5, priceEntry tableWord 0x330000cc000000 4, priceEntry tableWord 0x3030303c0c0c0c0 5, priceEntry tableWord 0x33000033cc0000cc 5, priceEntry tableWord 0x2222222200000000 4, priceEntry tableWord 0x222200008888 4, priceEntry tableWord 0x22110000884400 4, priceEntry tableWord 0x202101008084040 4, priceEntry tableWord 0x3030c0c00000 4, priceEntry tableWord 0x3300cc000000 4, priceEntry tableWord 0x1002100240084008 4, priceEntry tableWord 0x2222000044440000 4, priceEntry tableWord 0x1010101008080808 4, priceEntry tableWord 0x1100110000880088 4, priceEntry tableWord 0x44448888 4, priceEntry tableWord 0x3333cccc0000 5, priceEntry tableWord 0x30300303c0c00c0c 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0xf01000e0001071302110207080104001202070111060000082b12050206020b001700070701000d010001221115000407010f000c06080103010d1702110e00 0x20805260605012702010209160e0009090f03020700060104070b0b05131a090501020700041000010000030108000c010001000b02000b010a0b0200061a0d) (pickBlockF k 3 0x50103001d00250102020703051300000903000300030600010e1d0601000606041b0504020000070232031300000b0c020803160000030007060001001d0600 (pickBlockF k 4 0xa0c012a010002084b0008070205170144021101032700020b0305000624020304080d010000010513080905000800361805024004000b1e001a00001601 0x66b0c00092b003c2602881a265a01091106240076164012020800190111004800080a000a35111406030b360709010601092608010600011600062955030c)))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x40825d07127ab516001186d22b000121f0bb738b8f6e85c0a4f6c707001820b3625d781d0d07000f82ba543c3a003ad6a2d39120928a388008a5c62020b62401815e2bd3f8500021 0x2d97cc6001288c221164248e08c3b2a17610003b16e653500d023b0000dce1b2db61e2ff00111244676a5512853a92400b90000134677b84dece503a61920c430d5de006b17c001d) (pickBlockF k 3 0x388dda600032d8445468ac05e4e7d809840d61a40fcf9801f8ae0064b3c84ac18001e81f5700000c4511b0ea910017c82c4001d182d824ab5d449668943ab02d095187a2921d9490 0x711400f84ea8c381b7e800361d4c25d06a511368420026b0d08fb2bb696600578009c67099bc582f79a1d68c258a68063100355a65d698a9e46e03800f000004001c02643580016)) (pickBlockF k 6 (pickBlockF k 5 0x6e8951cc7000f154f30000130766f034007543afce2a10a03cb47e520b976003e2fcee6b30298006c578a07a3a68045461d2e311800f5205592fa7f0b59609738a09c215fb28c800 0x270c0921b0a965b0af712e4fed967aa96a6100000a409492a8b80227bc1fe1c3fa79e075333708a947e8a45e0063238cc670336136fb4a15d46f31498158005eb742c64559a9d093) (pickBlockF k 7 0x500719edd6f1796e2d00065749d74800940063800020049a204c1f00380a23113a51c2dd0490000000294400ae01a85ca67000058e710faf90c2558000ba124b80168eb1e059f201 (pickBlockF k 8 0x66800000057814f21737ab0fea62328c00ae00178049b10bf446ef5eae9b0db41b005ca6410f0be220e064deac4701db6d0000947c9603be5d0964f0014ae84c0948667479f0ec49 0x6331ddc4a303840020130ad1c204285032aa129c8a05c58aa40ea86611c14c15f164607f4d8013e885711400005dae4cc1c07ad5ce8d302206c2a53954930009af838c00000086a4)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0x110c9dcf42530942020032c744241824662d3305cbe0039079b865002c4ac2b2394800a9320cc5606718d89e5253801980079255b8fb65ac4946179a5d62307ba44ce306d800ae00 0x2b4c44f6648bcb8040b34d3851532c506ee7c174ee007e360b69d7ca80ec87693543640003b854e3693f05a9e0f961fc622014c00921b2c594004bb7db0c86b1d13a0500225321d) (pickBlockF k 12 0x650e828b0513b5becd778004e6f7d00020747b1d072de6b024d29c3fa3d1033043e460d146114f8b947a1cc48030800ba772a3e49c7f0ca39127e599c0900012001cc002aa4572c1 0x4e1f89c1867000b8e44a10c68f90002458443d8b4003a00001de6813b986af600275bc8f50264d82d6713cf0004b0bc42d41807dac970e0fdf65d450f5f4ba3c27400ab0fa888eea)) (pickBlockF k 15 (pickBlockF k 14 0x26ba856291505800006e364de774a3c5a8cb1a801a87b2fb68da997ca9da67b76281fc007f0502cb160a68008b67824000009304dc7e57868004d70859b2454404ca4107b8f0d64e 0x23b4d5045470002a9162001763b11b9412410e8788267348f158894d310d68e7d81808dc1c8001e013e000009b6db08342f1183458db77120aa2471110ba00141185b000517d8ee0) (pickBlockF k 16 0x740b400001b34a00e67080000312d11188a437821905b55800925b5819a00000012d96c32eaf4e4707c22000001d3713ee413800dea1338017093021e8e23950b98b6c1140016e00 (pickBlockF k 17 0x300116008020cc63c7e00182005697000056f801e61f721f400ec7f0d9ba32351e1d60069aac36a156bbc00fb6981d342f10960440d5d80000004a3d476c4398517c3065304064e 0x3f8009c00)))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 22 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0xee8d209357008958c256a3e85643202455c95c000004be571c53444bf19965343000000f5a500d6d504e93570e5297196c09e554ea9663de571f396c7cc8f4df1537741580000026892cbf932158970a5c6c15c0549a03f87c548e2c57000001c146c5f8d9a1f24e29ed18c234d000000eeb4482e591ef35639cd586b3477ea9b12cc567cc958000002d71b5d1454594d1d77b6c04315c00b562f15a17d45620855d58b6c2084f8b096e00000219b46 0x24e8ed570565f115000000070d595d5685d6568820156808f56935321ed50e745a1d0538ce15a84a8ec79b4400000002457858598ec95251cd116923f43a9117e35a00000192a5180c51166a661f694c8915371ad5980b510000000fa62706980eac661f51550ba4b57cdb21f35d5c2512129330000016cb44000000000002d859a164660208d0b0b6c15cdb4c216638ad2a19b560861b9a2b6a4bf1a98085f7ea5b0000006fe8d410a570000016923b) (pickBlockF k 3 0x84a8dd80b5d212598000001b2055ef25a39457112b571a4d158095162e599f324e1b250a1d93e086d51f323e3b29798bd6664a54da2c6a3405584616270e8c8000005f04d45934e17916cdf95c4fe9680000024e8ddf895455916000000000001c3b4b0d6d90a135a1191b53ca57000000bf83e06b151101280000007d85f086d89c3a5a21f1613ec5538a50c4616d70ed5ca123e208d2c93a3f1ea5b21d95a5c116dc383e3421b13e26d06a4d013129 0x54d1175b45000001d726232e96c821561ac55df3c6c19516c000002ba1152fd66208d6df325a7eadb010a35810d589616c5ca950000007cd15c8925e4c85b07413626852d0ba4f24e4c80000017cd5000000008d590a8242ac1b06cc5764a94dc535c82116c00c5a1d05189a12b3a69992016c26848c84c66000001f31290871b0109395504e4b334f7cc095e414b5c89b0000007904a400000000001d5b6c84a9755715b132db01095b000000a2b5b)) (pickBlockF k 6 (pickBlockF k 5 0x3bf1b1f992942c1b0cba570000000fb624be949f9b57000000000001185b0e312000007d9ac6c000000e146604296e1db57558d51afb49748d98e9b66221598b396c0dcd51c385636c95000000134550a114346f18612a33464550c246a000000619362b617109b4747ed6d6534f1c2919f9a3e51c5b0df3455451b56836c7e6d598a13c1ac51c8816687215e1c85f75c1b85b46c094db1c394f4be178a295679093e1d9562684cda63545c6db000000 0x122d1d273440d6db03f04e4b2d99182566fa910f6c544eed1c253608769684ec6625f18969a50118988e046c000000000003a4d5113c6655c4ae1292b55c0f81c35a4bf5a8c25661d00558e95623ad21e424e38a1586b4576c6db11c2444be57580b5f19515ca1456100090000004b2598fd23410b15c514580dc951d135442a9585515633715dfc834822db0a12396a417e1cb5b0871b8000001bc0941c25a1ac509c39424fad55e445b2688ddef45a) (pickBlockF k 7 0x1a2d5d3735679095930254698db0b0b622b0d50ab36c00000109b4b4b25797d3562ccd2c000003dc5140000070f16c00000212d14000005c44a2048153091995cb58000001692333468d0e703586cd10d3a5409ad507da5779056c6b146000000000006aed58e2931000000a3014042d6810b565a4d153cc5600000042c5b32e97c8346620d5986ca5a664959102564f296c0000082c911a296678f1b0000007ccd5c2bb6d70e51cb334302017e1293b (pickBlockF k 8 0x5f85980000000000000000232511c646c122d2c21b552729b180a497ccd14b1a5764a97ca293c0000004eb56000000a8b451ad16c48b4339c4e4a12563855985e45770c910081532d95a9c393a312d60e925404c9193aa6c5f8559a91531acd5cf6a346021742c4564d75a21cb452a21593ec6d4beda81092b00000010a3b5a48ddd146c2ccd1d7014c2688fd15b6c16cd50000007749146b34f75c5b0ac25470e4d89a0272841344746a79091d2f952 0x68b199571411b2568824571565312c35c000001f396266a1b180953074d881324e59ad98a636c6891b615c6038ad08df15b32cd39f98251120d20845707095882347790918109237509861d8152c25b4e2b4606c5b21cb5f790908000001f615c10a4b15516e12b510000000000047ed5ca2954872d5c4294255c9357015466adb189b562545b021b6d08299010b571f697df334464a97513944472051fc8563015a103a44000000000006fe0d420a54)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0x3eb1b04e93422417dc395779115def34e242d11c394e0000021295122a9493e06e29ed284616e42a158cb25d85a5b1e424a70ed6c0000042e90c7434732e54df416c000001a01307bd158413445f919866966000001d2c6c5f8579c3b474f89b104c564f8db0b3b6c1d0d2dc393f42e91c000000d7150000002085686c35405ad5059a564b89545b4545f04d08846638c929f33464dc4d54ab6c4160fd8ac540c6db0cab5e7a51b00000046e05400000 0x4fadb5f33471f696d0035838ad685f4545f9158471664c91b0ab26c426d0cd83451d0d3ce09641b255966d66574570e735a2680dc00000384998cba53750965d4161602d4e19a565ca9b13bb4b790d1cdf357790d5c3f24200000219c5b4b2d595745a7fe598c62542849699ab543a51805445400cd54b0a625f8da97496c0000015592855c96dad9345f0d98000001bed896c1384f8d8883a497d80d14fb4452ad8021c62000000e295b68ad98ecb4e) (pickBlockF k 12 0x44ad6ca293434e9b06293670e4dc491381ac5387413e70ed0c0000028413c03b5e1f8db0000005c25141c456002d685713e7069b13f26c09491042a5638ad38a2b572215a8cb05e02056dd216686715d704574f8989c3b4f70e4c86b12d07518a12b5d876d6c45134824d6d2725a37cd4c0000034ed10f526c54e8d8a135670e5593cb565a496d6935f74d1a810a371181b84eb6670e568000000c49780000025e5b800000307151a935e34e99192951 0x70e5193bb4f46f1b4f024422a97800000302db4b696c07f1b0ae9497ce5b9aba57000000a1a4555c9057e46a62f199d426d0000016925f00000000000308d75c20147ff5a8e2b567bc9589a347000001f9a5621359966d6a8571b05736122c8d0a11417ce5b426c5827a580000001e84d46b14f0031593bb4375c5886c94e3851a9241391b25187c945818d48df35f16497825a5e71a9591eb6d5391600336d0000008ba56002939c0c6c308d149a247)) (pickBlockF k 15 (pickBlockF k 14 0x75c5b49a34b818d796925375c5b8db3440000000000055d15939144212d54c12346fa9308a85e3bd1b57b14956a530000001ac56992b491bc4a4e94542b0db070a4a08e5853e26e086db0caa5d04291ce745785cd780000041a9b5701562ea5b032a5407e5b16534b000000918150dcdb1c384e000000000000dedb0b096c39d159ab84487c179102540000005f46c44e599f324d4ea980d81457f2d5970c6610a5688213784a48d2cc664fed58a3156 0x6fe4e425b5d77915531a5479095c0000082455a0fb4486c09000000181160f1b40818939e836c8764d87f85c28c550ad95070f15c811542084b5c6c571b316c2395964a17c6f96e38a52d6935b79050ce156a20c9999285d1c4978000000195a0743432084d800000000001f3c6230a551303583b29486c94a1ac5282c35a506558f3b44469160593422c2db810a395f495ccb95b4b25580000010a0d09a01f790d3d3e36e2c25896935746e53823b59) (pickBlockF k 16 0x84a8fd5712300000000000413168cb15236cd51ab9223a51a000000000000554572dcd009a23b1a2d6c3f142790968a145a018571f9a46872d4c000005acd4020b544bed98823572688cc000000000017014408ed8498246256d508846a4f2914e24567708d0fa05500000000000554db020a6c3925117e35684a9440000037cd6daba5b3a7198000008185481fa6c38a0b88ab4e4009517e45a2680bc3cb572b8db17b151750564000005500d400000 (pickBlockF k 17 0x149b4000005a4914000000f2d6c9a13b2369706b1567e69680000024e8cc00000426d3dc393e000001cec5419ad98000002c715970d662084fdf3a6200000166a6a74c5987d46d7791b49a04704c09408057822d800000033716df3257086db9afb453a15a093922000001ab95a810d69d736d122d3cb1b564be579f3c6e70e909692571ac05400000000000000001f6914e2c5b0fc539059337484d1519605d31b083a4508edb4c4a546fe8e5f9b5a 0xee8e000000858d9800000)))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 1092 319 shifts tags
def states := dagTraceF m stock 9 forest
def reference := checkedAddress 1092 states address
def preferred (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => (pickBlockF k 9 (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x74100200008000808c0021c00020130001c084008101d0015c2000200008001103083108080656100043000000002003 0x200008090001d0820240420040800070480020027000820067530c0700001000000445080000042105101040081007) (pickBlockF k 3 0x420800030080000870000470c30021820400052000000000000001022040000c1001081008040000000000140701000 0xe001100000240048003101000300082000000200000008100080200000080002000040007040580000000040140003)) (pickBlockF k 6 (pickBlockF k 5 0x74100404300000100600204008714500014000010000100800408048700300119c08000204100010000004000c180 0x1000c00817012440801020400000030011400000000010800800022440000800040001412480000461000400c5201000) (pickBlockF k 7 0x2480480002040001c01c014000000000020700300100c2000000000000000413020001025820420c0002000084008041 (pickBlockF k 8 0x450830c408000800e001002108040280000084000000040000842000001100200000000280000001048047 0x21801020801800400010080850400400010c60c0041041000240008040000001101100080005105000047)))) (pickBlockF k 13 (pickBlockF k 11 (pickBlockF k 10 0x400430400000460020c000100020000500120000d01d1000400400000000000001c0003002005004040000880000 0x871000480040002080000060070400a30400820070c104100300130008a1c0146202000080000180187000004000080) (pickBlockF k 12 0x2000180000000000408c00000c00000000440940081860800036010000408801001420021063410000000001800021c0 0x70080c03401800800050420810040000002011420022021000000001000c02030805800000060000841c20020c0202)) (pickBlockF k 15 (pickBlockF k 14 0x215c08000004520100018000000500c0000020401450000800020470000000000000800010001431800c0200048002 0x587040042000040000000002000144000059506002081000100000000000000000200001181100340000046080001) (pickBlockF k 16 0x410000140c80000010002420420047401c0080000000043143141001000003008040180080006000200048000000040 (pickBlockF k 17 0x1003002000001c00000000003400800040052c208104170048208c0080080080421c40400000000021c000610c042082 0x80)))))) i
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

end Shape18

namespace Shape18Images
def records : List (Nat × Nat) := [(0x33333333cccccccc, 0xf7c000e78000d74000c70000b6c000a680009640008607de0006da0005d60004d20003ce0002ca0001c60000c2000)]
def data := transportedBounds tableWord 10 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape18.lower (by decide +kernel)
end Shape18Images

namespace Shape19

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

end Shape19

namespace Shape19Images
def records : List (Nat × Nat) := [(0x5555555555555555, 0x7e07c07a07807607407207006e06c06a06806606406206005e05c05a05805605405205004e04c04a048046044042040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape19.lower (by decide +kernel)
end Shape19Images

namespace Shape20

def m : Nat := 0x55555555aaaaaaaa
def g : Nat := 0x11515550002222a
def stock : List Nat := [0xaaaaaaaa, 0x1111111122222222, 0x50505050a0a0a0a, 0x55005500aa00aa, 0x55550000aaaa]
def cuts : List ReplayBound := [priceEntry tableWord 0x55550000aaaa0000 7, priceEntry tableWord 0x50505050a0a0a0a 7, priceEntry tableWord 0x55005500aa00aa 7, priceEntry tableWord 0x4444444488888888 7, priceEntry tableWord 0x5555555500000000 7, priceEntry tableWord 0x55005500aa00aa00 5, priceEntry tableWord 0xaaaaaaaa 5, priceEntry tableWord 0x1111111122222222 5, priceEntry tableWord 0x50505050a0a0a0a0 5, priceEntry tableWord 0x4141414182828282 6, priceEntry tableWord 0x55550000aaaa 5, priceEntry tableWord 0x5555aaaa0000 6, priceEntry tableWord 0x5500550000000000 4, priceEntry tableWord 0x4411441188228822 6, priceEntry tableWord 0x50005000a000a00 4, priceEntry tableWord 0xaa00aa 4, priceEntry tableWord 0x50500505a0a00a0a 6, priceEntry tableWord 0x1111111188888888 6, priceEntry tableWord 0x55000055aa0000aa 6, priceEntry tableWord 0x1111000022220000 4, priceEntry tableWord 0x5050505000000000 4, priceEntry tableWord 0x444400008888 4, priceEntry tableWord 0x50500000a0a0000 4, priceEntry tableWord 0xa0a0a0a 4, priceEntry tableWord 0x404040408080808 4, priceEntry tableWord 0x50005000a000a0 4, priceEntry tableWord 0x55000000aa0000 4, priceEntry tableWord 0x44004400880088 4, priceEntry tableWord 0x4444444400000000 4, priceEntry tableWord 0x5555000000000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0x92000209070e23081302000f2d0014030100030100050e0c020d000105170303030d01020002000000000306220c090004050100111e0f) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 1 0x3a9c0d26f800eca86b2b000fce56a3f5c0db7cbf820e1782c410da20abc20a93db1148c43e18c00003eb4d88f727294346600218bcb0658b1000030270363f5ba6cb48d3500062af (pickBlockF k 2 0x7b9ccc8ea11bc0c4a376ac4ac5e712e90ee00e80006727c0dc56ed002d9d4f80683400513e001be29003c064884e0018a42722105cbd5a1d9d8050d8dc82b974a38564a00225184c 0x1b00072da589e418ac7f80000d9000ec0007329e5e6c73a21d88a42b15000796ba15347b761fc009f001e42c5d1494cac0074229b68e0013c00aa453b8ba000030148da000d13089))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 19 6 (fun k => (pickBlockF k 1 0xa82daee989a52721c622f24a5c576351935925546a600002492d491259249c48965a52a87a5b434732c8ce582391c5a94465151803d2091a39554cc86db541ad34a42540bf2c4fcbc939da3312480d2d08000000000182a928d6d19334945b7724d8055141210c945000005c4bc302ba1b6e504b52c0fe48a7800009209d289596c9812a6c0f6b4ee955dd3691b560e8cc000028d1c28d66 (pickBlockF k 2 0x2f4b41e4d539b03ba6c9447c02db144b334a6e1f4d8a88ccbd2b062409449d24959512898925be8d800000e11c97351be4d92c92e3c1ac915700000ab1988d2d9136aa04992890800001713f6b04a0000081ae1126600000245b1412b49242244c20000091b0c91279628ed29b5652a079379625e909390c37244615049c40571dd32dc16d544a6a81743c97bbc62000001e55d56353b825 0x552cc000010d2087b56934c01e8e6502b172512f4ae00000000011b5a00000a2d98000049257948b6460d50daa97825696c51e8e551a8bba6e0f6af2896800001f824674d886d88b9199fa6c694c4d693800000936c00000f49510db6493428f26a48d64000f800009602ed21ba5817ca343000012cd2c000034a6c51ad54ed0dddb10000000000700d52012ac92400000a116ec4b6a8025))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 192 55 shifts tags
def states := dagTraceF m stock 9 forest
def reference := checkedAddress 192 states address
def preferred (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => (pickBlockF k 1 0x84001000201202513001200107000a11000071300a00100110100010107001 (pickBlockF k 2 0x101100304111020a201142120200000020000101201002100111001000220106 0x3021210210000002000141001000001001020011010002210102071001210000))) i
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

end Shape20

namespace Shape20Images
def records : List (Nat × Nat) := [(0x55555555aaaaaaaa, 0x3e03c03a03803603403203002e02c02a0280260240220207c07406c06405c05404c04403c03402c02401c01400c0040), (0xf0f0f0f00f0f0f0f, 0x13d13c13513412d12c125124119118111110109108101100fc4f84dc4d84bc4b849c49846c46844c44842c42840c4084), (0xff00ff0000ff00ff, 0x23d23c23923822d22c229228215214211210205204201200fc8f88ec8e88bc8b88ac8a885c85884c84881c81880c8088), (0xffff00000000ffff, 0x43e43c43a43843643443243040e40c40a408406404402400fd0f50ed0e50dd0d50cd0c503d03502d02501d01500d0050), (0xffffffff00000000, 0x2402502c02d03403503c03d02602702e02f03603703e03f800840a00a40c00c40e00e408808c0a80ac0c80cc0e80ec0)]
def data := transportedBounds tableWord 10 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape20.lower (by decide +kernel)
end Shape20Images

namespace Shape21

def m : Nat := 0x5555aaaa5555aaaa
def g : Nat := 0x11502221555222a
def stock : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def cuts : List ReplayBound := [priceEntry tableWord 0x4444888844448888 7, priceEntry tableWord 0x5555000055550000 7, priceEntry tableWord 0x5555aaaa 5, priceEntry tableWord 0x5050a0a05050a0a 5, priceEntry tableWord 0x5500aa005500aa 5, priceEntry tableWord 0x4444222244442222 7, priceEntry tableWord 0x5050a0a05050a0a0 5, priceEntry tableWord 0x5555aaaa00000000 5, priceEntry tableWord 0x5500aa00005500aa 5, priceEntry tableWord 0x5500aa005500aa00 5, priceEntry tableWord 0xaaaa0000aaaa 6]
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
def shifts (i : Nat) : Nat := pagedUnpackF 4 6 (fun k => 0xd12035) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xca00a15320ee003d003600601fc9db2887070a00fd) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 14 6 (fun k => 0x382f000383fe8efa3f14d0000007c000e0dc000451383b3d1382be8df827e0cfa330003823) i
def forest := unpackIndexedForestF stateCodes 10
def address := addressOf 0 22 6 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 22 states address
def node := dagCheckNodeWithF m g cuts states reference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots : dagCheckRootsF m g cuts (reference 0) stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlockF 0 22 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 22 → node i = true :=
  (certBlock block0)
theorem lower : LowerBin m stock g 9 :=
  lowerFromAddresses (forest := forest) (fuel := 8) (count := 22) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots allNodes

end Shape21

namespace Shape21Images
def records : List (Nat × Nat) := [(0x5555aaaa5555aaaa, 0x3e03c03a038036034032030bc0b40ac0a409c09408c084001e01c01a0180160140120103c03402c02401c01400c0040), (0xffff0000ffff0000, 0x300310320330340350360374004404804c05005405805c003803903a03b03c03d03e03f6006406806c07007407807c0)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape21.lower (by decide +kernel)
end Shape21Images

namespace Shape22

def m : Nat := 0x55aa55aa55aa55aa
def g : Nat := 0x10215221502152a
def stock : List Nat := [0xaa00aa00aa00aa, 0x1122112211221122, 0x50a050a050a050a, 0x55aa000055aa, 0x55aa55aa]
def cuts : List ReplayBound := [priceEntry tableWord 0x55aa55aa 5, priceEntry tableWord 0x55aa55aa00000000 5, priceEntry tableWord 0x50a050a050a050a 5, priceEntry tableWord 0x5500550055005500 5, priceEntry tableWord 0x4488448844884488 5, priceEntry tableWord 0x55aa000055aa0000 5, priceEntry tableWord 0x50a050a50a050a0 6, priceEntry tableWord 0x1122448811224488 6, priceEntry tableWord 0x1188118811881188 6, priceEntry tableWord 0x4488448811221122 6, priceEntry tableWord 0x500a500a500a500a 6, priceEntry tableWord 0x50a0050a50a0050a 6, priceEntry tableWord 0xaa00aa00aa00aa 5, priceEntry tableWord 0x408040804080408 4]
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
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => 0xa70000) i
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

end Shape22

namespace Shape22Images
def records : List (Nat × Nat) := [(0x55aa55aa55aa55aa, 0x3e03c03a038dc0d40cc0c4002e02c02a0289c09408c084001e01c01a0185c05404c044000e00c00a0081c01400c0040), (0x5a5a5a5a5a5a5a5a, 0x3e03c036034ec0e40cc0c4002e02c026024ac0a408c084001e01c0160146c06404c044000e00c0060042c02400c0040), (0xf00ff00ff00ff00f, 0x12f12312d121fc4cc4f44c4412e12212c120f84c84f04c0410f10310d1017c44c474444410e10210c100784484704404), (0xf0f00f0ff0f00f0f, 0x137123136122fc4ac4f84a84135121134120f44a44f04a041171031161027c42c4784284115101114100744244704204), (0xff0000ffff0000ff, 0x23b22323a222fc89c8f88988239221238220f48948f0890821b20321a2027c81c8788188219201218200748148708108)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape22.lower (by decide +kernel)
end Shape22Images

namespace Shape23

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

end Shape23

namespace Shape23Images
def records : List (Nat × Nat) := [(0x9999999999999999, 0xfc107cec1078dc1074cc1070bc106cac10689c10648c10607c105c6c10585c10544c10503c104c2c10481c10440c1040)]
def data := transportedBounds tableWord 8 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape23.lower (by decide +kernel)
end Shape23Images

namespace Shape24

def m : Nat := 0xcccc3333cccc3333
def g : Nat := 0x4133304443333
def stock : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def cuts : List ReplayBound := [priceEntry tableWord 0xcccc333300000000 6, priceEntry tableWord 0xc0c03030c0c03030 6, priceEntry tableWord 0xcc003300cc003300 6, priceEntry tableWord 0x4444222244442222 7, priceEntry tableWord 0x4444111144441111 5, priceEntry tableWord 0xcccc0000cccc0000 5, priceEntry tableWord 0x4444000044440000 4, priceEntry tableWord 0xcc330000cc3300 5, priceEntry tableWord 0x8888222244441111 5, priceEntry tableWord 0x8484212184842121 5, priceEntry tableWord 0x8040201080402010 4, priceEntry tableWord 0xcc330000000000 4, priceEntry tableWord 0xc0030000c003000 4, priceEntry tableWord 0x8484212100000000 4, priceEntry tableWord 0x3030c0c00000 4, priceEntry tableWord 0xc0c30300c0c3030 5, priceEntry tableWord 0x8400210084002100 4, priceEntry tableWord 0xc000300000c00030 4, priceEntry tableWord 0x3333cccc0000 5, priceEntry tableWord 0x8844221188442211 5, priceEntry tableWord 0xc00c300300000000 4, priceEntry tableWord 0x3300cc000000 4, priceEntry tableWord 0x8844221100000000 4, priceEntry tableWord 0xc00030000c000300 4, priceEntry tableWord 0x4040202040402020 4, priceEntry tableWord 0x4400220044002200 4, priceEntry tableWord 0xc0300000c03000 4, priceEntry tableWord 0xc0c303000000000 4, priceEntry tableWord 0x8080202040401010 4, priceEntry tableWord 0x8800220044001100 4, priceEntry tableWord 0x4444222200000000 4]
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
def shifts (i : Nat) : Nat := pagedUnpackF 7 6 (fun k => (pickBlockF k 1 0x43458e3ead28e022800304242003818700001020324001020e28a872414485061018a180048110580030218288060010102041010644187 (pickBlockF k 2 0x341801806e00103c0c41602a020a0148a005c9000808e8002612151c644803400100001481a06083030e2420508201800818308301c01d 0x21c04c086b18900ac38f606001602280070000000))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x793d000cc1532c32642cac878906c35828003a185264d3eabc7818002d40000488dd464e282f422f01e385e2007326448437b391f4006d801a02d18a0c00002199970364fae99a00 0x55944fc9017000e4b7132544c003a30a00be1f800a012002e5e000002211c2f1d3b04cb153b10bcb8480c8d4b03f06400bc7604400ab4432cb48f52bf4783b05130207b6fa1c0050) (pickBlockF k 3 0x40ee6819562111938cbc3a6a0c1f0d847a6824002d8f46e545e90d2e7a1f0edd6b81b80ce6511ea4514de58a295c76338a8f4582cbf400a54e27d14005f9108ec40013934ec 0x589342ea4120e4e455283b4aa474f11122002500060e400000fe3f53bb17a0d00251ce2173a7800b600028b448413299c0000299a29e003f90c0017049c4c223b840099002ed1ead)) (pickBlockF k 6 (pickBlockF k 5 0x43001ee0153801ae7d2d380b4932a8d4662300000aea31316dc84000000c800571b9de583402400a763b7122120039c24ef499c0b88a2f001646a3d995a6ec310d0707500104945a 0x408008e707b91c72fb441553e8364334d6ba288088cf83485d2a9340b49bc0337240d42c27154842646aa1ccf237becec50028895a06000101ebd580f9307d542d1ec4e551644463) (pickBlockF k 7 0x350005c5c63828e6c05c3c97000000a836fe12b111c0d0a938bab3333559e4173130c020690018888088bd6ceb2c3e0006e7c9484d0020a3002195039094702a114524e0b0d06a2b (pickBlockF k 8 0x511000e40b83474235e12c249f0d3708a4f001581e0052a180013383a466e7782e1ca600009c344a3891400a70037926005997490074fbfd6e4180240246249128d6da169a1fc00 0x935c2d03a6f2d3602a00))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 21 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x389b006e050000002ea46448a6bcd1788a48854b5e2e822bb852df308a2a85d7cca29408d9918a4000007cdaf940949576a8e7d60575a91c41b0a98a42f14d000001dc0d000000000005d4a692c1306a48c54c5e5551a8ca4d1126bc2a458771a5116d50a98b6000006689389a130a006c5023a1b8a20e8d78a32c80000003123000001de2b8b71447709e95315c000000000020ca3bce8d43928a331375e1af3e651c0509a00000 0x281a3a3811086488ec95e6302a000000ba28aefa445192eaf0979090a80000028023356d285e4a443350175af0000013509ade04c000000be971dc24a00000000001749780003e744602a4af95314d128a4ee35b1989d9f652ddc48c331272a495a9b175c06d8d5a462822fa8cd74000005485e2a52fb80130000002aa5e4d01ea7ad742128acd1375b80a2129514d8aa440453c1a2b241352402a2314a219ae318d5000000d3825) (pickBlockF k 3 0x1d9474fa3445d6283b2d14fb4bcee3531852a26b14818078d8a581549e89e914a949ed885418eb21f91808b6b00000076422ba8175d926c330376ddae042911688bc5494f525269f650d75498ebb501980b85e4d96e2b8ee34b4b1243d0921926a49a835389362629b1ab68c3534a199239ac8e8fb09e3a2351189d1528d400000bb06c5da283b917c5d28e000005ddae872915dc28ef0948000000ccd3df368adf246 0x57522b3451d42288d715c6691b8cc8dc0c4bcc6254152300d4928058bc84b5404ca4156954378b0000005dd2e800000fb8b647a5e0000000000134284bba37770ad82c529cf4b8e694a00000110915dc8aeb1b5c814a229413400000c8c50000000b85107406a0634620d22868135dc4bc00000000003640f42a46a51814000000b8572076b00000020c228bd149ee49874014549a821b178000007db5e000003b84fd8b6a0a6a46)) (pickBlockF k 6 (pickBlockF k 5 0x771af0000005504a33047771a380000033690dcb551362c322535526b0ee0464d49a30e1503d4a4ee15f000000000001a4685494b6492f154d414028ac534800000000000a04a600000198a59da9419749a1b94c0cda9128d7400000ec8153ee2f10cd119a2baaa84d0000018a514f008a5cc64501a20bad29dc68c50137280a3800001c08c054a4d575af0664f51a4aa7dc5f4d5af3f40d5f7498151350000039e17152488cd35f 0x53492800000fc8b03a24d598221d2db1fa26a6b1453ec268cc53ca94ae5024623ca6a7cd204d6a8df34a771abb22130a92b6de4602a4a1b560f59a48abac522812530f150e98d88ea487ad1a26a948646d89a342702280c2930186b05494d4d40aa5a9701648c7dc574f52e80a97db7ac09214679c1a9f653ca924e2e0140000040e9506a6a4ee3526dc2e030951c828ca29461542291ed499a28a3301f1612c1dcd716eac02a454) (pickBlockF k 7 0x4f51b8000014526ce026c7709bbd85916c2c84a05d3142295251c8f8a400000000001009406026c5035f6dd2e2928d52468eef05c059a52484d874254300150d1a68bad48d646d0056401526a27178162a4d225e3a628000000742a4ccc5273dae3b28d86609e5493505812906514000000d35c4d1211d05300546a2eb4647c22bcc115d148ccca3d2a62f8aa494e8288cd25f5d9b63b8d7ce94d8d493a61d2a0bad4c2f28c8d355 (pickBlockF k 8 0x3ee298aa51400000de24c6f22c396154fb8a4bb460171ae2dc550fb08e54a474c5b60cc93c580a886a560000006e4d1dc2760000077099a6a0b4000000ab5e0f5af00b148fb29ab61340f42682cd180c4a40b25e000000c91b14568ef61541981383915800000ee05e0000026a578058a600000199a3aba8d51c28a2e83d3f22a1f651c5e6bce4015054a53a89759949aec85d19895b34d14d668a19b5069d232af160726b800000 0xcb84d555268bb17ca04bcd75603a09a2b0d140246a00000))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 521 152 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 521 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 4 (pickBlockF k 2 (pickBlockF k 1 0x80100c200940011c00080610080000400000a8100800040038c400042000000010001880100c00 0x8d80180200014008020380430300000400300000e8022844190001020000000808c000006000c00) (pickBlockF k 3 0x608200086000003680001020018c6000400008000004b000601000e00001000201800000421 0x10c004046d10023000e01802a0000620860000800000b00001080000000100000001620000200000)) (pickBlockF k 6 (pickBlockF k 5 0x40020880000000100c260000e08000000602000000402494600081618420000001800468003005c0 0x18020000600188f0006020080000000586000400000005b98401c03004e100c0018c200880000002) (pickBlockF k 7 0x200015800013800004320088700c200088a08c430002019000004000004700020228600100018c20 (pickBlockF k 8 0x84030002038e3118868002a000403084200140200c2002002034600800009e00084001000a08000 0x1c0000040))))) i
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

end Shape24

namespace Shape24Images
def records : List (Nat × Nat) := [(0xcccc3333cccc3333, 0xffe082efa082df6082cf2082082b6c082a680829640828607de0826da0825d60824d208208234c082248082144082040)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape24.lower (by decide +kernel)
end Shape24Images

namespace Shape25

def m : Nat := 0xcccccccccccccccc
def g : Nat := 0x404440444044c
def stock : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def cuts : List ReplayBound := [priceEntry tableWord 0xc0c0c0c0c0c0c0c 6, priceEntry tableWord 0xcc00cc00cc00cc 6, priceEntry tableWord 0xcccccccc 5, priceEntry tableWord 0xcccc00000000cccc 7, priceEntry tableWord 0xcccc0000cccc 5, priceEntry tableWord 0x4444444488888888 7, priceEntry tableWord 0x4444888844448888 7, priceEntry tableWord 0x4444444444444444 5, priceEntry tableWord 0xcccccccc00000000 5, priceEntry tableWord 0xcccc0000cccc0000 5, priceEntry tableWord 0x4444000044440000 4, priceEntry tableWord 0x4444444400000000 4, priceEntry tableWord 0x4488448844884488 5, priceEntry tableWord 0xcccc 4, priceEntry tableWord 0x4848484848484848 5, priceEntry tableWord 0x408040804080408 4, priceEntry tableWord 0xc0c00c0c 4, priceEntry tableWord 0x48004800480048 4, priceEntry tableWord 0xc0000c00c0000c 4, priceEntry tableWord 0xc000c0000c000c 4, priceEntry tableWord 0xc0c000000c0c 4, priceEntry tableWord 0xcc00000000cc 4, priceEntry tableWord 0xc000c00000c000c 4, priceEntry tableWord 0x404040408080808 4, priceEntry tableWord 0xc00000c0c00000c 4]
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
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 2 (pickBlockF k 1 0x9e200000004000210f014000004009446004620000410120080a1200890180000000080c018060 0x10020200220008000066111014000021000214229804030040018a0088c028048200404000130000) (pickBlockF k 3 0x18c6300403614014800028000018000000201003000a444448000001000090001000200880020040 0xc04))) i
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

end Shape25

namespace Shape25Images
def records : List (Nat × Nat) := [(0xcccccccccccccccc, 0xffe000efa000df6000cf2000bee000aea0009e60008e20007de0006da0005d60004d20003ce0002ca0001c60000c2000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape25.lower (by decide +kernel)
end Shape25Images

namespace Shape26

def m : Nat := 0xf0f0f0f0f0f0f0f0
def g : Nat := 0x10107010503070
def stock : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def cuts : List ReplayBound := [priceEntry tableWord 0xf0f0f0f000000000 7, priceEntry tableWord 0xf000f000f000f000 5, priceEntry tableWord 0xf0f00000f0f00000 5, priceEntry tableWord 0x3030303030303030 5, priceEntry tableWord 0x5050505050505050 5, priceEntry tableWord 0xa050a050a050a050 6, priceEntry tableWord 0xf000f000f000f0 5, priceEntry tableWord 0xc0c03030c0c03030 6, priceEntry tableWord 0x5050000050500000 4, priceEntry tableWord 0xf0f00000f0f0 5, priceEntry tableWord 0x3000300030003000 4, priceEntry tableWord 0x6060606060606060 5, priceEntry tableWord 0xf0f0f0f0 4, priceEntry tableWord 0x30c030c030c030c0 5, priceEntry tableWord 0x5050a0a05050a0a0 5, priceEntry tableWord 0xf0f00000f0f000 5, priceEntry tableWord 0xf00000000000f0 4, priceEntry tableWord 0x50005000a000a0 4, priceEntry tableWord 0xf000000000f0 4, priceEntry tableWord 0x30300000c0c0 4, priceEntry tableWord 0x3000300000300030 4, priceEntry tableWord 0xf0f000000000 4, priceEntry tableWord 0xf000f000000000 4, priceEntry tableWord 0xf0f0f0f00000 5]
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
def shifts (i : Nat) : Nat := pagedUnpackF 6 6 (fun k => 0x3441205f4b086080006b03f427912030c014b25410202908100000054700154500148e) i
def tags (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 1 0x2e223897d180df7367da00b8f7961f9e752de299e8b300a8a72c3486e620c1dc0074005a4a2b00361f00d51a18d773117904693f95bdae44100073e0098ca9e7 (pickBlockF k 2 0xe8fb4a1068c67181aa06e810b0bae17fd7f97410d500e3def300eb00aa8a00a4570d559ace00008b711800219800277ee3514e0515c3c04f37006400df4f1f68 0x4f00e91200b1f2614cc74d4c00d58b0a95f98d1e705b26d804685d0052009c61bcecd426))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 19 6 (fun k => (pickBlockF k 1 0x9f8a2a257139a1af9407147ee2940f81a2bc60814bc3e9b00000321522d6901a4ac4123cf0141049e20d0cf89a164531024f1918000000795c8e4d9484ccc1a9afc5810696b293a909db0a3b000008c8cc000008137576c12a17000000812f714660000206290824b648a6be53041218a8240003e20d1cd40a3885c8449a3b14a200c30a375f8a400001c9a82425e9c68708914bc9b9234e (pickBlockF k 2 0x6146607141b9af38b5c934668c8fe4c1dabc504e696a217271a7a714e51ac0309b0612e0814758059484fc4119c9a3b0f4a00000072283725e326a2000023a30000001027ec28fc000038b50952b8208dc109a0ca5e1047e0000000003702404068e28dc00004d94ea1028000003491ce347646bcb204c40a58813395ac0f04d03d2e22354104760000040a780000644be791817c2649823 0x5f8a00000139a7881230000058d48409db8b5110286204ae649a4e34b00000b252c3c2e273477c051380506230498330f2a1484ddc51dcfa4e4646ee2972441e000005928600000bd1ba323b9c29c20d3cc1a496342))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 165 48 shifts tags
def states := dagTraceF m stock 8 forest
def reference := checkedAddress 165 states address
def preferred (i : Nat) : Nat := pagedUnpackF 5 6 (fun k => (pickBlockF k 1 0x4b040300c503c07000030000901400784a0014000480098001000c03800100ce478c1328001008e0 (pickBlockF k 2 0x100a0624512b2022b020000090000b2800000000781810000160007081803b04000000080002946c 0xc0014070000100462008f00442048000900a958cc7))) i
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
def records : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 0xffef7c000000df6d74000000beeb6c0000009e69640000007de75c0000005d65540000003ce34c0000001c6144000000), (0xff00ff00ff00ff00, 0xffef7c000000efae78000000beeb6c000000aeaa680000007de75c0000006da6580000003ce34c0000002ca248000000)]
def data := transportedBounds tableWord 9 records
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound : KnownBin data := transportedSound Shape26.lower (by decide +kernel)
end Shape26Images

namespace Through5
def data : List ReplayBound := (((Shape13Images.data ++ (Shape14Images.data ++ Shape15Images.data)) ++ ((Shape16Images.data ++ Shape17Images.data) ++ (Shape18Images.data ++ Shape19Images.data))) ++ (((Shape20Images.data ++ Shape21Images.data) ++ (Shape22Images.data ++ Shape23Images.data)) ++ ((Shape24Images.data ++ Shape25Images.data) ++ (Shape26Images.data ++ Through4.data))))
theorem sound : KnownBin data := (joinBounds (joinBounds (joinBounds Shape13Images.sound (joinBounds Shape14Images.sound Shape15Images.sound)) (joinBounds (joinBounds Shape16Images.sound Shape17Images.sound) (joinBounds Shape18Images.sound Shape19Images.sound))) (joinBounds (joinBounds (joinBounds Shape20Images.sound Shape21Images.sound) (joinBounds Shape22Images.sound Shape23Images.sound)) (joinBounds (joinBounds Shape24Images.sound Shape25Images.sound) (joinBounds Shape26Images.sound Through4.sound))))
end Through5

namespace Root

def m : Nat := 0xffffffffffffffff
def g : Nat := 0x11717771557377f
def stock : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def cuts : List ReplayBound := [priceEntry tableWord 0xf0f0f0f0f0f0f0f0 9, priceEntry tableWord 0xffffffff00000000 10, priceEntry tableWord 0xcccccccccccccccc 9, priceEntry tableWord 0xffff0000ffff0000 9, priceEntry tableWord 0xff00ff00ff00ff00 9, priceEntry tableWord 0x3333333333333333 8, priceEntry tableWord 0x5555555555555555 8, priceEntry tableWord 0xff00ff00ff00ff 8, priceEntry tableWord 0xffffffff 9, priceEntry tableWord 0xffff0000ffff 8, priceEntry tableWord 0xaaaaaaaaaaaaaaaa 8, priceEntry tableWord 0xf0f0f0f0f0f0f0f 8, priceEntry tableWord 0x33333333cccccccc 10, priceEntry tableWord 0x5555000055550000 7, priceEntry tableWord 0x55555555aaaaaaaa 10, priceEntry tableWord 0xffff00000000ffff 10, priceEntry tableWord 0xff00ff0000ff00ff 10, priceEntry tableWord 0x5555aaaa5555aaaa 9, priceEntry tableWord 0xf0f0f0f00f0f0f0f 10, priceEntry tableWord 0xcccc3333cccc3333 9, priceEntry tableWord 0x5555555500000000 7, priceEntry tableWord 0xaaaa0000aaaa 6, priceEntry tableWord 0x3333333300000000 7, priceEntry tableWord 0xcc00cc00cc00cc 6, priceEntry tableWord 0xc0c0c0c0c0c0c0c 6, priceEntry tableWord 0xf0ff0f00f0ff0f0 8, priceEntry tableWord 0xffff0000ffff00 8, priceEntry tableWord 0xff0000000000ff 7, priceEntry tableWord 0xaa00aa 4, priceEntry tableWord 0x4444888844448888 7, priceEntry tableWord 0xff00000000ff 7, priceEntry tableWord 0x2222222222222222 5, priceEntry tableWord 0xf000f0000f000f 7, priceEntry tableWord 0x55005500aa00aa 7, priceEntry tableWord 0x3300330033003300 5, priceEntry tableWord 0xa0a0a0a 4, priceEntry tableWord 0x2222222288888888 7, priceEntry tableWord 0x3000300030003000 4, priceEntry tableWord 0x5050505050505050 5, priceEntry tableWord 0x3030303030303030 5, priceEntry tableWord 0xf000f000f000f000 5, priceEntry tableWord 0xa0a0a0a0a0a0a0a 5, priceEntry tableWord 0x5500550055005500 5, priceEntry tableWord 0x33330000cccc 7, priceEntry tableWord 0x3300330000330033 7, priceEntry tableWord 0xcccc 4, priceEntry tableWord 0xff000000ff000000 5, priceEntry tableWord 0xf00ff00ff00ff00f 8, priceEntry tableWord 0x4444444444444444 5, priceEntry tableWord 0xffff000000000000 7, priceEntry tableWord 0xff00ff0000000000 7, priceEntry tableWord 0x50505050a0a0a0a 7, priceEntry tableWord 0xf0f0f0f000000000 7, priceEntry tableWord 0x3333000033330000 5, priceEntry tableWord 0xcccc0000cccc0000 5, priceEntry tableWord 0xf0f00000f0f00000 5, priceEntry tableWord 0xf0f000000000f0f 7, priceEntry tableWord 0xffff0000 6, priceEntry tableWord 0xf000f00000f000f 7, priceEntry tableWord 0xaa00aa00aa00aa 5, priceEntry tableWord 0xaa00aa0000aa00aa 7, priceEntry tableWord 0x5500aa005500aa 5, priceEntry tableWord 0xa0a0a0a00a0a0a0a 7, priceEntry tableWord 0xaaaaaaaa 5, priceEntry tableWord 0xf0f000000f0f 7, priceEntry tableWord 0x5050a0a05050a0a 5, priceEntry tableWord 0x5050000050500000 4, priceEntry tableWord 0xf0f00000f0f0000 5, priceEntry tableWord 0xff0000000000 4, priceEntry tableWord 0xcccccccc00000000 5, priceEntry tableWord 0xff000000000000 4, priceEntry tableWord 0xa500a500a500a500 6, priceEntry tableWord 0xa050a050a050a050 6, priceEntry tableWord 0x5500000055000000 4, priceEntry tableWord 0xff000000ff00 5, priceEntry tableWord 0xf000f0000000000 4, priceEntry tableWord 0x9999999999999999 8, priceEntry tableWord 0xf000f000000000 4, priceEntry tableWord 0x44008800440088 4, priceEntry tableWord 0x4444444488888888 7, priceEntry tableWord 0xff000000ff0000 5, priceEntry tableWord 0x3030303003030303 7, priceEntry tableWord 0xf0f00000f0f0 5, priceEntry tableWord 0xf0f0f0f00000000 5, priceEntry tableWord 0x4444000044440000 4, priceEntry tableWord 0xaaaaaaaa00000000 5, priceEntry tableWord 0xf0f000000000 4, priceEntry tableWord 0x55aa55aa55aa55aa 8, priceEntry tableWord 0xcccc00000000cccc 7, priceEntry tableWord 0xffff 5, priceEntry tableWord 0xff00ff 5, priceEntry tableWord 0xcccc0000cccc 5, priceEntry tableWord 0xf000f000f000f00 5, priceEntry tableWord 0xa00aa00aa00aa00a 5, priceEntry tableWord 0x4444444400000000 4, priceEntry tableWord 0xffff00000000 5, priceEntry tableWord 0xc0c03030c0c03030 6, priceEntry tableWord 0xff00ff00000000 5, priceEntry tableWord 0x2222222200000000 4, priceEntry tableWord 0x5a5a5a5a5a5a5a5a 8, priceEntry tableWord 0xaaaa00000000aaaa 5, priceEntry tableWord 0x5a005a005a005a 5, priceEntry tableWord 0xf000f000f000f0 5, priceEntry tableWord 0x50a050a050a050a 5, priceEntry tableWord 0xf0f000000000000 4, priceEntry tableWord 0xcc003300cc003300 6, priceEntry tableWord 0xf0f0f0f 5, priceEntry tableWord 0x228800002288 4, priceEntry tableWord 0xf00f0000f00f 5, priceEntry tableWord 0xcccccccc 5, priceEntry tableWord 0x1212484812124848 6, priceEntry tableWord 0x1122448811224488 6, priceEntry tableWord 0x282800002828 4, priceEntry tableWord 0xf0000f00f0000f 5, priceEntry tableWord 0x5a5a0000 4, priceEntry tableWord 0x2828282828282828 5, priceEntry tableWord 0x5500550000000000 4, priceEntry tableWord 0x6060606060606060 5, priceEntry tableWord 0x6666000066660000 5, priceEntry tableWord 0xaaaa5555 6, priceEntry tableWord 0xff00ff00 4, priceEntry tableWord 0xf00000f0f00000f 5, priceEntry tableWord 0x9009900990099009 6, priceEntry tableWord 0x3003300330033003 5, priceEntry tableWord 0x3003c00c3003c00c 6, priceEntry tableWord 0x5050505000000000 4, priceEntry tableWord 0xa00a0000a00a 4, priceEntry tableWord 0x2288228822882288 5, priceEntry tableWord 0xf0f0f0f0 4, priceEntry tableWord 0x33cc000033cc 5, priceEntry tableWord 0x3c3c00003c3c 5, priceEntry tableWord 0xc0c0c0c00c0c0c0c 5, priceEntry tableWord 0xcc00cc0000cc00cc 5, priceEntry tableWord 0xaaaa000055550000 6, priceEntry tableWord 0xcc00cc0033003300 5, priceEntry tableWord 0xc0000c00c0000c 4, priceEntry tableWord 0xf000f00000f000f0 5, priceEntry tableWord 0x50005000a000a0 4, priceEntry tableWord 0x50005000a000a00 4, priceEntry tableWord 0xaa00aa0055005500 5, priceEntry tableWord 0xf0f000000000f0f0 5, priceEntry tableWord 0x408040804080408 4, priceEntry tableWord 0x4848484848484848 5, priceEntry tableWord 0xf000f0000f000f00 5, priceEntry tableWord 0xf0f00f0ff0f00f0f 8, priceEntry tableWord 0xff0000ffff0000ff 8, priceEntry tableWord 0x1111888811118888 6, priceEntry tableWord 0x500a500a500a500a 6, priceEntry tableWord 0x44448888 4, priceEntry tableWord 0x55aa0000 4, priceEntry tableWord 0x66660000 4, priceEntry tableWord 0x33003300cc00cc 5, priceEntry tableWord 0xc000c000300030 4, priceEntry tableWord 0xf000f0f000f000 5, priceEntry tableWord 0xf000f00f000f000 5, priceEntry tableWord 0x1111111122222222 5, priceEntry tableWord 0x6600660066006600 5, priceEntry tableWord 0xa0a0a0a050505050 5, priceEntry tableWord 0x60606060 3, priceEntry tableWord 0x48004800480048 4, priceEntry tableWord 0xcc000000330000 4, priceEntry tableWord 0x2040204020402040 4, priceEntry tableWord 0x3333000000000000 4, priceEntry tableWord 0x55aa000055aa0000 5, priceEntry tableWord 0x5a00005a5a00005a 6, priceEntry tableWord 0x5a5a00005a5a0000 5, priceEntry tableWord 0x9090090990900909 6, priceEntry tableWord 0x9900009999000099 6, priceEntry tableWord 0xc0c0c0c030303030 5, priceEntry tableWord 0x55aa55aa 5, priceEntry tableWord 0x5a5a5a5a 5, priceEntry tableWord 0xf00ff00f 5, priceEntry tableWord 0x55550000aaaa 5, priceEntry tableWord 0xa0a000005050 4, priceEntry tableWord 0xaa0000005500 4, priceEntry tableWord 0x3030303000000000 4, priceEntry tableWord 0x3300330000000000 4, priceEntry tableWord 0x4141414182828282 6, priceEntry tableWord 0x4411441188228822 6, priceEntry tableWord 0x4488448844884488 5, priceEntry tableWord 0x50a0050a50a0050a 6, priceEntry tableWord 0xa0a050500a0a0505 6, priceEntry tableWord 0xa5a5a5a500000000 6, priceEntry tableWord 0xaa00550000aa0055 6, priceEntry tableWord 0xaa55aa5500000000 6, priceEntry tableWord 0xff0000000000ff00 5, priceEntry tableWord 0xaa5500 4, priceEntry tableWord 0x5555aaaa 5, priceEntry tableWord 0xf00f0000000000 4, priceEntry tableWord 0xf0f00000f0f000 5, priceEntry tableWord 0xc00000c0c00000c 4, priceEntry tableWord 0xf00f0000f00f000 5, priceEntry tableWord 0x33cc33cc33cc33cc 8, priceEntry tableWord 0x3c3c3c3c3c3c3c3c 8, priceEntry tableWord 0xa050a0500a050a05 6, priceEntry tableWord 0xa500a50000a500a5 6, priceEntry tableWord 0xc3c300000000c3c3 6, priceEntry tableWord 0xf000000ff000000f 6]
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
def shifts (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 15 (pickBlockF k 7 (pickBlockF k 3 (pickBlockF k 1 0x30002c00018580a09100380404060040802000040200030080401028141e0508000060904000040005800000f008440401000042c00028003c060089004010102c2607000241a02 (pickBlockF k 2 0x20240600030080207008000000008042602010040804000480c040001002020200000090008002000000400010901c02001701400030010014000789c0e0005804040d0083c0604 0x881c00001700408000281808010001426040001c0400018480000000080e0006800000201074003f02010000103008000b038000a0400000020d0280c0000038000e0d058200011)) (pickBlockF k 5 (pickBlockF k 4 0x402c3202088000800010080e020001c1e11000240c050001806050602460001002412020180c0000000084614018240000010000a00108384007040180202008100203000840000 0x402030c40a0102058160b0000408000880000040201400000083c0c0500004020a0001800010680042020107c080003804180a01830240f0588c0c150080c000a018100c12) (pickBlockF k 6 0x10301a001a80404100081c22080200016000180000080000436050500804020e87002010001804020602016000180410080007c12000002c0a470980400030b8080201008081002 0xc2e0500040041a0481c1a050106402000080000010800004090101812040000002060380856070c8140407050001404060200c08018000e010280012140207c080f04054020d))) (pickBlockF k 11 (pickBlockF k 9 (pickBlockF k 8 0x18701801010082a1e0302808010000012000000000000081802000502c020a0300000010002014030901010000080408140481c3e02000602a080103000020500400000181c0600 0x2c0a01018000e000201006010080c0001070080200010241c00078503601020300407068f00203020000002058080200000002a03040281411008280001000100a06040000200) (pickBlockF k 10 0x40000a030381c02260a8181a030102c50000582c0414000001002030080008000581000028c40600008200200018280000048280804010180426000900609000200000000040c00 0x180018100000c000f0004006080081016010000406120400004030b8143a02028000406050001a000185c3600000641a310d00022000005c160f008100005028080003038100208)) (pickBlockF k 13 (pickBlockF k 12 0x8004064200800020d0001006000080404000d010020f0d8081e010004000050180006030002c0600030202201008180a03020042400038000408010000002008202c06058000025 0x4800022e0104c2200040340002008140800028002a0a040005a0e008c05205008006404000482610030001a0201008060c0c0e804010000800070c00c1600018000203) (pickBlockF k 14 0x2a014160206860040803000000d0193020060000400040006456010a820000f0481412000001c02000300c082804018000000008ac0f070041c00060801000200043008038000a22 0xd80010050004024000202c0016040600014008080000078340003038400002008000a00020080406078280400008f8020f158084e0e0703c62030a0245201018080e030b81c0401)))) (pickBlockF k 23 (pickBlockF k 19 (pickBlockF k 17 (pickBlockF k 16 0x5814060c0000000030a83c0c07020381a020500054170000c0001040042e26120040600010000009018181803000580203018302606018001403048141a000e8080204120241407 0x689c661b028301e2608800640000044120202000180b0606404010000c0605060c80a260080800040080c02160002c04000282c0a0c000981e160402804000000c022a000080013) (pickBlockF k 18 0x64020181810020382c0c09000600607039682a0f01820000e040180a01000203a000180c10000100424000e808221005800040c030107c130103c381c030000e06000280001 0x38041e61050040a02008280a150001c163000878000800008220f0884c462300000160c020281a060380800100280014190981412010280c0a050101c0001038041208098907600)) (pickBlockF k 21 (pickBlockF k 20 0x180012000f0181a01038043c160103c0a040700c00010111ca2010082c0c040216c16170201c2401010480a4d0805c00000005c0e041882000000a814546001800100400830040a 0x381c3200010a41c38028000001020ac00000385802000c00c22010284410050522c0001100140609008100e080203802030180800030506c04060487c0407020000a00000280001) (pickBlockF k 22 0xa02009bc3001068d808000881416020302800070300006010f03c001d068580e05000280c110c09806020288800000e85412071106404000a04c0a0100000400100038020f 0xc80032110980400020600c08120481420050003c120c06004100f000700a160309080040a82414000000000050003008380789406010003400110302c000b0a8f02602060140200))) (pickBlockF k 27 (pickBlockF k 25 (pickBlockF k 24 0x3840004e010041200008349c22008000220081081038038ac12030e8383a001201c200b0b814040024020041c0000000080885806040482c001b020041222050342607028440033 0x200020240000c0804012582001030d01a0f0108c0400008707e000012802200206806041b800000102870020f1e8082005358540e030704c60040101c001d028700206038200235) (pickBlockF k 26 0x6070301c0c061205c000803844242d0001400252d03c081714004000c0782c0c050a8500200068a42026008380c0307800041b010780002030e404080101c1c1a008000e22 0x18f83e02078640e091082c0002060005008068546013070d80a0409000000f0008090010500000270c838061c2b9700022028142c020f004340a01874021a0882808050b0040800)) (pickBlockF k 29 (pickBlockF k 28 0xb5480a010ac1a2d1203c000503004000000018b80501828020a0c804b018008080208068380402008082a0300020080a01040002407000241e1b03c0e06000040a00010643635 0xc94120d0581c1e070d038a83d0500cd60b098002014038341a180e1a0702f29058a60d218082a901286c180b0409802000007c380b070dc0c03038000c0000014062b008001010) (pickBlockF k 30 0x1186834000300800000100000060080c400d14804480f1b83800050000412170186c00170d0043e281109c003304804000a208107806040040800118dc00000f8940605101fd4001 0x10c082e220000a08000081802040084000098200026098241007070900402)))))) i
def tags (i : Nat) : Nat := pagedUnpackF 9 6 (fun k => (pickBlockF k 52 (pickBlockF k 26 (pickBlockF k 13 (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0x6480126bd3d06120d1003c5321271bedd6425dae59ab80a000bacf232b1be3d022ed08c94d98970a97924c24c47cbfc245f4d800880000001304f00400fc187713c00646d0a5ce00 (pickBlockF k 2 0xa9380756ae108394800d2ed36e920287b5c3c1a4c85a1f9144f1d03482026b901ae2316139f8635f92538616dad5a8360020550d4548ed208f339442a0041b5126002ab494800 0x64006d80138e753348eef71a9ec74892a3d9922a473180078560e0788b28a35ce251c801dccf7c91c000039908aae400045c8cc230a590113f8013caf002891ad47e9c09a00)) (pickBlockF k 4 0x4214558221eadc68005bab99a1416050bc22601bc00003c0e400c5232609600288e4948a39bd8167e259d87c173b001aeb553a5dea6a0022cf27f0027c900068ae002033b18000d6 (pickBlockF k 5 0x690f400c5300686c0005b4038a34e801fa9100265da3a66191bc007a055dc4f3501000ec2b000106c4babdb6dc0ba289c8e4bac14893002d506e77820c0c1f748a4d2f726a1caa50 0x1b1280b5822c22aa00184c200650016c42590001e7c34000f27b0116c00ac432d512e54935cc2007e1dc8eb1003a5c62c62af8a8402010834bb05ac400ef0c3f96c8929341b46d))) (pickBlockF k 9 (pickBlockF k 7 0x349fe050031db0004014dfaeb6995dd0d82b35538f77880014f4003757c481ba5c0e0000091866f572b800974490cdc6c01b6992000029400b84e1319aba170490efc4e00dec00 (pickBlockF k 8 0x601113c5667a5000fe5488c1c6d403cc00001c10152c145801b60c0005d087a1c9c420c3001c9d8a904af41006110014a0a293b132ff40030d6086436c7ef5003fce4001507400a5 0x522c91047798d426f5513d464ea24274c85705a3c00d32d3398a4c7f374480013aa0b2854e97d9ebd3421d8e812189cb2e67ea45ac306783db800309196400093c0685e76385deda)) (pickBlockF k 11 (pickBlockF k 10 0x322c16045003fc400469930e4004539c44da1c00c864976165d2af038c1a0224da2c00b20032c5e993d9e018b02087db2006980086c03b3b098823107d0840669153a92222b5480c 0x1f1b496e55a0e0f6b47e3f0003c002b000d547a31d8002813548746296504003021800ce44b68fe5367b8960004f0b95a406fb34c42a0006d5ae60020424f61a2c82e002100104b5) (pickBlockF k 12 0x21938ad25b5cd0566eb78b628540007c18071147400003b4962515859922a3e08d6a00538ed500700189e63c00401d4143f00078a53b829e83f1fa98004e5d2f5260006ba45659 0xc379c4d85bb8182ca1000000dd2b210c8503c3ace49902b84009f30940e4380b38c665d67ae95c3e07970a67d24044ca7144118007625934002477961624b33000861d4eb018ec1)))) (pickBlockF k 19 (pickBlockF k 16 (pickBlockF k 14 0xa48271000791400000e044754718cf63f712d5989377ad4de51510057a2f2900082001c17958d27a0c5f496001017e9d3e098fee7002e12a3d11001b4004f920002226189fa1c (pickBlockF k 15 0x452ad10035e2c550e63680160005535cfcbc158f934cc6f3d800af6d8885caf249d4b0d82e1d90e40739ac1ed6348ace01432ab538f81c228aa8922b650ed20006c7e560a01552bb 0x3227c60003d000d48f3e97812860a0e8fa68753580013463000000662bc12a937a9d5a852908c12d872185764a050dddc060e979a6736d2440051763191200170ecbad656b5d6e64)) (pickBlockF k 17 0x57979e8274da3468a77b0cd863264801a40050a3d6f003e991620c69801340004a910400123a0a00045ae8f69900309ec530010cd662154002e44360013c9b5e828c000212c87e57 (pickBlockF k 18 0x208000060263e1bcc110bc0f2594a9fc00f700205bef81dabd9e9b003889ae05580180f15b3e0dc1431bf562785f00000554b37c3c8169225baef35a01f8000026000002e0fd321f 0x7f000e45c22b500ca1421703ecc738151e3b3b3057c241c971d4c20312c54cd04979027a41284985d772c9c4330c12ce494318019626803d0fa7b002f04a0001bd8c0462cb2000ef))) (pickBlockF k 22 (pickBlockF k 20 0x7c18804cd00001b20f49928000062bb1d0c2082856cf93ca79e06502300aa4a4b35dc4e0510d1d8434311c54004ba293e0a622501432340002e00512297a8c18181c6954f38586a5 (pickBlockF k 21 0x43b1566003c22400ea260001a9f6a801f24f0fb1c90840e138001b46001ee123f224004a53a9084bc09bd90e006b9c9ca0e7e1502672712fc9c290032c489c42801b600648587a00 0x680000ef16810ce9e2200010685816c004302140a40021874e0733982400431a9590a0023a4d32cc7a1c8dc25652ec4a5104800e3000008ce04f6c8940c2900001600000800c200)) (pickBlockF k 24 (pickBlockF k 23 0x7000e0080024d002b463b5fc571f801e85a7ebb996ee7b2b16600271e0005a39a51b0661083962525128000000015c1a8b2a914c2ba6138c00df44a18a6d42fb0988a8398d5fa74 0xd0da100e2054e2613954a42c001d89ef15daa15ade0b00190007b2012e6229b1562006097d2a332eb50662c39001e42163890e45512271ea8e759ac00573700028bb2e80198df) (pickBlockF k 25 0x278acd2f0553d5108d000015042553e8d2ac6526ca200068fcd0395b000ac886020d84d0001216ee40012d7e674704832061f8e9bc005f00122b54d9f83e0049b2c5c9a2f155c0ad 0x1f85874d549001d4ae1f02dc2e75411516953d8980e12460019cef5784072f50028dfe202023c363d6abb1c6676b0359e005aa44ba5978931149c3d000dcce69b6004a44d8500068))))) (pickBlockF k 39 (pickBlockF k 32 (pickBlockF k 29 (pickBlockF k 27 0x2a2f0f8b40016898d27b974000000338ac005600872f9459b8ae863a84c7c9d060009e0000360544e4b0b5a01a3299c7834370002efa1f984d2000016d72fb000215ad5719b1341e (pickBlockF k 28 0x66801f4c037bc848935b98952632f8d98eda1d8908c326e0f536fa700ad00f424bb400005716d38ec110d1a85e0c2c4c00032aed7ecf25131a8fa2b1f0347f2333126ff392c56624 0x2a89aa76759dcb2682800128000d319ca88518946a843d89826940000074057700106ba7aa0400040927188662801d081d6daf40af249828ecbc00090d26e31a78804a181c09c57)) (pickBlockF k 30 0x4d3c8b41f0003c3e005213c16d46e0005a1b59198c2500f0015c143a1f8001b2c9ddb6002aa987e666928c307e0017c24714c82104b3612e16e0823000eac45500186941ea2c10a7 (pickBlockF k 31 0x6e0a000004135dc2986b27cc2375693936623abf14ae7599e4c00052911fc834ebfcfc37481d87ae023adcac1236af00000109f89ec251bd5a80e3a800128b39001049173001d223 0x5d800000600035ac66000e4220016ac1a0000006cbcc641104a2597a1e82e812f1040031351454cf42ea05d87f5a34004007a2ac36000210de65500249681c002d064000b23cde4e))) (pickBlockF k 35 (pickBlockF k 33 0x5c0002c342c3dc2c0011ba0324b0016494e07bb010200000e432cb2c938c22f7790c7a1305148da2e7c081e4eb310d5aee31b18800a27d2500a32019c1421379ab4ac035f96020f6 (pickBlockF k 34 0x103885496348455614698a442a25ab1528005086c32d5312ede6b83d0f9687961a35900050400601b712050a81638552e9a418b1668142a4daa81159451600170847662133900093 0x86400be2880080812196886876db746a6b5bb29983e601ec2c925e86000f91da34b20829b895c0032b3136f73e29c46f2232b930d8069e0f2ee00064e4867693932e650bb5e47d)) (pickBlockF k 37 (pickBlockF k 36 0x4690d0a6235a74583707854a0b013b80006d55b357e9a510e8c8be2a2581ad3598f142ba00000aa662e38038e9003c4120647b207ab6000006249372e45a580018c00bc25a00fad3 0x3bacdbe003d0f8042700148f60073b7160c8000001c484123898e00019046ba6dad9747429b34ba002981c004629001e470720183c486ba58aa60258e0006b43a7c0041002b0e018) (pickBlockF k 38 0x13a2540ea27be43eb675b44aa273393c8c0000105224a253e8e8d456bec002e55000125f00001560061198d6f47d3ad64497a96d3e0052bdcf2305c3602037001fc08606e228a89a 0x2c17836ef5d819d0d41700d529b2b0f1f22b5d3e4b425003796e0079801081571b81947a2ab8c80475bb500064441a444810b80cc2ea580000000423cda46b10a88e4b048b74d895)))) (pickBlockF k 45 (pickBlockF k 42 (pickBlockF k 40 0x13930d7279241e5b3d99502e7001b13ede70854685e2b80000a70907d50000028500f423aedca5103a50e67920bc126c650a5046176ab90002670a5cf61a23920c003232a5e86d (pickBlockF k 41 0x3e9689a634dad800fe54114146e709b4000036bfcac22793d4986340a105e217a8014e8b4d001dc34252e0eca24ca1004d82e821f6591805972005d29d06bb329340070383cd5200 0x5391cba5a1723844f94d36496a900094b89a7c80142b009bbc84f84612ca6ff0039400373119c4cf46db7d7614791b0b69347000cee3773b800e9062c98e0053a74d2390033c5232)) (pickBlockF k 43 0x26001dc8757ba0820e30a68962540be09c3438968a89249b8070dc2b0005a576b0f95254471a13e237ebe9608a4590df607389fc74c42f1c16200579bce800062f43cfc07be40092 (pickBlockF k 44 0x3506824fd7c87c26ec442a594cc3c9b9807d0d8fce80432801b6e800078dc0000140fc6618b5400577b9a518bc5819534be5d0d41eef4fb9454007c84958e10e284eed200114785a 0x552cc845663a040e71538c0025d00001da754d2cd4e44510e82a762d3fd7a001d34550bd24319a2004b17dc0d516800b00e0290c007b7425d829b039685c2c7305d163261804d894))) (pickBlockF k 48 (pickBlockF k 46 0x188416adb3fb5436f7042d8006d680082caa1611c8050699358eb7749ac00b05ab512274269d47290000ed4276001f0006b76234ded12e3c5822c1bba4ba2f160a4047951091a45f (pickBlockF k 47 0x6ca6ce2cf0022500bb6bb6d92804b358840008ab106d00d000d08d6cac400002b0001cdb488c060af04b2cf6ba5429d5c633b828786b3e148c625000e85c985b255709d4b11c9283 0x688015acf74244e0c77e8518e00310dde8dd10000168700048e83c559f5bae10023c668300328ea25019950aef00325324b7f1193e3271ab4ee694b000000076b2de8534e9152800)) (pickBlockF k 50 (pickBlockF k 49 0x1fb80a647151c4d6096e1d1e66e0b800b6f51c00d6c8d6a37c56b33c0008400609259428223d4d4ea620d4000030095940000000d2401894cd6a846100aa051fb4c00e2001f9c015 0x5c068c00c1dbb000000028df8c97d158949d41801f47807345c22b001a5da642c1a0d60e0b040ea0080120d0e90012deaf7211457efb048a534757b8accc75383d826c65c0a40000) (pickBlockF k 51 0x23bc4fab2409209000689b900bf570949e211685d9c20712747013098452c950e05118000634d72ae51801e4c05d3203ecc000487c67078009acc45bec5c004f9f8a0e10016d840e 0x2417e555a3d064ed3191ddac4003c192286a0fdae9e4100108ee6297cd26c3db75ac0c1b3ec001c159e06c4b090b88ece42a35b4a93e800009169191290044ba1806b001689692)))))) (pickBlockF k 78 (pickBlockF k 65 (pickBlockF k 58 (pickBlockF k 55 (pickBlockF k 53 0x729fcaa16078c58e00708014e972cb5c00b962800383d10ac1deff3380004cb16b21e2fa6a000004a292809cd823be4cc1a6b17d30006f2f598a262000d2c8143c82cbc06b619682 (pickBlockF k 54 0x109655031208717000002b800171808dc2001d0007ae33d1b1f47e6318036f46b9e4008169a19aa4c19bed620f450780e0079349b6e730a50983368a01a43a7a121ce572e1180073 0x46ac1320e0000dbe7a3db8560000017506cc45a653a9a5f8ac5452699a9d0135125c00002281d9618532d4d2a20b9bc008000139c4005e2340cf271001065d2f02c00ec5f224e27b)) (pickBlockF k 56 0x262f420fd2a8d0ca4a00340be53722804c2600394de6f082f43e6b000e5ea002199c005525b152ed16b3c4948646b41dcf10f9b4420067105b0d01189dbc16259607e617697c8e43 (pickBlockF k 57 0x16b6934fe7a329e232619b594fe38a4d9e377ab0db8617580000960d0a5380032a19b2131500184701900160037ca806c0e03b61828f2f004ea2d19bf54eaf4509c000064a888825 0x3f88eca2c0e9828000329b4632502938e13b370fc0779125084611a8038f674b855ef071ac4ccb9673f506336a9e19ccc6908560bd192cc624435b3040001f00144d61b1f45e22))) (pickBlockF k 61 (pickBlockF k 59 0x69001a4940418800006a00126b13e8c0bebf16b25ecdb0010c921f4a9d5a67f18145b0225ea7400146a39c0abd002e844630001c48e87b284000019291f6ad000848eea2c001c02e (pickBlockF k 60 0x372a508fd2fba4baf200224aed0158e85c0d002118c13580ad0056598012aee60ac1169a149a0f005160006a05421e000251fb500011159b1f4b04d04044a51ba18fc6f6816d12ea 0x30150004307bf5625e2619c00387928ccc5535ad41a2c2734c1800762f05650638845a064c85d22ae1b1657ada07b3d167c4d2fd9ca24397d540d30bf1324133aac642c368a8a2fe)) (pickBlockF k 63 (pickBlockF k 62 0x822420a7531e136fc5d95deeaf21ac002d825a21ca00532f874db46bacea00171b0525872ab1660012a756a5b0f229805d65a9d8400001058afa3a05000004d0bcf411003758a00 0xc3b548cf002d48e42240c980486d0ec168321b85880e000c4968766165f40068888ba660036800b965849f49147a7dccf81f0980093421f4422c322317e6b32bf512b254801acd7) (pickBlockF k 64 0xe8004e6360b5400c534824009b10b8502c60b32000bd7eb6000d97412010db0f184465159800d0e25587de4b634000c81d001ddb67e30161b878039d43a0319b580077770000000 0x1717d62002c12876006599960bc001d41600002dc26350c8409ac40b8c4c6af1ba1c6c1a0000100892484000bc493c000877a31860a6599c89cda329fd622f25b20c048003858a00)))) (pickBlockF k 71 (pickBlockF k 68 (pickBlockF k 66 0x6c24d56f12089184560006da000792b852b1551e544780000188e4452794c516f8dd7eb5001d460cc0029154873e858069315a15143d5106cd61b4a29936d968b6d3c6d000019600 (pickBlockF k 67 0x288a69a5aae400062c0e9f06f51bb91a155b2d56a006dacd00ff0b155fcee00248f21d65989c8a3441f000f656bfc9c8d001ed722f6d9e92eff4ca8d5a735f000e00d232d956e9 0x50885b40053100aa9047378166c76120fcf10b308007200328005b6d828880374b38006b340c90e00793d08284001389465001998a8c34b85622757131f85a722b9525a492643806)) (pickBlockF k 69 0x19cec1a323dcb8000022c186c21bb09c7e138f856f9521d4ca24100014a234d80146e06b3317817638004e3773b6498b03aaf01e1f803ac060d3498476ae18a19b4516081c0075 (pickBlockF k 70 0x63a64009a05b9470ee52091ba347113556c122bec18ee188c800cb42035380043bdc3ebb0003c0023171d59ce7450b9ca690007dc4680001c28105b195602620a8800774fad9c6a8 0x1c0fc6a044e269d69227801ec28743484e001a1f1407159b05eef4728a8ba6f4c0fc48e252a05f0a128800003e623d0805365170f60e03801585076af912c2643340088532d80aeb))) (pickBlockF k 74 (pickBlockF k 72 0x20cc2a7290994ea34274e2000011cb067041b906a91895c62d07939c00003020156000500136761e084eeda738951a2b4a09848eb2e235e81d76a8de0af003f16ab3373b44e9c (pickBlockF k 73 0x32bed40605383024b16cb94001c00128cebe00329401a45b64a0e6041a00096502143cde4bb8410274f00138166c920002b26001768f4f85d8add589a826980000d10e700115760b 0x303992c1f1f0d466a0759f038ea70041c6918004d810077a05d2ef4e12c5c007d324daa04d9f83ccc223edf6005480158007e2592c5c00135543c02afc7cc3000010eaf511c800c3)) (pickBlockF k 76 (pickBlockF k 75 0x14b2c6c215939824e22b2b1cc0d5ea1904ee63ad81c736f34c863521af08c005b0f180d820288c0357bb90224707148040054801760059b59f8b1262d8baa8261ec0000000008291 0x3a80de4f6290a80053359b0149d4e1e4388d63a3152ce2da0ce05f4f8e4381c1da106ee2001b000b7299e4ba040ca1c7615701b8d0dd3282c1ac21bbf08ebe3e3509ad5433f83494) (pickBlockF k 77 0x41ac920c52c3f83a4454000b24d352d8aa0004bb9acc5748f4005c020c000da5f3a1004164238cce57b8ac06e4578003e666182d8a6716001eee26f9f8f452000640232353842877 0x503c8f85d228b96200300fd08e528801a2002535c34dc683e98c0052ab012bb441d83cff1d0a90ecd718a0006d2e4009add7fa2c000b340012cdc1fb251a663d011a6be3b0016826))))) (pickBlockF k 91 (pickBlockF k 84 (pickBlockF k 81 (pickBlockF k 79 0x7d8589e0872118a0f4003d96685042cc502d180653a000014a000069849de890b0a018006fbe5387b601a120931788d9e004102092f4681d5e2e327930e80062b510ac7040adb88b (pickBlockF k 80 0x1ba6800dd2a9d98840730b1467d0021c6c62669fdb8be5c000cab80ea2018d1290105cfa603c400997193118fa00034006a0d05910fa00224d2d30f8c15cc74025846fd5489c2e03 0x43110002d4718cca6e64aa5b60056a141a006b2041afa4b1d09ee20000098e12ea55dc0018b6982543102cc2d91a870001f0129040000a0007272508e4a6ec0e399426c79b6d5eab)) (pickBlockF k 82 0x16ca43d6c9f1ea83369e000af7514ce0e6739c80ed1749c46200001c4aa91043019c981c26588e3000895e415c001b25a109e5b4625ca409cf651a6c8af6003b44e517c100bc92 (pickBlockF k 83 0x29a0b6ea549f9e842611e89c1626bf834b779b18bafa319d99e7d53be824850024510df778c17c4b1f00026cc530012ace002d1a64e53209ae005a8d4f00429aa9a25b5999464dd 0x390511a000039594316bba954497c0c8221227b751ebd7bb4468b44789938002299c007e2a3a0d0341fc0138110c8882a5a3f000002b630b558dc13af86a7611b6dbc571e874ea4b))) (pickBlockF k 87 (pickBlockF k 85 0x79b8c6092503941eee4e9ed4e1959b1c48597a801c0cc7aacd8c0767b0dfa000a00198fd001c84e161ba091a895f819b0cb62b8d6285230000469013a5708856b1826f8328e00036 (pickBlockF k 86 0x5c97572004e249349024135dc5e0511d4e3c3f2d576283680034b1003c8a2f8003dd7a3562184402379348b80d2a87916001a2ddcccc0019912e55939d54346aa0156565880810eb 0x2621c2e002c09d6e69000d042000018ce46c77801106e43800de650ba4888ab09800520406bf00000003c04c8005148d8870c92488f031b14e8d51221544695990d92b12c8651212)) (pickBlockF k 89 (pickBlockF k 88 0x5aedae0074000babb05288f81f39145fa000b0219a0113bc40c707c8a0de461810d386932a79acdf20b496cd4003691a332a80de42f05a89947c3f90936bc6a05dce001431552b0 0x599b000ae7f800004c5fb0514cc0aa1016663e028d2c1518ac72516b3442ac03e2596800369344ee058b002a756d89dae4c5f228fa0625000dc3c11ac9400e6b3e8cc38712252c00) (pickBlockF k 90 0x1f0042936314221b16849708c13bf0367c2c868b66f2401c003e0039488f13a2115038002e564780fb7d96bb04aa410351a000b2880011d8600679bd328e3900186f7002c878b0 0x3500068b54f0a85ab200081b4447d08400115ca38ce1810084e8002b280b6f0803254ceb0eb8ce60070aa04e003d35dd6eb6c93820c921135d0d20d328c2fc3fbd552b6059659410)))) (pickBlockF k 98 (pickBlockF k 94 (pickBlockF k 92 0x38c7e001f0680664382903cd800000b21d00ab054397ba7800d36db09281e20ac8b6de5fae51a007d3d52a1b39bacca68053c800f95d8306e8b028485800591804ca2372840000 (pickBlockF k 93 0xb20c8e00580001e0c78a91880765c0046f324000128240b30001321ac92671530f1c62442a29b40033a997c222c008f6000aabd20fb69800a8dd6a00108006b95c1828001a5b800 0x6c81450132e024caa1113c8bcd61387c5ea81f82d409350a788e874a20ce69347224003c120d59a0035168b0ec031e9ca480024d5472300541c422300000005800046b379a644c00)) (pickBlockF k 96 (pickBlockF k 95 0x3a1c20019b35bc0038a943c003db103ce08020c821c5d800002048a012a337b8f02c251ebd5be9d4f0f12cfb500d0de5c1d97cf25270b79dc680002d9ed00a23c824a2503400ff 0x53a4d24bb201547eb16f000e84e1f9951e4230800f0864b845ba680000896de000c9eed7643215c1f4c84d34d13e0f86c931a359081445940880a3226996193e01d2e00139c4d48a) (pickBlockF k 97 0x1edf21b0281014ba0029148ab09b84f0e63a989f41f7c3e44c1245bb458f53d97800d14b164781821000563e19129ce32260019e9d279c40000128e874fa25af12e32549099e62 0x33b448e33478548c1e5f9e0ea3a26a04cacb2f00014e40b8005a00088f16adf5b279a42e19800088a0036cb4cc0385cd2a60031c1eed4f08886b85a099686d79b28fead30000dceb))) (pickBlockF k 101 (pickBlockF k 99 0x6591cba142c389e20e4c284000000001fe794fb499a654881c708d64a29fa3259341f2591c045dc9c1100200007d00000e274a35085f5f951183a55001ac5c0006418597701c5c83 (pickBlockF k 100 0x2402c0c003a8013e3d1b0001a3c461c1449d580443c0900280c6f059a6d005f37b15987a0300110000028ccef02a848f000453301065780010c00001b88e5200171a4fd7d1291cdc 0x7429970323eac98e6b00358c44976b00204780335dc750c8e43ac35382c627e64a81aa4f3b10cfc005da48004a7400112125bbe136021305400df6a001627a42bbd6c6d31b6048cf)) (pickBlockF k 103 (pickBlockF k 102 0x3aac400486dbf8000025aa988bc1e800c20d3e9f546f43524dead2099e4000c5db814e00600b9f851622b456507f2d1245961801e66a7b000f045761f890c90922566cb2b12d2272 0x2c318f6ea020f5be2961a9c00c449a71a01d5e00170ea0008dca2a6f89c14365eb8d1e63000507c542c87826005a3ac647d57bb96c141ba7c0e7e17001e0b2350ede0403a0cd7a3b) (pickBlockF k 104 0x80328f61b5c0b8e8c4670a9a6656ea449220309e198ed59329566e65001782d320a9b6405c81834c3223ad5a416f878164910a88b8c04b001d8fa0ca1c0080302186400049ad3212 0x138cb18be52016)))))))) i
def stateCodes (i : Nat) : Nat := pagedUnpackF 24 6 (fun k => (pickBlockF k 52 (pickBlockF k 26 (pickBlockF k 13 (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0xb20244000000988a4f450b56454d7da19371aeb9347be34a00000029946e7e545f23ed6713e93480a57661a24417fa54c62b591a136f71d36f425b7a5ed144000000336b560aa56440f134631b8ca1257000bc550d9a7c2aec719f9260ca6d739a2936b2947ac3195c890565afe680674d7e5b434fb9d37ca1567b261a6f4802445eeb4a4d6d6700000048b36a00000000000000000042356395e26c00000093d9367b13639a645514f4638ded800000009b325d43815469da4b6a7a66000000 (pickBlockF k 2 0x9a627e4439344c99348ce36587a35d57945826d967bb21338ff13537416ca06b6b23ed6bcb116f7da95d429163698246be96787bf034cb845b43da7c62f24b7ada3712ed7e508361a83b454be2337a2d630a1563a04b6b5f15678d7b8c2b9c7ccb123765396ca6e847c0523542915ba3f925261b6dc8336f302c72ab836ecf736c00000020cc76bee94419e9445ed47e8f468c7f057d927a8c54296444d254a3e274000000530a7c777b56721a66000000bf5a3f30d1342ee237000000 0xa35a7d00000073746500000014f4564d6c6b08196697715497115646a3560cb38c344c6d385565510c7e26aa546c0a530cfa8c539d7f407c557069360000000ced6847cd6abe4563b7b97420c9456d7d66ac324490d36c9732379c62440000003e534434db54c2157c17946e00000000000067e04f38845fa223478cb561000000652c728a2b472f9b5db71c66b9bc65116359aabd655c7d71000000124d6f6871440000002c0c5f539c7e262c60c0e567790264536569000000)) (pickBlockF k 4 0x5acb486aa36b0c4a53cbbb4bad93603dfa7c78247d00000014b3627feb434fc1354d6d63427c8c21a46d1f023769634312946e23eb6e000000000000540d73cd83590000001ff680c9783f21ec651d105c000000068a647f368043fb50bbc34828596e6bda451d9b629a5e8c696243441c8c929a3f412154c6f26c0000001b69275b947c775a462e0a5bbb214f7e546f0000008644541a156f07fb760000009d047f21ae720000008abb6ab70355c5096716f34fa2ea34053b5400000028a136 (pickBlockF k 5 0xa44956069245000000679c59a3927bcc0d7ac05d7d00000009fb6bc9ad7c1a134779dd801372560000006c2d653d147000000084135d44a672c9595c36947e751c8c0672640000007fa27c381934bbe964600d70539a5688336f000000bda56fa541740000007fab4f79d15f7fab47ca735d27f46db8b35512947230a34496135a0a6b4b93db6f37414634ad7f126343000000a98b6d0211421855685d41642f51430d537ec6db6a114a662fb144257b7fcb93551f6362b36c6fb71d62c5da4f 0x93dc6314b3539c1d69257b6d62713488336b71bb4900000061747d07034700000044326c000000709b45742a6c19127c000000acdc5f583144bf5b430000004c2a375eec5b2b2c551e33640000009aa246739a346deb44ca7579bb1945194b663b2c533fda4b00000080a57e5d923dc12934111b570000008a7b4500bb4bc1835f95767340cd7e407672ca5a6ccc11542afc8ccb12330c396ecc0a5079bc640000006aa367798b7ea83b63052360a78a7b960944739b664659343d514d))) (pickBlockF k 9 (pickBlockF k 7 0x89aa45736934459b5c00000074aa6e7f2a7c0000006c214f1bb37c01b25414b363450b6631a67614b46f4bf9341d7c5f5f4563114d7e58e4778395730000004d694b745473000000b72c5f20614573094fccfd7d3309250fec640000000000001a2a33a7cb5a49935650ad67322460000000578a56988c709d9174cdd577aaca4a00bc7d092472c7b23e000000000000641350000000508260cb6b4f83757208db7274a96cb74937bb212bc1ac7c114d76a7d37e96fd8c217254000000 (pickBlockF k 8 0x6dfc7d1a2a5d89035671257242e3474f6c5400000015e57e8fcc8cb3f92577fe72a80d6bbb7144745455000000000000799571489b6cac1344aa23479351540000003cbc52517b7e0000001e59457995704f8e8c950457a2703708103483913400000056d94462bb7c31a6732c0c57cb112ba85b47b83b76953c6f00000055ab4bbb1a4577b3664c456e00c3648dc35327435c0e4c7e9bba77ba62440d1d6bcd83430f996c730c5b0000003aa044c1a164000000863c68360a47000000b57952 0x26dd63404c5aab7b44c3dc6fc2b25b193c50039a3355dc5b250c70815a3b057a54a1b47012bb6bce057048937c3dce8098d34c1b6b610000001c697c423c5f37467234823b67e25ba9f3634b79554ff27300000093b367bb225fa8096b99d135bedc6042926397cb6f01aa725aed740f0c6f8d21446b55630073546bd673a43a7c587a74b019354c296bb75d8c2c5b518d3a56257b777b837400000086da64733d7057616c00000050e16cb8fd7a9e8a3333a243595256766d6e9f6d8a52bc64)) (pickBlockF k 11 (pickBlockF k 10 0x701d7086b23bb8e461bcf353000000cb6471740a7cbff2554b0b6d1789641a2a7d0000008873453c04703fbb5b26db560d1d67196672be4e728b0b5916da545b423b261b4fc96e806db3658699646d625f14f473a8b36b174345000000b191660000005b6e80a7058c3d55631f03435852452f5343642c71512b544c2a5d32f46000000038ac7c00000067e2570c39366e3a70740d71a83b6b2d1d6359527c31f37d1fd16f3fb936c1216c209d700fe15e8121648b0b4b65125384547d54d357 0xcb1127031b5c09b572706233730c5f7f8b4f22f57f5735745114641294760000003c626400000002eb5d00000001d25558e47327f237a28d7a000000c24b47b25b5412ec586d6567d0235888ad687d4c71000000728571c9da370000004849442a1264510944261a37005a4a68a460a373602d1d6700000012946361f45fbb2127ca735f373b5726634565fa447feb4f000000ac023d7ca561367124000000c10c6536134708c36c57a56f953b4f64b26c0000007bc2440000000da16cba2581) (pickBlockF k 12 0x3fbd631e3565bf5a4b397944b75d695f3b6b5f91446bf36327f34b8edc7cacdc5bcbbc5f000000423c5322046f0ed569c55b4f9e41540000000000006f1a777ada3342925b70a45b27f26db6b23780da4494e25478f925174d720000004c947d0336804d6a66716c6e0000008edd6eca45603d257e00000040eb4b6f6a469519241a134b000000b191646c0a5f79426ccb1245a5f56f9c658c535c6a12947e00000058567a9491554045748e1c53000000c2494b7d6e8061ba7f212244 0x4be23fc40a6ec6213467747265f462470b61c72455c5834c15bd7100000000000008dc7c42d26eaa7165929b4f87995d310b4e58e47f77b235c3a2350c3c5712537c000000057824c5da3fb5025587e5700cfb8c31967aba9365261a335b4237c1b25218f34a7ad92738846f67958c642c7da9ca446b5567379a54c86a5d842680bda26362824f7b317e00000065c262cb136fceba5b0000000b425ca5315ca0dc5a7c537e595246495c7c000000048450581b458edb7e7c623714b954637682)))) (pickBlockF k 19 (pickBlockF k 16 (pickBlockF k 14 0x267454c9cb49174466000000815a375eec65000000000000635b7614f45347096d4d096471bc66bced7e15334433ed7c2121457e724426186e5cb36098f57aa77b45929356848a447cdb55764a46535c52974a4600000027f45f000000ade568953b6f69e26c306a6dc2723f398d65bb23431fbb440000006d2965aedd6287036cae8a4467023f95056b28c28c00000091bb4b4f1a462fb98634ad7300000085ab7c00000061ba778236770000004c2967957144cea934bb201f27f253 (pickBlockF k 15 0xad6680cdec73a6227ea6f36d263254687b67556e7092646d652a7b0000009dcc6f00000018f565423b4b95056772893497827c2f5123c409250fbc6b03c56f083678000000216b5456c4603eb044674955517e713f936cc1834b7f5a47bfde727e5463540d63ae04644a724f69ea66afc965bde1542b9c6cbe49765363699c1d73848570631e8c268a54703c5786cc66388353cd834b4ad976a8b3673c7b7e64bd7135725f98c455000000cc025585935534b964b5795e7f41546a0b54339e72 0x67e466ba25698d4473000000805f88000000b0045760bd703fa360b70a3371f944cec4660a71255edb7c3194623039641161575cd2560000006a79654c2b5db3fc6300000000000003c3639a9d67225123a042664c2d6a038b63b5bd6f35f35470a16ec2b57d22f356191573137357635b6c66195ca8736c42383fa19a649a297caa2453caa9767ca5603d5466a8da54a90d6a53696d000000b741642c9462bb245b0fe563000000885964060b706c0a6f73456fade265a9423e6274540bf47a)) (pickBlockF k 17 0xc1823a36447e28a371cb6936c5fd80579b7134dd8ca5db6641eb57b8b57c2dee7a766a5370a3570000001cc5600000007e546bacdb473f5c6d8b7462677254bf5b4f7ad9377ada4bcb845700000038836e000000c40c6b57b244a0dc68000000275c5b83cd7836b57e0000007bf36c30946421524d6aa35f000000554d781afc7da2957c0000002f9b6542956f27f2331d1b562a246f55315c0671646aa56b0000004e2a6c247b6d8f9a5e3fb96656e97c0000003b4352371945ca6b663e2672 (pickBlockF k 18 0x388453000000000000bb223f550454cb1163ae616462f45dc18453373a57737166670237838455cef48c0000003382530000002713509e8b47241a33488d80be996429f34393023b00000042ba54c9bd71a28d72bc757600000058e455aacc5bc3f16eac757242e353683b7c2aea7d0b567a7a657e9999626ea25c00000000000067b934c53b8c7ca5705c7144962a70cbc45543d2605aba6c373a55c2724b42946226195e000000000000cbbc570000000000006e2570b7e56592b16443634b 0xff4680000009bb47ca31b7c4e9c607fab43280468470b6279135638ec7a876a3392647bd015707f5a4f050c606d535b4da6806aa15f1fd67110b95403a67e456367b8d57cb27c7d444244a73e8069e9677840343fda4f1204542c5d6a27f1375b44551eea54a8e56527f243bac9440bba6492db441f024b8b0c55907b6582fb44617571acc934000000a5f4632c4154557e804c293b49b25cc5db47000000953c6d822c7f0000004c8c6580a67a6a534a14f479c2494570696c00000018ca7e))) (pickBlockF k 22 (pickBlockF k 20 0x5d926f95014abb20573fb94600000000000016f3471b4c6a5ff16c977b66000000000000b3917cac3b66639d6493023f44cb64bb23530cc23343123f08795442e36f1e5d6e01e95c7f5a4b3626808a2b437e4b5a00d24590e186c3c16650826199cd70ca4935a3c35da374772bb461bb203fcb126b000000b8e24baeae78862e8c3b746d3e14556dea56a2356a6c0a639a9a62000000ccfd7300000042e46388bc6807fb6e7f5a43cde67f5ccd64069263712376ce8a3bbb2157423b5b44316e (pickBlockF k 21 0x802d6f3c825b27f25f0000006c615d691254000000345260b99368000000ac1e7b66d46c6edd6c000000bb234f55c57042393f34823f845a356e1237bf734467e462000000800244c2734f000000cc0354afcd661b6a37407b4f0000005ac94471f24f2dd14f20ce7a22e4783f937c8ed6803fda430000001a2a3b9dcc636e347d7433441b693bc9f96c974370bc715531967e029d60817264933174000000bb212354f027264b5436b125000000a40d680000008ac4708e757493b96c000000 0x84136b00000000000001ab7cb9cc5b8d4a7c10fd6a385166425b5000000087a237277a357989344fb34f000000190c61bc5b61b2735426db660000009d336fb25c54583044114d7a20cc726174710000007e556b2d1d6b62f247b6b23b00000019e3547e8c6382ec5867e56772cd7222513b5d245b65c26067e45a10b347922b65a1567fc9da3b0000008a257c70623f00000071f24316f34b06936384345dc2724f4a636867aa6400000000000055ab4300000019147c0000001a146f000000)) (pickBlockF k 24 (pickBlockF k 23 0x91fb7c00000069ea6421aa4600000045c672517b6c6e2d701c9b56a1cd71261c630be6767feb4b000000c74c72b2d13b65f47a1d9b6a51ec7d6fe13495e67a593f8002db5d000000a35c5a65a3600000001b9578838a46c1836b4f634721a46f423c5b2f52431b6a3b38823e9f836b3e5b680000000000000000006b5125a8e97c6bd36d2023446c147c6d8257730d630c4a5f6c0a5b000000ca7363d0297c4291270e6258c48a6c92fd6b92c17cbfb345cb6b4389f1442f51376d1a444ba925 0x66ea4499c124846934ab8135cf4b542e0a5f7d0a4a8b0b556bd36f21a463a47a460000004c2a6fa99b7cab0154798834b75d818641554c2b6bb8445500000026186c0000008b4b44cb647da9eb7c4b9155836b74a2d16424eb7c000000842a6c5b42559e8b4f9732331b696dad32561e335629214f04347d000000a156739d034a18cd6e369345bb713457c954502a4aaaa1527b0b5d94cc5431d2657d6c8c000000c525704e2924000000388343b43b551d03440000000a4d733ad134) (pickBlockF k 25 0xc396648637cc18567017c5b57a46e42945a766b6f52cc54000000000000bb24571c0a54766a3386cb67766a3716a134870672530946bf1c7c000000bb235761057072c97eb3fa4642a255000000aa245ba2aa44539d6f50aa6bbca25dd01c540000002c0c53b86b7c291c8c0000004ff27787c34e31b45e68436c091d68ae5568a99a7c675233a38c5471257a000000ca2a3500000053ac5070694666cb543b814f157c70000000cbe96c7b3673ca75733d556727f14f46648ca5f14ecea986 0x98f5722c5e775cc38073395d1439450000000d2e7f71c36c8c9e80b7e4654a4a5ab83b7eb12c6c6aa1539dcb4723eb66b61934b3cc7036b576c5e23d87a25d0000001e524497b154249144b3b367afc24d63116400000031f47daaa253bb2233972e7297117e7bd266c18347b70a3b40a348a55a3b34834b7139440ab38c38c26d0000001912568839443b726c5121353c7e7393db4f0f746e8d447d2a6b540000004c2a6bb8e24728595672047e646a6cc9cc66407146167b6b0000001a1353))))) (pickBlockF k 39 (pickBlockF k 32 (pickBlockF k 29 (pickBlockF k 27 0x4a6c9d2c5226dd6b78eb48000000319469243a4588fc6f72035434024400000000000000000022ce7226c246000000c2723b892568ac39340b846f07fe796d6257aa426c4e3937adca469d2c782991452143600d635400000040c1340000000000007a936c8e5c6a31b26d333c7cccfd63bced765f3b67a2367774557e30247cc1835b517e79000000a6eb4786cb6f42e166bff3558014700000000000001d6164b2f15f208b4400000069da43b0045faba678257b617e5453be726d67cb68 (pickBlockF k 28 0x838e730000005ed1544ff26db68246be4b6186cb63162459666e80b371350a996474ab63b57b65539d73764c5b6e54704e28248d42466552566cf34f2e7a5d7d4c7db71d7a7629354c292bbb245f995b5461757da8394420ce720000000000001e5c668942662f5233136b561379543a3364085b437052703d546246a135cb123b000000929a4fa06a3f26d95b3f7a6563ed7887067ac272335cc48c0c39565dde7f78ab44bd8844b36b4fa4e1367c9d6843235cb9cc57cde134b0026e72b934 0x389361a14638abd7e1ec45a1ad2352fc45dbda257200b54b70a3700000027f4530000004e696462823324fc7d54d136093b44285c5b99737d4ec8348e2e8c2c2c5463ab6c3e236c000000000000838e76a90c66558b5f0000009774554f634b873a6406b47d00000042925f12947a284a4c86cb4503c1364b91574d145b52aa3560bb5d14b35b528c704e89641d325c1913448591540afa444c295d000000070343285c6f6a9d70a31b56068d65450934261135b72c5b93db43388463b27c55)) (pickBlockF k 30 0x2252379d04779fd3708d42560000009e2164c0f374000000766b6bcdd356c3c16e42d6794ff24d0000009774736d7d62674a546b5256766a6b46a34d76c97e0000008c5a3303c156ab8034c3c156000000388360c3c462b99b60838a6c000000706237b33b4b2e946f7ddb6c68cc55c53b54aa2343cfbc54000000aff354427b8c4f71440c3c534dbc8c13213432ed6332a5727674544ff672865580772274000000a1936514f47ec27347000000c2b27d38c45541f27c88a15434824b3f9134 (pickBlockF k 31 0x1cdd619e8a3b0000000000004f7244386a33b75d80afc277cbbb5fbd7d80712135766d6b3efa4c20046c2494664a0a6483157a99d57e3279441a3a8cb4c265cd9345bb2237000000465364ad225428b944a6eb4bcb113380e94da43a469f9c5b089c60184c70cd3a44cec24475935671345542e56f5e44621d746b5bee8000000000000092eb56792468285c5741495c26d96f4d69438e0b6c9c1d68ac157e000000acdc5331635e10237d000000c881344ff27b46a137000000703d675b0470 0x15ea5400000000000042956b00000099f934cb12673c7934000000bb213b95045b0000004d423550aa673203430000000000006c0d6f4d6c572bad670ffc7c4c2a63999a6e4b9467841363792a3f2d1570934c70a3236c84fa430000003691444bac6392d945699b60b9c460377c7224047c62267acc2e7a04bd7c225137b00453000000730c6b67e46e730b62000000c3aa5c78437c7c623b929b4300000014b56fa04572cbbb530000007e8d7c81b14b0000004c2a3f5ad35426d12557148c))) (pickBlockF k 35 (pickBlockF k 33 0xa5016400000027f12fa3f47073456732ee7777fa350000003ae26c826454a9435939f9440000008b5d706c204fb90b4b7e526e8ad364406d68000000000000300a8c3ad45470a3478d447f42356712de7acb1c61c3f67211e28c184b5a21525b07c453991b4fa8b36354a560826354a2234b3ea1451a135f86cb6b4ad966c5e35a57ac6f14b45353db48000000320d7314b563261a5f4c29237feb471abc6c7f8b43a06a6b42926fa78a7f05226c1e51440daa56988a4dc51a54049561441564 (pickBlockF k 34 0x931b4565f26684346d990b54a49834135d652e30346874665b424f876a3741e83731b16dc0347188c56892f97e000000a44d6b2ca97638836303c35fc61954275c65bf2c548dc35f87a23b31626d4b0e7a392c50962255a36d653ebc7000000029836617bb7c552b565a646abb215b31646d4bac5709b15c9e8a4bb6846d757924c6bd6b67e56b766b5dbb203758827cc92b60a156773c8235929b4bd01a34535b665e134500000061f453330b4442e36305047c5fb37c22903700000027f347 0x7adb43bc72540000008b0c6dc6bb4e000000285d6f6d535fca7353578a469e8a374e647c01f580c86a4988fc63465e7f3d545a6549460f695ccdd57bb002561d8c6f5f156b261b5338e6714ffa54000000a84b4791796618f46599eb544d6963386a3f08594698223400000045b4706db469208d63465e737b093b7ef25400bb5523d97e1a1357137254cd326fafcd6818fd65a3747bcb6b65168b7e0000006ddb61762b7c0b56728e5453aa235303c3577f4a6c7269446f767702cc6fcde356)) (pickBlockF k 37 (pickBlockF k 36 0x26da6baccb7ec55b430dda6dcad564789a6c8dc35742926bb5215cb369466d626742356b26ee8050aa5f00000059f48cbda25b6b0b7c3f567a8c6d8c347a6d496b653b8a44b244657b4c6682916cac6d80414d63a2eb6c49d46a9bb245423c570000000000004d6c6f28a47c894165cdc47094967e413b7c00000013827056bd80591458423b539504677f7b7c9bba350000000000008c6a8c65125db9cc531a1343418343ac5d70000000bb245300000032ed6b0a7576cdf3452f513f321935 0x33727cb541544a59540000008ddc66a3f47192f956c3dc6b000000cba23568ac55000000b5ca46c62b5526da6f40eb470000000000005d6274bff26d10327c1a2b5db57b536eda45000000792b4fb9d572407c7d2f735c7b4b67522d71a8fc70c2147d8ab14434ad7b00000054d96647c92500000012192594816600000035702712bb6355ca6c9aa465b3fc67b75a5e517b6e77fe7a262c709c7245870676261c6d0000007cdb4f8a2b4b5363650000008b0b47000000cb856f8d1a446c0a35) (pickBlockF k 38 0x40a04492fc5ab8e34712947327f1476282431db1640f624b41495e2a116484156abb225b22f134273a52bb235f000000000000429563955b4584de815cfc7d2d267abda23d99c25c2e656038c259000000510c66ceaa3400000020cb7e766a5f00000000000079ea480000007684703d514318cc7286fd6a15bd70b9bc7d6f1b6c83f244197d74cda345b83b54000000374b701213788453706e6e8051b47daa235f730b5a2eb3640000004f1162554d6826d92b680e7a86c944455154ae1d7e 0xb70b45bcee72277935c01b6c13c454767234a80967109c6dc722590d2e771f2c50c43a65b5cc771a14575954572a6b64319672986d6865156ebb202f000000aa1b568441540000004c2b630000000e738c22f2347b09373f0a6f42e136320b7e6c0b66c48b6c61f465737164c3f16c6d625b0000003641444bab6e5a647295a344bddb56cfa47ca4e34319137e5b424b6cbb6c0000000000000000001c3b5cb03d7c9a2c7d436954881c659820345f156fbb2047c8b37c8edc7e876a3b20d565)))) (pickBlockF k 45 (pickBlockF k 42 (pickBlockF k 40 0xa44d63429157683934c46d688deb8c69da4f67e46a314b6aa2a94528596609a2490000007201356aa35d8d446f5ccc55219247b36c63acdb4314b36600000000000064bd7ec18a54447c7c929a4b0000000000001a3d806c0a5795045f4d6a466bd9458edb7c5eeb5ab83c541ad03496796470a353737a588a4254618a449589649c9d802152577349545d757e641560cfdb4b0000003aa47eb8e23395eb6cba258084db6eb34937179244300e80203a433252464f167bba7b64c18467 (pickBlockF k 41 0x92fc6a322b6054e964782125275c5f2204570000001da370c2145591196427f1273ba36c0a757e57a1350000000000002d1d6f6aa3636e994485416c0495607bd25e70a35b07c457735b7c2b3b44b47a7c30223fb7ad7a0000006f767b26d923429b6200000087e35da94b54081b65729464373b5b3fbb5f660c7275c25465a36226d9352b1d7066fa7cb42946ca2567530a340edc5553656500000067025d14f47248ab5434247e6a7a64be1d6c000000ba1c70468c6000fe708bdb48000000 0x716c6601aa7e1ec46240747f21f13426d927ca693402fc72c2694546f264327c7e12e955000000261a3bcdee73b7e46911327c0000000d5366730c574b915b14b03f3d0c660a6b4726c5700ab58c14b467454b56000000b2f2520000001b69237172546f0b561f2c6005896408cd70a3095c7141342e0a53c71c559f1c7339c480c5db4b17f9540000003bc36cc0814544b6708b924600000041f57d9319442d01457f2c7100000014f471948565a3c568766a67000000404c6a13cb6d114a5c)) (pickBlockF k 43 0xba258c0000008a4155450d63cd84557ad92b0ae578617457b7025504c466414d6a35734405d572703c6b1bb03421a16c38c46d822c779a2c718b9c576db3698d657c0a4b6e20cc7eb7057c00000051535600bb714e246007c45f767b60c74165109b4380a26d5333708bfd7e931c6603c36f7ad93ba3fd7d80995ccbc47d530c71c9426d339976ccfd6f2ee3457fc5680043661e5a4538ec720000002c0c5ba55b4538e36e000000ad446838246669634b84136f7e88244e393f000000261b47 (pickBlockF k 44 0x663a5450aa5721a26cb46a5c23bb55539a7cb2f153a36b5f1be96cad74669a6473953b6dbb235b8d427e67e25f4d696f6962376d825bb37c7464bd791d636500000079d15366a46f00000071346556b37d000000000000bece8c59545b1a6e8012634f397c6600000054d5656d7d639dcb4f23dc555a2934a90c7645c48e111c673b804f3f423409fb671b6961c4227c2ecd8003395c63f68000000086e1646a547d03897eb9cc7d9cc12487c14eb4c3659af1540000005f15636226724e637c 0x39d460cfdb4751b45ba4d354c7c34463f38ca49a35703d6b7b367f190d6580957034d560000000000000aaba56b2967231967369e124bf35785bcc6d98846454fe76261a536b5246c01027339c7323bb6d0000001fd67997323f0692373572576c0b6e5f826c23227c00000073095f59545f4fb34b6141345cf174000000b19565b3f26ca4b25ca83c66000000069c54764c6562b47d91fc7c50796cae1a549e3462766b5fc6bc53cf44547bf37ca5f4536018374bf25da6e84f539d631a6354))) (pickBlockF k 48 (pickBlockF k 46 0x4536830297d8cb560a35a57114a5e4ad97ecf32644b925786457e410a5c000000772a64285946085164679344427d8c68ab5484f24f670233c2b25724796c8e1c658bb93438a472bb215f6e6b8c0000008d39572ef47c480d679a294612946102fd76825b5d2f523b1e5682000000825570b3b363ae1463000000263455000000464a4315e155a6e362135a56107e80bea26d694b6414b36b9af15673094b86345577636c98f25ca9095d847360703c679dcb6343426ca4e34bc83d6f99c97d (pickBlockF k 47 0x26c27c24527435db5c08db6200000042e3438abd72b25a5599f3451f03473b4a6f13b35d576c6ccbbc5393d9460000007c547e9ce95cb36b47c94261339c7f00000086b2377bd25c68747e111c6b000000000000c5da370000000925726f5a47706b6dc212555ed37f005c63996470862d8c196673a85b6f53de77530b7c53dc6673e57a109b6d925e7a696347b52b64955c7c261b63285c63a9f36b00000095a24450d23547f964a44d67593c7c702568a35a5bc23c70c7497e6a1a6c54d353 0xca235a000000aa245725bb5416047777b3564e05707cd4800fe15c68c565b8e23f0000007b136f8069371a134f9dcb4bb4c2330000001e2b64127134000000bc19457592342c89553c916c14b3564233666d2c64000000b90b434d696b26135600000020926534905c73096f5d715eceba6526d9537a92350000009821344049651c53447af95c010c54cf9a6c8a3b7a15f144af7d6c41834f90f145929a4300000000000000000014b34a033344bd1b5561f4571faa6c3673447ada4f000000)) (pickBlockF k 50 (pickBlockF k 49 0x1f0243cb2d7c7ad923114d7b414d6bc8336385b47001324b29214d26d95f4d926c412a44c40c6300000045c680cdec63616e708f5368261a638e5457388361215565b7e5694b3a56109b4b000000ab513400000079247870b944080b456aa56e7c5376819954258c6c0fbc671bb38c0e49450000000000002983564c2a6722512b000000000000000000b6ca4469da47218244461e808643545bc3648b7d72aea25451d96c19157f62ba7d21ac6d00000087d26c000000470b607ada43a3f456 0x3739553b814703ca576e2a7d9df3605e7464000000000000000000ae8a8c00da6433825b2ddc54bdd95b61a576514a6c5f8934000000540a5f03545bcae2542c7a6650aa5ba94455000000bf057cb0103778457c336365407b4bc3f67ec0c16445d16470623b03c166000000b53b4354d96434ab564bad630000006c0d67b00567b6826c035565a3a45a30fb442f523f42e26e2f52379dcb4359394451a2640cfc8c3f90346b52666f645a386b6b8c745f21a16e4f136ec7246d000000000000) (pickBlockF k 51 0x20916542e45314b343923164540d725ceb48c5db4f0000009f9c572cfa4614ac8e5501344d14576a334bb782542dd14395767f23ac7097747facdb4bb34c665d715c929a3b980b542049541f436600fb6ccb1137341a44beec7ebb23470000004b92551e25603d217e20026caaa25d0000003b045895d17c846b6c953b4741f4572c7c7e000000c2825c3d2373111b4f4a9d680000000f62479e8a43065e7815eb44b3c36c000000530c7d257e7ac9da3f539a7e0000004fee704b0b45121e7a 0x3e267a26eb80a97366bb213787036e499364ae146f00a27c8c5b63c5eb6442d16d000000988a7d30223370624594bb5622045b339c6db7ad72546466000000b36956330d636d656b04b5684f9362057c761c0a5613547c42946ac7e36c93d9660dad670000004d6c63bdd25a2f524f8a2b4f8706732b126c255d702c0134173b4b19137cc7225593024d43fb7a0be3720000000000001cfa45111c55674e76190c563b2837744964903e7290c16461c47c000000a5db5611615bccfb56)))))) (pickBlockF k 78 (pickBlockF k 65 (pickBlockF k 58 (pickBlockF k 55 (pickBlockF k 53 0xb9d35655927058996c6b556fc2724303c16e1f034f000000cd93490000006519648e82741cfe8018f45700000024ea7cbff259000000069367b081441a116e3fb9563ddb445dde7351b370000000a2327e5b726ccc9d70ab9b4530223bc9b37e114135000000000000ad714412947b38803f550b6ccb12637ada3f626e70373b557e5563822a469d047b2306720000001f32344d6a560c3c5b115256929b47000000b2f56132e28cceba571fd1635cfd704da28c34567858158c208a7cbce955 (pickBlockF k 54 0xcf9a7cce83607e8a7cc1856f6e123f65156b42e457000000000000838a6e0000002c5b72a0457a777c5aa7d3760000000fb4540000001d794695045322046765115dbb223baf6d807f037c5e456fa45c6819667e4b296c669345000000cebd65cd83516504678411365c417c983b6002fd7ec1ca5436b27e55dc5703117cc18457000000bb224787a36593e27d601937610560330d6f2f512b934b704f136c13937e730967187a442a8b5468615c4baa6603413443c345a43c570000002c6e80 0x814e8cccfa7e540360929a3300000021a26e735468be40370a0d6776245537395b00000000000028a17cab935427f36d42e14631a344c6dd7abc6b6c42914dc46d6077e1449f8b70cdae7a70a45f540d717b4b6f0d2c7e26da530000000000005fa5685a146882dd705a615637a934029d70a5ab5483846d21247687a23f000000b7335600000095e67233997e000000689146174a7e1ec3661a0a7c6c204700000046e256bcf35fa90d62a93b54000000111b6b64bd701f02339e8a4fbb213f)) (pickBlockF k 56 0x7dba3f257d7e4a546b31094e085b4b45d465ad05705b435500000086568ca7cb7062f24f1a0c53cb824a03ca3523eb560000008e2164c1834f69e965929a373a45700e8246404d6b00000069c45c3d2c5c0000002deb6026d957000000c55b4b61f45bc2b37c31946eceba35ca502738c45984cc6f7363548dc35b725b684ec93494e35410c9559dcc6b01ad6e000000ae3464017a6400536c1a2a3f64157a05ca44a1cb5622512749197d208925730d674c2b67b33b47175565b90a6ccb917e (pickBlockF k 57 0x7b4b6b1a14533fb96eb71c76aed25664bd7340716c44b46dac326614b45b532d7008296c8383552efb4b55dc6528c68058da541a06801915630a7344648c64000000000000386a3772cb7322046b00bb7d0000003d5453cb957e51ea70470c5eb1c3540000004baa46168b768bf954000000665d7cafc26d1e50445d757207867abc767ebb2153953c5310f925174144a84b4b840934929a474c29637ad94f58e57e1d746740845538025473093d000000000000733b7d517c76cd1d6f0bee72 0x5cd25413993fafc27b67e45b4be23b07c45b0b9470000000136c6c703c53579472214c653fbb638abb52a3927369836c9f9c5f0c3d6f56934b60e4726c0a6759157ebb757342924d27f24753b16484de8009a24512527c3b5344bb202773094361ba7b8bbd6b82326699b1647bee802c6b6c4291534d6d6f93db6359c17431967bbe8a7c740a46b3b36f4d695b4f137632b465535c62038b5dc79c60005c6f62834b00000098836400000095dc7c16c964a4e34f14b34bc18463b57b5d))) (pickBlockF k 61 (pickBlockF k 59 0xad6b51000000838e7a1613541a1563770c6c0000000000003b8143000000b17274aa234b1f024f2bb460b36b63055c6d491c7c695a63c79a6dc109650000000693451624556ab36d6a545b1a2d70cfe245aaca5a50836da43c5b591b7cab2954b78a351d6a48000000953a5e99996e22523bcde96e6d324f0000004e4e80c2723770a457000000a2ac664a1a57c5e25b69e96b2eaa6c0000000000005e3d7041eb5fcb112374ab6d000000a1fa709aa469c03c651d61660000001ff244b8e23b (pickBlockF k 60 0x2e0b44766b53a335657f584f7b3572622b6d3c8356cf92640000005c7b56bb234b8cb571637680ab1164caac72549e8c00000055aa3f983b6281b143cd3a661b6a61ac1b63472944c72155000000cacb8c59547da2367f33915c80537023bb594f056f36636fc9783790816498f02400000001a97d42912b69158cbe497e00000065f8443f726c44a16c0000000a4164a7c567ab83667cdb43bb21471881655b6b6c84db6c7ad92f8905690961640d494427f343730d6b1d02448a936c260e72 0x18ca7ca1597d0000009f9c5302f94d14ab8e1fd26ca5f34ea3a25bceaf82000000ae9837517e783803544fb34703c353cb146e328164975370683c7c679254cedb709e8b4b000000848c6692d37c9b9568c1816671237e41458ca85b638e6354a78a73429253a8826c18f45ba41a442ce36408a164a90d7a0d5134a06a339a6d7021ac61b504587bd5663c7b66c6ca6c640b5495f17c67693526f46458294d42d16f4add6a34c28c261b430491524c2d6226da6327f24b07034fbe937441d67a)) (pickBlockF k 63 (pickBlockF k 62 0x1b6b6d1f034b4fb34364b95f2f512779b96467e26ba44c5a4e393307f9352b1d7157a563a7c56f863355297b56b3c23483ba7d894264b93c680000006fd96c628347c24b4bbb224f83815541834b429123000000805b7c165d684baa563d54630f74666d3b5594fc7d000000b7e457bb205f47147045634dc74d7397fa4c6c21476c1b442c9460c77b54766b6300000000000083f4764c9c5412bb6706923f6f5a4b000000000000c74366bfeb8c946b7d44316c000000539455c5096b000000 0x50cd7e70146895ba54ac1576000000687b6b1f13682db34596057db3696ec70144aaa15e6a796b58135436937f7baa55302c7e341b448c5a3f61745b0000003fcd6319616e31b2631f3b7ccea134522b5d000000ab2956508c704e657141dd8000000006946e00000020f264c50965cb116b652a777d8b5cb71d6a1b6a6d7f496c1fd26e203a474be37d0000003bfe8067e4565b423f26d4553e945b93d96eac1e736aa3531a438c2afa448afd74837b70767134922964000000175b8c706b43) (pickBlockF k 64 0xb3fc6b00000067523b4d6a6e88336795bb540000008c7457687b6f1ddd7000000095396d802d677b356a4bac6fca757211c9447c7d6500000071e5701c225d540d70000000651566247e72c92c6d4be2371b692f7e8a6cc0847cb66a5ecb6946953b53000000999e7377b36e2063458c5b6fc7156814f57fce0b54000000275d6533ac640000001d1e77bc3934261a43a8b357480d6f3e9453a7d36c0971544a7247bb212f4a7027c3dd62935a3500000089d34441e37c000000000000000000 0xc9cb48512d8c3f41340000003a026a991b438a0a460000007c623f5ed3736c9a543869620000001a145f71bb480000000000000e7680bc367e14b346b19e802aec70841367407b43651562721a6a4f636cb57b5fab537e8c5a378cb5702884680000000000001ffe80806837a60b64bc5c6100000044a26c6f5a4f2a026400000033336c65115f935355b70a4595547e02d9360132479a4c6c302c7031b36d257b73784235cb014f836b6453357da3927f730b4a0000002cf470994945000000)))) (pickBlockF k 71 (pickBlockF k 68 (pickBlockF k 66 0x1cdd607fe57026da5b190c6927f35fa80d67175e80121a7e000000277d67cf435400000085b4713c916e1a135b766a3b111857aa0d670ed252111b4300000000000066a9350aa46441f47d1dfc7c0799544ff9542456788e8678257b55b6b23f000000a045626b296485b571000000792a475bcc55c0496cc27b6093034d203a4b2ab16c728b56b7167823db55c40a46ba9e71b2916d49a46026dd67bdd957cfd847a3c36564b68006d356b4d0244d69474d6957000000000000883c76000000 (pickBlockF k 67 0x6a8a4c3f7b64557a8cb0b670b863450000000bd36ccee36d1f2c7ab8e2379e8a3fba316c9aa94442e45f14ac82721c6a9302370caa56000000407d7c9052581f19340cfb44414d668384596282478d914400000018cc7e6c735022046321ae7a4bf570bcd954539d7d93616cca73730000003209340a4d7e76cd6a1a6454402c6a00000066cc546d7a3eb0046bc9aa55c4325c103344c27343cda4647adb4b14b5670daa663c967200000038c255268c66618986246a5d42916bc74c5a 0x6a535a8fca4408dc7e00000087a26559096cb6b23374d36dac3c54759134306c6075e1547ad947173b47a6fd71b0cb60792b4b65f46a00000010996c000000591576000000b9d57e83f47e838e7e31a67a9ed96c6a7146b3e25400000021e34a766a3f14f04f47f03400000044367e057c7e3e945f26d96b0000002152651ea9449f3254000000a44d6f2fd344ac6e8c5b1c7067035dcb126f413c7c92296631a672407b4704c25123ed6347ba6fc185637e8c6fac3466791364b09135a84254)) (pickBlockF k 69 0x9f8b7255dc538d1b4482325c4602357c6233000000000000b0937e75a9343164632c6b8ca4b2664d436c0a4d6356e2447c7b56ad49546a8a4e0a156f13b568268a44557144c40c6f000000999a6c7e5567522b7d0000007c5b58232c64111b5bccfb7c420d7003514f11615500000095ca45a9434b60bb7d5ba56f1d7a346c2b56706c6da31c7c989344b4b570c50c6a792a37069267536e72c65470465b7e3d635da05c700b84530fe5737e525652c350af698c330a6e000000a0456a (pickBlockF k 70 0x7bb64285c5f00000094d45dc3616414b463069b6cc3dc6723cd6d1a136340835882636cbe1b45111b55c5da4b46658c3aa14414f45a712034c0546cb0b46d9e9b65000000c22362ce0b569af254c53b640000004241442d04660bbb64111957000000433c5f0000003f5672792a43ccd9547b4b6311a354cd1d67730947109b4f9623540000000fe56b45636b33d4740000004b0e72b78d7010ca5461da341a2b7dca6d7f646a7c6b556b0bf25600000011195510ce76c0193566eb442f512f 0x55dc5f145568cb1466988a43a6fd707e545b1c594f87d344b3f82400000057124431a67e40c9544f734576cd7200000044593434ad773f5a6c4e0b7d864676324b5d5c7d7d974d65261a4b42d6716e1a7c63768887c45326d92f4a2c7e4feb6c0a196c1f023f91635180014542e46f000000000000ac12546ac16c2dbc54320347c391342f534f540a53a76244814d8cbf5a37000000423a3e9f1c776b526e1a1156446c64a0a572465c5414f573000000b0935691bb4331e9446aa562163474))) (pickBlockF k 74 (pickBlockF k 72 0x7c0b7c3d546b9d734371f247cb1345379b5441f45b67928c68dc5a65fb4500000000000055ce80988c7187c45b02816402db73324b7d250d7dbee15ca9413fcb846f16037214f56f3bc235000000000000cad355363a4a12bb6f0000007e816c000000242b5c766d6a59557d330d6755cb6e4d936c0d9368b175743cd3651399334d6c531afc5519616cbddc54b5cc7fc9ea353f4a7d58e47b505d71330a56730b6ab0326c000000cf9824a80965955b6f436d7ec1836f5d01546f1a7f (pickBlockF k 73 0xa3fa7c953b43bb846845d1667cdc55b2d133a4c15474517e6c0b56b9a3440000003fda47000000a30a5cbfc36447d26c000000b36b6f2ed5688ea244b0334454b1444a1a5f2c8c559c3460aeae70000000168b546a545783937e1786725b4a5673046a090c68bcee7a44326ecdec6f0000001442657a6576d01b7ec9b134000000c6db66ab8c680000007f297013a570a8b36fc1846f99d576a78a7703546902db7f2cbd6b826b7c0000004c2a3b257d76615c70000000afc967a6126c838359 0xffb7d9a2b7081517c912680386b67bb2143728b7e97cb6313735ba36b579f1a5498fc7d57947a814c8cca0244321b6cb1ab447f58476f6a6cce4245bacc6673e57203c5637f2a4645c38c38a47a74547f000000bc9a7d42e45b386a6b7b4b4570a1567309636012467fab4b53716c4bac53257b7b0000009dcc67000000bd8c7e00000095746670a014c1836369747c000000250a5b6d626b464a4fc18357c24b4555ce816f33460000000000003c967e3fbd6fb9157032436300000096e95c)) (pickBlockF k 76 (pickBlockF k 75 0x3162632e336c54d3659e8b434c2a33261c53a8b5674b946bc82a44ce09578f146440ad64114d7318c97dc241745f947e9ab164736a3442e34fae1d760d2b6a261a4f730c6350ad6baa235bbb2257779144000000114d720dda61557b8c052e7a4d692519147e2f6b6c6043744d6c5f2e995c330a660a0d6b9cf16407fe7137da34000000535d670000003d556b0000003fbb6f07fe70c9da336172569f7345535c72683f808d4572c8036482ba450000000000000000000000007b0b66acdb5b 0x157d7d1f59453b9474c58956be816ccc41650000008d427c6db46539fa4440746db5356a8c9a8ece4c74ac8b47a184707e5467111b4b42e35f423356463a4504c56291f9357ada3b454a350eea54b36966ac1b6204645472ec6073095374ab6f000000302237000000c61c55b0e26c55e9545fbb7c9551450be37e38457062fa54792a4bcbbc5b850944a941332f9d684d996c16a37e95ba6c081964ccfa72190c5a7c567aaef4589db9333b726e4e3c562cf125277d6b01626f61f146aa234f) (pickBlockF k 77 0x2f513b971472953c63b3b36b86226c65e24fcb123f167b6747ba63000000a19e7ecbaa5c95046b7e54571f023b0000008bed6d1a9b7c386a67039a4506b34606936b00000027f34f04c56a04c57a000000451b7028a37dca7571a3746d9bba6d61a47eb27a5567e2531f6a6c69634f4e627c388369017c5342e56300000031997c2fc47dafcd695f1366792a331b6937cde673000000854d7041834737a57097da6caa025431646f000000aacc576d7b519c92443fbb530cc23f1fd36e8bbd63 0xc3435d0d956563f36c78436c9d06721f024772cb7f0000006909644c293f316453aaa5613b724600000032ee7b0000000179647adc559d046d10fa7e8b746aa6227c1a9b6c00000072c2640d6d8c7adb4783957fac715c9e9b5d31a26c60ea7097a580ce8837c3f6735db568d0193469128c0000005a7567946c70cbbb470edd7e1d7c53373a5b67e24d000000484356b0937c000000407b7d03cb56cb112f208d6f751a44463d66a95d806d1c76aa0d6b1b692b90ac7a00000012ba62c8c17d))))) (pickBlockF k 91 (pickBlockF k 84 (pickBlockF k 81 (pickBlockF k 79 0x29f47db984722f6a3537a5711a2a37899c60994c7cc1825a000000292470948164cb6b478ff36672f354a98b7f853d6c277b568daa64324d700000000000001352456adc68000000b2f568a63134b5ca6cb71c7e299466a315718d1164000000730957a85b4b98237ea4e347404d67aed344aef58c3d7b6481aa3354f25786bc700000002ba02763758e339c615c7a3507034b2479364b945b375b74595453bb9470949576000000302d6eb4a344652a557d347c4a5463ca737db5b564102570 (pickBlockF k 80 0xc50c69a9917c00000043c96c70715c838e7b17b935291e8c302c7128f14503cb7c237570000000b00125be4936b9d2356aa15dbb1a473fd17d04c267afc96b00000065d2451ad36e32034f32ea5242d6732ee23b0a4d714d695f32526c8c3c58a662447dba3b0000001c74600aac7bcc1455558b535a756b0000008dda44000000aaa569381c547ada4784f2471a1166000000c700444c8a46c9197418aa5ccdf6800a4d7248927caa245faccb66c5e2572d056e1c0c5bcd935d3a1246161574 0x9a035f24e9250000006282379816703ce15c0acc55953b63baca444df945a04b67000000b57d61be4b6d31b26f00000074ea375b1470c8127cc86a454b0b61cb1367c1834383683400000000000019157d892c7d766b675619544e2a7c00000003f24fbe59467bd56a75448cb3483767e26fbfd564148c642c93623b814b000000a3f45a45c48c410244c7526c0000006bec6500000016f343cb1145ab0d68816d6714fd637b494567e243879d6872fa44738a4414ae82ba435db2736cb7ab72)) (pickBlockF k 82 0x27f23b67e2673c926c9a647f1ff34431445069623b766a6f54f25f00000074aa6c42916f1c8356cb113fab8462acdc57616a6c4c29277ad933050c70429167bf5b4b000000000000bc784e55d946b43c55b2947226da67539c72569347429267c8dc70c74364687b6300000034526c397c7e47f23471ec5a0000001c745a4bac5bc703458c5a63953b5f67e45303eb4407fc7e1294602cbd679a335815846478447c42095d000000208d7d42912fca6b5614b36e38846d161374b88c5f (pickBlockF k 83 0xcb25686ddb6d5ddc547e9b8c1f5d7670a34b060a7010cb54ba336c463b4554dd659295630a6b43a55a3310cd7e3b8047603a542781569bd174701b7c69624f2f514f12967353e97497157fa94343c51c557a6c7c00000090737cc6324d066d71730673143c7c622b617e7c687ad94300000022f5736aa56a92fd6300000067e2635dd9340000005b43432d1571a554581ad36697323b31d568000000b3b26270f56f69624773096b9715734d696770cc5864bd728c9e824add62999e7b4be27d 0x976c6a5fb571a2947d00000000000017d36c26da5761724626da35bf5a4742a458762c7c735d7d822a6cc40a6642915fa78d7ec1845b865a54766d6278fd72bd928c1c6164128c5b12035451b4573d546a0000000aac5592d8440000004c937cb9cc5f2efb47240244ca757051793521f96445c68261f565721c7a6d7d6ba5d93427ea5b6f94700000000000000b5460603b5474d361319461c79345578c5b3792448ce5659c648c62823f71356454d35b2e3462c40c6750aa533f046642356f))) (pickBlockF k 87 (pickBlockF k 85 0xdad6b8ad135c40a5627f353c19c60c2734ba294559f1c7b628343792a4f42d67002337ab4c25d4d6c6755dd654c2933b7ab7a000000c6dd7206936f99135845c38e6d5353960571175344cdd57343604700000031a67b0000005333713d504f00000006b34a5f345d9dcb674b925b29836e39327c792a3b581254866934c1824a83e47d3fe955a6eb4fa3a26571fc7ea84455000000a392551c0c57906d8c261a6dcc4264b6557006926b26d96327336c1fba8c6d7d6aaedd72000000730c6f (pickBlockF k 86 0xa4e146c589542a3235000000b9d37e299245834264a5926424327cc26c7e729c7043fb604ff27f111c5b07fe735d3b45423b432e0a57ca757e98c35514a26d00000093db4b65f944000000bb497ca8b56f3c96730000000acc7d93dc6f86734554d35f84fa4f5c6935a84b4f77ea4546227cb7e45b70a136317c705b4233aa53640000005b4347b5ad6d444c5893456200000014ae80167b6f76e46a1257888d994c34267e764c572184664363479a647b7d1254c18262782a5493eb5223e935 0xce095b7621550694660000004c2b6f25b34427996cc5da3b0000006bf36fcbbb570000000000001acb703e5c657b4c6e8c5a3b00000070a34f590b44250a57000000ca4b7c4d9e7267e56f515134a6217d6d39544d968000000093c16489416b735b56be936c000000000000000000c1826a88d46803c35b57a3567dba378e0b7404c57256c45a038d6a063d700a915472214446a13b93db47ca736f56d16c792b47a79b6fa24d7c57dc6370a3436c0a6b74e67ace8a3714b4570692336d7d6e)) (pickBlockF k 89 (pickBlockF k 88 0xbb2253cba36692956b00000055ca6e000000a26a706aa36f4c293732ca3596fc8088ed6a470b6e97857dbb1c6d0000009a7465c7245926735429214334dc54cdec7f8e0e7873ea7c2d1b5655bc7a5ecb60583244803374010b54bddc5601ab7ec6dd6a1ec35614f563b8e26d3a4c7d8c9a8c3482336ce26d00000023db435ba35a20cb7232546d319460a8896403ca5b540d7eb74837a5f45b84537122056f71f24b0fe67355cb6ccd1246bd4a461bb572000000481b6806923bb36936b3493b 0x4d6c5b6d53570000004a546762834f00000000000011595465f4727c5135bb637c7dba335cd15464bd630c3c6f2c5b7e62824b6beb659f1c7f320d7f7d6a447e016453097c62823b2d5144271e806d3243540d7966db45368b6c54a35d0000007f956540bc500f6047ac1b61782c661fd36c214a461604550653547ba468407b554b3b6c0ed97e9db93f953b4b36134b02dd7200000022f03457dc6fca02646f5a438e2c8c8bba345e296c9f836787a233b8e36d14ae88cb136bbd8944000000) (pickBlockF k 90 0xbb22431d0466c7416b8e545fb95c60819d7e4f05678833634cc34f766a5d06b370812e78770468a36b6531268c977b648e1c5bcb1363bb214b3aa2445b727c0000001f5a440000007ada55be8a6cc3dc63649134acdb5796fc5806b37100000014f45b111b4761a1455153664a2a44caea44089374728d7f3d546e709c7c38ed7e8ad354000000429257cc8360000000261b6f09fb630000009d5c706c0d63c0935424ab548b0b6d000000749a6c1791450000000b8463ce1d680aac77 0xbfa1540000000103708e0154ccfd7fb72c53a1cd7d4c292f00000057a235618f824fb45d72c93673ab5400000031a26eb20d8c5b42473c926e643b45139134bff36d175c8c000000450d6b0b146c95e34487067ec9b3563a5360a84b4383135067e5634bac5fa3017d00000095eb7ca90d725b42430000004c296f1152463fd345b63934bf5a3331ca4c434246a299241795665e456787067b988a71bf5a4fb75d6109c36c6b617c7adb4fc1856b82b2567d5672aa4a6c894167a44c6a721c72)))) (pickBlockF k 98 (pickBlockF k 94 (pickBlockF k 92 0xcef244b2f56600000011195b6d625362a47056f96ca12a743d237f4049673d545b00000000000002d270b8e34b838e72275c575dcb5c7cbb4538834b00bb470000003eb24467757e8c5a6f32034b14b36a67e46b3d514faaa25fcb1167261c5fa9a365aeeb4700000034184407aa5411e24478fd7a5a19348eda7c42e15698c944535c5a5dda340000007a6354766a632c7a44c0347d6a1e8061a344a06a37c2724700000078fa7ea36b532db2454b945767523f730472000000000000 (pickBlockF k 93 0x54735438ca5abb1a4b00000091fb6c000000261b4bc183673f5a4631626fc7416748b266c5da3333994638cd6f86d254539a46000000703c5b6fac7c903e7a903a4600000038516459096e250a7dc4117c0b845f44b3600e0b5db90b47b003663fea55a28a3592da440000002618621a435412ee7669623fa6e3604beb7c953c5f000000454b7c419145cef3445f1134704b5000000071917c03a57686716500000052524400000068c92526da5f38e9559af256000000a06a677f0a65000000 0xed56804c25da73561381b7e1e5b45814b8ca0dd655d2453cb8463acdb534a546f6b3a6447ab5442d26c7e8a46261c6fbda26f37d1344d6953399b44a35a4da1937d174d7a917c65582a4cb2e16c275c537b093500003f651563000000792b4316047b9f7d71377c70000000b2f569ca4d7d2b2a540c3c63190c5334cd707f2c7d706345000000b72c57b3fa6e40496b65a2621d1e7b0a39344be57024ec63000000000000000000c5da470000006aa566bdf25dca737fc6bd6732a570000000)) (pickBlockF k 96 (pickBlockF k 95 0x13194c33fb800000000c3c5f7c5672a3693600000036d134046a7c903a6c0000001a11465fe3809a6477285c53a6246eb75a5207fb6cb44245c24c6d000000000000c5da434cf17c73017e6f01449665716a7967c1845fab316437e460b57d6918237c2f513365125f338257a98e72a9fb582c7c764b945588747c52ba44cd823e0130474295679f214fb88c57830b6c05d570330d6b277c660000004e634465156a14f57d695a6f36636380a261b4d246c4695ccb004f000000a3937e 0x185578a9ed7d373957a39277cd3a54129462583572b40a669a9d6f00000026326443197c37446d8a467e949458917964c50c680000006962331cc25d3bc36e27f16dcb014717de8000000073de80a1227d0938270000009d0473551a54afc46064b95d0eae7a26db6e1a145b17fb556f1a350b2b6819156f839e722ac562660d72569d7074a96ebde57e9bba7f67023b5c74665ddb667c0934ac8b4fb2f25e408b545c2a8c65115314f4707ca5713d65700000005cd1568b0c595391546ffd78) (pickBlockF k 97 0x9a7564cb2d7e12967b0fe67fa12571b4c35d4d6d6b0000003b8566ce768015794d510e73ad42655d6174b0056bbb2017055b6057d1740ed5734f646c48917da6c97c03a35482a15c959a468eda7e9dcb6b4a2c664a3e72000000730d6f7644543cd465cdd57f7ce460535c7a0000005f1a341749259dcb6fa96c64cde3664cb934402270000000a5f563083b6d27f24f1a458c000000000000563570b00467bff3591393666e317d4bad6fccfb7eb3d164bf5a3b167b631f41343b9464 0x21459b5323e3fbb579345728dea8c14b35a0a497d7c726c4239333dcc80cf2976b4f955c5db43b2f56a9a035377b13575e25400000055bc504b7570bb737e000000861370000000b3fa66a8e25621336d921b6c26fb707cdb47c2f26c377b726fac6c0000003b4a63b7493b0000004fba4c2ee9240a1344b5335193124627f13f109b4700000094b957b4fa54463c6e62cc558bdc661a1266730c53bf5a43cde96c44717c6aa56373067f95db459de68069624b2e337c000000261b5f6fa244))) (pickBlockF k 101 (pickBlockF k 99 0xc74d7f8abe7703f2470bf47270a1467ad9556dc47ca80b6a721345c64d70000000000000000000000000c5525c443673cac4549f447c4e393b84238c3cc2487e52664cc347afcd6aa2a14c955b63b90b4f83bb7ca43a560c3d63b4846c3d556fb5b16461935e035143190c5b7399340000003f6b7000000078bb4400000000000068aa5462b27c57a366c50c66766d66a3045aa06b679e396c3d54565a617e00000022512fa4415400000031b36fc18c5578227c8a4576463945220567bb224b (pickBlockF k 100 0x26dd6fbc997dcce95d00000091f83400000003a155a47a7c9302330000002eeb44a4b56a277b6e109946c1846bbea261c77176a8e5690fe56aba9a6e0000006189448d1c6673095b23ed6f8a5d686afd70785a7c4b905714b56b32436f111c5770a453000000cf346500000000000067e24f23c34548046676c936a1545411b36600000056914606b47171758c59bc7093d1640000002aab740000000000004b7a559602567f03560000007ef354815837bb194b7cdb4b285d636723492d9134 0x61ba733d23550cfe8031b363a3734a2ae14493b36f14b46b000000c55b47b36b4b31645f672345035453cbbb4f31835410bb5522f944c6ba4214ab829c7b604ecb56b5d8446bd16c6bd16e9e346078916c10993681b934bb757f9d734f22d3640af35c579b7d77bc70000000c71b58319676000000146a34730c670000008ad47651b57d36c569bf5b470b546170aa64038b6b33f245000000bb19471565710000001ad13599d37ea78a550c39467e8b7c4add722eea7c0c2568764d65ac725c)) (pickBlockF k 103 (pickBlockF k 102 0x6c0d6b31616d000000aa2357360a4f782a44000000000000111b67c1816a74ea3b5d926367e463000000cb113b5554701a11364412556a59647ad94b19127e40237ccbbb5bc519544a2944aa7568000000540a5d09fb6f388362bb204f0000000a4d70a06a3ba8fa7cb53562b5cc6d937a5da85c6fb70a3fa6eb43512b8ca3a24dcdec6d34325400000029fa441b157c292471000000261a4742e35b21924b3e9457ac1b6027f23f121a76048c644d9a6c5b434bb0024643123320cc7a703c5f 0x35a5612634bca756342e35742e34ba3f57dc183535b137095da45892a7c000000ac1b6e06926fa8b35bc249478d457eaabb440000002664666d7b590000007adb55c69b48057a4433e4704d694fa9896c8b7b7e24ec6f7e5246386a3b5c0934000000261a3f2cf27ccb0047c6bc5b4436722be48c0000002aa34c7119648f3b600cb48c1263479e8a4765b5802cf47ca9893605e16cb78b7c6cf34365e24300000017346007ab54b3fc6f9ba460c9e26c4f116e623a3502d97e70a35f80a255) (pickBlockF k 104 0x33eb7d876a3f53047d08447a585672522d7061bb549654548ed97dcbbb43cb6b4ba62c54203a4f62f2436d1c7ec05a7c50c954c33c68268a6613cb5d33825fbc5b601a0d7d8c9e724f16730000007e556f0fe5663608271fd6789bbb6c49e26c12096c4d84588d4463ce43453812447d4a4628a470acdb4fb0045b7ad93fbd736e6bd363a36b5b10234d7d6b440bf9445b734400000092647756735e039b45acdb5f0000000a727e766d6330de805f13560000000a6b4f4f137e981678121e72 0x8e545bcb6c6514b45fb36b4358d356c74956)))))))) i
def forest := unpackIndexedForestF stateCodes 11
def address := addressOf 0 6662 1947 shifts tags
def states := dagTraceF m stock 12 forest
def reference := checkedAddress 6662 states address
def preferred (i : Nat) : Nat := pagedUnpackF 8 6 (fun k => (pickBlockF k 52 (pickBlockF k 26 (pickBlockF k 13 (pickBlockF k 6 (pickBlockF k 3 (pickBlockF k 1 0x1001103000000080002020000060002150f01010100050001000011000003001106080011000200001101011000010000000001000200040600000800000000 (pickBlockF k 2 0x80100030802120007010000080903040000000400080202030000020010080208000107080e0b020600000006010302130001080008000007050000030200 0x80003000500030208050800030304000c04060c000004020005000000060000040000000000010607060008090105060000000003000002110208080200)) (pickBlockF k 4 0x401000304000a00020200030300050000001100000001070800040100010305000002000003040011010005020400000f06000804000506050205030011 (pickBlockF k 5 0x802000b0007040000060f110300000100030f0201100f00010000040505000108000204090b05060a000000020c040000000500000403050200050301030202 0x2020000000000040300000006000000020000000c00040000050300110500020b000500040700070002000f030102020003040400060002000200030109))) (pickBlockF k 9 (pickBlockF k 7 0x60007000300000207020703000701000404080000100000020500000002000000000501010005020c02030211060000000000000411030003011101010100 (pickBlockF k 8 0x1050203000008040200081003000003040201000008000002030401010801000000000403070206000305000008000400000e020201000000120003020005 0x1205080500020000010400020002020100020001000311040008040001070300010404001501020200030100000c050104050000000100000307000906050810)) (pickBlockF k 11 (pickBlockF k 10 0x802000000010500010c00020003050003030000040200030802110403000300000802000502020e0104000100050301020300040804030001030200040003 0x8000f00023d0200001100000001001c000e02000500020102000000000800000f010002010104000502070505030002000006000008040200020e0002000305) (pickBlockF k 12 0x20004001100010000000002000207020201000012000400010502010804000000060100000400000007040f00030000010300010900000208000003001200 0x4080000000100110000000407020703080007030400000002010c060200070808081100040204110700040208000508000002020500060100020100020811)))) (pickBlockF k 19 (pickBlockF k 16 (pickBlockF k 14 0x300000800000002000100050001040011000200080003080001000e0001060f0700050008000241000100020c00051011000000001210000c00030f04 (pickBlockF k 15 0x100040002050008040005000500010104000400000000080100000000044100000615000409020206030b040000010306000601000500030000030105010503 0x1111000000000401010001040000050805030000010000000007000506020001030003000300000001030400110306070108000302020200010000010c080002)) (pickBlockF k 17 0x100000808000003030606040300030000060402030208040100000000000000000404000002080500000606000c0800010003010500020304060c0000090300 (pickBlockF k 18 0x20000000c030100000503060104000a0000060011020004000404020000080003020203070600040200000502030000060002070f0a11000001000001030000 0x2010800020005020000000203050405040300060600000104080b12050e05000402000000040508020200000300100c0201000510000400011105010004))) (pickBlockF k 22 (pickBlockF k 20 0x2010e000000060801000000000315000f000900000302010408000107110607010e000c08120400110002040900040004000000000300040304020600030000 (pickBlockF k 21 0x1120e00010e0004000005020200020400000006010a00000f000005110200000200000000110a000c0008000400000005060408000301410800010004040000 0x3000000000c04030100080000020007030006000100030405000002000004000002020602040704050103000700040000020000050201040000020000000f00)) (pickBlockF k 24 (pickBlockF k 23 0x404000000010500020600000300000009000000030005030005000411030200002f0002000000040c03000203020300000001080006000c050000080104 0x104010004050807030306000c1008000500000900080008000e09000002000007020006050011040000010403010800050602070000040200020800000600) (pickBlockF k 25 0x300080000050508000006030003050100110000060008020200000004040100000000020008030608040301000002000000020c00000100010211060e000011 0x208120e0200000004031c0200030500000104000800030103070c0300080400040804080400000000000700000304090000000400000c11040202000c000002))))) (pickBlockF k 39 (pickBlockF k 32 (pickBlockF k 29 (pickBlockF k 27 0x10212000005070000020000000411000f00000000010002010709010f00120000000007000006050403010400003d02030501000000050e0002020800001c03 (pickBlockF k 28 0x4001208040302150300010305020000020408000304000e0c0500040100000006040005030000040a0004000200120001000001050000000008010008030402 0x8000801000501000800020000000008020009030208a101000011010300030004000002060003000a0007010201030000020601000003010004010000000211)) (pickBlockF k 30 0x11080102000008000008030401000000000504000800000000000000030004000800010004020001000000000000010800030806080006110f00000001011100 (pickBlockF k 31 0x40400000000000c0211070500060502050000010c05070000050000000101000100010003050300000800000502030312000100000000060500080407000102 0x200010801000300000c01000000001000010c040602000000010900010004080111020000001100000009010002000400000504020002150000000800))) (pickBlockF k 35 (pickBlockF k 33 0xe0301080000010001010001010004000100001101030404070203000004003d040300000002030500060001000002060c01020904080800030711020000 (pickBlockF k 34 0x300050000040703020101090001080000111100020308020407020100000200000100030305040104040502020b08010100010000010800000003020000000e 0x5080003050001060011040000050f01000501000006080005030100100008020003000000030411080f03010005000302000001010002000601000003)) (pickBlockF k 37 (pickBlockF k 36 0x12000003040402040003010001020001040004100707050702010603000006000000100404020203000000020001000c00000207000000010002000800060200 0x210010004000800000704000c03120000000505000100020002000500020502050c000000080004030000001104021100000207000500000003000700010100) (pickBlockF k 38 0x311090e020c000301030402080a00000202000506010301040003030005050000000000030408060601010802010001000400010205000000001209011004 0x100000100080803010002060c0f04000a0405100005030000000c020701030f0006030303040000040304000200000408000000000004000003100c02000405)))) (pickBlockF k 45 (pickBlockF k 42 (pickBlockF k 40 0x804060502060004030300020b0405040000110000060201040000100002010500051200010202020301110810030000000300000211000211020c000808 (pickBlockF k 41 0x300020e0201000c06010e0100000000020000030004030a00000000000000120000070203000002110203010007030600030300021101000002000001010000 0x10c00120308000102090004030008000308030105030100060000050000000602010006080a020008000200000e00090004000000000703020600010504)) (pickBlockF k 43 0x5000400000305110601030311000703051002060300060513000300010200000000030303000304000500030600050c06020200000806000006000208000000 (pickBlockF k 44 0x1010300050403000003000b0011021001040006000003000005000000000011020300030500030c0105060008020402110112000008080800000c0300000000 0x102000200010002030501060000000805010105030604000000050004000200000100000802000c120003000403000004040001020505080000020011010200))) (pickBlockF k 48 (pickBlockF k 46 0x30903080407040a0008000003010e00027e000001080105090c0005020011000601000200000000000400080800050203000703030800020100010408020307 (pickBlockF k 47 0x1010006000008000603000706000200050803030300080403020000010011050306020005020307120005000306010002000000000400000300010400080102 0x1020800010803000000040000040c0001120001030803050302000010000008020803001200000208020203000601010209020000000b0e0803000f0200)) (pickBlockF k 50 (pickBlockF k 49 0x203030403000104111206000000000001010406000502050c0002000203090506016b0202000000000c04000000020000030000110101000004000000000205 0x900120c0102000000120005000004000c00050801000400000100000700030c0308000009000802000004040505000203080000000c000608002f0300010000) (pickBlockF k 51 0x8000003110002000400110c03000400000202040203040f01000e08000f050007010006070008010f0604040000000202000002080800000002071100030504 0xc05090001070100020400020008000003050500050002000002030206080207000008060200030208000001020500000006050005000304000300030300)))))) (pickBlockF k 78 (pickBlockF k 65 (pickBlockF k 58 (pickBlockF k 55 (pickBlockF k 53 0x20004020002000000010c0308000104000201010501000100080003070e03000000000901000400000b020100030000050011030005080004040c04040105 (pickBlockF k 54 0x208020503000004000804170600000000000109041100050003000300000006080803010108031008000501070000000402000308000808060202100000 0x30201090803000004000103000006010101000702050200120000020308010300000104000006000005000308010e010005020100000002000200)) (pickBlockF k 56 0x500000003000b000300020001010000000004030f0008000b00000012000000010500010201080002021004000000020f000005010611020e080c01000608 (pickBlockF k 57 0x3061106010b000000010100030402000000020000010200000002030100000004020200000103030900030208000001030c080804020401000001060406 0x3000c0004000000000002040301000402030002000200010e00000404000800120005030d0602100208050211071000070103010700000300020000070000))) (pickBlockF k 61 (pickBlockF k 59 0x2f00040102000000000002040208030702040708000215080001070300000003110000060400030700000f030004010403010000000203030001000400001111 (pickBlockF k 60 0x1000501030305010000000300020300000303150000050301000004040c00000105010102000003040500080101000001000005080e11040001000002000000 0x4080000081104030404000100040600011000030e0000000400080102040011020202000200020101000000020400000401090000040308000501120e020c00)) (pickBlockF k 63 (pickBlockF k 62 0x600000508040403020000000108110000040100030300020100030000010407000300000308020200000d000302000000040201000000000000050000030300 0x3040400000000020403000500041200060000000002030402000b0003000008000200010903080000060604060100080500040002050002020400000300010c) (pickBlockF k 64 0x4010504002f050c000901030411080000000900000603030e00020110080000040005050311040003010004000201000001010404080207000001000000 0x8000802000000020001000f000000000407040003000a05060502050300000000080202000f0001000105000101080206000b0000020005000100000e00)))) (pickBlockF k 71 (pickBlockF k 68 (pickBlockF k 66 0x10412070e0812050000000000030f04010005000000000004030300100405000002030200010002000204030300030406080112000105040002101000000500 (pickBlockF k 67 0x20010000900002605110006000211000505000302080c030103010004010004010004000000010603080000002f0006000000020006050300000400070303 0x50e1100010000030303010108010201000000010006000004040002080200080001000000020212000100040002000000020803030006010003020204000002)) (pickBlockF k 69 0x10100000000000102000501060500010000010002040004040000050200000108000002080c0300000312010105010208020f07020203050211000004 (pickBlockF k 70 0x2000001009e05000f0200020b0400000508000501000804030200000004070007000402000000040800000003000000070002000c03020202000904071000 0x204060000000d000200000001030300000401080011000404040011021203030300080203000000080006000804010001000710040500000f02000009010a08))) (pickBlockF k 74 (pickBlockF k 72 0x3070903011100020803000004020301040105020807080600000007080100010000060400110600100309000603000c060700020006000000080200080112 (pickBlockF k 73 0x1000103031500080001000800040208000300010800020801000000080f060b000100000300000000030005000000020108000801080201000c060c000a0000 0x704080801020300040001070200020000010405030000110002030008000402050308000c000000050003000303040200040400080504000000030304000002)) (pickBlockF k 76 (pickBlockF k 75 0x400030000020102030401000404080f010000040002000204060600040310000100010010010002020003000100020003000a11090104110103000000000504 0x502020000020004030f030011007206040002030201000400000605000c0203000e0003001000000b00080100010301010f0403000500060904061100010800) (pickBlockF k 77 0x4020200000700010400030200040400000001010500000e010100010405010004110200020000000200120505030011020001040002000600030000023d0400 0x205010008030200030002050400020001050808080400000108080f020800021100030000020007020103000407000500000001080001060002020405000108))))) (pickBlockF k 91 (pickBlockF k 84 (pickBlockF k 81 (pickBlockF k 79 0x5000c020c04010500000308050f0c010000010000020100000801070602010008000302080002000003010000110000000c0204000206000601010000000002 (pickBlockF k 80 0x703000008040e020009010300090300090508010300070002010400051001110104000300030000000000050208ba0600080410010306020200030000051112 0x40e000304030500000902000503060006040c05000800000000000406100200080f040000073f01050000050500000008000001010702020401020011090005)) (pickBlockF k 82 0xe0603041102040502000308070002060e0c0003080000000508080112110408000000000703000600060003040602080000040008000e0000040307000202 (pickBlockF k 83 0x2030308020300020602000000000400001c08060208050c02080301000001000002000002000206000004000000000500040000040401030010010611020401 0x5000000121101010201000106080800000a02080000010e0600080000000207060200000003000503040000000104000000000003000000030604020402))) (pickBlockF k 87 (pickBlockF k 85 0x202000000060000020405011003000600000201110a0200000200000003010011020504000401040301050802080f040000030807020f0212000000040008 (pickBlockF k 86 0x8000000000201020100000008020002020811030500020000030103000502010207000001000003000000000503016500020708040000040402000001120800 0x40802000c0100040002010000000002040000030e00010f05030402040003030001000000060200000301010103000100030206010101010200000400050000)) (pickBlockF k 89 (pickBlockF k 88 0x4050000110004050c11020800040600050100110003120108010000000300000001020107050079000000000400011211000304010402110709020001020300 0x800050200000100000100030603080408100200020004011102110800060004020000040408010401060408070000030003041208020f0809000111000000) (pickBlockF k 90 0x2040002010f01000207000001000400000003000000000001020000060e000007050403010108100702080000080100110000020003020700000000000002 0x10000080000000c00000003080200000805030b0305120000020c000300080002020800000102000c11010000000805000b0000021100010202060308040300)))) (pickBlockF k 98 (pickBlockF k 94 (pickBlockF k 92 0x50003020c000400080700000100040300050011000003050006090705080607010000010e0208000501010000000400001000010f000800020a00000000 (pickBlockF k 93 0x1000400000000080c0600010003000100000000040c0003870101000003060608020000110d0600000906000001040102000100080000000812080300010700 0x10202020005090002050000040211011202000106040302020007010500000004040005000200020000080006020305021201000000000100060811000000)) (pickBlockF k 96 (pickBlockF k 95 0x8000200000000000100010804000411000806000002010000000002010405000205080000040502020701080d0100050006000006050500040201010000 0x5000105030507000200030402030200000600010d11000407000000020109060100030100000302000203030c0403030c7e050f08030003010003020305) (pickBlockF k 97 0x1105030501100000080e0207050208010507060203000100000403000008000302000100000805020301000002710e120000010400030804000104000002 0x70c030011050901030c1104000700000f00010202000000020500000103001100000400000000010109000c0005020204000f00020301050002010402000600))) (pickBlockF k 101 (pickBlockF k 99 0x80808020301010100000000000006003d0203110006040000000200010200050000030703000000010000020406051105010005080000000006040104090104 (pickBlockF k 100 0x120801000000000300000004000c0003110203060000040800010404010205070000040000000004080002000402000201000000000806000004080303020001 0x120000000c010100000603060008000003020111010308030303000c12023d007204000002110001080002050201010003120005000000000803020300000402)) (pickBlockF k 103 (pickBlockF k 102 0x90001000100000601000409000306010703080000010201010007070008000004130104010700000201030200010e020002030401000006010f0004090602 0x6030305020002040005020405110000030000010200021001110204040800000001080008006b010002040600000c030008090003100204010000080205) (pickBlockF k 104 0x9000006000201000000030202020204020200050500040400000403020401000800000511060400000006030002110000000812010200000508030002000404 0x302000608)))))))) i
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
theorem block95 : treeBlockF 6650 6662 node = true := by decide +kernel
theorem allNodes : ∀ i, 0 ≤ i → i < 6662 → node i = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block0) (joinChecks (certBlock block1) (certBlock block2))) (joinChecks (certBlock block3) (joinChecks (certBlock block4) (certBlock block5)))) (joinChecks (joinChecks (certBlock block6) (joinChecks (certBlock block7) (certBlock block8))) (joinChecks (certBlock block9) (joinChecks (certBlock block10) (certBlock block11))))) (joinChecks (joinChecks (joinChecks (certBlock block12) (joinChecks (certBlock block13) (certBlock block14))) (joinChecks (certBlock block15) (joinChecks (certBlock block16) (certBlock block17)))) (joinChecks (joinChecks (certBlock block18) (joinChecks (certBlock block19) (certBlock block20))) (joinChecks (certBlock block21) (joinChecks (certBlock block22) (certBlock block23)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block24) (joinChecks (certBlock block25) (certBlock block26))) (joinChecks (certBlock block27) (joinChecks (certBlock block28) (certBlock block29)))) (joinChecks (joinChecks (certBlock block30) (joinChecks (certBlock block31) (certBlock block32))) (joinChecks (certBlock block33) (joinChecks (certBlock block34) (certBlock block35))))) (joinChecks (joinChecks (joinChecks (certBlock block36) (joinChecks (certBlock block37) (certBlock block38))) (joinChecks (certBlock block39) (joinChecks (certBlock block40) (certBlock block41)))) (joinChecks (joinChecks (certBlock block42) (joinChecks (certBlock block43) (certBlock block44))) (joinChecks (certBlock block45) (joinChecks (certBlock block46) (certBlock block47))))))) (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block48) (joinChecks (certBlock block49) (certBlock block50))) (joinChecks (certBlock block51) (joinChecks (certBlock block52) (certBlock block53)))) (joinChecks (joinChecks (certBlock block54) (joinChecks (certBlock block55) (certBlock block56))) (joinChecks (certBlock block57) (joinChecks (certBlock block58) (certBlock block59))))) (joinChecks (joinChecks (joinChecks (certBlock block60) (joinChecks (certBlock block61) (certBlock block62))) (joinChecks (certBlock block63) (joinChecks (certBlock block64) (certBlock block65)))) (joinChecks (joinChecks (certBlock block66) (joinChecks (certBlock block67) (certBlock block68))) (joinChecks (certBlock block69) (joinChecks (certBlock block70) (certBlock block71)))))) (joinChecks (joinChecks (joinChecks (joinChecks (certBlock block72) (joinChecks (certBlock block73) (certBlock block74))) (joinChecks (certBlock block75) (joinChecks (certBlock block76) (certBlock block77)))) (joinChecks (joinChecks (certBlock block78) (joinChecks (certBlock block79) (certBlock block80))) (joinChecks (certBlock block81) (joinChecks (certBlock block82) (certBlock block83))))) (joinChecks (joinChecks (joinChecks (certBlock block84) (joinChecks (certBlock block85) (certBlock block86))) (joinChecks (certBlock block87) (joinChecks (certBlock block88) (certBlock block89)))) (joinChecks (joinChecks (certBlock block90) (joinChecks (certBlock block91) (certBlock block92))) (joinChecks (certBlock block93) (joinChecks (certBlock block94) (certBlock block95))))))))
theorem lower : LowerBin m stock g 13 :=
  lowerFromAddresses (forest := forest) (fuel := 12) (count := 6662) address (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) covered geometry targets roots (fun i hlo hhi =>
    clashNode_sound m g cuts states reference (fun _ => some (preferred i)) i (allNodes i hlo hhi))

end Root

def witnessGates : List Gate := [⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [14, 18]⟩]

theorem signedLower : LowerBin fullMask rootStock (canon fullMask (4276676744 * 2 ^ 32 + 3936929920)) 13 := by exact Root.lower

theorem witnessSize : witnessGates.length = 14 := rfl

theorem witnessMonotone : Monotone2 ⟨witnessGates, 19⟩ := by
  intro g hg
  simp only [witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨witnessGates, 19⟩ (List.ofFn x) =
    Nat.testBit (4276676744 * 2 ^ 32 + 3936929920) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end PEqualNP.Outside.L_meta_49199

theorem PEqualNP.Outside.L_meta_49199 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676744 * 2 ^ 32 + 3936929920) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676744 * 2 ^ 32 + 3936929920) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_49199.table2_from_lowerBin
    (4276676744 * 2 ^ 32 + 3936929920) 14
    PEqualNP.Outside.L_meta_49199.signedLower
    PEqualNP.Outside.L_meta_49199.witnessGates 19
    PEqualNP.Outside.L_meta_49199.witnessSize
    PEqualNP.Outside.L_meta_49199.witnessMonotone
    PEqualNP.Outside.L_meta_49199.witnessEval
