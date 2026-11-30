import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3504.Gates

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

def isAnd : GateOp → Bool
  | .and => true
  | _ => false

theorem isAnd_iff (o : GateOp) : isAnd o = true ↔ o = GateOp.and := by
  cases o <;> simp [isAnd]

theorem card_and (l : List Gate) :
    Nat.card {j : Fin l.length // (l.get j).op = GateOp.and} = l.countP (fun g => isAnd g.op) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.countP_cons, ← ih]
    erw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.length_cons, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    by_cases hg : g.op = GateOp.and
    · simp [hg, isAnd]; omega
    · have : isAnd g.op = false := by
        cases h : isAnd g.op
        · rfl
        · exact absurd ((isAnd_iff _).mp h) hg
      simp [hg, this]

theorem stp_getD (w : List Bool) (g : Gate) (j : ℕ) :
    (stp w g).getD j false =
      if j < w.length then w.getD j false
      else if j = w.length then g.op.eval (g.inputs.map fun i => w.getD i false) else false := by
  unfold stp
  split_ifs with h1 h2
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · subst h2; simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : w.length ≤ j)]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl


end PEqualNP.Outside.L_lib_3504.Gates

namespace PEqualNP.Outside.L_lib_3504.Cover

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_3504.Gates (stp wires_eq isAnd isAnd_iff card_and stp_getD)

def Vw {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) (w : α → List Bool) (j : ℕ) : Finset α :=
  Finset.univ.filter fun u => u ∉ A ∧ (w u).getD j false = true

def pairs {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) :
    List Gate → (α → List Bool) → List (Finset α × Finset α)
  | [], _ => []
  | g :: gs, w =>
    if isAnd g.op = true ∧ g.inputs.length = 2 then
      (Vw A w (g.inputs.getD 0 0), Vw A w (g.inputs.getD 1 0)) :: pairs A gs (fun x => stp (w x) g)
    else pairs A gs (fun x => stp (w x) g)

theorem pairs_length {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) :
    ∀ (gs : List Gate) (w : α → List Bool),
      (pairs A gs w).length ≤ gs.countP (fun g => isAnd g.op) := by
  intro gs
  induction gs with
  | nil => intro w; simp [pairs]
  | cons g gs ih =>
    intro w
    rw [List.countP_cons]
    by_cases h : isAnd g.op = true ∧ g.inputs.length = 2
    · simp only [pairs, if_pos h, List.length_cons]
      have := ih (fun x => stp (w x) g)
      simp [h.1]; omega
    · simp only [pairs, if_neg h]
      have := ih (fun x => stp (w x) g)
      split_ifs <;> omega

theorem Vw_sub {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) (w : α → List Bool) (j : ℕ) :
    Vw A w j ⊆ Aᶜ := by
  intro u hu
  simp only [Vw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact Finset.mem_compl.mpr hu.1

theorem pairs_sub {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) :
    ∀ (gs : List Gate) (w : α → List Bool),
      ∀ p ∈ pairs A gs w, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ := by
  intro gs
  induction gs with
  | nil => intro w p hp; simp [pairs] at hp
  | cons g gs ih =>
    intro w p hp
    by_cases h : isAnd g.op = true ∧ g.inputs.length = 2
    · simp only [pairs, if_pos h, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨Vw_sub _ _ _, Vw_sub _ _ _⟩
      · exact ih _ p hp
    · simp only [pairs, if_neg h] at hp
      exact ih _ p hp

def inp {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (b : Fin m → Finset α) (x : α) : List Bool :=
  List.ofFn fun j : Fin m => decide (x ∈ b j)

theorem inp_getD {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (b : Fin m → Finset α) (x : α) (j : ℕ) :
    (inp b x).getD j false = if h : j < m then decide (x ∈ b ⟨j, h⟩) else false := by
  unfold inp
  split_ifs with h1
  · simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h1]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h1]

section fold

variable {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) (y : α) (F : Finset α → Prop)

def Good (w : α → List Bool) : Prop :=
  ∀ j, (w y).getD j false = true → F (Vw A w j)

theorem step_good (hex : ∃ S, F S) (hsub : ∀ S, F S → S ⊆ Aᶜ)
    (hup : ∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T)
    (w : α → List Bool) (L : ℕ) (hL : ∀ x, (w x).length = L) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hgood : Good A y F w)
    (hpair : isAnd g.op = true ∧ g.inputs.length = 2 →
      F (Vw A w (g.inputs.getD 0 0)) → F (Vw A w (g.inputs.getD 1 0)) →
      F (Vw A w (g.inputs.getD 0 0) ∩ Vw A w (g.inputs.getD 1 0))) :
    Good A y F (fun x => stp (w x) g) := by
  intro j hj
  simp only [stp_getD, hL] at hj
  by_cases h1 : j < L
  · rw [if_pos h1] at hj
    have e : Vw A (fun x => stp (w x) g) j = Vw A w j := by
      ext u; simp only [Vw, Finset.mem_filter, Finset.mem_univ, true_and, stp_getD, hL, if_pos h1]
    rw [e]; exact hgood j hj
  rw [if_neg h1] at hj
  by_cases h2 : j = L
  swap
  · rw [if_neg h2] at hj; exact absurd hj (by simp)
  subst h2
  rw [if_pos rfl] at hj
  have e : Vw A (fun x => stp (w x) g) j =
      Finset.univ.filter fun u => u ∉ A ∧
        g.op.eval (g.inputs.map fun i => (w u).getD i false) = true := by
    ext u; simp only [Vw, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [stp_getD, hL, if_neg (lt_irrefl _), if_pos rfl]
  rw [e]
  have hU : F Aᶜ := by
    obtain ⟨S, hS⟩ := hex
    exact hup S Aᶜ hS (hsub S hS) subset_rfl
  rcases g with ⟨op, ins⟩
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hj hpair ⊢
  rcases hop with rfl | rfl
  · match ins, hlen, hj, hpair with
    | [], _, _, _ =>
      convert hU using 1
      ext u; simp [GateOp.eval]
    | [p], _, hj, _ =>
      have hp : (w y).getD p false = true := by simpa [GateOp.eval] using hj
      convert hgood p hp using 1
      ext u; simp [GateOp.eval, Vw]
    | [p, q], _, hj, hpair =>
      have hpq : (w y).getD p false = true ∧ (w y).getD q false = true := by
        simpa [GateOp.eval] using hj
      have := hpair ⟨rfl, rfl⟩ (hgood p hpq.1) (hgood q hpq.2)
      convert this using 1
      ext u; simp [GateOp.eval, Vw]; tauto
    | _ :: _ :: _ :: _, hlen, _, _ => simp at hlen
  · match ins, hlen, hj, hpair with
    | [], _, hj, _ => simp [GateOp.eval] at hj
    | [p], _, hj, _ =>
      have hp : (w y).getD p false = true := by simpa [GateOp.eval] using hj
      convert hgood p hp using 1
      ext u; simp [GateOp.eval, Vw]
    | [p, q], _, hj, _ =>
      have hpq : (w y).getD p false = true ∨ (w y).getD q false = true := by
        simpa [GateOp.eval] using hj
      have hT : (Finset.univ.filter fun u => u ∉ A ∧
          GateOp.or.eval ([p, q].map fun i => (w u).getD i false) = true) ⊆ Aᶜ := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_compl.mpr hu.1
      rcases hpq with hp | hq
      · refine hup _ _ (hgood p hp) ?_ hT
        intro u hu
        simp only [Vw, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have h2 := hu.2; simp only [List.getD_eq_getElem?_getD] at h2
        exact ⟨hu.1, by simp [GateOp.eval, h2]⟩
      · refine hup _ _ (hgood q hq) ?_ hT
        intro u hu
        simp only [Vw, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have h2 := hu.2; simp only [List.getD_eq_getElem?_getD] at h2
        exact ⟨hu.1, by simp [GateOp.eval, h2]⟩
    | _ :: _ :: _ :: _, hlen, _, _ => simp at hlen

theorem fold_good (hex : ∃ S, F S) (hsub : ∀ S, F S → S ⊆ Aᶜ)
    (hup : ∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) :
    ∀ (gs : List Gate) (w : α → List Bool) (L : ℕ), (∀ x, (w x).length = L) →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      Good A y F w →
      (∀ p ∈ pairs A gs w, F p.1 → F p.2 → F (p.1 ∩ p.2)) →
      Good A y F (fun x => gs.foldl stp (w x)) := by
  intro gs
  induction gs with
  | nil => intro w L _ _ hg _; simpa using hg
  | cons g gs ih =>
    intro w L hL hm hgood hp
    simp only [List.foldl_cons]
    have hstep : Good A y F (fun x => stp (w x) g) := by
      refine step_good A y F hex hsub hup w L hL g (hm g (by simp)) hgood ?_
      intro h
      exact hp _ (by simp only [pairs, if_pos h]; exact List.mem_cons_self)
    refine ih (fun x => stp (w x) g) (L + 1) ?_ (fun g' hg' => hm g' (by simp [hg'])) hstep ?_
    · intro x; simp [stp, hL]
    · intro p hp'
      apply hp
      by_cases h : isAnd g.op = true ∧ g.inputs.length = 2
      · simp only [pairs, if_pos h]; exact List.mem_cons_of_mem _ hp'
      · simp only [pairs, if_neg h]; exact hp'

theorem inp_good {m : ℕ} (b : Fin m → Finset α)
    (hgen : ∀ j : Fin m, y ∈ b j → F (b j \ A)) :
    Good A y F (fun x => inp b x) := by
  intro j hj
  rw [inp_getD] at hj
  split_ifs at hj with h1
  · have hy : y ∈ b ⟨j, h1⟩ := by simpa using hj
    convert hgen ⟨j, h1⟩ hy using 1
    ext u
    simp only [Vw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, inp_getD,
      dif_pos h1, decide_eq_true_eq]
    tauto

end fold


end PEqualNP.Outside.L_lib_3504.Cover

open PEqualNP.Outside.L_lib_3504.Cover in
open PEqualNP.Outside.L_lib_3504.Gates (stp wires_eq card_and) in
theorem PEqualNP.Outside.L_lib_3504 : (∀ (α : Type) [Fintype α] [DecidableEq α] (m a : ℕ) (b : Fin m → Finset α) (A : Finset α),
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    Nat.card {j : Fin C.gates.length //
      (C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.and} ≤ a ∧
    ∀ γ : α, C.eval (List.ofFn fun j : Fin m => decide (γ ∈ b j)) = decide (γ ∈ A)) →
  ∃ P : List (Finset α × Finset α),
    P.length ≤ a ∧ (∀ p ∈ P, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ) ∧
    ∀ y ∈ A, ∀ F : Finset α → Prop,
      (∃ S, F S) → (∀ S, F S → S ⊆ Aᶜ) → (∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) → ¬ F ∅ →
      (∀ j : Fin m, y ∈ b j → F (b j \ A)) →
      ∃ p ∈ P, F p.1 ∧ F p.2 ∧ ¬ F (p.1 ∩ p.2)) := by
  intro α _ _ m a b A hC
  obtain ⟨C, hmono, hcard, hCf⟩ := hC
  refine ⟨pairs A C.gates (fun x => inp b x), ?_, pairs_sub A C.gates _, ?_⟩
  · exact (pairs_length A C.gates _).trans (by rw [← card_and]; exact hcard)
  · intro y hy F hex hsub hup h0 hgen
    by_contra hne
    push_neg at hne
    have hfin := fold_good A y F hex hsub hup C.gates (fun x => inp b x) m
      (fun x => by simp [inp]) hmono (inp_good A y F b hgen) hne
    have hout : (C.gates.foldl stp (inp b y)).getD C.output false = true := by
      rw [← wires_eq]
      show (C.wires (List.ofFn fun j : Fin m => decide (y ∈ b j))).getD C.output false = true
      have := hCf y
      unfold PEqualNP.CircuitLowerBounds.Circuit.eval at this
      rw [this]; simpa using hy
    have hF := hfin C.output hout
    apply h0
    convert hF using 1
    ext u
    simp only [Finset.notMem_empty, false_iff, Vw, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hu, hv⟩
    apply hu
    have := hCf u
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval at this
    have hv' : (C.wires (List.ofFn fun j : Fin m => decide (u ∈ b j))).getD C.output false = true :=
      by rw [wires_eq]; exact hv
    rw [this] at hv'
    simpa using hv'
