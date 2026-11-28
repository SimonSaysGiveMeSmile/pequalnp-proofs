import Mathlib
import PEqualNP.Defs

-- The column replay specializes the public Replay, ReplayCol, PromiseCol and PromiseColTree helpers.
-- The circuit search adapted behackl’s decomposition in the merged L-meta-20578 (PR 28049).
namespace PEqualNP.Research.OneHot32Bound179.Replay

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity


def isAONB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false


def isAOB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false


def monotone2B (C : Circuit) : Bool :=
  C.gates.all fun g => isAOB g.op && decide (g.inputs.length ≤ 2)

theorem monotone2B_sound {C : Circuit} (h : monotone2B C = true) : Monotone2 C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [isAOB]



end PEqualNP.Research.OneHot32Bound179.Replay

namespace PEqualNP.Research.OneHot32Bound179.ReplayCol

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Research.OneHot32Bound179.Replay


def mask (n : ℕ) : ℕ := 2 ^ (2 ^ n) - 1

theorem testBit_mask {n k : ℕ} (hk : k < 2 ^ n) : (mask n).testBit k = true := by
  simp [mask, Nat.testBit_two_pow_sub_one, hk]


def gateCol (n : ℕ) (g : Gate) (cs : List ℕ) : ℕ :=
  match g.op with
  | GateOp.and => (g.inputs.map fun a => cs.getD a 0).foldr (· &&& ·) (mask n)
  | GateOp.or => (g.inputs.map fun a => cs.getD a 0).foldr (· ||| ·) 0
  | GateOp.not => mask n ^^^ (g.inputs.map fun a => cs.getD a 0).headD 0
  | _ => 0


def aonB (C : Circuit) : Bool :=
  C.gates.all fun g => isAONB g.op


def Agree (k : ℕ) (cs : List ℕ) (w : List Bool) : Prop :=
  cs.length = w.length ∧ ∀ j, (cs.getD j 0).testBit k = w.getD j false

theorem agree_snoc {k : ℕ} {cs : List ℕ} {w : List Bool} {c : ℕ} {v : Bool}
    (h : Agree k cs w) (hv : c.testBit k = v) : Agree k (cs ++ [c]) (w ++ [v]) := by
  refine ⟨by simp [h.1], fun j => ?_⟩
  rcases lt_trichotomy j cs.length with hj | hj | hj
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (h.1 ▸ hj)]
    exact h.2 j
  · subst hj
    rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ h.1.symm.le]
    simp [h.1, hv]
  · have hl := h.1
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

theorem testBit_foldr_and {k : ℕ} {n : ℕ} (hk : k < 2 ^ n) (l : List ℕ) :
    (l.foldr (· &&& ·) (mask n)).testBit k = (l.map fun c => c.testBit k).all id := by
  induction l with
  | nil => simp [testBit_mask hk]
  | cons c l ih => simp [ih]

theorem testBit_foldr_or {k : ℕ} (l : List ℕ) :
    (l.foldr (· ||| ·) 0).testBit k = (l.map fun c => c.testBit k).any id := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

theorem gateCol_spec {n k : ℕ} (hk : k < 2 ^ n) {cs : List ℕ} {w : List Bool}
    (h : Agree k cs w) (g : Gate) (hg : isAONB g.op = true) :
    (gateCol n g cs).testBit k = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  have hmap : ((g.inputs.map fun a => cs.getD a 0).map fun c => c.testBit k)
      = g.inputs.map fun i => w.getD i false := by
    rw [List.map_map]; exact List.map_congr_left (fun a _ => h.2 a)
  cases hop : g.op with
  | and => simp only [gateCol, hop, GateOp.eval]; rw [testBit_foldr_and hk, hmap]
  | or => simp only [gateCol, hop, GateOp.eval]; rw [testBit_foldr_or, hmap]
  | not =>
    simp only [gateCol, hop, GateOp.eval]
    rw [Nat.testBit_xor, testBit_mask hk, ← hmap]
    cases g.inputs <;> simp
  | mod m => rw [hop] at hg; simp [isAONB] at hg
  | maj => rw [hop] at hg; simp [isAONB] at hg

theorem agree_foldl {n k : ℕ} (hk : k < 2 ^ n) :
    ∀ (gs : List Gate) (cs : List ℕ) (w : List Bool), (∀ g ∈ gs, isAONB g.op = true) →
      Agree k cs w →
      Agree k (gs.foldl (fun cs g => cs ++ [gateCol n g cs]) cs)
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w) := by
  intro gs
  induction gs with
  | nil => intro cs w _ h; exact h
  | cons g gs ih =>
    intro cs w hg h
    exact ih _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
      (agree_snoc h (gateCol_spec hk h g (hg g List.mem_cons_self)))


end PEqualNP.Research.OneHot32Bound179.ReplayCol

namespace PEqualNP.Research.OneHot32Bound179.PromiseCol

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Research.OneHot32Bound179.Replay
  PEqualNP.Research.OneHot32Bound179.ReplayCol PEqualNP.Represents


def lcol (m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ m - 1
  | j + 1 => 2 ^ m * lcol m j


def rcol (m v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ v + 2 ^ m * rcol m v k


def tcol (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + 2 ^ m * tcol m rs


def inCols (n m : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => lcol m i) ++ List.ofFn (fun j : Fin m => rcol m j n)


def pcols (N : ℕ) (C : Circuit) (n m : ℕ) : List ℕ :=
  C.gates.foldl (fun cs g => cs ++ [gateCol N g cs]) (inCols n m)

theorem lt_two_pow_of_lt {a b c : ℕ} (h : a < 2 ^ b) (hbc : b ≤ c) : a < 2 ^ c :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hbc)

theorem bit_lcol {m v : ℕ} (hv : v < m) : ∀ (j u : ℕ), (lcol m j).testBit (u * m + v) = decide (u = j) := by
  intro j
  induction j with
  | zero =>
    intro u
    cases u with
    | zero => simp [lcol, hv]
    | succ u =>
      simp only [lcol, Nat.testBit_two_pow_sub_one]
      have : m ≤ (u + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos u)
      simp; omega
  | succ j ih =>
    intro u
    rw [lcol, Nat.testBit_two_pow_mul]
    cases u with
    | zero => simp; omega
    | succ u =>
      have e : (u + 1) * m + v - m = u * m + v := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v ≥ m := by rw [Nat.succ_mul]; omega
      simp only [ge_iff_le, g, decide_true, Bool.true_and, e, ih u]
      simp

theorem bit_rcol {m v v' : ℕ} (hv : v < m) (hv' : v' < m) :
    ∀ (n u : ℕ), (rcol m v n).testBit (u * m + v') = decide (u < n ∧ v' = v) := by
  intro n
  induction n with
  | zero => intro u; simp [rcol]
  | succ n ih =>
    intro u
    have hlt : 2 ^ v < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hv
    rw [rcol, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hlt, Nat.testBit_or, Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow]
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [show decide (v' ≥ m) = false from decide_eq_false (by omega), Bool.false_and, Bool.false_or]
      by_cases h : v' = v
      · subst h; simp
      · simp only [Nat.succ_pos, true_and, h, decide_false]
        exact decide_eq_false (fun e => h e.symm)
    | succ u =>
      have e : (u + 1) * m + v' - m = u * m + v' := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v' ≥ m := by rw [Nat.succ_mul]; omega
      have ne : v ≠ (u + 1) * m + v' := by rw [Nat.succ_mul]; omega
      simp only [g, decide_true, Bool.true_and, e, ih u, ne, decide_false, Bool.or_false]
      simp

theorem bit_tcol {m v : ℕ} (hv : v < m) :
    ∀ (rows : List ℕ), (∀ r ∈ rows, r < 2 ^ m) → ∀ u : ℕ,
      (tcol m rows).testBit (u * m + v) = (rows.getD u 0).testBit v := by
  intro rows
  induction rows with
  | nil => intro _ u; simp [tcol]
  | cons r rs ih =>
    intro hr u
    have hr0 : r < 2 ^ m := hr r List.mem_cons_self
    rw [tcol, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hr0, Nat.testBit_or, Nat.testBit_two_pow_mul]
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [show decide (v ≥ m) = false from decide_eq_false (by omega), Bool.false_and, Bool.false_or]
      simp
    | succ u =>
      have e : (u + 1) * m + v - m = u * m + v := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v ≥ m := by rw [Nat.succ_mul]; omega
      have hz : r.testBit ((u + 1) * m + v) = false :=
        Nat.testBit_lt_two_pow (lt_two_pow_of_lt hr0 (by rw [Nat.succ_mul]; omega))
      simp only [g, decide_true, Bool.true_and, e, ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) u, hz,
        Bool.or_false, List.getD_cons_succ]

theorem agree_oneEach {n m : ℕ} (u : Fin n) (v : Fin m) :
    Agree (u.val * m + v.val) (inCols n m) (oneEach u v) := by
  refine ⟨by simp [inCols, oneEach], fun j => ?_⟩
  by_cases hj : j < n
  · rw [inCols, oneEach, List.getD_append _ _ _ _ (by simpa using hj), List.getD_append _ _ _ _ (by simpa using hj)]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_ofFn]
    rw [bit_lcol v.isLt j u.val]
    simp [Fin.ext_iff, eq_comm]
  · by_cases hj2 : j < n + m
    · have h1 : (List.ofFn (fun i : Fin n => lcol m i)).length ≤ j := by simp; omega
      have h2 : (List.ofFn (fun i : Fin n => decide (i = u))).length ≤ j := by simp; omega
      rw [inCols, oneEach, List.getD_append_right _ _ _ _ h1, List.getD_append_right _ _ _ _ h2]
      simp only [List.length_ofFn]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_ofFn]
      rw [bit_rcol (by omega) v.isLt n u.val]
      simp only [u.isLt, true_and]
      simp [Fin.ext_iff]; omega
    · rw [List.getD_eq_default _ _ (by simp [inCols]; omega), List.getD_eq_default _ _ (by simp [oneEach]; omega)]
      simp


theorem represents_of_pcols {n m N : ℕ} (hN : n * m ≤ 2 ^ N) (C : Circuit) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ m) (hg : aonB C = true)
    (h : ((pcols N C n m).getD C.output 0 == tcol m rows) = true) :
    Represents (fun (u : Fin n) (v : Fin m) => (rows.getD u.val 0).testBit v.val) C := by
  intro u v
  have hk : u.val * m + v.val < 2 ^ N := by
    have : u.val * m + v.val < (u.val + 1) * m := by rw [Nat.succ_mul]; omega
    have : (u.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m u.isLt
    omega
  have hg' : ∀ g ∈ C.gates, isAONB g.op = true := fun g hg2 => List.all_eq_true.mp hg g hg2
  have hA := agree_foldl hk C.gates _ _ hg' (agree_oneEach u v)
  have := hA.2 C.output
  rw [show C.gates.foldl _ (inCols n m) = pcols N C n m from rfl, beq_iff_eq.mp h,
    bit_tcol v.isLt rows hrows u.val] at this
  exact this.symm

end PEqualNP.Research.OneHot32Bound179.PromiseCol

namespace PEqualNP.Research.OneHot32Bound179.PromiseColTree

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Research.OneHot32Bound179.Replay
  PEqualNP.Research.OneHot32Bound179.ReplayCol PEqualNP.Research.OneHot32Bound179.PromiseCol PEqualNP.Represents


inductive BT where
  | leaf (v : ℕ)
  | node (l r : BT)


def BT.get : ℕ → BT → ℕ → ℕ
  | _, BT.leaf v, _ => v
  | 0, BT.node _ _, _ => 0
  | d + 1, BT.node l r, i => if i % 2 = 0 then BT.get d l (i / 2) else BT.get d r (i / 2)


def BT.set : ℕ → BT → ℕ → ℕ → BT
  | _, BT.leaf _, _, v => BT.leaf v
  | 0, BT.node l r, _, _ => BT.node l r
  | d + 1, BT.node l r, i, v => if i % 2 = 0 then BT.node (BT.set d l (i / 2) v) r else BT.node l (BT.set d r (i / 2) v)


def BT.zeros : ℕ → BT
  | 0 => BT.leaf 0
  | d + 1 => BT.node (BT.zeros d) (BT.zeros d)


def BT.WF : ℕ → BT → Prop
  | 0, BT.leaf _ => True
  | 0, BT.node _ _ => False
  | _ + 1, BT.leaf _ => False
  | d + 1, BT.node l r => BT.WF d l ∧ BT.WF d r


def BT.rd (d : ℕ) (t : BT) (i : ℕ) : ℕ := if i < 2 ^ d then t.get d i else 0

theorem wf_zeros : ∀ d, BT.WF d (BT.zeros d)
  | 0 => trivial
  | d + 1 => ⟨wf_zeros d, wf_zeros d⟩

theorem get_zeros : ∀ d i, (BT.zeros d).get d i = 0
  | 0, _ => rfl
  | d + 1, i => by simp only [BT.zeros, BT.get]; split <;> exact get_zeros d _

theorem wf_set : ∀ d t i v, BT.WF d t → BT.WF d (BT.set d t i v)
  | 0, BT.leaf _, _, _, _ => trivial
  | 0, BT.node _ _, _, _, h => h.elim
  | _ + 1, BT.leaf _, _, _, h => h.elim
  | d + 1, BT.node l r, i, v, h => by
    simp only [BT.set]; split
    · exact ⟨wf_set d l _ v h.1, h.2⟩
    · exact ⟨h.1, wf_set d r _ v h.2⟩

theorem get_set : ∀ d t i j v, BT.WF d t → i < 2 ^ d → j < 2 ^ d →
    (BT.set d t i v).get d j = if i = j then v else t.get d j
  | 0, BT.leaf _, i, j, v, _, hi, hj => by
    have : i = 0 := by simpa using hi
    have : j = 0 := by simpa using hj
    subst_vars; simp [BT.set, BT.get]
  | 0, BT.node _ _, _, _, _, h, _, _ => h.elim
  | _ + 1, BT.leaf _, _, _, _, h, _, _ => h.elim
  | d + 1, BT.node l r, i, j, v, h, hi, hj => by
    have hi2 : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    have hj2 : j / 2 < 2 ^ d := by rw [pow_succ] at hj; omega
    by_cases hpi : i % 2 = 0 <;> by_cases hpj : j % 2 = 0
    · simp only [BT.set, hpi, if_true, BT.get, hpj, get_set d l _ _ v h.1 hi2 hj2]
      by_cases e : i = j
      · simp [e]
      · have : i / 2 ≠ j / 2 := by omega
        simp [e, this]
    · simp only [BT.set, hpi, if_true, BT.get, hpj, if_false]
      have : i ≠ j := by omega
      simp [this]
    · simp only [BT.set, hpi, if_false, BT.get, hpj, if_true]
      have : i ≠ j := by omega
      simp [this]
    · simp only [BT.set, hpi, if_false, BT.get, hpj, get_set d r _ _ v h.2 hi2 hj2]
      by_cases e : i = j
      · simp [e]
      · have : i / 2 ≠ j / 2 := by omega
        simp [e, this]


def push (D : ℕ) (st : BT × ℕ) (c : ℕ) : BT × ℕ := (st.1.set D st.2 c, st.2 + 1)


def gateColT (N D : ℕ) (g : Gate) (t : BT) : ℕ :=
  match g.op with
  | GateOp.and => (g.inputs.map fun a => t.rd D a).foldr (· &&& ·) (mask N)
  | GateOp.or => (g.inputs.map fun a => t.rd D a).foldr (· ||| ·) 0
  | GateOp.not => mask N ^^^ (g.inputs.map fun a => t.rd D a).headD 0
  | _ => 0


def tcols (N D : ℕ) (C : Circuit) (n m : ℕ) : BT × ℕ :=
  C.gates.foldl (fun st g => push D st (gateColT N D g st.1)) ((inCols n m).foldl (push D) (BT.zeros D, 0))


def Inv (D : ℕ) (st : BT × ℕ) (cs : List ℕ) : Prop :=
  BT.WF D st.1 ∧ st.2 = cs.length ∧ ∀ j, st.1.rd D j = cs.getD j 0

theorem inv_push {D : ℕ} {st : BT × ℕ} {cs : List ℕ} (h : Inv D st cs) (c : ℕ) (hl : cs.length < 2 ^ D) :
    Inv D (push D st c) (cs ++ [c]) := by
  obtain ⟨hw, hn, hr⟩ := h
  refine ⟨wf_set D _ _ _ hw, by simp [push, hn], fun j => ?_⟩
  simp only [push, BT.rd]
  by_cases hj : j < 2 ^ D
  · rw [if_pos hj, get_set D _ _ _ _ hw (hn ▸ hl) hj]
    rcases lt_trichotomy j cs.length with h1 | h1 | h1
    · have : st.2 ≠ j := by omega
      rw [if_neg this, List.getD_append _ _ _ _ h1]
      have := hr j; simp only [BT.rd, if_pos hj] at this; exact this
    · subst h1; rw [if_pos hn]; simp
    · have : st.2 ≠ j := by omega
      rw [if_neg this, List.getD_eq_default _ _ (by simp; omega)]
      have := hr j; simp only [BT.rd, if_pos hj] at this
      rw [this, List.getD_eq_default _ _ (by omega)]
  · rw [if_neg hj, List.getD_eq_default _ _ (by simp; omega)]

theorem inv_inputs {D : ℕ} : ∀ (l : List ℕ) (st : BT × ℕ) (cs : List ℕ), Inv D st cs → cs.length + l.length ≤ 2 ^ D →
    Inv D (l.foldl (push D) st) (cs ++ l) := by
  intro l
  induction l with
  | nil => intro st cs h _; simpa using h
  | cons c l ih =>
    intro st cs h hl
    have := ih (push D st c) (cs ++ [c]) (inv_push h c (by simp at hl; omega)) (by simp at hl ⊢; omega)
    simpa using this

theorem gateColT_eq {N D : ℕ} {st : BT × ℕ} {cs : List ℕ} (h : Inv D st cs) (g : Gate) :
    gateColT N D g st.1 = gateCol N g cs := by
  have e : (g.inputs.map fun a => st.1.rd D a) = (g.inputs.map fun a => cs.getD a 0) :=
    List.map_congr_left (fun a _ => h.2.2 a)
  unfold gateColT gateCol
  rw [e] <;> cases g.op <;> rfl

theorem inv_gates {N D : ℕ} : ∀ (gs : List Gate) (st : BT × ℕ) (cs : List ℕ), Inv D st cs →
    cs.length + gs.length ≤ 2 ^ D →
    Inv D (gs.foldl (fun st g => push D st (gateColT N D g st.1)) st)
      (gs.foldl (fun cs g => cs ++ [gateCol N g cs]) cs) := by
  intro gs
  induction gs with
  | nil => intro st cs h _; exact h
  | cons g gs ih =>
    intro st cs h hl
    simp only [List.foldl_cons]
    rw [gateColT_eq h g]
    exact ih _ _ (inv_push h _ (by simp at hl; omega)) (by simp at hl ⊢; omega)


theorem tcols_eq_pcols {N D n m : ℕ} (C : Circuit) (hsz : n + m + C.gates.length ≤ 2 ^ D) (o : ℕ) :
    (tcols N D C n m).1.rd D o = (pcols N C n m).getD o 0 := by
  have h0 : Inv D (BT.zeros D, 0) [] := ⟨wf_zeros D, rfl, fun j => by simp [BT.rd, get_zeros]⟩
  have hin := inv_inputs (inCols n m) _ [] h0 (by simp [inCols]; omega)
  simp only [List.nil_append] at hin
  have := inv_gates (N := N) C.gates _ _ hin (by simp [inCols]; omega)
  exact this.2.2 o


theorem represents_of_tcols {n m N D : ℕ} (hN : n * m ≤ 2 ^ N) (C : Circuit) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ m) (hg : aonB C = true) (hsz : n + m + C.gates.length ≤ 2 ^ D)
    (h : ((tcols N D C n m).1.rd D C.output == tcol m rows) = true) :
    Represents (fun (u : Fin n) (v : Fin m) => (rows.getD u.val 0).testBit v.val) C := by
  rw [tcols_eq_pcols C hsz] at h
  exact represents_of_pcols hN C rows hrows hg h

end PEqualNP.Research.OneHot32Bound179.PromiseColTree

set_option maxRecDepth 4096 in
theorem PEqualNP.Research.OneHot32Bound179.exact179 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size = 179 ∧ PEqualNP.Represents.Represents (fun u v : Fin 32 => (([0xf2bc7573, 0x59092a9d, 0xc443c8c2, 0x1d58483a, 0x1b7982bb, 0xa8882290, 0x74d0fd25, 0x00041402, 0x6879a8a5, 0xd65a6f1a, 0x7455fba3, 0x24508c1a, 0x3050a010, 0x68658ad5, 0x10a00735, 0x5e55690e, 0x6ab804a4, 0x00b01458, 0xf447af40, 0x00b07351, 0xa88c2290, 0x40d9d7bc, 0x40241486, 0x54058082, 0x6891afb9, 0x50ddf79e, 0x553080be, 0x28c180f8, 0x6ac8ae9e, 0xa6860e80, 0x20508c18, 0x10f01050] : List ℕ).getD u.val 0).testBit v.val) C := by
  let codes : List (ℕ × ℕ × ℕ) := [
    (1,52,13),(1,25,21),(1,58,4),(1,39,9),(1,36,15),(1,10,6),(1,60,29),(1,41,3),(1,54,47),
    (1,44,28),(1,20,5),(1,72,0),(1,65,43),(1,61,25),(1,42,18),(1,75,69),(1,68,53),(1,35,2),
    (1,64,36),(1,62,0),(1,74,46),(1,51,2),(1,76,28),(1,37,4),(1,77,15),(1,63,26),(1,45,22),
    (1,23,10),(1,71,67),(1,55,1),(1,24,21),(1,88,55),(1,66,33),(1,30,11),(1,50,12),(1,40,27),
    (1,66,1),(1,48,14),(1,62,8),(1,73,64),(1,59,19),(1,83,34),(1,18,9),(1,28,47),(1,107,67),
    (1,108,68),(1,109,87),(1,26,27),(1,111,33),(1,112,35),(1,113,57),(1,114,94),(1,40,41),(1,116,42),
    (1,117,62),(1,94,106),(1,37,52),(1,120,59),(1,121,85),(1,122,91),(1,3,16),(1,124,39),(1,125,47),
    (1,126,96),(1,127,102),(1,27,78),(1,129,81),(1,130,82),(1,17,24),(1,132,38),(1,133,48),(1,134,97),
    (1,57,78),(1,136,91),(1,137,95),(1,0,16),(1,139,48),(1,140,50),(1,141,70),(1,61,76),(1,143,79),
    (1,46,97),(1,145,102),(1,146,103),(1,54,84),(1,148,86),(1,149,100),(1,68,69),(1,151,85),(1,152,92),
    (1,53,67),(1,154,74),(1,155,105),(1,8,16),(1,157,51),(1,158,89),(1,159,90),(1,17,31),(1,161,104),
    (1,162,105),(1,38,80),(1,164,93),(1,165,103),(1,14,19),(1,167,64),(1,168,96),(1,11,26),(1,170,32),
    (1,171,71),(1,172,80),(1,24,45),(1,174,84),(1,175,99),(1,95,104),(1,33,69),(1,178,73),(1,179,78),
    (1,180,98),(1,7,75),(1,182,77),(1,183,90),(1,31,92),(1,185,98),(1,10,20),(1,187,54),(1,188,70),
    (1,189,82),(1,3,43),(1,191,49),(1,192,89),(1,193,100),(1,56,70),(1,195,81),(1,196,106),(1,32,60),
    (1,198,65),(1,199,87),(1,200,99),(1,35,79),(1,202,101),(1,8,24),(1,204,34),(1,205,42),(1,206,93),
    (1,6,32),(1,208,45),(1,209,86),(1,210,101),(0,110,115),(0,118,119),(0,123,128),(0,131,135),(0,138,142),
    (0,144,147),(0,150,153),(0,156,160),(0,163,166),(0,169,173),(0,176,177),(0,181,184),(0,186,190),(0,194,197),
    (0,201,203),(0,207,211),(1,212,213),(1,214,215),(1,216,217),(1,218,219),(1,220,221),(1,222,223),(1,224,225),
    (1,226,227),(1,228,229),(1,230,231),(1,232,233),(1,234,235),(1,236,237),(1,238,239),(1,240,241)]
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨codes.map (fun (o,a,b) =>
    ⟨if o = 0 then .and else .or, [a,b]⟩), 242⟩
  refine ⟨C, PEqualNP.Research.OneHot32Bound179.Replay.monotone2B_sound ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · apply PEqualNP.Research.OneHot32Bound179.PromiseColTree.represents_of_tcols (N := 10) (D := 8) (by decide) C
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem PEqualNP.Research.OneHot32Bound179 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 32 => (([0xf2bc7573, 0x59092a9d, 0xc443c8c2, 0x1d58483a, 0x1b7982bb, 0xa8882290, 0x74d0fd25, 0x00041402, 0x6879a8a5, 0xd65a6f1a, 0x7455fba3, 0x24508c1a, 0x3050a010, 0x68658ad5, 0x10a00735, 0x5e55690e, 0x6ab804a4, 0x00b01458, 0xf447af40, 0x00b07351, 0xa88c2290, 0x40d9d7bc, 0x40241486, 0x54058082, 0x6891afb9, 0x50ddf79e, 0x553080be, 0x28c180f8, 0x6ac8ae9e, 0xa6860e80, 0x20508c18, 0x10f01050] : List ℕ).getD u.val 0).testBit v.val) 179 := by
  obtain ⟨C, hmono, hsize, hgraph⟩ := PEqualNP.Research.OneHot32Bound179.exact179
  exact ⟨C, hmono, hsize.le, hgraph⟩
