import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_meta_119917

open PEqualNP.UniformTemplate

def triple3 : Fin 32 → Nat := ![0, 67117057, 4588304, 71705361, 9503816, 76620873, 14092120, 81209177, 50352134, 117469191, 54940438, 122057495, 59855950, 126973007, 64444254, 131561311, 2656416, 69773473, 7244720, 74361777, 12160232, 79277289, 16748536, 83865593, 53008550, 120125607, 57596854, 124713911, 62512366, 129629423, 67100670, 134217727]

def triple4 : Fin 32 → Nat := ![0, 9223376434903384065, 297659931820131360, 9521036366723515425, 614812010508587280, 9838188445411971345, 912471942328718640, 10135848377232102705, 8070462626889465870, 17293839061792849935, 8368122558709597230, 17591498993612981295, 8685274637398053150, 17908651072301437215, 8982934569218184510, 18206311004121568575, 240433069587983040, 9463809504491367105, 538093001408114400, 9761469436311498465, 855245080096570320, 10078621514999954385, 1152905011916701680, 10376281446820085745, 8310895696477448910, 17534272131380832975, 8608555628297580270, 17831932063200964335, 8925707706986036190, 18149084141889420255, 9223367638806167550, 18446744073709551615]

def projected : Fin 3 → Fin 32 → Fin 32 := ![![0, 9, 22, 31, 22, 31, 22, 31, 9, 9, 31, 31, 31, 31, 31, 31, 22, 31, 22, 31, 22, 31, 22, 31, 31, 31, 31, 31, 31, 31, 31, 31], ![0, 5, 26, 31, 5, 5, 31, 31, 26, 31, 26, 31, 31, 31, 31, 31, 26, 31, 26, 31, 31, 31, 31, 31, 26, 31, 26, 31, 31, 31, 31, 31], ![0, 3, 3, 3, 28, 31, 31, 31, 28, 31, 31, 31, 28, 31, 31, 31, 28, 31, 31, 31, 28, 31, 31, 31, 28, 31, 31, 31, 28, 31, 31, 31]]

abbrev Related (x y : Nat) := ∃ j : Fin 32, x = triple3 j ∧ y = triple4 j

theorem zeroRelated : Related 0 0 := ⟨0, rfl, rfl⟩

set_option maxRecDepth 8000 in
theorem edgeTables : ∀ a b : Fin 3, Related
    (evalRule 3 3 7 [] [] (.E (a.val+1) (b.val+1)))
    (evalRule 4 3 63 [] [] (.E (a.val+1) (b.val+1))) := by decide +kernel

set_option maxRecDepth 8000 in
theorem equalTables : ∀ a b : Fin 3, Related
    (evalRule 3 3 7 [] [] (.eq (a.val+1) (b.val+1)))
    (evalRule 4 3 63 [] [] (.eq (a.val+1) (b.val+1))) := by decide +kernel

def conjunction (a b : Fin 32) : Fin 32 := Fin.ofNat 32 (a.val &&& b.val)

def disjunction (a b : Fin 32) : Fin 32 := Fin.ofNat 32 (a.val ||| b.val)

def negation (a : Fin 32) : Fin 32 := Fin.ofNat 32 (31 ^^^ a.val)

set_option maxRecDepth 16000 in
theorem andTables : ∀ a b : Fin 32,
    (triple3 a &&& triple3 b) = triple3 (conjunction a b) ∧
    (triple4 a &&& triple4 b) = triple4 (conjunction a b) := by decide +kernel

set_option maxRecDepth 16000 in
theorem orTables : ∀ a b : Fin 32,
    (triple3 a ||| triple3 b) = triple3 (disjunction a b) ∧
    (triple4 a ||| triple4 b) = triple4 (disjunction a b) := by decide +kernel

theorem notTables : ∀ a : Fin 32,
    ((2^(3^3)-1) ^^^ triple3 a) = triple3 (negation a) ∧
    ((2^(4^3)-1) ^^^ triple4 a) = triple4 (negation a) := by decide +kernel

def project (n pos mask : Nat) :=
  maskOf (n^3) (fun t => (List.range n).any fun v => Nat.testBit mask (setDig n t pos v))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem projectionTables : ∀ a : Fin 3, ∀ j : Fin 32,
    project 3 (a.val+1) (triple3 j) = triple3 (projected a j) ∧
    project 4 (a.val+1) (triple4 j) = triple4 (projected a j) := by decide +kernel

theorem fullTables : ∀ j : Fin 32,
    (triple3 j == 2^(3^3)-1) = (triple4 j == 2^(4^3)-1) := by decide +kernel

def allowed : Rule → Prop
  | .E a b | .eq a b => (1 ≤ a ∧ a ≤ 3) ∧ (1 ≤ b ∧ b ≤ 3)
  | .lt _ _ | .prev _ => False
  | .ex a _ => 1 ≤ a ∧ a ≤ 3
  | _ => True

theorem coordinate (a : Nat) (h : 1 ≤ a ∧ a ≤ 3) : ∃ b : Fin 3, a = b.val + 1 := by
  refine ⟨⟨a-1, by omega⟩, ?_⟩
  dsimp
  omega

theorem getRelated {xs ys : List Nat} (h : List.Forall₂ Related xs ys) (i : Nat) :
    Related (xs.getD i 0) (ys.getD i 0) := by
  induction h generalizing i with
  | nil => exact zeroRelated
  | cons h hs ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih i

theorem evalRelated (r : Rule) (hr : allowed r) (p q xs ys : List Nat)
    (hs : List.Forall₂ Related xs ys) :
    Related (evalRule 3 3 7 p xs r) (evalRule 4 3 63 q ys r) := by
  have get (i : Nat) : Related (getRel xs i) (getRel ys i) := getRelated hs (i-1)
  cases r with
  | E a b =>
    obtain ⟨i, rfl⟩ := coordinate a hr.1
    obtain ⟨j, rfl⟩ := coordinate b hr.2
    exact edgeTables i j
  | eq a b =>
    obtain ⟨i, rfl⟩ := coordinate a hr.1
    obtain ⟨j, rfl⟩ := coordinate b hr.2
    exact equalTables i j
  | lt a b => exact False.elim hr
  | prev i => exact False.elim hr
  | and i k =>
    obtain ⟨a, ha, ha'⟩ := get i
    obtain ⟨b, hb, hb'⟩ := get k
    refine ⟨conjunction a b,?_⟩
    simpa only [evalRule, ha, ha', hb, hb'] using andTables a b
  | or i k =>
    obtain ⟨a, ha, ha'⟩ := get i
    obtain ⟨b, hb, hb'⟩ := get k
    refine ⟨disjunction a b,?_⟩
    simpa only [evalRule, ha, ha', hb, hb'] using orTables a b
  | not i =>
    obtain ⟨a, ha, ha'⟩ := get i
    refine ⟨negation a,?_⟩
    simpa only [evalRule, ha, ha'] using notTables a
  | ex pos i =>
    obtain ⟨a, rfl⟩ := coordinate pos hr
    obtain ⟨j, hj, hj'⟩ := get i
    refine ⟨projected a j,?_⟩
    change project 3 (a.val+1) (getRel xs i) = _ ∧ project 4 (a.val+1) (getRel ys i) = _
    rw [hj,hj']
    exact projectionTables a j

theorem extend {xs ys : List Nat} {x y : Nat} (h : List.Forall₂ Related xs ys)
    (hxy : Related x y) : List.Forall₂ Related (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons h hs ih => exact .cons h ih

theorem rounds (rs : List Rule) (d j : Nat) (p q xs ys : List Nat)
    (wf : wfAux 3 d false j rs = true) (hp : ∀ i, Rule.prev i ∉ rs)
    (aligned : List.Forall₂ Related xs ys) :
    List.Forall₂ Related
      (rs.foldl (fun vs r => vs ++ [evalRule 3 3 7 p vs r]) xs)
      (rs.foldl (fun vs r => vs ++ [evalRule 4 3 63 q vs r]) ys) := by
  induction rs generalizing j xs ys with
  | nil => exact aligned
  | cons r rs ih =>
    have rest : wfAux 3 d false (j+1) rs = true := by
      cases r <;> simp only [wfAux, Bool.and_eq_true] at wf <;> exact wf.2
    have h : allowed r := by
      cases r with
      | prev i => exact hp i (by simp)
      | lt a b => simp [wfAux] at wf
      | E a b => simp [wfAux] at wf; exact wf.1
      | eq a b => simp [wfAux] at wf; exact wf.1
      | ex a i => simp [wfAux] at wf; exact wf.1.1
      | and i k => trivial
      | or i k => trivial
      | not i => trivial
    have hp' : ∀ i, Rule.prev i ∉ rs := fun i hi => hp i (List.mem_cons_of_mem _ hi)
    exact ih (j+1) _ _ rest hp' (extend aligned (evalRelated r h p q xs ys aligned))

theorem lastRound (n m : Nat) (rs : List Rule) (k : Nat) (s : List Nat) :
    ∃ p, iter n 3 m rs (k+1) s = round n 3 m rs p := by
  induction k generalizing s with
  | zero => exact ⟨s,rfl⟩
  | succ k ih => exact ih (round n 3 m rs s)

theorem sameAnswer (rs : List Rule) (wf : WellFormed 3 false rs = true)
    (hp : ∀ i, Rule.prev i ∉ rs) : answer 3 3 7 rs = answer 4 3 63 rs := by
  have hw : wfAux 3 rs.length false 0 rs = true := by
    simp only [WellFormed, Bool.and_eq_true] at wf
    exact wf.2
  have len : 0 < rs.length := by cases rs <;> simp_all [WellFormed]
  obtain ⟨k,hk⟩ : ∃ k, rs.length * 3^3 = k+1 := ⟨rs.length*27-1,by norm_num; omega⟩
  obtain ⟨l,hl⟩ : ∃ l, rs.length * 4^3 = l+1 := ⟨rs.length*64-1,by norm_num; omega⟩
  unfold answer
  rw [hk,hl]
  obtain ⟨p,h⟩ := lastRound 3 7 rs k (rs.map fun _ => 0)
  obtain ⟨q,h'⟩ := lastRound 4 63 rs l (rs.map fun _ => 0)
  rw [h,h']
  have paired := rounds rs rs.length 0 p q [] [] hw hp .nil
  obtain ⟨z,hz,hz'⟩ := getRelated paired (rs.length-1)
  change (getRel (round 3 3 7 rs p) rs.length == _) = (getRel (round 4 3 63 rs q) rs.length == _)
  change getRel (round 3 3 7 rs p) rs.length = _ at hz
  change getRel (round 4 3 63 rs q) rs.length = _ at hz'
  rw [hz,hz']
  exact fullTables z

theorem correctOn {N : Nat} {rs : List Rule} (hh : rightTo N 3 rs = true)
    (k m : Nat) (hk : k < N) (hm : m < 2^((k+1)*((k+1)-1)/2)) :
    answer (k+1) 3 m rs = threeCol (k+1) m := by
  have hx := List.all_eq_true.mp hh k (List.mem_range.mpr hk)
  exact beq_iff_eq.mp (List.all_eq_true.mp hx m (List.mem_range.mpr hm))

end PEqualNP.Outside.L_meta_119917

open PEqualNP.Outside.L_meta_119917 in
theorem PEqualNP.Outside.L_meta_119917 : ∀ N : Nat, 4 ≤ N → ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ (∀ i : Nat, PEqualNP.UniformTemplate.Rule.prev i ∉ rules) ∧ PEqualNP.UniformTemplate.rightTo N 3 rules = true := by
  intro N hN h
  obtain ⟨rs,wf,hp,correct⟩ := h
  have ha := correctOn correct 2 7 (by omega) (by decide)
  have hb := correctOn correct 3 63 (by omega) (by decide)
  have h3 : PEqualNP.UniformTemplate.threeCol 3 7 = true := by decide +kernel
  have h4 : PEqualNP.UniformTemplate.threeCol 4 63 = false := by decide +kernel
  have bad := sameAnswer rs wf hp
  rw [ha,hb,h3,h4] at bad
  contradiction
