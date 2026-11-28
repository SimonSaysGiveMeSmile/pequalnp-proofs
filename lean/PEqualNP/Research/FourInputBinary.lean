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

def wireOptions (ws : List ℕ) : List ℕ :=
  ws.flatMap (fun a => ws.flatMap (fun b => [a &&& b, a ||| b]))

lemma mem_wireOptions {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (d : Bool) :
    op d a b ∈ wireOptions ws := by
  rw [wireOptions, List.mem_flatMap]
  refine ⟨a,ha, List.mem_flatMap.2 ⟨b,hb,?_⟩⟩
  cases d <;> simp [op]

def InvClosed (m : ℕ) (S : List ℕ) : Prop := ∀ x ∈ S, x ^^^ m ∈ S

lemma closed_extend {m : ℕ} {S : List ℕ} (cl : InvClosed m S) (y : ℕ) :
    InvClosed m (y :: (y ^^^ m) :: S) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · simp
  rcases List.mem_cons.1 hx with rfl | hx
  · simp [Nat.xor_assoc]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cl x hx))

def winPair (m T a b : ℕ) : Bool :=
  (a &&& b == T) || (a ||| b == T) || (a &&& b == T ^^^ m) || (a ||| b == T ^^^ m)

def oneMore (m T : ℕ) (S : List ℕ) : Bool :=
  S.any fun a => S.any fun b => winPair m T a b

lemma oneMore_hit {m T a b : ℕ} {S : List ℕ} (ha : a ∈ S) (hb : b ∈ S) (d : Bool)
    (hit : op d a b = T ∨ op d a b ^^^ m = T) : oneMore m T S = true := by
  have eq : op d a b = T ∨ op d a b = T ^^^ m := hit.imp_right fun h => by simp [← h]
  unfold oneMore
  refine List.any_eq_true.2 ⟨a,ha,List.any_eq_true.2 ⟨b,hb,?_⟩⟩
  rcases eq with eq | eq <;> cases d <;> simp_all [op,winPair]

def cleanWire (m y : ℕ) : ℕ := min y (y ^^^ m)
lemma cleanWire_cases (m y : ℕ) : cleanWire m y = y ∨ cleanWire m y = y ^^^ m := by
  unfold cleanWire
  rw [Nat.min_def]
  split <;> simp

def cleanOptions (m : ℕ) (S : List ℕ) :=
  ((wireOptions S).map (cleanWire m)).eraseDups

lemma cleanInOptions {m a b : ℕ} {S : List ℕ} (ha : a ∈ S) (hb : b ∈ S) (d : Bool) :
  cleanWire m (op d a b) ∈ cleanOptions m S := by
  simp only [cleanOptions,List.mem_eraseDups,List.mem_map]
  exact ⟨_,mem_wireOptions ha hb d,rfl⟩

def shortScan (m T : ℕ) : ℕ → List ℕ → Bool
  | 0, S => S.contains T
  | 1, S => S.contains T || oneMore m T S
  | k+2, S => S.contains T || (cleanOptions m S).any (fun y =>
      !S.contains y && shortScan m T (k+1) (y :: (y ^^^ m) :: S))

lemma shortScan_mem {m T : ℕ} {S : List ℕ} (h : T ∈ S) (k : ℕ) : shortScan m T k S = true := by
  cases k with
  | zero => simp [shortScan,h]
  | succ k => cases k <;> simp [shortScan,h]

lemma clean_covered {m y : ℕ} {S : List ℕ} (cl : InvClosed m S)
    (h : cleanWire m y ∈ S) : y ∈ S := by
  rcases cleanWire_cases m y with e | e <;> rw [e] at h
  · exact h
  · simpa using cl _ h

lemma clean_ext_mem (m y : ℕ) (S : List ℕ) :
    y ∈ cleanWire m y :: (cleanWire m y ^^^ m) :: S := by
  rcases cleanWire_cases m y with h | h <;> simp [h]

lemma Steps.projectShort {m T q u A} (st : Steps m T q u A) (rows : List ℕ) :
    ∀ (S : List ℕ) (k : ℕ), InvClosed (bitsAt rows m) S →
      (∀ x ∈ A, bitsAt rows x ∈ S) → q ≤ k + u → shortScan (bitsAt rows m) (bitsAt rows T) k S = true := by
  induction st with
  | done h => intro S k _ cover _; exact shortScan_mem (cover _ h) k
  | @un q u A a ha h ih =>
    intro S k cl cover cap
    apply ih S k cl _ (by omega)
    intro x hx
    rcases hx with rfl | hx
    · rw [bitsAt_xor]; exact cl _ (cover a ha)
    · exact cover _ hx
  | @bi q u A d a b ha hb h ih =>
    intro S k cl cover cap
    let mask := bitsAt rows m
    let v := op d (bitsAt rows a) (bitsAt rows b)
    let y := cleanWire mask v
    have ev : bitsAt rows (op d a b) = v := bitsAt_op _ _ _ _
    by_cases used : y ∈ S
    · apply ih S k cl _ (by omega)
      intro x hx
      rcases hx with rfl | hx
      · rw [ev]; exact clean_covered cl used
      · exact cover _ hx
    · have sign := h.signCount
      have cov : ∀ x ∈ insert (op d a b) A, bitsAt rows x ∈ y :: (y ^^^ mask) :: S := by
        intro x hx
        rcases hx with rfl | hx
        · rw [ev]; exact clean_ext_mem _ _ _
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cover x hx))
      cases k with
      | zero => omega
      | succ k =>
        have child := ih _ k (closed_extend cl y) cov (by omega)
        cases k with
        | zero =>
          simp only [shortScan,List.contains_iff_mem,List.mem_cons] at child
          simp only [shortScan,Bool.or_eq_true,List.contains_iff_mem]
          rcases child with e | e | e
          · right; apply oneMore_hit (cover _ ha) (cover _ hb) d
            rcases cleanWire_cases mask v with ee | ee <;> dsimp [y] at e <;> rw [ee] at e
            · exact Or.inl e.symm
            · exact Or.inr e.symm
          · right; apply oneMore_hit (cover _ ha) (cover _ hb) d
            rcases cleanWire_cases mask v with ee | ee <;> dsimp [y] at e <;> rw [ee] at e
            · exact Or.inr e.symm
            · exact Or.inl (by simpa [v,mask] using e.symm)
          · exact Or.inl e
        | succ k =>
          simp only [shortScan,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true]
          exact Or.inr ⟨y,cleanInOptions (cover _ ha) (cover _ hb) d, by simpa using used,child⟩

lemma shortScan_split {m T k : ℕ} {S cover : List ℕ} (hT : T ∉ S)
    (hc : (cleanOptions m S).all (fun y => S.contains y || cover.contains y) = true)
    (reject : ∀ y ∈ cover, shortScan m T (k+1) (y :: (y ^^^ m) :: S) = false) :
    shortScan m T (k+2) S = false := by
  simp only [shortScan, Bool.or_eq_false_iff, List.any_eq_false]
  constructor
  · simpa using hT
  · intro y hy hnew
    have cases := List.all_eq_true.1 hc y hy
    simp only [Bool.or_eq_true, List.contains_iff_mem] at cases
    rcases cases with old | h
    · simp [old] at hnew
    · simp [reject y h] at hnew

def smallBank : List Nat := [0, 255, 170, 85, 204, 51, 240, 15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first0 : shortScan 255 23 2 (3 :: (3 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first1 : shortScan 255 23 2 (5 :: (5 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first2 : shortScan 255 23 2 (10 :: (10 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first3 : shortScan 255 23 2 (12 :: (12 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first4 : shortScan 255 23 2 (17 :: (17 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first5 : shortScan 255 23 2 (34 :: (34 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first6 : shortScan 255 23 2 (48 :: (48 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first7 : shortScan 255 23 2 (63 :: (63 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first8 : shortScan 255 23 2 (68 :: (68 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first9 : shortScan 255 23 2 (80 :: (80 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first10 : shortScan 255 23 2 (95 :: (95 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first11 : shortScan 255 23 2 (119 :: (119 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem forbidsMajority : shortScan 255 23 3 smallBank = false := by
  apply shortScan_split (cover := [3, 5, 10, 12, 17, 34, 48, 63, 68, 80, 95, 119]) (by decide +kernel) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h | h | h | h | h | h | h | h | h
  · subst y; exact first0
  · subst y; exact first1
  · subst y; exact first2
  · subst y; exact first3
  · subst y; exact first4
  · subst y; exact first5
  · subst y; exact first6
  · subst y; exact first7
  · subst y; exact first8
  · subst y; exact first9
  · subst y; exact first10
  · subst y; exact first11
namespace FourInputs

def fourBank : List ℕ := [0,65535,43690,21845,52428,13107,61680,3855,65280,255]

lemma projectSteps {m T q u A} (h : Steps m T q u A) (rows : List ℕ) :
    Steps (bitsAt rows m) (bitsAt rows T) q u ((bitsAt rows) '' A) := by
  induction h with
  | done h => exact .done ⟨_,h,rfl⟩
  | @un q u A a ha st ih =>
    refine .un ⟨a,ha,rfl⟩ ?_
    simpa only [Set.image_insert_eq,bitsAt_xor] using ih
  | @bi q u A d a b ha hb st ih =>
    refine .bi (d := d) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ?_
    simpa only [Set.image_insert_eq,bitsAt_op] using ih

-- Before a gate reads the distinguished input, its value either agrees on
-- the two faces, or is constant on the chosen face.
abbrev Simple (r s : List ℕ) (w : ℕ) : Prop :=
  bitsAt r w = bitsAt s w ∨ bitsAt r w = 0 ∨ bitsAt r w = 255

def environment (r : List ℕ) (A : Set ℕ) : Set ℕ :=
  insert 0 (insert 255 ((bitsAt r) '' A))

lemma envInput {r : List ℕ} {A : Set ℕ} {w : ℕ} (hw : w ∈ A) :
    bitsAt r w ∈ environment r A := Or.inr (Or.inr ⟨w,hw,rfl⟩)

lemma envInsert (r : List ℕ) (A : Set ℕ) (w : ℕ) :
    environment r (insert w A) = insert (bitsAt r w) (environment r A) := by
  ext v
  simp only [environment, Set.image_insert_eq, Set.mem_insert_iff]
  tauto

lemma inRange (r : List ℕ) (x : ℕ) : bitsAt r x < 2^r.length := by
  induction r with
  | nil => simp [bitsAt]
  | cons i r ih => simpa only [bitsAt,List.length_cons,Nat.bit_lt_two_pow_succ_iff] using ih

lemma fixedOp {x v : ℕ} (hx : x = 0 ∨ x = 255) (hv : v < 2^8) (d : Bool) :
    op d x v = 0 ∨ op d x v = 255 ∨ op d x v = v := by
  have ha : 255 &&& v = v := by
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow hv
  have ho : 255 ||| v = 255 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.or_lt_two_pow (n := 8) (by decide) hv)) Nat.left_le_or
  rcases hx with rfl | rfl <;> cases d <;> simp [op,ha,ho]

lemma simpleNot {r s : List ℕ} {w : ℕ}
    (hr : bitsAt r 65535 = 255) (hs : bitsAt s 65535 = 255) (h : Simple r s w) :
    Simple r s (w ^^^ 65535) := by
  unfold Simple
  rw [bitsAt_xor,bitsAt_xor,hr,hs]
  rcases h with e | e | e
  · exact Or.inl (congrArg (fun x : ℕ => x ^^^ 255) e)
  · exact Or.inr (Or.inr (by rw [e]; decide))
  · exact Or.inr (Or.inl (by rw [e]; decide))

lemma collapse {r s : List ℕ} {A : Set ℕ} {a b : ℕ} {d : Bool}
    (length : r.length = 8) (ha : a ∈ A) (hb : b ∈ A)
    (sa : Simple r s a) (sb : Simple r s b) (critical : ¬ Simple r s (op d a b)) :
    bitsAt r (op d a b) ∈ environment r A := by
  have one {x y : ℕ} (hy : y ∈ A) (fixed : bitsAt r x = 0 ∨ bitsAt r x = 255) :
      op d (bitsAt r x) (bitsAt r y) ∈ environment r A := by
    have bound := inRange r y
    rw [length] at bound
    rcases fixedOp fixed bound d with h | h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (Or.inl rfl)
    · rw [h]; exact envInput hy
  rw [bitsAt_op]
  rcases sa with same | fixed
  · rcases sb with sameB | fixedB
    · exact False.elim (critical (Or.inl (by rw [bitsAt_op,bitsAt_op,same,sameB])))
    · rw [op_comm]
      exact one ha fixedB
  · exact one hb fixed

-- Delete the first binary gate whose value distinguishes the two faces and
-- is nonconstant on the selected face. All preceding NOT gates are preserved.
lemma deleteGate {r s : List ℕ} {T q u : ℕ} {A : Set ℕ}
    (length : r.length = 8) (hr : bitsAt r 65535 = 255) (hs : bitsAt s 65535 = 255)
    (target : ¬ Simple r s T) (proof : Steps 65535 T q u A) :
    (∀ w ∈ A, Simple r s w) →
    ∃ j, j + 1 = q ∧ Steps 255 (bitsAt r T) j u (environment r A) := by
  induction proof with
  | done h => intro raw; exact (target (raw _ h)).elim
  | @un q u A a ha follow ih =>
    intro raw
    obtain ⟨j,hj,rest⟩ := ih (by
      rintro w (rfl | hw)
      · exact simpleNot hr hs (raw _ ha)
      · exact raw w hw)
    rw [envInsert,bitsAt_xor,hr] at rest
    exact ⟨j+1,by omega,.un (envInput ha) rest⟩
  | @bi q u A d a b ha hb follow ih =>
    intro raw
    by_cases still : Simple r s (op d a b)
    · obtain ⟨j,hj,rest⟩ := ih (by
        rintro w (rfl | hw)
        · exact still
        · exact raw w hw)
      rw [envInsert,bitsAt_op] at rest
      exact ⟨j+1,by omega,.bi (d := d) (envInput ha) (envInput hb) rest⟩
    · have saved := collapse length ha hb (raw _ ha) (raw _ hb) still
      have rest := projectSteps follow r
      rw [hr,Set.image_insert_eq] at rest
      refine ⟨q,rfl,rest.widen ?_⟩
      intro w hw
      rcases hw with rfl | hw
      · exact saved
      · exact Or.inr (Or.inr hw)

abbrev Good (T : ℕ) (r s : List ℕ) : Prop :=
  r.length = 8 ∧ bitsAt r 65535 = 255 ∧ bitsAt s 65535 = 255 ∧
  bitsAt r T = 23 ∧ ¬ Simple r s T ∧
  ∀ w ∈ fourBank, Simple r s w ∧ bitsAt r w ∈ smallBank

-- The preceding structural lemma reduces every target in this list to the
-- same checked three-input majority obstruction after deleting one gate.
def hardFunctions : List ℕ := [23, 279, 283, 287, 319, 447, 895, 1919, 6015, 6079, 6143]

lemma face23 : Good 23 [0, 1, 2, 3, 4, 5, 6, 7] [8, 9, 10, 11, 12, 13, 14, 15] := by decide +kernel
lemma face279 : Good 279 [0, 2, 4, 6, 8, 10, 12, 14] [1, 3, 5, 7, 9, 11, 13, 15] := by decide +kernel
lemma face283 : Good 283 [0, 1, 4, 5, 8, 9, 12, 13] [2, 3, 6, 7, 10, 11, 14, 15] := by decide +kernel
lemma face287 : Good 287 [0, 2, 4, 6, 8, 10, 12, 14] [1, 3, 5, 7, 9, 11, 13, 15] := by decide +kernel
lemma face319 : Good 319 [0, 2, 4, 6, 8, 10, 12, 14] [1, 3, 5, 7, 9, 11, 13, 15] := by decide +kernel
lemma face447 : Good 447 [0, 2, 4, 6, 8, 10, 12, 14] [1, 3, 5, 7, 9, 11, 13, 15] := by decide +kernel
lemma face895 : Good 895 [1, 3, 5, 7, 9, 11, 13, 15] [0, 2, 4, 6, 8, 10, 12, 14] := by decide +kernel
lemma face1919 : Good 1919 [1, 3, 5, 7, 9, 11, 13, 15] [0, 2, 4, 6, 8, 10, 12, 14] := by decide +kernel
lemma face6015 : Good 6015 [1, 3, 5, 7, 9, 11, 13, 15] [0, 2, 4, 6, 8, 10, 12, 14] := by decide +kernel
lemma face6079 : Good 6079 [8, 9, 10, 11, 12, 13, 14, 15] [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel
lemma face6143 : Good 6143 [8, 9, 10, 11, 12, 13, 14, 15] [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel

lemma hasFace {T : ℕ} (h : T ∈ hardFunctions) : ∃ r s, Good T r s := by
  simp only [hardFunctions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,face23⟩
  · exact ⟨_,_,face279⟩
  · exact ⟨_,_,face283⟩
  · exact ⟨_,_,face287⟩
  · exact ⟨_,_,face319⟩
  · exact ⟨_,_,face447⟩
  · exact ⟨_,_,face895⟩
  · exact ⟨_,_,face1919⟩
  · exact ⟨_,_,face6015⟩
  · exact ⟨_,_,face6079⟩
  · exact ⟨_,_,face6143⟩

def idRows : List ℕ := [0,1,2,3,4,5,6,7]

theorem needsFive {T q u A} (hT : T ∈ hardFunctions) (st : Steps 65535 T q u A)
    (cover : ∀ w ∈ A, w ∈ fourBank) : 5+u ≤ q := by
  obtain ⟨r,s,length,rm,sm,rt,critical,raw⟩ := hasFace hT
  obtain ⟨j,hj,rest⟩ := deleteGate length rm sm critical st (fun w hw => (raw w (cover w hw)).1)
  rw [rt] at rest
  have small : ∀ v ∈ environment r A, v ∈ smallBank := by
    rintro v (rfl | rfl | ⟨w,hw,rfl⟩)
    · decide
    · decide
    · exact (raw w (cover w hw)).2
  have im : bitsAt idRows 255 = 255 := by decide
  have it : bitsAt idRows 23 = 23 := by decide
  have keep : smallBank.all (fun w => smallBank.contains (bitsAt idRows w)) = true := by decide
  have closed : InvClosed (bitsAt idRows 255) smallBank := by
    rw [im]
    have ok : smallBank.all (fun w => smallBank.contains (w ^^^ 255)) = true := by decide
    exact fun w hw => List.contains_iff_mem.1 (List.all_eq_true.1 ok w hw)
  by_contra tooSmall
  have hit := Steps.projectShort rest idRows smallBank 3 closed (fun w hw =>
    List.contains_iff_mem.1 (List.all_eq_true.1 keep w (small w hw))) (by omega)
  have yes : shortScan 255 23 3 smallBank = true := by simpa only [im,it] using hit
  exact Bool.noConfusion (forbidsMajority.symm.trans yes)

end FourInputs

end InversionFree
end PEqualNP.Research.FourInputBinary
