import PEqualNP.Defs

-- TSGut (#56494) supplied the projection and signed-gate search.
-- A signed permutation sends each of the 24 first useful gates to the same case.
namespace PEqualNP.Research.FourInputBinary

def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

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

namespace FourInputs

def safeWire (m : ℕ) (bad : ℕ → Bool) (w : ℕ) : Bool :=
  !(bad w) && !(bad (w ^^^ m))

def safePairs (m : ℕ) (bad : ℕ → Bool) (S : List ℕ) : Bool :=
  S.all fun a => S.all fun b =>
    safeWire m bad (a &&& b) && safeWire m bad (a ||| b)

def safeScan (m : ℕ) (bad : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => S.all fun w => !(bad w)
  | 1, S => (S.all fun w => !(bad w)) && safePairs m bad S
  | k+2, S =>
    (S.all fun w => !(bad w)) && (cleanOptions m S).all (fun y =>
      S.contains y || safeScan m bad (k+1) (y :: (y ^^^ m) :: S))

lemma safeAbsent {bad : ℕ → Bool} {S : List ℕ} {T : ℕ}
    (h : (S.all fun w => !(bad w)) = true) (ht : bad T = true) : S.contains T = false := by
  cases hw : S.contains T with
  | false => rfl
  | true =>
    have hh := List.all_eq_true.1 h T (List.contains_iff_mem.1 hw)
    simp [ht] at hh

lemma safeNe {m w T : ℕ} {bad : ℕ → Bool} (h : safeWire m bad w = true)
    (ht : bad T = true) : w ≠ T ∧ w ≠ T ^^^ m := by
  constructor
  · intro hw
    simp [safeWire, hw, ht] at h
  · intro hw
    simp [safeWire, hw, Nat.xor_assoc, ht] at h

lemma safeOne {m T : ℕ} {bad : ℕ → Bool} {S : List ℕ}
    (h : safePairs m bad S = true) (ht : bad T = true) : oneMore m T S = false := by
  cases h1 : oneMore m T S with
  | false => rfl
  | true =>
    unfold oneMore at h1
    obtain ⟨a,ha,inner⟩ := List.any_eq_true.1 h1
    obtain ⟨b,hb,hit⟩ := List.any_eq_true.1 inner
    have xy := Bool.and_eq_true_iff.mp (List.all_eq_true.1 (List.all_eq_true.1 h a ha) b hb)
    obtain ⟨an,ac⟩ := safeNe xy.1 ht
    obtain ⟨on0,oc⟩ := safeNe xy.2 ht
    simp [winPair,an,ac,on0,oc] at hit

lemma safeShort {m T : ℕ} {bad : ℕ → Bool} (ht : bad T = true) :
    ∀ (k : ℕ) (S : List ℕ), safeScan m bad k S = true → shortScan m T k S = false
  | 0, S, h => safeAbsent h ht
  | 1, S, h => by
    obtain ⟨hw,hp⟩ := Bool.and_eq_true_iff.mp h
    simp only [shortScan, safeAbsent hw ht, safeOne hp ht, Bool.or_self]
  | k+2, S, h => by
    obtain ⟨hw,hc⟩ := Bool.and_eq_true_iff.mp h
    simp only [shortScan, safeAbsent hw ht, Bool.false_or, List.any_eq_false]
    intro y hy
    have hh := Bool.or_eq_true_iff.mp (List.all_eq_true.1 hc y hy)
    intro hit
    obtain ⟨fresh, found⟩ := Bool.and_eq_true_iff.mp hit
    rcases hh with old | rest
    · exact (show y ∉ S by simpa using fresh) (List.contains_iff_mem.1 old)
    · rw [safeShort ht (k+1) _ rest] at found
      contradiction

lemma cutSafe {m k : ℕ} {bad : ℕ → Bool} {S cover : List ℕ}
    (hw : (S.all fun w => !(bad w)) = true)
    (hc : (cleanOptions m S).all (fun y => S.contains y || cover.contains y) = true)
    (child : ∀ y ∈ cover, safeScan m bad (k+1) (y :: (y ^^^ m) :: S) = true) :
    safeScan m bad (k+2) S = true := by
  refine Bool.and_eq_true_iff.mpr ⟨hw,List.all_eq_true.2 (fun y hy => ?_)⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.1 hc y hy) with old | new
  · exact Bool.or_eq_true_iff.mpr (Or.inl old)
  · exact Bool.or_eq_true_iff.mpr (Or.inr (child _ (List.contains_iff_mem.1 new)))

def fourBank : List ℕ := [0, 65535, 43690, 21845, 52428, 13107, 61680, 3855, 65280, 255]
def normBank : List ℕ := 15 :: (15 ^^^ 65535) :: fourBank
def normData : List (ℕ × List ℕ) := [(15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]), (51,[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15]), (85,[0, 2, 4, 6, 1, 3, 5, 7, 8, 10, 12, 14, 9, 11, 13, 15]), (170,[1, 3, 5, 7, 0, 2, 4, 6, 9, 11, 13, 15, 8, 10, 12, 14]), (204,[2, 3, 6, 7, 0, 1, 4, 5, 10, 11, 14, 15, 8, 9, 12, 13]), (240,[4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]), (771,[0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15]), (1285,[0, 2, 8, 10, 1, 3, 9, 11, 4, 6, 12, 14, 5, 7, 13, 15]), (2570,[1, 3, 9, 11, 0, 2, 8, 10, 5, 7, 13, 15, 4, 6, 12, 14]), (3084,[2, 3, 10, 11, 0, 1, 8, 9, 6, 7, 14, 15, 4, 5, 12, 13]), (3840,[8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]), (4095,[12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3]), (4369,[0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15]), (8738,[1, 5, 9, 13, 0, 4, 8, 12, 3, 7, 11, 15, 2, 6, 10, 14]), (12336,[4, 5, 12, 13, 6, 7, 14, 15, 0, 1, 8, 9, 2, 3, 10, 11]), (13056,[8, 9, 12, 13, 10, 11, 14, 15, 0, 1, 4, 5, 2, 3, 6, 7]), (13311,[10, 11, 14, 15, 8, 9, 12, 13, 2, 3, 6, 7, 0, 1, 4, 5]), (16191,[6, 7, 14, 15, 4, 5, 12, 13, 2, 3, 10, 11, 0, 1, 8, 9]), (17476,[2, 6, 10, 14, 3, 7, 11, 15, 0, 4, 8, 12, 1, 5, 9, 13]), (20560,[4, 6, 12, 14, 5, 7, 13, 15, 0, 2, 8, 10, 1, 3, 9, 11]), (21760,[8, 10, 12, 14, 9, 11, 13, 15, 0, 2, 4, 6, 1, 3, 5, 7]), (22015,[9, 11, 13, 15, 8, 10, 12, 14, 1, 3, 5, 7, 0, 2, 4, 6]), (24415,[5, 7, 13, 15, 4, 6, 12, 14, 1, 3, 9, 11, 0, 2, 8, 10]), (30583,[3, 7, 11, 15, 2, 6, 10, 14, 1, 5, 9, 13, 0, 4, 8, 12])]
def forbiddenBlocks : Array ℕ := #[0x20000000000000000000000800000, 0x800000000000008000000000000000808a00000000000088a0808088880000, 0x80000000000000, 0x80000000000000000080000000000000, 0x0, 0x0, 0x0, 0x800000000000000080000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x88e000000000000000a000000000000808e0000000800000082000000800000, 0x800000000000000000000000000000800a00000008000000a0000000800000, 0x0, 0x80000000000000800000000000000080880000000000008080000000000002, 0x0, 0x0, 0x0, 0x8080000000000000800000000000000080800000000000000000000000030003, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x2, 0x80000000000000000000000000000, 0x0, 0x0, 0x80000000000000000080000000000000, 0x0, 0x0, 0x0, 0x80000000000000000000000000000002, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x2, 0x80000000000000000000000000000000080000000000000000000000000000, 0x888000000000000000000000000000080880000000000000080000000010000, 0x80000000000000000000000000000000080000000000000000000000000000, 0x0, 0x0, 0x80800000000000000000000000020002, 0x0, 0x800000000000000000020008000b000e, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x80002, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x80000000000000000000000000000000800000000000000000000000030000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x880000000000000000000000000000000000000000000000000000000000000, 0x8880000000000000000000000000000080800000000000000000000000030003, 0x80000000000000000000000000000000000000000000000000000000010000, 0x800000000000000000000000000000000000000000000000070001000b0002, 0x0, 0x0, 0x0, 0x20000000800000022000000890002, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x200000000000000a20088008b008a, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x10000, 0x0, 0x10000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x880082, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x10000, 0x10000, 0x2000000010000, 0x0, 0x0, 0x0, 0xf00000008000000070000008b0002, 0x0, 0x0, 0x0, 0x30000000000000002000000010000, 0x0, 0x0, 0x0, 0x20000000000000000000000800000]
def forbidden (x : ℕ) : Bool := (forbiddenBlocks.getD (x/256) 0).testBit (x%256)
def normalizes (p : ℕ × List ℕ) : Bool :=
  (bitsAt p.2 65535 == 65535) &&
  fourBank.all (fun w => normBank.contains (bitsAt p.2 w)) &&
  normBank.contains (bitsAt p.2 p.1) && normBank.contains (bitsAt p.2 (p.1 ^^^ 65535))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allNormal : normData.all normalizes = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allRoots : (cleanOptions 65535 fourBank).all
    (fun w => fourBank.contains w || normData.any (fun p => p.1 == w)) = true := by decide +kernel

def targetOK (T : ℕ) : Bool :=
  !(fourBank.contains T) && normData.all (fun p => forbidden (bitsAt p.2 T))

lemma closedFour : InvClosed 65535 fourBank := by
  have good : fourBank.all (fun w => fourBank.contains (w ^^^ 65535)) = true := by decide +kernel
  exact fun w hw => List.contains_iff_mem.1 (List.all_eq_true.1 good w hw)

lemma closedNorm : InvClosed 65535 normBank :=
  closed_extend closedFour 15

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

lemma noFourSteps (branch : safeScan 65535 forbidden 3 normBank = true) {T q u A} (st : Steps 65535 T q u A) (ht : targetOK T = true) :
    (∀ w ∈ A, w ∈ fourBank) → q ≤ 4+u → False := by
  induction st with
  | done hit =>
    intro cover _
    have hnot : T ∉ fourBank := by simpa using (Bool.and_eq_true_iff.mp ht).1
    exact hnot (cover _ hit)
  | un ha _ ih =>
    intro cover cap
    apply ih ?_ (by omega)
    intro w hw
    rcases hw with rfl | hw
    · exact closedFour _ (cover _ ha)
    · exact cover _ hw
  | @bi q u S d a b ha hb follow ih =>
    intro cover cap
    let w := op d a b
    let y := cleanWire 65535 w
    have hy : y ∈ cleanOptions 65535 fourBank := cleanInOptions (cover _ ha) (cover _ hb) d
    by_cases old : y ∈ fourBank
    · have oldWire : w ∈ fourBank := clean_covered closedFour old
      apply ih ?_ (by omega)
      intro v hv
      rcases hv with rfl | hv
      · exact oldWire
      · exact cover _ hv
    · have choices := List.all_eq_true.1 allRoots y hy
      rcases Bool.or_eq_true_iff.mp choices with known | pick
      · exact (old (List.contains_iff_mem.1 known)).elim
      obtain ⟨p,hp,align⟩ := List.any_eq_true.1 pick
      have eqy : p.1 = y := beq_iff_eq.1 align
      have props := List.all_eq_true.1 allNormal p hp
      simp only [normalizes,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at props
      obtain ⟨⟨⟨hmask,hraw⟩,hy0⟩,hy1⟩ := props
      have hcl : InvClosed (bitsAt p.2 65535) normBank := by rw [hmask]; exact closedNorm
      have hcover : ∀ v ∈ insert (op d a b) S, bitsAt p.2 v ∈ normBank := by
        intro v hv
        rcases hv with rfl | hv
        · change bitsAt p.2 w ∈ normBank
          rcases cleanWire_cases 65535 w with he | he
          · have eqw : p.1 = w := eqy.trans he
            simpa only [eqw] using hy0
          · have eqw : p.1 ^^^ 65535 = w := by
              rw [eqy]
              change cleanWire 65535 w ^^^ 65535 = w
              rw [he]
              simp [Nat.xor_assoc]
            simpa only [eqw] using hy1
        · exact hraw _ (cover v hv)
      have reach := Steps.projectShort follow p.2 normBank 3 hcl hcover (by omega)
      have badT := List.all_eq_true.1 (Bool.and_eq_true_iff.mp ht).2 p hp
      have excluded := safeShort badT 3 normBank branch
      rw [hmask] at reach
      rw [excluded] at reach
      cases reach

def hardFunctions : List ℕ := [23, 279, 283, 287, 303, 319, 383, 447, 895, 1919, 1983, 6015, 6079, 6143]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hardOK : hardFunctions.all targetOK = true := by decide +kernel

-- Evaluate the remaining two gate choices independently for each second wire.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second0 : safeScan 65535 forbidden 2 (3 :: (3 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second1 : safeScan 65535 forbidden 2 (5 :: (5 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second2 : safeScan 65535 forbidden 2 (10 :: (10 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second3 : safeScan 65535 forbidden 2 (12 :: (12 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second4 : safeScan 65535 forbidden 2 (51 :: (51 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second5 : safeScan 65535 forbidden 2 (85 :: (85 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second6 : safeScan 65535 forbidden 2 (170 :: (170 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second7 : safeScan 65535 forbidden 2 (204 :: (204 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second8 : safeScan 65535 forbidden 2 (240 :: (240 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second9 : safeScan 65535 forbidden 2 (771 :: (771 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second10 : safeScan 65535 forbidden 2 (1285 :: (1285 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second11 : safeScan 65535 forbidden 2 (2570 :: (2570 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second12 : safeScan 65535 forbidden 2 (3084 :: (3084 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second13 : safeScan 65535 forbidden 2 (3840 :: (3840 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second14 : safeScan 65535 forbidden 2 (4095 :: (4095 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second15 : safeScan 65535 forbidden 2 (4369 :: (4369 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second16 : safeScan 65535 forbidden 2 (8738 :: (8738 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second17 : safeScan 65535 forbidden 2 (12336 :: (12336 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second18 : safeScan 65535 forbidden 2 (13056 :: (13056 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second19 : safeScan 65535 forbidden 2 (13104 :: (13104 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second20 : safeScan 65535 forbidden 2 (13119 :: (13119 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second21 : safeScan 65535 forbidden 2 (13311 :: (13311 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second22 : safeScan 65535 forbidden 2 (16191 :: (16191 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second23 : safeScan 65535 forbidden 2 (17476 :: (17476 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second24 : safeScan 65535 forbidden 2 (20560 :: (20560 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second25 : safeScan 65535 forbidden 2 (21760 :: (21760 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second26 : safeScan 65535 forbidden 2 (21840 :: (21840 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second27 : safeScan 65535 forbidden 2 (21855 :: (21855 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second28 : safeScan 65535 forbidden 2 (22015 :: (22015 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second29 : safeScan 65535 forbidden 2 (24415 :: (24415 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma second30 : safeScan 65535 forbidden 2 (30583 :: (30583 ^^^ 65535) :: normBank) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem canonicalBranch : safeScan 65535 forbidden 3 normBank = true := by
  apply cutSafe (cover := [3, 5, 10, 12, 51, 85, 170, 204, 240, 771, 1285, 2570, 3084, 3840, 4095, 4369, 8738, 12336, 13056, 13104, 13119, 13311, 16191, 17476, 20560, 21760, 21840, 21855, 22015, 24415, 30583]) (by decide +kernel) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst w; exact second0
  · subst w; exact second1
  · subst w; exact second2
  · subst w; exact second3
  · subst w; exact second4
  · subst w; exact second5
  · subst w; exact second6
  · subst w; exact second7
  · subst w; exact second8
  · subst w; exact second9
  · subst w; exact second10
  · subst w; exact second11
  · subst w; exact second12
  · subst w; exact second13
  · subst w; exact second14
  · subst w; exact second15
  · subst w; exact second16
  · subst w; exact second17
  · subst w; exact second18
  · subst w; exact second19
  · subst w; exact second20
  · subst w; exact second21
  · subst w; exact second22
  · subst w; exact second23
  · subst w; exact second24
  · subst w; exact second25
  · subst w; exact second26
  · subst w; exact second27
  · subst w; exact second28
  · subst w; exact second29
  · subst w; exact second30

theorem needsFive {T q u A} (hT : T ∈ hardFunctions) (st : Steps 65535 T q u A)
    (hs : ∀ w ∈ A, w ∈ fourBank) : 5+u ≤ q := by
  by_contra small
  exact noFourSteps canonicalBranch st (List.all_eq_true.1 hardOK T hT) hs (by omega)

end FourInputs

end InversionFree
end PEqualNP.Research.FourInputBinary
