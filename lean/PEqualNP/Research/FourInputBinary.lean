import PEqualNP.Defs

-- Free-inverter signatures and shortScan follow TSGut, L-meta-45698 (#56494).
-- Simultaneous exclusion of the four-variable signatures below is new.
namespace PEqualNP.Research.FourInputBinary

def wireOptions (ws : List ℕ) : List ℕ :=
  ws.flatMap (fun a => ws.flatMap (fun b => [a &&& b, a ||| b]))

def winPair (m T a b : ℕ) : Bool :=
  (a &&& b == T) || (a ||| b == T) || (a &&& b == T ^^^ m) || (a ||| b == T ^^^ m)

def oneMore (m T : ℕ) (S : List ℕ) : Bool :=
  S.any fun a => S.any fun b => winPair m T a b

def cleanWire (m y : ℕ) : ℕ := min y (y ^^^ m)

def cleanOptions (m : ℕ) (S : List ℕ) :=
  ((wireOptions S).map (cleanWire m)).eraseDups

def shortScan (m T : ℕ) : ℕ → List ℕ → Bool
  | 0, S => S.contains T
  | 1, S => S.contains T || oneMore m T S
  | k+2, S => S.contains T || (cleanOptions m S).any (fun y =>
      !S.contains y && shortScan m T (k+1) (y :: (y ^^^ m) :: S))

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
    rcases hh with old | rest
    · change (!S.contains y && shortScan m T (k+1) (y :: (y ^^^ m) :: S)) = false
      rw [old]
      rfl
    · change (!S.contains y && shortScan m T (k+1) (y :: (y ^^^ m) :: S)) = false
      rw [safeShort ht (k+1) _ rest]
      exact Bool.and_false _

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
def forbiddenBlocks : Array ℕ := #[0x800000, 0x800000000000000080000000000000008000800088800000, 0x0, 0x80000000000000000000000000000000, 0x0, 0x0, 0x0, 0x800000000000000080000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8000000000000000800000000000000080000000000000000000000000000000]
def forbidden (x : ℕ) : Bool := if x > 6143 then false else (forbiddenBlocks.getD (x/256) 0).testBit (x%256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst0 : safeScan 65535 forbidden 3 (15 :: (15 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst1 : safeScan 65535 forbidden 3 (51 :: (51 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst2 : safeScan 65535 forbidden 3 (85 :: (85 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst3 : safeScan 65535 forbidden 3 (170 :: (170 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst4 : safeScan 65535 forbidden 3 (204 :: (204 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst5 : safeScan 65535 forbidden 3 (240 :: (240 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst6 : safeScan 65535 forbidden 3 (771 :: (771 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst7 : safeScan 65535 forbidden 3 (1285 :: (1285 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst8 : safeScan 65535 forbidden 3 (2570 :: (2570 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst9 : safeScan 65535 forbidden 3 (3084 :: (3084 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst10 : safeScan 65535 forbidden 3 (3840 :: (3840 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst11 : safeScan 65535 forbidden 3 (4095 :: (4095 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst12 : safeScan 65535 forbidden 3 (4369 :: (4369 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst13 : safeScan 65535 forbidden 3 (8738 :: (8738 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst14 : safeScan 65535 forbidden 3 (12336 :: (12336 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst15 : safeScan 65535 forbidden 3 (13056 :: (13056 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst16 : safeScan 65535 forbidden 3 (13311 :: (13311 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst17 : safeScan 65535 forbidden 3 (16191 :: (16191 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst18 : safeScan 65535 forbidden 3 (17476 :: (17476 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst19 : safeScan 65535 forbidden 3 (20560 :: (20560 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst20 : safeScan 65535 forbidden 3 (21760 :: (21760 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst21 : safeScan 65535 forbidden 3 (22015 :: (22015 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst22 : safeScan 65535 forbidden 3 (24415 :: (24415 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma afterFirst23 : safeScan 65535 forbidden 3 (30583 :: (30583 ^^^ 65535) :: fourBank) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allFour : safeScan 65535 forbidden 4 fourBank = true := by
  apply cutSafe (cover := [15, 51, 85, 170, 204, 240, 771, 1285, 2570, 3084, 3840, 4095, 4369, 8738, 12336, 13056, 13311, 16191, 17476, 20560, 21760, 22015, 24415, 30583]) (by decide +kernel) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hy
  rcases hy with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst y; exact afterFirst0
  · subst y; exact afterFirst1
  · subst y; exact afterFirst2
  · subst y; exact afterFirst3
  · subst y; exact afterFirst4
  · subst y; exact afterFirst5
  · subst y; exact afterFirst6
  · subst y; exact afterFirst7
  · subst y; exact afterFirst8
  · subst y; exact afterFirst9
  · subst y; exact afterFirst10
  · subst y; exact afterFirst11
  · subst y; exact afterFirst12
  · subst y; exact afterFirst13
  · subst y; exact afterFirst14
  · subst y; exact afterFirst15
  · subst y; exact afterFirst16
  · subst y; exact afterFirst17
  · subst y; exact afterFirst18
  · subst y; exact afterFirst19
  · subst y; exact afterFirst20
  · subst y; exact afterFirst21
  · subst y; exact afterFirst22
  · subst y; exact afterFirst23

theorem forbidsFour {T : ℕ} (h : forbidden T = true) : shortScan 65535 T 4 fourBank = false :=
  safeShort h 4 fourBank allFour

end FourInputs

end PEqualNP.Research.FourInputBinary
