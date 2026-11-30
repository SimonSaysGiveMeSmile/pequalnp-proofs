def mirrorWord (m x : Nat) : Nat := m &&& (m ^^^ x)

theorem mirrorNot (m x : Nat) :
    mirrorWord m (x ^^^ m) = mirrorWord m x ^^^ m := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [mirrorWord, Nat.testBit_and, Nat.testBit_xor]
  cases m.testBit k <;> cases x.testBit k <;> rfl

theorem mirrorOp (m : Nat) (d : Bool) (a b : Nat) :
    mirrorWord m (op d a b) = op (!d) (mirrorWord m a) (mirrorWord m b) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [op_bit, mirrorWord, Nat.testBit_and, Nat.testBit_xor]
  cases d <;> cases m.testBit k <;> cases a.testBit k <;> cases b.testBit k <;> rfl

theorem mirrorSol {m T q : Nat} {S : Set Nat} (h : Sol Z0 m T q S) :
    ∀ P : Set Nat, (∀ a ∈ S, mirrorWord m a ∈ P) →
      Sol Z0 m (mirrorWord m T) q P := by
  induction h with
  | done hit =>
    intro P hp
    exact .done (hp _ hit)
  | @un q S a ha rest ih =>
    intro P hp
    apply Sol.un (hp a ha)
    apply ih
    intro x hx
    rcases Set.mem_insert_iff.mp hx with e | keep
    · subst x
      exact Set.mem_insert_iff.mpr (Or.inl (mirrorNot m a))
    · exact Set.mem_insert_of_mem _ (hp _ keep)
  | @bi q S d a b ha hb allowed rest ih =>
    intro P hp
    apply Sol.bi (d := !d) (hp a ha) (hp b hb) (al0 _ _ _)
    apply ih
    intro x hx
    rcases Set.mem_insert_iff.mp hx with e | keep
    · subst x
      exact Set.mem_insert_iff.mpr (Or.inl (mirrorOp m d a b))
    · exact Set.mem_insert_of_mem _ (hp _ keep)

def reflectedRow (k : Nat) (i : Fin 6) : Bool :=
  (reflectedInputs.getD i.val 0).testBit k

theorem reflectedInputsLength : reflectedInputs.length = 6 := by rfl

theorem reflectedRowList (k : Nat) :
    List.ofFn (reflectedRow k) = reflectedInputs.map (fun w => w.testBit k) := by
  change List.ofFn (fun v : Fin 6 => (reflectedInputs.getD v.val 0).testBit k) = _
  apply List.ext_getElem
  · simp [reflectedInputsLength]
  · intro i h1 h2
    have hi : i < reflectedInputs.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi] <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem reflectedAt : ∀ k : Fin 1024, (mz 0).testBit k.val = true →
    targetTable (reflectedRow k.val) = (mirrorWord (mz 0) (tz 0)).testBit k.val := by
  decide +kernel

theorem reflectedFit {k : Nat} (hk : (mz 0).testBit k = true) : k < 1024 := by
  by_contra hn
  have hle : 1024 ≤ k := by omega
  have masked : mz 0 < 2 ^ (1024 : Nat) := by decide +kernel
  have below : mz 0 < 2 ^ k :=
    lt_of_lt_of_le masked (Nat.pow_le_pow_right (by decide) hle)
  simp [Nat.testBit_eq_false_of_lt below] at hk

theorem reflectedLower (D : PEqualNP.CircuitLowerBounds.Circuit)
    (basis : PEqualNP.MetaComplexity.FanInTwo D)
    (correct : ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = targetTable x) : 12 ≤ D.size := by
  obtain ⟨gates, out⟩ := D
  let m := mz 0
  let front : Set Nat := C m {a | a ∈ reflectedInputs}
  have sub : ∀ x ∈ reflectedInputs, x &&& m = x := by
    intro x hx
    simp only [reflectedInputs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hit : (ex m gates reflectedInputs).getD out 0 = mirrorWord m (tz 0) := by
    have allSub : ∀ x ∈ ex m gates reflectedInputs, x &&& m = x := ex_sub m sub
    have masked := getD_mem (S := {x | x &&& m = x}) allSub (by simp) out
    apply Nat.eq_of_testBit_eq
    intro k
    cases hk : m.testBit k with
    | false =>
      have eq := congrArg (fun w : Nat => w.testBit k) masked
      simp only [Nat.testBit_and, hk, Bool.and_false] at eq
      simpa [mirrorWord, Nat.testBit_and, hk] using eq.symm
    | true =>
      rw [← getD_map, ex_bit m hk gates reflectedInputs basis, ← reflectedRowList]
      exact (correct (reflectedRow k)).trans (reflectedAt ⟨k, reflectedFit hk⟩ hk)
  have reached := ex_sol m gates reflectedInputs front (fun a ha => Or.inl ha)
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) basis ⟨out, hit⟩
  have supply : ∀ x ∈ front, mirrorWord m x ∈ C m (WZ [] 0) := by
    intro x hx
    rcases hx with hx | hx
    · have mem : mirrorWord m x ∈ rawP.map (· &&& m) := by
        change x ∈ reflectedInputs at hx
        simp only [reflectedInputs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      obtain ⟨w, hw, eq⟩ := List.mem_map.mp mem
      exact Or.inl ⟨w, by simp [rawL, hw], eq.symm⟩
    · rcases Set.mem_insert_iff.mp hx with e | e
      · subst x
        have eq : mirrorWord m 0 = m := by decide +kernel
        rw [eq]
        exact Or.inr (Set.mem_insert_of_mem _ rfl)
      · have eq := Set.mem_singleton_iff.mp e
        subst x
        have hm : mirrorWord m m = 0 := by decide +kernel
        rw [hm]
        exact Or.inr (Set.mem_insert _ _)
  have built := mirrorSol reached (C m (WZ [] 0)) supply
  have inverse : mirrorWord m (mirrorWord m (tz 0)) = tz 0 := by decide +kernel
  rw [inverse] at built
  exact Nat.le_of_not_gt (fun h => iroot gates.length h built)
