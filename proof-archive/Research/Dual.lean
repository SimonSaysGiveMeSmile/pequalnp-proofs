def dualWord {rows : Nat} (select : Fin rows → Fin rows) (w : Nat) : Nat :=
  pointWord fun i => !(w.testBit (select i).val)

theorem dualWord_eq {rows : Nat} (select : Fin rows → Fin rows) (w : Nat) :
    dualWord select w = fullMask rows ^^^ relabel select w := by
  simp only [dualWord, relabel, pointWord, encodeNot, notNat]

theorem dualWord_not {rows : Nat} (select : Fin rows → Fin rows) (a : Nat) :
    dualWord select (fullMask rows ^^^ a) = fullMask rows ^^^ dualWord select a := by
  simp only [dualWord_eq, relabelNot]

theorem dualWord_and {rows : Nat} (select : Fin rows → Fin rows) (a b : Nat) :
    dualWord select (a &&& b) = dualWord select a ||| dualWord select b := by
  have eq : (fun i : Fin rows => !((a &&& b).testBit (select i).val)) =
      fun i => (!(a.testBit (select i).val)) || (!(b.testBit (select i).val)) := by
    funext i
    rw [Nat.testBit_and]
    cases a.testBit (select i).val <;> cases b.testBit (select i).val <;> rfl
  simp only [dualWord, eq, pointWord, encodeOr, BitVec.toNat_or]

theorem dualWord_or {rows : Nat} (select : Fin rows → Fin rows) (a b : Nat) :
    dualWord select (a ||| b) = dualWord select a &&& dualWord select b := by
  have eq : (fun i : Fin rows => !((a ||| b).testBit (select i).val)) =
      fun i => (!(a.testBit (select i).val)) && (!(b.testBit (select i).val)) := by
    funext i
    rw [Nat.testBit_or]
    cases a.testBit (select i).val <;> cases b.testBit (select i).val <;> rfl
  simp only [dualWord, eq, pointWord, encodeAnd, BitVec.toNat_and]

def dualIndex64 (j : Fin 64) : Fin 64 := ⟨63 - j.val, by omega⟩

theorem dualBuilds {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = n) (ones : f m = 0)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a ||| f b)
    (join : ∀ a b, f (a ||| b) = f a &&& f b)
    {roots bank values : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (h : WordBuilds m roots values) : WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inr (Or.inl zero)
    · exact Or.inl ones
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem dualLower {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = n) (ones : f m = 0)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a ||| f b)
    (join : ∀ a b, f (a ||| b) = f a &&& f b)
    {roots bank : List Nat} {goal minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) : Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (dualBuilds f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inr (Or.inl zero)
  · exact Or.inl ones
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
