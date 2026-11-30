import PEqualNP.Outside.L_meta_52624

/-! A 16-gate construction and a restriction to a published seven-input lower bound.
The signed truth-table model, `lift_ok` and `low191` are from L-meta-52624.
The graph, factorization, and transport from its vertex numbering are for L-meta-34876. -/
namespace PEqualNP.Research.Graph34876
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_52624

def endpoints : List Nat :=
  [0,3, 0,4, 1,4, 0,5, 2,5, 3,5, 1,6, 2,6, 4,6, 0,7, 1,7, 2,7, 4,7, 5,7, 6,7]

def edgeFunction (x : Fin 8 → Bool) : Bool := decide (∃ i < endpoints.length / 2,
  (List.ofFn x).getD (endpoints.getD (2*i) 0) false = true ∧
  (List.ofFn x).getD (endpoints.getD (2*i+1) 0) false = true)

def construction : Circuit := ⟨[
  ⟨.or,[0,1]⟩, ⟨.or,[0,2]⟩, ⟨.or,[2,4]⟩, ⟨.or,[1,10]⟩,
  ⟨.or,[0,5]⟩, ⟨.or,[8,6]⟩, ⟨.or,[9,7]⟩, ⟨.or,[4,7]⟩, ⟨.or,[6,7]⟩,
  ⟨.and,[3,12]⟩, ⟨.and,[11,16]⟩, ⟨.and,[5,14]⟩, ⟨.and,[13,15]⟩,
  ⟨.or,[17,18]⟩, ⟨.or,[21,19]⟩, ⟨.or,[22,20]⟩], 23⟩

def Computes (C : Circuit) := ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = edgeFunction x

def MonotoneBasis (g : Gate) := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

def Basis (g : Gate) :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem constructionSize : construction.gates.length = 16 := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem constructionCorrect : Computes construction := by unfold Computes; decide +kernel

theorem constructionMonotone : ∀ g ∈ construction.gates, MonotoneBasis g := by
  intro g hg
  simp only [construction, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩

/-- Target vertices in the coordinate system of the published restriction. -/
def rawSignals : List Sig :=
  ([5,2,6,3,0,1,4,7] : List Nat).map (fun j => inputs.getD j zero)

def graphWord : Sig :=
  let x := fun i => rawSignals.getD i zero
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) |||
  (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) |||
  (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) |||
  (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)

/-- Rows 2 and 66 differ only in target vertex 2. Vertex 5 is present in both. -/
def essentialVertex : List (Sig × Row × Row) := [(inputs.getD 6 zero, 2, 66)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signedRestrictionFloor : Lower true rawSignals graphWord 14 := by
  have h := lift_ok (ms := fixRows 64 0) (T := graphWord) (raw := rawSignals)
    (base := varsX 191) (G := graphGoal 191) (xs := essentialVertex)
    (by decide +kernel) (by unfold proper; decide +kernel)
    (by unfold proper; decide +kernel) low191
  simpa [essentialVertex] using h

/-- The remaining normalized runs can exclude every two-input first signal involving
vertex 2 and another raw input. This table gives rows where vertex 2 changes the
answer while the added signal stays fixed. The four operations are those of `bin`. -/
private def risingRows : List (Row × Row) :=
  [(2,66), (48,112), (48,112), (2,66), (2,66), (6,70), (6,70), (2,66), (2,66), (24,88), (24,88), (2,66), (2,66), (3,67), (3,67), (2,66), (16,80), (2,66), (2,66), (16,80), (2,66), (16,80), (16,80), (2,66), (2,66), (128,192), (128,192), (2,66)]

def otherVertices : List Nat := [0,1,3,4,5,6,7]
def augmented (d : Fin 4) (i : Fin 7) : List Sig :=
  let j := otherVertices.getD i.val 0
  rawSignals ++ [bin d.val (rawSignals.getD 2 zero) (rawSignals.getD j zero)]
private def pairWitness (d : Fin 4) (i : Fin 7) : List (Sig × Row × Row) :=
  [(inputs.getD 6 zero, risingRows.getD (4 * i.val + d.val) (0,0))]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem pairRestrictions : ∀ (d : Fin 4) (i : Fin 7),
    checkLift (fixRows 64 0) graphWord (augmented d i) (varsX 191) (graphGoal 191)
      (pairWitness d i) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem firstSignalAtTwo (d : Fin 4) (i : Fin 7) : Lower true (augmented d i) graphWord 14 := by
  have h := lift_ok (pairRestrictions d i) (by unfold proper; decide +kernel)
    (by unfold proper; decide +kernel) low191
  simpa [pairWitness] using h

private abbrev RowWire := Wire Row
private def off : RowWire := fun _ => false
private def readWire (w : List RowWire) (i : Nat) : RowWire := w.getD i off
private def gateWire (w : List RowWire) (g : Gate) : RowWire :=
  fun r => g.op.eval (g.inputs.map fun j => readWire w j r)
private def wiresOf (gs : List Gate) (w : List RowWire) :=
  gs.foldl (fun ws g => ws ++ [gateWire ws g]) w

private theorem readAvailable {w bank : List RowWire} (h : supply true bank w) (i : Nat) :
    Available true bank (readWire w i) := by
  simp only [readWire, List.getD_eq_getElem?_getD]
  cases e : w[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rfl⟩)
  | some a => exact h a (List.mem_of_getElem? e)

private theorem positiveOperands (w bank : List RowWire) (provided : supply true bank w)
    (op : Bool) (xs : List Nat) (h : xs.length ≤ 2) :
    ∃ a b, Available true bank a ∧ Available true bank b ∧
      gateWire w ⟨if op then .or else .and, xs⟩ = combine op a b := by
  let unit : RowWire := fun _ => !op
  have hu : Available true bank unit := Or.inr (Or.inl ⟨!op, rfl⟩)
  cases xs with
  | nil =>
    refine ⟨unit,unit,hu,hu,?_⟩
    cases op <;> rfl
  | cons i rest =>
    cases rest with
    | nil =>
      refine ⟨readWire w i,unit,readAvailable provided i,hu,?_⟩
      cases op <;> funext r <;> simp [gateWire, GateOp.eval, combine, unit]
    | cons j tail =>
      have hn : tail.length = 0 := by simp only [List.length_cons] at h; omega
      have ht : tail = [] := List.length_eq_zero_iff.mp hn
      subst tail
      refine ⟨readWire w i,readWire w j,readAvailable provided i,readAvailable provided j,?_⟩
      cases op <;> funext r <;> simp [gateWire, GateOp.eval, combine]

private theorem gateStep {roots w bank : List RowWire} {p : Nat}
    (reached : Reach true roots p bank) (provided : supply true bank w)
    (g : Gate) (hg : Basis g) :
    ∃ q next, Reach true roots q next ∧ supply true next (w ++ [gateWire w g]) ∧
      q ≤ p + (if isNot g then 0 else 1) := by
  have give (pool : List RowWire) (keep : ∀ v, Available true bank v → Available true pool v)
      (v : RowWire) (hv : Available true pool v) : supply true pool (w ++ [v]) := by
    intro a ha
    rcases List.mem_append.mp ha with before | after
    · exact keep a (provided a before)
    · have eq : a = v := List.mem_singleton.mp after
      simpa only [eq] using hv
  obtain ⟨op,ids⟩ := g
  rcases hg with ⟨ops,arity⟩
  change op = .and ∨ op = .or ∨ op = .not at ops
  rcases ops with rfl | rfl | rfl
  · obtain ⟨a,b,ha,hb,e⟩ := positiveOperands w bank provided false ids arity
    refine ⟨p+1,_,Reach.two false reached ha hb,?_,by simp [isNot]⟩
    apply give _ (fun _ hv => available_cons _ hv)
    rw [e]
    exact Or.inl (by simp)
  · obtain ⟨a,b,ha,hb,e⟩ := positiveOperands w bank provided true ids arity
    refine ⟨p+1,_,Reach.two true reached ha hb,?_,by simp [isNot]⟩
    apply give _ (fun _ hv => available_cons _ hv)
    rw [e]
    exact Or.inl (by simp)
  · refine ⟨p,bank,reached,give bank (fun _ hv => hv) _ ?_,by simp [isNot]⟩
    cases ids with
    | nil => exact Or.inr (Or.inl ⟨true, rfl⟩)
    | cons i tail => exact avail_inv rfl (readAvailable provided i)

private theorem realize {roots w bank : List RowWire} {p : Nat} (gs : List Gate)
    (legal : ∀ g ∈ gs, Basis g) (reached : Reach true roots p bank) (provided : supply true bank w) :
    ∃ q next, Reach true roots q next ∧ supply true next (wiresOf gs w) ∧
      q ≤ p + gs.countP (fun g => !isNot g) := by
  induction gs generalizing p bank w with
  | nil => exact ⟨p,bank,reached,provided,by simp⟩
  | cons g gs ih =>
    obtain ⟨m,pool,hr,hs,hm⟩ := gateStep reached provided g (legal g (by simp))
    obtain ⟨q,next,hr',hs',hq⟩ := ih (fun a ha => legal a (by simp [ha])) hr hs
    refine ⟨q,next,hr',hs',?_⟩
    cases e : isNot g <;> simp [List.countP_cons,e] at hm ⊢ <;> omega

private theorem rowRead (w : List RowWire) (j : Nat) (r : Row) :
    (w.map (fun f => f r)).getD j false = readWire w j r := by
  simp only [readWire,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? <;> rfl

private theorem runRows (gs : List Gate) (w : List RowWire) (r : Row) :
    (wiresOf gs w).map (fun f => f r) = gs.foldl
      (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map fun f => f r) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (wiresOf gs (w ++ [gateWire w g])).map _ = _
    rw [ih]
    simp only [List.foldl_cons, List.map_append, List.map_cons, List.map_nil, rowRead, gateWire]

private def sample (r : Row) (i : Fin 8) := bit r (rawSignals.getD i.val zero)
private theorem signalList : List.ofFn (fun i : Fin 8 => rawSignals.getD i.val zero) = rawSignals := rfl
private theorem sampled (r : Row) : List.ofFn (sample r) = (rawSignals.map observe).map (fun f => f r) := by
  rw [←signalList, List.map_ofFn, List.map_ofFn]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem bitOfTarget : ∀ r : Row, bit r graphWord = edgeFunction (sample r) := by decide +kernel

theorem binaryGateFloor (C : Circuit) (legal : ∀ g ∈ C.gates, Basis g) (correct : Computes C) :
    14 ≤ C.gates.countP (fun g => !isNot g) := by
  let roots := rawSignals.map observe
  have hstart : supply true roots roots := fun _ hm => Or.inl hm
  obtain ⟨q,bank,hr,hs,hq⟩ := realize C.gates legal (Reach.start (u := true) (roots := roots)) hstart
  have outcome : readWire (wiresOf C.gates roots) C.output = observe graphWord := by
    funext r
    rw [←rowRead,runRows]
    change C.eval (roots.map (fun f => f r)) = bit r graphWord
    rw [show roots.map (fun f => f r) = List.ofFn (sample r) from (sampled r).symm]
    exact (correct (sample r)).trans (bitOfTarget r).symm
  have delivered := readAvailable hs C.output
  rw [outcome] at delivered
  have bound := signedRestrictionFloor q bank hr delivered
  omega

def HasReplacement (C : Circuit) := ∃ D : Circuit,
  (∀ g ∈ D.gates, MonotoneBasis g) ∧ D.gates.length ≤ C.gates.length ∧ Computes D

def AtMostOneNot (C : Circuit) := ∀ i j : Fin C.gates.length,
  (C.gates.get i).op = GateOp.not → (C.gates.get j).op = GateOp.not → i = j

/-- Any remaining counterexample has exactly 15 physical gates and has a NOT. -/
theorem reduceToFifteen
    (lastCase : ∀ C : Circuit, (∀ g ∈ C.gates, Basis g) → AtMostOneNot C → Computes C →
      C.gates.length = 15 → (∃ g ∈ C.gates, g.op = GateOp.not) → HasReplacement C)
    (C : Circuit) (legal : ∀ g ∈ C.gates, Basis g) (uniqueNot : AtMostOneNot C) (correct : Computes C) :
    HasReplacement C := by
  classical
  by_cases large : 16 ≤ C.gates.length
  · exact ⟨construction, constructionMonotone, constructionSize.symm ▸ large, constructionCorrect⟩
  by_cases mono : ∀ g ∈ C.gates, g.op ≠ GateOp.not
  · exact ⟨C, noNotReuse legal mono, Nat.le_refl _, correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have below : C.gates.countP (fun a => !isNot a) < C.gates.length := by
    by_contra! h
    have all := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
    simp [isNot,hop] at all
  have h := binaryGateFloor C legal correct
  exact lastCase C legal uniqueNot correct (by omega) ⟨g,hg,hop⟩

end PEqualNP.Research.Graph34876
