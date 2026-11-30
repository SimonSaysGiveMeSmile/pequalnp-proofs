import PEqualNP.Outside.L_meta_8141
import PEqualNP.Outside.R_meta_7971_4

namespace PEqualNP.Research.Plane7971
open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.GenericRejection

abbrev Index := Fin 13
abbrev Support := Finset (Index ⊕ Index)

def good (S : Support) : Prop :=
  IsFree (incidences singerLines3) S ∧ S.toRight.card ≤ 3 ∧
    (∀ l, (S.toLeft ∩ singerLines3 l).card ≤ 2) ∧
    ∀ p, (S.toRight.filter fun l => p ∈ singerLines3 l).card ≤ 2

def input (S : Support) := incidenceInput S.toLeft S.toRight
def value (C : Circuit) (w : Nat) (S : Support) := (C.wires (input S)).getD w false
def incidentPair (p l : Index) : Support := {Sum.inl p, Sum.inr l}

def covers (C : Circuit) (u v : Nat) := ∀ p l : Index, p ∈ singerLines3 l →
  (value C u (incidentPair p l) && value C v (incidentPair p l)) = true

def rejects (C : Circuit) (u v : Nat) := ∀ A B : Support, A.card ≤ 2 → B.card ≤ 2 →
  good (A ∪ B) → (value C u A && value C v B) = false

private theorem inputLength (S : Support) : (input S).length = 26 := by
  simp [input, incidenceInput]

private theorem inRange {C : Circuit} {w : Nat} {S : Support} (h : value C w S = true) :
    w < 26 + C.size := by
  by_contra! hge
  have off : value C w S = false := by
    unfold value
    apply PEqualNP.Outside.L_meta_8141.getD_ge
    rw [PEqualNP.Outside.L_meta_8141.wires_eq_foldl, PEqualNP.Outside.L_meta_8141.foldl_length,
      inputLength]
    exact hge
  rw [off] at h
  contradiction

private theorem bothTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem wireBoundsAndNe (C : Circuit) (u v : Nat) (pos : covers C u v) (neg : rejects C u v)
    (witness : ∃ T : Support, T.card ≤ 2 ∧ good T ∧ value C u T = true) :
    u < 26 + C.size ∧ v < 26 + C.size ∧ u ≠ v := by
  have incident : (0 : Index) ∈ singerLines3 0 := by decide +kernel
  obtain ⟨hu,hv⟩ := bothTrue (pos 0 0 incident)
  refine ⟨inRange hu, inRange hv, ?_⟩
  rintro rfl
  obtain ⟨T,small,free,on⟩ := witness
  have impossible := neg T T small small (by simpa using free)
  simp [on] at impossible

/-- A wire accepted only through ORs by both outputs must reject each admissible small support. -/
theorem commonWireRejects {C : Circuit} {u v w : Nat} (neg : rejects C u v)
    (left : ∀ S, value C w S = true → value C u S = true)
    (right : ∀ S, value C w S = true → value C v S = true)
    (S : Support) (small : S.card ≤ 2) (free : good S) : value C w S = false := by
  cases hw : value C w S with
  | false => rfl
  | true =>
    have impossible := neg S S small small (by simpa using free)
    simp [left S hw, right S hw] at impossible

private theorem primaryRead (C : Circuit) (w : Nat) (hw : w < 26) (S : Support) :
    value C w S = (input S).getD w false := by
  unfold value
  rw [PEqualNP.Outside.L_meta_8141.wires_eq_foldl]
  apply PEqualNP.Outside.L_meta_8141.foldl_getD_lt
  rwa [inputLength]

private theorem disjointInputs : ∀ i : Fin 26,
    (input (incidentPair 0 0)).getD i.val false = false ∨
    (input (incidentPair 1 1)).getD i.val false = false := by decide +kernel

private theorem mustBeGate {C : Circuit} {w : Nat}
    (first : value C w (incidentPair 0 0) = true)
    (second : value C w (incidentPair 1 1) = true) : 26 ≤ w := by
  by_contra! hw
  rw [primaryRead C w hw] at first second
  rcases disjointInputs ⟨w,hw⟩ with h | h
  · rw [h] at first
    contradiction
  · rw [h] at second
    contradiction

theorem bothAreGateOutputs {C : Circuit} {u v : Nat} (pos : covers C u v) :
    26 ≤ u ∧ 26 ≤ v := by
  obtain ⟨hu₀,hv₀⟩ := bothTrue (pos 0 0 (by decide +kernel))
  obtain ⟨hu₁,hv₁⟩ := bothTrue (pos 1 1 (by decide +kernel))
  exact ⟨mustBeGate hu₀ hu₁, mustBeGate hv₀ hv₁⟩

def noNested (C : Circuit) := ¬ ∃ i j : Nat,
  (PEqualNP.MetaComplexity.NestedCover.gateAt C i).op = GateOp.and ∧
  (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = GateOp.and ∧
  PEqualNP.EdgeOwnership.InCone 26 C i j

def hasWitness (C : Circuit) (w : Nat) :=
  ∃ S : Support, S.card ≤ 2 ∧ good S ∧ value C w S = true

theorem privateWitnesses {C : Circuit} {u v : Nat} (neg : rejects C u v)
    (hu : hasWitness C u) (hv : hasWitness C v) :
    (∃ A : Support, A.card ≤ 2 ∧ good A ∧
      value C u A = true ∧ value C v A = false) ∧
    (∃ B : Support, B.card ≤ 2 ∧ good B ∧
      value C v B = true ∧ value C u B = false) := by
  obtain ⟨A, ha, ga, ua⟩ := hu
  obtain ⟨B, hb, gb, vb⟩ := hv
  have hAA := neg A A ha ha (by simpa using ga)
  have hBB := neg B B hb hb (by simpa using gb)
  exact ⟨⟨A, ha, ga, ua, by simpa [ua] using hAA⟩,
    ⟨B, hb, gb, vb, by simpa [vb] using hBB⟩⟩

def orderedBound := ∀ (C : Circuit) (u v : Nat),
  (u < v ∧ v < 26+C.size ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 26 C ∧ noNested C) →
  covers C u v →
  (∀ A B : Support, A.card ≤ 2 ∧ B.card ≤ 2 ∧ good (A ∪ B) →
    (value C u A && value C v B) = false) →
  (∀ w ∈ [u,v], hasWitness C w) → 63 ≤ C.size

def postedBound := ∀ (C : Circuit) (u v : Nat),
  PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.MetaComplexity.NestedCover.ReadsBack 26 C →
  noNested C → covers C u v → rejects C u v → (∀ w ∈ [u,v], hasWitness C w) → 63 ≤ C.size

/-- The ordered lower bound is the remaining premise in the published fourth reduction. -/
theorem fromOrdered (h : orderedBound) : postedBound :=
  PEqualNP.Outside.R_meta_7971_4 wireBoundsAndNe h

end PEqualNP.Research.Plane7971
