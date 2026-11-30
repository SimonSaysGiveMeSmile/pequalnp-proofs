import Mathlib
import PEqualNP.MetaComplexity.Helpers.EdgeUpper

namespace PEqualNP.Research.Cubic4906

open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.EdgeUpper

abbrev Vertex := Fin 24

-- Hamiltonian cycle and chords in Figure 3 of McGee (1960), numbered from zero.
def edges : Finset (Sym2 Vertex) := ([
  s(0,1), s(0,17), s(0,23), s(1,2), s(1,13), s(2,3),
  s(2,9), s(3,4), s(3,20), s(4,5), s(4,16), s(5,6),
  s(5,12), s(6,7), s(6,23), s(7,8), s(7,19), s(8,9),
  s(8,15), s(9,10), s(10,11), s(10,22), s(11,12), s(11,18),
  s(12,13), s(13,14), s(14,15), s(14,21), s(15,16), s(16,17),
  s(17,18), s(18,19), s(19,20), s(20,21), s(21,22), s(22,23)] : List (Sym2 Vertex)).toFinset

def removed (v : Vertex) : Finset (Sym2 Vertex) := edges.filter fun e => v ∉ e

def coverMasks : List ℕ := [
  0x5d7554, 0x5d5555, 0x5d7551, 0xebaaa2, 0xeaaaaa, 0xebaa8a,
  0x5d7515, 0xebaa2a, 0x5d7455, 0xeba8aa, 0xabaaaa, 0xeba2aa,
  0x5d6555, 0xeb8aaa, 0x5d3555, 0xeb2aaa, 0xeaaaaa, 0xe9aaaa,
  0x597555, 0xe3aaaa, 0x4d7555, 0xcbaaaa, 0xabaaaa, 0x6baaaa]

def cover (v : Vertex) : Finset Vertex :=
  Finset.univ.filter fun i : Vertex => (coverMasks.getD v.val 0).testBit i.val

set_option maxRecDepth 8192 in
theorem coverData : ∀ v : Vertex,
    (removed v).Nonempty ∧ (removed v).card = 33 ∧ (cover v).card = 13 ∧
    (∀ e ∈ removed v, ∃ t ∈ cover v, t ∈ e) := by
  decide +kernel

noncomputable def edgeFunction (x : Vertex → Bool) : Bool := by
  classical
  exact decide (∃ e ∈ edges, ∀ i ∈ e, x i = true)

theorem restrictionSize (v : Vertex) :
    HasCircuitSize 24 (fun x => edgeFunction (Function.update x v false)) 45 := by
  classical
  obtain ⟨hne, he, ht, hcover⟩ := coverData v
  have cost : (removed v).card + (cover v).card - 1 = 45 := by omega
  rw [← cost]
  apply bld_hasCircuitSize
  refine bld_congr (bld_edges 24 (cover v) (removed v) hne hcover) ?_
  intro x
  rw [Bool.eq_iff_iff]
  simp only [edgeFunction, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he', hx⟩
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp he'
    refine ⟨e, hm, fun i hi => ?_⟩
    have hne' : i ≠ v := fun h => hv (h ▸ hi)
    simpa [Function.update_of_ne hne'] using hx i hi
  · rintro ⟨e, he', hx⟩
    have hv : v ∉ e := by
      intro h
      have hf := hx v h
      simpa using hf
    refine ⟨e, Finset.mem_filter.mpr ⟨he', hv⟩, fun i hi => ?_⟩
    have hne' : i ≠ v := fun h => hv (h ▸ hi)
    simpa [Function.update_of_ne hne'] using hx i hi

theorem mustUseAtMost48 (s : ℕ)
    (h : ∀ (v : Vertex) (k : ℕ),
      HasCircuitSize 24 (fun x => edgeFunction (Function.update x v false)) k → ¬ k + 4 ≤ s) :
    s ≤ 48 := by
  have := h 0 45 (restrictionSize 0)
  omega

end PEqualNP.Research.Cubic4906
