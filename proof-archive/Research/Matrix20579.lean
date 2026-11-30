import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.PromiseColTree

namespace PEqualNP.Research.Matrix20579

open PEqualNP.CircuitLowerBounds

def codes : List (ℕ × ℕ × ℕ) := [
  (1,28,47), (1,9,39), (1,64,65), (1,15,36), (1,66,67), (1,4,37), (1,68,69), (1,26,27),
  (1,33,71), (1,35,72), (1,57,73), (1,21,24), (1,74,75), (0,70,76), (1,40,41), (1,42,78),
  (1,62,79), (1,9,18), (1,75,81), (0,80,82), (1,77,83), (1,37,52), (1,59,85), (1,2,51),
  (1,86,87), (1,10,23), (1,88,89), (1,3,16), (1,39,91), (1,47,92), (1,4,58), (1,33,94),
  (1,93,95), (1,8,62), (1,96,97), (0,90,98), (1,18,42), (1,27,100), (1,2,35), (1,101,102),
  (1,13,52), (1,36,104), (1,103,105), (1,17,24), (1,38,107), (1,48,108), (1,11,30), (1,109,110),
  (0,106,111), (1,99,112), (1,84,113), (1,57,100), (1,89,115), (1,25,61), (1,15,117), (1,55,118),
  (1,116,119), (1,0,16), (1,48,121), (1,50,122), (1,29,60), (1,123,124), (0,120,125), (1,21,25),
  (1,43,127), (1,61,128), (1,47,54), (1,0,130), (1,6,10), (1,131,132), (1,129,133), (1,46,110),
  (1,97,135), (1,28,44), (1,104,137), (1,136,138), (0,134,139), (1,126,140), (1,5,20), (1,46,142),
  (1,54,143), (1,28,128), (1,144,145), (1,1,94), (1,146,147), (1,67,132), (1,87,149), (1,3,41),
  (1,65,151), (1,150,152), (0,148,153), (1,53,65), (1,142,155), (1,0,62), (1,34,157), (1,156,158),
  (1,8,16), (1,51,160), (1,26,63), (1,161,162), (1,22,45), (1,163,164), (0,159,165), (1,154,166),
  (1,141,167), (1,114,168), (1,17,31), (1,19,59), (1,170,171), (1,158,172), (1,53,67), (1,38,174),
  (1,1,55), (1,175,176), (1,138,177), (0,173,178), (1,14,19), (1,104,180), (1,95,181), (1,11,26),
  (1,32,183), (1,151,184), (1,174,185), (0,182,186), (1,179,187), (1,24,45), (1,143,189), (1,27,40),
  (1,190,191), (1,119,171), (0,192,193), (1,33,132), (1,137,195), (1,100,196), (1,12,50), (1,197,198),
  (1,7,131), (1,117,200), (1,164,201), (0,199,202), (1,194,203), (1,188,204), (1,31,152), (1,198,206),
  (1,10,20), (1,54,208), (1,124,209), (1,105,210), (0,207,211), (1,3,43), (1,49,213), (1,162,214),
  (1,147,215), (1,56,124), (1,102,217), (1,81,218), (0,216,219), (1,212,220), (1,32,60), (1,127,222),
  (1,69,223), (1,191,224), (1,35,133), (1,14,48), (1,226,227), (0,225,228), (1,8,24), (1,34,230),
  (1,42,231), (1,176,232), (1,6,32), (1,120,224), (2,235,235), (0,164,236), (1,234,237), (1,145,238),
  (1,227,239), (0,233,240), (1,229,241), (1,221,242), (1,205,243), (1,169,244)]

def build (bypass : Bool) (wire : ℕ) : Circuit :=
  ⟨codes.map (fun (o,a,b) =>
    if o = 2 then ⟨if bypass then .or else .not, [a]⟩
    else ⟨if o = 0 then .and else .or, [a,b]⟩), wire⟩

def circuit := build false 245
def firstInverter := build false 236
def bypassCircuit := build true 245

def table : List ℕ := [
  0xf2bc7573, 0x59092a9d, 0xc443c8c2, 0x1d58483a, 0x1b7982bb, 0xa8882290, 0x74d0fd25, 0x41402,
  0x6879a8a5, 0xd65a6f1a, 0x7455fba3, 0x24508c1a, 0x3050a010, 0x68658ad5, 0x10a00735, 0x5e55690e,
  0x6ab804a4, 0xb01458, 0xf447af40, 0xb07351, 0xa88c2290, 0x40d9d7bc, 0x40241486, 0x54058082,
  0x6891afb9, 0x50ddf79e, 0x553080be, 0x28c180f8, 0x6ac8ae9e, 0xa6860e80, 0x20508c18, 0x10f01050]

def inverterTable : List ℕ := [
  0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde, 0x0, 0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde,
  0xcd7ffbde, 0xcd7ffbde, 0x0, 0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde, 0x0,
  0xcd7ffbde, 0xcd7ffbde, 0x0, 0xcd7ffbde, 0xcd7ffbde, 0x0, 0xcd7ffbde, 0x0,
  0xcd7ffbde, 0x0, 0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde, 0xcd7ffbde]

def bypassTable : List ℕ := [
  0xf2bc7573, 0x59090a9d, 0xc443c8c2, 0x1d58483a, 0x1b7982bb, 0xa8882290, 0x74d0fd25, 0x41402,
  0x687988a5, 0xd65a6f1a, 0x7455fba3, 0x24508c1a, 0x3050a010, 0x68658ad5, 0x10a00735, 0x5e55690e,
  0x6ab804a4, 0xb01458, 0xf447af40, 0xb07351, 0xa88c2290, 0x40d9d7bc, 0x40a41486, 0x54058082,
  0x68918fb9, 0x50ddf79e, 0x553080be, 0x28c180f8, 0x6ac8ae9e, 0xa6860e80, 0x20508c18, 0x10f01050]

set_option maxRecDepth 8192 in
theorem gateCount :
    PEqualNP.MetaComplexity.FanInTwo circuit ∧ circuit.size = 182 := by
  exact ⟨PEqualNP.Library.Helpers.Replay.fanInTwoB_sound (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
theorem singleNot :
    (codes.map Prod.fst).count 2 = 1 ∧ (codes.getD 172 (0,0,0)).1 = 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem tableValues :
    PEqualNP.Represents.Represents (fun u v : Fin 32 => (table.getD u.val 0).testBit v.val)
      circuit := by
  apply PEqualNP.Library.Helpers.PromiseColTree.represents_of_tcols (N := 10) (D := 8)
    (by decide) circuit
  · intro r hr
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem inverterValues :
    PEqualNP.Represents.Represents (fun u v : Fin 32 => (inverterTable.getD u.val 0).testBit v.val)
      firstInverter := by
  apply PEqualNP.Library.Helpers.PromiseColTree.represents_of_tcols (N := 10) (D := 8)
    (by decide) firstInverter
  · intro r hr
    simp only [inverterTable, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem bypassValues :
    PEqualNP.Represents.Represents (fun u v : Fin 32 => (bypassTable.getD u.val 0).testBit v.val)
      bypassCircuit := by
  apply PEqualNP.Library.Helpers.PromiseColTree.represents_of_tcols (N := 10) (D := 8)
    (by decide) bypassCircuit
  · intro r hr
    simp only [bypassTable, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel

def probes : List (Fin 32 × Fin 32) := [(0,9),(4,30),(1,20),(9,0),(10,4),(24,28)]

theorem firstNotReadings :
    probes.map (fun p => firstInverter.eval (PEqualNP.Represents.oneEach p.1 p.2)) =
      [true, false, true, false, false, false] := by
  have h (u v : Fin 32) : firstInverter.eval (PEqualNP.Represents.oneEach u v) =
      (inverterTable.getD u.val 0).testBit v.val := inverterValues u v
  simp only [probes, List.map_cons, List.map_nil, h] <;> decide +kernel

theorem inverterAffectsOutput :
    circuit.eval (PEqualNP.Represents.oneEach (1 : Fin 32) (13 : Fin 32)) ≠
      bypassCircuit.eval (PEqualNP.Represents.oneEach (1 : Fin 32) (13 : Fin 32)) := by
  rw [tableValues (1 : Fin 32) (13 : Fin 32), bypassValues (1 : Fin 32) (13 : Fin 32)]
  decide +kernel

end PEqualNP.Research.Matrix20579
