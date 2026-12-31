import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
private def keys1 : List Key := [
  (746529, 235168, []),
  (483585, 235168, []),
  (483585, 890528, []),
  (746529, 63920, [])
]

private def keys2 : List Key := [
  (746529, 759456, []),
  (483585, 517792, []),
  (746529, 255136, [(193, true), (194, false)]),
  (483585, 768928, [])
]

private def keys3 : List Key := [
  (483585, 1303712, []),
  (483585, 255136, [(79, true), (59, false), (116, true), (98, false), (138, false), (139, false), (192, true)]),
  (483585, 703392, []),
  (746529, 509088, []),
  (483585, 1178032, [])
]

private def keys4 : List Key := [
  (746529, 104096, [(192, false), (79, true), (203, false), (224, false)]),
  (483585, 104096, [(191, false), (214, true), (79, false)]),
  (483585, 179104, []),
  (746529, 104096, [(192, false), (79, false)]),
  (483585, 251552, []),
  (483585, 457376, []),
  (746529, 767136, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
