import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
private def keys1 : List Key := [
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, false), (214, false)]),
  (483585, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, false)]),
  (483585, 1177760, []),
  (483585, 1264416, [(59, true), (60, false), (61, false)]),
  (746529, 641824, []),
  (746529, 1112224, []),
  (483585, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, false), (79, true), (80, false)]),
  (746529, 514720, []),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, false)]),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, false), (29, true), (214, true)]),
  (746529, 445216, []),
  (483585, 166688, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, false), (80, true), (179, false)])
]

private def keys2 : List Key := [
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, true), (214, false)]),
  (746529, 117536, [])
]

private def keys3 : List Key := [
  (746529, 453408, [(59, false), (60, true), (61, true)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, false)])
]

private def keys4 : List Key := [
  (746529, 432800, [(59, false), (60, true), (61, true), (62, false)]),
  (483585, 445216, []),
  (483585, 1559328, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
