import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (483585, 486176, [(79, true), (59, false), (224, true), (116, true), (98, true), (133, true), (178, true), (164, true), (64, true), (62, false)]),
  (483585, 1264416, [(79, true), (59, false), (224, true), (116, true), (98, true), (193, true)])
]

private def keys2 : List Key := [
  (746529, 1264416, [(193, false), (191, false), (203, true), (214, true), (224, true), (79, true), (248, true), (59, true), (164, true), (204, false), (246, true)]),
  (746529, 1788704, [(194, true), (203, false)]),
  (483585, 1112224, [])
]

private def keys3 : List Key := [
  (483585, 1788704, []),
  (483585, 236192, [(79, true), (59, false), (116, true), (98, true), (133, false)])
]

private def keys4 : List Key := [
  (483585, 486176, [(79, true), (59, true), (224, true), (164, true), (98, true)]),
  (746529, 248608, []),
  (483585, 105120, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, true), (150, true)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
