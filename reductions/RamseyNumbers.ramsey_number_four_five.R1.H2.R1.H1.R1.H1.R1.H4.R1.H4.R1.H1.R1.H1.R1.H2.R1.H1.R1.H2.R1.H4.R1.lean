import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
private def keys1 : List Key := [
  (483585, 105120, [(59, false), (79, true), (178, true), (116, false)]),
  (483585, 576288, [])
]

private def keys2 : List Key := [
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, false), (29, false), (214, false)]),
  (746529, 1755936, [(59, false), (60, true), (61, true), (62, false)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, false)])
]

private def keys3 : List Key := [
  (746529, 236192, [(59, false), (60, true), (61, true), (62, true)]),
  (483585, 580256, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, true)])
]

private def keys4 : List Key := [
  (483585, 105120, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, false), (214, false)]),
  (746529, 1264416, [(203, true), (191, false), (214, false)]),
  (483585, 846624, []),
  (483585, 1264416, [(59, false), (60, true), (61, false), (62, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
