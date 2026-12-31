import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (480904, 449184, [(59, true), (60, false), (61, true)]),
  (946323, 187040, []),
  (480904, 449184, [(59, false)]),
  (480904, 432800, [(59, false), (60, true), (61, false), (62, false)]),
  (480904, 580256, []),
  (946323, 1788704, [(59, true), (60, true), (61, true)])
]

private def keys2 : List Key := [
  (946323, 486176, [(59, true), (60, true), (61, true)]),
  (480904, 1788704, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, false), (79, true)]),
  (480904, 1264416, [(203, false), (59, false)]),
  (946323, 477984, [(59, true), (60, true)]),
  (480904, 453408, [(59, true), (60, true)]),
  (946323, 1231648, [(59, false), (60, true), (61, false), (62, true)]),
  (946323, 1231648, [(59, true)])
]

private def keys3 : List Key := [
  (480904, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, true), (80, false), (81, true)]),
  (946323, 236192, [])
]

private def keys4 : List Key := [
  (480904, 105120, [(59, true), (60, true), (61, true), (62, true)]),
  (480904, 1264416, [(203, true), (59, false), (79, true), (191, true), (233, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
