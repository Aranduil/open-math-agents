import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (946323, 1624864, [(59, false)]),
  (946323, 105120, [(59, false), (60, false)])
]

private def keys2 : List Key := [
  (946323, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, true), (79, true), (80, false)]),
  (480904, 129696, [])
]

private def keys3 : List Key := [
  (480904, 1788704, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, true), (79, true)]),
  (480904, 105120, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, true), (79, true), (80, true), (81, false), (82, true)])
]

private def keys4 : List Key := [
  (480904, 236192, [(59, false), (60, false)]),
  (480904, 1755936, [(79, true), (59, false), (116, true), (98, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
