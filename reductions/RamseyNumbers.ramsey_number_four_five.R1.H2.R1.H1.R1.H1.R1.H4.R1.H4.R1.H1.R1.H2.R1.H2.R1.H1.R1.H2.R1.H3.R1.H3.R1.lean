import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (946323, 432800, [(59, false)]),
  (480904, 1526560, []),
  (480904, 481952, [(59, false), (60, true), (61, false)]),
  (946323, 129696, []),
  (480904, 486176, [(203, true), (59, false), (79, true), (191, true), (233, true), (224, false), (241, true), (25, false), (27, false), (29, true)]),
  (946323, 428832, []),
  (946323, 105120, [(59, true)]),
  (480904, 842400, [(59, false), (60, false)])
]

private def keys2 : List Key := [
  (480904, 481952, [(59, false), (60, false)]),
  (946323, 510752, []),
  (480904, 105120, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, true), (65, false), (79, true)]),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, true), (133, false), (170, false), (149, false)]),
  (480904, 432800, [(59, false), (60, true), (61, false), (62, true)]),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, false), (151, false), (155, false)]),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, false), (133, false)]),
  (480904, 486176, [(203, false)])
]

private def keys3 : List Key := [
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, true), (134, false), (150, true)]),
  (480904, 711328, []),
  (946323, 1264416, [(59, true), (60, true), (61, true), (62, false), (63, true), (64, false)]),
  (946323, 576288, []),
  (480904, 105120, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, false)]),
  (480904, 486176, [(203, true), (59, true), (98, false), (116, true), (191, false)]),
  (946323, 580256, [])
]

private def keys4 : List Key := [
  (480904, 432800, [(59, true), (60, true)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
