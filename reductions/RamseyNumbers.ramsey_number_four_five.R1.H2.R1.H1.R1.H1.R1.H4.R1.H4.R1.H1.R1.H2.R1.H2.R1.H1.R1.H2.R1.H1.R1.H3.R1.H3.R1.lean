import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (946323, 183072, []),
  (480904, 846624, []),
  (480904, 1177760, []),
  (480904, 522400, []),
  (480904, 1624864, [(59, false), (60, true), (61, false), (62, false)])
]

private def keys2 : List Key := [
  (480904, 1624864, [(59, true), (60, false), (61, false)]),
  (480904, 1116960, []),
  (480904, 1305376, []),
  (480904, 101152, []),
  (946323, 1039008, []),
  (480904, 1755936, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, true)])
]

private def keys3 : List Key := [
  (946323, 1264416, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, true), (65, false)]),
  (480904, 252576, [])
]

private def keys4 : List Key := [
  (480904, 432800, [(59, true), (60, false), (61, false), (62, true)]),
  (480904, 1501984, []),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, true)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
