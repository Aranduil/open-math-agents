import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (946323, 104096, [(59, false)]),
  (480904, 255648, [(59, false)]),
  (480904, 1014192, []),
  (480904, 1303712, []),
  (480904, 890528, []),
  (946323, 249632, []),
  (480904, 235168, []),
  (946323, 850592, []),
  (946323, 2065568, []),
  (480904, 628384, [(59, true)]),
  (480904, 759456, []),
  (946323, 1045664, [])
]

private def keys2 : List Key := [
  (480904, 703392, []),
  (480904, 104096, [(59, false), (60, true), (61, true), (62, true)]),
  (480904, 1112496, [])
]

private def keys3 : List Key := [
  (480904, 255136, [(59, false), (60, false)]),
  (480904, 628384, [(59, false)]),
  (480904, 519968, [])
]

private def keys4 : List Key := [
  (480904, 517792, []),
  (480904, 104096, [(59, false), (60, true), (61, true), (62, false)]),
  (480904, 1676960, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
