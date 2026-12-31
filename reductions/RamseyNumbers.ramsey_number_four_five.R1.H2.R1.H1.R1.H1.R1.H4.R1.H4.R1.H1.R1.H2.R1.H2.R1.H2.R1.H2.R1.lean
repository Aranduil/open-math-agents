import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (480904, 255136, [(59, true), (60, true)]),
  (946323, 636064, []),
  (480904, 104096, [(59, false), (60, true), (61, false)]),
  (480904, 636064, []),
  (480904, 1691424, []),
  (480904, 104096, [(59, true), (60, false)]),
  (946323, 1178272, []),
  (480904, 1042080, []),
  (480904, 104096, [(59, false), (60, false)]),
  (946323, 890528, []),
  (480904, 1309104, [])
]

private def keys2 : List Key := [
  (946323, 628384, []),
  (946323, 235168, [])
]

private def keys3 : List Key := [
  (480904, 850592, []),
  (946323, 703392, []),
  (946323, 1112496, [])
]

private def keys4 : List Key := [
  (946323, 104096, [(59, true)]),
  (480904, 1178272, []),
  (946323, 1684640, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
