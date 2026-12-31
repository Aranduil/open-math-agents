import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
private def keys1 : List Key := [
  (946323, 636576, []),
  (946323, 1685152, []),
  (946323, 2090416, []),
  (946323, 2065840, [])
]

private def keys2 : List Key := [
  (480904, 1685152, []),
  (480904, 636576, [(59, false)]),
  (946323, 1150880, []),
  (946323, 255920, [])
]

private def keys3 : List Key := [
  (480904, 1291936, []),
  (480904, 636576, [(59, true), (60, true)]),
  (480904, 1281952, []),
  (946323, 898720, [])
]

private def keys4 : List Key := [
  (946323, 1281952, []),
  (480904, 1150880, []),
  (946323, 1291936, []),
  (480904, 1308320, []),
  (946323, 259744, []),
  (946323, 2082224, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
