import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
private def keys1 : List Key := [
  (944196, 636576, [(59, true)]),
  (944196, 1291936, []),
  (666115, 1547936, [])
]

private def keys2 : List Key := [
  (944196, 636576, [(59, false)]),
  (666115, 636576, []),
  (666115, 249760, []),
  (666115, 2072224, [])
]

private def keys3 : List Key := [
  (944196, 243360, []),
  (944196, 1685152, []),
  (666115, 243360, []),
  (666115, 1564320, [])
]

private def keys4 : List Key := [
  (1581345, 636576, []),
  (944196, 1281952, []),
  (944196, 1150880, []),
  (1581345, 243360, []),
  (944196, 259744, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
