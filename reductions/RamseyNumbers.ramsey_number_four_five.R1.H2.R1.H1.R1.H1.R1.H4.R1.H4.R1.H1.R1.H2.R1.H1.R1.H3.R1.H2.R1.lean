import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
private def keys1 : List Key := [
  (944196, 112544, []),
  (944196, 255408, []),
  (666115, 1685152, []),
  (944196, 243616, []),
  (666115, 112544, []),
  (666115, 255408, []),
  (666115, 1296304, [])
]

private def keys2 : List Key := [
  (944196, 1308320, []),
  (1581345, 112544, []),
  (1581345, 255408, []),
  (944196, 249760, []),
  (666115, 1281952, []),
  (666115, 898720, []),
  (1581345, 233376, []),
  (1581345, 249760, []),
  (944196, 517552, [])
]

private def keys3 : List Key := [
  (666115, 767904, []),
  (666115, 243616, []),
  (666115, 233376, []),
  (1581345, 241568, []),
  (666115, 636832, []),
  (666115, 241568, []),
  (944196, 767904, []),
  (944196, 636832, []),
  (944196, 1279920, []),
  (944196, 241568, []),
  (1581345, 1041840, [])
]

private def keys4 : List Key := [
  (944196, 233376, []),
  (666115, 237216, []),
  (944196, 765856, []),
  (666115, 774048, []),
  (666115, 1291936, []),
  (666115, 259744, []),
  (1581345, 1150880, []),
  (666115, 1308320, []),
  (1581345, 1281952, []),
  (944196, 898720, []),
  (944196, 237216, []),
  (944196, 1685408, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
