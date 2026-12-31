import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, true), (98, false), (116, false)]),
  (1581345, 235168, []),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, false)]),
  (944196, 1178272, []),
  (944196, 1751968, [])
]

private def keys2 : List Key := [
  (666115, 1303712, []),
  (666115, 1676960, []),
  (944196, 509088, []),
  (1581345, 890528, []),
  (944196, 511776, []),
  (666115, 511776, []),
  (666115, 1178272, []),
  (1581345, 495392, []),
  (666115, 636064, [])
]

private def keys3 : List Key := [
  (666115, 179104, []),
  (666115, 916128, []),
  (666115, 1693344, []),
  (944196, 767136, []),
  (944196, 916128, []),
  (1581345, 48032, []),
  (944196, 1309344, []),
  (944196, 1693344, []),
  (1581345, 509088, []),
  (944196, 129456, []),
  (944196, 768928, []),
  (666115, 509088, []),
  (666115, 441248, [])
]

private def keys4 : List Key := [
  (944196, 391600, []),
  (944196, 773920, []),
  (1581345, 906912, []),
  (1581345, 1303712, []),
  (944196, 1014432, []),
  (1581345, 113568, []),
  (1581345, 1751968, []),
  (944196, 906912, []),
  (666115, 497312, []),
  (666115, 517280, []),
  (666115, 129456, []),
  (666115, 391600, []),
  (1581345, 767136, []),
  (944196, 113568, []),
  (944196, 637856, []),
  (666115, 1042080, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
