import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (946323, 255648, []),
  (946323, 759456, []),
  (946323, 251552, []),
  (480904, 251552, []),
  (480904, 767136, []),
  (946323, 129456, [])
]

private def keys2 : List Key := [
  (480904, 1693344, []),
  (480904, 391840, []),
  (946323, 457376, []),
  (946323, 1676960, []),
  (480904, 495392, []),
  (946323, 179104, []),
  (946323, 391840, []),
  (946323, 48032, []),
  (480904, 513696, []),
  (946323, 1303712, []),
  (946323, 517792, [])
]

private def keys3 : List Key := [
  (480904, 391600, []),
  (946323, 509088, []),
  (480904, 773920, []),
  (946323, 767136, []),
  (946323, 391600, []),
  (946323, 1014432, []),
  (480904, 244640, []),
  (480904, 517280, []),
  (946323, 522912, []),
  (946323, 511776, []),
  (946323, 522672, []),
  (480904, 1014432, []),
  (480904, 1309344, []),
  (946323, 768928, [])
]

private def keys4 : List Key := [
  (480904, 916128, []),
  (946323, 775840, []),
  (480904, 906912, []),
  (946323, 495392, []),
  (946323, 916128, []),
  (946323, 1751968, []),
  (946323, 572320, []),
  (480904, 1751968, []),
  (946323, 1309344, []),
  (480904, 637856, []),
  (946323, 1693344, []),
  (480904, 249632, []),
  (946323, 441248, []),
  (480904, 441248, []),
  (946323, 906912, []),
  (946323, 244640, []),
  (946323, 517280, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
