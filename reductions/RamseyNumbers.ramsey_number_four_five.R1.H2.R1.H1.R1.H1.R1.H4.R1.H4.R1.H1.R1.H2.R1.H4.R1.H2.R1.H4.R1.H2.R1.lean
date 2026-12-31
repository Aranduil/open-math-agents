import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
private def keys1 : List Key := [
  (746529, 636064, []),
  (746529, 457376, []),
  (483585, 495392, []),
  (483585, 391840, []),
  (483585, 391600, []),
  (746529, 1676960, []),
  (746529, 179104, []),
  (746529, 775840, []),
  (746529, 916128, []),
  (483585, 233248, [])
]

private def keys2 : List Key := [
  (483585, 906912, []),
  (483585, 519968, []),
  (483585, 113568, []),
  (746529, 1693344, []),
  (483585, 1309344, []),
  (746529, 391840, []),
  (746529, 511776, []),
  (483585, 511776, []),
  (746529, 773920, []),
  (483585, 916128, []),
  (483585, 1751968, []),
  (483585, 522912, [])
]

private def keys3 : List Key := [
  (483585, 1693344, []),
  (746529, 1309344, []),
  (746529, 906912, []),
  (746529, 1751968, []),
  (746529, 1014432, []),
  (483585, 244640, []),
  (483585, 497312, []),
  (483585, 249632, []),
  (483585, 773920, []),
  (483585, 775840, []),
  (746529, 113568, []),
  (746529, 572320, []),
  (746529, 129456, []),
  (483585, 517280, []),
  (746529, 497312, []),
  (746529, 1033376, [])
]

private def keys4 : List Key := [
  (483585, 521376, []),
  (483585, 572320, []),
  (746529, 522672, []),
  (746529, 249632, []),
  (746529, 244640, []),
  (483585, 441248, []),
  (483585, 260528, []),
  (483585, 129456, []),
  (746529, 522912, []),
  (746529, 260528, []),
  (746529, 506784, []),
  (483585, 1047200, []),
  (483585, 913184, []),
  (483585, 783520, []),
  (746529, 642848, []),
  (483585, 48032, []),
  (483585, 1440416, []),
  (483585, 637856, []),
  (746529, 519968, []),
  (746529, 768928, []),
  (746529, 1620896, []),
  (746529, 1832096, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
