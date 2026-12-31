import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
private def keys1 : List Key := [
  (480904, 251824, []),
  (946323, 366512, []),
  (480904, 382896, []),
  (946323, 1152944, []),
  (946323, 779380, []),
  (480904, 1152944, []),
  (946323, 1415088, [])
]

private def keys2 : List Key := [
  (480904, 1415088, []),
  (480904, 783988, []),
  (480904, 1480624, []),
  (946323, 382896, []),
  (946323, 1480624, []),
  (946323, 645040, []),
  (946323, 1431472, []),
  (480904, 257392, []),
  (946323, 257392, []),
  (480904, 1566640, [])
]

private def keys3 : List Key := [
  (946323, 497584, []),
  (480904, 1496496, []),
  (946323, 1496496, []),
  (946323, 257904, []),
  (480904, 515952, []),
  (480904, 1300400, []),
  (480904, 497584, []),
  (480904, 516016, []),
  (480904, 1546160, []),
  (480904, 1562032, []),
  (480904, 645040, []),
  (946323, 513456, []),
  (946323, 251824, []),
  (480904, 1548144, [])
]

private def keys4 : List Key := [
  (480904, 257904, []),
  (946323, 1693616, []),
  (480904, 513456, []),
  (946323, 511344, []),
  (946323, 915060, []),
  (946323, 779892, []),
  (480904, 1693616, []),
  (946323, 765812, []),
  (480904, 511344, []),
  (946323, 914864, []),
  (480904, 1497008, []),
  (946323, 515952, []),
  (946323, 513968, []),
  (480904, 237488, []),
  (480904, 906868, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
