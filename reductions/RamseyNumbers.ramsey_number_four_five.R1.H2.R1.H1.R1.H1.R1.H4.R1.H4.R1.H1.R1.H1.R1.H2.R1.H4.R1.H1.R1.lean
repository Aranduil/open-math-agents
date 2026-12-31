import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
private def keys1 : List Key := [
  (483585, 447920, []),
  (746529, 447920, []),
  (746529, 366512, []),
  (746529, 2071920, [])
]

private def keys2 : List Key := [
  (746529, 775600, []),
  (483585, 775600, []),
  (483585, 382384, []),
  (746529, 382896, []),
  (746529, 382384, []),
  (483585, 366512, []),
  (746529, 513968, []),
  (483585, 513968, []),
  (483585, 257904, [])
]

private def keys3 : List Key := [
  (746529, 251824, []),
  (746529, 1218480, []),
  (483585, 1284016, []),
  (483585, 257392, []),
  (483585, 1430960, []),
  (483585, 251824, []),
  (483585, 513456, []),
  (483585, 382896, []),
  (746529, 1152944, []),
  (746529, 1496496, []),
  (746529, 507616, []),
  (483585, 1152944, []),
  (483585, 1497008, []),
  (483585, 1218480, []),
  (746529, 497584, []),
  (746529, 1693616, []),
  (746529, 779380, [])
]

private def keys4 : List Key := [
  (483585, 237488, []),
  (746529, 521648, []),
  (746529, 779892, []),
  (746529, 1430960, []),
  (746529, 980400, []),
  (746529, 257392, []),
  (483585, 645040, []),
  (746529, 645040, []),
  (483585, 1300400, []),
  (746529, 516016, []),
  (483585, 515440, []),
  (483585, 1431472, []),
  (746529, 783988, []),
  (746529, 1431472, []),
  (746529, 1415088, []),
  (746529, 515952, []),
  (483585, 779892, []),
  (746529, 765812, []),
  (483585, 499632, []),
  (483585, 1035632, []),
  (483585, 499568, []),
  (746529, 1047776, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
