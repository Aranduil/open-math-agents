import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
private def keys1 : List Key := [
  (746529, 382384, []),
  (746529, 1430960, []),
  (483585, 1430960, []),
  (483585, 1047776, [])
]

private def keys2 : List Key := [
  (746529, 1218480, []),
  (746529, 366512, []),
  (746529, 779380, []),
  (483585, 1152944, []),
  (483585, 382896, []),
  (746529, 1152944, []),
  (483585, 779380, []),
  (746529, 2072056, [])
]

private def keys3 : List Key := [
  (483585, 775600, []),
  (746529, 1415088, []),
  (483585, 513456, []),
  (746529, 1480624, []),
  (746529, 251824, []),
  (746529, 382896, []),
  (746529, 257392, []),
  (483585, 1496496, []),
  (483585, 251824, []),
  (746529, 513968, []),
  (483585, 1562544, [])
]

private def keys4 : List Key := [
  (746529, 513456, []),
  (483585, 1415088, []),
  (483585, 257392, []),
  (746529, 521648, []),
  (746529, 1284016, []),
  (746529, 511344, []),
  (746529, 906868, []),
  (746529, 645040, []),
  (746529, 515440, []),
  (483585, 1480624, []),
  (746529, 1300400, []),
  (483585, 257904, []),
  (483585, 497584, []),
  (483585, 1043824, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
