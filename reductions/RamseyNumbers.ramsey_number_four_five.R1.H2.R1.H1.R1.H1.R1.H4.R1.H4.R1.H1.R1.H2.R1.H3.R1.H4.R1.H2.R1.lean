import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
private def keys1 : List Key := [
  (1714691, 1218480, []),
  (1714691, 1152944, []),
  (944204, 1430960, []),
  (1714691, 779380, []),
  (1714691, 366512, [])
]

private def keys2 : List Key := [
  (944204, 1152944, []),
  (944204, 366512, []),
  (944204, 1496496, []),
  (944204, 1415088, []),
  (944204, 1693616, []),
  (944204, 779380, []),
  (1714691, 257392, []),
  (944204, 251824, []),
  (1714691, 257904, [])
]

private def keys3 : List Key := [
  (1714691, 1415088, []),
  (1714691, 382896, []),
  (944204, 521648, []),
  (1714691, 915060, []),
  (1714691, 251824, []),
  (1714691, 1431472, []),
  (944204, 1284016, []),
  (1714691, 1546160, []),
  (1714691, 1496496, []),
  (944204, 257392, []),
  (1714691, 519536, []),
  (944204, 1047984, [])
]

private def keys4 : List Key := [
  (944204, 775600, []),
  (944204, 1431472, []),
  (1714691, 775600, []),
  (944204, 645040, []),
  (1714691, 511344, []),
  (944204, 1300400, []),
  (1714691, 513456, []),
  (944204, 1480624, []),
  (944204, 779892, []),
  (1714691, 645040, []),
  (1714691, 1814388, []),
  (1714691, 1693616, []),
  (944204, 513968, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
