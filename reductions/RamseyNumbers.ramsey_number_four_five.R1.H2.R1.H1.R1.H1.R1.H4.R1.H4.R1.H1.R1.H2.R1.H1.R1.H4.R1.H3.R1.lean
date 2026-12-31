import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
private def keys1 : List Key := [
  (944196, 257392, []),
  (944196, 1431472, []),
  (944196, 251824, []),
  (666115, 783988, []),
  (666115, 511344, []),
  (666115, 1431472, []),
  (666115, 257392, []),
  (666115, 1415088, []),
  (666115, 1480624, []),
  (666115, 1496496, []),
  (666115, 520048, [])
]

private def keys2 : List Key := [
  (944196, 783988, []),
  (666115, 513456, []),
  (666115, 645040, []),
  (666115, 765812, []),
  (666115, 1300400, []),
  (666115, 513968, []),
  (944196, 645040, []),
  (1581345, 511344, []),
  (666115, 519536, []),
  (944196, 513456, []),
  (944196, 499568, []),
  (1581345, 497584, []),
  (944196, 1284016, []),
  (1581345, 2072056, [])
]

private def keys3 : List Key := [
  (944196, 511344, []),
  (944196, 257904, []),
  (944196, 1480624, []),
  (944196, 765812, []),
  (1581345, 499424, []),
  (666115, 257904, []),
  (944196, 775600, []),
  (944196, 1497008, []),
  (666115, 1497008, []),
  (666115, 497584, []),
  (944196, 519536, []),
  (944196, 1546160, []),
  (944196, 1305968, []),
  (944196, 497584, []),
  (944196, 906868, []),
  (944196, 1035632, []),
  (1581345, 1564016, [])
]

private def keys4 : List Key := [
  (944196, 520048, []),
  (1581345, 251824, []),
  (944196, 1693616, []),
  (944196, 779892, []),
  (666115, 1562544, []),
  (1581345, 237488, []),
  (1581345, 1284016, []),
  (944196, 507616, []),
  (666115, 521648, []),
  (666115, 1562032, []),
  (666115, 775600, []),
  (1581345, 775600, []),
  (1581345, 515440, []),
  (1581345, 499632, []),
  (944196, 515808, []),
  (944196, 914864, []),
  (666115, 499632, []),
  (1581345, 513456, []),
  (944196, 1300400, []),
  (944196, 507888, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
