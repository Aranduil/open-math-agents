import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
private def keys1 : List Key := [
  (944196, 447920, [(59, false)]),
  (1581345, 447920, []),
  (944196, 516016, [])
]

private def keys2 : List Key := [
  (666115, 382384, []),
  (1581345, 382384, []),
  (944196, 1152944, []),
  (944196, 1564592, [])
]

private def keys3 : List Key := [
  (944196, 1218480, []),
  (1581345, 1218480, []),
  (944196, 779380, []),
  (944196, 366512, []),
  (666115, 366512, []),
  (666115, 251824, []),
  (666115, 1286064, [])
]

private def keys4 : List Key := [
  (1581345, 366512, []),
  (666115, 1152944, []),
  (1581345, 1152944, []),
  (944196, 513968, []),
  (944196, 1496496, []),
  (666115, 382896, []),
  (944196, 1415088, []),
  (944196, 382896, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
