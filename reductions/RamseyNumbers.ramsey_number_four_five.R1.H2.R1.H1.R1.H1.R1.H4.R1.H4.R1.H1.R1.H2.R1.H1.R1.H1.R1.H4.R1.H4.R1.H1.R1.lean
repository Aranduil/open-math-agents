import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
private def keys1 : List Key := [
  (1581345, 121504, []),
  (944196, 1788704, [(214, true), (59, true), (98, true)]),
  (666115, 55968, []),
  (944196, 1759904, [])
]

private def keys2 : List Key := [
  (666115, 576288, []),
  (944196, 117536, []),
  (944196, 1248032, []),
  (944196, 711328, []),
  (1581345, 498336, []),
  (666115, 1305376, [])
]

private def keys3 : List Key := [
  (944196, 1755936, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, true), (133, true), (178, false)]),
  (1581345, 1628832, []),
  (944196, 1755936, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, true), (133, false)]),
  (1581345, 580256, []),
  (1581345, 711328, []),
  (1581345, 912160, [])
]

private def keys4 : List Key := [
  (944196, 1755936, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, true), (133, true), (178, true), (164, true)]),
  (666115, 248608, []),
  (666115, 510752, []),
  (666115, 129696, []),
  (1581345, 445216, []),
  (944196, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, false), (80, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
