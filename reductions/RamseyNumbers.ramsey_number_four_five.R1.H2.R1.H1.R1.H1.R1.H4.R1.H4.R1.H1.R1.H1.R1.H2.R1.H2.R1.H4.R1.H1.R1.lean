import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (746529, 104096, [(59, false), (60, true), (61, true), (62, true)]),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, false), (214, false), (224, false)]),
  (746529, 1309344, []),
  (746529, 1112496, [])
]

private def keys2 : List Key := [
  (483585, 255136, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, false), (25, false), (29, true), (214, false)]),
  (483585, 522672, []),
  (483585, 391840, []),
  (483585, 916128, []),
  (746529, 1693344, []),
  (483585, 572320, []),
  (746529, 1565856, []),
  (483585, 1309344, []),
  (746529, 775840, [])
]

private def keys3 : List Key := [
  (746529, 703392, []),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, true), (24, false), (27, true), (38, true)]),
  (483585, 255136, [(59, false), (79, false), (133, false), (178, false)])
]

private def keys4 : List Key := [
  (483585, 255136, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, false), (25, true), (214, false)]),
  (746529, 1676960, []),
  (483585, 1178032, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
