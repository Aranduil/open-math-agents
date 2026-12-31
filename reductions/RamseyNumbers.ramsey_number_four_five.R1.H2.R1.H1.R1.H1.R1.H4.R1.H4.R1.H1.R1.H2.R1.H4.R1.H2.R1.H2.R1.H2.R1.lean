import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
private def keys1 : List Key := [
  (483585, 255136, [(79, true), (59, false), (116, true), (98, false), (138, false), (139, false), (192, false), (224, true), (214, true), (25, false), (27, false), (29, true), (37, false), (60, true)]),
  (483585, 636064, []),
  (483585, 1042080, [])
]

private def keys2 : List Key := [
  (483585, 104096, [(191, false), (214, false), (79, true), (192, true), (59, false)]),
  (483585, 104096, [(191, false), (214, false), (79, false)]),
  (483585, 513696, [])
]

private def keys3 : List Key := [
  (483585, 628384, []),
  (483585, 255136, [(79, true), (59, false), (116, true), (98, false), (138, false), (139, false), (192, false), (224, false)])
]

private def keys4 : List Key := [
  (746529, 628384, []),
  (746529, 255136, [(193, false)]),
  (746529, 1112496, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
