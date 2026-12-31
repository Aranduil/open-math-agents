import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (480904, 104096, [(59, true), (60, true), (61, false)]),
  (480904, 129456, []),
  (480904, 255136, [(59, true), (60, false)]),
  (946323, 113568, []),
  (946323, 255136, []),
  (480904, 179104, []),
  (480904, 1033376, [])
]

private def keys2 : List Key := [
  (480904, 255648, [(59, true)]),
  (480904, 457376, [])
]

private def keys3 : List Key := [
  (480904, 104096, [(59, true), (60, true), (61, true)]),
  (480904, 509088, [])
]

private def keys4 : List Key := [
  (480904, 255136, [(59, false), (60, true)]),
  (480904, 511776, []),
  (480904, 1620896, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
