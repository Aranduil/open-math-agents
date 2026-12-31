import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
private def keys1 : List Key := [
  (483585, 447920, [(79, true), (59, false)]),
  (483585, 366512, []),
  (746529, 1048056, [])
]

private def keys2 : List Key := [
  (483585, 447920, [(79, true), (59, true)]),
  (483585, 1218480, []),
  (483585, 2072056, [])
]

private def keys3 : List Key := [
  (746529, 447920, [(191, false), (79, true), (59, true), (164, true)]),
  (746529, 447920, [(191, false), (79, true), (59, true), (164, false)]),
  (483585, 515576, [])
]

private def keys4 : List Key := [
  (483585, 382384, []),
  (746529, 447920, [(191, false), (79, true), (59, false)]),
  (483585, 511344, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
