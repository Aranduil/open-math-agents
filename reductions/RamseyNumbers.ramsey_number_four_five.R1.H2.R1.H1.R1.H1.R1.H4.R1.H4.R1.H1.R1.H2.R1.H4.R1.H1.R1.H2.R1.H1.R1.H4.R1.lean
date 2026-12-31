import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (746529, 1755936, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, true)]),
  (746529, 387872, []),
  (483585, 486176, [(79, false), (133, true), (64, true)]),
  (483585, 453408, [(79, false)]),
  (483585, 1264416, [(79, true), (59, false), (224, true), (116, false)]),
  (483585, 1264416, [(79, true), (59, false), (224, true), (116, true), (98, true), (193, false)]),
  (746529, 256800, []),
  (746529, 1264416, [(193, false), (191, true), (79, true), (59, true), (164, false)]),
  (746529, 1264416, [(193, true)]),
  (483585, 776864, []),
  (483585, 1174304, [])
]

private def keys2 : List Key := [
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, true)]),
  (746529, 645792, []),
  (746529, 1624864, [(191, false), (193, false), (79, true), (59, false)]),
  (483585, 2038432, []),
  (483585, 486176, [(79, true), (59, false), (224, true), (116, false)]),
  (746529, 1624864, [(191, false), (193, false), (79, true), (59, true)]),
  (746529, 252576, []),
  (746529, 1231648, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, false)]),
  (483585, 1510176, []),
  (746529, 1755936, [(191, false), (79, true), (59, true), (164, true), (98, false), (116, true), (170, true)])
]

private def keys3 : List Key := [
  (746529, 1755936, [(191, false), (79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (224, true), (203, true)]),
  (483585, 1624864, [(79, false)]),
  (483585, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, true)])
]

private def keys4 : List Key := [
  (746529, 486176, [(203, true), (191, false), (214, true), (224, true), (79, false)]),
  (483585, 645792, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
