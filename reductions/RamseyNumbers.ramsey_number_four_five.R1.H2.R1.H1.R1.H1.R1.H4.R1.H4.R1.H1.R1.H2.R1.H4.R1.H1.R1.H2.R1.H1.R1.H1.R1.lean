import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (746529, 907936, []),
  (483585, 101152, []),
  (483585, 432800, [(79, true), (59, true), (164, true), (98, true), (133, false)]),
  (746529, 522400, []),
  (483585, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, true)])
]

private def keys2 : List Key := [
  (483585, 477984, [(79, true), (59, true), (224, true)]),
  (483585, 522400, []),
  (746529, 1264416, [(193, false), (191, false), (203, true), (214, true), (224, true), (79, true), (248, false)]),
  (746529, 105120, [(191, false), (79, false)]),
  (483585, 236192, [(79, false)]),
  (746529, 477984, [(193, false), (191, false), (214, false)]),
  (746529, 456864, []),
  (746529, 236192, [(193, true), (191, false), (79, true), (59, false), (116, true)]),
  (483585, 912160, []),
  (746529, 477984, [(193, false), (191, false), (214, true), (224, true), (248, true), (79, true), (241, false)])
]

private def keys3 : List Key := [
  (746529, 453408, [(191, false), (79, true), (59, true)]),
  (483585, 1231648, [(79, true), (59, false), (224, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, false), (179, false), (134, false), (117, false)]),
  (483585, 1690400, []),
  (746529, 1559328, []),
  (746529, 477984, [(193, false), (191, false), (214, true), (224, true), (248, true), (79, true), (241, true), (208, true), (215, true), (207, true), (205, true)]),
  (746529, 514720, []),
  (746529, 1149728, []),
  (746529, 481952, [(193, true)]),
  (746529, 912160, [])
]

private def keys4 : List Key := [
  (746529, 453408, [(191, false), (79, true), (59, false)]),
  (746529, 166688, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
