import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (746529, 183072, [(191, false), (79, true), (59, true)]),
  (483585, 1297184, []),
  (746529, 1755936, [(191, true)]),
  (483585, 846624, []),
  (483585, 449184, []),
  (746529, 1436448, []),
  (746529, 842400, [(191, false), (79, true)]),
  (746529, 1174304, []),
  (483585, 1149728, [])
]

private def keys2 : List Key := [
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, false), (27, false), (29, false), (37, false), (60, true), (63, true), (100, true)]),
  (483585, 456864, []),
  (746529, 1231648, [(191, false), (79, true), (59, true)]),
  (746529, 125728, []),
  (746529, 2022048, []),
  (746529, 1264416, [(193, false), (191, false), (203, true), (214, true), (224, false), (204, false), (246, false)]),
  (483585, 973472, []),
  (746529, 1280800, []),
  (746529, 1264416, [(193, false), (191, false), (203, true), (214, false)]),
  (483585, 166688, []),
  (483585, 1264416, [(79, false), (133, true), (61, true), (64, true)])
]

private def keys3 : List Key := [
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, false), (27, false), (29, false), (37, true)]),
  (483585, 260256, []),
  (483585, 1280800, [])
]

private def keys4 : List Key := [
  (483585, 236192, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false)]),
  (483585, 1534752, []),
  (483585, 35616, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
