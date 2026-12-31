import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (483585, 481952, []),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, true), (37, false), (60, false)]),
  (483585, 707360, [(79, true), (59, true), (164, true), (98, false), (116, false)]),
  (746529, 1264416, [(193, false), (191, false), (203, true), (214, true), (224, false), (204, false), (246, true)]),
  (483585, 183072, [(79, true), (59, false), (224, true)]),
  (746529, 1231648, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, true)]),
  (483585, 1264416, [(79, false), (133, false)]),
  (483585, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false)]),
  (746529, 641824, [])
]

private def keys2 : List Key := [
  (746529, 1624864, [(191, false), (193, true)]),
  (483585, 477984, [(79, true), (59, false), (224, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, true)]),
  (746529, 477984, [(193, false), (191, false), (214, true), (224, true), (248, true), (79, true), (241, true), (208, true), (215, true), (207, true), (205, false), (225, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, false), (27, true), (37, false), (60, true), (63, true), (100, false)]),
  (483585, 105120, [(79, false), (133, false), (104, true)]),
  (746529, 707360, [(191, false), (79, true), (59, false)]),
  (483585, 1755936, [(79, true), (59, true), (164, false)]),
  (483585, 486176, [(79, true), (59, true), (224, true), (164, true), (98, false), (116, true), (103, true)]),
  (483585, 1006240, []),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, false)])
]

private def keys3 : List Key := [
  (746529, 1264416, [(193, false), (191, true), (79, true), (59, true), (164, true), (225, true), (248, true), (241, false), (243, true)]),
  (483585, 432800, [(79, true), (59, false), (116, true), (98, false)]),
  (483585, 1231648, [(79, true), (59, false), (224, true), (116, false)])
]

private def keys4 : List Key := [
  (746529, 1231648, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, false), (61, false)]),
  (746529, 1231648, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, false), (61, true)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
