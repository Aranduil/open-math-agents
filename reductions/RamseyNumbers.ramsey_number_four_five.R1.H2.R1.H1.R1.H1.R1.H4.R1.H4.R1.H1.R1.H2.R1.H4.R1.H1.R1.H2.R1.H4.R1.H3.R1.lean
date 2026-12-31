import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (746529, 477984, [(193, false), (191, false), (214, true), (224, true), (248, true), (79, true), (241, true), (208, true), (215, true), (207, true), (205, false), (225, true)]),
  (746529, 105120, [(191, false), (79, true), (59, true), (164, false)]),
  (746529, 486176, [(203, true), (191, true), (79, true), (59, false)]),
  (746529, 477984, [(193, false), (191, false), (214, true), (224, true), (248, true), (79, true), (241, true), (208, false), (215, false)]),
  (483585, 1231648, [(79, true), (59, false), (224, true), (116, true), (98, true), (133, false)]),
  (746529, 1264416, [(193, false), (191, true), (79, false)]),
  (746529, 105120, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, false)]),
  (483585, 105120, [(79, true), (59, true), (164, false)])
]

private def keys2 : List Key := [
  (746529, 1755936, [(191, false), (79, true), (59, true), (164, false)]),
  (483585, 129696, []),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, false), (27, false), (29, true), (37, false), (60, false)]),
  (483585, 236192, [(79, true), (59, true)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, false), (27, false), (29, false), (37, false), (60, true), (63, false)]),
  (746529, 1526560, []),
  (746529, 1624864, [(191, false), (193, false), (79, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, false), (27, false), (29, false), (37, false), (60, false)]),
  (746529, 494368, []),
  (483585, 1231648, [(79, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, false), (27, true), (37, false), (60, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, false), (27, false), (29, false), (37, false), (60, true), (63, true), (100, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, true), (37, false), (60, true), (63, true), (100, false)]),
  (746529, 1755936, [(191, false), (79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (224, false)]),
  (746529, 1264416, [(193, false), (191, false), (203, false), (215, false), (79, false)])
]

private def keys3 : List Key := [
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, true), (37, false), (60, true), (63, true), (100, true), (101, false)]),
  (746529, 183072, [(191, false), (79, false)]),
  (746529, 432800, [(191, false), (79, true), (59, true), (164, false)]),
  (483585, 183072, [(79, true), (59, false), (224, false)])
]

private def keys4 : List Key := [
  (483585, 105120, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (224, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, false), (27, false), (29, true), (37, false), (60, true), (63, false)]),
  (746529, 55968, []),
  (483585, 117536, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
