import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (746529, 477984, [(193, false), (191, true), (79, true)]),
  (746529, 486176, [(203, true), (191, false), (214, true), (224, false)]),
  (483585, 477984, [(79, true), (59, false), (224, true), (116, false)]),
  (483585, 707360, [(79, true), (59, true), (164, true), (98, false), (116, true)]),
  (746529, 1264416, [(193, false), (191, false), (203, true), (214, true), (224, true), (79, true), (248, true), (59, true), (164, true), (204, false), (246, false), (241, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, true), (37, false), (60, true), (63, true), (100, true), (101, true)]),
  (746529, 481952, [(193, false)]),
  (483585, 432800, [(79, true), (59, false), (116, true), (98, true), (133, true)]),
  (483585, 445216, [])
]

private def keys2 : List Key := [
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, true), (37, true)]),
  (746529, 432800, [(191, false), (79, false)]),
  (483585, 486176, [(79, false), (133, false)]),
  (483585, 1624864, [(79, true), (59, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, false), (27, true), (37, false), (60, true), (63, false)]),
  (746529, 105120, [(191, false), (79, true), (59, true), (164, true), (98, false), (116, false)]),
  (483585, 842400, [(79, true), (59, false)]),
  (483585, 518944, []),
  (483585, 1755936, [(79, false)]),
  (483585, 1264416, [(79, true), (59, true), (224, true), (164, true), (193, false), (191, true), (194, false), (215, false)]),
  (483585, 486176, [(79, true), (59, false), (224, true), (116, true), (98, true), (133, true), (178, true), (164, true), (64, false)]),
  (483585, 1022624, [])
]

private def keys3 : List Key := [
  (746529, 477984, [(193, false), (191, true), (79, false)]),
  (483585, 232224, []),
  (746529, 486176, [(203, true), (191, true), (79, false)]),
  (483585, 428832, []),
  (483585, 1039008, []),
  (483585, 1624864, [(79, true), (59, true)]),
  (483585, 236192, [(79, true), (59, false), (116, true), (98, false)]),
  (483585, 432800, [(79, true), (59, true), (164, true), (98, false), (116, true)]),
  (483585, 1231648, [(79, true), (59, false), (224, true), (116, true), (98, true), (133, true), (104, false), (139, false), (164, true)])
]

private def keys4 : List Key := [
  (746529, 486176, [(203, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, true), (133, false), (104, false), (155, true)]),
  (746529, 101152, []),
  (746529, 35616, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
