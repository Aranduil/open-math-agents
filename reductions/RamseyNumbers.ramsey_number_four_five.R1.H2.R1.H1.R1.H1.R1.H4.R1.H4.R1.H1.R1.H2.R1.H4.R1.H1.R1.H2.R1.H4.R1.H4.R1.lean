import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (746529, 105120, [(191, false), (79, true), (59, false), (116, true), (98, false), (139, false), (194, true), (224, true), (203, true), (214, false)]),
  (746529, 518944, []),
  (746529, 428832, []),
  (483585, 432800, [(79, true), (59, true), (164, false)]),
  (483585, 486176, [(79, true), (59, false), (224, true), (116, true), (98, false)]),
  (746529, 129696, []),
  (483585, 1526560, []),
  (483585, 326304, []),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, true), (37, false), (60, true), (63, false)]),
  (483585, 477984, [(79, true), (59, true), (224, false)]),
  (483585, 105120, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (224, true), (104, false)]),
  (746529, 105120, [(191, false), (79, true), (59, false), (116, true), (98, false), (139, false), (194, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, false), (27, true), (37, false), (60, true), (63, true), (100, true), (101, false)]),
  (483585, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, false), (80, true), (81, false), (150, true)]),
  (746529, 183072, [(191, true)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, false), (27, false), (29, false), (37, false), (60, true), (63, true), (100, true), (101, false)])
]

private def keys2 : List Key := [
  (483585, 105120, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, true)]),
  (746529, 707360, [(191, false), (79, false)]),
  (483585, 55968, []),
  (483585, 641824, []),
  (746529, 232224, []),
  (746529, 576288, []),
  (483585, 183072, [(79, false)]),
  (746529, 1759904, []),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, false), (27, false), (29, false), (37, false), (60, true), (63, true), (100, false)]),
  (746529, 445216, []),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, false), (27, false), (29, true), (37, false), (60, false)]),
  (483585, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, false), (80, true), (81, false), (150, false), (168, false)]),
  (746529, 1755936, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, false)]),
  (483585, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, false), (80, true), (81, true), (165, true)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, false), (25, false), (27, true), (37, false), (60, true), (63, true), (100, false)]),
  (746529, 453408, [(191, false), (79, false)]),
  (483585, 486176, [(79, true), (59, true), (224, false)]),
  (746529, 1264416, [(193, false), (191, true), (79, true), (59, true), (164, true), (225, true), (248, false)])
]

private def keys3 : List Key := [
  (746529, 236192, [(193, true), (191, true)]),
  (483585, 576288, []),
  (746529, 453408, [(191, true)]),
  (746529, 129184, []),
  (746529, 117536, [])
]

private def keys4 : List Key := [
  (746529, 105120, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, true)]),
  (483585, 891552, []),
  (483585, 129184, []),
  (483585, 125728, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
