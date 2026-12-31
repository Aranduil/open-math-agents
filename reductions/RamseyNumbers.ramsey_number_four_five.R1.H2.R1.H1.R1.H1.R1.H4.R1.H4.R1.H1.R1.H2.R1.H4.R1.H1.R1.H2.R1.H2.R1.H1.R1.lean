import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (483585, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, false), (80, true), (81, true), (165, false)]),
  (483585, 387872, []),
  (746529, 432800, [(191, false), (79, true), (59, false), (116, false)]),
  (746529, 1264416, [(193, false), (191, false), (203, true), (214, true), (224, true), (79, true), (248, true), (59, true), (164, true), (204, true)]),
  (483585, 1166112, []),
  (483585, 105120, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, true), (150, false)]),
  (746529, 1510176, []),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, true)]),
  (483585, 1264416, [(79, true), (59, true), (224, true), (164, true), (193, false), (191, true), (194, true), (98, false), (116, true)]),
  (483585, 1248032, []),
  (483585, 1559328, [])
]

private def keys2 : List Key := [
  (483585, 453408, [(79, true), (59, true)]),
  (746529, 260768, []),
  (483585, 1542944, []),
  (483585, 1264416, [(79, false), (133, true), (61, true), (64, false)]),
  (483585, 486176, [(79, true), (59, false), (224, false)]),
  (483585, 1264416, [(79, true), (59, true), (224, true), (164, true), (193, false), (191, true), (194, true), (98, true), (133, false), (149, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (224, true), (214, true), (25, false), (27, false), (29, true), (37, false), (60, true), (63, true)]),
  (483585, 64160, []),
  (746529, 707360, [(191, false), (79, true), (59, true), (164, false)]),
  (483585, 105120, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, false)]),
  (746529, 260256, []),
  (483585, 1308832, []),
  (483585, 1116960, [])
]

private def keys3 : List Key := [
  (746529, 432800, [(191, false), (79, true), (59, true), (164, true), (193, false)]),
  (746529, 1308832, []),
  (483585, 1501984, []),
  (483585, 514720, []),
  (746529, 1231648, [(191, false), (79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, true)]),
  (746529, 486176, [(203, true), (191, false), (214, true), (224, true), (79, true), (59, true)]),
  (483585, 260768, []),
  (483585, 707360, [(79, true), (59, false)]),
  (483585, 252576, []),
  (483585, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, false), (80, true), (81, false), (150, false), (168, true), (99, true)]),
  (746529, 1231648, [(191, true)]),
  (483585, 486176, [(79, true), (59, false), (224, true), (116, true), (98, true), (133, true), (178, false)])
]

private def keys4 : List Key := [
  (483585, 1755936, [(79, true), (59, false)]),
  (483585, 1759904, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
