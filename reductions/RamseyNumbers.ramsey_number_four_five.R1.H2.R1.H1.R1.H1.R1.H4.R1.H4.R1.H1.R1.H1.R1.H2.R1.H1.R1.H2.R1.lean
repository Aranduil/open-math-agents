import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
private def keys1 : List Key := [
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, false), (214, false)]),
  (483585, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, false)]),
  (483585, 1177760, []),
  (483585, 1264416, [(59, true), (60, false), (61, false)]),
  (746529, 641824, []),
  (746529, 1112224, []),
  (483585, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, false), (79, true), (80, false)]),
  (746529, 514720, []),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, false)]),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, false), (29, true), (214, true)]),
  (746529, 445216, []),
  (483585, 166688, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, false), (80, true), (179, false)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, true), (214, false)]),
  (746529, 117536, []),
  (746529, 453408, [(59, false), (60, true), (61, true)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, false)]),
  (746529, 432800, [(59, false), (60, true), (61, true), (62, false)]),
  (483585, 445216, []),
  (483585, 1559328, [])
]

private def keys2 : List Key := [
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, true), (79, true), (80, true), (81, true), (82, false)]),
  (746529, 1624864, [(191, true)]),
  (483585, 1280800, []),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, true), (25, false), (29, true), (214, false)]),
  (483585, 236192, [(59, false), (60, true), (61, true), (62, false), (63, false)]),
  (483585, 1821472, []),
  (483585, 1231648, [(59, false), (60, true), (61, false), (62, true)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, true), (79, true), (80, false)]),
  (746529, 477984, []),
  (483585, 1624864, []),
  (483585, 1248032, []),
  (483585, 477984, []),
  (746529, 1755936, [(59, false), (60, true), (61, false)]),
  (483585, 117536, []),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, true), (79, true), (80, true), (81, false)]),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, true), (25, true), (214, true)]),
  (746529, 232224, []),
  (483585, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, true)]),
  (483585, 449184, [(59, true)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, true), (79, true), (80, true), (81, false)])
]

private def keys3 : List Key := [
  (483585, 236192, [(59, false), (60, true), (61, false), (62, false)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, true), (79, false)]),
  (483585, 1149728, []),
  (483585, 453408, []),
  (483585, 514720, []),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, false)]),
  (483585, 236192, [(59, false), (60, true), (61, false), (62, true)]),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, true), (214, false), (224, false)]),
  (746529, 35616, []),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, true), (214, false), (224, true), (80, true), (117, false)]),
  (483585, 1166112, []),
  (746529, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, true), (80, true)]),
  (483585, 35616, []),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, false), (29, true), (214, false)]),
  (483585, 55968, []),
  (746529, 55968, []),
  (483585, 912160, []),
  (483585, 252576, []),
  (483585, 486176, []),
  (483585, 481952, [(59, true)]),
  (746529, 432800, [(59, true)]),
  (746529, 105120, [(59, false), (79, false), (191, false), (133, true)]),
  (483585, 1526560, []),
  (746529, 1526560, []),
  (746529, 428832, []),
  (483585, 1542944, [])
]

private def keys4 : List Key := [
  (483585, 105120, [(59, false), (79, true), (178, true), (116, false)]),
  (483585, 576288, []),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, false), (29, false), (214, false)]),
  (746529, 1755936, [(59, false), (60, true), (61, true), (62, false)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, false)]),
  (746529, 236192, [(59, false), (60, true), (61, true), (62, true)]),
  (483585, 580256, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, true)]),
  (483585, 105120, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, false), (214, false)]),
  (746529, 1264416, [(203, true), (191, false), (214, false)]),
  (483585, 846624, []),
  (483585, 1264416, [(59, false), (60, true), (61, false), (62, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
