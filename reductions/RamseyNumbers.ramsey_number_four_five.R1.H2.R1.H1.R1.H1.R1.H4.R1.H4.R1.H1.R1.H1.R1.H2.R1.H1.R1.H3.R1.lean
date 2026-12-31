import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
private def keys1 : List Key := [
  (483585, 183072, []),
  (483585, 232224, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, false)]),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, true), (25, false), (29, false), (214, false)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, false)]),
  (746529, 105120, [(59, false), (79, true), (191, false), (178, false), (98, false)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, false)]),
  (483585, 494368, []),
  (746529, 260256, []),
  (483585, 842400, []),
  (483585, 105120, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, false)]),
  (746529, 1046688, []),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, true), (79, true), (80, true), (81, true), (82, false)]),
  (746529, 1248032, []),
  (746529, 129696, []),
  (746529, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, false)]),
  (483585, 101152, []),
  (746529, 236192, [(59, false), (60, true), (61, false), (62, false)]),
  (483585, 256800, []),
  (483585, 125728, []),
  (483585, 1534752, []),
  (483585, 129696, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, true)]),
  (483585, 326304, []),
  (746529, 1006240, []),
  (746529, 1166112, []),
  (746529, 645792, []),
  (746529, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, false)])
]

private def keys2 : List Key := [
  (483585, 105120, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, true), (214, false)]),
  (746529, 121504, []),
  (483585, 432800, [(59, false), (60, false)]),
  (483585, 645792, []),
  (483585, 260768, []),
  (746529, 260768, []),
  (483585, 1436448, []),
  (483585, 973472, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, true)]),
  (483585, 1628832, []),
  (746529, 1628832, []),
  (483585, 1013920, []),
  (483585, 456864, []),
  (483585, 907936, []),
  (746529, 105120, [(59, false), (79, true), (191, false), (178, true), (116, true), (164, false), (98, true)]),
  (746529, 1231648, [(59, false), (60, true), (61, true), (62, false)]),
  (483585, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, false)]),
  (483585, 432800, [(59, false), (60, true), (61, true), (62, true)]),
  (746529, 772896, []),
  (746529, 1149728, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, false), (214, false)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, true), (179, true), (117, true)]),
  (746529, 2022048, []),
  (746529, 481952, []),
  (483585, 2038432, []),
  (483585, 1006240, []),
  (483585, 1501984, []),
  (746529, 1501984, []),
  (746529, 326304, []),
  (746529, 912160, [])
]

private def keys3 : List Key := [
  (746529, 105120, [(59, false), (79, true), (191, false), (178, false), (98, true), (116, false)]),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, true), (214, false), (224, true), (80, true), (117, true)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, true), (179, false)]),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, true), (214, true)]),
  (746529, 449184, [(59, true)]),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, true), (25, true), (214, false), (224, true), (80, false)]),
  (746529, 1624864, [(191, false), (59, false), (79, true)]),
  (746529, 580256, []),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, true), (81, true), (82, true)]),
  (483585, 432800, [(59, false), (60, true), (61, false), (62, false)]),
  (746529, 1231648, [(59, false), (60, true), (61, true), (62, true)]),
  (746529, 1624864, [(191, false), (59, false), (79, false)]),
  (483585, 1567520, []),
  (746529, 453408, [(59, false), (60, true), (61, false)]),
  (746529, 498336, []),
  (746529, 1280800, []),
  (746529, 1231648, [(59, false), (60, true), (61, false), (62, true), (63, false)]),
  (746529, 1264416, [(203, true), (191, false), (214, true), (224, false)]),
  (483585, 1297184, [])
]

private def keys4 : List Key := [
  (746529, 105120, [(59, false), (79, false), (191, false), (133, false)]),
  (483585, 1759904, []),
  (746529, 236192, [(59, false), (60, true), (61, false), (62, true)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, true), (81, true), (82, false), (83, true)]),
  (746529, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, false)]),
  (746529, 1755936, [(59, false), (60, true), (61, true), (62, true)]),
  (746529, 432800, [(59, false), (60, true), (61, false), (62, false)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, true), (179, true), (117, false), (150, false)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, true), (79, true), (80, true), (81, true), (82, true)]),
  (746529, 248608, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
