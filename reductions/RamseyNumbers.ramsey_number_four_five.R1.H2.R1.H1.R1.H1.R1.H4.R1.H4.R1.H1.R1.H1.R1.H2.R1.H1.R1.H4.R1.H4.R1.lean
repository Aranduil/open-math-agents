import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
private def keys1 : List Key := [
  (746529, 432800, [(59, false), (60, true), (61, true), (62, true)]),
  (483585, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, true), (79, true), (80, false), (81, false)]),
  (483585, 1690400, []),
  (746529, 1308832, []),
  (746529, 891552, []),
  (746529, 776864, []),
  (483585, 891552, []),
  (746529, 101152, []),
  (483585, 1308832, []),
  (483585, 1116960, []),
  (746529, 63648, [])
]

private def keys2 : List Key := [
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, false), (80, true), (179, true), (117, true)]),
  (483585, 121504, []),
  (483585, 129184, []),
  (746529, 129184, []),
  (746529, 846624, []),
  (483585, 1174304, []),
  (746529, 522400, []),
  (746529, 1177760, []),
  (746529, 1174304, []),
  (483585, 522400, []),
  (746529, 105120, [(59, false), (79, true), (191, false), (178, true), (116, true), (164, false), (98, false)]),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, false), (98, false)]),
  (746529, 1116960, []),
  (746529, 1436448, []),
  (746529, 236192, [(59, true)]),
  (746529, 1231648, [(59, true)]),
  (483585, 1231648, [(59, false), (60, false)])
]

private def keys3 : List Key := [
  (483585, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, true), (79, true), (80, true)]),
  (746529, 711328, []),
  (746529, 1567520, []),
  (746529, 1039008, []),
  (483585, 236192, [(59, true)]),
  (746529, 1022624, []),
  (746529, 1821472, []),
  (746529, 1297184, []),
  (746529, 1542944, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, false), (80, false)]),
  (746529, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, false)]),
  (483585, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, false)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, false)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, false)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, true)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, true)]),
  (483585, 1264416, [(59, false), (60, false)]),
  (483585, 1264416, [(59, false), (60, true), (61, true), (62, false)]),
  (483585, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, true)]),
  (746529, 453408, [(59, false), (60, false)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, false)]),
  (483585, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, false)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, false)]),
  (483585, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, false)]),
  (483585, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, true)]),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, false)]),
  (483585, 105120, [(59, false), (79, false), (133, true), (178, true), (98, false)]),
  (483585, 432800, [(59, false), (60, true), (61, false), (62, true), (63, false)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, false)]),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, false)]),
  (746529, 236192, [(59, false), (60, false), (61, false)]),
  (483585, 236192, [(59, false), (60, false), (61, false)])
]

private def keys4 : List Key := [
  (746529, 449184, [(59, false), (60, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
