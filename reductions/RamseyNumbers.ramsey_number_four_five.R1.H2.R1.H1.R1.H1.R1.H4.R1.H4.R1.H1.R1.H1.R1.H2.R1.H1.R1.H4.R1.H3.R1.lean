import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
private def keys1 : List Key := [
  (483585, 248608, []),
  (483585, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, true), (79, false)]),
  (483585, 1022624, []),
  (483585, 105120, [(59, false), (79, false), (133, true), (178, false)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, false), (214, true)]),
  (746529, 105120, [(59, false), (79, true), (191, false), (178, true), (116, true), (164, true)]),
  (483585, 510752, []),
  (483585, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, false)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, false), (214, true)]),
  (483585, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, false), (79, false)]),
  (483585, 105120, [(59, true)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, false), (80, true), (179, true), (117, false), (150, true), (99, true)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, false), (80, true), (179, true), (117, true)]),
  (483585, 187040, []),
  (746529, 2038432, []),
  (746529, 456864, [])
]

private def keys2 : List Key := [
  (746529, 187040, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, true), (214, true)]),
  (746529, 64160, []),
  (746529, 1534752, []),
  (483585, 1231648, [(59, true)])
]

private def keys3 : List Key := [
  (483585, 236192, [(59, false), (60, true), (61, true), (62, true), (63, false)]),
  (746529, 1264416, [(203, false)]),
  (746529, 518944, []),
  (746529, 387872, []),
  (483585, 64160, []),
  (483585, 1112224, [])
]

private def keys4 : List Key := [
  (483585, 105120, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, true), (233, true)]),
  (483585, 711328, []),
  (746529, 125728, []),
  (483585, 260256, []),
  (746529, 166688, []),
  (483585, 428832, []),
  (483585, 776864, []),
  (746529, 1755936, [(59, true)]),
  (483585, 1046688, []),
  (746529, 1755936, [(59, false), (60, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
