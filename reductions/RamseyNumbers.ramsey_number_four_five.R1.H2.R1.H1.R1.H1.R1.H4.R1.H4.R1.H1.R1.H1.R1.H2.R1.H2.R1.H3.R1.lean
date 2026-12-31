import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (746529, 255136, [(59, false), (60, true), (61, true), (62, true)]),
  (483585, 519968, []),
  (483585, 113568, []),
  (746529, 1014432, []),
  (746529, 517792, []),
  (746529, 1041568, []),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, true), (24, false), (27, false), (30, true)]),
  (483585, 1751968, []),
  (746529, 1751968, []),
  (746529, 1178272, []),
  (746529, 906912, []),
  (483585, 255136, [(59, false), (79, false), (133, false), (178, true), (98, false)]),
  (746529, 255136, [(59, false), (60, false)]),
  (483585, 775840, []),
  (483585, 517792, []),
  (746529, 391840, []),
  (746529, 890528, []),
  (483585, 1112496, []),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, true), (214, true)]),
  (746529, 104096, [(59, true)])
]

private def keys2 : List Key := [
  (746529, 251552, [(59, false), (60, true)]),
  (483585, 1676960, []),
  (483585, 1014192, []),
  (483585, 104096, [(59, false), (60, true), (61, true), (62, false)]),
  (483585, 1303712, []),
  (483585, 1620896, []),
  (746529, 636064, []),
  (746529, 521376, []),
  (483585, 1178272, []),
  (483585, 251552, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, false)]),
  (746529, 104096, [(59, false), (60, true), (61, false), (62, false)]),
  (483585, 1033376, []),
  (483585, 628384, []),
  (746529, 773920, []),
  (483585, 244640, []),
  (483585, 391600, []),
  (746529, 572320, []),
  (483585, 1693344, []),
  (483585, 497312, [])
]

private def keys3 : List Key := [
  (746529, 628384, []),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, false)]),
  (746529, 511776, []),
  (746529, 2065568, [])
]

private def keys4 : List Key := [
  (483585, 255648, []),
  (483585, 104096, [(59, true)]),
  (746529, 2081952, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
