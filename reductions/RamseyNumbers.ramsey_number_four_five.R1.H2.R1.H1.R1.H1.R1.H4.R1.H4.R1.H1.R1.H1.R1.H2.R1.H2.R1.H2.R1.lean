import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (483585, 255136, [(59, false), (79, true)]),
  (746529, 179104, []),
  (746529, 522672, []),
  (746529, 255136, [(59, false), (60, true), (61, true), (62, false)]),
  (483585, 457376, []),
  (483585, 251552, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, false)]),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, false), (214, false), (224, true)]),
  (483585, 850592, []),
  (746529, 441248, []),
  (483585, 104096, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true)]),
  (746529, 391600, []),
  (483585, 1014432, [])
]

private def keys2 : List Key := [
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, true), (24, false), (27, true), (38, false)]),
  (483585, 759456, []),
  (483585, 255136, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, false), (25, true), (214, true)]),
  (746529, 233248, []),
  (746529, 1112736, []),
  (746529, 255648, []),
  (483585, 513696, []),
  (483585, 255136, [(59, true)]),
  (483585, 104096, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, false)]),
  (746529, 48032, []),
  (746529, 113568, []),
  (483585, 1568544, [])
]

private def keys3 : List Key := [
  (483585, 104096, [(59, false), (60, true), (61, true), (62, true)]),
  (746529, 495392, []),
  (746529, 642848, []),
  (483585, 783520, []),
  (746529, 104096, [(59, false), (60, true), (61, false), (62, true)]),
  (483585, 1047200, []),
  (746529, 1303712, []),
  (746529, 260528, []),
  (483585, 1686432, []),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, true)]),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, true), (214, false), (224, false)]),
  (746529, 783520, []),
  (483585, 255136, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, false), (25, false), (29, true), (214, true)]),
  (746529, 916128, []),
  (483585, 48032, []),
  (483585, 890528, []),
  (483585, 1037984, [])
]

private def keys4 : List Key := [
  (746529, 255136, [(59, false), (60, true), (61, false)]),
  (746529, 759456, []),
  (483585, 1041568, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
