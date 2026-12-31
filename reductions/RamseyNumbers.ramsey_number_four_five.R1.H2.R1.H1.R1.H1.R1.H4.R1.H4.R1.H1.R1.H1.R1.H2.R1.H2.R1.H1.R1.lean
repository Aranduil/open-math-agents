import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (483585, 235168, [(59, false)]),
  (483585, 642848, []),
  (746529, 104096, [(59, false), (60, false), (61, true), (62, true), (63, true)]),
  (746529, 519968, []),
  (746529, 235168, []),
  (746529, 244640, [])
]

private def keys2 : List Key := [
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, false), (214, true)]),
  (483585, 906912, []),
  (746529, 251552, [(59, false), (60, false)]),
  (746529, 1620896, []),
  (483585, 251552, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, false)]),
  (483585, 251552, [(59, false), (60, true)]),
  (483585, 495392, []),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, true), (24, true), (30, false)]),
  (483585, 233248, []),
  (746529, 104096, [(59, false), (60, false), (61, true), (62, false)])
]

private def keys3 : List Key := [
  (483585, 255136, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, false), (25, false), (29, false), (214, true)]),
  (746529, 850592, []),
  (483585, 2081952, []),
  (483585, 104096, [(59, false), (60, true), (61, false), (62, true)]),
  (746529, 457376, []),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, true), (24, true), (30, true)]),
  (483585, 249632, []),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, false)]),
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, true), (214, false), (224, true)]),
  (746529, 249632, []),
  (483585, 1029280, [])
]

private def keys4 : List Key := [
  (746529, 104096, [(59, false), (60, true), (61, true), (62, false)]),
  (483585, 179104, []),
  (746529, 1309104, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
