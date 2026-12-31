import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
private def keys1 : List Key := [
  (1714691, 255136, [(79, true), (59, true), (164, true), (214, true), (192, false), (98, false)]),
  (1714691, 255136, [(79, true), (59, true), (164, true), (214, false)]),
  (1714691, 1033376, []),
  (1714691, 104096, [(191, false), (192, true), (79, true), (205, true), (59, true), (164, true), (214, true)]),
  (944204, 1178272, []),
  (1714691, 255136, [(79, true), (59, false), (116, true), (98, false), (214, true), (138, true)]),
  (944204, 255136, [(79, true), (59, true)]),
  (944204, 636064, []),
  (1714691, 255136, [(79, true), (59, false), (116, true), (98, false), (214, true), (138, false), (139, false), (192, false), (193, true), (203, false)]),
  (1714691, 104096, [(191, false), (192, true), (79, true), (205, true), (59, false), (116, true), (214, true), (98, true)]),
  (944204, 642848, [])
]

private def keys2 : List Key := [
  (1714691, 255136, [(79, true), (59, false), (116, true), (98, false), (214, true), (138, false), (139, false), (192, false), (193, true), (203, true)]),
  (1714691, 235168, []),
  (1714691, 233248, [])
]

private def keys3 : List Key := [
  (1714691, 104096, [(191, false), (192, false), (79, true), (203, false), (206, true)]),
  (1714691, 517792, []),
  (944204, 1047200, [])
]

private def keys4 : List Key := [
  (944204, 255648, []),
  (1714691, 703392, []),
  (1714691, 1150752, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
