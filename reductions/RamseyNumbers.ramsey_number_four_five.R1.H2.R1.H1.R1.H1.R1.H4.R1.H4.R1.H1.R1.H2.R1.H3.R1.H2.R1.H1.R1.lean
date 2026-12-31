import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
private def keys1 : List Key := [
  (944204, 628384, []),
  (944204, 913184, []),
  (1714691, 255648, []),
  (1714691, 783520, []),
  (1714691, 2065568, [])
]

private def keys2 : List Key := [
  (944204, 104096, [(191, false), (192, true)]),
  (944204, 495392, []),
  (944204, 104096, [(191, true)]),
  (1714691, 104096, [(191, false), (192, false), (79, true), (203, false), (206, false), (214, true), (227, true)]),
  (944204, 511776, []),
  (1714691, 104096, [(191, true)]),
  (1714691, 628384, [(79, true)]),
  (1714691, 457376, []),
  (944204, 1045664, []),
  (1714691, 104096, [(191, false), (192, true), (79, true), (205, true), (59, false), (116, true), (214, true), (98, false)]),
  (1714691, 104096, [(191, false), (192, true), (79, true), (205, true), (59, true), (164, true), (214, false)]),
  (944204, 1817504, [])
]

private def keys3 : List Key := [
  (944204, 104096, [(191, false), (192, false)]),
  (1714691, 255136, [(79, true), (59, true), (164, true), (214, true), (192, true)]),
  (944204, 1309104, [])
]

private def keys4 : List Key := [
  (944204, 255136, [(79, true), (59, false)]),
  (1714691, 104096, [(191, false), (192, true), (79, true), (205, true), (59, false), (116, true), (214, false)]),
  (1714691, 1178032, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
