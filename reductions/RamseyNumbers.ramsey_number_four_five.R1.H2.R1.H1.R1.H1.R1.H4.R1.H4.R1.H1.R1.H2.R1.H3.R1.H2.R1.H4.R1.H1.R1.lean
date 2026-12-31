import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
private def keys1 : List Key := [
  (1714691, 636064, []),
  (1714691, 104096, [(191, false), (192, true), (79, false)]),
  (944204, 517792, []),
  (1714691, 104096, [(191, false), (192, false), (79, true), (203, false), (206, false), (214, false)]),
  (1714691, 179104, []),
  (944204, 1150752, [])
]

private def keys2 : List Key := [
  (1714691, 255136, [(79, true), (59, false), (116, true), (98, false), (214, false)]),
  (944204, 251552, []),
  (1714691, 495392, []),
  (1714691, 509088, []),
  (1714691, 104096, [(191, false), (192, false), (79, false)]),
  (1714691, 251552, []),
  (944204, 767136, []),
  (1714691, 1543968, [])
]

private def keys3 : List Key := [
  (1714691, 391840, []),
  (944204, 179104, []),
  (944204, 906912, []),
  (944204, 509088, []),
  (1714691, 48032, []),
  (944204, 1676960, []),
  (1714691, 1014432, []),
  (1714691, 1309344, []),
  (944204, 48032, []),
  (1714691, 522912, []),
  (1714691, 1045664, [])
]

private def keys4 : List Key := [
  (1714691, 1693344, []),
  (944204, 457376, []),
  (944204, 1751968, []),
  (944204, 773920, []),
  (944204, 391840, []),
  (944204, 1693344, []),
  (1714691, 572320, []),
  (1714691, 391600, []),
  (944204, 391600, []),
  (1714691, 773920, []),
  (1714691, 506784, []),
  (1714691, 916128, []),
  (1714691, 767136, []),
  (1714691, 113568, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
