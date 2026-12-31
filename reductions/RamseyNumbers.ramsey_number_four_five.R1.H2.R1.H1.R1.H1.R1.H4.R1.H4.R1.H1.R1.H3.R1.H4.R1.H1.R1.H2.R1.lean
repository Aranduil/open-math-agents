import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
open Finset SimpleGraph

private def keys1 : List Key := [(1714691, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false)]), (483585, 1248032, []), (1714691, 1006240, [])]
private def keys2 : List Key := [(483585, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, false), (33, true)]), (1714691, 2038432, []), (483585, 1264416, [(43, true), (29, true)]), (483585, 121504, []), (1714691, 1037744, [])]
private def keys3 : List Key := [(1714691, 1264416, [(43, true), (29, false), (99, false), (33, true), (148, true)]), (1714691, 255648, []), (1714691, 1814388, []), (1714691, 1496496, []), (483585, 255648, []), (1714691, 251824, []), (1714691, 1149728, [])]
private def keys4 : List Key := [(1714691, 1264416, [(43, true), (29, false), (99, false), (33, false)]), (1714691, 235168, []), (483585, 1279920, []), (1714691, 1264416, [(43, true), (29, true)]), (1714691, 243360, []), (1714691, 1693344, []), (483585, 243360, []), (483585, 1815712, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
