import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
open Finset SimpleGraph

private def keys1 : List Key := [(483585, 1264416, [(43, true), (29, false), (99, false)]), (1714691, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (148, true), (136, false), (134, false)]), (1714691, 1281952, []), (1714691, 891552, [])]
private def keys2 : List Key := [(1714691, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, false), (33, true), (35, false), (103, true), (86, true)]), (1714691, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, false), (33, false), (101, false)]), (483585, 259744, []), (483585, 1112736, [])]
private def keys3 : List Key := [(1714691, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, false), (33, true), (35, false), (103, true), (86, false)]), (1714691, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (148, true), (136, true)]), (1714691, 1430960, []), (1714691, 1264416, [(43, true), (29, false), (99, false), (33, true), (148, false)]), (1714691, 166688, [])]
private def keys4 : List Key := [(1714691, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, false), (33, true), (35, false), (103, false)]), (483585, 1304496, []), (483585, 1693344, []), (483585, 783988, []), (483585, 235168, []), (483585, 891552, []), (1714691, 645040, []), (483585, 1430960, []), (1714691, 783988, []), (1714691, 257904, []), (1714691, 1286000, []), (483585, 237488, []), (1714691, 259744, []), (483585, 251824, []), (483585, 513456, []), (1714691, 1290144, []), (1714691, 125728, []), (483585, 1231648, []), (1714691, 515820, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
