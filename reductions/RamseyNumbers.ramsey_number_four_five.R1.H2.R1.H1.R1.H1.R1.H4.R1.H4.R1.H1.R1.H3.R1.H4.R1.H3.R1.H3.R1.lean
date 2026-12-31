import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
open Finset SimpleGraph

private def keys1 : List Key := [(1714691, 105120, []), (1714691, 850592, [])]
private def keys2 : List Key := [(1714691, 486176, [(43, true), (29, false), (99, false)]), (1714691, 486176, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true)]), (1714691, 1014432, [])]
private def keys3 : List Key := [(1714691, 707360, [(43, false)]), (1714691, 636576, []), (483585, 636576, [])]
private def keys4 : List Key := [(483585, 1685152, []), (483585, 486176, [(43, true), (29, true)]), (1714691, 1152944, []), (483585, 382384, []), (1714691, 486176, [(43, true), (29, true)]), (483585, 441248, []), (1714691, 441248, []), (483585, 1152944, []), (1714691, 252576, []), (1714691, 382384, []), (1714691, 1628832, []), (1714691, 251552, []), (1714691, 1676960, []), (1714691, 237216, []), (483585, 251552, []), (483585, 509872, []), (1714691, 1291936, []), (1714691, 765856, []), (1714691, 1300400, []), (483585, 252576, []), (483585, 1628832, []), (483585, 1566640, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
