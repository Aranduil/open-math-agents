import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
open Finset SimpleGraph

private def keys1 : List Key := [(1714691, 1624864, []), (483585, 1624864, []), (1714691, 255136, [])]
private def keys2 : List Key := [(1714691, 453408, [(43, false)]), (483585, 628384, []), (483585, 511344, []), (483585, 1045664, [])]
private def keys3 : List Key := [(1714691, 628384, []), (1714691, 511344, []), (1714691, 445216, []), (1714691, 494368, []), (1714691, 232224, []), (483585, 255136, [])]
private def keys4 : List Key := [(483585, 232224, []), (483585, 495392, []), (1714691, 636064, []), (483585, 636064, []), (483585, 457376, []), (483585, 779892, []), (483585, 477984, [(43, true), (29, true)]), (1714691, 255408, []), (1714691, 112544, []), (1714691, 457376, []), (483585, 255408, []), (483585, 1510176, []), (483585, 1284016, []), (1714691, 1510176, []), (483585, 257392, []), (1714691, 779892, []), (483585, 112544, []), (1714691, 1480624, []), (483585, 1480624, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
