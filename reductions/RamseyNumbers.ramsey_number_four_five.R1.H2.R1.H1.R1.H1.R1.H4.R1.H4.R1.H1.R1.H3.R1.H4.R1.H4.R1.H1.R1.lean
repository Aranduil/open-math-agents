import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
open Finset SimpleGraph

private def keys1 : List Key := [(1714691, 477984, []), (1714691, 495392, []), (483585, 1564016, [])]
private def keys2 : List Key := [(483585, 477984, [(43, true), (29, false)]), (483585, 445216, []), (483585, 509088, [])]
private def keys3 : List Key := [(483585, 453408, []), (1714691, 187040, []), (483585, 1308320, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3
  exact batch_append h1 (batch_append h2 (h3))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
