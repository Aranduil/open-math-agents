import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
open Finset SimpleGraph

private def keys1 : List Key := [(483585, 104096, []), (483585, 1178272, []), (483585, 1820080, [])]
private def keys2 : List Key := [(1714691, 486176, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false)]), (1714691, 1178272, []), (483585, 1431472, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2
  exact batch_append h1 (h2)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
