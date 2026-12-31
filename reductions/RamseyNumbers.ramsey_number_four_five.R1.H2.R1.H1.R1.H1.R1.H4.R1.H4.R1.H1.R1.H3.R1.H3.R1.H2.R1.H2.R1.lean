import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def keys1 : List Key := [(944196, 1788704, [(43, true), (29, false), (99, true), (71, true), (127, false)]), (944204, 846624, []), (944196, 179104, [])]
private def keys2 : List Key := [(944204, 1788704, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false)]), (944204, 432800, []), (944204, 481952, []), (944204, 711328, [])]
private def keys3 : List Key := [(944196, 846624, []), (944196, 64160, []), (944204, 428832, []), (944204, 129696, []), (944204, 39584, []), (944196, 1029792, [])]
private def keys4 : List Key := [(944204, 906868, []), (944196, 906868, []), (944196, 129696, []), (944196, 1526560, []), (944204, 55968, []), (944204, 1526560, []), (944204, 1788704, [(43, true), (29, true)]), (944196, 1788704, [(43, true), (29, true)]), (944204, 645792, []), (944196, 255920, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
