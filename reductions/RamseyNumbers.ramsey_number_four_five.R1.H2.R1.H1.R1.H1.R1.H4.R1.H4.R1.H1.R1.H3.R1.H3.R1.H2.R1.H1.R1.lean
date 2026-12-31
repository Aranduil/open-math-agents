import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def keys1 : List Key := [(944196, 1788704, [(43, true), (29, false), (99, true), (71, true), (127, true)]), (944196, 481952, []), (944204, 2072056, [])]
private def keys2 : List Key := [(944196, 432800, []), (944196, 55968, []), (944196, 515952, [])]
private def keys3 : List Key := [(944204, 1788704, [(43, true), (29, false), (99, true), (71, true), (127, false)]), (944204, 64160, []), (944204, 2067824, [])]
private def keys4 : List Key := [(944204, 1788704, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true)]), (944196, 428832, []), (944196, 711328, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
