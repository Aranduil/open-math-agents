import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def keys1 : List Key := [(944196, 1755936, [(43, true), (29, false), (99, false)]), (944204, 494368, []), (944196, 1308320, [])]
private def keys2 : List Key := [(944196, 453408, []), (944196, 1510176, []), (944196, 511776, [])]
private def keys3 : List Key := [(944204, 477984, [(43, true)]), (944204, 187040, []), (944196, 499424, [])]
private def keys4 : List Key := [(944196, 1624864, []), (944196, 628384, []), (944204, 112544, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
