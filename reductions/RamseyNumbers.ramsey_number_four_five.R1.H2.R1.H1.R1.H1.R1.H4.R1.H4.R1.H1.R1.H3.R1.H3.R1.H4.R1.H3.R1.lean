import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def keys1 : List Key := [(944196, 842400, []), (944204, 1624864, []), (944204, 255136, [])]
private def keys2 : List Key := [(944204, 842400, []), (944204, 628384, []), (944196, 511344, []), (944196, 255136, [])]
private def keys3 : List Key := [(944196, 187040, []), (944196, 494368, []), (944196, 445216, []), (944204, 636064, []), (944204, 232224, []), (944196, 495392, []), (944196, 477984, [(43, true), (29, true)]), (944204, 457376, []), (944204, 495392, []), (944204, 779892, []), (944196, 1755936, [(43, true), (29, true)])]
private def keys4 : List Key := [(944196, 1480624, []), (944196, 457376, []), (944204, 255408, []), (944196, 112544, []), (944196, 255408, []), (944196, 449184, []), (944204, 257392, []), (944196, 257392, []), (944204, 907936, []), (944204, 326304, []), (944196, 907936, []), (944196, 779892, []), (944204, 449184, []), (944196, 1284016, []), (944196, 241568, []), (944204, 1497008, []), (944196, 896928, []), (944204, 1284016, []), (944204, 499568, []), (944204, 1480624, []), (944196, 765812, []), (944204, 391600, []), (944196, 1497008, []), (944196, 249760, []), (944204, 1309344, []), (944204, 241568, []), (944196, 1047200, []), (944196, 1150752, []), (944196, 517552, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
