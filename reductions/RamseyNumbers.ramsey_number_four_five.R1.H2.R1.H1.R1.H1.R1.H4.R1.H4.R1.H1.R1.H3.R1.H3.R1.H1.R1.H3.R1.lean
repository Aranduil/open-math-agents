import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def keys1 : List Key := [(944196, 1264416, [(43, true), (29, false), (99, false), (33, false)]), (944196, 1006240, []), (944204, 2038432, []), (944196, 259744, [])]
private def keys2 : List Key := [(944196, 1264416, [(43, true), (29, false), (99, false), (33, true)]), (944196, 1496496, []), (944204, 1013920, []), (944204, 1264416, [(43, true), (29, true)]), (944204, 251824, []), (944196, 1264416, [(43, true), (29, true)]), (944204, 243360, []), (944196, 243360, []), (944196, 1048056, [])]
private def keys3 : List Key := [(944196, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false)]), (944196, 1430960, []), (944204, 1430960, []), (944196, 783988, []), (944196, 257904, []), (944196, 255648, []), (944204, 257904, []), (944196, 891552, []), (944196, 645040, []), (944204, 783988, []), (944204, 1116960, [])]
private def keys4 : List Key := [(944204, 1264416, [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false)]), (944204, 1693344, []), (944196, 1303984, []), (944204, 125728, []), (944204, 1691424, []), (944196, 1296304, []), (944204, 891552, []), (944204, 235168, []), (944204, 1496496, []), (944196, 251824, []), (944196, 1693344, []), (944204, 1814388, []), (944204, 1281952, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
