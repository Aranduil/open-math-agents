import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def keys1 : List Key := [(944196, 105120, [(43, true)]), (944204, 104096, []), (944196, 1039856, [])]
private def keys2 : List Key := [(944196, 486176, [(43, true), (29, false), (99, false)]), (944204, 105120, []), (944196, 1046176, [])]
private def keys3 : List Key := [(944204, 707360, [(43, false)]), (944196, 707360, [(43, false)]), (944196, 1685152, []), (944204, 1014432, []), (944196, 914864, [])]
private def keys4 : List Key := [(944204, 1178272, []), (944196, 1014432, []), (944204, 251552, []), (944196, 486176, [(43, true), (29, true)]), (944196, 1676960, []), (944204, 441248, []), (944196, 441248, []), (944196, 251552, []), (944196, 252576, []), (944196, 382384, []), (944204, 237216, []), (944204, 486176, [(43, true), (29, true)]), (944204, 252576, []), (944204, 236192, []), (944204, 509360, []), (944204, 1031664, []), (944196, 1628832, []), (944196, 237216, []), (944204, 1152944, []), (944196, 1152944, []), (944204, 636832, [])]

def H1 : Prop := Batch keys1
def H2 : Prop := Batch keys2
def H3 : Prop := Batch keys3
def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
