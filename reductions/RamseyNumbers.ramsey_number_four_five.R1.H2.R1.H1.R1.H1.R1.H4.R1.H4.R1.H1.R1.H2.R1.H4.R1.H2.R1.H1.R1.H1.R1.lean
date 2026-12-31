import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
private def keys1 : List Key := [
  (483585, 255136, [(79, true), (59, false), (116, true), (98, false), (138, false), (139, false), (192, false), (224, true), (214, true), (25, true)]),
  (746529, 517280, [])
]

private def keys2 : List Key := [
  (483585, 255136, [(79, true), (59, false), (116, true), (98, false), (138, false), (139, false), (192, false), (224, true), (214, true), (25, false), (27, true), (37, false), (60, true)]),
  (746529, 441248, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  exact batch_append h1 (h2)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
