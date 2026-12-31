import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
private def keys1 : List Key := [
  (944196, 486176, [(214, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, true)]),
  (944196, 1755936, [(59, true), (98, true), (133, false), (149, true), (164, false)]),
  (944196, 477984, [(214, true), (59, false), (79, false), (98, true), (133, false)]),
  (944196, 1264416, [(214, true), (59, false), (79, true), (203, true), (248, true), (241, false)]),
  (944196, 55968, []),
  (666115, 1624864, []),
  (944196, 1006240, []),
  (944196, 1231648, [(59, true), (98, false)]),
  (944196, 445216, [])
]

private def keys2 : List Key := [
  (666115, 105120, [(191, false), (214, true), (203, true), (224, false)]),
  (944196, 129696, []),
  (666115, 1231648, [(191, false), (214, true), (203, false)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, true)]),
  (944196, 1755936, [(59, true), (98, false), (116, true), (25, false), (27, false), (29, true), (203, false), (214, true)]),
  (944196, 236192, [(59, false), (79, true), (25, true), (98, true), (133, false)]),
  (944196, 187040, []),
  (944196, 236192, [(59, false), (79, true), (25, true), (98, false)])
]

private def keys3 : List Key := [
  (944196, 1755936, [(59, true), (98, false), (116, true), (25, false), (27, false), (29, false), (203, true), (241, false)]),
  (944196, 1755936, [(59, true), (98, false), (116, false), (133, true)])
]

private def keys4 : List Key := [
  (944196, 486176, [(214, false)]),
  (944196, 641824, []),
  (666115, 1231648, [(191, true)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
