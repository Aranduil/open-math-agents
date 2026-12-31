import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
private def keys1 : List Key := [
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, true), (35, false), (60, true), (63, true), (100, true), (101, true), (104, true)]),
  (944196, 432800, [(59, false), (79, true), (25, false), (27, true), (98, true), (133, false)]),
  (944196, 1231648, [(59, false), (79, true), (25, false), (27, true), (98, false)]),
  (944196, 1755936, [(59, true), (98, false), (116, true), (25, false), (27, true), (203, true), (241, true)]),
  (944196, 1046688, []),
  (666115, 1231648, [(191, false), (214, true), (203, true)]),
  (944196, 1264416, [(214, true), (59, true), (98, false), (116, true), (203, true), (248, true), (241, true)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, true), (35, false), (60, true), (63, true), (100, true), (101, true), (104, false)]),
  (944196, 236192, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, true), (133, false)]),
  (666115, 183072, [(191, true)])
]

private def keys2 : List Key := [
  (944196, 1788704, [(214, true), (59, true), (98, false), (116, false)]),
  (944196, 477984, [(214, true), (59, false), (79, true), (203, true), (248, true), (241, true), (25, true)]),
  (944196, 105120, [(79, false), (133, false), (104, false), (164, false)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, true), (35, false), (60, true), (63, true), (100, true), (101, false)]),
  (944196, 121504, []),
  (1581345, 1046688, []),
  (1581345, 453408, []),
  (944196, 1264416, [(214, true), (59, false), (79, true), (203, true), (248, true), (241, true)]),
  (944196, 1231648, [(59, false), (79, true), (25, true), (98, true), (133, true), (178, true), (164, false), (203, false)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, false), (27, false), (29, false), (35, false), (60, true), (63, false)]),
  (944196, 1039008, [])
]

private def keys3 : List Key := [
  (944196, 1231648, [(59, false), (79, true), (25, false), (27, true), (98, true), (133, false)]),
  (944196, 1755936, [(59, true), (98, false), (116, true), (25, true), (203, true), (241, true)]),
  (1581345, 1116960, []),
  (666115, 1755936, [(191, true)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, false), (27, true), (35, false), (60, false)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, false), (27, false), (29, true), (35, false), (60, false)]),
  (1581345, 1174304, []),
  (944196, 1231648, [(59, false), (79, true), (25, true), (98, true), (133, true), (178, true), (164, false), (203, true)]),
  (666115, 187040, []),
  (666115, 522400, []),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, false), (27, false), (29, false), (35, false), (60, true), (63, true), (100, false)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, false), (27, false), (29, true), (35, false), (60, true), (63, true), (100, false)]),
  (666115, 105120, [(191, true)])
]

private def keys4 : List Key := [
  (666115, 1264416, [(203, true), (191, false), (224, true), (241, true)]),
  (1581345, 236192, []),
  (1581345, 907936, []),
  (666115, 1149728, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
