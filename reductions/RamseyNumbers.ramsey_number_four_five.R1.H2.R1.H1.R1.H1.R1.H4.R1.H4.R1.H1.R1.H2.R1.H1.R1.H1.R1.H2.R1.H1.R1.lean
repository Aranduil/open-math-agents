import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
private def keys1 : List Key := [
  (944196, 105120, [(79, true), (59, false), (116, true), (98, true), (133, false)]),
  (666115, 498336, []),
  (1581345, 105120, [(233, true), (214, false), (248, true), (224, true)]),
  (944196, 387872, []),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, false), (27, true), (35, false), (60, true), (63, true), (100, true), (101, true)]),
  (1581345, 576288, []),
  (1581345, 105120, [(233, false)]),
  (944196, 1624864, [(59, false)]),
  (666115, 772896, [])
]

private def keys2 : List Key := [
  (944196, 236192, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, true), (133, true)]),
  (666115, 486176, [(203, true), (191, true)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (164, false), (178, false)]),
  (944196, 486176, [(214, true), (59, false), (79, true), (203, false), (241, true), (248, true)]),
  (666115, 711328, []),
  (944196, 1149728, []),
  (944196, 707360, [(59, false), (79, true), (25, false)]),
  (944196, 486176, [(214, true), (59, false), (79, true), (203, false), (241, true), (248, false)]),
  (944196, 1264416, [(214, true), (59, true), (98, false), (116, false), (133, false)]),
  (944196, 432800, [(59, true), (98, true), (133, false), (149, true), (164, true)]),
  (944196, 1755936, [(59, false), (79, true), (25, true), (98, false)])
]

private def keys3 : List Key := [
  (944196, 1755936, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, true), (133, true), (178, true), (164, false)]),
  (666115, 518944, []),
  (666115, 105120, [(191, false), (214, true), (203, false), (224, true)]),
  (1581345, 117536, []),
  (944196, 707360, [(59, true), (98, false), (116, false)]),
  (666115, 445216, []),
  (1581345, 1567520, []),
  (944196, 449184, [(59, true)]),
  (666115, 707360, [(191, false), (214, false)])
]

private def keys4 : List Key := [
  (944196, 486176, [(214, true), (59, false), (79, true), (203, true), (248, true), (241, false)]),
  (944196, 129184, []),
  (944196, 486176, [(214, true), (59, false), (79, false), (98, true), (133, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
