import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
private def keys1 : List Key := [
  (944196, 1755936, [(59, false), (79, true), (25, false), (27, true), (98, true), (133, true), (178, true), (164, false)]),
  (666115, 1493792, []),
  (944196, 907936, []),
  (944196, 166688, []),
  (944196, 486176, [(214, true), (59, false), (79, false), (98, false)]),
  (944196, 105120, [(79, true), (59, false), (116, true), (98, false), (139, false), (25, false), (27, false), (29, true), (35, false), (60, true), (63, true), (100, true), (101, true), (104, false)]),
  (1581345, 129184, []),
  (944196, 707360, [(59, true), (98, false), (116, true), (25, false)]),
  (944196, 973472, [])
]

private def keys2 : List Key := [
  (666115, 1264416, [(203, false)]),
  (666115, 1013920, []),
  (666115, 432800, [(191, false)]),
  (666115, 129184, []),
  (944196, 481952, []),
  (944196, 1166112, []),
  (944196, 453408, [(59, true)]),
  (666115, 1534752, [])
]

private def keys3 : List Key := [
  (944196, 1788704, [(214, true), (59, true), (98, false), (116, true)]),
  (1581345, 645792, []),
  (666115, 477984, [(203, true), (191, false), (224, true)]),
  (1581345, 387872, []),
  (666115, 1559328, []),
  (944196, 486176, [(214, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, true), (203, true)]),
  (1581345, 256800, []),
  (1581345, 1264416, [(224, true), (214, false), (241, true)]),
  (1581345, 891552, []),
  (666115, 35616, [])
]

private def keys4 : List Key := [
  (944196, 105120, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, true), (150, false)]),
  (666115, 260768, []),
  (944196, 1231648, [(59, false), (79, true), (25, true), (98, true), (133, true), (178, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
