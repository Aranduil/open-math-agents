import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
private def keys1 : List Key := [
  (666115, 1264416, [(203, true), (191, false), (224, true), (241, false)]),
  (1581345, 477984, []),
  (944196, 432800, [(59, false), (79, true), (25, true), (98, true), (133, true)]),
  (944196, 432800, [(59, true), (98, true), (133, false), (149, false)]),
  (666115, 1046688, []),
  (944196, 477984, [(214, true), (59, true), (98, true)]),
  (944196, 1755936, [(59, false), (79, true), (25, true), (98, true), (133, true), (178, false)]),
  (944196, 477984, [(214, true), (59, false), (79, true), (203, true), (248, true), (241, false)]),
  (944196, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, false), (80, true), (81, false), (150, true)])
]

private def keys2 : List Key := [
  (944196, 1264416, [(214, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, false)]),
  (944196, 432800, [(59, false), (79, true), (25, false), (27, true), (98, false)]),
  (944196, 1755936, [(59, true), (98, false), (116, true), (25, false), (27, true), (203, false)]),
  (944196, 1231648, [(59, false), (79, true), (25, false), (27, true), (98, true), (133, true), (178, true), (164, true)]),
  (944196, 1264416, [(214, true), (59, false), (79, false), (98, true), (133, true), (60, false)]),
  (944196, 1264416, [(214, true), (59, false), (79, true), (203, false), (241, true)]),
  (944196, 1755936, [(59, true), (98, false), (116, true), (25, true), (203, false), (214, false)]),
  (944196, 477984, [(214, true), (59, false), (79, true), (203, false), (241, false)]),
  (944196, 1264416, [(214, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, true)]),
  (944196, 453408, [(59, false), (79, true), (25, true), (98, false)]),
  (666115, 1039008, [])
]

private def keys3 : List Key := [
  (944196, 842400, [(59, true)]),
  (1581345, 481952, []),
  (1581345, 456864, [])
]

private def keys4 : List Key := [
  (944196, 449184, [(59, false)]),
  (944196, 1755936, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, true), (133, true), (178, false)]),
  (944196, 477984, [(214, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
