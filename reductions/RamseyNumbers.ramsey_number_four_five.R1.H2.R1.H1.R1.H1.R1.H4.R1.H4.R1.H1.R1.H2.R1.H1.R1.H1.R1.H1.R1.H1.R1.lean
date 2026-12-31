import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
private def keys1 : List Key := [
  (944196, 183072, [(59, false)]),
  (666115, 846624, []),
  (944196, 1264416, [(214, true), (59, false), (79, false), (98, false)]),
  (944196, 1231648, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, true), (133, true), (178, true), (164, false)]),
  (1581345, 1308832, []),
  (666115, 453408, []),
  (1581345, 1006240, [])
]

private def keys2 : List Key := [
  (944196, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (170, false), (80, true), (81, true), (165, false)]),
  (666115, 912160, []),
  (944196, 1788704, [(214, true), (59, false)]),
  (1581345, 510752, []),
  (944196, 453408, [(59, false), (79, true), (25, false), (27, false), (29, false)]),
  (666115, 456864, []),
  (944196, 842400, [(59, false), (79, true), (25, false), (27, false)]),
  (1581345, 973472, []),
  (944196, 105120, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, true), (150, true)])
]

private def keys3 : List Key := [
  (944196, 477984, [(214, true), (59, false), (79, true), (203, false), (241, true), (248, true)]),
  (1581345, 776864, []),
  (666115, 707360, [(191, false), (214, true)]),
  (1581345, 518944, []),
  (944196, 1264416, [(214, true), (59, true), (98, false), (116, true), (203, false)]),
  (944196, 260256, []),
  (666115, 183072, [(191, false), (214, true)]),
  (666115, 1248032, []),
  (944196, 477984, [(214, true), (59, false), (79, false), (98, false)])
]

private def keys4 : List Key := [
  (944196, 1264416, [(214, true), (59, true), (98, false), (116, false), (133, true), (60, false)]),
  (1581345, 1526560, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
