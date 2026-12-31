import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (193, false), (191, true), (224, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, true), (152, false)]),
  (1714691, 1755936, [(79, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, true)]),
  (1714691, 449184, [(79, false)]),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, false)]),
  (1714691, 1280800, []),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, false), (191, true), (133, true), (178, true), (164, true), (61, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, true), (36, true)]),
  (944204, 486176, [(214, false)]),
  (944204, 580256, [])
]

private def keys2 : List Key := [
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, false), (241, true), (207, true)]),
  (1714691, 105120, [(79, true), (59, true), (164, true), (214, false)]),
  (944204, 477984, [(214, false)]),
  (1714691, 187040, []),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (193, true)]),
  (1714691, 453408, [(79, true), (59, true), (164, true), (214, true), (98, true)]),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, false)]),
  (944204, 2071200, []),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (64, true), (62, true)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, true), (116, true), (241, true)])
]

private def keys3 : List Key := [
  (1714691, 121504, []),
  (1714691, 105120, [(79, true), (59, false), (116, false)])
]

private def keys4 : List Key := [
  (944204, 1788704, [(214, true), (233, true), (203, false), (79, false)]),
  (944204, 1628832, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
