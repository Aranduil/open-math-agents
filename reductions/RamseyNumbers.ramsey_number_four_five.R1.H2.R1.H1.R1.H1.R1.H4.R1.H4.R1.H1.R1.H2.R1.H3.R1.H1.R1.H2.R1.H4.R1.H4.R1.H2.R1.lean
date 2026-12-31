import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (1714691, 842400, [(79, false)]),
  (944204, 1755936, [(79, true), (59, false), (233, false)]),
  (944204, 1526560, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, true), (25, true), (36, false), (60, true), (63, false)])
]

private def keys2 : List Key := [
  (1714691, 707360, [(79, true), (59, false), (116, true), (98, false)]),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, true), (101, false), (136, true), (135, true)]),
  (1714691, 1759904, []),
  (944204, 1248032, []),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, false)])
]

private def keys3 : List Key := [
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, true), (60, false)]),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, true)]),
  (1714691, 453408, [(79, true), (59, true), (164, true), (214, false)]),
  (1714691, 129184, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, true), (133, false), (149, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, false)]),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, false)])
]

private def keys4 : List Key := [
  (1714691, 432800, [(79, true), (59, true), (164, false)]),
  (1714691, 453408, [(79, false)]),
  (944204, 1759904, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, true), (60, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, false)]),
  (944204, 453408, [(79, true), (59, false), (233, true), (116, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, false)]),
  (1714691, 105120, [(79, false), (133, true)]),
  (1714691, 105120, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, false)]),
  (1714691, 1149728, []),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, true)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
