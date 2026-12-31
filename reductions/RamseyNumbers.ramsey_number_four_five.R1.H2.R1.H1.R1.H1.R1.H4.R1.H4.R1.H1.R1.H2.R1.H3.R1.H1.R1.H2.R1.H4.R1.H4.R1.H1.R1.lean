import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (944204, 707360, [(79, true), (59, true), (233, false)]),
  (944204, 129696, []),
  (1714691, 232224, []),
  (944204, 912160, []),
  (944204, 846624, []),
  (1714691, 1039008, [])
]

private def keys2 : List Key := [
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, true), (101, false), (136, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, false)]),
  (944204, 641824, []),
  (1714691, 1567520, []),
  (944204, 1022624, []),
  (944204, 1039008, []),
  (1714691, 514720, []),
  (944204, 1305376, []),
  (1714691, 432800, [(79, true), (59, false), (116, false)]),
  (1714691, 1821472, []),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (214, true), (170, true)])
]

private def keys3 : List Key := [
  (944204, 518944, []),
  (1714691, 55968, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (193, false), (192, false), (91, true)]),
  (1714691, 1248032, []),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, false)])
]

private def keys4 : List Key := [
  (1714691, 641824, []),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (61, true)]),
  (944204, 232224, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, false), (60, false)]),
  (944204, 1788704, [(214, true), (233, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
