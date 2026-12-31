import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (944204, 1624864, [(79, true)]),
  (1714691, 252576, []),
  (944204, 1567520, []),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, true)]),
  (1714691, 645792, []),
  (1714691, 449184, [(79, true), (59, true)]),
  (1714691, 117536, []),
  (1714691, 481952, [(193, false)]),
  (1714691, 260768, [])
]

private def keys2 : List Key := [
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, true), (133, false), (149, true), (178, false), (80, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, true), (60, true), (63, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, false)]),
  (1714691, 105120, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false)]),
  (944204, 1624864, [(79, false)]),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, true), (206, true), (98, false), (116, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, false)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, false), (149, false)]),
  (1714691, 1542944, []),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true)]),
  (1714691, 166688, []),
  (1714691, 973472, []),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, false)])
]

private def keys3 : List Key := [
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, false), (133, true), (178, true), (149, false)]),
  (1714691, 125728, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, false)]),
  (1714691, 907936, [(79, true), (59, true)]),
  (944204, 252576, []),
  (1714691, 1264416, [(214, false), (205, true)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true), (170, false), (203, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, true), (63, true), (100, false)]),
  (1714691, 477984, [(214, true), (79, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, true), (36, false), (60, true), (63, false)])
]

private def keys4 : List Key := [
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (193, false), (192, false), (91, false)]),
  (1714691, 1624864, [(79, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
