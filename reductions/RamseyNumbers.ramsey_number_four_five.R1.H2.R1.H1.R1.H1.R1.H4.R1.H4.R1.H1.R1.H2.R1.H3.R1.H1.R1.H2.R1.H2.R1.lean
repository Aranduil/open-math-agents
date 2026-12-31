import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
  (1714691, 260768, []),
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
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, false), (133, true), (178, true), (149, false)]),
  (1714691, 125728, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, false)]),
  (1714691, 907936, [(79, true), (59, true)]),
  (944204, 252576, []),
  (1714691, 1264416, [(214, false), (205, true)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true), (170, false), (203, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, true), (63, true), (100, false)]),
  (1714691, 477984, [(214, true), (79, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, true), (36, false), (60, true), (63, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (193, false), (192, false), (91, false)]),
  (1714691, 1624864, [(79, false)])
]

private def keys2 : List Key := [
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, false), (60, true), (63, true), (100, true)]),
  (1714691, 64160, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, false)]),
  (1714691, 1624864, [(79, true), (59, true)]),
  (944204, 117536, []),
  (1714691, 2022048, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, true), (100, false), (153, true), (134, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, true), (63, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (168, false)]),
  (1714691, 711328, []),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, true)]),
  (944204, 236192, []),
  (944204, 64160, []),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, false)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, true)]),
  (944204, 711328, []),
  (944204, 477984, [(214, true), (233, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (193, false), (191, true), (224, false), (228, false)]),
  (1714691, 891552, []),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, false)]),
  (944204, 891552, []),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, false), (151, false)]),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (214, false)]),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, true), (60, true), (63, false)]),
  (1714691, 453408, [(79, true), (59, false), (116, true), (98, true), (214, true)]),
  (944204, 1231648, [(79, false)]),
  (944204, 842400, [(79, true), (59, false)]),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, false), (139, false), (164, true)]),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, false), (116, false)]),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (168, true)])
]

private def keys3 : List Key := [
  (1714691, 1788704, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true)]),
  (944204, 183072, [(79, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, true), (60, true), (63, true), (100, false)]),
  (944204, 105120, [(79, false)]),
  (1714691, 1493792, []),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, true), (98, false)]),
  (1714691, 39584, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, false)]),
  (944204, 576288, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, true), (103, false), (133, false)]),
  (944204, 183072, [(79, true), (59, false)]),
  (1714691, 432800, [(79, true), (59, false), (116, true), (98, true), (214, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, true), (63, true), (100, true)]),
  (944204, 55968, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, true)]),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, true)]),
  (944204, 1755936, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, false), (139, false), (168, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, true)]),
  (1714691, 576288, []),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, false)]),
  (944204, 1493792, [])
]

private def keys4 : List Key := [
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, false)]),
  (944204, 35616, []),
  (944204, 486176, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true)]),
  (944204, 432800, [(79, true), (59, true), (233, false)]),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, true), (25, false)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, false), (151, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, true), (60, true), (63, true), (100, true)]),
  (1714691, 453408, [(79, true), (59, false), (116, true), (98, true), (214, false)]),
  (1714691, 432800, [(79, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, true), (36, false), (60, true), (63, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (193, false), (191, true), (207, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, true), (100, false), (153, true), (134, true)]),
  (944204, 1559328, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, true), (101, false), (136, true), (135, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, false), (60, true), (63, false)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, false), (170, true)]),
  (1714691, 1624864, [(79, true), (59, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (224, true), (241, true)]),
  (1714691, 1022624, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, true), (36, false), (60, true), (63, true), (100, true)]),
  (944204, 842400, [(79, false)]),
  (944204, 1177760, []),
  (1714691, 1788704, [(214, true), (79, false)]),
  (944204, 453408, [(79, true), (59, true), (233, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
