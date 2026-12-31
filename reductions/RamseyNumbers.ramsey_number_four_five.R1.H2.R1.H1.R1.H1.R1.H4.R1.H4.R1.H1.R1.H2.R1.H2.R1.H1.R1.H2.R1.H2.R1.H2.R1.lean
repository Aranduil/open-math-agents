import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, true), (133, false), (170, false), (149, true)]),
  (946323, 256800, []),
  (480904, 1112224, []),
  (480904, 1624864, [(59, true), (60, true)]),
  (946323, 39584, []),
  (480904, 1039008, []),
  (480904, 1788704, [(59, false), (60, true), (61, false), (62, false)]),
  (480904, 477984, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, true), (65, true), (79, true), (80, false)]),
  (480904, 1264416, [(203, true), (59, false), (79, true), (191, false), (248, false)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true)]),
  (480904, 449184, [(59, true), (60, true)]),
  (480904, 432800, [(59, true), (60, false), (61, false), (62, false)]),
  (480904, 486176, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, true), (134, false), (150, false)]),
  (480904, 486176, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, false)]),
  (480904, 1567520, []),
  (480904, 1280800, []),
  (946323, 1231648, [(59, false), (60, false)])
]

private def keys2 : List Key := [
  (480904, 105120, [(59, false), (60, true), (61, true), (62, true), (63, false)]),
  (480904, 2038432, []),
  (946323, 101152, []),
  (480904, 1755936, [(79, false)]),
  (480904, 63648, []),
  (480904, 1264416, [(203, true), (59, true), (98, true), (133, false), (149, false)]),
  (480904, 1559328, []),
  (946323, 63648, []),
  (480904, 486176, [(203, true), (59, false), (79, true), (191, true), (233, true), (224, false), (241, false)]),
  (480904, 1264416, [(203, true), (59, true), (98, false), (116, false), (133, true), (60, false), (80, false), (99, true), (134, false), (150, true), (165, true), (179, true)]),
  (480904, 477984, [(59, true), (60, true)]),
  (946323, 387872, []),
  (946323, 2071200, []),
  (946323, 1046688, []),
  (480904, 2022048, []),
  (480904, 1542944, []),
  (480904, 1788704, [(59, true), (60, true), (61, false), (62, true), (63, false)]),
  (480904, 1046688, []),
  (946323, 1542944, []),
  (946323, 1280800, []),
  (480904, 1755936, [(79, true), (59, false), (116, false)]),
  (480904, 1755936, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, true)]),
  (946323, 1559328, []),
  (480904, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, false)]),
  (480904, 1788704, [(59, false), (60, true), (61, false), (62, true), (63, false)]),
  (946323, 35616, []),
  (480904, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, false)]),
  (480904, 1788704, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, false)]),
  (480904, 477984, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, true), (65, false), (79, true)]),
  (480904, 260256, []),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, true)]),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, false), (151, false), (155, true), (63, true)]),
  (946323, 1264416, [(59, true), (60, false), (61, true), (62, false), (63, false), (64, false)]),
  (946323, 1264416, [(59, true), (60, false), (61, true), (62, false), (63, false), (64, true), (65, false)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, false), (63, false), (64, false)]),
  (480904, 486176, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, true), (134, false), (150, true), (165, true), (179, true)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, false)]),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, true), (134, true)]),
  (480904, 707360, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, false)]),
  (946323, 1264416, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, false)]),
  (480904, 1624864, [(59, false), (60, true), (61, true), (62, false), (63, false), (64, true), (65, false)]),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, false), (134, false), (150, false)]),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, true), (133, false), (170, true)]),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, false), (134, false), (150, true), (165, true), (179, true)]),
  (946323, 1264416, [(59, false), (60, false)]),
  (946323, 1264416, [(59, false), (60, true), (61, true), (62, false)]),
  (946323, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, true)]),
  (946323, 1755936, [(59, false), (60, false)]),
  (946323, 1788704, [(59, false), (60, false)]),
  (946323, 1788704, [(59, false), (60, true), (61, true), (62, false)]),
  (480904, 1231648, [(59, false), (60, false)]),
  (480904, 1624864, [(59, false), (60, false)]),
  (480904, 1788704, [(59, false), (60, false)]),
  (480904, 1788704, [(59, false), (60, true), (61, true), (62, false)]),
  (946323, 477984, [(59, false), (60, false)]),
  (946323, 707360, [(59, false), (60, false)]),
  (946323, 453408, [(59, false), (60, false)]),
  (946323, 486176, [(59, false), (60, false)]),
  (480904, 183072, [(59, false), (60, false)]),
  (480904, 477984, [(59, false), (60, false)]),
  (480904, 707360, [(59, false), (60, false)]),
  (480904, 1264416, [(203, true), (59, true), (98, false), (116, false), (133, true), (60, false), (80, false), (99, false)]),
  (480904, 453408, [(59, false), (60, false)]),
  (946323, 486176, [(59, false), (60, true), (61, true), (62, true)]),
  (480904, 477984, [(59, false), (60, true), (61, true), (62, true)]),
  (480904, 453408, [(59, true), (60, false), (61, true), (62, true)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, false), (63, true)]),
  (946323, 105120, [(59, false), (60, true), (61, true)]),
  (480904, 1534752, []),
  (946323, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, false)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, false), (63, false), (64, true), (65, false)]),
  (946323, 486176, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, false), (65, false)]),
  (480904, 477984, [(59, false), (60, true), (61, false), (62, true), (63, false), (64, true), (65, false)]),
  (480904, 477984, [(59, false), (60, true), (61, true), (62, false), (63, false), (64, true), (65, false)]),
  (480904, 1624864, [(59, false), (60, true), (61, true), (62, false), (63, false), (64, false)]),
  (480904, 477984, [(59, false), (60, true), (61, true), (62, false), (63, false), (64, false)]),
  (480904, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, false)]),
  (946323, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, false)]),
  (480904, 477984, [(59, false), (60, true), (61, false), (62, true), (63, false), (64, false)]),
  (480904, 477984, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, false)]),
  (480904, 1788704, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, false)]),
  (480904, 105120, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, false)]),
  (480904, 477984, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, false)]),
  (946323, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, true)]),
  (480904, 1788704, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, true)]),
  (480904, 105120, [(59, false), (60, true), (61, false), (62, true), (63, false)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, false), (63, false), (64, true), (65, true), (79, false)]),
  (946323, 1264416, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, false)]),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, false)]),
  (480904, 486176, [(203, true), (59, false), (79, false), (98, false)]),
  (946323, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, true)]),
  (946323, 1264416, [(59, true), (60, false), (61, true), (62, true), (63, true)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, true), (63, true)]),
  (946323, 1788704, [(59, false), (60, true), (61, true), (62, true), (63, true)]),
  (480904, 1788704, [(59, false), (60, true), (61, true), (62, true), (63, true)]),
  (480904, 707360, [(59, true), (60, false), (61, true), (62, true), (63, true)]),
  (480904, 1788704, [(59, true), (60, true), (61, true), (62, true), (63, true)])
]

private def keys3 : List Key := [
  (946323, 105120, [(59, false), (60, true), (61, false)]),
  (480904, 1166112, []),
  (480904, 1788704, [(59, true), (60, true), (61, false), (62, true), (63, true), (64, false)]),
  (480904, 477984, [(59, false), (60, true), (61, false), (62, false)]),
  (946323, 1264416, [(59, true), (60, false), (61, false), (62, false), (63, true)]),
  (480904, 105120, [(59, true), (60, true), (61, true), (62, false), (63, true), (64, false)]),
  (946323, 1264416, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, true)]),
  (946323, 891552, [])
]

private def keys4 : List Key := [
  (480904, 477984, [(59, true), (60, false), (61, true), (62, false)]),
  (946323, 232224, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
