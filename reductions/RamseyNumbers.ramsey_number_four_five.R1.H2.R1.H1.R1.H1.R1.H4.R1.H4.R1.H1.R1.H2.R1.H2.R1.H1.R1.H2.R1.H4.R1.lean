import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (946323, 1755936, [(59, true), (60, false), (61, false)]),
  (480904, 428832, []),
  (480904, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, true), (80, false), (81, false), (82, true), (83, false)]),
  (480904, 1264416, [(203, true), (59, true), (98, true), (133, false), (149, true), (164, true), (178, false), (191, true), (233, true), (224, false)]),
  (946323, 1264416, [(59, true), (60, true), (61, true), (62, true)]),
  (480904, 477984, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, true), (79, false)]),
  (480904, 486176, [(203, true), (59, true), (98, false), (116, true), (191, true), (233, true), (224, false)]),
  (480904, 477984, [(59, true), (60, false), (61, true), (62, true)]),
  (480904, 105120, [(59, false), (60, false)]),
  (946323, 1006240, []),
  (480904, 183072, [(59, false), (60, true), (61, false)]),
  (480904, 842400, [(59, true), (60, false)]),
  (480904, 1624864, [(59, false), (60, true), (61, true), (62, false), (63, false), (64, true), (65, true), (79, true), (80, false)]),
  (480904, 1264416, [(203, true), (59, false), (79, true), (191, false), (248, true), (224, false)]),
  (480904, 707360, [(59, true), (60, true), (61, false), (62, false)]),
  (946323, 1264416, [(59, true), (60, false), (61, false), (62, true), (63, false)]),
  (480904, 1264416, [(203, false), (59, true)]),
  (480904, 105120, [(59, true), (60, false)]),
  (480904, 1624864, [(59, false), (60, true), (61, true), (62, false), (63, false), (64, true), (65, true), (79, true), (80, true)]),
  (480904, 1759904, []),
  (480904, 772896, []),
  (480904, 518944, []),
  (946323, 842400, [(59, false)]),
  (946323, 772896, []),
  (480904, 183072, [(59, false), (60, true), (61, true), (62, false)]),
  (480904, 105120, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, true), (65, false), (79, false)])
]

private def keys2 : List Key := [
  (946323, 449184, [(59, false)]),
  (480904, 1264416, [(203, true), (59, true), (98, true), (133, true)]),
  (480904, 486176, [(203, true), (59, false), (79, true), (191, true), (233, true), (224, false), (241, true), (25, false), (27, false), (29, false)]),
  (480904, 105120, [(59, false), (60, true), (61, true), (62, true), (63, true), (64, true), (65, false)]),
  (946323, 486176, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, false), (65, true), (79, true)]),
  (480904, 187040, []),
  (480904, 842400, [(59, true), (60, true)]),
  (480904, 1231648, [(59, true), (60, true)]),
  (480904, 432800, [(59, false), (60, true), (61, true), (62, false)]),
  (480904, 1788704, [(59, true), (60, true), (61, true), (62, true), (63, false), (64, false)]),
  (946323, 1264416, [(59, true), (60, true), (61, true), (62, false), (63, true), (64, true)]),
  (480904, 486176, [(203, true), (59, false), (79, true), (191, false), (248, true), (224, false)]),
  (946323, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, true), (79, false)]),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, true), (191, false)]),
  (480904, 105120, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, false)]),
  (480904, 477984, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, true), (65, true), (79, false)]),
  (480904, 432800, [(59, false), (60, true), (61, true), (62, true)]),
  (480904, 453408, [(59, true), (60, false), (61, true), (62, false), (63, false)]),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, true), (134, false), (150, false)]),
  (480904, 1231648, [(59, true), (60, false), (61, true), (62, true)]),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (103, true)]),
  (946323, 121504, []),
  (480904, 1755936, [(79, true), (59, true), (164, false)]),
  (480904, 1510176, []),
  (946323, 1264416, [(59, true), (60, true), (61, false), (62, true)]),
  (480904, 232224, [])
]

private def keys3 : List Key := [
  (946323, 1231648, [(59, false), (60, true), (61, true)]),
  (480904, 1264416, [(203, true), (59, true), (98, true), (133, false), (149, true), (164, true), (178, false), (191, false)]),
  (946323, 486176, [(59, true), (60, false)]),
  (480904, 486176, [(203, true), (59, true), (98, false), (116, true), (191, true), (233, true), (224, true)]),
  (480904, 477984, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, false), (79, false)]),
  (480904, 1755936, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (168, false), (178, false)]),
  (480904, 1624864, [(59, false), (60, true), (61, false), (62, true), (63, true)]),
  (480904, 707360, [(59, true), (60, false), (61, false)]),
  (946323, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, true), (79, true), (80, true)]),
  (946323, 486176, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, false), (65, true), (79, false)]),
  (480904, 248608, []),
  (480904, 105120, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, true), (65, true), (79, true), (80, true), (81, false), (82, false)]),
  (480904, 486176, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, true), (191, true), (233, true), (224, false)]),
  (480904, 477984, [(59, false), (60, true), (61, true), (62, false), (63, true), (64, true), (65, false), (79, false)]),
  (480904, 1624864, [(59, false), (60, true), (61, true), (62, false), (63, true)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, false), (63, false), (64, true), (65, true), (79, true), (80, false)]),
  (946323, 1788704, [(59, true), (60, false)]),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, false), (134, false), (150, true), (165, true), (179, false), (191, false)]),
  (946323, 477984, [(59, true), (60, false)]),
  (480904, 907936, [(59, false)]),
  (480904, 486176, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, true), (191, false)]),
  (946323, 1788704, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, true)]),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, true), (65, false)]),
  (946323, 486176, [(59, true), (60, true), (61, false)]),
  (480904, 477984, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, true), (79, true), (80, false)]),
  (480904, 105120, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, true), (79, true), (80, true), (81, false), (82, false)])
]

private def keys4 : List Key := [
  (480904, 494368, []),
  (480904, 1493792, []),
  (480904, 486176, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, true), (99, false), (117, true), (191, true), (233, true), (224, true)]),
  (480904, 1264416, [(203, true), (59, true), (98, true), (133, false), (149, true), (164, true), (178, true), (191, false)]),
  (480904, 1264416, [(203, true), (59, true), (98, false), (116, true), (191, true), (233, true), (224, false)]),
  (480904, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, true), (80, true)]),
  (480904, 1264416, [(203, true), (59, true), (98, true), (133, false), (149, true), (164, true), (178, false), (191, true), (233, true), (224, true)]),
  (946323, 326304, []),
  (480904, 121504, []),
  (946323, 449184, [(59, true)]),
  (480904, 1755936, [(79, true), (59, false), (116, true), (98, true), (133, false)]),
  (946323, 842400, [(59, true)]),
  (480904, 1264416, [(203, true), (59, false), (79, true), (191, true), (233, true), (224, false)]),
  (480904, 1755936, [(79, true), (59, false), (116, true), (98, true), (133, true), (104, false), (139, false), (168, false), (178, true), (164, false), (61, false)]),
  (480904, 707360, [(59, true), (60, true), (61, false), (62, true)]),
  (480904, 641824, []),
  (480904, 326304, []),
  (480904, 236192, [(59, true)]),
  (480904, 707360, [(59, false), (60, true), (61, true), (62, true)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
