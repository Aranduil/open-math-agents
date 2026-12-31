import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, false), (63, false), (64, true), (65, true), (79, true), (80, true), (81, false), (82, true)]),
  (946323, 125728, []),
  (480904, 477984, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true), (65, true), (79, true), (80, true)]),
  (946323, 2038432, []),
  (946323, 1755936, [(59, true), (60, false), (61, true), (62, false), (63, false), (64, true), (65, true), (79, true), (80, true), (81, false), (82, false)]),
  (946323, 129184, []),
  (480904, 707360, [(59, false), (60, true), (61, true), (62, false)]),
  (946323, 1297184, [])
]

private def keys2 : List Key := [
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, false), (151, false), (155, true), (63, false)]),
  (480904, 645792, []),
  (946323, 2022048, []),
  (480904, 1231648, [(59, false), (60, true), (61, false), (62, true), (63, false)]),
  (480904, 387872, []),
  (480904, 1149728, []),
  (480904, 907936, [(59, true), (60, true)]),
  (946323, 260768, []),
  (946323, 1821472, []),
  (480904, 1264416, [(203, true), (59, true), (98, false), (116, false), (133, true), (60, false), (80, false), (99, true), (134, false), (150, false)]),
  (946323, 1788704, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false)]),
  (480904, 260768, []),
  (480904, 498336, [(59, true)]),
  (946323, 1264416, [(59, false), (60, true), (61, false), (62, true), (63, false)])
]

private def keys3 : List Key := [
  (946323, 1264416, [(59, true), (60, false), (61, false), (62, true), (63, true), (64, false)]),
  (480904, 486176, [(203, true), (59, false), (79, true), (191, false), (248, false)]),
  (480904, 486176, [(203, true), (59, false), (79, false), (98, true), (133, false)])
]

private def keys4 : List Key := [
  (480904, 1788704, [(59, true), (60, false)]),
  (946323, 481952, []),
  (480904, 1264416, [(203, true), (59, true), (98, false), (116, false), (133, true), (60, false), (80, false), (99, true), (134, false), (150, true), (165, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
