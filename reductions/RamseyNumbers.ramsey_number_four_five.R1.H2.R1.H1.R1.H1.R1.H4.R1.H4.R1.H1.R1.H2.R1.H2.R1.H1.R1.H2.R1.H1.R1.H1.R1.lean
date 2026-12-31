import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (480904, 1624864, [(59, false), (60, true), (61, false), (62, true), (63, false)]),
  (946323, 1567520, []),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, false)]),
  (480904, 1231648, [(59, false), (60, true), (61, true)]),
  (946323, 1177760, [])
]

private def keys2 : List Key := [
  (480904, 477984, [(59, false), (60, true), (61, false), (62, true), (63, false), (64, true), (65, true), (79, true)]),
  (946323, 1305376, []),
  (946323, 707360, [(59, true), (60, true)]),
  (480904, 1624864, [(59, false), (60, true), (61, true), (62, true)]),
  (480904, 1264416, [(203, true), (59, false), (79, false), (98, true), (133, true), (60, false)]),
  (946323, 1755936, [(59, false), (60, true), (61, true)]),
  (480904, 514720, []),
  (480904, 1788704, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, true), (79, false)]),
  (946323, 1690400, [])
]

private def keys3 : List Key := [
  (480904, 707360, [(59, true), (60, false), (61, true), (62, true), (63, false), (64, true)]),
  (946323, 912160, []),
  (480904, 707360, [(59, true), (60, true), (61, true)]),
  (480904, 236192, [(59, false), (60, true), (61, true)]),
  (480904, 1755936, [(79, true), (59, true), (164, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, false)]),
  (480904, 973472, []),
  (480904, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, false)]),
  (480904, 486176, [(203, true), (59, true), (98, true)]),
  (946323, 456864, [])
]

private def keys4 : List Key := [
  (480904, 1231648, [(59, true), (60, false), (61, true), (62, false)]),
  (480904, 1264416, [(203, true), (59, true), (98, true), (133, false), (149, true), (164, true), (178, false), (191, true), (233, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
