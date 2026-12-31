import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, true), (62, true)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, false), (170, false), (136, false)])
]

private def keys2 : List Key := [
  (1714691, 1264416, [(214, true), (79, false), (133, true), (61, false), (168, true), (134, false), (138, true)]),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, false), (133, false)]),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, false)])
]

private def keys3 : List Key := [
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, false), (170, false), (136, true)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (193, false), (192, true)])
]

private def keys4 : List Key := [
  (1714691, 1755936, [(79, true), (59, true), (164, false)]),
  (1714691, 907936, [(79, true), (59, false)]),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, false), (133, true), (178, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
