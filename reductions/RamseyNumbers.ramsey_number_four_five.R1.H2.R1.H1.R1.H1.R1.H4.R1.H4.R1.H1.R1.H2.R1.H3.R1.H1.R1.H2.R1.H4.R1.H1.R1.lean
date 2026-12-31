import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (193, false), (191, false)]),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (248, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, true), (133, false), (149, true), (178, true)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, false)]),
  (1714691, 1628832, []),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, false)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, true), (116, false)]),
  (944204, 1231648, [(79, true), (59, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, false)])
]

private def keys2 : List Key := [
  (944204, 105120, [(79, true), (59, false), (233, true), (116, true), (98, false), (139, false), (203, true)]),
  (1714691, 1006240, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, false), (179, false), (134, false), (117, true)]),
  (1714691, 494368, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, false), (133, false)]),
  (944204, 453408, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true)]),
  (1714691, 453408, [(79, true), (59, true), (164, true), (214, true), (98, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, true), (103, false), (133, true), (178, true), (149, true)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, true), (62, false), (165, true), (103, false)])
]

private def keys3 : List Key := [
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, true), (62, true)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, false), (170, false), (136, false)]),
  (1714691, 1264416, [(214, true), (79, false), (133, true), (61, false), (168, true), (134, false), (138, true)]),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, false), (133, false)]),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, false)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, false), (170, false), (136, true)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (193, false), (192, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, false)]),
  (1714691, 907936, [(79, true), (59, false)]),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, false), (133, true), (178, false)])
]

private def keys4 : List Key := [
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (193, false), (191, true), (207, false)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true), (170, false), (203, true), (224, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
