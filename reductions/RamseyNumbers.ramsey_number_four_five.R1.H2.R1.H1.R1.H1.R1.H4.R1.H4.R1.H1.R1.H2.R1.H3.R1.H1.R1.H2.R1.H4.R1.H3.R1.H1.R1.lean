import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, true), (116, true), (241, false)]),
  (1714691, 1510176, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, false)]),
  (1714691, 63648, [])
]

private def keys2 : List Key := [
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, false), (133, true)]),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, false)]),
  (944204, 1174304, []),
  (944204, 1013920, []),
  (1714691, 101152, []),
  (1714691, 1231648, [(79, true), (59, false), (116, false)])
]

private def keys3 : List Key := [
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (64, false)]),
  (1714691, 183072, [(79, false)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, false)]),
  (944204, 105120, [(79, true), (59, false), (233, true), (116, true), (98, false), (139, true)])
]

private def keys4 : List Key := [
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, true)]),
  (944204, 105120, [(79, true), (59, false), (233, true), (116, false)]),
  (1714691, 449184, [(79, true), (59, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
