import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
private def keys1 : List Key := [
  (483585, 255136, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, false), (25, false), (29, false), (214, false)]),
  (483585, 511776, []),
  (483585, 129456, []),
  (746529, 1684640, []),
  (746529, 497312, []),
  (746529, 1560352, []),
  (746529, 522912, []),
  (483585, 506784, []),
  (483585, 636064, []),
  (483585, 1374880, []),
  (746529, 129456, []),
  (483585, 1112736, []),
  (746529, 506784, []),
  (746529, 63920, [])
]

private def keys2 : List Key := [
  (483585, 255136, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, true), (24, false), (27, false), (30, false)]),
  (483585, 522912, []),
  (483585, 251552, [(59, false), (60, false), (61, true), (62, true), (63, true)]),
  (746529, 1440416, []),
  (483585, 517280, []),
  (483585, 521376, []),
  (746529, 102176, []),
  (483585, 260528, []),
  (483585, 773920, []),
  (483585, 1684640, []),
  (746529, 517280, []),
  (483585, 913184, []),
  (483585, 441248, []),
  (746529, 768928, []),
  (746529, 509088, []),
  (746529, 1686432, []),
  (746529, 1042080, []),
  (483585, 767136, []),
  (746529, 2090144, [])
]

private def keys3 : List Key := [
  (483585, 104096, [(59, false), (60, false), (61, true), (62, true), (63, false)]),
  (483585, 104096, [(59, false), (60, true), (61, false), (62, false)]),
  (746529, 913184, []),
  (483585, 1309104, [])
]

private def keys4 : List Key := [
  (746529, 104096, [(59, false), (60, false), (61, true), (62, true), (63, false)]),
  (483585, 768928, []),
  (746529, 513696, []),
  (483585, 1808032, []),
  (746529, 1150752, []),
  (483585, 1440416, []),
  (746529, 637856, []),
  (483585, 509088, []),
  (483585, 637856, []),
  (483585, 1281824, []),
  (483585, 1565856, []),
  (746529, 1815712, []),
  (483585, 1298208, []),
  (746529, 1014192, []),
  (483585, 1815712, []),
  (746529, 1178032, []),
  (746529, 1568544, []),
  (483585, 1046960, []),
  (483585, 1832096, []),
  (746529, 1808032, []),
  (483585, 102176, []),
  (746529, 767136, []),
  (746529, 1037984, []),
  (746529, 1374880, []),
  (746529, 255136, [(59, true)]),
  (483585, 1021600, []),
  (746529, 1543968, []),
  (483585, 1543968, []),
  (483585, 255136, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, true)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
