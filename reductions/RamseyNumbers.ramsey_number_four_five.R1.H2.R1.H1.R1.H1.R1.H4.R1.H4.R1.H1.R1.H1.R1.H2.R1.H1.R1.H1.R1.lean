import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
private def keys1 : List Key := [
  (483585, 39584, []),
  (746529, 1690400, []),
  (483585, 1231648, [(59, false), (60, true), (61, true)]),
  (483585, 432800, [(59, true)]),
  (746529, 1264416, [(203, true), (191, true), (59, false)]),
  (746529, 1013920, []),
  (483585, 1755936, []),
  (746529, 973472, []),
  (746529, 432800, [(59, false), (60, true), (61, false), (62, true)]),
  (746529, 907936, []),
  (746529, 1231648, [(59, false), (60, true), (61, false), (62, false), (63, true), (64, true), (65, true), (79, true), (80, false), (81, false)]),
  (483585, 387872, [])
]

private def keys2 : List Key := [
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, true), (81, true), (82, false), (83, false)]),
  (746529, 1788704, []),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, false)]),
  (746529, 510752, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, false), (60, true)]),
  (483585, 105120, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, true), (214, true)]),
  (483585, 707360, []),
  (483585, 105120, [(59, false), (79, false), (133, true), (178, true), (98, true), (149, false), (164, true), (25, false), (29, true), (214, false), (224, true)]),
  (746529, 256800, []),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, true), (25, true), (214, false)]),
  (483585, 518944, []),
  (483585, 449184, [(59, false)]),
  (483585, 1788704, []),
  (746529, 105120, [(59, false), (79, true), (191, false), (178, false), (98, true), (116, true)]),
  (483585, 1510176, [])
]

private def keys3 : List Key := [
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, true), (81, true), (82, false)]),
  (746529, 1510176, []),
  (483585, 1264416, [(59, false), (60, true), (61, true), (62, true), (63, false), (64, false), (65, false)]),
  (483585, 481952, [(59, false), (79, true)]),
  (746529, 1624864, [(191, false), (59, true)]),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, true), (25, false), (29, true), (214, true)]),
  (746529, 707360, []),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, false), (80, true), (179, true), (117, false), (150, true), (99, false), (165, false)]),
  (746529, 486176, []),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, true), (81, false)]),
  (483585, 105120, [(59, false), (79, false), (133, false), (178, true), (98, true), (164, true), (25, false), (29, false), (214, true)]),
  (746529, 1493792, []),
  (483585, 105120, [(59, false), (79, true), (178, true), (116, true), (164, true)]),
  (746529, 236192, [(59, false), (60, false), (61, true), (62, true), (63, true), (64, true), (65, true), (79, true), (80, false)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, false)]),
  (483585, 1493792, []),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, true), (81, false)])
]

private def keys4 : List Key := [
  (746529, 252576, []),
  (483585, 641824, []),
  (483585, 63648, []),
  (746529, 1264416, [(203, true), (191, false), (214, true), (224, true)]),
  (746529, 494368, []),
  (746529, 2071200, []),
  (483585, 236192, [(59, false), (60, true), (61, true), (62, true), (63, true)]),
  (746529, 453408, [(59, true)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, false), (29, true), (60, true)]),
  (746529, 183072, []),
  (483585, 236192, [(59, false), (60, false), (61, true), (62, true), (63, false), (64, true), (65, true), (79, true), (80, false)]),
  (483585, 105120, [(59, false), (79, true), (178, false), (98, true), (116, true), (25, true), (60, false), (80, false)]),
  (483585, 432800, [(59, false), (60, true), (61, true), (62, false)]),
  (746529, 576288, []),
  (746529, 1305376, []),
  (483585, 432800, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, false)]),
  (483585, 432800, [(59, false), (60, true), (61, false), (62, true), (63, true), (64, true)]),
  (746529, 449184, [(59, false), (60, true)]),
  (746529, 236192, [(59, false), (60, true), (61, true), (62, false), (63, false)]),
  (483585, 2071200, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
