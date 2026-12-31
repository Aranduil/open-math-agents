import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (27, true), (31, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, false), (214, true), (24, false), (30, true), (31, true), (32, false)]),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, true), (32, true), (33, false), (34, false), (35, true)]),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (27, true), (31, true), (32, true), (33, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (26, true), (28, true), (31, true), (32, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, true), (31, false)]),
  (944196, 255136, [(59, true), (98, false), (116, true), (25, false), (27, true), (203, true)]),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (27, false), (31, false)]),
  (944196, 1112496, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, true), (28, true), (31, true), (32, true)]),
  (944196, 1303712, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, false), (32, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, false)]),
  (944196, 1565856, []),
  (944196, 255136, [(59, true), (98, false), (116, true), (25, true), (203, false), (214, true)]),
  (666115, 104096, [(191, false), (203, false), (241, false)]),
  (1581345, 1150752, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, false), (214, true), (24, true), (30, false), (31, true), (32, true)]),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, true)]),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, true), (32, true), (33, true)]),
  (666115, 104096, [(191, false), (203, false), (241, true), (214, true), (248, false)])
]

private def keys2 : List Key := [
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, true), (38, false), (30, false), (31, true), (32, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, true), (28, false), (31, false)]),
  (1581345, 441248, []),
  (944196, 255136, [(59, true), (98, false), (116, true), (25, false), (27, false), (29, false), (203, false), (214, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, true), (28, true), (30, true), (31, false)]),
  (666115, 102176, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, true), (28, true), (31, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, true), (241, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, false), (214, true), (24, true), (30, true), (31, true), (32, false)]),
  (944196, 759456, []),
  (944196, 2070176, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (26, true), (28, true), (31, false)]),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, true)]),
  (1581345, 1037984, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, true), (38, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, true), (241, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, false), (214, true), (24, true), (30, false), (31, true), (32, false)]),
  (944196, 628384, [(59, true)])
]

private def keys3 : List Key := [
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (26, true), (28, false), (31, true), (32, true)]),
  (666115, 104096, [(191, false), (203, true)]),
  (666115, 1281824, []),
  (944196, 104096, [(191, false), (59, true), (98, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, false), (28, true), (31, true), (32, true)]),
  (1581345, 1112736, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, true), (28, true), (30, true), (31, true), (32, true)]),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, false)]),
  (944196, 497312, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, true), (28, false), (31, true), (32, true)]),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, false), (32, true)])
]

private def keys4 : List Key := [
  (1581345, 628384, []),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, false), (29, false), (98, true)]),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (27, false), (31, true), (32, false)]),
  (944196, 255136, [(59, true), (98, true)]),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, true), (98, true)]),
  (944196, 235168, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (27, false), (31, true), (32, true)]),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, true)]),
  (1581345, 1374880, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
