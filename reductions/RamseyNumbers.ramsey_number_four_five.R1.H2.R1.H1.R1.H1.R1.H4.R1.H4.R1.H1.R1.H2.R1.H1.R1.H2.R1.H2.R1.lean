import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (1581345, 104096, [(191, false), (203, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, true), (38, false), (30, false), (31, true), (32, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, true), (38, false), (30, true), (31, true), (32, true)]),
  (666115, 495392, []),
  (666115, 63920, []),
  (944196, 255136, [(59, true), (98, false), (116, true), (25, false), (27, false), (29, true), (203, false)]),
  (666115, 457376, []),
  (944196, 521376, []),
  (666115, 104096, [(191, false), (203, false), (241, true), (214, true), (248, true), (224, false)]),
  (944196, 636064, []),
  (1581345, 2081952, []),
  (1581345, 104096, [(191, false), (203, false)]),
  (1581345, 703392, []),
  (1581345, 1045664, []),
  (1581345, 255136, []),
  (666115, 759456, []),
  (1581345, 102176, []),
  (944196, 255648, [(191, false)]),
  (666115, 517792, [])
]

private def keys2 : List Key := [
  (944196, 255136, [(59, true), (98, false), (116, true), (25, false), (27, false), (29, true), (203, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, false), (28, true), (31, false)]),
  (944196, 2065568, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, true), (241, false)]),
  (944196, 255136, [(59, true), (98, false), (116, true), (25, false), (27, true), (203, false), (214, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, false), (30, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, false), (28, true), (30, true), (31, false)]),
  (1581345, 1046960, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (27, true), (31, true), (32, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, true), (38, false), (30, true), (31, true), (32, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, true), (28, false), (30, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, true), (28, false), (30, true), (31, false)]),
  (1581345, 1041568, []),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, false)]),
  (666115, 703392, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, true), (32, true), (33, false), (34, false), (35, false), (36, true)]),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, false), (30, true), (31, false)])
]

private def keys3 : List Key := [
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (27, true), (31, true), (32, true), (33, false), (34, false)]),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, false)]),
  (944196, 1045664, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, true), (241, false)]),
  (666115, 850592, []),
  (1581345, 1178272, []),
  (944196, 628384, [(59, false)]),
  (944196, 255136, [(59, true), (98, false), (116, true), (25, true), (203, false), (214, false)]),
  (666115, 1808032, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, true), (28, true), (31, true), (32, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (26, true), (28, false), (31, false)]),
  (944196, 1543968, [])
]

private def keys4 : List Key := [
  (666115, 104096, [(191, false), (203, false), (241, true), (214, true), (248, true), (224, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, false), (28, true), (31, true), (32, false)]),
  (666115, 1440416, []),
  (944196, 255136, [(59, true), (98, false), (116, true), (25, true), (203, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, true), (38, false), (30, false), (31, false)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, true)]),
  (666115, 255136, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, false), (214, true), (24, false), (30, true), (31, false)]),
  (666115, 642848, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (26, true), (28, true), (31, true), (32, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, true), (28, true), (30, true), (31, true), (32, false)])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
