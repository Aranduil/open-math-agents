import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
private def keys1 : List Key := [
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, false)]),
  (1581345, 850592, []),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, true), (98, false)]),
  (1581345, 773920, []),
  (1581345, 104096, [(191, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true)]),
  (1581345, 513696, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, true), (32, true), (33, false), (34, false), (35, false), (36, false), (37, false)]),
  (666115, 913184, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, false), (214, true), (24, false), (30, false)]),
  (944196, 572320, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, true), (26, false), (30, true), (31, true)]),
  (666115, 783520, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, false), (28, true), (30, false)]),
  (944196, 513696, []),
  (944196, 104096, [(191, true)])
]

private def keys2 : List Key := [
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, true), (32, false)]),
  (944196, 522672, []),
  (666115, 104096, [(191, true)]),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, true), (28, true), (30, false)]),
  (1581345, 457376, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, true)]),
  (666115, 767136, []),
  (944196, 104096, [(191, false), (59, true), (98, false)]),
  (666115, 1014432, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, true), (31, true)]),
  (944196, 48032, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (27, true), (31, true), (32, true), (33, false), (34, true)]),
  (944196, 179104, []),
  (1581345, 2090144, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, true)]),
  (1581345, 1676960, []),
  (1581345, 2070176, [])
]

private def keys3 : List Key := [
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, true), (98, false), (116, true), (203, false), (214, true), (24, true), (30, true), (31, true), (32, true)]),
  (666115, 391840, []),
  (1581345, 1033376, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false), (214, true), (29, false), (23, false), (28, false)]),
  (944196, 495392, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, true), (32, true), (33, false), (34, false), (35, false), (36, false), (37, true)]),
  (944196, 457376, []),
  (1581345, 1817504, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, false), (28, true), (30, true), (31, true)]),
  (1581345, 251552, []),
  (1581345, 1014192, [])
]

private def keys4 : List Key := [
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, true), (24, false), (26, false)]),
  (944196, 1676960, []),
  (944196, 255136, [(59, false), (79, true), (25, false), (27, false), (29, false), (98, false), (116, true), (203, false), (214, true), (23, false), (24, false), (26, true), (28, false), (30, true), (31, true)]),
  (944196, 251552, []),
  (666115, 2065568, []),
  (944196, 255136, [(59, false), (79, true), (25, true), (98, false), (116, true), (203, false), (214, true), (23, true), (24, true), (31, true), (32, true), (33, false), (34, true)]),
  (666115, 890528, []),
  (944196, 104096, [(191, false), (59, false), (79, true), (25, false), (27, true), (98, false), (116, true), (203, false)]),
  (944196, 104096, [(191, false), (59, false), (79, false)]),
  (666115, 1565856, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
