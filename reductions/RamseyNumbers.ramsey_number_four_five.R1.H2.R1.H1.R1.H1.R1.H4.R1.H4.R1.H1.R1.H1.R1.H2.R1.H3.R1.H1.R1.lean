import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
private def keys1 : List Key := [
  (483585, 243360, []),
  (746529, 243360, []),
  (483585, 499360, []),
  (746529, 499360, []),
  (483585, 241568, []),
  (746529, 233376, [])
]

private def keys2 : List Key := [
  (746529, 636576, []),
  (483585, 255408, []),
  (483585, 112544, []),
  (746529, 255408, []),
  (483585, 233376, []),
  (746529, 243616, []),
  (746529, 112544, []),
  (483585, 237216, []),
  (483585, 636576, []),
  (483585, 767904, []),
  (746529, 249760, []),
  (746529, 771504, []),
  (746529, 259744, []),
  (746529, 1023648, [])
]

private def keys3 : List Key := [
  (483585, 636832, []),
  (746529, 241568, []),
  (746529, 1303984, []),
  (746529, 1279920, []),
  (483585, 243616, []),
  (746529, 765856, []),
  (483585, 1303984, []),
  (746529, 626592, []),
  (746529, 237216, []),
  (483585, 1685152, []),
  (746529, 372640, []),
  (483585, 1296304, []),
  (483585, 372640, []),
  (483585, 765856, []),
  (746529, 1291936, []),
  (483585, 1291936, []),
  (746529, 509872, []),
  (483585, 1279920, [])
]

private def keys4 : List Key := [
  (483585, 626592, []),
  (483585, 249760, []),
  (483585, 509872, []),
  (483585, 507808, []),
  (746529, 636832, []),
  (483585, 757664, []),
  (483585, 259744, []),
  (746529, 767904, []),
  (746529, 784032, []),
  (746529, 509360, []),
  (746529, 1685152, []),
  (746529, 255920, []),
  (746529, 757664, []),
  (483585, 771504, []),
  (746529, 505504, []),
  (746529, 520096, []),
  (483585, 520096, []),
  (746529, 782240, []),
  (746529, 1290144, []),
  (483585, 896928, []),
  (746529, 1685408, []),
  (483585, 774048, []),
  (483585, 1558448, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
