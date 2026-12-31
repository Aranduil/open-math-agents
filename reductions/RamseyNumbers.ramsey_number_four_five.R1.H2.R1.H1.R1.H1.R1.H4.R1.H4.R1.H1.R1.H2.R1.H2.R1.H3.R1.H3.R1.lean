import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
private def keys1 : List Key := [
  (946323, 1308320, []),
  (946323, 1290144, []),
  (946323, 255408, []),
  (480904, 233376, []),
  (480904, 112544, []),
  (480904, 255408, []),
  (480904, 259744, []),
  (480904, 243616, [])
]

private def keys2 : List Key := [
  (480904, 241568, []),
  (946323, 233376, []),
  (946323, 249760, []),
  (946323, 243616, []),
  (480904, 249760, []),
  (480904, 898720, []),
  (946323, 241568, []),
  (480904, 636832, []),
  (946323, 767904, []),
  (946323, 636832, []),
  (946323, 1285792, [])
]

private def keys3 : List Key := [
  (480904, 237216, []),
  (480904, 767904, []),
  (946323, 509872, []),
  (480904, 1947296, []),
  (480904, 771504, []),
  (946323, 765856, []),
  (946323, 757664, []),
  (480904, 372640, []),
  (480904, 896928, []),
  (480904, 765856, []),
  (946323, 509360, []),
  (480904, 1685408, []),
  (480904, 1279920, []),
  (480904, 1816224, [])
]

private def keys4 : List Key := [
  (946323, 505504, []),
  (480904, 509360, []),
  (946323, 626592, []),
  (480904, 1298336, []),
  (946323, 1279920, []),
  (480904, 1296304, []),
  (480904, 774048, []),
  (480904, 626592, []),
  (946323, 1816480, []),
  (946323, 1303984, []),
  (480904, 757664, []),
  (946323, 771504, []),
  (480904, 782240, []),
  (946323, 896928, []),
  (480904, 499360, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
