import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
open Finset SimpleGraph
open private Key Batch batch_append from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
private def keys1 : List Key := [
  (1714691, 1281952, []),
  (1714691, 1150880, []),
  (944204, 1281952, []),
  (944204, 1150880, []),
  (944204, 112544, []),
  (1714691, 505504, []),
  (1714691, 2065840, [])
]

private def keys2 : List Key := [
  (1714691, 255408, []),
  (1714691, 1308320, []),
  (944204, 1308320, []),
  (944204, 249760, []),
  (944204, 255408, []),
  (1714691, 243616, []),
  (944204, 243616, []),
  (1714691, 517552, []),
  (944204, 1033648, [])
]

private def keys3 : List Key := [
  (1714691, 233376, []),
  (1714691, 784032, []),
  (944204, 636832, []),
  (1714691, 249760, []),
  (944204, 241568, []),
  (944204, 1279920, []),
  (1714691, 636832, []),
  (1714691, 757664, []),
  (944204, 233376, []),
  (1714691, 1296304, [])
]

private def keys4 : List Key := [
  (944204, 1947296, []),
  (1714691, 896928, []),
  (1714691, 259744, []),
  (944204, 237216, []),
  (1714691, 521888, []),
  (944204, 767904, []),
  (1714691, 509360, []),
  (1714691, 765856, []),
  (1714691, 237216, []),
  (944204, 757664, []),
  (1714691, 782240, []),
  (1714691, 771504, []),
  (944204, 2065840, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact batch_append h1 (batch_append h2 (batch_append h3 (h4)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
