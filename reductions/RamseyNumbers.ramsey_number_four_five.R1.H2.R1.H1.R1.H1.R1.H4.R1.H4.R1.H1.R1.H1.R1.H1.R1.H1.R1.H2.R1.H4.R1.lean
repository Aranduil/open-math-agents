import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1

open Finset SimpleGraph


set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem split_part : ∀ w ∈ ([1152944, 1510176, 179104, 129696, 249760, 1013920, 125728, 372640, 260768, 890528, 387872, 517792, 497312, 237488, 497584, 767648, 511776, 1788704, 259744, 521888, 771504, 1415088, 260256, 1290144, 898720, 505504, 1308832, 1305968, 784032, 102176, 767904, 522400, 260528, 1497008, 507616, 776864, 495392, 773920, 391600, 1496496, 1816480, 642848, 129456, 257904, 1177760, 509872, 1685408, 1308320, 913312, 1031392, 1816224, 1029792, 1567520, 1564016, 507376, 1279920, 912160, 515576, 779380, 1565856, 1808032, 1568672, 2072224, 1112496, 1033648, 1047984, 1047712, 1039864, 1691424, 505760, 1285792, 2072288, 1112224, 2071920, 1542944, 2067824, 1045936, 1041568, 2065840] : List Nat),
    w ∈ ([1152944, 1510176, 179104, 129696, 249760, 1013920, 125728, 372640, 260768, 890528, 387872, 517792, 497312, 237488, 497584, 767648, 511776, 1788704, 259744, 521888, 771504, 1415088, 260256, 1290144, 898720, 505504, 1308832, 1305968, 784032, 102176, 767904, 522400] : List Nat) ∨ w ∈ ([260528, 1497008, 507616, 776864, 495392, 773920, 391600, 1496496, 1816480, 642848, 129456, 257904, 1177760, 509872, 1685408, 1308320, 913312, 1031392, 1816224, 1029792, 1567520, 1564016, 507376, 1279920, 912160, 515576, 779380, 1565856, 1808032, 1568672, 2072224, 1112496, 1033648, 1047984, 1047712, 1039864, 1691424, 505760, 1285792, 2072288, 1112224, 2071920, 1542944, 2067824, 1045936, 1041568, 2065840] : List Nat) := by
  decide +kernel

def H1 : Prop :=
  ∀ w ∈ ([1152944,1510176,179104,129696,249760,1013920,125728,372640,260768,890528,387872,517792,497312,237488,497584,767648,511776,1788704,259744,521888,771504,1415088,260256,1290144,898720,505504,1308832,1305968,784032,102176,767904,522400] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (1581345 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

def H2 : Prop :=
  ∀ w ∈ ([260528,1497008,507616,776864,495392,773920,391600,1496496,1816480,642848,129456,257904,1177760,509872,1685408,1308320,913312,1031392,1816224,1029792,1567520,1564016,507376,1279920,912160,515576,779380,1565856,1808032,1568672,2072224,1112496,1033648,1047984,1047712,1039864,1691424,505760,1285792,2072288,1112224,2071920,1542944,2067824,1045936,1041568,2065840] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (1581345 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  have hsplit := split_part
  rcases hsplit w hw with hw' | hw'
  · exact @h1 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  · exact @h2 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
