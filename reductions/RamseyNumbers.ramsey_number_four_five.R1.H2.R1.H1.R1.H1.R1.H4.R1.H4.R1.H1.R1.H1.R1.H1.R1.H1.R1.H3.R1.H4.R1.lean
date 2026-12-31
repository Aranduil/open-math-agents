import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1

open Finset SimpleGraph


set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem split_part : ∀ w ∈ ([243360, 117536, 382384, 241568, 636576, 233248, 112544, 645792, 251824, 457376, 382896, 326304, 1693344, 1431472, 626592, 510752, 1006240, 1218480, 519536, 515440, 166688, 757664, 1174304, 522912, 896928, 1296304, 511344, 257392, 520096, 636064, 101152, 519968, 129184, 636832, 1300400, 1291936, 1820080, 1566128, 1047920, 1043824, 1047200, 1430960, 1436448, 1557936, 1039856, 1568544, 1048224, 1562032, 1042080, 642976, 1440416, 1040032, 915060, 1035632, 1022624, 1821472, 1544096, 456864, 1048048, 1048288, 1560480, 1684640, 1945504, 35616, 913184, 1560352, 255920, 1822496, 1281824, 1542064, 1046688, 779892, 515820, 1543968, 63648, 2072048, 1280800, 1559328, 2022048] : List Nat),
    w ∈ ([243360, 117536, 382384, 241568, 636576, 233248, 112544, 645792, 251824, 457376, 382896, 326304, 1693344, 1431472, 626592, 510752, 1006240, 1218480, 519536, 515440, 166688, 757664, 1174304, 522912, 896928, 1296304] : List Nat) ∨ w ∈ ([511344, 257392, 520096, 636064, 101152, 519968, 129184, 636832, 1300400, 1291936, 1820080, 1566128, 1047920, 1043824, 1047200, 1430960, 1436448, 1557936, 1039856, 1568544, 1048224, 1562032, 1042080, 642976, 1440416, 1040032, 915060, 1035632, 1022624, 1821472, 1544096, 456864, 1048048, 1048288, 1560480, 1684640, 1945504, 35616, 913184, 1560352, 255920, 1822496, 1281824, 1542064, 1046688, 779892, 515820, 1543968, 63648, 2072048, 1280800, 1559328, 2022048] : List Nat) := by
  decide +kernel

def H1 : Prop :=
  ∀ w ∈ ([243360,117536,382384,241568,636576,233248,112544,645792,251824,457376,382896,326304,1693344,1431472,626592,510752,1006240,1218480,519536,515440,166688,757664,1174304,522912,896928,1296304] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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
  ∀ w ∈ ([511344,257392,520096,636064,101152,519968,129184,636832,1300400,1291936,1820080,1566128,1047920,1043824,1047200,1430960,1436448,1557936,1039856,1568544,1048224,1562032,1042080,642976,1440416,1040032,915060,1035632,1022624,1821472,1544096,456864,1048048,1048288,1560480,1684640,1945504,35616,913184,1560352,255920,1822496,1281824,1542064,1046688,779892,515820,1543968,63648,2072048,1280800,1559328,2022048] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  have hsplit := split_part
  rcases hsplit w hw with hw' | hw'
  · exact @h1 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  · exact @h2 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
