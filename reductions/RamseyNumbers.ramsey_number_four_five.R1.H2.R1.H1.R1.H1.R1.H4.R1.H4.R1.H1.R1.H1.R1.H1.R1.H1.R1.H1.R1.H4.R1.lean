import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

open Finset SimpleGraph


set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem split_part : ∀ w ∈ ([1526560, 641824, 233376, 518944, 765856, 915104, 237216, 391840, 514720, 1620896, 637856, 1284016, 1305376, 521648, 782240, 1480624, 244640, 1303712, 914864, 1014432, 513968, 511904, 1685152, 515952, 1150880, 1178272, 1693616, 916128, 1374880, 1031664, 1820592, 503712, 513696, 521376, 783520, 515744, 1112736, 1546160, 1814388, 1298336, 768928, 1116960, 1037984, 518064, 517280, 1824416, 1548208, 1046176, 1690400, 1040096, 1047776, 1298208, 1031904, 1815712, 1562544, 1014192, 846624, 1547936, 1178032, 1832608, 499568, 507888, 1552288, 1297184, 506784, 507808, 507872, 2090416, 1046960, 1150752, 63920, 2090144, 1817504, 1033376, 1029280, 2072056, 2065568] : List Nat),
    w ∈ ([1526560, 641824, 233376, 518944, 765856, 915104, 237216, 391840, 514720, 1620896, 637856, 1284016, 1305376, 521648, 782240, 1480624, 244640, 1303712, 914864, 1014432, 513968, 511904, 1685152, 515952, 1150880, 1178272, 1693616, 916128, 1374880, 1031664, 1820592, 503712, 513696, 521376, 783520, 515744] : List Nat) ∨ w ∈ ([1112736, 1546160, 1814388, 1298336, 768928, 1116960, 1037984, 518064, 517280, 1824416, 1548208, 1046176, 1690400, 1040096, 1047776, 1298208, 1031904, 1815712, 1562544, 1014192, 846624, 1547936, 1178032, 1832608, 499568, 507888, 1552288, 1297184, 506784, 507808, 507872, 2090416, 1046960, 1150752, 63920, 2090144, 1817504, 1033376, 1029280, 2072056, 2065568] : List Nat) := by
  decide +kernel

def H1 : Prop :=
  ∀ w ∈ ([1526560,641824,233376,518944,765856,915104,237216,391840,514720,1620896,637856,1284016,1305376,521648,782240,1480624,244640,1303712,914864,1014432,513968,511904,1685152,515952,1150880,1178272,1693616,916128,1374880,1031664,1820592,503712,513696,521376,783520,515744] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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
  ∀ w ∈ ([1112736,1546160,1814388,1298336,768928,1116960,1037984,518064,517280,1824416,1548208,1046176,1690400,1040096,1047776,1298208,1031904,1815712,1562544,1014192,846624,1547936,1178032,1832608,499568,507888,1552288,1297184,506784,507808,507872,2090416,1046960,1150752,63920,2090144,1817504,1033376,1029280,2072056,2065568] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  have hsplit := split_part
  rcases hsplit w hw with hw' | hw'
  · exact @h1 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  · exact @h2 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
