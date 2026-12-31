import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

open Finset SimpleGraph


private def mWord : Nat := 15062688

private def column (j : Nat) : Nat := j * (j - 1) / 2

private def mVertex (i : Fin 8) : Fin 24 := ⟨2 + i.val, by omega⟩

private def bVertex (i : Fin 7) : Fin 24 := ⟨17 + i.val, by omega⟩

private def Case (a b : Nat) : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let M8 := univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
  (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
  (R.filter (G.Adj 0)).card = 7 →
  (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
  (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 24 →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
  (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 7 ≤ G.degree u ∧ G.degree u ≤ 13) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∃ x ∈ M8, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ a.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 8, i < j → (G.Adj (mVertex i) (mVertex j) ↔
    mWord.testBit (column j.val + i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj (bVertex i) (bVertex j) ↔
    b.testBit (column j.val + i.val) = true)) →
  False

private def bucket1 : List (Nat × Nat) := [(480904, 1264416)]
private def bucket2 : List (Nat × Nat) := [(946323, 1264416)]
private def bucket3 : List (Nat × Nat) := [(480904, 1248032), (480904, 1006240), (946323, 1006240), (480904, 255648), (946323, 1248032), (946323, 1303984), (946323, 255648), (946323, 243360), (480904, 1304496), (946323, 1430960), (946323, 1693344), (480904, 235168), (946323, 1496496), (480904, 513456), (480904, 1693344), (480904, 257904), (946323, 251824), (480904, 1303984), (480904, 1231648), (480904, 1290144), (946323, 757664), (480904, 645040), (946323, 1281952), (480904, 237488), (480904, 518944), (946323, 1286000), (480904, 1548144), (480904, 1281952), (480904, 1691424), (946323, 1286064), (480904, 1296304), (946323, 645040), (946323, 771504), (946323, 1304496), (480904, 1035632), (946323, 1031392), (946323, 113568), (946323, 237488), (480904, 515820), (480904, 777888), (480904, 642848), (946323, 1620896), (480904, 773920), (946323, 515744), (946323, 1231648), (480904, 515808), (480904, 497584), (946323, 1815712), (480904, 1047920), (946323, 521888), (946323, 517792), (946323, 1116960), (480904, 497312), (946323, 497312), (480904, 117536), (480904, 1815712), (480904, 1832096), (480904, 776864), (946323, 518944), (480904, 1031392), (946323, 1035632), (946323, 1832096), (946323, 498336), (946323, 117536), (480904, 498336), (480904, 63920), (946323, 244640), (946323, 1493792), (946323, 1047776), (946323, 2072224), (480904, 1047984), (480904, 1041840), (946323, 1013920), (480904, 2072224), (480904, 1040032), (946323, 1040032), (946323, 2090416), (946323, 1686432), (946323, 1149728), (946323, 63920), (480904, 1686432), (480904, 1037744), (946323, 1112496), (480904, 2065568), (946323, 2065568)]
private def bucket4 : List (Nat × Nat) := [(946323, 2038432), (480904, 2038432), (946323, 121504), (480904, 121504), (480904, 243360), (480904, 259744), (480904, 1013920), (946323, 235168), (480904, 1496496), (480904, 891552), (480904, 1286064), (946323, 783988), (480904, 1430960), (946323, 257904), (946323, 775840), (946323, 515808), (480904, 125728), (480904, 516016), (480904, 1286000), (946323, 1814388), (946323, 1290144), (946323, 891552), (946323, 259744), (480904, 1814388), (480904, 783988), (480904, 495520), (480904, 251824), (480904, 775840), (946323, 522672), (946323, 1691424), (946323, 1279920), (480904, 249632), (946323, 642848), (946323, 125728), (946323, 913312), (480904, 771504), (946323, 249632), (480904, 521888), (946323, 1548144), (946323, 1296304), (480904, 1279920), (946323, 513456), (480904, 973472), (946323, 773920), (946323, 456864), (480904, 113568), (480904, 515744), (480904, 517792), (480904, 757664), (480904, 913312), (946323, 515820), (480904, 1112496), (946323, 497584), (480904, 1116960), (946323, 495520), (946323, 777888), (946323, 516016), (480904, 244640), (946323, 1832608), (480904, 456864), (480904, 522672), (480904, 1832608), (946323, 1048048), (946323, 973472), (946323, 776864), (480904, 1620896), (946323, 1047920), (946323, 166688), (480904, 1493792), (946323, 1047984), (480904, 166688), (946323, 1112736), (480904, 1112736), (480904, 1048048), (946323, 1821472), (480904, 1821472), (480904, 1280800), (480904, 2090416), (480904, 1047776), (946323, 1280800), (480904, 1149728), (946323, 1037744), (480904, 1048056), (946323, 1041840), (946323, 1048056)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 a ha b hb G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ x ∈ ([946323, 480904] : List Nat), ∀ y ∈ ([166688, 1116960, 1149728, 1248032, 1280800, 117536, 1231648, 1264416, 1493792, 1821472, 125728, 518944, 456864, 1013920, 498336, 891552, 2038432, 121504, 776864, 973472, 1006240, 1112736, 113568, 244640, 1620896, 1686432, 63920, 522672, 1112496, 249632, 642848, 773920, 1691424, 2065568, 255648, 517792, 1815712, 1832096, 235168, 497312, 775840, 1693344, 243360, 259744, 521888, 1832608, 2072224, 515744, 777888, 1040032, 495520, 757664, 1281952, 1290144, 913312, 771504, 1041840, 1303984, 2090416, 1279920, 1296304, 1304496, 513456, 1037744, 1430960, 1496496, 497584, 251824, 645040, 1047984, 237488, 1286064, 516016, 1031392, 1047776, 515808, 1035632, 257904, 1047920, 1286000, 1548144, 1048048, 783988, 1814388, 1048056, 515820] : List Nat), (x, y) ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem a ha b hb
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
