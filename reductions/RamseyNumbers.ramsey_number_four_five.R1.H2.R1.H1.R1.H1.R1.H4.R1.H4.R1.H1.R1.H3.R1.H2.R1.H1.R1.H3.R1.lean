import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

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

private def bucket1 : List (Nat × Nat) := [(480904, 1248032), (480904, 513456), (480904, 1303984), (480904, 645040), (946323, 1286000), (946323, 1286064), (946323, 1304496), (946323, 237488), (946323, 1620896), (480904, 515808), (946323, 521888), (946323, 497312), (480904, 776864), (946323, 1832096), (480904, 63920), (480904, 1047984), (946323, 2090416), (946323, 1686432), (480904, 1037744)]
private def bucket2 : List (Nat × Nat) := [(480904, 1006240), (946323, 255648), (946323, 1430960), (946323, 1496496), (946323, 251824), (946323, 757664), (480904, 518944), (480904, 1691424), (946323, 771504), (946323, 1031392), (480904, 777888), (946323, 515744), (480904, 1047920), (946323, 1116960), (480904, 1832096), (480904, 1031392), (946323, 117536), (946323, 244640), (480904, 1041840), (946323, 1040032), (946323, 1149728), (946323, 1112496)]
private def bucket3 : List (Nat × Nat) := [(946323, 1006240), (946323, 1303984), (946323, 243360), (946323, 1693344), (480904, 1693344), (480904, 1231648), (946323, 1281952), (480904, 1548144), (480904, 1296304), (480904, 1035632), (480904, 515820), (480904, 773920), (946323, 1815712), (480904, 497312), (480904, 1815712), (946323, 518944), (480904, 498336), (946323, 1493792), (946323, 1013920), (480904, 1040032), (946323, 63920), (480904, 2065568)]
private def bucket4 : List (Nat × Nat) := [(480904, 255648), (946323, 1248032), (480904, 1304496), (480904, 235168), (480904, 257904), (480904, 1290144), (480904, 237488), (480904, 1281952), (946323, 645040), (946323, 113568), (480904, 642848), (946323, 1231648), (480904, 497584), (946323, 517792), (480904, 117536), (946323, 1035632), (946323, 498336), (946323, 1047776), (946323, 2072224), (480904, 2072224), (480904, 1686432), (946323, 2065568)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(480904, 1248032), (480904, 1006240), (946323, 1006240), (480904, 255648), (946323, 1248032), (946323, 1303984), (946323, 255648), (946323, 243360), (480904, 1304496), (946323, 1430960), (946323, 1693344), (480904, 235168), (946323, 1496496), (480904, 513456), (480904, 1693344), (480904, 257904), (946323, 251824), (480904, 1303984), (480904, 1231648), (480904, 1290144), (946323, 757664), (480904, 645040), (946323, 1281952), (480904, 237488), (480904, 518944), (946323, 1286000), (480904, 1548144), (480904, 1281952), (480904, 1691424), (946323, 1286064), (480904, 1296304), (946323, 645040), (946323, 771504), (946323, 1304496), (480904, 1035632), (946323, 1031392), (946323, 113568), (946323, 237488), (480904, 515820), (480904, 777888), (480904, 642848), (946323, 1620896), (480904, 773920), (946323, 515744), (946323, 1231648), (480904, 515808), (480904, 497584), (946323, 1815712), (480904, 1047920), (946323, 521888), (946323, 517792), (946323, 1116960), (480904, 497312), (946323, 497312), (480904, 117536), (480904, 1815712), (480904, 1832096), (480904, 776864), (946323, 518944), (480904, 1031392), (946323, 1035632), (946323, 1832096), (946323, 498336), (946323, 117536), (480904, 498336), (480904, 63920), (946323, 244640), (946323, 1493792), (946323, 1047776), (946323, 2072224), (480904, 1047984), (480904, 1041840), (946323, 1013920), (480904, 2072224), (480904, 1040032), (946323, 1040032), (946323, 2090416), (946323, 1686432), (946323, 1149728), (946323, 63920), (480904, 1686432), (480904, 1037744), (946323, 1112496), (480904, 2065568), (946323, 2065568)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
