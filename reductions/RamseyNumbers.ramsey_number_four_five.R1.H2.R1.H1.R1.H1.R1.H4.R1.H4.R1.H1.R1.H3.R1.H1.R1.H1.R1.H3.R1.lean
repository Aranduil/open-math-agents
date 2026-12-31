import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1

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

private def bucket1 : List (Nat × Nat) := [(1581345, 1264416)]
private def bucket2 : List (Nat × Nat) := [(666115, 187040), (666115, 382384), (1581345, 382384), (746529, 1676960), (746529, 233376), (666115, 779380), (746529, 1691424), (1581345, 896928), (746529, 1675168), (1581345, 1014432), (666115, 1546160), (1581345, 520048), (746529, 518944), (666115, 645040), (746529, 778096), (666115, 784032), (746529, 520096), (1581345, 117536), (666115, 520048), (1581345, 1023648), (666115, 1565856), (1581345, 64160), (1581345, 166688), (746529, 2086560), (746529, 1046176), (746529, 63648), (1581345, 505760), (746529, 2065568)]
private def bucket3 : List (Nat × Nat) := [(666115, 1534752), (666115, 511344), (666115, 179104), (666115, 1284016), (746529, 767904), (746529, 645040), (1581345, 767136), (746529, 509360), (1581345, 1675168), (666115, 125728), (666115, 387872), (746529, 1815712), (666115, 1947296), (666115, 518944), (666115, 914864), (666115, 1562032), (746529, 759456), (666115, 515820), (746529, 1543968), (666115, 1047920), (666115, 2086560), (666115, 1286064), (1581345, 522400), (1581345, 1568672), (1581345, 1031392), (1581345, 515568), (666115, 1559328), (1581345, 1150752), (1581345, 1149728)]
private def bucket4 : List (Nat × Nat) := [(666115, 1014432), (1581345, 1284016), (746529, 1510176), (746529, 382384), (746529, 1291936), (746529, 1300400), (666115, 915060), (1581345, 248608), (746529, 1286000), (1581345, 233376), (666115, 248608), (666115, 497584), (746529, 515440), (666115, 117536), (746529, 782240), (746529, 915104), (666115, 759456), (1581345, 1374880), (1581345, 915060), (746529, 515568), (1581345, 1300400), (1581345, 1548208), (746529, 1286064), (1581345, 507376), (1581345, 499568), (1581345, 1832096), (1581345, 1047776), (746529, 1559328), (1581345, 2065568)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(1581345, 1264416), (666115, 187040), (666115, 1534752), (666115, 1014432), (1581345, 1284016), (666115, 511344), (666115, 382384), (746529, 1510176), (666115, 179104), (1581345, 382384), (746529, 382384), (666115, 1284016), (746529, 1676960), (746529, 1291936), (746529, 767904), (746529, 233376), (746529, 1300400), (746529, 645040), (666115, 779380), (666115, 915060), (1581345, 767136), (746529, 1691424), (1581345, 248608), (746529, 509360), (1581345, 896928), (746529, 1286000), (1581345, 1675168), (746529, 1675168), (1581345, 233376), (666115, 125728), (1581345, 1014432), (666115, 248608), (666115, 387872), (666115, 1546160), (666115, 497584), (746529, 1815712), (1581345, 520048), (746529, 515440), (666115, 1947296), (746529, 518944), (666115, 117536), (666115, 518944), (666115, 645040), (746529, 782240), (666115, 914864), (746529, 778096), (746529, 915104), (666115, 1562032), (666115, 784032), (666115, 759456), (746529, 759456), (746529, 520096), (1581345, 1374880), (666115, 515820), (1581345, 117536), (1581345, 915060), (746529, 1543968), (666115, 520048), (746529, 515568), (666115, 1047920), (1581345, 1023648), (1581345, 1300400), (666115, 2086560), (666115, 1565856), (1581345, 1548208), (666115, 1286064), (1581345, 64160), (746529, 1286064), (1581345, 522400), (1581345, 166688), (1581345, 507376), (1581345, 1568672), (746529, 2086560), (1581345, 1031392), (1581345, 499568), (746529, 1046176), (1581345, 1832096), (1581345, 515568), (746529, 63648), (666115, 1559328), (1581345, 1047776), (1581345, 505760), (1581345, 1150752), (746529, 1559328), (1581345, 1149728), (1581345, 2065568), (746529, 2065568)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
