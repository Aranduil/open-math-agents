import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1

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

private def bucket1 : List (Nat × Nat) := [(746529, 129696), (666115, 1152944), (1581345, 1676960), (666115, 251824), (666115, 1286000), (1581345, 499632), (746529, 499632), (1581345, 125728), (1581345, 1309344), (1581345, 782240), (746529, 1031392), (1581345, 914864), (746529, 233248), (666115, 505760), (1581345, 778096), (746529, 117536), (1581345, 1562032), (1581345, 1546160), (1581345, 1047920), (1581345, 1815712), (1581345, 1691424), (666115, 1047776)]
private def bucket2 : List (Nat × Nat) := [(746529, 187040), (666115, 64160), (1581345, 511344), (746529, 179104), (1581345, 509360), (666115, 233376), (746529, 915060), (666115, 907936), (746529, 515820), (666115, 499632), (746529, 505760), (746529, 1047920), (666115, 233248), (746529, 1374880), (746529, 1548208), (746529, 1568672), (666115, 129184), (666115, 1808032), (666115, 2072288), (1581345, 63648), (666115, 63648), (746529, 1033648)]
private def bucket3 : List (Nat × Nat) := [(1581345, 187040), (1581345, 129696), (1581345, 387872), (1581345, 1152944), (1581345, 1628832), (746529, 1501984), (666115, 915104), (746529, 896928), (666115, 509360), (666115, 767904), (1581345, 645040), (666115, 1510176), (746529, 572320), (666115, 515440), (666115, 1374880), (666115, 507376), (746529, 520048), (746529, 1565856), (666115, 1014192), (666115, 522400), (1581345, 515820), (666115, 1033648), (746529, 2090416)]
private def bucket4 : List (Nat × Nat) := [(746529, 64160), (746529, 511344), (666115, 1676960), (746529, 907936), (1581345, 518944), (746529, 499568), (1581345, 759456), (666115, 711328), (1581345, 497584), (746529, 1832096), (1581345, 767904), (666115, 499568), (746529, 711328), (666115, 1031392), (1581345, 1947296), (666115, 1543968), (666115, 1557936), (666115, 1815712), (746529, 1023648), (1581345, 2072288), (666115, 1033376), (1581345, 1033376)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(746529, 129696), (746529, 187040), (1581345, 187040), (746529, 64160), (746529, 511344), (1581345, 129696), (666115, 64160), (666115, 1152944), (1581345, 387872), (1581345, 511344), (1581345, 1676960), (1581345, 1152944), (666115, 251824), (746529, 179104), (666115, 1676960), (1581345, 1628832), (666115, 1286000), (1581345, 509360), (746529, 907936), (746529, 1501984), (1581345, 499632), (666115, 233376), (1581345, 518944), (666115, 915104), (746529, 915060), (746529, 499632), (746529, 499568), (666115, 907936), (746529, 896928), (1581345, 125728), (1581345, 759456), (666115, 509360), (746529, 515820), (1581345, 1309344), (666115, 711328), (1581345, 497584), (1581345, 782240), (666115, 499632), (666115, 767904), (1581345, 645040), (746529, 1832096), (746529, 505760), (746529, 1031392), (1581345, 914864), (746529, 1047920), (1581345, 767904), (666115, 1510176), (666115, 233248), (746529, 233248), (666115, 499568), (746529, 572320), (746529, 711328), (666115, 515440), (666115, 505760), (746529, 1374880), (666115, 1374880), (666115, 1031392), (1581345, 778096), (746529, 1548208), (746529, 1568672), (746529, 117536), (666115, 507376), (1581345, 1947296), (666115, 1543968), (746529, 520048), (1581345, 1562032), (666115, 129184), (666115, 1557936), (1581345, 1546160), (666115, 1808032), (746529, 1565856), (666115, 1014192), (666115, 2072288), (1581345, 1047920), (666115, 1815712), (1581345, 1815712), (746529, 1023648), (666115, 522400), (1581345, 63648), (666115, 63648), (1581345, 2072288), (1581345, 515820), (1581345, 1691424), (746529, 1033648), (666115, 1047776), (666115, 1033376), (666115, 1033648), (746529, 2090416), (1581345, 1033376)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
