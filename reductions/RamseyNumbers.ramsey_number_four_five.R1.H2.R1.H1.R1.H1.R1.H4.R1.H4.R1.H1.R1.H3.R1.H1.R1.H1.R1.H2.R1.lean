import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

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

private def bucket1 : List (Nat × Nat) := [(666115, 1264416)]
private def bucket2 : List (Nat × Nat) := [(746529, 1534752), (746529, 1152944), (746529, 1628832), (666115, 1300400), (746529, 251824), (746529, 387872), (666115, 1628832), (666115, 1675168), (666115, 1309344), (746529, 1562032), (746529, 497584), (746529, 1557936), (666115, 572320), (1581345, 233248), (1581345, 915104), (666115, 1691424), (746529, 1546160), (666115, 1568672), (1581345, 129184), (666115, 778096), (746529, 129184), (1581345, 1565856), (666115, 1150752), (1581345, 779380), (746529, 522400), (666115, 2090416), (1581345, 1543968), (666115, 1149728), (666115, 2065568)]
private def bucket3 : List (Nat × Nat) := [(666115, 129696), (666115, 1178272), (1581345, 179104), (666115, 520096), (1581345, 907936), (666115, 896928), (1581345, 1501984), (1581345, 1510176), (1581345, 1178272), (666115, 767136), (746529, 914864), (746529, 1808032), (666115, 1832096), (1581345, 520096), (746529, 784032), (1581345, 515440), (1581345, 1014192), (746529, 166688), (666115, 1548208), (666115, 515568), (746529, 2072288), (746529, 1150752), (1581345, 2086560), (1581345, 1808032), (746529, 1149728), (1581345, 2090416), (1581345, 1286000), (746529, 1033376), (1581345, 1559328)]
private def bucket4 : List (Nat × Nat) := [(746529, 1178272), (746529, 1014432), (746529, 779380), (746529, 1284016), (666115, 1501984), (1581345, 251824), (746529, 507376), (746529, 125728), (666115, 1291936), (1581345, 1534752), (746529, 1309344), (746529, 248608), (1581345, 784032), (746529, 1947296), (1581345, 711328), (666115, 166688), (1581345, 572320), (746529, 767136), (666115, 782240), (1581345, 1291936), (1581345, 1557936), (1581345, 1046176), (746529, 1014192), (746529, 1047776), (666115, 1023648), (666115, 1046176), (1581345, 1033648), (1581345, 1286064)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(666115, 1264416), (746529, 1534752), (666115, 129696), (746529, 1178272), (746529, 1014432), (666115, 1178272), (746529, 1152944), (1581345, 179104), (746529, 779380), (746529, 1628832), (666115, 520096), (746529, 1284016), (666115, 1300400), (666115, 1501984), (1581345, 907936), (746529, 251824), (1581345, 251824), (666115, 896928), (746529, 387872), (746529, 507376), (1581345, 1501984), (666115, 1628832), (746529, 125728), (1581345, 1510176), (666115, 1675168), (666115, 1291936), (1581345, 1178272), (666115, 1309344), (1581345, 1534752), (666115, 767136), (746529, 1562032), (746529, 1309344), (746529, 914864), (746529, 497584), (746529, 248608), (746529, 1808032), (746529, 1557936), (1581345, 784032), (666115, 1832096), (666115, 572320), (746529, 1947296), (1581345, 520096), (1581345, 233248), (746529, 784032), (1581345, 711328), (1581345, 915104), (666115, 166688), (1581345, 515440), (666115, 1691424), (1581345, 572320), (1581345, 1014192), (746529, 1546160), (746529, 166688), (746529, 767136), (666115, 1568672), (666115, 782240), (666115, 1548208), (1581345, 129184), (666115, 778096), (1581345, 1291936), (666115, 515568), (746529, 129184), (746529, 2072288), (1581345, 1557936), (1581345, 1046176), (1581345, 1565856), (746529, 1150752), (1581345, 2086560), (666115, 1150752), (746529, 1014192), (1581345, 779380), (746529, 1047776), (1581345, 1808032), (666115, 1023648), (746529, 1149728), (746529, 522400), (1581345, 2090416), (666115, 2090416), (666115, 1046176), (1581345, 1543968), (1581345, 1033648), (1581345, 1286000), (746529, 1033376), (1581345, 1286064), (666115, 1149728), (1581345, 1559328), (666115, 2065568)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
