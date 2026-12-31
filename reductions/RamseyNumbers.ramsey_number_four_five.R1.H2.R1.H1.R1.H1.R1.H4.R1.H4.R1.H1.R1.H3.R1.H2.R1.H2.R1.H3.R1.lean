import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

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

private def bucket1 : List (Nat × Nat) := [(480904, 846624), (946323, 372640), (480904, 366512), (480904, 1023712), (480904, 1820592), (480904, 1568672), (480904, 1947296), (480904, 507808), (480904, 129184), (480904, 2070176), (480904, 1047712), (480904, 2072056)]
private def bucket2 : List (Nat × Nat) := [(946323, 432800), (480904, 39584), (946323, 1526560), (946323, 382896), (480904, 779380), (946323, 507616), (480904, 1150880), (480904, 1693616), (946323, 580256), (946323, 1281824), (946323, 513968), (480904, 1039728), (946323, 1564592), (480904, 519536), (946323, 1039008), (946323, 1014192), (946323, 1045936)]
private def bucket3 : List (Nat × Nat) := [(480904, 906868), (480904, 55968), (480904, 481952), (946323, 515952), (946323, 1150880), (946323, 507808), (480904, 243616), (480904, 890528), (946323, 1305968), (480904, 1566128), (480904, 1043824), (480904, 1560480), (480904, 520096), (946323, 2067824), (480904, 514720), (946323, 1309104), (946323, 1041568)]
private def bucket4 : List (Nat × Nat) := [(946323, 64160), (480904, 428832), (946323, 481952), (480904, 179104), (946323, 703392), (946323, 447920), (480904, 703392), (480904, 507616), (946323, 1759904), (946323, 1684640), (946323, 637856), (480904, 515440), (946323, 1542064), (480904, 637856), (480904, 1039008), (480904, 1014192), (946323, 2072048), (946323, 2072056)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(480904, 846624), (946323, 432800), (480904, 906868), (946323, 64160), (480904, 428832), (480904, 55968), (480904, 39584), (946323, 481952), (946323, 1526560), (480904, 481952), (480904, 179104), (946323, 382896), (946323, 515952), (946323, 703392), (480904, 779380), (946323, 1150880), (946323, 447920), (946323, 507616), (946323, 507808), (480904, 703392), (480904, 1150880), (480904, 243616), (946323, 372640), (480904, 507616), (480904, 1693616), (480904, 890528), (480904, 366512), (946323, 1759904), (946323, 580256), (946323, 1305968), (480904, 1023712), (480904, 1566128), (946323, 1684640), (946323, 1281824), (480904, 1820592), (480904, 1043824), (946323, 637856), (946323, 513968), (480904, 1568672), (480904, 1560480), (480904, 1039728), (480904, 515440), (480904, 1947296), (946323, 1564592), (480904, 520096), (946323, 1542064), (480904, 637856), (480904, 507808), (946323, 2067824), (480904, 519536), (480904, 514720), (946323, 1039008), (480904, 129184), (480904, 1039008), (946323, 1014192), (946323, 1309104), (480904, 1014192), (480904, 2070176), (480904, 1047712), (946323, 1041568), (946323, 2072048), (946323, 1045936), (946323, 2072056), (480904, 2072056)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
