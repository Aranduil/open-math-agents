import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1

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

private def bucket1 : List (Nat × Nat) := [(666115, 453408), (666115, 1693616), (666115, 2038432), (1581345, 906912), (746529, 1806240), (666115, 1308320), (1581345, 517552), (1581345, 1039728), (666115, 1620896), (746529, 514720), (666115, 1047200), (1581345, 1048048), (746529, 1039008), (666115, 1280800), (1581345, 1280800)]
private def bucket2 : List (Nat × Nat) := [(746529, 1624864), (666115, 372640), (746529, 326304), (666115, 1497008), (1581345, 256800), (1581345, 495520), (666115, 641824), (746529, 1566128), (746529, 515808), (1581345, 514720), (1581345, 1693616), (1581345, 1047200), (746529, 2071920), (1581345, 1564320), (666115, 1042080), (1581345, 507872)]
private def bucket3 : List (Nat × Nat) := [(666115, 846624), (746529, 55968), (666115, 121504), (746529, 236192), (1581345, 243616), (746529, 372640), (1581345, 249760), (746529, 237488), (746529, 1039728), (666115, 495520), (666115, 1564528), (1581345, 486176), (746529, 1560352), (746529, 456864), (666115, 642976), (1581345, 1039008), (1581345, 1178032), (1581345, 2072224), (666115, 1542944)]
private def bucket4 : List (Nat × Nat) := [(1581345, 453408), (746529, 636576), (1581345, 495392), (1581345, 232224), (666115, 237216), (666115, 243616), (666115, 249760), (666115, 1814432), (746529, 1031904), (746529, 1693616), (746529, 1564016), (746529, 521888), (1581345, 1166112), (1581345, 1031904), (746529, 260528), (746529, 1620896), (666115, 507872), (746529, 1542944), (746529, 1280800)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(666115, 453408), (746529, 1624864), (666115, 846624), (1581345, 453408), (746529, 636576), (746529, 55968), (666115, 121504), (1581345, 495392), (1581345, 232224), (746529, 236192), (666115, 372640), (1581345, 243616), (666115, 237216), (746529, 326304), (746529, 372640), (666115, 243616), (666115, 1693616), (666115, 1497008), (666115, 249760), (1581345, 249760), (666115, 2038432), (1581345, 256800), (746529, 237488), (666115, 1814432), (1581345, 495520), (746529, 1031904), (1581345, 906912), (746529, 1039728), (666115, 495520), (746529, 1806240), (746529, 1693616), (666115, 641824), (746529, 1564016), (746529, 1566128), (666115, 1564528), (666115, 1308320), (1581345, 486176), (1581345, 517552), (746529, 515808), (746529, 521888), (1581345, 514720), (1581345, 1166112), (1581345, 1039728), (746529, 1560352), (746529, 456864), (1581345, 1031904), (666115, 1620896), (1581345, 1693616), (746529, 514720), (1581345, 1047200), (746529, 260528), (666115, 642976), (1581345, 1039008), (746529, 1620896), (746529, 2071920), (666115, 1047200), (1581345, 1048048), (1581345, 1564320), (666115, 507872), (1581345, 1178032), (1581345, 2072224), (746529, 1039008), (746529, 1542944), (666115, 1042080), (1581345, 507872), (746529, 1280800), (666115, 1280800), (666115, 1542944), (1581345, 1280800)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
