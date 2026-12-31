import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1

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

private def bucket1 : List (Nat × Nat) := [(666115, 486176), (666115, 515808), (1581345, 636832), (746529, 1174304), (746529, 506784), (1581345, 456864), (666115, 1560480), (666115, 1566640), (1581345, 1816480), (746529, 2072048), (1581345, 1281824), (746529, 1041568)]
private def bucket2 : List (Nat × Nat) := [(746529, 105120), (666115, 495392), (1581345, 243360), (1581345, 1174304), (746529, 906912), (746529, 898720), (1581345, 777888), (666115, 326304), (666115, 1218480), (1581345, 260528), (1581345, 775600), (666115, 1035632), (1581345, 1430960), (1581345, 1560480), (1581345, 1806240), (746529, 1029792), (1581345, 101152), (1581345, 1041568)]
private def bucket3 : List (Nat × Nat) := [(666115, 105120), (666115, 636576), (746529, 495392), (1581345, 513696), (746529, 1430960), (666115, 232224), (1581345, 326304), (746529, 1751968), (746529, 636832), (746529, 249632), (1581345, 1751968), (746529, 767648), (746529, 775600), (746529, 1564320), (666115, 522672), (666115, 1564320), (1581345, 1560352), (666115, 260256), (666115, 1817504), (746529, 2090144)]
private def bucket4 : List (Nat × Nat) := [(746529, 1218480), (1581345, 1624864), (746529, 232224), (1581345, 236192), (666115, 775600), (666115, 517552), (1581345, 249632), (666115, 898720), (746529, 1421216), (1581345, 1303984), (746529, 777888), (746529, 113568), (746529, 129456), (1581345, 257392), (1581345, 642976), (1581345, 1029792), (1581345, 1566640), (666115, 2090144), (1581345, 2071920)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(666115, 486176), (746529, 105120), (666115, 105120), (746529, 1218480), (1581345, 1624864), (666115, 636576), (746529, 495392), (746529, 232224), (1581345, 513696), (666115, 495392), (1581345, 236192), (746529, 1430960), (1581345, 243360), (666115, 775600), (666115, 232224), (1581345, 1174304), (1581345, 326304), (666115, 517552), (746529, 906912), (746529, 1751968), (1581345, 249632), (746529, 898720), (666115, 898720), (746529, 636832), (1581345, 777888), (746529, 1421216), (746529, 249632), (666115, 326304), (666115, 515808), (1581345, 1303984), (1581345, 1751968), (666115, 1218480), (1581345, 636832), (746529, 767648), (746529, 777888), (1581345, 260528), (746529, 1174304), (746529, 113568), (746529, 775600), (1581345, 775600), (746529, 506784), (746529, 1564320), (746529, 129456), (666115, 1035632), (1581345, 456864), (1581345, 1430960), (1581345, 257392), (666115, 1560480), (666115, 522672), (666115, 1564320), (1581345, 1560480), (1581345, 642976), (666115, 1566640), (1581345, 1816480), (1581345, 1029792), (1581345, 1806240), (1581345, 1560352), (666115, 260256), (746529, 1029792), (1581345, 1566640), (746529, 2072048), (1581345, 1281824), (666115, 2090144), (1581345, 101152), (666115, 1817504), (746529, 2090144), (746529, 1041568), (1581345, 2071920), (1581345, 1041568)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
