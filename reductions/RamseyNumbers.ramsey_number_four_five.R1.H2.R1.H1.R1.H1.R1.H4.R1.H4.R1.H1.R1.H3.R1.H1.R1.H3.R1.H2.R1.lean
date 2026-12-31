import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1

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

private def bucket1 : List (Nat × Nat) := [(746529, 453408)]
private def bucket2 : List (Nat × Nat) := [(1581345, 105120), (1581345, 121504), (666115, 235168), (746529, 256800), (746529, 507616), (1581345, 372640), (1581345, 507616), (666115, 636832), (746529, 1816480), (666115, 1031904), (746529, 772896), (746529, 495520), (1581345, 772896), (1581345, 641824), (1581345, 1620896), (1581345, 1814432), (746529, 1178032), (1581345, 1042080), (1581345, 846624), (746529, 101152), (666115, 2072048), (746529, 1112224)]
private def bucket3 : List (Nat × Nat) := [(666115, 1624864), (746529, 121504), (746529, 237216), (666115, 1430960), (666115, 236192), (1581345, 237488), (666115, 1303984), (746529, 249760), (666115, 1421216), (666115, 1174304), (666115, 521888), (666115, 456864), (666115, 1806240), (666115, 1566128), (666115, 1816480), (1581345, 1035632), (666115, 1560352), (1581345, 1308320), (1581345, 1564016), (746529, 1047200), (666115, 101152), (1581345, 1421216), (1581345, 1542944)]
private def bucket4 : List (Nat × Nat) := [(746529, 846624), (1581345, 636576), (746529, 513696), (666115, 243360), (666115, 256800), (746529, 1497008), (666115, 779892), (1581345, 1305376), (746529, 1035632), (666115, 237488), (746529, 1814432), (666115, 113568), (666115, 1281824), (666115, 1564016), (746529, 1281824), (746529, 1560480), (666115, 260528), (746529, 507872), (666115, 1039008), (666115, 1048048), (666115, 1041568), (746529, 1048048), (1581345, 1112224)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(746529, 453408), (1581345, 105120), (666115, 1624864), (746529, 846624), (1581345, 636576), (746529, 121504), (1581345, 121504), (746529, 237216), (746529, 513696), (666115, 235168), (666115, 243360), (666115, 1430960), (666115, 256800), (746529, 256800), (666115, 236192), (746529, 507616), (746529, 1497008), (1581345, 237488), (1581345, 372640), (666115, 779892), (666115, 1303984), (1581345, 1305376), (1581345, 507616), (746529, 249760), (666115, 636832), (746529, 1035632), (666115, 1421216), (666115, 237488), (746529, 1816480), (666115, 1174304), (666115, 521888), (666115, 1031904), (746529, 1814432), (666115, 456864), (666115, 113568), (746529, 772896), (746529, 495520), (666115, 1806240), (666115, 1281824), (1581345, 772896), (666115, 1566128), (666115, 1564016), (746529, 1281824), (666115, 1816480), (1581345, 641824), (1581345, 1620896), (1581345, 1035632), (746529, 1560480), (1581345, 1814432), (666115, 260528), (666115, 1560352), (1581345, 1308320), (746529, 507872), (746529, 1178032), (1581345, 1042080), (666115, 1039008), (1581345, 1564016), (746529, 1047200), (666115, 1048048), (1581345, 846624), (666115, 1041568), (666115, 101152), (746529, 101152), (746529, 1048048), (666115, 2072048), (1581345, 1421216), (1581345, 1542944), (746529, 1112224), (1581345, 1112224)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
