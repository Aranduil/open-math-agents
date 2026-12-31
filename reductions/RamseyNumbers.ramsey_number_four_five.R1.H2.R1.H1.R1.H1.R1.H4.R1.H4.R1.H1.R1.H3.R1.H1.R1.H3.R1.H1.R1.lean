import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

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

private def bucket1 : List (Nat × Nat) := [(746529, 486176)]
private def bucket2 : List (Nat × Nat) := [(746529, 2038432), (1581345, 235168), (1581345, 237216), (1581345, 113568), (666115, 1281952), (666115, 506784), (666115, 1178032), (746529, 517552), (746529, 641824), (666115, 777888), (1581345, 767648), (1581345, 1566128), (666115, 129456), (1581345, 522672), (1581345, 1564528), (746529, 1566640), (1581345, 260256), (746529, 1817504), (746529, 1042080), (1581345, 779892), (1581345, 2072048)]
private def bucket3 : List (Nat × Nat) := [(1581345, 55968), (746529, 235168), (746529, 779892), (1581345, 898720), (746529, 257392), (746529, 1303984), (666115, 1166112), (746529, 1281952), (666115, 906912), (746529, 1308320), (666115, 507616), (666115, 1751968), (746529, 1166112), (666115, 513696), (1581345, 2038432), (666115, 2072224), (666115, 514720), (666115, 2071920), (666115, 1305376), (746529, 1305376), (666115, 1112224), (1581345, 2090144)]
private def bucket4 : List (Nat × Nat) := [(666115, 55968), (1581345, 1218480), (746529, 243360), (746529, 243616), (666115, 257392), (1581345, 1281952), (1581345, 521888), (666115, 249632), (666115, 772896), (746529, 522672), (1581345, 1497008), (666115, 767648), (666115, 1039728), (746529, 1564528), (746529, 2072224), (1581345, 129456), (746529, 642976), (746529, 260256), (1581345, 515808), (1581345, 506784), (666115, 1029792), (1581345, 1817504)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(746529, 486176), (746529, 2038432), (1581345, 55968), (666115, 55968), (1581345, 1218480), (746529, 235168), (1581345, 235168), (746529, 243360), (746529, 779892), (1581345, 237216), (1581345, 898720), (746529, 243616), (1581345, 113568), (666115, 257392), (746529, 257392), (666115, 1281952), (1581345, 1281952), (746529, 1303984), (666115, 506784), (666115, 1166112), (1581345, 521888), (666115, 1178032), (666115, 249632), (746529, 1281952), (746529, 517552), (666115, 906912), (666115, 772896), (746529, 641824), (746529, 1308320), (746529, 522672), (666115, 777888), (666115, 507616), (1581345, 1497008), (1581345, 767648), (666115, 1751968), (666115, 767648), (1581345, 1566128), (666115, 1039728), (746529, 1166112), (666115, 129456), (666115, 513696), (746529, 1564528), (1581345, 522672), (746529, 2072224), (1581345, 2038432), (1581345, 1564528), (1581345, 129456), (666115, 2072224), (746529, 1566640), (746529, 642976), (666115, 514720), (1581345, 260256), (746529, 260256), (666115, 2071920), (1581345, 515808), (746529, 1817504), (666115, 1305376), (746529, 1305376), (746529, 1042080), (1581345, 506784), (666115, 1029792), (1581345, 779892), (666115, 1112224), (1581345, 2090144), (1581345, 1817504), (1581345, 2072048)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
