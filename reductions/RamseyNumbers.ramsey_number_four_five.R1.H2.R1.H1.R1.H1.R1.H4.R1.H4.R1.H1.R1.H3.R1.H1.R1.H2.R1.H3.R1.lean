import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1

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

private def bucket1 : List (Nat × Nat) := [(746529, 477984), (746529, 1820080), (666115, 1304496), (1581345, 1568544), (1581345, 1298336), (666115, 1177760), (666115, 2022048), (1581345, 255920)]
private def bucket2 : List (Nat × Nat) := [(746529, 432800), (746529, 703392), (666115, 521648), (666115, 1231648), (746529, 626592), (1581345, 1290144), (1581345, 626592), (666115, 1308832), (746529, 1690400), (1581345, 1031664), (746529, 517280), (746529, 1544096), (666115, 1816224), (746529, 1177760), (666115, 519536), (746529, 2070176), (666115, 1048224), (666115, 2082224), (1581345, 1045936)]
private def bucket3 : List (Nat × Nat) := [(666115, 477984), (666115, 1685152), (666115, 1496496), (666115, 251552), (666115, 366512), (666115, 1290144), (666115, 241568), (746529, 1415088), (746529, 1685408), (666115, 783520), (1581345, 776864), (746529, 775840), (666115, 1685408), (666115, 517280), (746529, 1031664), (1581345, 776112), (666115, 2070176), (666115, 1567520), (746529, 1041840), (666115, 102176), (746529, 2082224)]
private def bucket4 : List (Nat × Nat) := [(666115, 628384), (746529, 428832), (666115, 494368), (1581345, 251552), (1581345, 513456), (746529, 776864), (666115, 636064), (1581345, 521648), (1581345, 511904), (666115, 1552288), (666115, 913184), (1581345, 519968), (1581345, 519536), (1581345, 517280), (1581345, 1496496), (666115, 1031664), (1581345, 1558448), (746529, 1013920), (1581345, 1544096), (746529, 1029280), (1581345, 2081952)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(746529, 477984), (746529, 432800), (666115, 477984), (666115, 628384), (746529, 428832), (666115, 1685152), (666115, 1496496), (666115, 251552), (666115, 494368), (746529, 703392), (1581345, 251552), (666115, 366512), (666115, 521648), (666115, 1290144), (1581345, 513456), (666115, 1231648), (666115, 241568), (746529, 776864), (746529, 1415088), (666115, 636064), (746529, 626592), (1581345, 521648), (1581345, 1290144), (746529, 1685408), (1581345, 626592), (1581345, 511904), (666115, 783520), (666115, 1552288), (1581345, 776864), (666115, 1308832), (746529, 775840), (746529, 1690400), (666115, 913184), (1581345, 519968), (1581345, 1031664), (666115, 1685408), (746529, 517280), (666115, 517280), (1581345, 519536), (746529, 1820080), (1581345, 517280), (746529, 1031664), (746529, 1544096), (666115, 1304496), (1581345, 776112), (666115, 1816224), (1581345, 1496496), (1581345, 1568544), (746529, 1177760), (666115, 1031664), (666115, 2070176), (1581345, 1298336), (666115, 519536), (1581345, 1558448), (666115, 1567520), (666115, 1177760), (746529, 1041840), (746529, 1013920), (746529, 2070176), (666115, 102176), (1581345, 1544096), (666115, 1048224), (666115, 2022048), (1581345, 255920), (666115, 2082224), (746529, 2082224), (746529, 1029280), (1581345, 2081952), (1581345, 1045936)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
