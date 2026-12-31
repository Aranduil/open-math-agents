import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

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

private def bucket1 : List (Nat × Nat) := [(746529, 1788704)]
private def bucket2 : List (Nat × Nat) := [(746529, 1685152), (666115, 1693344), (746529, 1496496), (746529, 1480624), (666115, 1013920), (666115, 519968), (666115, 757664), (666115, 890528), (746529, 1814388), (666115, 1547936), (746529, 783520), (1581345, 1415088), (746529, 1040096), (746529, 507808), (1581345, 913312), (1581345, 1112736), (666115, 913312), (666115, 1039864), (1581345, 2070176), (1581345, 507888), (1581345, 2022048)]
private def bucket3 : List (Nat × Nat) := [(1581345, 477984), (746529, 636064), (746529, 255920), (746529, 366512), (1581345, 517792), (1581345, 1693344), (746529, 517792), (666115, 1415088), (666115, 511904), (666115, 1814388), (1581345, 1480624), (746529, 499360), (746529, 1048224), (666115, 505504), (1581345, 1685408), (666115, 509088), (1581345, 1304496), (746529, 1048288), (746529, 1039864), (666115, 2071200), (1581345, 1047788), (1581345, 1029280)]
private def bucket4 : List (Nat × Nat) := [(746529, 255136), (1581345, 255648), (666115, 1248032), (746529, 241568), (746529, 513456), (666115, 580256), (1581345, 580256), (746529, 511904), (1581345, 1231648), (666115, 499360), (746529, 1043824), (746529, 1112736), (666115, 1568544), (1581345, 1308832), (746529, 1547936), (666115, 1544096), (1581345, 768928), (1581345, 1043824), (1581345, 1022624), (746529, 2071200), (666115, 2081952), (746529, 2081952)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(746529, 1788704), (746529, 1685152), (1581345, 477984), (746529, 255136), (1581345, 255648), (746529, 636064), (666115, 1248032), (746529, 255920), (666115, 1693344), (746529, 366512), (746529, 241568), (746529, 1496496), (1581345, 517792), (746529, 513456), (746529, 1480624), (1581345, 1693344), (666115, 580256), (666115, 1013920), (1581345, 580256), (746529, 517792), (666115, 519968), (666115, 1415088), (746529, 511904), (666115, 757664), (1581345, 1231648), (666115, 890528), (666115, 511904), (666115, 1814388), (746529, 1814388), (666115, 499360), (1581345, 1480624), (666115, 1547936), (746529, 1043824), (746529, 1112736), (746529, 783520), (746529, 499360), (746529, 1048224), (1581345, 1415088), (666115, 1568544), (746529, 1040096), (666115, 505504), (1581345, 1308832), (746529, 1547936), (746529, 507808), (1581345, 1685408), (666115, 1544096), (666115, 509088), (1581345, 913312), (1581345, 1112736), (1581345, 768928), (1581345, 1304496), (1581345, 1043824), (746529, 1048288), (666115, 913312), (746529, 1039864), (666115, 1039864), (1581345, 1022624), (1581345, 2070176), (746529, 2071200), (666115, 2071200), (1581345, 1047788), (1581345, 507888), (666115, 2081952), (746529, 2081952), (1581345, 2022048), (1581345, 1029280)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
