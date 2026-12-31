import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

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

private def bucket1 : List (Nat × Nat) := [(666115, 1788704)]
private def bucket2 : List (Nat × Nat) := [(1581345, 183072), (1581345, 1248032), (746529, 255648), (1581345, 636064), (666115, 260768), (746529, 580256), (1581345, 241568), (1581345, 890528), (746529, 260768), (666115, 244640), (746529, 519536), (746529, 1820592), (746529, 244640), (746529, 1558448), (746529, 1045936), (666115, 1558448), (746529, 509088), (746529, 507888), (746529, 1567520), (1581345, 1297184), (1581345, 913184), (1581345, 1048288)]
private def bucket3 : List (Nat × Nat) := [(1581345, 432800), (666115, 1526560), (746529, 1304496), (1581345, 1788704), (1581345, 366512), (666115, 513456), (746529, 1296304), (746529, 1303712), (746529, 757664), (1581345, 260768), (666115, 776112), (666115, 517792), (1581345, 1690400), (666115, 1043824), (1581345, 1820592), (666115, 1542064), (666115, 507808), (746529, 102176), (1581345, 1552288), (746529, 1297184), (1581345, 2082224), (746529, 2022048), (1581345, 1041840)]
private def bucket4 : List (Nat × Nat) := [(666115, 432800), (1581345, 1526560), (666115, 255648), (666115, 703392), (666115, 255920), (666115, 1298336), (666115, 775840), (666115, 1303712), (1581345, 499360), (666115, 1112736), (666115, 1820080), (1581345, 102176), (746529, 776112), (746529, 1568544), (1581345, 391600), (746529, 768928), (746529, 1047788), (1581345, 1177760), (666115, 507888), (1581345, 1039864), (746529, 1022624), (746529, 1048056), (1581345, 2071200)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(666115, 1788704), (1581345, 183072), (1581345, 432800), (666115, 432800), (1581345, 1526560), (666115, 1526560), (1581345, 1248032), (666115, 255648), (746529, 255648), (746529, 1304496), (666115, 703392), (1581345, 636064), (1581345, 1788704), (1581345, 366512), (666115, 255920), (666115, 260768), (746529, 580256), (666115, 513456), (666115, 1298336), (666115, 775840), (1581345, 241568), (746529, 1296304), (1581345, 890528), (666115, 1303712), (746529, 1303712), (1581345, 499360), (746529, 260768), (746529, 757664), (1581345, 260768), (666115, 244640), (666115, 1112736), (666115, 1820080), (746529, 519536), (666115, 776112), (1581345, 102176), (666115, 517792), (746529, 1820592), (746529, 776112), (1581345, 1690400), (746529, 244640), (746529, 1558448), (666115, 1043824), (746529, 1568544), (1581345, 1820592), (1581345, 391600), (746529, 1045936), (666115, 1558448), (746529, 768928), (666115, 1542064), (666115, 507808), (746529, 509088), (746529, 1047788), (1581345, 1177760), (746529, 507888), (746529, 102176), (1581345, 1552288), (746529, 1567520), (666115, 507888), (746529, 1297184), (1581345, 1297184), (1581345, 1039864), (746529, 1022624), (1581345, 913184), (1581345, 2082224), (746529, 2022048), (1581345, 1048288), (746529, 1048056), (1581345, 1041840), (1581345, 2071200)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
