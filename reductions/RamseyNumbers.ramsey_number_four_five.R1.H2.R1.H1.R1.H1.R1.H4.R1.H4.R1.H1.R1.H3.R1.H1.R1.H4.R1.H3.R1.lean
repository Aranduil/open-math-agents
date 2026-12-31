import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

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

private def bucket1 : List (Nat × Nat) := [(746529, 1755936)]
private def bucket2 : List (Nat × Nat) := [(666115, 707360), (666115, 257904), (1581345, 522912), (746529, 259744), (746529, 773920), (666115, 1431472), (746529, 916128), (746529, 391840), (1581345, 515744), (746529, 498336), (666115, 1436448), (746529, 973472), (1581345, 906868), (1581345, 516016), (1581345, 509872), (666115, 1116960), (666115, 1046688), (1581345, 35616), (666115, 1037744)]
private def bucket3 : List (Nat × Nat) := [(746529, 850592), (746529, 382896), (746529, 112544), (1581345, 112544), (666115, 447920), (666115, 765856), (746529, 516016), (746529, 642848), (666115, 891552), (666115, 773920), (666115, 1023712), (746529, 637856), (666115, 515744), (666115, 1150880), (666115, 973472), (1581345, 1305968), (1581345, 1562544), (746529, 980400), (746529, 1046960), (746529, 1021600), (1581345, 778160), (1581345, 1285792), (666115, 1047984), (1581345, 2065840)]
private def bucket4 : List (Nat × Nat) := [(746529, 906868), (746529, 1006240), (666115, 481952), (666115, 39584), (666115, 645792), (666115, 382896), (746529, 1305968), (746529, 252576), (1581345, 499424), (666115, 513968), (746529, 511776), (746529, 1822496), (746529, 510752), (746529, 1824416), (1581345, 503712), (1581345, 1759904), (1581345, 1436448), (666115, 774048), (1581345, 1564592), (666115, 1309104), (666115, 778160), (1581345, 63920), (666115, 1112496), (746529, 35616), (746529, 2072056)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(746529, 1755936), (666115, 707360), (746529, 850592), (746529, 906868), (746529, 1006240), (666115, 481952), (746529, 382896), (746529, 112544), (666115, 39584), (1581345, 112544), (666115, 645792), (666115, 447920), (666115, 382896), (666115, 765856), (666115, 257904), (746529, 1305968), (746529, 516016), (1581345, 522912), (746529, 252576), (746529, 642848), (746529, 259744), (1581345, 499424), (666115, 891552), (746529, 773920), (666115, 513968), (666115, 773920), (666115, 1431472), (746529, 511776), (666115, 1023712), (746529, 1822496), (746529, 916128), (746529, 637856), (746529, 391840), (746529, 510752), (666115, 515744), (746529, 1824416), (1581345, 515744), (666115, 1150880), (746529, 498336), (1581345, 503712), (666115, 973472), (1581345, 1759904), (666115, 1436448), (1581345, 1305968), (746529, 973472), (1581345, 1436448), (1581345, 1562544), (1581345, 906868), (666115, 774048), (746529, 980400), (1581345, 1564592), (1581345, 516016), (746529, 1046960), (1581345, 509872), (666115, 1309104), (746529, 1021600), (666115, 1116960), (666115, 778160), (1581345, 778160), (1581345, 63920), (666115, 1046688), (1581345, 1285792), (1581345, 35616), (666115, 1112496), (666115, 1047984), (666115, 1037744), (746529, 35616), (1581345, 2065840), (746529, 2072056)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
