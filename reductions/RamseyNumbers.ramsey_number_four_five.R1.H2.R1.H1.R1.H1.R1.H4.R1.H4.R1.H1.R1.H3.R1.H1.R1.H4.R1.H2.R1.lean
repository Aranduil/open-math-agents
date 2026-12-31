import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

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

private def bucket1 : List (Nat × Nat) := [(746529, 104096)]
private def bucket2 : List (Nat × Nat) := [(666115, 1755936), (666115, 916128), (666115, 1305968), (1581345, 382896), (1581345, 637856), (746529, 576288), (666115, 1684640), (1581345, 257904), (666115, 521376), (1581345, 497312), (666115, 1279920), (1581345, 498336), (746529, 778160), (746529, 1564592), (1581345, 1963440), (746529, 1040032), (1581345, 1309104), (1581345, 1046688), (746529, 1037744)]
private def bucket3 : List (Nat × Nat) := [(666115, 842400), (1581345, 39584), (666115, 441248), (1581345, 252576), (746529, 765812), (1581345, 1150880), (666115, 1562544), (1581345, 850592), (1581345, 773920), (666115, 510752), (1581345, 513968), (746529, 503712), (746529, 1963440), (666115, 1824416), (666115, 1440416), (1581345, 1023712), (746529, 1686432), (746529, 515576), (1581345, 1824416), (1581345, 912160), (746529, 1047984), (1581345, 441248), (666115, 35616), (666115, 2065840)]
private def bucket4 : List (Nat × Nat) := [(746529, 445216), (1581345, 481952), (666115, 445216), (746529, 441248), (746529, 447920), (666115, 112544), (1581345, 447920), (746529, 771504), (746529, 515744), (1581345, 765856), (666115, 497312), (746529, 1945504), (746529, 1548144), (746529, 509872), (746529, 497312), (746529, 912160), (746529, 1039856), (1581345, 1440416), (1581345, 1493792), (746529, 1037984), (1581345, 1945504), (1581345, 1279920), (1581345, 1684640), (666115, 2072056), (1581345, 1045664)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(746529, 104096), (666115, 1755936), (666115, 842400), (746529, 445216), (1581345, 481952), (1581345, 39584), (666115, 445216), (666115, 441248), (746529, 441248), (1581345, 252576), (746529, 447920), (746529, 765812), (666115, 112544), (1581345, 1150880), (1581345, 447920), (666115, 916128), (666115, 1562544), (746529, 771504), (666115, 1305968), (1581345, 850592), (1581345, 382896), (746529, 515744), (1581345, 637856), (1581345, 765856), (1581345, 773920), (666115, 510752), (666115, 497312), (746529, 576288), (746529, 1945504), (1581345, 513968), (666115, 1684640), (1581345, 257904), (746529, 503712), (746529, 1548144), (746529, 1963440), (746529, 509872), (666115, 521376), (1581345, 497312), (746529, 497312), (666115, 1824416), (666115, 1440416), (746529, 912160), (666115, 1279920), (746529, 1039856), (1581345, 498336), (1581345, 1023712), (746529, 1686432), (746529, 778160), (1581345, 1440416), (1581345, 1493792), (746529, 1564592), (746529, 515576), (1581345, 1963440), (1581345, 1824416), (746529, 1037984), (1581345, 912160), (746529, 1040032), (1581345, 1945504), (1581345, 1279920), (1581345, 1309104), (746529, 1047984), (1581345, 441248), (1581345, 1684640), (1581345, 1046688), (666115, 35616), (746529, 1037744), (666115, 2072056), (1581345, 1045664), (666115, 2065840)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
