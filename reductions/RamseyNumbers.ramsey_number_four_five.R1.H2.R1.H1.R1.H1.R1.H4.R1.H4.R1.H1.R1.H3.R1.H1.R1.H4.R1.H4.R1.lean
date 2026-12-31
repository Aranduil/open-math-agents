import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1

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

private def bucket1 : List (Nat × Nat) := [(666115, 104096), (746529, 2067824), (666115, 576288), (666115, 499424), (746529, 1023712), (746529, 1493792), (666115, 516016), (666115, 498336), (1581345, 1112496), (1581345, 1021600), (666115, 515576), (666115, 1047712), (1581345, 1047712)]
private def bucket2 : List (Nat × Nat) := [(1581345, 104096), (1581345, 449184), (746529, 783988), (746529, 522912), (666115, 771504), (746529, 1759904), (1581345, 515952), (666115, 637856), (746529, 1684640), (666115, 1832608), (666115, 1039856), (1581345, 765812), (666115, 1963440), (666115, 1821472), (746529, 1046688), (1581345, 1037744)]
private def bucket3 : List (Nat × Nat) := [(1581345, 707360), (746529, 457376), (746529, 39584), (666115, 255408), (666115, 906868), (666115, 48032), (746529, 1279920), (1581345, 510752), (666115, 1298208), (666115, 509872), (1581345, 391840), (746529, 1562544), (666115, 1759904), (1581345, 916128), (1581345, 1040032), (666115, 1040032), (666115, 2067824), (746529, 1821472), (1581345, 1822496), (1581345, 1047984)]
private def bucket4 : List (Nat × Nat) := [(1581345, 1755936), (666115, 850592), (666115, 783988), (746529, 255408), (1581345, 457376), (666115, 449184), (746529, 891552), (746529, 257904), (1581345, 1006240), (666115, 642848), (666115, 511776), (1581345, 1116960), (1581345, 774048), (666115, 503712), (1581345, 521376), (1581345, 1548144), (666115, 1493792), (666115, 1037984), (666115, 63920), (666115, 1045664)]

def H1 : Prop := ∀ pr ∈ bucket1, Case pr.1 pr.2

def H2 : Prop := ∀ pr ∈ bucket2, Case pr.1 pr.2

def H3 : Prop := ∀ pr ∈ bucket3, Case pr.1 pr.2

def H4 : Prop := ∀ pr ∈ bucket4, Case pr.1 pr.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hmem : ∀ q ∈ ([(666115, 104096), (1581345, 104096), (1581345, 707360), (1581345, 1755936), (666115, 850592), (666115, 783988), (746529, 457376), (746529, 39584), (746529, 255408), (666115, 255408), (1581345, 457376), (666115, 906868), (666115, 449184), (666115, 48032), (1581345, 449184), (746529, 891552), (746529, 1279920), (746529, 257904), (746529, 783988), (1581345, 510752), (1581345, 1006240), (746529, 522912), (666115, 1298208), (746529, 2067824), (666115, 771504), (666115, 642848), (666115, 576288), (666115, 509872), (666115, 511776), (746529, 1759904), (666115, 499424), (1581345, 391840), (1581345, 515952), (1581345, 1116960), (746529, 1562544), (746529, 1023712), (1581345, 774048), (666115, 637856), (666115, 1759904), (746529, 1493792), (666115, 503712), (746529, 1684640), (666115, 516016), (1581345, 916128), (666115, 1832608), (1581345, 521376), (666115, 498336), (1581345, 1040032), (1581345, 1548144), (666115, 1039856), (666115, 1040032), (1581345, 1112496), (666115, 1493792), (1581345, 765812), (666115, 2067824), (1581345, 1021600), (666115, 1037984), (666115, 1963440), (746529, 1821472), (666115, 515576), (666115, 1821472), (666115, 63920), (1581345, 1822496), (666115, 1047712), (666115, 1045664), (746529, 1046688), (1581345, 1047712), (1581345, 1047984), (1581345, 1037744)] : List (Nat × Nat)), q ∈ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 := by decide +kernel
  have hc := hmem pr hpr
  simp only [List.mem_append] at hc
  rcases hc with ((hm | hm) | hm) | hm
  · exact h1 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h2 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h3 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  · exact h4 _ hm G hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
