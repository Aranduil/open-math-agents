import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

open Finset SimpleGraph


set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem split_part : ∀ w ∈ ([187040, 628384, 711328, 1821472, 1112736, 768928, 1047920, 1558448, 260528, 1544096, 506784, 522400, 102176, 441248, 1023712, 1039856, 913312, 1421216, 2067824, 783520, 1047712, 1552288, 1037984, 1021600, 63920, 2071200, 1040032, 1022624, 1046960, 1045936, 1817504, 2065568, 1149728] : List Nat),
    w ∈ ([187040, 628384, 711328, 1821472] : List Nat) ∨ w ∈ ([1112736, 768928, 1047920, 1558448, 260528, 1544096, 506784, 522400, 102176, 441248, 1023712, 1039856, 913312, 1421216, 2067824, 783520, 1047712, 1552288, 1037984, 1021600, 63920, 2071200, 1040032, 1022624, 1046960, 1045936, 1817504, 2065568, 1149728] : List Nat) := by
  decide +kernel

def H1 : Prop :=
  ∀ w ∈ ([187040,628384,711328,1821472] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (666115 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

def H2 : Prop :=
  ∀ w ∈ ([1112736,768928,1047920,1558448,260528,1544096,506784,522400,102176,441248,1023712,1039856,913312,1421216,2067824,783520,1047712,1552288,1037984,1021600,63920,2071200,1040032,1022624,1046960,1045936,1817504,2065568,1149728] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (666115 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  have hsplit := split_part
  rcases hsplit w hw with hw' | hw'
  · exact @h1 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  · exact @h2 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
