import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

open Finset SimpleGraph


set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem split_part : ∀ w ∈ ([248608, 1493792, 775600, 498336, 1248032, 366512, 1166112, 499360, 243616, 775840, 906912, 1303984, 1501984, 1751968, 707360, 113568, 428832, 1628832, 572320, 509360, 499632, 513456, 645040, 850592, 907936, 495520, 517552, 1309344, 774048, 783988, 1675168, 486176, 1534752, 1281952, 891552, 906868, 520048, 973472, 1947296, 499424, 1023648, 515808, 777888, 767136, 1039728, 1564592, 2038432, 509088, 1566640, 522672, 776112, 1039008, 765812, 1564320, 516016, 1806240, 1814432, 1304496, 1021600, 1023712, 1558448, 1564528, 1686432, 1309104, 1286064, 2070176, 2086560, 1286000, 441248, 778160, 1548144, 515568, 2082224, 1047788, 1149728, 1048056, 1041840, 2081952, 1045664, 1037744] : List Nat),
    w ∈ ([248608, 1493792, 775600, 498336, 1248032, 366512, 1166112, 499360, 243616, 775840, 906912, 1303984, 1501984, 1751968, 707360, 113568, 428832, 1628832, 572320, 509360, 499632, 513456, 645040] : List Nat) ∨ w ∈ ([850592, 907936, 495520, 517552, 1309344, 774048, 783988, 1675168, 486176, 1534752, 1281952, 891552, 906868, 520048, 973472, 1947296, 499424, 1023648, 515808, 777888, 767136, 1039728, 1564592, 2038432, 509088, 1566640, 522672, 776112, 1039008, 765812, 1564320, 516016, 1806240, 1814432, 1304496, 1021600, 1023712, 1558448, 1564528, 1686432, 1309104, 1286064, 2070176, 2086560, 1286000, 441248, 778160, 1548144, 515568, 2082224, 1047788, 1149728, 1048056, 1041840, 2081952, 1045664, 1037744] : List Nat) := by
  decide +kernel

def H1 : Prop :=
  ∀ w ∈ ([248608,1493792,775600,498336,1248032,366512,1166112,499360,243616,775840,906912,1303984,1501984,1751968,707360,113568,428832,1628832,572320,509360,499632,513456,645040] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (1581345 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

def H2 : Prop :=
  ∀ w ∈ ([850592,907936,495520,517552,1309344,774048,783988,1675168,486176,1534752,1281952,891552,906868,520048,973472,1947296,499424,1023648,515808,777888,767136,1039728,1564592,2038432,509088,1566640,522672,776112,1039008,765812,1564320,516016,1806240,1814432,1304496,1021600,1023712,1558448,1564528,1686432,1309104,1286064,2070176,2086560,1286000,441248,778160,1548144,515568,2082224,1047788,1149728,1048056,1041840,2081952,1045664,1037744] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (1581345 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  have hsplit := split_part
  rcases hsplit w hw with hw' | hw'
  · exact @h1 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  · exact @h2 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
