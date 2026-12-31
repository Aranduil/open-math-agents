import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1
import Mathlib
/-!
# Independent concrete weighted terminal hosts
The thirteen-site Ramsey, second thirteen-site and H9 hosts.
The exact merged expansion conditions, real weights, and zero-padding hypotheses
are unchanged; each remaining problem is one explicit weighted host. This
permits separate independently checked certificates without an unmerged batch.
Credit @planet-poler-egion for the merged parent #402645; terminal models @damred
#384102. This is purely a decomposition, not an unrestricted sparse-half proof.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1
open Finset SimpleGraph
def H1 : Prop :=
    let A : Array ℕ := #[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]
    let R := fun i j : Fin 13 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 13 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 13), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H2 : Prop :=
    let A : Array ℕ := #[7680,7424,6784,5168,2632,2376,4272,1348,674,277,139,55,79]
    let R := fun i j : Fin 13 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 13 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 13), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H3 : Prop :=
    let A : Array ℕ := #[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]
    let R := fun i j : Fin 13 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 13 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 13), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 k
  fin_cases k
  · exact h1
  · exact h2
  · exact h3
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1
