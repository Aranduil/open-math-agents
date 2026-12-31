import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1
import Mathlib
/-!
# Independent concrete weighted terminal hosts
The Clebsch, thirteen-site, twelve-site and three-pair hosts.
The exact merged expansion conditions, real weights, and zero-padding hypotheses
are unchanged; each remaining problem is one explicit weighted host. This
permits separate independently checked certificates without an unmerged batch.
Credit @planet-poler-egion for the merged parent #402645; terminal models @damred
#384102. This is purely a decomposition, not an unrestricted sparse-half proof.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1
open Finset SimpleGraph
def H1 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 16 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H2 : Prop :=
    let A : Array ℕ := #[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 16 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H3 : Prop :=
    let A : Array ℕ := #[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 16 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H4 : Prop :=
    let A : Array ℕ := #[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 16 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 k
  fin_cases k
  · exact h1
  · exact h2
  · exact h3
  · exact h4
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1
