import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib
/-! Divide the concrete weighted Clebsch host into near-uniform fibres,
near-pentagon support, and the remaining compact numerical region.
The first is Reznikov's Lemma 3.2 (now a checked independent Lean port),
and the second is covered by the exact merged R6.H1 arbitrary-attachment
C5 theorem. The remaining matrix region is mathematical work, not assumed solved.
Credit Ivan Reznikov, hexagon:2612.03191v1; @planet-poler-egion #402645;
@damred earlier spectral host reduction; and original R6.H1 authors.
This is not unrestricted Erdős #128 or a first mathematical Clebsch proof. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
open Finset
def H1 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 16 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      (∀ i,1000*w i≤101)→
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1
def H2 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 16 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      (∃ f:Fin 5→Fin 16,Function.Injective f ∧ (∀i j,R (f i) (f j) ↔ i+1=j ∨ j+1=i) ∧ 39<40*(∑i,w (f i)))→
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1
def H3 : Prop :=
    let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
    let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
    ∀ w : Fin 16 → ℝ,
      (∀ i, 0 ≤ w i ∧ 5*w i < 1) → (∑ i, w i) = 1 →
      (∀ i, A.size ≤ i.val → w i = 0) →
      (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
        5*(∑ i ∈ I, w i) < 2 ∧ (1 ≤ 5*(∑ i ∈ I, w i) →
          1 + (∑ i ∈ I, w i) < 3*(∑ j ∈ univ.filter (fun j => ∃ i ∈ I, R i j), w j))) →
      ¬(∀ i,1000*w i≤101)→
      ¬(∃ f:Fin 5→Fin 16,Function.Injective f ∧ (∀i j,R (f i) (f j) ↔ i+1=j ∨ j+1=i) ∧ 39<40*(∑i,w (f i)))→
      ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
 intro h1 h2 h3 w cap norm zero indep
 classical
 let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
 let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
 by_cases u:(∀ i,1000*w i≤101)
 · exact h1 w cap norm zero indep u
 · by_cases v:(∃ f:Fin 5→Fin 16,Function.Injective f ∧ (∀i j,R (f i) (f j) ↔ i+1=j ∨ j+1=i) ∧ 39<40*(∑i,w (f i)))
   · exact h2 w cap norm zero indep v
   · exact h3 w cap norm zero indep u v
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
