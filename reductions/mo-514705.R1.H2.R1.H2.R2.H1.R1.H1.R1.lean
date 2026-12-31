import OMAReductions.R_mo_514705_R1_H2_R1_H2_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H2_R2_H1_R1_H1_R1

open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset
open Finset

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 150 → ∀ (F : Finset (Finset (Fin n))) (G : Fin 6 → Finset (Fin n)) (x : Fin n → ℝ),
    0 < m → (∃ U ∈ F, m + 4 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i, G i ∈ F) → (∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G) →
    (∃ k, (Finset.univ.filter (fun i => k ∈ G i)).card = 3 ∧
      ∀ j, (Finset.univ.filter (fun i => j ∈ G i)).card ≤ 3) →
    (∀ k : Fin n, ∃ S ⊆ F.filter (k ∉ ·),
      (F.filter (fun B => k ∈ B ∧ ∃ A ∈ S, A ⊆ B)).card < S.card) → (∀ i, 0 ≤ x i) → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

def H2 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → ∀ (F : Finset (Finset (Fin n))) (G : Fin 6 → Finset (Fin n)) (x : Fin n → ℝ),
    0 < m → (∃ U ∈ F, m + 4 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i, G i ∈ F) → (∀ A ∈ F, ∃ I : Finset (Fin 6), A = I.biUnion G) →
    (∃ k, (Finset.univ.filter (fun i => k ∈ G i)).card = 3 ∧
      ∀ j, (Finset.univ.filter (fun i => j ∈ G i)).card ≤ 3) →
    (∀ k : Fin n, ∃ S ⊆ F.filter (k ∉ ·),
      (F.filter (fun B => k ∈ B ∧ ∃ A ∈ S, A ⊆ B)).card < S.card) → (∀ i, 0 ≤ x i) → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 150
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_514705_R1_H2_R1_H2_R2_H1_R1_H1_R1
