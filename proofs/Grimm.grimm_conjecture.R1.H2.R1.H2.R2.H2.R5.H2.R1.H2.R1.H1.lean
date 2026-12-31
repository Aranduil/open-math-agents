import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5_H2_R1_H2_R1

-- Step Grimm.grimm_conjecture.R1.H2.R1.H2.R2.H2.R5.H2.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture.R1.H2.R1.H2.R2.H2.R5.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →     (∀ i : Fin k, (n + i).Composite) →     ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →       n ≤ (k - 1) ^ (T.card - 1) →       (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →       (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →       (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),         ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧           p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →       3 ≤ T.card →       (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,         Function.Injective f ∧ (∀ p, f p ≠ m) ∧           ∀ p : ↥((n + (m.val : ℕ)).primeFactors),             p.val ^ (n + (m.val : ℕ)).factorization p.val ∣               Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →       ∀ b : Fin k, b ∈ T → (∀ i ∈ T, i ≤ b) →       (∀ E : Finset (Fin k), (∀ i ∈ E, i ≤ b ∧ i ∉ T) →         E.card ≤ ((E.biUnion fun i => (n + i).primeFactors) \           (T.biUnion fun i => (n + i).primeFactors)).card) →       (∀ i : Fin k, i ≤ b →         ((n + i).primeFactors ⊆ T.biUnion (fun j => (n + j).primeFactors) ↔ i ∈ T)) →       T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5_H2_R1_H2_R1.H1 := by
  repeat intro _
  exfalso
  first
  | omega
  | linarith
  | simp_all
  | norm_num at *

