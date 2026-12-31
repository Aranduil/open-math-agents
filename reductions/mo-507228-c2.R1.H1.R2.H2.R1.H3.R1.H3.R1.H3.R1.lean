import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H3_R1

-- Scott Patterson with OpenAI Codex. Consecutive blocks by length.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1
open Finset

def H1 : Prop := ∀ k n : ℕ, 33 ≤ k → k ≤ 33 → k.factorial ≤ n →
  ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i)*r + (∑ i, a i*i.val) = n

def H2 : Prop := ∀ k n : ℕ, 34 ≤ k → k ≤ 34 → k.factorial ≤ n →
  ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i)*r + (∑ i, a i*i.val) = n

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 k n lo hi hn
  by_cases e33 : k ≤ 33
  · exact h1 k n (by omega) e33 hn
  exact h2 k n (by omega) hi hn

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1
