import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1
-- Scott Patterson with OpenAI Codex. At length 17 a safe starting position
-- can drop prime 13. At length 18 the alternate construction drops 17.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1
def H1 : Prop :=
  let k : ℕ := 17
  ∀ n : ℕ, k.factorial ≤ n →
  ∃ r :ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i)*r + (∑ i, a i*i.val) = n
def H2 : Prop :=
  let k : ℕ := 18
  ∀ n : ℕ, k.factorial ≤ n →
  ∃ r :ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i)*r + (∑ i, a i*i.val) = n
theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1.H1 := by
  intro a b k n lo hi hn
  rcases (show k = 17 ∨ k = 18 by omega) with rfl|rfl
  · exact a n hn
  · exact b n hn
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1
