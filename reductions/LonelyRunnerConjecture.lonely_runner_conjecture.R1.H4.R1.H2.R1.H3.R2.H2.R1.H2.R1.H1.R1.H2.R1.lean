import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @waltcf
-- Ten speeds, sieve mod 22p: 2 parts of p = 499

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ 499 / 2 →
    (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < 3 ∧
      (a j % 499 = 5 ^ [0, 124, 27].getD k 0 * a i % 499 ∨ (a j + 5 ^ [0, 124, 27].getD k 0 * a i) % 499 = 0)) →
    (∀ i j : Fin 10, i ≠ j → ∀ k, k < 2 →
      ¬ (a j % 499 = 5 ^ [0, 124, 27].getD k 0 * a i % 499 ∨ (a j + 5 ^ [0, 124, 27].getD k 0 * a i) % 499 = 0)) →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % 499 = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * 499 ≤ (s * y i) % (22 * 499) ∧ (s * y i) % (22 * 499) ≤ 20 * 499

def H2 : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ 499 / 2 →
    (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < 5 ∧
      (a j % 499 = 5 ^ [0, 124, 27, 45, 78].getD k 0 * a i % 499 ∨ (a j + 5 ^ [0, 124, 27, 45, 78].getD k 0 * a i) % 499 = 0)) →
    (∀ i j : Fin 10, i ≠ j → ∀ k, k < 3 →
      ¬ (a j % 499 = 5 ^ [0, 124, 27, 45, 78].getD k 0 * a i % 499 ∨ (a j + 5 ^ [0, 124, 27, 45, 78].getD k 0 * a i) % 499 = 0)) →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % 499 = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * 499 ≤ (s * y i) % (22 * 499) ∧ (s * y i) % (22 * 499) ≤ 20 * 499

/-- a class range followed by a tail gives the tail from the start of the range -/
lemma glue_tail (p g : ℕ) (D E : List ℕ) (lo mid : ℕ) (hE : ∀ k < lo, E.getD k 0 = D.getD k 0)
    (hlm : lo ≤ mid) (h1 : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo → ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) (h2 : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∀ i j : Fin 10, i ≠ j → ∀ k, k < mid → ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo → ¬ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p) := by
  intro a h0 hmono h9 hno
  by_cases hc : ∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)
  · refine h1 a h0 hmono h9 hc ?_
    intro i j hij k hk hr
    exact hno i j hij k hk (by rw [hE k hk]; exact hr)
  · refine h2 a h0 hmono h9 ?_
    intro i j hij k hk hr
    exact hc ⟨i, j, hij, k, hk, hr⟩

/-- two consecutive class ranges give their union -/
lemma glue_case (p g : ℕ) (D E : List ℕ) (lo mid hi : ℕ) (hE : ∀ k < mid, D.getD k 0 = E.getD k 0)
    (hlm : lo ≤ mid) (h1 : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo → ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) (h2 : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < hi ∧ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → (∀ i j : Fin 10, i ≠ j → ∀ k, k < mid → ¬ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < hi ∧ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo → ¬ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p) := by
  intro a h0 hmono h9 hex hno
  by_cases hc : ∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)
  · refine h1 a h0 hmono h9 ?_ ?_
    · obtain ⟨i, j, hij, k, hk, hr⟩ := hc
      exact ⟨i, j, hij, k, hk, by rw [hE k hk]; exact hr⟩
    · intro i j hij k hk hr
      exact hno i j hij k hk (by rw [← hE k (by omega)]; exact hr)
  · refine h2 a h0 hmono h9 hex ?_
    intro i j hij k hk hr
    exact hc ⟨i, j, hij, k, hk, hr⟩

/-- the tail from class 0 is the whole sieve at p -/
lemma tail_zero (p g : ℕ) (D : List ℕ) (h : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∀ i j : Fin 10, i ≠ j → ∀ k, k < 0 → ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p) := by
  intro a h0 hmono h9
  exact h a h0 hmono h9 (fun _ _ _ k hk => absurd hk (Nat.not_lt_zero k))

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  exact (glue_case 499 5 [0, 124, 27] [0, 124, 27, 45, 78] 2 3 5 (by decide) (by norm_num) h1 h2)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1
