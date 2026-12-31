import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H4_R1_H4_R1
import Mathlib

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H3.R2.H2.R1.H4.R1.H4.R1.H1.R1
-- Credit: @waltcf
-- Ten speeds, sieve mod 22p: 4 parts of the primes 433

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ 433 / 2 →
    (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < 1 ∧
      (a j % 433 = 5 ^ [0].getD k 0 * a i % 433 ∨ (a j + 5 ^ [0].getD k 0 * a i) % 433 = 0)) →
    (∀ i j : Fin 10, i ≠ j → ∀ k, k < 0 →
      ¬ (a j % 433 = 5 ^ [0].getD k 0 * a i % 433 ∨ (a j + 5 ^ [0].getD k 0 * a i) % 433 = 0)) →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % 433 = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * 433 ≤ (s * y i) % (22 * 433) ∧ (s * y i) % (22 * 433) ≤ 20 * 433

def H2 : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ 433 / 2 →
    (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < 2 ∧
      (a j % 433 = 5 ^ [0, 79].getD k 0 * a i % 433 ∨ (a j + 5 ^ [0, 79].getD k 0 * a i) % 433 = 0)) →
    (∀ i j : Fin 10, i ≠ j → ∀ k, k < 1 →
      ¬ (a j % 433 = 5 ^ [0, 79].getD k 0 * a i % 433 ∨ (a j + 5 ^ [0, 79].getD k 0 * a i) % 433 = 0)) →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % 433 = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * 433 ≤ (s * y i) % (22 * 433) ∧ (s * y i) % (22 * 433) ≤ 20 * 433

def H3 : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ 433 / 2 →
    (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < 4 ∧
      (a j % 433 = 5 ^ [0, 79, 18, 50].getD k 0 * a i % 433 ∨ (a j + 5 ^ [0, 79, 18, 50].getD k 0 * a i) % 433 = 0)) →
    (∀ i j : Fin 10, i ≠ j → ∀ k, k < 2 →
      ¬ (a j % 433 = 5 ^ [0, 79, 18, 50].getD k 0 * a i % 433 ∨ (a j + 5 ^ [0, 79, 18, 50].getD k 0 * a i) % 433 = 0)) →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % 433 = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * 433 ≤ (s * y i) % (22 * 433) ∧ (s * y i) % (22 * 433) ≤ 20 * 433

def H4 : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ 433 / 2 →
    (∀ i j : Fin 10, i ≠ j → ∀ k, k < 4 →
      ¬ (a j % 433 = 5 ^ [0, 79, 18, 50].getD k 0 * a i % 433 ∨ (a j + 5 ^ [0, 79, 18, 50].getD k 0 * a i) % 433 = 0)) →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % 433 = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * 433 ≤ (s * y i) % (22 * 433) ∧ (s * y i) % (22 * 433) ≤ 20 * 433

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact tail_zero 433 5 [] (glue_tail 433 5 [0] [] 0 1 (by decide) (by norm_num) h1 (glue_tail 433 5 [0, 79] [0] 1 2 (by decide) (by norm_num) h2 (glue_tail 433 5 [0, 79, 18, 50] [0, 79] 2 4 (by decide) (by norm_num) h3 h4)))

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H4_R1_H4_R1_H1_R1
