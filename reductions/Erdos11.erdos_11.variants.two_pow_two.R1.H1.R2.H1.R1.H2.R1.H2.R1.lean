import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 4294971296.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 2147485648 < n → n ≤ 4294971296 → n%8 = 1 →
    (∀ e : ℕ, 3 ≤ e → 2^e ≤ 4*(Nat.sqrt n-2) →
      ∃ p : ℕ, p.Prime ∧ p^2*17 ≤ n ∧ p^2 ∣ n-2^e) →
    (∀ (E : Finset ℕ) (W : ℕ), 0 < W →
      (∀ e ∈ E, 3 ≤ e ∧ 2^e ≤ 4*(Nat.sqrt n-2)) →
      (∀ e ∈ E, ∀ p : ℕ, p.Prime → p^2*65 ≤ n → ¬p^2 ∣ n-2^e) →
      E.card ≤ (({1,17,33,41,57} : Finset ℕ).filter (fun c => c.Coprime n ∧
        ∃ e ∈ E, c ∣ n-2^e ∧ ∃ x : ℕ, x < W ∧ x^2 ≡ (n-2^e)/c [MOD W])).card) →
    ∃ k l : ℕ, Squarefree k ∧ n = k+2^l

def H2 : Prop :=
  ∀ n : ℕ, 4294971296 < n → n%8 = 1 →
    (∀ e : ℕ, 3 ≤ e → 2^e ≤ 4*(Nat.sqrt n-2) →
      ∃ p : ℕ, p.Prime ∧ p^2*17 ≤ n ∧ p^2 ∣ n-2^e) →
    (∀ (E : Finset ℕ) (W : ℕ), 0 < W →
      (∀ e ∈ E, 3 ≤ e ∧ 2^e ≤ 4*(Nat.sqrt n-2)) →
      (∀ e ∈ E, ∀ p : ℕ, p.Prime → p^2*65 ≤ n → ¬p^2 ∣ n-2^e) →
      E.card ≤ (({1,17,33,41,57} : Finset ℕ).filter (fun c => c.Coprime n ∧
        ∃ e ∈ E, c ∣ n-2^e ∧ ∃ x : ℕ, x < W ∧ x^2 ≡ (n-2^e)/c [MOD W])).card) →
    ∃ k l : ℕ, Squarefree k ∧ n = k+2^l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4294971296
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H1_R1_H2_R1_H2_R1
