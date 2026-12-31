import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H2.R1.H1.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1

open OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (w : Fin 18 → ℕ), Function.Injective w → (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 18, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 19 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 19 ∣ w i)).card ≤ 8 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 19 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 19 < p → p ≤ 37 → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin 18, i.val + 1 = j.val ∧ j.val + 1 < 18 ∧ 17 * w j < 36 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 18)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose 19 2) ^ 17 →
    ((∃ i, w i % 43 = 0) ∨ ∀ b : Fin 43, 0 < b.val → b.val ≤ 21 →
      ∃ i, let s := min (w i % 43) (43 - w i % 43)
           s = b.val ∨ (s = min (2*b.val % 43) (43 - 2*b.val % 43))) →
    ¬ (∃ a b c d e : ℕ, 14 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ∀ i, w i ∈ List.range' 1 13 ++ [a,b,c,d,e]) →
    ¬ (∃ m a b c d : ℕ, 0 < m ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ i, w i ∈ List.range' m 14 ++ [a,b,c,d]) →
    (∀ n : Fin 57, ∃ i, (n.val*w i)%57 < 3 ∨ 54 < (n.val*w i)%57) →
    ((Finset.univ.filter (fun i => 19 ∣ w i)).card = 8 → ∃ i, 57 ∣ w i) →
    ∃ (i : Fin 18) (a : Fin (w i)), ∀ j,
      let q : ℕ := 19
      let d := q * w i
      let r := ((q * a.val + 1) * w j) % d
      d ≤ q*r ∧ q*r ≤ (q-1)*d

/-- Second half. -/
def H2 : Prop :=
  ∀ (w : Fin 18 → ℕ), ¬ Function.Injective w → (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 18, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 19 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 19 ∣ w i)).card ≤ 8 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 19 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 19 < p → p ≤ 37 → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin 18, i.val + 1 = j.val ∧ j.val + 1 < 18 ∧ 17 * w j < 36 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 18)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose 19 2) ^ 17 →
    ((∃ i, w i % 43 = 0) ∨ ∀ b : Fin 43, 0 < b.val → b.val ≤ 21 →
      ∃ i, let s := min (w i % 43) (43 - w i % 43)
           s = b.val ∨ (s = min (2*b.val % 43) (43 - 2*b.val % 43))) →
    ¬ (∃ a b c d e : ℕ, 14 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ∀ i, w i ∈ List.range' 1 13 ++ [a,b,c,d,e]) →
    ¬ (∃ m a b c d : ℕ, 0 < m ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ i, w i ∈ List.range' m 14 ++ [a,b,c,d]) →
    (∀ n : Fin 57, ∃ i, (n.val*w i)%57 < 3 ∨ 54 < (n.val*w i)%57) →
    ((Finset.univ.filter (fun i => 19 ∣ w i)).card = 8 → ∃ i, 57 ∣ w i) →
    ∃ (i : Fin 18) (a : Fin (w i)), ∀ j,
      let q : ℕ := 19
      let d := q * w i
      let r := ((q * a.val + 1) * w j) % d
      d ≤ q*r ∧ q*r ≤ (q-1)*d

theorem main : H1 → H2 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro w
  by_cases hc : Function.Injective w
  · exact @h1 w hc
  · exact @h2 w hc

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1
