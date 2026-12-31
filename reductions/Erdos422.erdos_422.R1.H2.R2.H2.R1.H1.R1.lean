import OMAReductions.R_Erdos422_erdos_422_R1_H2_R2_H2_R1

-- Reduction Erdos422.erdos_422.R1.H2.R2.H2.R1.H1.R1
-- of step Erdos422.erdos_422.R1.H2.R2.H2.R1.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R1.H2.R2.H2.R1.H1 (dyadic shell preimage mass
`199 * 2 ^ k ≤ 100 * ∑_{m ∈ [2^k, 2^(k+1))} c_m`) via cumulative occupation
distribution at the two dyadic thresholds `2 ^ k` and `2 ^ (k + 1)`.

Define `F_k(y) = ∑_{m < y} #{x ∈ [1, 2^(k+3)] : g x = m}`. By
`Finset.sum_range_add_sum_Ico`, the shell preimage mass equals
  `F_k(2^(k+1)) - F_k(2^k)`
identically, capturing the exact cancellation between boundary outflows and inflows
across `[2^(k+1), 2^(k+2))`.

- H1 (Cumulative upper bound at `2^k`): eventually `200 * F_k(2^k) ≤ 401 * 2^k`
  (`F_k(2^k) / 2^k ≤ 2.005`). Empirical values on classical Q for `14 ≤ k ≤ 22`:
  all lie in `[1.99750, 2.00031]`.
- H2 (Cumulative lower bound at `2^(k+1)`): eventually `799 * 2^k ≤ 200 * F_k(2^(k+1))`
  (`F_k(2^(k+1)) / 2^k ≥ 3.995`). Empirical values on classical Q for `14 ≤ k ≤ 22`:
  all lie in `[3.99939, 4.00063]`.

Subtracting H1 from H2 yields `199 * 2^k ≤ 100 * (F_k(2^(k+1)) - F_k(2^k))`.
-/

namespace OMA.R_Erdos422_erdos_422_R1_H2_R2_H2_R1_H1_R1

/-- Cumulative occupation upper bound at `2 ^ k`: eventually
`200 * ∑_{m < 2^k} #{x ∈ [1, 2^(k+3)] : g x = m} ≤ 401 * 2 ^ k`. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let C := fun m : ℕ =>
        ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card
      200 * (∑ m ∈ Finset.range (2 ^ k), C m) ≤ 401 * 2 ^ k

/-- Cumulative occupation lower bound at `2 ^ (k + 1)`: eventually
`799 * 2 ^ k ≤ 200 * ∑_{m < 2^(k+1)} #{x ∈ [1, 2^(k+3)] : g x = m}`. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let C := fun m : ℕ =>
        ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card
      799 * 2 ^ k ≤ 200 * ∑ m ∈ Finset.range (2 ^ (k + 1)), C m

theorem main :
    H1 → H2 → OMA.R_Erdos422_erdos_422_R1_H2_R2_H2_R1.H1 := by
  intro h₁ h₂ g h0 h1 h2 hp hr
  obtain ⟨a, ha⟩ := h₁ g h0 h1 h2 hp hr
  obtain ⟨b, hb⟩ := h₂ g h0 h1 h2 hp hr
  refine ⟨max a b, fun k hk => ?_⟩
  specialize ha k (by omega)
  specialize hb k (by omega)
  let C := fun m : ℕ =>
    ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card
  have e := Finset.sum_range_add_sum_Ico C (show (2 : ℕ) ^ k ≤ 2 ^ (k + 1) by
    rw [pow_succ]; omega)
  dsimp only [C] at e ha hb
  omega

end OMA.R_Erdos422_erdos_422_R1_H2_R2_H2_R1_H1_R1
