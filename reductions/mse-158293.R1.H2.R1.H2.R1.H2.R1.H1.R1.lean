import OMAReductions.R_mse_158293_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at i = 450.
-/

namespace OMA.R_mse_158293_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mse_158293 Filter Topology Finset
open scoped Classical
open OMA.R_mse_158293_R1
open OMA.S_mse_158293 Filter Topology Finset
open scoped Classical
open OMA.S_mse_158293 Filter Topology Finset
open scoped Classical

def H1 : Prop :=
  ∀ i j : ℕ, 300 < i → i ≤ 450 → i < j → ∀ s : Finset ℕ, s.Nonempty → Even s.card → i ∉ s → j ∉ s →
    Tendsto (fun K : ℕ =>
      (∑ k ∈ range K, ∏ t ∈ insert i (insert j s),
        if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ) -
      ((∑ k ∈ range K,
        (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + j) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) *
      ((∑ k ∈ range K, ∏ t ∈ s,
        if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)))
      atTop (𝓝 0)

def H2 : Prop :=
  ∀ i j : ℕ, 450 < i → i ≤ 600 → i < j → ∀ s : Finset ℕ, s.Nonempty → Even s.card → i ∉ s → j ∉ s →
    Tendsto (fun K : ℕ =>
      (∑ k ∈ range K, ∏ t ∈ insert i (insert j s),
        if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ) -
      ((∑ k ∈ range K,
        (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + j) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) *
      ((∑ k ∈ range K, ∏ t ∈ s,
        if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)))
      atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mse_158293_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 i j hlo hhi
  by_cases h : i ≤ 450
  · exact h1 i j hlo h
  · exact h2 i j (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_158293_R1_H2_R1_H2_R1_H2_R1_H1_R1
