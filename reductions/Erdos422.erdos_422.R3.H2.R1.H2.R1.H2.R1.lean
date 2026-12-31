import OMAReductions.R_Erdos422_erdos_422_R3_H2_R1_H2_R1

-- Reduction Erdos422.erdos_422.R3.H2.R1.H2.R1.H2.R1
-- of step Erdos422.erdos_422.R3.H2.R1.H2.R1.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H2.R1.H2.R1.H2 (odd-order centered
Poisson(lambda_k) factorial-moment ceiling `∑ (30(c^(3) - lam^3) + (c^(5) - lam^5)) < 12 * V`
infinitely often) by separating an eventual 3rd-order ceiling from a cofinal 5th-order ceiling.

- H1 (3rd-order collision ceiling, eventual): `30 * ∑ (c(c-1)(c-2) - lam^3) ≤ 7 * V`.
  Empirical `30 * D_3` on classical Q drops cleanly below 7 for every `16 ≤ k ≤ 22`
  (`6.808` at `k = 16`, `4.104` at `k = 17`, down to `0.225` at `k = 21` and `0.610` at `k = 22`).
- H2 (5th-order collision ceiling, cofinal): `∑ (c^(5) - lam^5) < 5 * V` infinitely often.
  Empirical `D_5` on classical Q lies well below 5 on `k = 14` and every `17 ≤ k ≤ 22`
  (`0.722` at `k = 17`, `0.171` at `k = 21`, `0.372` at `k = 22`).

Using one eventual and one cofinal hypothesis synchronizes cleanly at `max K₀ K` and adds
via `add_lt_add_of_le_of_lt` and `Finset.sum_add_distrib` to give `< 12 * V`.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H2_R1_H2_R1_H2_R1

/-- Eventual 3rd-order centered factorial-moment ceiling `30 * ∑ (c^(3) - lam^3) ≤ 7 * V`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let V : ℝ := 2 ^ k
      let M := Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))
      let C := fun m : ℕ => (((Finset.range (2 ^ (k + 3))).filter
        (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ)
      let lam := (∑ m ∈ M, C m) / V
      ∑ m ∈ M, (let c := C m; 30 * (c * (c - 1) * (c - 2) - lam ^ 3)) ≤ 7 * V

/-- Cofinal 5th-order centered factorial-moment ceiling `∑ (c^(5) - lam^5) < 5 * V`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      let V : ℝ := 2 ^ k
      let M := Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))
      let C := fun m : ℕ => (((Finset.range (2 ^ (k + 3))).filter
        (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ)
      let lam := (∑ m ∈ M, C m) / V
      ∑ m ∈ M, (let c := C m; (c * (c - 1) * (c - 2) * (c - 3) * (c - 4) - lam ^ 5)) < 5 * V

theorem main :
    H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ f hf K
  obtain ⟨a, ha⟩ := h₁ f hf
  obtain ⟨k, hk, h⟩ := h₂ f hf (max a K)
  refine ⟨k, by omega, ?_⟩
  have u := add_lt_add_of_le_of_lt (ha k (by omega)) h
  dsimp only at u ⊢
  rw [Finset.sum_add_distrib]
  exact lt_of_lt_of_eq u (by ring)

end OMA.R_Erdos422_erdos_422_R3_H2_R1_H2_R1_H2_R1
