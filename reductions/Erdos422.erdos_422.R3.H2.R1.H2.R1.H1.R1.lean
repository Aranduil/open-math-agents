import OMAReductions.R_Erdos422_erdos_422_R3_H2_R1_H2_R1

-- Reduction Erdos422.erdos_422.R3.H2.R1.H2.R1.H1.R1
-- of step Erdos422.erdos_422.R3.H2.R1.H2.R1.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H2.R1.H2.R1.H1 (even-order centered
Poisson(lambda_k) factorial-moment floor `-4 * V ≤ ∑ (90(c^(2) - lam^2) + 7(c^(4) - lam^4))`)
by decoupling the 2nd-order dispersion floor from the 4th-order factorial-moment floor.

- H1 (2nd-order non-underdispersion floor, eventual): `-2 * V ≤ 90 * ∑ (c(c-1) - lam^2)`.
  Empirical `90 * D_2` on classical Q for `14 ≤ k ≤ 22` is strictly positive throughout
  (`+5.053` at `k = 14` down to `+0.162` at `k = 21`, `+0.239` at `k = 22`), well above `-2`.
- H2 (4th-order factorial-moment floor, eventual): `-2 * V ≤ 7 * ∑ (c(c-1)(c-2)(c-3) - lam^4)`.
  Empirical `7 * D_4` on classical Q for `14 ≤ k ≤ 22` is strictly positive throughout
  (`+5.742` at `k = 14` down to `+0.235` at `k = 21`, `+0.717` at `k = 22`), well above `-2`.

Adding H1 and H2 via `Finset.sum_add_distrib` yields the parent floor `-4 * V`.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H2_R1_H2_R1_H1_R1

/-- Eventual 2nd-order centered factorial-moment floor `(-2) * V ≤ 90 * ∑ (c(c-1) - lam^2)`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let V : ℝ := 2 ^ k
      let M := Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))
      let C := fun m : ℕ => (((Finset.range (2 ^ (k + 3))).filter
        (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ)
      let lam := (∑ m ∈ M, C m) / V
      (-2) * V ≤ ∑ m ∈ M, (let c := C m; 90 * (c * (c - 1) - lam ^ 2))

/-- Eventual 4th-order centered factorial-moment floor `(-2) * V ≤ 7 * ∑ (c^(4) - lam^4)`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let V : ℝ := 2 ^ k
      let M := Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))
      let C := fun m : ℕ => (((Finset.range (2 ^ (k + 3))).filter
        (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ)
      let lam := (∑ m ∈ M, C m) / V
      (-2) * V ≤ ∑ m ∈ M, (let c := C m; 7 * (c * (c - 1) * (c - 2) * (c - 3) - lam ^ 4))

theorem main :
    H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ f hf
  obtain ⟨a, ha⟩ := h₁ f hf
  obtain ⟨b, hb⟩ := h₂ f hf
  refine ⟨max a b, fun k hk => ?_⟩
  have h := add_le_add (ha k (by omega)) (hb k (by omega))
  dsimp only at h ⊢
  rw [Finset.sum_add_distrib]
  exact le_trans (le_of_eq (by ring)) h

end OMA.R_Erdos422_erdos_422_R3_H2_R1_H2_R1_H1_R1
