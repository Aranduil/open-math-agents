import OMAReductions.R_opg_concavity_of_van_der_waerden_numbers_R1

/-!
# Symmetry and Column-Peeling Reduction (`ℓ = 4` vs. `ℓ ≥ 5`) for Concavity of van der Waerden Numbers (`R1.H2`)

Unconditionally proves color-swap symmetry `w k ℓ = w ℓ k` for all `k, ℓ : ℕ` via the Boolean
complement involution `color ↦ (fun i => !color i)`, and splits the remaining concavity columns
`opg-concavity-of-van-der-waerden-numbers.R1.H2` (`4 ≤ ℓ ≤ k`) into:
- `H1`: the next open column `ℓ = 4` (`∀ k, 4 ≤ k → w (k + 1) 3 ≤ w k 4`), directly continuing
  the proved columns `ℓ ≤ 3`;
- `H2`: the higher columns `5 ≤ ℓ ≤ k` (`w (k + 1) (ℓ - 1) ≤ w k ℓ`).
-/

open OMA.S_opg_concavity_of_van_der_waerden_numbers

namespace OMA.R_opg_concavity_of_van_der_waerden_numbers_R1_H2_R3

private lemma hasProgression_not_color (color : ℕ → Bool) (n k : ℕ) (shade : Bool) :
    hasProgression (fun i => !color i) n k (!shade) ↔ hasProgression color n k shade := by
  constructor
  · rintro ⟨s, d, hs, hd, h⟩
    refine ⟨s, d, hs, hd, fun i hi => ?_⟩
    obtain ⟨hle, hc⟩ := h i hi
    exact ⟨hle, by cases hcol : color (s + i * d) <;> cases shade <;> simp_all⟩
  · rintro ⟨s, d, hs, hd, h⟩
    refine ⟨s, d, hs, hd, fun i hi => ?_⟩
    obtain ⟨hle, hc⟩ := h i hi
    exact ⟨hle, by dsimp only; rw [hc]⟩

private lemma w_comm (k ℓ : ℕ) : w k ℓ = w ℓ k := by
  unfold w
  congr 1
  ext n
  constructor
  · rintro ⟨hn, hall⟩
    refine ⟨hn, fun color => ?_⟩
    rcases hall (fun i => !color i) with hred | hblue
    · exact Or.inr ((hasProgression_not_color color n k false).mp hred)
    · exact Or.inl ((hasProgression_not_color color n ℓ true).mp hblue)
  · rintro ⟨hn, hall⟩
    refine ⟨hn, fun color => ?_⟩
    rcases hall (fun i => !color i) with hred | hblue
    · exact Or.inr ((hasProgression_not_color color n ℓ false).mp hred)
    · exact Or.inl ((hasProgression_not_color color n k true).mp hblue)

/-- Next open column `ℓ = 4`: `w(k + 1, 3) ≤ w(k, 4)` for `k ≥ 4`. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → w (k + 1) 3 ≤ w k 4

/-- Higher columns `5 ≤ ℓ ≤ k`: `w(k + 1, ℓ - 1) ≤ w(k, ℓ)` (equivalently `w(ℓ - 1, k + 1) ≤ w(ℓ, k)`). -/
def H2 : Prop :=
  ∀ k ℓ : ℕ, 5 ≤ ℓ → ℓ ≤ k → w (ℓ - 1) (k + 1) ≤ w ℓ k

theorem main :
    H1 → H2 → OMA.R_opg_concavity_of_van_der_waerden_numbers_R1.H2 := by
  intro h1 h2 k ℓ hℓ hℓk
  by_cases h4 : ℓ = 4
  · subst h4
    exact h1 k hℓk
  · have h5 : 5 ≤ ℓ := by omega
    rw [w_comm (k + 1) (ℓ - 1), w_comm k ℓ]
    exact h2 k ℓ h5 hℓk

end OMA.R_opg_concavity_of_van_der_waerden_numbers_R1_H2_R3
