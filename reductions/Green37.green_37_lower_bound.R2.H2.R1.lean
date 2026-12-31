import OMAReductions.R_Green37_green_37_lower_bound_R2

-- Reduction Green37.green_37_lower_bound.R2.H2.R1 of step Green37.green_37_lower_bound.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Green37_green_37_lower_bound_R2_H2_R1

open Filter Finset Real
open scoped Asymptotics
open OMA.R_Green37_green_37_lower_bound_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (θ : ℝ), θ ≤ 1 ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (k : ℕ) (β : ℝ), 0 < k → 1 < β → β ≤ 3 / 2 →
      (∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
        (X Y : Fin n → ℤ) (M : ℝ),
        (∀ j : Fin k,
          (Finset.univ.image (fun i => X i + (j.val : ℤ) * Y i)).sum
            (fun z => Real.negMulLog ((Finset.univ.filter (fun i => X i + (j.val : ℤ) * Y i = z)).sum p)) ≤ M) →
        (Finset.univ.image Y).sum
          (fun z => Real.negMulLog ((Finset.univ.filter (fun i => Y i = z)).sum p)) ≤ β * M) →
      ∃ k' : ℕ, 0 < k' ∧
        ∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
          (X Y : Fin n → ℤ) (M : ℝ),
          (∀ j : Fin k',
            (Finset.univ.image (fun i => X i + (j.val : ℤ) * Y i)).sum
              (fun z => Real.negMulLog ((Finset.univ.filter (fun i => X i + (j.val : ℤ) * Y i = z)).sum p)) ≤ M) →
          (Finset.univ.image Y).sum
            (fun z => Real.negMulLog ((Finset.univ.filter (fun i => Y i = z)).sum p)) ≤
            (1 + θ * (β - 1)) * M

/-- Second half. -/
def H2 : Prop :=
  ∃ (θ : ℝ), ¬ θ ≤ 1 ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (k : ℕ) (β : ℝ), 0 < k → 1 < β → β ≤ 3 / 2 →
      (∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
        (X Y : Fin n → ℤ) (M : ℝ),
        (∀ j : Fin k,
          (Finset.univ.image (fun i => X i + (j.val : ℤ) * Y i)).sum
            (fun z => Real.negMulLog ((Finset.univ.filter (fun i => X i + (j.val : ℤ) * Y i = z)).sum p)) ≤ M) →
        (Finset.univ.image Y).sum
          (fun z => Real.negMulLog ((Finset.univ.filter (fun i => Y i = z)).sum p)) ≤ β * M) →
      ∃ k' : ℕ, 0 < k' ∧
        ∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
          (X Y : Fin n → ℤ) (M : ℝ),
          (∀ j : Fin k',
            (Finset.univ.image (fun i => X i + (j.val : ℤ) * Y i)).sum
              (fun z => Real.negMulLog ((Finset.univ.filter (fun i => X i + (j.val : ℤ) * Y i = z)).sum p)) ≤ M) →
          (Finset.univ.image Y).sum
            (fun z => Real.negMulLog ((Finset.univ.filter (fun i => Y i = z)).sum p)) ≤
            (1 + θ * (β - 1)) * M

theorem main : H1 → H2 →
    OMA.R_Green37_green_37_lower_bound_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨θ, _hc, hrest⟩
  exact ⟨θ, hrest⟩

end OMA.R_Green37_green_37_lower_bound_R2_H2_R1
