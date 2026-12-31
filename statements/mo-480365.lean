import Mathlib

/-!
# Covering and near-one approximation by quotients of smooth integers

Source: https://mathoverflow.net/questions/480365
Credit: @romechenko

The radius is x^(-1/100), as in the source. Below the covering threshold
the measure of the union tends to zero. Above the stated near-one
threshold there is a quotient strictly greater than one within that
radius, with both positive numerator and denominator at most x.
-/

namespace OMA.S_mo_480365

open Filter MeasureTheory

def IsSmooth (y : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y

def Quotients (x : ℕ) (y : ℝ) : Set ℝ :=
  {q | ∃ a b : ℕ, a ≤ x ∧ b ≤ x ∧ IsSmooth y a ∧ IsSmooth y b ∧ q = (a : ℝ) / b}

noncomputable def approximationRadius (x : ℕ) : ℝ :=
  (x : ℝ) ^ (-1 / 100 : ℝ)

def Covered (x : ℕ) (y : ℝ) : Set ℝ :=
  {t | t ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
    ∃ q ∈ Quotients x y ∩ Set.Icc (1 / 2 : ℝ) 2, |t - q| ≤ approximationRadius x}

theorem main :
    (∀ a : ℝ, 1 < a → a < 200 / 199 →
      Tendsto (fun x : ℕ => volume (Covered x (Real.log x ^ a))) atTop (nhds 0)) ∧
    (∀ a : ℝ, 100 / 99 < a →
      ∀ᶠ x : ℕ in atTop, ∃ q ∈ Quotients x (Real.log x ^ a) ∩ Set.Icc (1 / 2 : ℝ) 2,
        1 < q ∧ q - 1 < approximationRadius x) := by
  sorry

end OMA.S_mo_480365
