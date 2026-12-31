import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1_H1_R1_H1_R1

open MeasureTheory SpectralSetProduct

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 75 → 0 < n → n ≤ 3 → 0 < m → spectralProductImpliesRightSpectral n m

def H2 : Prop :=
  ∀ n m : ℕ, 75 < n → n ≤ 150 → 0 < n → n ≤ 3 → 0 < m → spectralProductImpliesRightSpectral n m

theorem main : H1 → H2 → OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 75
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1_H1_R1_H1_R1
