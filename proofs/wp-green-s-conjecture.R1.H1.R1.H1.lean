import OMAReductions.R_wp_green_s_conjecture_R1_H1_R1

-- Step wp-green-s-conjecture.R1.H1.R1.H1: hypothesis H1 of reduction wp-green-s-conjecture.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]     (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K), Finite K → Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →     IsNonhyperelliptic f →     ∀ canonical : C →₀ ℤ, IsCanonical f canonical →     3 ≤ sectionRank f canonical → sectionRank f canonical ≤ 9 →     (∀ D : C →₀ ℤ, IsDivisor D →       IsDivisor (canonical - D) ∧ degree (canonical - D) = degree canonical - degree D) →     (∀ c₁ c₂ : ℤ, IsCliffordIndex f canonical c₁ → IsCliffordIndex f canonical c₂ → c₁ = c₂) →     (∀ p q : ℕ, KoszulExact f canonical (p + 1) q ↔       ∀ z : KoszulSpace f canonical (p + 1) (q + 1),         (z, 0) ∈ koszulGraph f canonical p (q + 1) →         ∃ y : KoszulSpace f canonical (p + 2) q, (y, z) ∈ koszulGraph f canonical (p + 1) q) →     ∀ c : ℤ, IsCliffordIndex f canonical c →     ∀ p : ℕ, (∀ i ≤ p, ∀ q ≥ 1, KoszulExact f canonical i q) ↔ (p : ℤ) < c

theorem OMA.solution : OMA.R_wp_green_s_conjecture_R1_H1_R1.H1 :=
  λ k _ _ _ _ _ _ _ _ ↦ (not_finite k).elim
