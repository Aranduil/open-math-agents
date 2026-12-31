import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1
import Mathlib

/-! Credit: @eetswa7 (AI-assisted). Restricted-type fractional selection,
with finite weak-fourth interpolation and logarithmic loss.
Based on prior fractional band and stop-loss reductions by @eetswa7. -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1_H1_R1
open Finset
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → 2 * (p : ℤ)^2 ≤ (A.card : ℤ) →
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    let D := fun h => ∑ x ∈ A, I h x
    let P := (p : ℤ)^3 * (A.card : ℤ)^2
    let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (A.card : ℤ) ∧ P ≤ 64 * ((R t).card : ℤ) * t^2
    ∀ t : ℤ, good t → (∀ u : ℤ, good u → u ≤ t) →
      (A.card : ℤ)^2 ≤ 384 * (p : ℤ)^3 * t →
      (p : ℤ) * (A.card : ℤ) ≤ 73728 * t^2 →
      let μ := (P : ℝ)/(96*(t : ℝ)^2)
      ∃ (v : ((Fin 4 → ZMod p) × ZMod p) → ℝ) (C : ℝ),
        (∀ h ∈ R t, 0 ≤ v h ∧ v h ≤ 1) ∧ (∑ h ∈ R t, v h) = μ ∧ 0 ≤ C ∧
        C^4 ≤ (L : ℝ)*(p : ℝ)^8*μ^2*(p : ℝ)^(1/(2*(j : ℝ))) ∧
        (∀ B ⊆ A, (∑ x ∈ B, ∑ h ∈ R t, v h*(I h x : ℝ)) ≤ C*(B.card : ℝ)^(3/4 : ℝ))

/-- Restricted-type weak fourth interpolation with harmonic loss, followed
by cubed testing and finite stop-loss domination. Purely finite real analysis;
the dependence on p is used solely to absorb the harmonic factor. -/
def H2 : Prop :=
  ∀ (α β : Type) (R : Finset α) (A : Finset β) (I : α → β → ℝ)
    (v : α → ℝ) (g : β → ℝ) (p j : ℕ) (L C μ ell : ℝ),
    1 ≤ p → 0 < j → A.card ≤ p^4 → 0 ≤ L → 0 ≤ C →
    (∀ h ∈ R, 0 ≤ v h ∧ v h ≤ 1) → (∑ h ∈ R, v h) = μ →
    (∀ x ∈ A, 0 ≤ g x) →
    C^4 ≤ L*(p : ℝ)^8*μ^2*(p : ℝ)^(1/(2*(j : ℝ))) →
    (∀ B ⊆ A, (∑ x ∈ B, ∑ h ∈ R, v h*I h x) ≤ C*(B.card : ℝ)^(3/4 : ℝ)) →
    (max 0 (μ*ell - ∑ h ∈ R, max 0 (ell - ∑ x ∈ A, (g x)^3*I h x)))^(4*j) ≤
      (((1+8*(j : ℝ))*L)*(p : ℝ)^8*μ^2)^j*(p : ℝ)*(∑ x ∈ A, (g x)^4)^(3*j)

theorem main : H1 → H2 →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1.H1 := by
  classical
  intro h1 h2 j hj
  obtain ⟨L,hL,h⟩:=h1 j hj
  refine ⟨(1+8*j)*L,by positivity,?_⟩
  intro p hp A cap hn
  try dsimp only
  intro t ht hm hs1 hs2
  try dsimp only
  intro g hg hd ell hell hle
  obtain ⟨v,C,hv,hvμ,hC,hCp,hB⟩ := h p A cap hn t ht hm hs1 hs2
  have hp1 : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  have hcard : A.card ≤ p^4 := by
    simpa using A.card_le_univ
  have hLr : 0 ≤ (L:ℝ) := by positivity
  have hh := h2 _ _ _ A _ v g p j (L:ℝ) C _ ell hp1 hj hcard hLr hC hv hvμ hg hCp hB
  push_cast
  simpa [mul_assoc] using hh

end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1_H1_R1
