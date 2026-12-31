import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1
import Mathlib
-- Credit: @drdedge. Weighted incidence criterion by @William7743.
-- Root statement by @Hennyrick.
/-!
# Scalar equations with prescribed pure powers

H1 is the remaining geometric input. For each detector choose n-j
homogeneous equations before either the scale or the cochain. Their
restrictions to a fixed vector subspace are the pure coordinate powers.

H2 asks for pointwise control by those equations, independently of
cycles and detectors. One approach takes monomials of degree
(n-j)(e-1)+1. Every monomial in the missing coordinates at that
degree is divisible by one of the leading powers. Subtracting the
corresponding multiples of the equations leaves only monomials with
a visible factor. Use these identities to write a graph over the
visible coordinates. This requires a quantitative defect estimate,
not just the equality of zero loci.
-/
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set MvPolynomial
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ (e : ℕ) (K : (Fin (n-j) → ℂ) →ₗ[ℂ] Fin (n+1) → ℂ)
    (F : Fin (n-j) → MvPolynomial (Fin (n+1)) ℂ) (C : ℝ),
    0 < e ∧ Function.Injective K ∧ (∀ i, (F i).IsHomogeneous e) ∧
    (∀ t i, eval (K t) (F i) = t i ^ e) ∧ 0 < C ∧
    ∀ η : ℝ, 0 < η →
    ∀ ψ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ,
    (∀ a, ChainIn X a → IsCycle a → (∀ s ∈ a.support, Metric.diam (range s) < η) →
      ψ a = η * φ a) →
    ∃ s : Simplex (2*k) (HSpace n), (∀ t, s t ∈ X) ∧ Metric.diam (range s) < η ∧
      ∃ z : Fin (n+1) → ℂ, ‖z‖ = 1 ∧ projPt z = s (_root_.stdSimplex.vertex 0) ∧
        Metric.diam (range s)^(2*k) * ‖fun i => eval z (F i)‖^2 < C * |ψ (Finsupp.single s 1)|

def H2 : Prop :=
  ∀ (n j e : ℕ), j + 1 ≤ n → 0 < e →
  ∀ (K : (Fin (n-j) → ℂ) →ₗ[ℂ] Fin (n+1) → ℂ)
    (F : Fin (n-j) → MvPolynomial (Fin (n+1)) ℂ),
    Function.Injective K → (∀ i, (F i).IsHomogeneous e) →
    (∀ t i, eval (K t) (F i) = t i ^ e) →
  ∃ (m q : ℕ) (D : (Fin (m+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → Fin (q+1) → ℂ))
    (L : Fin (j+1) × Fin (n+1) → ℂ) (B : ℝ), 0 < B ∧
    Function.Injective (fun u => fun r : Fin (j+1) => ∑ i, L (r,i) • D u i) ∧
    ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 →
    ∃ v : Fin (m+1) → ℂ, ‖v‖ = 1 ∧
      ‖fun i => D v i - ∑ t, projPt z (i,t) • D v t‖^2 ≤ B * ‖fun i => eval z (F i)‖^2

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 n d X hX k j hk hj hd hkj hn c hc hs hy ho hY φ hφ hnz
  obtain ⟨e,K,F,C,he,hK,hdeg,hmon,hC,ob⟩ := h1 n d X hX k j hk hj hd hkj hn c hc hs hy ho hY φ hφ hnz
  obtain ⟨m,q,D,L,B,hB,inj,bound⟩ := h2 n j e hn he K F hK hdeg hmon
  refine ⟨m,q,D,L,inj,?_⟩
  intro η hη ψ agree
  let r := (1 + B*C)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have small : r*η ≤ η := mul_le_of_le_one_left hη.le hr1
  obtain ⟨s,hx,hs',z,hz,heq,lt⟩ := ob (r*η) (mul_pos hr hη) (r • ψ) (by
    intro a ha ca da
    rw [LinearMap.smul_apply,smul_eq_mul,agree a ha ca (fun t ht => (da t ht).trans_le small),mul_assoc])
  obtain ⟨v,hv,hb⟩ := bound z hz
  refine ⟨s,hx,hs'.trans_le small,v,hv,?_⟩
  rw [← heq]
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr] at lt
  have t := mul_le_mul_of_nonneg_left hb (pow_nonneg (Metric.diam_nonneg (s := range s)) (2*k))
  apply lt_of_le_of_lt t
  rw [mul_left_comm]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left lt hB)
  rw [← mul_assoc C,← mul_assoc B]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [← mul_assoc]
  exact (mul_inv_le_one_of_le₀ (by linarith : B*C ≤ 1+B*C) (by positivity))
end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1_H1_R1
