import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# A modular test on a finite cloud of admissible simplices

Credit: @drdedge. Parent by @William7743, statement by @Hennyrick.

H1 keeps the monomial tables and the geometric budget, but requires no
chain coefficients or exact face cancellations. Record the values of
the cochain on a finite list of admissible tuples in common integer
units. Test these labels for failure of an alternating face primitive
over arbitrarily large prime fields. The list, labels and vertex cloud
are fixed before the primes, while the attempted primitives may depend
on them. One bad prime would not exclude torsion.

H2 is descent of this obstruction to the rationals by clearing
denominators. H3 extracts a rational cycle from nonexistence of a
primitive. Both are independent of geometry. H1 is the open input.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical

namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1

/-- Geometric concentration with finite field tests on faces. -/
def H1 : Prop :=
  ∀ n d X, SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k+2 ≤ j → j+1 ≤ d → j+1 ≤ 2*k → j+1 ≤ n →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y, Y ⊆ X ∧ SmallSupport n (j+1) Y ∧
    ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a) →
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 →
  (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
  ∀ (R : C(HSpace n,HSpace n)) (C τ : ℝ), 0 < C → 0 < τ →
  (∀ x ∈ X, R x = x) →
  (∀ x ∈ X, ∀ y, dist y x < τ → R y ∈ X ∧ dist (R y) x ≤ C * dist y x) →
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧
  ∀ δ : ℝ, 0 < δ → ∀ D : Finset (Fin j → ℂ), (∀ x ∈ D, ‖x‖ ≤ 1) →
  ∃ (m : ℕ) (x : Fin m → Fin j → ℂ) (v : Fin N → Fin m → Fin (n+1) → ℂ)
    (W : Finset (List (Fin j))),
  (∀ t, ‖x t‖ ≤ 1) ∧ (∀ y ∈ D, ∃ t, x t = y) ∧
  (∀ i t, 5/4 ≤ ‖v i t‖ ∧ ‖v i t‖ ≤ 7/4) ∧
  (∀ i t, ‖x t‖ = 1 → ∃ l s, ∃ b : ℂ,
    ‖x s‖ ≤ 1/2 ∧ ‖b‖ ≤ 2 ∧ dist (v i t) (b • v l s) < δ) ∧
  (∀ i q, ∀ a : Fin m → ℂ, ‖∑ t, a t * v i t q‖ ≤ B *
    ‖((fun w : ↥W => ∑ t, a t * (w.val.map (fun r => x t r / 2)).prod),
      (δ : ℂ) • a)‖) ∧
  ∃ (l : ℕ) (P : Fin l → HSpace n)
    (E : Finset (Fin (2*k+1) → Fin l))
    (r : (Fin (2*k+1) → Fin l) → ℝ)
    (b : ℕ) (u : (Fin (2*k+1) → Fin l) → ℤ),
    (∀ i, P i ∈ X) ∧ 0 < b ∧
    (∀ s ∈ E, (u s : ℚ) = (b : ℚ) * L (Finsupp.single
      (R.comp ⟨fun t : BarySimplex (2*k) => ∑ h, t.val h • P (s h),
        continuous_finsetSum _ fun h _ =>
        ((continuous_apply h).comp continuous_subtype_val).smul continuous_const⟩) 1)) ∧
    (∀ B₀ : ℕ, ∃ p : ℕ, p.Prime ∧ B₀ < p ∧
      ¬ ∃ φ : (Fin (2*k) → Fin l) → ZMod p, ∀ s ∈ E,
        (∑ h : Fin (2*k+1), (-1 : ZMod p)^h.val * φ (s ∘ h.succAbove)) = u s) ∧
    (∀ s ∈ E, 0 < r s ∧ r s < δ ∧
      ∀ h, dist (P (s h)) (P (s 0)) ≤ r s) ∧
    (∑ s ∈ E, if ∃ i t, dist (P (s 0)) (projPt (v i t)) < δ
      then 0 else (r s)^(2*k)) < δ

/-- Arbitrarily large bad primes rule out a rational primitive. -/
def H2 : Prop :=
  ∀ (S F : Type) [Fintype F] (m : ℕ) (face : S → Fin m → F) (E : Finset S)
    (u : S → ℤ),
    (∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ B < p ∧
      ¬ ∃ φ : F → ZMod p, ∀ s ∈ E,
        (∑ h, (-1 : ZMod p)^h.val * φ (face s h)) = u s) →
    ¬ ∃ φ : F → ℚ, ∀ s ∈ E,
      (∑ h, (-1 : ℚ)^h.val * φ (face s h)) = u s

/-- Duality on an arbitrary finite list of cells with ordered faces. -/
def H3 : Prop :=
  ∀ (S F : Type) (m : ℕ) (face : S → Fin m → F) (E : Finset S)
    (u : S → ℚ),
    (¬ ∃ φ : F → ℚ, ∀ s ∈ E,
      (∑ h, (-1 : ℚ)^h.val * φ (face s h)) = u s) →
    ∃ A : S →₀ ℚ, A.support ⊆ E ∧
      (∑ s ∈ A.support, ∑ h, Finsupp.single (face s h)
        ((-1 : ℚ)^h.val * A s)) = 0 ∧
      (∑ s ∈ A.support, A s * u s) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 n d X hX k j hk hkj hjd hjk hjn c hc hs hz hp hy L hL hb R C τ hC hτ hfix hR
  obtain ⟨N, B, hB, data⟩ :=
    h1 n d X hX k j hk hkj hjd hjk hjn c hc hs hz hp hy L hL hb R C τ hC hτ hfix hR
  refine ⟨N, B, hB, ?_⟩
  intro δ hδ D hD
  obtain ⟨m, x, v, W, hx, hd, hv, ho, hi, l, P, E, r, b, u, hP, _, hu, hbad, hr, hcost⟩ :=
    data δ hδ D hD
  let face (s : Fin (2*k+1) → Fin l) (h : Fin (2*k+1)) := s ∘ h.succAbove
  obtain ⟨A, hsub, hzero, hne⟩ := h3 _ _ _ face E (fun s => (u s : ℚ))
    (h2 _ _ _ face E u hbad)
  refine ⟨m, x, v, W, hx, hd, hv, ho, hi, l, P, A, r, hP, hzero, ?_,
    fun s hs => hr s (hsub hs), ?_⟩
  · intro hz'
    apply hne
    have he := congrArg (fun t : ℚ => (b : ℚ) * t) hz'
    rw [Finset.mul_sum, mul_zero] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro s hs
    rw [hu s (hsub hs), mul_left_comm]
  · refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) hcost
    intro s hs _
    split
    · exact le_rfl
    · exact pow_nonneg (hr s hs).1.le _

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1
