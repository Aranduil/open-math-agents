import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Complex.Basic

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H3.R3
-- of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H3
-- Credit: @Magicalliuning. Algebraic crossing-window decomposition following
-- V. Jandhyala (Zenodo 25688389, Parts I-II) and Dr.Jo (Zenodo 25166170, §1),
-- formalized over the complex ultrapower with valuation separation.

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter

-- Step 1: Any infinite family of normalised planar 6-body central configurations
-- with μ > 1 produces a global disrupted crossing window over the complex ultrapower.
def H1 : Prop :=
  ∀ μ : ℝ, 1 < μ → (distanceSet μ).Infinite →
    let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
    let m : Fin 6 → K := fun i => Germ.const (mass μ i : ℂ)
    ∃ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c ∧ (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 ∧
      (∀ i j, u i j = u j i) ∧ (∀ i, u i i = 0) ∧
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) ∧
      (∑ i, m i * z i = 0) ∧ (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) ∧
      (∑ i, m i * w i = 0) ∧ (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) ∧
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) ∧
      (∀ x : ℂ, Germ.const x ∈ V) ∧
      0 < a ∧ 0 < b ∧ 1 < a * b ∧
      (∀ i, V.valuation (z i) ≤ a) ∧ (∀ i, V.valuation (w i) ≤ b) ∧
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b) ∧
      (∃ i j, (V.valuation (z i - z j) = a ∨ V.valuation (w i - w j) = b) ∧
        a * b ≤ V.valuation (u i j))

-- Step 2: Every global disrupted crossing window with μ > 1 forces a separated
-- active group U of cardinality ≥ 4 at a major inverse scale D ≥ a * b
-- in either the (z, w) or (w, z) column orientation.
def H2 : Prop :=
  ∀ μ : ℝ, 1 < μ →
    let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
    let m : Fin 6 → K := fun i => Germ.const (mass μ i : ℂ)
    ∀ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c → (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 →
      (∀ i j, u i j = u j i) → (∀ i, u i i = 0) →
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) →
      (∑ i, m i * z i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) →
      (∑ i, m i * w i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) →
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) →
      (∀ x : ℂ, Germ.const x ∈ V) →
      0 < a → 0 < b → 1 < a * b →
      (∀ i, V.valuation (z i) ≤ a) → (∀ i, V.valuation (w i) ≤ b) →
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b) →
      (∃ i j, (V.valuation (z i - z j) = a ∨ V.valuation (w i - w j) = b) ∧
        a * b ≤ V.valuation (u i j)) →
      ∃ (D : V.ValueGroup), a * b ≤ D ∧
        ((∃ U : Finset (Fin 6), 4 ≤ U.card ∧
            (∀ p ∈ U, ∀ q ∈ U, V.valuation (z p - z q) ≤ (D ^ 2 * b)⁻¹) ∧
            (∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b) ∧
            (∀ p ∈ U, ∀ q ∉ U, (D ^ 2 * b)⁻¹ < V.valuation (z p - z q))) ∨
         (∃ U : Finset (Fin 6), 4 ≤ U.card ∧
            (∀ p ∈ U, ∀ q ∈ U, V.valuation (w p - w q) ≤ (D ^ 2 * a)⁻¹) ∧
            (∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (z p - z q) = a) ∧
            (∀ p ∈ U, ∀ q ∉ U, (D ^ 2 * a)⁻¹ < V.valuation (w p - w q))))

-- Step 3: No global crossing window with μ > 1 admits a separated active group
-- of cardinality ≥ 4 at scale D ≥ a * b.
def H3 : Prop :=
  ∀ μ : ℝ, 1 < μ →
    let K := Germ (hyperfilter ℕ : Filter ℕ) ℂ
    let m : Fin 6 → K := fun i => Germ.const (mass μ i : ℂ)
    ∀ (c : ℝ) (z w : Fin 6 → K) (u : Fin 6 → Fin 6 → K)
      (V : ValuationSubring K) (a b : V.ValueGroup),
      0 < c → (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3 →
      (∀ i j, u i j = u j i) → (∀ i, u i i = 0) →
      (∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1) →
      (∑ i, m i * z i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (z i - z j) = z i) →
      (∑ i, m i * w i = 0) → (∀ i, ∑ j, m j * u i j ^ 3 * (w i - w j) = w i) →
      (∑ i, ∑ j, m i * m j * u i j = 2 * Germ.const (c : ℂ)) →
      (∀ x : ℂ, Germ.const x ∈ V) →
      0 < a → 0 < b → 1 < a * b →
      (∀ i, V.valuation (z i) ≤ a) → (∀ i, V.valuation (w i) ≤ b) →
      (∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b) →
      ¬∃ (D : V.ValueGroup) (U : Finset (Fin 6)), a * b ≤ D ∧ 4 ≤ U.card ∧
        (∀ p ∈ U, ∀ q ∈ U, V.valuation (z p - z q) ≤ (D ^ 2 * b)⁻¹) ∧
        (∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b) ∧
        (∀ p ∈ U, ∀ q ∉ U, (D ^ 2 * b)⁻¹ < V.valuation (z p - z q))

theorem main : H1 → H2 → H3 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H3 := by
  intro h1 h2 h3 μ hm
  by_contra hi
  obtain ⟨c, z, w, u, V, a, b, hc, strict, hsym, hdiag, hdist,
    hcz, hrz, hcw, hrw, hen, hv, ha, hb, hab, gz, gw, hatt, hdis⟩ := h1 μ hm hi
  obtain ⟨D, hD, hU | hU⟩ := h2 μ hm c z w u V a b hc strict hsym hdiag hdist
    hcz hrz hcw hrw hen hv ha hb hab gz gw hatt hdis
  · obtain ⟨U, hU4, hcl, hsep, hout⟩ := hU
    exact h3 μ hm c z w u V a b hc strict hsym hdiag hdist
      hcz hrz hcw hrw hen hv ha hb hab gz gw hatt ⟨D, U, hD, hU4, hcl, hsep, hout⟩
  · obtain ⟨U, hU4, hcl, hsep, hout⟩ := hU
    obtain ⟨i₀, hi₀z, hi₀w⟩ := hatt
    exact h3 μ hm c w z u V b a hc strict hsym hdiag
      (fun i j hij => by rw [mul_comm (w i - w j)]; exact hdist i j hij)
      hcw hrw hcz hrz hen hv hb ha (by rw [mul_comm]; exact hab)
      gw gz ⟨i₀, hi₀w, hi₀z⟩ ⟨D, U, by rw [mul_comm]; exact hD, hU4, hcl, hsep, hout⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3
