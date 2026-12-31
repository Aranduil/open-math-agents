import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Why H3 is strictly easier than the target:
-- 1. H1 completely closes n = 4 for all positive masses (Hampton-Moeckel / Albouy-Kaloshin),
--    where the singular locus of the parent target is genuinely nonempty (e.g. Palmore-Simo
--    fold bifurcations of concave kites), raising the body-count threshold from n >= 4 to n >= 5.
-- 2. H2 completely closes all two-distance configurations for n >= 5, proves impossibility of
--    (n - 1)-collinear central configurations along any line in C for n >= 5, and proves the
--    off-axis perpendicular-bisector dichotomy (at least three bodies lie off the real axis, or
--    else the unique pair off the real axis is an equal-mass complex-conjugate pair).
-- 3. Inside main we also prove Shub quantitative compactness in the unit gauge (explicit lower
--    bound -(sum m) * (n + 1)^3 <= l < 0 and uniform collision separation
--    m_i * m_j / ((sum m)^2 * (n + 1)^3) <= ||p_j - p_i|| for all j != i), and eliminate the
--    multiplier variation b and pin u_a = v_a = 0 to reduce the tangent condition to a pure
--    shape-space Hessian zero-eigenvalue equation (b = 0) orthogonal to all four Euclidean
--    similarity generators (translations, dilations, and rotations).

open Finset OMA.S_wpc_smale_6_central_configurations

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1

/-- Finiteness of four-body planar central configurations in the centered unit gauge
for arbitrary positive masses (Hampton-Moeckel / Albouy-Kaloshin). -/
def H1 : Prop :=
  ∀ (m : Fin 4 → ℝ), (∀ i, 0 < m i) → ∀ a : Fin 4,
    ∃ T : Finset (Fin 4 → ℂ), ∀ p : Fin 4 → ℂ,
      IsCentralConfiguration m p → centreOfMass m p = 0 → p a = 1 → p ∈ T

/-- For n >= 5 positive masses: finiteness of two-distance central configurations in the centered
unit gauge, impossibility of (n - 1)-collinear central configurations along any line, and the
off-axis perpendicular-bisector equal-mass dichotomy. -/
def H2 : Prop :=
  (∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n,
    ∃ T : Finset (Fin n → ℂ), ∀ p : Fin n → ℂ,
      IsCentralConfiguration m p → centreOfMass m p = 0 → p a = 1 →
      (∃ d₁ d₂ : ℝ, ∀ i j, i ≠ j → ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂) → p ∈ T) ∧
  (∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ p : Fin n → ℂ,
    IsCentralConfiguration m p →
    ¬ ∃ (k : Fin n) (z : ℂ) (c : ℝ), z ≠ 0 ∧ (p k * z).re ≠ c ∧
      ∀ i, i ≠ k → (p i * z).re = c) ∧
  (∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ p : Fin n → ℂ,
    IsCentralConfiguration m p → centreOfMass m p = 0 →
    (∃ i, 0 < (p i).im) → (∃ i, (p i).im < 0) →
    (∃ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      (p i₁).im ≠ 0 ∧ (p i₂).im ≠ 0 ∧ (p i₃).im ≠ 0) ∨
    (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ m i₁ = m i₂ ∧
      (p i₂).re = (p i₁).re ∧ (p i₂).im = -(p i₁).im ∧
      ∀ k, k ≠ i₁ → k ≠ i₂ → (p k).im = 0))

/-- Remaining singular locus for n >= 5 positive masses: non-two-distance, non-(n-1)-collinear,
collision-separated configurations satisfying the off-axis dichotomy and admitting a nonzero
pure shape-space Hessian kernel vector (b = 0) orthogonal to all four similarity generators. -/
def H3 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n,
    ∃ T : Finset (Fin n → ℂ), ∀ p, IsCentralConfiguration m p →
      centreOfMass m p = 0 → p a = 1 → (∀ i, ‖p i‖ ≤ 1) →
      (∃ i, 0 < ‖p i‖ ∧ ‖p i‖ < 1) →
      (∃ i, 0 < (p i).im) → (∃ i, (p i).im < 0) →
      ¬ (∃ d₁ d₂ : ℝ, ∀ i j, i ≠ j → ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂) →
      ¬ (∃ (k : Fin n) (z : ℂ) (c : ℝ), z ≠ 0 ∧ (p k * z).re ≠ c ∧
          ∀ i, i ≠ k → (p i * z).re = c) →
      ((∃ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
          (p i₁).im ≠ 0 ∧ (p i₂).im ≠ 0 ∧ (p i₃).im ≠ 0) ∨
        (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ m i₁ = m i₂ ∧
          (p i₂).re = (p i₁).re ∧ (p i₂).im = -(p i₁).im ∧
          ∀ k, k ≠ i₁ → k ≠ i₂ → (p k).im = 0)) → (
        let x := fun i => (p i).re
        let y := fun i => (p i).im
        ∃ (l : ℝ) (u v : Fin n → ℝ),
          l < 0 ∧
          -(∑ k, m k) * ((n : ℝ) + 1) ^ 3 ≤ l ∧
          (∀ i j, j ≠ i →
            m i * m j / ((∑ k, m k) ^ 2 * ((n : ℝ) + 1) ^ 3) ≤ ‖p j - p i‖) ∧
          (∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i) ∧
          (∃ i, u i ≠ 0 ∨ v i ≠ 0) ∧
          ∑ i, m i * u i = 0 ∧ ∑ i, m i * v i = 0 ∧
          ∑ i, m i * (x i * u i + y i * v i) = 0 ∧
          ∑ i, m i * (-y i * u i + x i * v i) = 0 ∧
          (∀ i, ∑ j ∈ univ.erase i, m j * (‖p j - p i‖ ^ 3)⁻¹ * ((u j - u i) -
              3 * (‖p j - p i‖ ^ 2)⁻¹ *
                ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (x j - x i)) =
              l * u i) ∧
          (∀ i, ∑ j ∈ univ.erase i, m j * (‖p j - p i‖ ^ 3)⁻¹ * ((v j - v i) -
              3 * (‖p j - p i‖ ^ 2)⁻¹ *
                ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (y j - y i)) =
              l * v i)) → p ∈ T

lemma cm_coords_zero {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 4 ≤ n) (hcm : centreOfMass m p = 0) :
    (∑ i, m i * (p i).re = 0) ∧ (∑ i, m i * (p i).im = 0) := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM : (∑ k, m k) ≠ 0 := (Finset.sum_pos (fun k _ => hm k) hne).ne'
  unfold centreOfMass at hcm
  have hsum : ∑ k, m k • p k = 0 := by
    have := congrArg ((∑ k, m k) • ·) hcm
    rw [smul_smul, mul_inv_cancel₀ hM, one_smul, smul_zero] at this
    exact this
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.re_sum, Complex.im_sum, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.zero_re,
    Complex.zero_im] at hre him
  exact ⟨hre, him⟩

private lemma norm_sq_eq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma pigeonhole_gap {n : ℕ} (x : Fin n → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ c + 1 / ((n : ℝ) + 1) ≤ 1 ∧
      ∀ i, x i ≤ c ∨ c + 1 / ((n : ℝ) + 1) ≤ x i := by
  let N := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  by_contra! bad
  have sel (k : Fin (n + 1)) : ∃ i, (k.val : ℝ) < x i * N ∧ x i * N < (k.val : ℝ) + 1 := by
    have hk : (k.val : ℝ) + 1 ≤ N := by
      dsimp [N]
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hc1 : (k.val : ℝ) / N + 1 / N ≤ 1 := by
      rw [← add_div]
      exact (div_le_one hN).mpr hk
    obtain ⟨i, h1, h2⟩ := bad ((k.val : ℝ) / N) (by positivity) hc1
    refine ⟨i, (div_lt_iff₀ hN).mp h1, ?_⟩
    rw [← add_div] at h2
    exact (lt_div_iff₀ hN).mp h2
  choose f hf using sel
  have aux (i j : Fin (n + 1)) (h : f i = f j) : i.val ≤ j.val := by
    have h1 := (hf i).1
    rw [h] at h1
    have e : (i.val : ℝ) < (j.val : ℝ) + 1 := h1.trans (hf j).2
    have : i.val < j.val + 1 := by exact_mod_cast e
    omega
  have hinj : Function.Injective f := fun i j h =>
    Fin.ext (le_antisymm (aux i j h) (aux j i h.symm))
  have hcard := Fintype.card_le_of_injective f hinj
  simp at hcard

private lemma shub_compactness_bounds {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ} {a : Fin n} {l : ℝ}
    (hm : ∀ i, 0 < m i) (hinj : Function.Injective p)
    (ha : p a = 1) (hmax : ∀ i, ‖p i‖ ≤ 1) (hl_neg : l < 0)
    (hl : ∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i) :
    -(∑ k, m k) * ((n : ℝ) + 1) ^ 3 ≤ l ∧
    (∀ i j, j ≠ i → m i * m j / ((∑ k, m k) ^ 2 * ((n : ℝ) + 1) ^ 3) ≤ ‖p j - p i‖) := by
  let x := fun i => (p i).re
  let y := fun i => (p i).im
  let w := fun i j => (‖p j - p i‖ ^ 3)⁻¹
  let M := ∑ k, m k
  let N := (n : ℝ) + 1
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hne_univ : (univ : Finset (Fin n)).Nonempty := ⟨a, mem_univ a⟩
  have hM_pos : 0 < M := Finset.sum_pos (fun k _ => hm k) hne_univ
  have hw_symm (i j : Fin n) : w j i = w i j := by dsimp [w]; rw [norm_sub_rev]
  have hfx (i : Fin n) : ∑ j : Fin n, m j * w i j * (x j - x i) = l * x i := by
    have h := congrArg Complex.re (hl i)
    simp only [Complex.re_sum, Complex.smul_re, smul_eq_mul, Complex.sub_re, div_eq_mul_inv] at h
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    have hdiag : m i * w i i * (x i - x i) = 0 := by ring
    rw [hdiag, zero_add]
    exact h
  have hfy (i : Fin n) : ∑ j : Fin n, m j * w i j * (y j - y i) = l * y i := by
    have h := congrArg Complex.im (hl i)
    simp only [Complex.im_sum, Complex.smul_im, smul_eq_mul, Complex.sub_im, div_eq_mul_inv] at h
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    have hdiag : m i * w i i * (y i - y i) = 0 := by ring
    rw [hdiag, zero_add]
    exact h
  obtain ⟨c, hc0, hc1, hgap⟩ := pigeonhole_gap x
  let R := univ.filter (fun i : Fin n => c + 1 / N ≤ x i)
  let Rc := univ.filter (fun i : Fin n => ¬ (c + 1 / N ≤ x i))
  have haR : a ∈ R := by
    simp only [R, mem_filter, mem_univ, true_and]
    have hxa : x a = 1 := by dsimp [x]; rw [ha, Complex.one_re]
    linarith
  have hR_pos : 0 < ∑ i ∈ R, m i := Finset.sum_pos (fun i _ => hm i) ⟨a, haR⟩
  have hl_bound : -M * N ^ 3 ≤ l := by
    have hLHS : ((-l) / N) * (∑ i ∈ R, m i) ≤ ∑ i ∈ R, m i * (-l * x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hxi : 1 / N ≤ x i := by
        have := (mem_filter.mp hi).2
        linarith
      have hpos : 0 ≤ m i * (-l) := mul_nonneg (hm i).le (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hxi hpos
      linarith [show -l / N * m i = m i * -l * (1 / N) by ring,
        show m i * (-l * x i) = m i * -l * x i by ring]
    have hEq : (∑ i ∈ R, m i * (-l * x i)) =
        ∑ i ∈ R, ∑ j : Fin n, m i * m j * w i j * (x i - x j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : m i * (-l * x i) = -(m i * (l * x i)) := by ring
      rw [h1, ← hfx i, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hSplit : (∑ i ∈ R, ∑ j : Fin n, m i * m j * w i j * (x i - x j)) =
        (∑ i ∈ R, ∑ j ∈ R, m i * m j * w i j * (x i - x j)) +
        (∑ i ∈ R, ∑ j ∈ Rc, m i * m j * w i j * (x i - x j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Finset.sum_filter_add_sum_filter_not univ (fun j => c + 1 / N ≤ x j) _).symm
    have hRR : (∑ i ∈ R, ∑ j ∈ R, m i * m j * w i j * (x i - x j)) = 0 := by
      have h2 : 2 * (∑ i ∈ R, ∑ j ∈ R, m i * m j * w i j * (x i - x j)) = 0 := by
        rw [two_mul]
        nth_rw 2 [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hw_symm j i]
        ring
      linarith
    have hRRc : (∑ i ∈ R, ∑ j ∈ Rc, m i * m j * w i j * (x i - x j)) ≤
        N ^ 2 * (∑ i ∈ R, m i) * M := by
      have hpt : ∀ i ∈ R, ∀ j ∈ Rc,
          m i * m j * w i j * (x i - x j) ≤ N ^ 2 * m i * m j := by
        intro i hi j hj
        have hxi : c + 1 / N ≤ x i := (mem_filter.mp hi).2
        have hxj : x j ≤ c := (hgap j).resolve_right (mem_filter.mp hj).2
        have hdiff : 1 / N ≤ x i - x j := by linarith
        have hdiff_pos : 0 < x i - x j := lt_of_lt_of_le (one_div_pos.mpr hN_pos) hdiff
        let r := ‖p j - p i‖
        have hr_ge : x i - x j ≤ r := by
          have h1 : x i - x j ≤ |x i - x j| := le_abs_self _
          have h2 : |x i - x j| = |(p i - p j).re| := rfl
          have h3 : |(p i - p j).re| ≤ ‖p i - p j‖ := Complex.abs_re_le_norm _
          rw [norm_sub_rev] at h3
          linarith
        have hr_pos : 0 < r := lt_of_lt_of_le hdiff_pos hr_ge
        have hrN : 1 ≤ r * N := (div_le_iff₀ hN_pos).mp (le_trans hdiff hr_ge)
        have hr2N2 : 1 ≤ r ^ 2 * N ^ 2 := by
          have : 1 ^ 2 ≤ (r * N) ^ 2 := pow_le_pow_left₀ zero_le_one hrN 2
          linarith [show (r * N) ^ 2 = r ^ 2 * N ^ 2 by ring]
        have hcub : x i - x j ≤ r ^ 3 * N ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hr2N2 hr_pos.le
          have : r * (r ^ 2 * N ^ 2) = r ^ 3 * N ^ 2 := by ring
          linarith
        have hw_le : w i j * (x i - x j) ≤ N ^ 2 := by
          dsimp [w]
          have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
          have := mul_le_mul_of_nonneg_left hcub (inv_nonneg.mpr hr3_pos.le)
          have hcancel : (r ^ 3)⁻¹ * (r ^ 3 * N ^ 2) = N ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ hr3_pos.ne', one_mul]
          linarith
        have hmm : 0 ≤ m i * m j := mul_nonneg (hm i).le (hm j).le
        have := mul_le_mul_of_nonneg_left hw_le hmm
        linarith
      calc
        (∑ i ∈ R, ∑ j ∈ Rc, m i * m j * w i j * (x i - x j))
            ≤ ∑ i ∈ R, ∑ j ∈ Rc, (N ^ 2 * m i * m j) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
        _ = N ^ 2 * (∑ i ∈ R, m i) * (∑ j ∈ Rc, m j) := by
          have h1 : ∀ i : Fin n, (∑ j ∈ Rc, N ^ 2 * m i * m j) = (N ^ 2 * m i) * (∑ j ∈ Rc, m j) :=
            fun i => (Finset.mul_sum Rc m (N ^ 2 * m i)).symm
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ N ^ 2 * (∑ i ∈ R, m i) * M := by
          have hRc_le : ∑ j ∈ Rc, m j ≤ M :=
            Finset.sum_le_univ_sum_of_nonneg fun j => (hm j).le
          exact mul_le_mul_of_nonneg_left hRc_le (mul_nonneg (sq_nonneg N) hR_pos.le)
    have hcomb : ((-l) / N) * (∑ i ∈ R, m i) ≤ N ^ 2 * (∑ i ∈ R, m i) * M := by
      linarith
    have hdiv : (-l) / N ≤ N ^ 2 * M := by
      apply le_of_mul_le_mul_right _ hR_pos
      linarith
    have hmul := (div_le_iff₀ hN_pos).mp hdiv
    linarith [show N ^ 2 * M * N = M * N ^ 3 by ring]
  refine ⟨hl_bound, fun i j hij => ?_⟩
  have hvir : ∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * ‖p s - p r‖ ^ 2 =
      2 * (-l) * ∑ k : Fin n, m k * ‖p k‖ ^ 2 := by
    have hvx : 2 * ∑ r : Fin n, m r * x r * (l * x r) =
        - ∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * (x s - x r) ^ 2 := by
      have h1 : ∑ r : Fin n, m r * x r * (l * x r) =
          ∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * (x r * (x s - x r)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← hfx r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [h1, two_mul]
      nth_rw 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hw_symm s r]; ring
    have hvy : 2 * ∑ r : Fin n, m r * y r * (l * y r) =
        - ∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * (y s - y r) ^ 2 := by
      have h1 : ∑ r : Fin n, m r * y r * (l * y r) =
          ∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * (y r * (y s - y r)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← hfy r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [h1, two_mul]
      nth_rw 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hw_symm s r]; ring
    have hLHS_sum : (∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * ‖p s - p r‖ ^ 2) =
        (∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * (x s - x r) ^ 2) +
        (∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * (y s - y r) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [norm_sq_eq_coords, Complex.sub_re, Complex.sub_im]
      dsimp [x, y]; ring
    have hRHS_sum : 2 * (-l) * (∑ k : Fin n, m k * ‖p k‖ ^ 2) =
        - (2 * ∑ r : Fin n, m r * x r * (l * x r) + 2 * ∑ r : Fin n, m r * y r * (l * y r)) := by
      have : (∑ k : Fin n, m k * ‖p k‖ ^ 2) =
          (∑ r : Fin n, m r * x r ^ 2) + (∑ r : Fin n, m r * y r ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by rw [norm_sq_eq_coords]; dsimp [x, y]; ring
      rw [this, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      linarith [show (∑ r : Fin n, 2 * -l * (m r * x r ^ 2)) = -(∑ r : Fin n, 2 * (m r * x r * (l * x r))) by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => by ring,
        show (∑ r : Fin n, 2 * -l * (m r * y r ^ 2)) = -(∑ r : Fin n, 2 * (m r * y r * (l * y r))) by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => by ring]
    linarith
  have hI_le : ∑ k : Fin n, m k * ‖p k‖ ^ 2 ≤ M := by
    dsimp [M]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk1 : ‖p k‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hmax k) 2
      linarith
    nlinarith [hm k]
  have hterm_nn (r s : Fin n) : 0 ≤ m r * m s * w r s * ‖p s - p r‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hm r).le (hm s).le)
      (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))) (sq_nonneg _)
  have hpair_le : 2 * (m i * m j * w i j * ‖p j - p i‖ ^ 2) ≤
      ∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * ‖p s - p r‖ ^ 2 := by
    have h_ij : m i * m j * w i j * ‖p j - p i‖ ^ 2 ≤
        ∑ s : Fin n, m i * m s * w i s * ‖p s - p i‖ ^ 2 :=
      Finset.single_le_sum (fun s _ => hterm_nn i s) (mem_univ j)
    have h_ji : m j * m i * w j i * ‖p i - p j‖ ^ 2 ≤
        ∑ s : Fin n, m j * m s * w j s * ‖p s - p j‖ ^ 2 :=
      Finset.single_le_sum (fun s _ => hterm_nn j s) (mem_univ i)
    have hsym_t : m j * m i * w j i * ‖p i - p j‖ ^ 2 = m i * m j * w i j * ‖p j - p i‖ ^ 2 := by
      rw [hw_symm j i, norm_sub_rev]; ring
    have hsub : ({i, j} : Finset (Fin n)).sum (fun r => ∑ s : Fin n, m r * m s * w r s * ‖p s - p r‖ ^ 2) ≤
        ∑ r : Fin n, ∑ s : Fin n, m r * m s * w r s * ‖p s - p r‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun r => Finset.sum_nonneg fun s _ => hterm_nn r s
    rw [Finset.sum_pair hij.symm] at hsub
    linarith
  have hdist_pos : 0 < ‖p j - p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij))
  have hsimp_t : m i * m j * w i j * ‖p j - p i‖ ^ 2 = m i * m j / ‖p j - p i‖ := by
    dsimp [w]
    have hne : ‖p j - p i‖ ≠ 0 := hdist_pos.ne'
    field_simp [hne]
  have hub : m i * m j / ‖p j - p i‖ ≤ M ^ 2 * N ^ 3 := by
    have h1 : 2 * (-l) * (∑ k : Fin n, m k * ‖p k‖ ^ 2) ≤ 2 * (M * N ^ 3) * M := by
      have hnl_pos : 0 < -l := by linarith
      have hnl_le : -l ≤ M * N ^ 3 := by linarith
      have hI_nn : 0 ≤ ∑ k : Fin n, m k * ‖p k‖ ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hm k).le (sq_nonneg _)
      have ha1 := mul_le_mul hnl_le hI_le hI_nn (by positivity)
      linarith
    linarith
  have hMN_pos : 0 < M ^ 2 * N ^ 3 := by positivity
  rw [div_le_iff₀ hMN_pos]
  have := (div_le_iff₀ hdist_pos).mp hub
  linarith [show M ^ 2 * N ^ 3 * ‖p j - p i‖ = ‖p j - p i‖ * (M ^ 2 * N ^ 3) by ring]

private lemma shape_nullvector_of_pinned
    {n : ℕ} (m x y u v : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (a : Fin n) (l b : ℝ)
    (hm : ∀ i, 0 < m i) (hl : l ≠ 0)
    (hxa : x a = 1) (hya : y a = 0)
    (hcmx : ∑ i, m i * x i = 0) (hcmy : ∑ i, m i * y i = 0)
    (hua : u a = 0) (hva : v a = 0) (huv : ∃ i, u i ≠ 0 ∨ v i ≠ 0)
    (hsum_u : ∑ i, m i * u i = 0) (hsum_v : ∑ i, m i * v i = 0)
    (heuler : b * ∑ i, m i * (x i ^ 2 + y i ^ 2) = -3 * l * ∑ i, m i * (x i * u i + y i * v i))
    (hnsq : ∀ i j, j ≠ i → (x j - x i) ^ 2 + (y j - y i) ^ 2 ≠ 0)
    (hfx : ∀ i, ∑ j ∈ univ.erase i, m j * w i j * (x j - x i) = l * x i)
    (hfy : ∀ i, ∑ j ∈ univ.erase i, m j * w i j * (y j - y i) = l * y i)
    (hlin_x : ∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((u j - u i) -
        3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
          ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (x j - x i)) =
        l * u i + x i * b)
    (hlin_y : ∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((v j - v i) -
        3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
          ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (y j - y i)) =
        l * v i + y i * b) :
    ∃ u' v' : Fin n → ℝ,
      (∃ i, u' i ≠ 0 ∨ v' i ≠ 0) ∧
      ∑ i, m i * u' i = 0 ∧
      ∑ i, m i * v' i = 0 ∧
      ∑ i, m i * (x i * u' i + y i * v' i) = 0 ∧
      ∑ i, m i * (-y i * u' i + x i * v' i) = 0 ∧
      (∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((u' j - u' i) -
          3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
            ((x j - x i) * (u' j - u' i) + (y j - y i) * (v' j - v' i)) * (x j - x i)) =
          l * u' i) ∧
      (∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((v' j - v' i) -
          3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
            ((x j - x i) * (u' j - u' i) + (y j - y i) * (v' j - v' i)) * (y j - y i)) =
          l * v' i) := by
  let I := ∑ i, m i * (x i ^ 2 + y i ^ 2)
  let α := -b / (3 * l)
  let β := (∑ i, m i * (-y i * u i + x i * v i)) / I
  let u' := fun i => u i - α * x i + β * y i
  let v' := fun i => v i - α * y i - β * x i
  have hI_pos : 0 < I := by
    have hnn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ m i * (x i ^ 2 + y i ^ 2) :=
      fun i _ => mul_nonneg (hm i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have ha_pos : 0 < m a * (x a ^ 2 + y a ^ 2) := by
      rw [hxa, hya]; linarith [hm a]
    exact lt_of_lt_of_le ha_pos (Finset.single_le_sum hnn (mem_univ a))
  have hI_ne : I ≠ 0 := hI_pos.ne'
  have h3l : 3 * l ≠ 0 := mul_ne_zero three_ne_zero hl
  refine ⟨u', v', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! hzero
    have ha0 := hzero a
    have hu'a : u' a = -α := by dsimp [u']; rw [hua, hxa, hya]; ring
    have hv'a : v' a = -β := by dsimp [v']; rw [hva, hxa, hya]; ring
    have hα0 : α = 0 := by linarith [ha0.1, hu'a]
    have hβ0 : β = 0 := by linarith [ha0.2, hv'a]
    obtain ⟨i, hi⟩ := huv
    have hui : u i = 0 := by have := (hzero i).1; dsimp [u'] at this; rw [hα0, hβ0] at this; linarith
    have hvi : v i = 0 := by have := (hzero i).2; dsimp [v'] at this; rw [hα0, hβ0] at this; linarith
    exact hi.elim (fun h => h hui) (fun h => h hvi)
  · have : ∑ i, m i * u' i = (∑ i, m i * u i) - α * (∑ i, m i * x i) + β * (∑ i, m i * y i) := by
      simp only [u', mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hsum_u, hcmx, hcmy]; ring
  · have : ∑ i, m i * v' i = (∑ i, m i * v i) - α * (∑ i, m i * y i) - β * (∑ i, m i * x i) := by
      simp only [v', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hsum_v, hcmx, hcmy]; ring
  · have : ∑ i, m i * (x i * u' i + y i * v' i) =
        (∑ i, m i * (x i * u i + y i * v i)) - α * I := by
      dsimp [I, u', v']
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    dsimp [α]
    apply mul_left_cancel₀ h3l
    have halg : 3 * l * ((∑ i, m i * (x i * u i + y i * v i)) - -b / (3 * l) * I) =
        3 * l * (∑ i, m i * (x i * u i + y i * v i)) + b * I := by
      field_simp [h3l]; ring
    rw [halg]
    dsimp [I]
    linarith [heuler]
  · have : ∑ i, m i * (-y i * u' i + x i * v' i) =
        (∑ i, m i * (-y i * u i + x i * v i)) - β * I := by
      dsimp [I, u', v']
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    dsimp [β]
    field_simp [hI_ne]
    ring
  · intro i
    have hterm : ∀ j ∈ univ.erase i,
        m j * w i j * ((u' j - u' i) -
          3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
            ((x j - x i) * (u' j - u' i) + (y j - y i) * (v' j - v' i)) * (x j - x i)) =
        m j * w i j * ((u j - u i) -
          3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
            ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (x j - x i)) +
        2 * α * (m j * w i j * (x j - x i)) +
        β * (m j * w i j * (y j - y i)) := by
      intro j hj
      have hne := hnsq i j (Finset.mem_erase.mp hj).1
      dsimp [u', v']
      field_simp [hne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hlin_x i, hfx i, hfy i]
    dsimp [u', α]
    field_simp [h3l]
    ring
  · intro i
    have hterm : ∀ j ∈ univ.erase i,
        m j * w i j * ((v' j - v' i) -
          3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
            ((x j - x i) * (u' j - u' i) + (y j - y i) * (v' j - v' i)) * (y j - y i)) =
        m j * w i j * ((v j - v i) -
          3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
            ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (y j - y i)) +
        2 * α * (m j * w i j * (y j - y i)) -
        β * (m j * w i j * (x j - x i)) := by
      intro j hj
      have hne := hnsq i j (Finset.mem_erase.mp hj).1
      dsimp [u', v']
      field_simp [hne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hlin_y i, hfy i, hfx i]
    dsimp [v', α]
    field_simp [h3l]
    ring

theorem main : H1 → H2 → H3 →
    OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 n m hm hn a
  obtain rfl | hn5 : n = 4 ∨ 5 ≤ n := by omega
  · obtain ⟨T4, hT4⟩ := h1 m hm a
    exact ⟨T4, fun p hp hcm ha _ _ _ _ _ => hT4 p hp hcm ha⟩
  · obtain ⟨T2, hT2⟩ := h2.1 n m hm hn5 a
    obtain ⟨T5, hT5⟩ := h3 n m hm hn5 a
    refine ⟨T2 ∪ T5, fun p hp hcm ha hmax hinter him_pos him_neg hsing => ?_⟩
    by_cases htwo : ∃ d₁ d₂ : ℝ, ∀ i j, i ≠ j → ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂
    · exact mem_union_left _ (hT2 p hp hcm ha htwo)
    · refine mem_union_right _ (hT5 p hp hcm ha hmax hinter him_pos him_neg htwo
        (h2.2.1 n m hm hn5 p hp) (h2.2.2 n m hm hn5 p hp hcm him_pos him_neg) ?_)
      obtain ⟨l, b, u, v, hl_neg, hl, hua, hva, huv, hsum_u, hsum_v, heuler, hlin_x, hlin_y⟩ := hsing
      obtain ⟨hl_lb, hsep⟩ := shub_compactness_bounds hm hp.1 ha hmax hl_neg hl
      obtain ⟨hcmx, hcmy⟩ := cm_coords_zero hm hn hcm
      let x := fun i => (p i).re
      let y := fun i => (p i).im
      let w := fun i j => (‖p j - p i‖ ^ 3)⁻¹
      have hxa : x a = 1 := by dsimp [x]; rw [ha, Complex.one_re]
      have hya : y a = 0 := by dsimp [y]; rw [ha, Complex.one_im]
      have hnsq_eq (i j : Fin n) : ‖p j - p i‖ ^ 2 = (x j - x i) ^ 2 + (y j - y i) ^ 2 := by
        rw [norm_sq_eq_coords, Complex.sub_re, Complex.sub_im]
      have hnsq_ne (i j : Fin n) (hij : j ≠ i) : (x j - x i) ^ 2 + (y j - y i) ^ 2 ≠ 0 := by
        rw [← hnsq_eq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.1.ne hij)))
      have heuler' : b * ∑ i, m i * (x i ^ 2 + y i ^ 2) = -3 * l * ∑ i, m i * (x i * u i + y i * v i) := by
        have : (∑ i, m i * ‖p i‖ ^ 2) = ∑ i, m i * (x i ^ 2 + y i ^ 2) :=
          Finset.sum_congr rfl fun i _ => by rw [norm_sq_eq_coords]
        rw [← this]; exact heuler
      have hfx (i : Fin n) : ∑ j ∈ univ.erase i, m j * w i j * (x j - x i) = l * x i := by
        have h := congrArg Complex.re (hl i)
        simpa only [Complex.re_sum, Complex.smul_re, smul_eq_mul, Complex.sub_re, div_eq_mul_inv, x, w] using h
      have hfy (i : Fin n) : ∑ j ∈ univ.erase i, m j * w i j * (y j - y i) = l * y i := by
        have h := congrArg Complex.im (hl i)
        simpa only [Complex.im_sum, Complex.smul_im, smul_eq_mul, Complex.sub_im, div_eq_mul_inv, y, w] using h
      have hlin_x' (i : Fin n) : ∑ j ∈ univ.erase i, m j * w i j * ((u j - u i) -
          3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
            ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (x j - x i)) =
          l * u i + x i * b := by
        rw [← hlin_x i]
        refine Finset.sum_congr rfl fun j _ => by rw [← hnsq_eq]
      have hlin_y' (i : Fin n) : ∑ j ∈ univ.erase i, m j * w i j * ((v j - v i) -
          3 * ((x j - x i) ^ 2 + (y j - y i) ^ 2)⁻¹ *
            ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (y j - y i)) =
          l * v i + y i * b := by
        rw [← hlin_y i]
        refine Finset.sum_congr rfl fun j _ => by rw [← hnsq_eq]
      obtain ⟨u', v', huv', hsu', hsv', hdil', hrot', hlx', hly'⟩ :=
        shape_nullvector_of_pinned m x y u v w a l b hm hl_neg.ne hxa hya hcmx hcmy hua hva huv
          hsum_u hsum_v heuler' hnsq_ne hfx hfy hlin_x' hlin_y'
      refine ⟨l, u', v', hl_neg, hl_lb, hsep, hl, huv', hsu', hsv', hdil', hrot', ?_, ?_⟩
      · intro i; rw [← hlx' i]; refine Finset.sum_congr rfl fun j _ => by rw [hnsq_eq]
      · intro i; rw [← hly' i]; refine Finset.sum_congr rfl fun j _ => by rw [hnsq_eq]

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1
