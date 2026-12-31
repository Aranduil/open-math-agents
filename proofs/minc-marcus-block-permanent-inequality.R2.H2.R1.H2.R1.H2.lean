import OMAReductions.R_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Proof_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1_H2

open Matrix Finset

private lemma abs_round_le_int {x : ℝ} {N : ℕ} (hx : |x| ≤ (N : ℝ)) :
    |(round x : ℝ)| ≤ (N : ℝ) := by
  have hr := abs_sub_round x
  have h1 : -(N : ℝ) ≤ x := (abs_le.mp hx).1
  have h2 : x ≤ (N : ℝ) := (abs_le.mp hx).2
  have hlo : (-(N : ℤ) : ℝ) - 1 < (round x : ℝ) := by
    have : -(1 / 2 : ℝ) ≤ x - (round x : ℝ) ∧ x - (round x : ℝ) ≤ 1 / 2 := abs_le.mp hr
    push_cast
    linarith
  have hhi : (round x : ℝ) < ((N : ℤ) : ℝ) + 1 := by
    have : -(1 / 2 : ℝ) ≤ x - (round x : ℝ) ∧ x - (round x : ℝ) ≤ 1 / 2 := abs_le.mp hr
    push_cast
    linarith
  have hr1 : -(N : ℤ) ≤ round x := by
    have hlt : (-(N : ℤ) - 1 : ℤ) < round x := by exact_mod_cast hlo
    omega
  have hr2 : round x ≤ (N : ℤ) := by
    have hlt : round x < ((N : ℤ) + 1 : ℤ) := by exact_mod_cast hhi
    omega
  rw [abs_le]
  exact ⟨by exact_mod_cast hr1, by exact_mod_cast hr2⟩

private lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
  rw [Complex.re_add_im z] at h
  simpa [Complex.norm_real, Complex.norm_mul, Complex.norm_I] using h

lemma h2_core (ι : Type) [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (q d : ℕ)
    (hd : 0 < d) (hX : ∀ i j, ‖X i j‖ ≤ q) :
    ∃ U V : Matrix ι ι ℤ,
      (∀ i j, |(U i j : ℝ)| ≤ q * (d : ℝ)) ∧ (∀ i j, |(V i j : ℝ)| ≤ q * (d : ℝ)) ∧
      let Y := Matrix.of fun i j =>
        ((((U i j : ℤ) : ℝ) / d : ℝ) : ℂ) + ((((V i j : ℤ) : ℝ) / d : ℝ) : ℂ) * Complex.I
      let t := (1 : ℝ) / d
      let W := fun i j => |(Y i j).re| + |(Y i j).im|
      let E := Matrix.of fun i j => ∑ r, t * (W r i + W r j + t)
      ∀ i j, ‖(Xᴴ * X) i j - (Yᴴ * Y) i j‖ ≤ E i j := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let U : Matrix ι ι ℤ := Matrix.of fun i j => round ((X i j).re * (d : ℝ))
  let V : Matrix ι ι ℤ := Matrix.of fun i j => round ((X i j).im * (d : ℝ))
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i j
    have hre : |(X i j).re| ≤ (q : ℝ) := (Complex.abs_re_le_norm (X i j)).trans (hX i j)
    have hmul : |(X i j).re * (d : ℝ)| ≤ ((q * d : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_pos hd_pos, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hre hd_pos.le
    simpa [U, Nat.cast_mul] using abs_round_le_int hmul
  · intro i j
    have him : |(X i j).im| ≤ (q : ℝ) := (Complex.abs_im_le_norm (X i j)).trans (hX i j)
    have hmul : |(X i j).im * (d : ℝ)| ≤ ((q * d : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_pos hd_pos, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right him hd_pos.le
    simpa [V, Nat.cast_mul] using abs_round_le_int hmul
  · intro Y t W E i j
    have hdiff : ∀ a b : ι, ‖X a b - Y a b‖ ≤ t := by
      intro a b
      have hre_err : |(X a b - Y a b).re| ≤ (1 : ℝ) / (2 * (d : ℝ)) := by
        have hYre : (Y a b).re = ((U a b : ℤ) : ℝ) / (d : ℝ) := by simp [Y]
        have hsub : (X a b - Y a b).re =
            ((X a b).re * (d : ℝ) - ((round ((X a b).re * (d : ℝ)) : ℤ) : ℝ)) / (d : ℝ) := by
          rw [Complex.sub_re, hYre]
          dsimp [U]
          field_simp [hd_pos.ne']
        rw [hsub, abs_div, abs_of_pos hd_pos]
        have hr := abs_sub_round ((X a b).re * (d : ℝ))
        rw [div_le_div_iff₀ hd_pos (by positivity)]
        nlinarith
      have him_err : |(X a b - Y a b).im| ≤ (1 : ℝ) / (2 * (d : ℝ)) := by
        have hYim : (Y a b).im = ((V a b : ℤ) : ℝ) / (d : ℝ) := by simp [Y]
        have hsub : (X a b - Y a b).im =
            ((X a b).im * (d : ℝ) - ((round ((X a b).im * (d : ℝ)) : ℤ) : ℝ)) / (d : ℝ) := by
          rw [Complex.sub_im, hYim]
          dsimp [V]
          field_simp [hd_pos.ne']
        rw [hsub, abs_div, abs_of_pos hd_pos]
        have hr := abs_sub_round ((X a b).im * (d : ℝ))
        rw [div_le_div_iff₀ hd_pos (by positivity)]
        nlinarith
      have hnorm := norm_le_abs_re_add_abs_im (X a b - Y a b)
      have hsum : (1 : ℝ) / (2 * (d : ℝ)) + (1 : ℝ) / (2 * (d : ℝ)) = t := by
        dsimp [t]; field_simp [hd_pos.ne']; ring
      linarith
    have hmat : (Xᴴ * X) i j - (Yᴴ * Y) i j =
        ∑ r : ι, (star (X r i - Y r i) * Y r j + star (Y r i) * (X r j - Y r j) +
          star (X r i - Y r i) * (X r j - Y r j)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_sub]
      ring
    change ‖(Xᴴ * X) i j - (Yᴴ * Y) i j‖ ≤ ∑ r : ι, t * (W r i + W r j + t)
    rw [hmat]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have hdi : ‖X r i - Y r i‖ ≤ t := hdiff r i
    have hdj : ‖X r j - Y r j‖ ≤ t := hdiff r j
    have hWi : ‖Y r i‖ ≤ W r i := norm_le_abs_re_add_abs_im (Y r i)
    have hWj : ‖Y r j‖ ≤ W r j := norm_le_abs_re_add_abs_im (Y r j)
    have hWi_nn : 0 ≤ W r i := (norm_nonneg _).trans hWi
    have hWj_nn : 0 ≤ W r j := (norm_nonneg _).trans hWj
    have htri : ‖star (X r i - Y r i) * Y r j + star (Y r i) * (X r j - Y r j) +
          star (X r i - Y r i) * (X r j - Y r j)‖ ≤
        ‖X r i - Y r i‖ * ‖Y r j‖ + ‖Y r i‖ * ‖X r j - Y r j‖ +
          ‖X r i - Y r i‖ * ‖X r j - Y r j‖ := by
      calc _ ≤ ‖star (X r i - Y r i) * Y r j + star (Y r i) * (X r j - Y r j)‖ +
                ‖star (X r i - Y r i) * (X r j - Y r j)‖ := norm_add_le _ _
        _ ≤ (‖star (X r i - Y r i) * Y r j‖ + ‖star (Y r i) * (X r j - Y r j)‖) +
                ‖star (X r i - Y r i) * (X r j - Y r j)‖ := by
              gcongr; exact norm_add_le _ _
        _ = _ := by simp only [norm_mul, norm_star]
    have h1 : ‖X r i - Y r i‖ * ‖Y r j‖ ≤ t * W r j :=
      mul_le_mul hdi hWj (norm_nonneg _) ht_nn
    have h2 : ‖Y r i‖ * ‖X r j - Y r j‖ ≤ W r i * t :=
      mul_le_mul hWi hdj (norm_nonneg _) hWi_nn
    have h3 : ‖X r i - Y r i‖ * ‖X r j - Y r j‖ ≤ t * t :=
      mul_le_mul hdi hdj (norm_nonneg _) ht_nn
    linarith

end OMA.Proof_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1.H2 :=
  OMA.Proof_minc_marcus_block_permanent_inequality_R2_H2_R1_H2_R1_H2.h2_core
