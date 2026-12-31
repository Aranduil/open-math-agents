import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

open Finset Filter Topology OMA.S_wpc_smale_6_central_configurations

private lemma cm_sum_zero {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 1 ≤ n) (hcm : centreOfMass m p = 0) :
    ∑ k, m k • p k = 0 := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM : (∑ k, m k) ≠ 0 := (Finset.sum_pos (fun k _ => hm k) hne).ne'
  unfold centreOfMass at hcm
  have := congrArg ((∑ k, m k) • ·) hcm
  rw [smul_smul, mul_inv_cancel₀ hM, one_smul, smul_zero] at this
  exact this

lemma cm_coords_zero {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 1 ≤ n) (hcm : centreOfMass m p = 0) :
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

lemma no_almost_collinear :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ p : Fin n → ℂ,
      IsCentralConfiguration m p →
      ¬ ∃ (k : Fin n) (z : ℂ) (c : ℝ), z ≠ 0 ∧ (p k * z).re ≠ c ∧
        ∀ i, i ≠ k → (p i * z).re = c := by
  rintro n m hm hn p ⟨hinj, l, hl⟩ ⟨k, z, c, hz, hpk, hline⟩
  let f : ℂ → ℝ := fun w => (w * z).re
  have hf_sub (u v : ℂ) : f (u - v) = f u - f v := by dsimp [f]; rw [sub_mul, Complex.sub_re]
  have hf_smul (r : ℝ) (u : ℂ) : f (r • u) = r * f u := by
    simp [f, Complex.real_smul, Complex.mul_re]; ring
  have hf_sum (s : Finset (Fin n)) (g : Fin n → ℂ) : f (∑ j ∈ s, g j) = ∑ j ∈ s, f (g j) := by
    dsimp [f]; rw [Finset.sum_mul, Complex.re_sum]
  have hline' (i : Fin n) (hi : i ≠ k) : f (p i) = c := hline i hi
  let M := ∑ i : Fin n, m i
  have hM_pos : 0 < M := Finset.sum_pos (fun i _ => hm i) ⟨k, mem_univ k⟩
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hf_cm : f (centreOfMass m p) = c + (m k / M) * (f (p k) - c) := by
    unfold centreOfMass
    rw [hf_smul, hf_sum]
    have hsplit : ∑ i : Fin n, f (m i • p i) = m k * f (p k) + ∑ i ∈ univ.erase k, m i * c := by
      rw [← Finset.add_sum_erase _ _ (mem_univ k), hf_smul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => by
        rw [hf_smul, hline' i (mem_erase.mp hi).1]
    have hsum_m : m k + ∑ i ∈ univ.erase k, m i = M := Finset.add_sum_erase _ _ (mem_univ k)
    have hrest : ∑ i ∈ univ.erase k, m i = M - m k := by linarith
    change M⁻¹ * (∑ i : Fin n, f (m i • p i)) = c + m k / M * (f (p k) - c)
    rw [hsplit, ← Finset.sum_mul, hrest]
    field_simp [hM_ne]
    ring
  have hdelta_ne : f (p k) - c ≠ 0 := sub_ne_zero.mpr hpk
  have hdist_cube : ∀ i : Fin n, i ≠ k → (‖p k - p i‖ ^ 3)⁻¹ = -l / M := by
    intro i hik
    have heq := congrArg f (hl i)
    rw [hf_sum, hf_smul, hf_sub, hline' i hik, hf_cm] at heq
    have hk_mem : k ∈ univ.erase i := mem_erase.mpr ⟨hik.symm, mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem] at heq
    have hrest0 : ∑ j ∈ (univ.erase i).erase k, f ((m j / ‖p j - p i‖ ^ 3) • (p j - p i)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := (mem_erase.mp hj).1
      rw [hf_smul, hf_sub, hline' j hjk, hline' i hik, sub_self, mul_zero]
    rw [hrest0, add_zero, hf_smul, hf_sub, hline' i hik] at heq
    have hmk_ne : m k ≠ 0 := (hm k).ne'
    apply mul_left_cancel₀ (mul_ne_zero hmk_ne hdelta_ne)
    have hL : m k * (f (p k) - c) * (‖p k - p i‖ ^ 3)⁻¹ =
        m k / ‖p k - p i‖ ^ 3 * (f (p k) - c) := by ring
    have hR : m k * (f (p k) - c) * (-l / M) =
        l * (c - (c + m k / M * (f (p k) - c))) := by field_simp [hM_ne]; ring
    rw [hL, hR, heq]
  have hdist_eq : ∀ i j : Fin n, i ≠ k → j ≠ k → ‖p i - p k‖ = ‖p j - p k‖ := by
    intro i j hik hjk
    rw [norm_sub_rev (p i) (p k), norm_sub_rev (p j) (p k)]
    have hinv_eq : (‖p k - p i‖ ^ 3)⁻¹ = (‖p k - p j‖ ^ 3)⁻¹ :=
      (hdist_cube i hik).trans (hdist_cube j hjk).symm
    have hpow_eq : ‖p k - p i‖ ^ 3 = ‖p k - p j‖ ^ 3 := inv_injective hinv_eq
    have ha_nn : 0 ≤ ‖p k - p i‖ := norm_nonneg _
    have hb_nn : 0 ≤ ‖p k - p j‖ := norm_nonneg _
    rcases lt_trichotomy ‖p k - p i‖ ‖p k - p j‖ with hlt | heq | hgt
    · exact absurd hpow_eq (pow_lt_pow_left₀ hlt ha_nn (by decide)).ne
    · exact heq
    · exact absurd hpow_eq.symm (pow_lt_pow_left₀ hgt hb_nn (by decide)).ne
  have hex3 : ∃ i₁ i₂ i₃ : Fin n,
      i₁ ≠ k ∧ i₂ ≠ k ∧ i₃ ≠ k ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
    let a0 : Fin n := ⟨0, by omega⟩
    let a1 : Fin n := ⟨1, by omega⟩
    let a2 : Fin n := ⟨2, by omega⟩
    let a3 : Fin n := ⟨3, by omega⟩
    have h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
    have h03 : a0 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a0, a3] at this; omega
    have h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
    have h13 : a1 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a1, a3] at this; omega
    have h23 : a2 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a2, a3] at this; omega
    by_cases hk0 : k = a0
    · subst hk0; exact ⟨a1, a2, a3, h01.symm, h02.symm, h03.symm, h12, h13, h23⟩
    · by_cases hk1 : k = a1
      · subst hk1; exact ⟨a0, a2, a3, h01, h12.symm, h13.symm, h02, h03, h23⟩
      · by_cases hk2 : k = a2
        · subst hk2; exact ⟨a0, a1, a3, h02, h12, h23.symm, h01, h03, h13⟩
        · exact ⟨a0, a1, a2, Ne.symm hk0, Ne.symm hk1, Ne.symm hk2, h01, h02, h12⟩
  obtain ⟨i₁, i₂, i₃, h1k, h2k, h3k, h12, h13, h23⟩ := hex3
  let w₁ : ℂ := (p i₁ - p k) * z
  let w₂ : ℂ := (p i₂ - p k) * z
  let w₃ : ℂ := (p i₃ - p k) * z
  have hre1 : w₁.re = c - f (p k) := by change f (p i₁ - p k) = _; rw [hf_sub, hline' i₁ h1k]
  have hre2 : w₂.re = c - f (p k) := by change f (p i₂ - p k) = _; rw [hf_sub, hline' i₂ h2k]
  have hre3 : w₃.re = c - f (p k) := by change f (p i₃ - p k) = _; rw [hf_sub, hline' i₃ h3k]
  have hnw12 : ‖w₁‖ = ‖w₂‖ := by dsimp [w₁, w₂]; rw [norm_mul, norm_mul, hdist_eq i₁ i₂ h1k h2k]
  have hnw13 : ‖w₁‖ = ‖w₃‖ := by dsimp [w₁, w₃]; rw [norm_mul, norm_mul, hdist_eq i₁ i₃ h1k h3k]
  have him12 : w₁.im ^ 2 = w₂.im ^ 2 := by
    have h1 := norm_sq_eq_coords w₁
    have h2 := norm_sq_eq_coords w₂
    rw [hnw12, hre1] at h1
    rw [hre2] at h2
    linarith
  have him13 : w₁.im ^ 2 = w₃.im ^ 2 := by
    have h1 := norm_sq_eq_coords w₁
    have h3 := norm_sq_eq_coords w₃
    rw [hnw13, hre1] at h1
    rw [hre3] at h3
    linarith
  have heq_p {u v : Fin n} (hw : (p u - p k) * z = (p v - p k) * z) : u = v :=
    hinj (sub_left_inj.mp (mul_right_cancel₀ hz hw))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him12 with h12_im | h12_im
  · exact h12 (heq_p (Complex.ext (hre1.trans hre2.symm) h12_im))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp him13 with h13_im | h13_im
    · exact h13 (heq_p (Complex.ext (hre1.trans hre3.symm) h13_im))
    · exact h23 (heq_p (Complex.ext (hre2.trans hre3.symm) (by linarith)))

lemma sum_erase_swap {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, F i j) = ∑ i : Fin n, ∑ j ∈ univ.erase i, F j i := by
  have h (G : Fin n → Fin n → ℝ) :
      (∑ i : Fin n, ∑ j ∈ univ.erase i, G i j) =
      ∑ i : Fin n, ∑ j : Fin n, if j ≠ i then G i j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [Finset.mem_erase]
  rw [h F, h (fun i j => F j i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

private lemma lagrange_zero_momentum {n : ℕ} (m u : Fin n → ℝ)
    (hsum : ∑ i, m i * u i = 0) :
    2 * (∑ k, m k) * (∑ i, m i * u i ^ 2) =
    ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (u j - u i) ^ 2 := by
  have hfull : (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (u j - u i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, m i * m j * (u j - u i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp
  rw [hfull]
  have hterm (i j : Fin n) : m i * m j * (u j - u i) ^ 2 =
      m i * (m j * u j ^ 2) + m j * (m i * u i ^ 2) - 2 * ((m i * u i) * (m j * u j)) := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, m i * (m j * u j ^ 2)) =
      (∑ i, m i) * (∑ j, m j * u j ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, m j * (m i * u i ^ 2)) =
      (∑ j, m j) * (∑ i, m i * u i ^ 2) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * ((m i * u i) * (m j * u j))) = 0 := by
    have hin (i : Fin n) : (∑ j : Fin n, 2 * ((m i * u i) * (m j * u j))) = 0 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_zero, mul_zero]
    simp_rw [hin, Finset.sum_const_zero]
  rw [h1, h2, h3]
  ring

private lemma shape_nullvector_energy_balance {n : ℕ} (m x y u v : Fin n → ℝ)
    (w r2inv : Fin n → Fin n → ℝ) (l : ℝ)
    (hM : (∑ k, m k) ≠ 0)
    (hw_sym : ∀ i j, w j i = w i j) (hr2_sym : ∀ i j, r2inv j i = r2inv i j)
    (hsum_u : ∑ i, m i * u i = 0) (hsum_v : ∑ i, m i * v i = 0)
    (hlx : ∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((u j - u i) -
        3 * r2inv i j * ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (x j - x i)) =
        l * u i)
    (hly : ∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((v j - v i) -
        3 * r2inv i j * ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (y j - y i)) =
        l * v i) :
    3 * (∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * w i j * r2inv i j *
          ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) ^ 2) =
    ∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * (w i j + l / (∑ k, m k)) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) := by
  let M := ∑ k, m k
  let dot (i j : Fin n) := (x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)
  have hdot_sym (i j : Fin n) : dot j i = dot i j := by dsimp [dot]; ring
  have hpair_x : 2 * (∑ i, m i * u i * (l * u i)) =
      - ∑ i : Fin n, ∑ j ∈ univ.erase i,
          m i * m j * w i j * ((u j - u i) ^ 2 - 3 * r2inv i j * dot i j * (x j - x i) * (u j - u i)) := by
    have h1 : (∑ i, m i * u i * (l * u i)) =
        ∑ i : Fin n, ∑ j ∈ univ.erase i,
          u i * (m i * m j * w i j * ((u j - u i) - 3 * r2inv i j * dot i j * (x j - x i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hlx i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp [dot]; ring
    rw [h1, two_mul]
    nth_rw 2 [sum_erase_swap (fun i j =>
      u i * (m i * m j * w i j * ((u j - u i) - 3 * r2inv i j * dot i j * (x j - x i))))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_sym i j, hr2_sym i j, hdot_sym i j]
    ring
  have hpair_y : 2 * (∑ i, m i * v i * (l * v i)) =
      - ∑ i : Fin n, ∑ j ∈ univ.erase i,
          m i * m j * w i j * ((v j - v i) ^ 2 - 3 * r2inv i j * dot i j * (y j - y i) * (v j - v i)) := by
    have h1 : (∑ i, m i * v i * (l * v i)) =
        ∑ i : Fin n, ∑ j ∈ univ.erase i,
          v i * (m i * m j * w i j * ((v j - v i) - 3 * r2inv i j * dot i j * (y j - y i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hly i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp [dot]; ring
    rw [h1, two_mul]
    nth_rw 2 [sum_erase_swap (fun i j =>
      v i * (m i * m j * w i j * ((v j - v i) - 3 * r2inv i j * dot i j * (y j - y i))))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_sym i j, hr2_sym i j, hdot_sym i j]
    ring
  have hlag_u := lagrange_zero_momentum m u hsum_u
  have hlag_v := lagrange_zero_momentum m v hsum_v
  have hl_u : 2 * (∑ i, m i * u i * (l * u i)) =
      (l / M) * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (u j - u i) ^ 2 := by
    have h2 : (∑ i, m i * u i * (l * u i)) = l * ∑ i, m i * u i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2]; dsimp [M]
    field_simp [hM]
    linear_combination l * hlag_u
  have hl_v : 2 * (∑ i, m i * v i * (l * v i)) =
      (l / M) * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (v j - v i) ^ 2 := by
    have h2 : (∑ i, m i * v i * (l * v i)) = l * ∑ i, m i * v i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2]; dsimp [M]
    field_simp [hM]
    linear_combination l * hlag_v
  have hsum_xy :
      (∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * w i j * ((u j - u i) ^ 2 - 3 * r2inv i j * dot i j * (x j - x i) * (u j - u i))) +
      (∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * w i j * ((v j - v i) ^ 2 - 3 * r2inv i j * dot i j * (y j - y i) * (v j - v i))) =
      (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * w i j * ((u j - u i) ^ 2 + (v j - v i) ^ 2)) -
      3 * (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * w i j * r2inv i j * (dot i j) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [dot]; ring
  have hsum_B :
      (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (w i j + l / M) * ((u j - u i) ^ 2 + (v j - v i) ^ 2)) =
      (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * w i j * ((u j - u i) ^ 2 + (v j - v i) ^ 2)) +
      (l / M) * (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (u j - u i) ^ 2) +
      (l / M) * (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (v j - v i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  dsimp [M, dot] at *
  linarith

lemma rotated_line_dichotomy :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n, ∀ p : Fin n → ℂ,
      IsCentralConfiguration m p → centreOfMass m p = 0 → p a = 1 →
      (∃ i, 0 < (p i).im) →
      ∀ z : ℂ, z ≠ 0 →
        (∃ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
          (p i₁ * z).re ≠ 0 ∧ (p i₂ * z).re ≠ 0 ∧ (p i₃ * z).re ≠ 0) ∨
        (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ m i₁ = m i₂ ∧
          (p i₂ * z).re = -(p i₁ * z).re ∧ (p i₂ * z).im = (p i₁ * z).im ∧
          ∀ k, k ≠ i₁ → k ≠ i₂ → (p k * z).re = 0) := by
  classical
  rintro n m hm hn a p ⟨hinj, l, hl⟩ hcm ha ⟨ib, hib⟩ z hz
  let f : Fin n → ℝ := fun k => (p k * z).re
  have hsum_p := cm_sum_zero hm (by omega) hcm
  have hsum_f : ∑ k, m k * f k = 0 := by
    have hz_sum : (∑ k, m k • p k) * z = 0 := by rw [hsum_p, zero_mul]
    rw [Finset.sum_mul] at hz_sum
    have hre := congrArg Complex.re hz_sum
    simp only [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul, mul_assoc]
    simp [f, Complex.mul_re]
  have hnot_all_zero : ∃ k : Fin n, f k ≠ 0 := by
    by_contra! hall
    have ha0 : z.re = 0 := by
      have := hall a
      dsimp [f] at this
      rw [ha, one_mul] at this
      exact this
    have him_ne : z.im ≠ 0 := fun hzi => hz (Complex.ext ha0 hzi)
    have hb0 := hall ib
    dsimp [f] at hb0
    rw [Complex.mul_re, ha0, mul_zero, zero_sub, neg_eq_zero] at hb0
    exact (mul_ne_zero hib.ne' him_ne) hb0
  have hex_pos : ∃ i₁ : Fin n, 0 < f i₁ := by
    by_contra! hle
    have hall0 : ∀ k ∈ (univ : Finset (Fin n)), m k * f k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos (fun k _ =>
        mul_nonpos_of_nonneg_of_nonpos (hm k).le (hle k))).mp hsum_f
    obtain ⟨k, hk⟩ := hnot_all_zero
    exact hk ((mul_eq_zero.mp (hall0 k (mem_univ k))).resolve_left (hm k).ne')
  have hex_neg : ∃ i₂ : Fin n, f i₂ < 0 := by
    by_contra! hge
    have hall0 : ∀ k ∈ (univ : Finset (Fin n)), m k * f k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hm k).le (hge k))).mp hsum_f
    obtain ⟨k, hk⟩ := hnot_all_zero
    exact hk ((mul_eq_zero.mp (hall0 k (mem_univ k))).resolve_left (hm k).ne')
  obtain ⟨i₁, hi₁⟩ := hex_pos
  obtain ⟨i₂, hi₂⟩ := hex_neg
  have h12 : i₁ ≠ i₂ := fun h => by rw [h] at hi₁; linarith
  by_cases h3 : ∃ i₃ : Fin n, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ f i₃ ≠ 0
  · obtain ⟨i₃, h31, h32, hf3⟩ := h3
    exact Or.inl ⟨i₁, i₂, i₃, h12, h31.symm, h32.symm, hi₁.ne', hi₂.ne, hf3⟩
  · push Not at h3
    right
    have hm_f : m i₁ * f i₁ + m i₂ * f i₂ = 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i₁)] at hsum_f
      have h2mem : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨h12.symm, mem_univ i₂⟩
      rw [← Finset.add_sum_erase _ _ h2mem] at hsum_f
      have hrest0 : ∑ k ∈ (univ.erase i₁).erase i₂, m k * f k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk2 : k ≠ i₂ := (mem_erase.mp hk).1
        have hk1 : k ≠ i₁ := (mem_erase.mp (mem_erase.mp hk).2).1
        rw [h3 k hk1 hk2, mul_zero]
      linarith
    have hbisect : ∀ k : Fin n, k ≠ i₁ → k ≠ i₂ →
        (f i₁) ^ 2 + ((p i₁ * z).im - (p k * z).im) ^ 2 =
        (f i₂) ^ 2 + ((p i₂ * z).im - (p k * z).im) ^ 2 := by
      intro k hk1 hk2
      have hfk : f k = 0 := h3 k hk1 hk2
      have hlz := congrArg (fun w => (w * z).re) (hl k)
      rw [hcm, sub_zero, Finset.sum_mul, Complex.re_sum] at hlz
      have hrhs : (l • p k * z).re = 0 := by
        rw [Complex.real_smul, mul_assoc]
        have : ((l : ℂ) * (p k * z)).re = l * f k := by simp [f, Complex.mul_re]
        rw [this, hfk, mul_zero]
      rw [hrhs] at hlz
      have hterm_re (j : Fin n) :
          (((m j / ‖p j - p k‖ ^ 3) • (p j - p k)) * z).re =
          (m j / ‖p j - p k‖ ^ 3) * (f j - f k) := by
        rw [Complex.real_smul, mul_assoc, sub_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
      simp_rw [hterm_re, hfk, sub_zero] at hlz
      have h1mem : i₁ ∈ univ.erase k := mem_erase.mpr ⟨hk1.symm, mem_univ i₁⟩
      rw [← Finset.add_sum_erase _ _ h1mem] at hlz
      have h2mem : i₂ ∈ (univ.erase k).erase i₁ :=
        mem_erase.mpr ⟨h12.symm, mem_erase.mpr ⟨hk2.symm, mem_univ i₂⟩⟩
      rw [← Finset.add_sum_erase _ _ h2mem] at hlz
      have hrest0 : ∑ j ∈ ((univ.erase k).erase i₁).erase i₂,
          (m j / ‖p j - p k‖ ^ 3) * f j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj2 : j ≠ i₂ := (mem_erase.mp hj).1
        have hj1 : j ≠ i₁ := (mem_erase.mp (mem_erase.mp hj).2).1
        rw [h3 j hj1 hj2, mul_zero]
      rw [hrest0, add_zero] at hlz
      have hprod_pos : 0 < m i₁ * f i₁ := mul_pos (hm i₁) hi₁
      have hdiff0 : m i₁ * f i₁ * ((‖p i₁ - p k‖ ^ 3)⁻¹ - (‖p i₂ - p k‖ ^ 3)⁻¹) = 0 := by
        have : m i₂ * f i₂ = -(m i₁ * f i₁) := by linarith
        calc m i₁ * f i₁ * ((‖p i₁ - p k‖ ^ 3)⁻¹ - (‖p i₂ - p k‖ ^ 3)⁻¹)
            = m i₁ / ‖p i₁ - p k‖ ^ 3 * f i₁ + (m i₂ * f i₂) * (‖p i₂ - p k‖ ^ 3)⁻¹ := by
                rw [this]; ring
          _ = m i₁ / ‖p i₁ - p k‖ ^ 3 * f i₁ + m i₂ / ‖p i₂ - p k‖ ^ 3 * f i₂ := by ring
          _ = 0 := hlz
      have hinv_eq : (‖p i₁ - p k‖ ^ 3)⁻¹ = (‖p i₂ - p k‖ ^ 3)⁻¹ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hprod_pos.ne')
      have hpow_eq : ‖p i₁ - p k‖ ^ 3 = ‖p i₂ - p k‖ ^ 3 := inv_injective hinv_eq
      have hnorm_eq : ‖p i₁ - p k‖ = ‖p i₂ - p k‖ := by
        rcases lt_trichotomy ‖p i₁ - p k‖ ‖p i₂ - p k‖ with hlt | hn_eq | hgt
        · exact absurd hpow_eq (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)).ne
        · exact hn_eq
        · exact absurd hpow_eq.symm (pow_lt_pow_left₀ hgt (norm_nonneg _) (by decide)).ne
      have hmul_eq : ‖(p i₁ - p k) * z‖ ^ 2 = ‖(p i₂ - p k) * z‖ ^ 2 := by
        rw [norm_mul, norm_mul, hnorm_eq]
      rw [norm_sq_eq_coords, norm_sq_eq_coords, sub_mul, sub_mul,
        Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im] at hmul_eq
      change (f i₁ - f k) ^ 2 + ((p i₁ * z).im - (p k * z).im) ^ 2 =
        (f i₂ - f k) ^ 2 + ((p i₂ * z).im - (p k * z).im) ^ 2 at hmul_eq
      rw [hfk, sub_zero, sub_zero] at hmul_eq
      exact hmul_eq
    let S : Finset (Fin n) := (univ.erase i₁).erase i₂
    have hcard : 3 ≤ S.card := by
      have h1 : (univ.erase i₁).card = n - 1 := by simp
      have h2mem : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨h12.symm, mem_univ i₂⟩
      have h2 : S.card = (univ.erase i₁).card - 1 := Finset.card_erase_of_mem h2mem
      omega
    obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hk1_1 : k₁ ≠ i₁ := (mem_erase.mp (mem_erase.mp hk₁).2).1
    have hk1_2 : k₁ ≠ i₂ := (mem_erase.mp hk₁).1
    have hk2_1 : k₂ ≠ i₁ := (mem_erase.mp (mem_erase.mp hk₂).2).1
    have hk2_2 : k₂ ≠ i₂ := (mem_erase.mp hk₂).1
    have hb1 := hbisect k₁ hk1_1 hk1_2
    have hb2 := hbisect k₂ hk2_1 hk2_2
    have hkim_ne : (p k₁ * z).im ≠ (p k₂ * z).im := fun him_eq => by
      have hre_eq : (p k₁ * z).re = (p k₂ * z).re :=
        (h3 k₁ hk1_1 hk1_2).trans (h3 k₂ hk2_1 hk2_2).symm
      exact hk12 (hinj (mul_right_cancel₀ hz (Complex.ext hre_eq him_eq)))
    have hprod_im : ((p i₁ * z).im - (p i₂ * z).im) * ((p k₁ * z).im - (p k₂ * z).im) = 0 := by
      linarith
    have him12 : (p i₂ * z).im = (p i₁ * z).im := by
      have := (mul_eq_zero.mp hprod_im).resolve_right (sub_ne_zero.mpr hkim_ne)
      linarith
    have hf_sq : (f i₁) ^ 2 = (f i₂) ^ 2 := by
      rw [him12] at hb1; linarith
    have hre12 : f i₂ = -f i₁ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf_sq with heq | hneg
      · linarith
      · linarith
    have hm12 : m i₁ = m i₂ := by
      rw [hre12] at hm_f
      have : (m i₁ - m i₂) * f i₁ = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hi₁.ne'
      linarith
    exact ⟨i₁, i₂, h12, hm12, hre12, him12, h3⟩

lemma noncollinear_isometric_rigidity :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 3 ≤ n → ∀ (a : Fin n) (p : Fin n → ℂ),
      centreOfMass m p = 0 → p a = 1 → (∃ i, 0 < (p i).im) →
      ∀ u v : Fin n → ℝ,
        ∑ i, m i * u i = 0 → ∑ i, m i * v i = 0 →
        ∑ i, m i * (-(p i).im * u i + (p i).re * v i) = 0 →
        (∀ i j, ((p j).re - (p i).re) * (u j - u i) + ((p j).im - (p i).im) * (v j - v i) = 0) →
        ∀ i, u i = 0 ∧ v i = 0 := by
  intro n m hm hn a p hcm ha ⟨b, hyb⟩ u v hsu hsv hrot hiso
  let x : Fin n → ℝ := fun i => (p i).re
  let y : Fin n → ℝ := fun i => (p i).im
  obtain ⟨hcmx, hcmy⟩ := cm_coords_zero hm (by omega) hcm
  have hxa : x a = 1 := by dsimp [x]; rw [ha, Complex.one_re]
  have hya : y a = 0 := by dsimp [y]; rw [ha, Complex.one_im]
  have hne_univ : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM_pos : 0 < ∑ k, m k := Finset.sum_pos (fun k _ => hm k) hne_univ
  have hM_ne : (∑ k, m k) ≠ 0 := hM_pos.ne'
  have hex_c : ∃ c : Fin n, (x b - 1) * y c - y b * (x c - 1) ≠ 0 := by
    by_contra! hcol
    have hsum_col : ∑ i, m i * ((x b - 1) * y i - y b * (x i - 1)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hcol i, mul_zero]
    have hexp : (∑ i, m i * ((x b - 1) * y i - y b * (x i - 1))) =
        (x b - 1) * (∑ i, m i * y i) - y b * (∑ i, m i * x i) + y b * (∑ i, m i) := by
      have : ∀ i : Fin n, m i * ((x b - 1) * y i - y b * (x i - 1)) =
          (x b - 1) * (m i * y i) - y b * (m i * x i) + y b * m i := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hcmx, hcmy] at hsum_col
    have hpos : 0 < y b * (∑ i, m i) := mul_pos hyb hM_pos
    linarith
  obtain ⟨c, hΔ⟩ := hex_c
  let D : ℝ := (x b - 1) ^ 2 + y b ^ 2
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hyb)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let ω : ℝ := (-y b * (u b - u a) + (x b - 1) * (v b - v a)) / D
  let U : Fin n → ℝ := fun i => (u i - u a) + ω * y i
  let V : Fin n → ℝ := fun i => (v i - v a) - ω * (x i - 1)
  have hUa : U a = 0 := by dsimp [U]; rw [hya]; ring
  have hVa : V a = 0 := by dsimp [V]; rw [hxa]; ring
  have hiso_UV (i j : Fin n) :
      (x j - x i) * (U j - U i) + (y j - y i) * (V j - V i) = 0 := by
    have h0 : (x j - x i) * (u j - u i) + (y j - y i) * (v j - v i) = 0 := hiso i j
    dsimp [U, V]
    linear_combination h0
  have hUb_dot : (x b - 1) * U b + y b * V b = 0 := by
    have h := hiso_UV a b
    rw [hxa, hya, hUa, hVa] at h
    linarith
  have hUb_orth : -y b * U b + (x b - 1) * V b = 0 := by
    have hωD : ω * D = -y b * (u b - u a) + (x b - 1) * (v b - v a) :=
      div_mul_cancel₀ _ hD_ne
    have hmul0 : D * (-y b * U b + (x b - 1) * V b) = 0 := by
      dsimp only [U, V, D]
      linear_combination (-(y b ^ 2) - (x b - 1) ^ 2) * hωD
    exact (mul_eq_zero.mp hmul0).resolve_left hD_ne
  have hUb : U b = 0 := by
    have : D * U b = (x b - 1) * ((x b - 1) * U b + y b * V b) - y b * (-y b * U b + (x b - 1) * V b) := by
      dsimp [D]; ring
    rw [hUb_dot, hUb_orth] at this
    have h0 : D * U b = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hD_ne
  have hVb : V b = 0 := by
    have : D * V b = y b * ((x b - 1) * U b + y b * V b) + (x b - 1) * (-y b * U b + (x b - 1) * V b) := by
      dsimp [D]; ring
    rw [hUb_dot, hUb_orth] at this
    have h0 : D * V b = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hD_ne
  have hUc_a : (x c - 1) * U c + y c * V c = 0 := by
    have h := hiso_UV a c
    rw [hxa, hya, hUa, hVa] at h
    linarith
  have hUc_b : (x b - 1) * U c + y b * V c = 0 := by
    have h := hiso_UV b c
    rw [hUb, hVb] at h
    linarith
  have hUc : U c = 0 := by
    have : ((x b - 1) * y c - y b * (x c - 1)) * U c =
        y c * ((x b - 1) * U c + y b * V c) - y b * ((x c - 1) * U c + y c * V c) := by ring
    rw [hUc_b, hUc_a] at this
    have h0 : ((x b - 1) * y c - y b * (x c - 1)) * U c = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hΔ
  have hVc : V c = 0 := by
    have : ((x b - 1) * y c - y b * (x c - 1)) * V c =
        (x b - 1) * ((x c - 1) * U c + y c * V c) - (x c - 1) * ((x b - 1) * U c + y b * V c) := by ring
    rw [hUc_b, hUc_a] at this
    have h0 : ((x b - 1) * y c - y b * (x c - 1)) * V c = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hΔ
  have hUV_zero (i : Fin n) : U i = 0 ∧ V i = 0 := by
    have hia : (x i - 1) * U i + y i * V i = 0 := by
      have h := hiso_UV a i
      rw [hxa, hya, hUa, hVa] at h
      linarith
    have hib : (x b - 1) * U i + y b * V i = 0 := by
      have h := hiso_UV b i
      rw [hUb, hVb] at h
      linarith
    have hic : (x c - 1) * U i + y c * V i = 0 := by
      have h := hiso_UV c i
      rw [hUc, hVc] at h
      linarith
    have hUi : ((x b - 1) * y c - y b * (x c - 1)) * U i = 0 := by
      have : ((x b - 1) * y c - y b * (x c - 1)) * U i =
          y c * ((x b - 1) * U i + y b * V i) - y b * ((x c - 1) * U i + y c * V i) := by ring
      rw [hib, hic] at this; linarith
    have hVi : ((x b - 1) * y c - y b * (x c - 1)) * V i = 0 := by
      have : ((x b - 1) * y c - y b * (x c - 1)) * V i =
          (x b - 1) * ((x c - 1) * U i + y c * V i) - (x c - 1) * ((x b - 1) * U i + y b * V i) := by ring
      rw [hib, hic] at this; linarith
    exact ⟨(mul_eq_zero.mp hUi).resolve_left hΔ, (mul_eq_zero.mp hVi).resolve_left hΔ⟩
  have hu_eq (i : Fin n) : u i = u a - ω * y i := by
    have := (hUV_zero i).1; dsimp [U] at this; linarith
  have hv_eq (i : Fin n) : v i = (v a - ω) + ω * x i := by
    have := (hUV_zero i).2; dsimp [V] at this; linarith
  have hua0 : u a = 0 := by
    have hrew : ∑ i, m i * u i = ∑ i, m i * (u a - ω * y i) :=
      Finset.sum_congr rfl fun i _ => by rw [hu_eq i]
    have : ∑ i, m i * u i = u a * (∑ i, m i) - ω * (∑ i, m i * y i) := by
      rw [hrew]
      have h1 : ∀ i, m i * (u a - ω * y i) = u a * m i - ω * (m i * y i) := fun i => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsu, hcmy, mul_zero, sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hM_ne
  have hva_ω : v a - ω = 0 := by
    have hrew : ∑ i, m i * v i = ∑ i, m i * ((v a - ω) + ω * x i) :=
      Finset.sum_congr rfl fun i _ => by rw [hv_eq i]
    have : ∑ i, m i * v i = (v a - ω) * (∑ i, m i) + ω * (∑ i, m i * x i) := by
      rw [hrew]
      have h1 : ∀ i, m i * ((v a - ω) + ω * x i) = (v a - ω) * m i + ω * (m i * x i) := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsv, hcmx, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hM_ne
  have hI_pos : 0 < ∑ i, m i * (x i ^ 2 + y i ^ 2) := by
    have ha_pos : 0 < m a * (x a ^ 2 + y a ^ 2) := by rw [hxa, hya]; linarith [hm a]
    exact lt_of_lt_of_le ha_pos (Finset.single_le_sum
      (fun i _ => mul_nonneg (hm i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_univ a))
  have hω0 : ω = 0 := by
    have hrot' : ∑ i, m i * (-y i * u i + x i * v i) = 0 := hrot
    have : (∑ i, m i * (-y i * u i + x i * v i)) = ω * (∑ i, m i * (x i ^ 2 + y i ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu_eq i, hv_eq i, hua0, hva_ω]
      ring
    rw [hrot'] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hI_pos.ne'
  intro i
  refine ⟨?_, ?_⟩
  · rw [hu_eq i, hua0, hω0]; ring
  · rw [hv_eq i, hva_ω, hω0]; ring


private lemma weighted_antisymm_pair {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, j ≠ i → A j i = -A i j) (z : Fin n → ℝ) :
    2 * (∑ i : Fin n, z i * ∑ j ∈ univ.erase i, A i j) =
    - ∑ i : Fin n, ∑ j ∈ univ.erase i, (z j - z i) * A i j := by
  have h1 : (∑ i : Fin n, z i * ∑ j ∈ univ.erase i, A i j) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, z i * A i j :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [h1, two_mul]
  nth_rw 2 [sum_erase_swap (fun i j => z i * A i j)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hA i j (Finset.mem_erase.mp hj).1]
  ring

private lemma sum_erase_antisymm {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, j ≠ i → A j i = -A i j) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, A i j) = 0 := by
  have h2 : 2 * (∑ i : Fin n, ∑ j ∈ univ.erase i, A i j) = 0 := by
    rw [two_mul]
    nth_rw 2 [sum_erase_swap A]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hA i j (Finset.mem_erase.mp hj).1]
    ring
  linarith

private lemma shape_nullvector_with_coeffs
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
    ∃ (α β : ℝ) (u' v' : Fin n → ℝ),
      b = -3 * l * α ∧
      (∀ i, u i = u' i + α * x i - β * y i) ∧
      (∀ i, v i = v' i + α * y i + β * x i) ∧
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
  refine ⟨α, β, u', v', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [α]; field_simp [h3l]
  · intro i; dsimp [u']; ring
  · intro i; dsimp [v']; ring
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

private lemma const_on_Ioo_of_deriv_zero {t₁ t₂ : ℝ} {g : ℝ → ℝ}
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo t₁ t₂))
    (hg_zero : ∀ t ∈ Set.Ioo t₁ t₂, deriv g t = 0)
    {t t₀ : ℝ} (ht : t ∈ Set.Ioo t₁ t₂) (ht₀ : t₀ ∈ Set.Ioo t₁ t₂) :
    g t = g t₀ := by
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Set.Icc t t₀ ⊆ Set.Ioo t₁ t₂ := fun s hs =>
      ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt
      (hg_diff.continuousOn.mono hsub) (hg_diff.mono (Set.Ioo_subset_Icc_self.trans hsub))
    rw [hg_zero c (hsub (Set.Ioo_subset_Icc_self hc))] at hslope
    have h0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  · rfl
  · have hsub : Set.Icc t₀ t ⊆ Set.Ioo t₁ t₂ := fun s hs =>
      ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hgt
      (hg_diff.continuousOn.mono hsub) (hg_diff.mono (Set.Ioo_subset_Icc_self.trans hsub))
    rw [hg_zero c (hsub (Set.Ioo_subset_Icc_self hc))] at hslope
    have h0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
    linarith

private lemma deriv_eq_of_eqOn_Ioo {t₁ t₂ t g' : ℝ} {f g : ℝ → ℝ}
    (ht : t ∈ Set.Ioo t₁ t₂)
    (hfg : ∀ s ∈ Set.Ioo t₁ t₂, f s = g s)
    (hg : HasDerivAt g g' t) :
    HasDerivAt f g' t ∧ deriv f t = g' := by
  have hev : f =ᶠ[𝓝 t] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo t₁ t₂, isOpen_Ioo.mem_nhds ht, fun s hs => hfg s hs⟩
  have hhd : HasDerivAt f g' t := hg.congr_of_eventuallyEq hev
  exact ⟨hhd, hhd.deriv⟩

private lemma cubic_edge_identity (r dx dy du dv a b : ℝ)
    (hrd : r ^ 2 * (dx ^ 2 + dy ^ 2) = 1) :
    let dx1 := du + a * dx - b * dy
    let dy1 := dv + a * dy + b * dx
    let dot1 := dx * dx1 + dy * dy1
    let dp1_sq := dx1 ^ 2 + dy1 ^ 2
    let dot_w := dx * du + dy * dv
    let dw_sq := du ^ 2 + dv ^ 2
    let Vx := (15 * r ^ 7 * dot1 ^ 2 - 3 * r ^ 5 * dp1_sq) * dx - 6 * r ^ 5 * dot1 * dx1
    let Vy := (15 * r ^ 7 * dot1 ^ 2 - 3 * r ^ 5 * dp1_sq) * dy - 6 * r ^ 5 * dot1 * dy1
    let Hw_x := r ^ 3 * (du - 3 * r ^ 2 * dot_w * dx)
    let Hw_y := r ^ 3 * (dv - 3 * r ^ 2 * dot_w * dy)
    let Fx := r ^ 3 * dx
    let Fy := r ^ 3 * dy
    (-(du * Vx + dv * Vy) / 2) =
      (3 / 2 : ℝ) * r ^ 5 * dot_w * (3 * dw_sq - 5 * r ^ 2 * dot_w ^ 2) -
      6 * a * (-(du * Hw_x + dv * Hw_y) / 2) -
      4 * b * (-(-dv * Hw_x + du * Hw_y) / 2) +
      (6 * a ^ 2 - 3 * b ^ 2) * (-(du * Fx + dv * Fy) / 2) +
      (6 * a * b) * (-(-dv * Fx + du * Fy) / 2) := by
  have h0 : r ^ 2 * (dx ^ 2 + dy ^ 2) - 1 = 0 := sub_eq_zero.mpr hrd
  dsimp only
  linear_combination
    (-(3 / 2 : ℝ) * r ^ 3 *
      (5 * a ^ 2 * du * dx ^ 3 * r ^ 2 + 5 * a ^ 2 * du * dx * dy ^ 2 * r ^ 2 +
       2 * a ^ 2 * du * dx + 5 * a ^ 2 * dv * dx ^ 2 * dy * r ^ 2 +
       5 * a ^ 2 * dv * dy ^ 3 * r ^ 2 + 2 * a ^ 2 * dv * dy +
       2 * a * b * du * dy - 2 * a * b * dv * dx +
       10 * a * du ^ 2 * dx ^ 2 * r ^ 2 - 2 * a * du ^ 2 +
       20 * a * du * dv * dx * dy * r ^ 2 + 10 * a * dv ^ 2 * dy ^ 2 * r ^ 2 -
       2 * a * dv ^ 2 - b ^ 2 * du * dx - b ^ 2 * dv * dy)) * h0

private lemma pair_antisymm_eval {n : ℕ} (m z1 z2 : Fin n → ℝ) (K1 K2 : Fin n → Fin n → ℝ)
    (hK1 : ∀ i j, j ≠ i → m j * m i * K1 j i = -(m i * m j * K1 i j))
    (hK2 : ∀ i j, j ≠ i → m j * m i * K2 j i = -(m i * m j * K2 i j)) :
    (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((z1 j - z1 i) * K1 i j + (z2 j - z2 i) * K2 i j) / 2)) =
    (∑ i, z1 i * ∑ j ∈ univ.erase i, m i * m j * K1 i j) +
    (∑ i, z2 i * ∑ j ∈ univ.erase i, m i * m j * K2 i j) := by
  have q1 := weighted_antisymm_pair (fun i j => m i * m j * K1 i j) hK1 z1
  have q2 := weighted_antisymm_pair (fun i j => m i * m j * K2 i j) hK2 z2
  have hcomb :
      (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((z1 j - z1 i) * K1 i j + (z2 j - z2 i) * K2 i j) / 2)) =
      -(1 / 2 : ℝ) * ((∑ i, ∑ j ∈ univ.erase i, (z1 j - z1 i) * (m i * m j * K1 i j)) +
                      (∑ i, ∑ j ∈ univ.erase i, (z2 j - z2 i) * (m i * m j * K2 i j))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith [q1, q2, hcomb]

private lemma cubic_fold_algebra {n : ℕ}
    (m xt yt x1 y1 x2 y2 u v : Fin n → ℝ)
    (rt : Fin n → Fin n → ℝ)
    (lt l1 l2 α β : ℝ)
    (hrt_sym : ∀ i j, rt j i = rt i j)
    (hrd_sq : ∀ i j, i ≠ j → rt i j ^ 2 * ((xt j - xt i) ^ 2 + (yt j - yt i) ^ 2) = 1)
    (hb_eq : l1 = -3 * lt * α)
    (hx1_d : ∀ i, x1 i = u i + α * xt i - β * yt i)
    (hy1_d : ∀ i, y1 i = v i + α * yt i + β * xt i)
    (hdil : ∑ i, m i * (xt i * u i + yt i * v i) = 0)
    (hrot : ∑ i, m i * (-yt i * u i + xt i * v i) = 0)
    (heqx : ∀ i, ∑ j ∈ univ.erase i, m j * rt i j ^ 3 * (xt j - xt i) = lt * xt i)
    (heqy : ∀ i, ∑ j ∈ univ.erase i, m j * rt i j ^ 3 * (yt j - yt i) = lt * yt i)
    (hlx : ∀ i, ∑ j ∈ univ.erase i, m j * rt i j ^ 3 *
      ((u j - u i) - 3 * rt i j ^ 2 *
        ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) * (xt j - xt i)) = lt * u i)
    (hly : ∀ i, ∑ j ∈ univ.erase i, m j * rt i j ^ 3 *
      ((v j - v i) - 3 * rt i j ^ 2 *
        ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) * (yt j - yt i)) = lt * v i)
    (hfx2 : ∀ i, ∑ j ∈ univ.erase i, m j *
      (((15 * rt i j ^ 7 * ((xt j - xt i) * (x1 j - x1 i) + (yt j - yt i) * (y1 j - y1 i)) ^ 2 -
         3 * rt i j ^ 5 * ((x1 j - x1 i) ^ 2 + (y1 j - y1 i) ^ 2)) * (xt j - xt i) -
        6 * rt i j ^ 5 * ((xt j - xt i) * (x1 j - x1 i) + (yt j - yt i) * (y1 j - y1 i)) * (x1 j - x1 i)) +
       (rt i j ^ 3 * ((x2 j - x2 i) - 3 * rt i j ^ 2 *
         ((xt j - xt i) * (x2 j - x2 i) + (yt j - yt i) * (y2 j - y2 i)) * (xt j - xt i)))) =
      l2 * xt i + 2 * l1 * x1 i + lt * x2 i)
    (hfy2 : ∀ i, ∑ j ∈ univ.erase i, m j *
      (((15 * rt i j ^ 7 * ((xt j - xt i) * (x1 j - x1 i) + (yt j - yt i) * (y1 j - y1 i)) ^ 2 -
         3 * rt i j ^ 5 * ((x1 j - x1 i) ^ 2 + (y1 j - y1 i) ^ 2)) * (yt j - yt i) -
        6 * rt i j ^ 5 * ((xt j - xt i) * (x1 j - x1 i) + (yt j - yt i) * (y1 j - y1 i)) * (y1 j - y1 i)) +
       (rt i j ^ 3 * ((y2 j - y2 i) - 3 * rt i j ^ 2 *
         ((xt j - xt i) * (x2 j - x2 i) + (yt j - yt i) * (y2 j - y2 i)) * (yt j - yt i)))) =
      l2 * yt i + 2 * l1 * y1 i + lt * y2 i) :
    ∑ i, ∑ j ∈ univ.erase i, m i * m j * rt i j ^ 5 *
      ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) *
      (3 * ((u j - u i) ^ 2 + (v j - v i) ^ 2) -
        5 * rt i j ^ 2 * ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) ^ 2) = 0 := by
  let Vx (i j : Fin n) : ℝ :=
    (15 * rt i j ^ 7 * ((xt j - xt i) * (x1 j - x1 i) + (yt j - yt i) * (y1 j - y1 i)) ^ 2 -
     3 * rt i j ^ 5 * ((x1 j - x1 i) ^ 2 + (y1 j - y1 i) ^ 2)) * (xt j - xt i) -
    6 * rt i j ^ 5 * ((xt j - xt i) * (x1 j - x1 i) + (yt j - yt i) * (y1 j - y1 i)) * (x1 j - x1 i)
  let Vy (i j : Fin n) : ℝ :=
    (15 * rt i j ^ 7 * ((xt j - xt i) * (x1 j - x1 i) + (yt j - yt i) * (y1 j - y1 i)) ^ 2 -
     3 * rt i j ^ 5 * ((x1 j - x1 i) ^ 2 + (y1 j - y1 i) ^ 2)) * (yt j - yt i) -
    6 * rt i j ^ 5 * ((xt j - xt i) * (x1 j - x1 i) + (yt j - yt i) * (y1 j - y1 i)) * (y1 j - y1 i)
  let Hx2 (i j : Fin n) : ℝ :=
    rt i j ^ 3 * ((x2 j - x2 i) - 3 * rt i j ^ 2 *
      ((xt j - xt i) * (x2 j - x2 i) + (yt j - yt i) * (y2 j - y2 i)) * (xt j - xt i))
  let Hy2 (i j : Fin n) : ℝ :=
    rt i j ^ 3 * ((y2 j - y2 i) - 3 * rt i j ^ 2 *
      ((xt j - xt i) * (x2 j - x2 i) + (yt j - yt i) * (y2 j - y2 i)) * (yt j - yt i))
  let Hwx (i j : Fin n) : ℝ :=
    rt i j ^ 3 * ((u j - u i) - 3 * rt i j ^ 2 *
      ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) * (xt j - xt i))
  let Hwy (i j : Fin n) : ℝ :=
    rt i j ^ 3 * ((v j - v i) - 3 * rt i j ^ 2 *
      ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) * (yt j - yt i))
  let Fx (i j : Fin n) : ℝ := rt i j ^ 3 * (xt j - xt i)
  let Fy (i j : Fin n) : ℝ := rt i j ^ 3 * (yt j - yt i)
  have hVx_a : ∀ i j, j ≠ i → m j * m i * Vx j i = -(m i * m j * Vx i j) := by
    intro i j _; dsimp only [Vx]; rw [hrt_sym j i]; ring
  have hVy_a : ∀ i j, j ≠ i → m j * m i * Vy j i = -(m i * m j * Vy i j) := by
    intro i j _; dsimp only [Vy]; rw [hrt_sym j i]; ring
  have hHx2_a : ∀ i j, j ≠ i → m j * m i * Hx2 j i = -(m i * m j * Hx2 i j) := by
    intro i j _; dsimp only [Hx2]; rw [hrt_sym j i]; ring
  have hHy2_a : ∀ i j, j ≠ i → m j * m i * Hy2 j i = -(m i * m j * Hy2 i j) := by
    intro i j _; dsimp only [Hy2]; rw [hrt_sym j i]; ring
  have hHwx_a : ∀ i j, j ≠ i → m j * m i * Hwx j i = -(m i * m j * Hwx i j) := by
    intro i j _; dsimp only [Hwx]; rw [hrt_sym j i]; ring
  have hHwy_a : ∀ i j, j ≠ i → m j * m i * Hwy j i = -(m i * m j * Hwy i j) := by
    intro i j _; dsimp only [Hwy]; rw [hrt_sym j i]; ring
  have hFx_a : ∀ i j, j ≠ i → m j * m i * Fx j i = -(m i * m j * Fx i j) := by
    intro i j _; dsimp only [Fx]; rw [hrt_sym j i]; ring
  have hFy_a : ∀ i j, j ≠ i → m j * m i * Fy j i = -(m i * m j * Fy i j) := by
    intro i j _; dsimp only [Fy]; rw [hrt_sym j i]; ring
  have row_sum (z : Fin n → ℝ) (K : Fin n → Fin n → ℝ) (g : Fin n → ℝ)
      (hK : ∀ i, ∑ j ∈ univ.erase i, m j * K i j = g i) :
      (∑ i, z i * ∑ j ∈ univ.erase i, m i * m j * K i j) = ∑ i, m i * z i * g i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hK i, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hHwx_eq : ∀ i, ∑ j ∈ univ.erase i, m j * Hwx i j = lt * u i := fun i => by
    simpa only [Hwx, mul_assoc] using hlx i
  have hHwy_eq : ∀ i, ∑ j ∈ univ.erase i, m j * Hwy i j = lt * v i := fun i => by
    simpa only [Hwy, mul_assoc] using hly i
  have hFx_eq : ∀ i, ∑ j ∈ univ.erase i, m j * Fx i j = lt * xt i := fun i => by
    have := heqx i
    simpa only [Fx, mul_assoc] using this
  have hFy_eq : ∀ i, ∑ j ∈ univ.erase i, m j * Fy i j = lt * yt i := fun i => by
    have := heqy i
    simpa only [Fy, mul_assoc] using this
  have hH_symm :
      (∑ i, u i * ∑ j ∈ univ.erase i, m i * m j * Hx2 i j) +
      (∑ i, v i * ∑ j ∈ univ.erase i, m i * m j * Hy2 i j) =
      lt * ∑ i, m i * (u i * x2 i + v i * y2 i) := by
    rw [← pair_antisymm_eval m u v Hx2 Hy2 hHx2_a hHy2_a]
    have hswap :
        (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((u j - u i) * Hx2 i j + (v j - v i) * Hy2 i j) / 2)) =
        (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((x2 j - x2 i) * Hwx i j + (y2 j - y2 i) * Hwy i j) / 2)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Hx2, Hy2, Hwx, Hwy]; ring
    rw [hswap, pair_antisymm_eval m x2 y2 Hwx Hwy hHwx_a hHwy_a,
      row_sum x2 Hwx _ hHwx_eq, row_sum y2 Hwy _ hHwy_eq,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hV_val :
      (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((u j - u i) * Vx i j + (v j - v i) * Vy i j) / 2)) =
      -6 * α * lt * ∑ i, m i * (u i ^ 2 + v i ^ 2) := by
    rw [pair_antisymm_eval m u v Vx Vy hVx_a hVy_a]
    have htot :
        ((∑ i, u i * ∑ j ∈ univ.erase i, m i * m j * Vx i j) +
         (∑ i, v i * ∑ j ∈ univ.erase i, m i * m j * Vy i j)) +
        ((∑ i, u i * ∑ j ∈ univ.erase i, m i * m j * Hx2 i j) +
         (∑ i, v i * ∑ j ∈ univ.erase i, m i * m j * Hy2 i j)) =
        (∑ i, m i * u i * (l2 * xt i + 2 * l1 * x1 i + lt * x2 i)) +
        (∑ i, m i * v i * (l2 * yt i + 2 * l1 * y1 i + lt * y2 i)) := by
      have hx_eq := row_sum u (fun i j => Vx i j + Hx2 i j) _ hfx2
      have hy_eq := row_sum v (fun i j => Vy i j + Hy2 i j) _ hfy2
      have hx_sp : (∑ i, u i * ∑ j ∈ univ.erase i, m i * m j * (Vx i j + Hx2 i j)) =
          (∑ i, u i * ∑ j ∈ univ.erase i, m i * m j * Vx i j) +
          (∑ i, u i * ∑ j ∈ univ.erase i, m i * m j * Hx2 i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      have hy_sp : (∑ i, v i * ∑ j ∈ univ.erase i, m i * m j * (Vy i j + Hy2 i j)) =
          (∑ i, v i * ∑ j ∈ univ.erase i, m i * m j * Vy i j) +
          (∑ i, v i * ∑ j ∈ univ.erase i, m i * m j * Hy2 i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      linarith [hx_eq, hy_eq, hx_sp, hy_sp]
    have hR :
        (∑ i, m i * u i * (l2 * xt i + 2 * l1 * x1 i + lt * x2 i)) +
        (∑ i, m i * v i * (l2 * yt i + 2 * l1 * y1 i + lt * y2 i)) =
        l2 * (∑ i, m i * (xt i * u i + yt i * v i)) +
        2 * l1 * ((∑ i, m i * (u i ^ 2 + v i ^ 2)) +
          α * (∑ i, m i * (xt i * u i + yt i * v i)) +
          β * (∑ i, m i * (-yt i * u i + xt i * v i))) +
        lt * (∑ i, m i * (u i * x2 i + v i * y2 i)) := by
      have hpt : ∀ i,
          m i * u i * (l2 * xt i + 2 * l1 * x1 i + lt * x2 i) +
          m i * v i * (l2 * yt i + 2 * l1 * y1 i + lt * y2 i) =
          l2 * (m i * (xt i * u i + yt i * v i)) +
          2 * l1 * (m i * (u i ^ 2 + v i ^ 2) +
            α * (m i * (xt i * u i + yt i * v i)) +
            β * (m i * (-yt i * u i + xt i * v i))) +
          lt * (m i * (u i * x2 i + v i * y2 i)) := by
        intro i; rw [hx1_d i, hy1_d i]; ring
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun i _ => hpt i]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hH_symm, hR, hdil, hrot, hb_eq] at htot
    linarith
  have hP_ww :
      (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((u j - u i) * Hwx i j + (v j - v i) * Hwy i j) / 2)) =
      lt * ∑ i, m i * (u i ^ 2 + v i ^ 2) := by
    rw [pair_antisymm_eval m u v Hwx Hwy hHwx_a hHwy_a,
      row_sum u Hwx _ hHwx_eq, row_sum v Hwy _ hHwy_eq,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hP_Jww :
      (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((-v j - -v i) * Hwx i j + (u j - u i) * Hwy i j) / 2)) = 0 := by
    rw [pair_antisymm_eval m (fun i => -v i) u Hwx Hwy hHwx_a hHwy_a,
      row_sum (fun i => -v i) Hwx _ hHwx_eq, row_sum u Hwy _ hHwy_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => by ring
  have hP_wF :
      (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((u j - u i) * Fx i j + (v j - v i) * Fy i j) / 2)) = 0 := by
    rw [pair_antisymm_eval m u v Fx Fy hFx_a hFy_a,
      row_sum u Fx _ hFx_eq, row_sum v Fy _ hFy_eq]
    have : (∑ i, m i * u i * (lt * xt i)) + (∑ i, m i * v i * (lt * yt i)) =
        lt * ∑ i, m i * (xt i * u i + yt i * v i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hdil, mul_zero]
  have hP_JwF :
      (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((-v j - -v i) * Fx i j + (u j - u i) * Fy i j) / 2)) = 0 := by
    rw [pair_antisymm_eval m (fun i => -v i) u Fx Fy hFx_a hFy_a,
      row_sum (fun i => -v i) Fx _ hFx_eq, row_sum u Fy _ hFy_eq]
    have : (∑ i, m i * (-v i) * (lt * xt i)) + (∑ i, m i * u i * (lt * yt i)) =
        -lt * ∑ i, m i * (-yt i * u i + xt i * v i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hrot, mul_zero]
  let B2_sum := ∑ i, ∑ j ∈ univ.erase i, m i * m j * rt i j ^ 5 *
    ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) *
    (3 * ((u j - u i) ^ 2 + (v j - v i) ^ 2) -
      5 * rt i j ^ 2 * ((xt j - xt i) * (u j - u i) + (yt j - yt i) * (v j - v i)) ^ 2)
  change B2_sum = 0
  have hedge :
      (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((u j - u i) * Vx i j + (v j - v i) * Vy i j) / 2)) =
      (3 / 2 : ℝ) * B2_sum -
      6 * α * (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((u j - u i) * Hwx i j + (v j - v i) * Hwy i j) / 2)) -
      4 * β * (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((-v j - -v i) * Hwx i j + (u j - u i) * Hwy i j) / 2)) +
      (6 * α ^ 2 - 3 * β ^ 2) * (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((u j - u i) * Fx i j + (v j - v i) * Fy i j) / 2)) +
      (6 * α * β) * (∑ i, ∑ j ∈ univ.erase i, m i * m j * (-((-v j - -v i) * Fx i j + (u j - u i) * Fy i j) / 2)) := by
    dsimp only [B2_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hcub := cubic_edge_identity (rt i j) (xt j - xt i) (yt j - yt i)
      (u j - u i) (v j - v i) α β (hrd_sq i j hij)
    have hdx1 : x1 j - x1 i = (u j - u i) + α * (xt j - xt i) - β * (yt j - yt i) := by
      rw [hx1_d j, hx1_d i]; ring
    have hdy1 : y1 j - y1 i = (v j - v i) + α * (yt j - yt i) + β * (xt j - xt i) := by
      rw [hy1_d j, hy1_d i]; ring
    dsimp only [Vx, Vy, Hwx, Hwy, Fx, Fy]
    rw [hdx1, hdy1]
    have hneg_v : -v j - -v i = -(v j - v i) := by ring
    rw [hneg_v]
    linear_combination (m i * m j) * hcub
  rw [hV_val, hP_ww, hP_Jww, hP_wF, hP_JwF] at hedge
  linarith [hedge]

theorem prove_h2 : OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  unfold OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2
  dsimp only
  intro n m hm hn a t₁ t₂ x y d r l ht12 hxy_an hdr_an hl_an hparam hcurve
  have hx_an : ∀ i, AnalyticOnNhd ℝ (x i) (Set.Ioo t₁ t₂) := fun i => (hxy_an i).1
  have hy_an : ∀ i, AnalyticOnNhd ℝ (y i) (Set.Ioo t₁ t₂) := fun i => (hxy_an i).2
  have hd_an : ∀ i j, AnalyticOnNhd ℝ (d i j) (Set.Ioo t₁ t₂) := fun i j => (hdr_an i j).1
  have hr_an : ∀ i j, AnalyticOnNhd ℝ (r i j) (Set.Ioo t₁ t₂) := fun i j => (hdr_an i j).2
  let p : ℝ → Fin n → ℂ := fun t i => ⟨x i t, y i t⟩
  have hne_univ : (univ : Finset (Fin n)).Nonempty := ⟨a, mem_univ a⟩
  have hM_pos : 0 < ∑ k, m k := Finset.sum_pos (fun k _ => hm k) hne_univ
  have hM_ne : (∑ k, m k) ≠ 0 := hM_pos.ne'
  -- Pointwise geometric and central-configuration properties on Ioo t₁ t₂
  have hd_eq_norm : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i j : Fin n, d i j t = ‖p t j - p t i‖ := by
    intro t ht i j
    obtain ⟨hd_pos, hd_diag, hd_sq, _⟩ := hcurve t ht
    by_cases hij : i = j
    · subst hij; simp [hd_diag i]
    · have hpos : 0 < d i j t := hd_pos i j hij
      have hsq : d i j t ^ 2 = ‖p t j - p t i‖ ^ 2 := by
        rw [hd_sq i j, norm_sq_eq_coords]
        simp [p]
      nlinarith [norm_nonneg (p t j - p t i)]
  have hr_eq_inv : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i j : Fin n, i ≠ j → r i j t = (‖p t j - p t i‖)⁻¹ := by
    intro t ht i j hij
    obtain ⟨_, _, _, hr_inv, _⟩ := hcurve t ht
    have hmul := hr_inv i j hij
    rw [hd_eq_norm t ht i j] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hd_symm : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i j : Fin n, d j i t = d i j t := by
    intro t ht i j
    rw [hd_eq_norm t ht j i, hd_eq_norm t ht i j, norm_sub_rev]
  have hr_symm : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i j : Fin n, r j i t = r i j t := by
    intro t ht i j
    obtain ⟨_, _, _, _, hr_diag, _⟩ := hcurve t ht
    by_cases hij : i = j
    · subst hij; rfl
    · rw [hr_eq_inv t ht j i (Ne.symm hij), hr_eq_inv t ht i j hij, norm_sub_rev]
  have hp_cm : ∀ t ∈ Set.Ioo t₁ t₂, centreOfMass m (p t) = 0 := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, hcmx, hcmy, _⟩ := hcurve t ht
    unfold centreOfMass
    have hsum : ∑ k, m k • p t k = 0 := by
      apply Complex.ext
      · simpa [p, Complex.re_sum, Complex.real_smul] using hcmx
      · simpa [p, Complex.im_sum, Complex.real_smul] using hcmy
    rw [hsum, smul_zero]
  have hp_force : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i : Fin n,
      ∑ j ∈ univ.erase i, (m j / ‖p t j - p t i‖ ^ 3) • (p t j - p t i) = l t • p t i := by
    intro t ht i
    obtain ⟨_, _, _, _, _, _, heqx, heqy, _⟩ := hcurve t ht
    apply Complex.ext
    · simp only [p, Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
      rw [← heqx i]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [hr_eq_inv t ht i j hij, inv_pow, div_eq_mul_inv]
    · simp only [p, Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
      rw [← heqy i]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [hr_eq_inv t ht i j hij, inv_pow, div_eq_mul_inv]
  have hp_cc : ∀ t ∈ Set.Ioo t₁ t₂, IsCentralConfiguration m (p t) := by
    intro t ht
    obtain ⟨hd_pos, _⟩ := hcurve t ht
    have hinj : Function.Injective (p t) := by
      intro i j hij_eq
      by_contra hne
      have h0 : d i j t = 0 := by rw [hd_eq_norm t ht i j, hij_eq, sub_self, norm_zero]
      linarith [hd_pos i j hne]
    exact ⟨hinj, l t, fun i => by rw [hp_cm t ht, sub_zero]; exact hp_force t ht i⟩
  -- Injectivity of p on Ioo t₁ t₂
  have hp_injOn : Set.InjOn p (Set.Ioo t₁ t₂) := by
    intro s hs u hu hpsu
    have hx_eq : ∀ i, x i s = x i u := fun i => congrArg Complex.re (congrFun hpsu i)
    have hy_eq : ∀ i, y i s = y i u := fun i => congrArg Complex.im (congrFun hpsu i)
    have hd_eq : ∀ i j, d i j s = d i j u := fun i j => by
      rw [hd_eq_norm s hs i j, hd_eq_norm u hu i j, hpsu]
    have hr_eq : ∀ i j, r i j s = r i j u := fun i j => by
      obtain ⟨_, _, _, _, hrd_s, _⟩ := hcurve s hs
      obtain ⟨_, _, _, _, hrd_u, _⟩ := hcurve u hu
      by_cases hij : i = j
      · subst hij; rw [hrd_s i, hrd_u i]
      · rw [hr_eq_inv s hs i j hij, hr_eq_inv u hu i j hij, hpsu]
    have hl_eq : l s = l u := by
      obtain ⟨_, _, _, _, _, _, heqx_s, _, _, _, hxa_s, _⟩ := hcurve s hs
      obtain ⟨_, _, _, _, _, _, heqx_u, _, _, _, hxa_u, _⟩ := hcurve u hu
      have hs1 := heqx_s a; rw [hxa_s, mul_one] at hs1
      have hu1 := heqx_u a; rw [hxa_u, mul_one] at hu1
      rw [← hs1, ← hu1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hr_eq a j, hx_eq j]
    rcases hparam with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij⟩ | ⟨i, j, hij⟩ | hl_id
    · rw [← hi s hs, ← hi u hu, hx_eq i]
    · rw [← hi s hs, ← hi u hu, hy_eq i]
    · rw [← hij s hs, ← hij u hu, hd_eq i j]
    · rw [← hij s hs, ← hij u hu, hr_eq i j]
    · rw [← hl_id s hs, ← hl_id u hu, hl_eq]
  -- First-order derivative identities across all s ∈ Ioo t₁ t₂
  let dot1 : ℝ → Fin n → Fin n → ℝ := fun s i j =>
    (x j s - x i s) * (deriv (x j) s - deriv (x i) s) +
    (y j s - y i s) * (deriv (y j) s - deriv (y i) s)
  let w_fn : Fin n → Fin n → ℝ → ℝ := fun i j s => r i j s ^ 3
  have hhd_x : ∀ i, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (x i) (deriv (x i) s) s :=
    fun i s hs => (hx_an i s hs).differentiableAt.hasDerivAt
  have hhd_y : ∀ i, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (y i) (deriv (y i) s) s :=
    fun i s hs => (hy_an i s hs).differentiableAt.hasDerivAt
  have hhd_x1 : ∀ i, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (deriv (x i)) (deriv (deriv (x i)) s) s :=
    fun i s hs => ((hx_an i).deriv s hs).differentiableAt.hasDerivAt
  have hhd_y1 : ∀ i, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (deriv (y i)) (deriv (deriv (y i)) s) s :=
    fun i s hs => ((hy_an i).deriv s hs).differentiableAt.hasDerivAt
  have hhd_d : ∀ i j, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (d i j) (deriv (d i j) s) s :=
    fun i j s hs => (hd_an i j s hs).differentiableAt.hasDerivAt
  have hhd_r : ∀ i j, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (r i j) (deriv (r i j) s) s :=
    fun i j s hs => (hr_an i j s hs).differentiableAt.hasDerivAt
  have hhd_l : ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt l (deriv l s) s :=
    fun s hs => (hl_an s hs).differentiableAt.hasDerivAt
  have hhd_l1 : ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (deriv l) (deriv (deriv l) s) s :=
    fun s hs => (hl_an.deriv s hs).differentiableAt.hasDerivAt
  have hdd1_eq : ∀ s ∈ Set.Ioo t₁ t₂, ∀ i j : Fin n,
      d i j s * deriv (d i j) s = dot1 s i j := by
    intro s hs i j
    have hL : HasDerivAt (fun τ => d i j τ ^ 2) (2 * d i j s ^ (2 - 1) * deriv (d i j) s) s :=
      (hhd_d i j s hs).pow 2
    have hR : HasDerivAt (fun τ => (x j τ - x i τ) ^ 2 + (y j τ - y i τ) ^ 2)
        (2 * (x j s - x i s) ^ (2 - 1) * (deriv (x j) s - deriv (x i) s) +
         2 * (y j s - y i s) ^ (2 - 1) * (deriv (y j) s - deriv (y i) s)) s :=
      (((hhd_x j s hs).sub (hhd_x i s hs)).pow 2).add (((hhd_y j s hs).sub (hhd_y i s hs)).pow 2)
    have hL' := (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.1 i j) hR).1
    have hu := hL.unique hL'
    have hdiff : d i j s * deriv (d i j) s - dot1 s i j =
        (2 * d i j s ^ (2 - 1) * deriv (d i j) s -
          (2 * (x j s - x i s) ^ (2 - 1) * (deriv (x j) s - deriv (x i) s) +
           2 * (y j s - y i s) ^ (2 - 1) * (deriv (y j) s - deriv (y i) s))) / 2 := by
      dsimp [dot1]; ring
    rw [hu, sub_self, zero_div] at hdiff
    exact sub_eq_zero.mp hdiff
  have hr1_eq : ∀ s ∈ Set.Ioo t₁ t₂, ∀ i j : Fin n, i ≠ j →
      deriv (r i j) s = -(r i j s ^ 3) * dot1 s i j := by
    intro s hs i j hij
    have hL : HasDerivAt (fun τ => r i j τ * d i j τ)
        (deriv (r i j) s * d i j s + r i j s * deriv (d i j) s) s :=
      (hhd_r i j s hs).mul (hhd_d i j s hs)
    have hR : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
    have hL' := (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.2.1 i j hij) hR).1
    have hu := hL.unique hL'
    have hrd := (hcurve s hs).2.2.2.1 i j hij
    have hdd := hdd1_eq s hs i j
    have h1 : deriv (r i j) s * (r i j s * d i j s) ^ 2 = -(r i j s ^ 3) * dot1 s i j := by
      linear_combination (r i j s ^ 2 * d i j s) * hu - (r i j s ^ 3) * hdd
    rw [hrd, one_pow, mul_one] at h1
    exact h1
  have hw1_hd : ∀ s ∈ Set.Ioo t₁ t₂, ∀ i j : Fin n, i ≠ j →
      HasDerivAt (w_fn i j) (-3 * r i j s ^ 5 * dot1 s i j) s := by
    intro s hs i j hij
    have h1 : HasDerivAt (w_fn i j) (3 * r i j s ^ (3 - 1) * deriv (r i j) s) s :=
      (hhd_r i j s hs).pow 3
    have heq_d : 3 * r i j s ^ (3 - 1) * deriv (r i j) s = -3 * r i j s ^ 5 * dot1 s i j := by
      rw [hr1_eq s hs i j hij]; ring
    exact heq_d ▸ h1
  have hw1_eq : ∀ s ∈ Set.Ioo t₁ t₂, ∀ i j : Fin n, i ≠ j →
      deriv (w_fn i j) s = -3 * r i j s ^ 5 * dot1 s i j :=
    fun s hs i j hij => (hw1_hd s hs i j hij).deriv
  have hfx1_all : ∀ s ∈ Set.Ioo t₁ t₂, ∀ i : Fin n,
      ∑ j ∈ univ.erase i, m j *
        (deriv (w_fn i j) s * (x j s - x i s) + w_fn i j s * (deriv (x j) s - deriv (x i) s)) =
      deriv l s * x i s + l s * deriv (x i) s := by
    intro s hs i
    have hL : HasDerivAt (fun τ => ∑ j ∈ univ.erase i, m j * w_fn i j τ * (x j τ - x i τ))
        (∑ j ∈ univ.erase i, m j *
          (deriv (w_fn i j) s * (x j s - x i s) + w_fn i j s * (deriv (x j) s - deriv (x i) s))) s := by
      have hsum := HasDerivAt.sum (u := univ.erase i)
        (A := fun j τ => m j * (w_fn i j τ * (x j τ - x i τ)))
        fun j hj => by
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hw : HasDerivAt (w_fn i j) (deriv (w_fn i j) s) s := by
            rw [hw1_eq s hs i j hij]; exact hw1_hd s hs i j hij
          have hdx : HasDerivAt (fun τ => x j τ - x i τ) (deriv (x j) s - deriv (x i) s) s :=
            (hhd_x j s hs).sub (hhd_x i s hs)
          exact (hw.mul hdx).const_mul (m j)
      have hfn :
          (∑ j ∈ univ.erase i, fun τ => m j * (w_fn i j τ * (x j τ - x i τ))) =
          (fun τ => ∑ j ∈ univ.erase i, m j * w_fn i j τ * (x j τ - x i τ)) := by
        funext τ
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfn] at hsum
      exact hsum
    have hR : HasDerivAt (fun τ => l τ * x i τ) (deriv l s * x i s + l s * deriv (x i) s) s :=
      (hhd_l s hs).mul (hhd_x i s hs)
    have hL' := (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.2.2.2.2.1 i) hR).1
    exact hL.unique hL'
  have hfy1_all : ∀ s ∈ Set.Ioo t₁ t₂, ∀ i : Fin n,
      ∑ j ∈ univ.erase i, m j *
        (deriv (w_fn i j) s * (y j s - y i s) + w_fn i j s * (deriv (y j) s - deriv (y i) s)) =
      deriv l s * y i s + l s * deriv (y i) s := by
    intro s hs i
    have hL : HasDerivAt (fun τ => ∑ j ∈ univ.erase i, m j * w_fn i j τ * (y j τ - y i τ))
        (∑ j ∈ univ.erase i, m j *
          (deriv (w_fn i j) s * (y j s - y i s) + w_fn i j s * (deriv (y j) s - deriv (y i) s))) s := by
      have hsum := HasDerivAt.sum (u := univ.erase i)
        (A := fun j τ => m j * (w_fn i j τ * (y j τ - y i τ)))
        fun j hj => by
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hw : HasDerivAt (w_fn i j) (deriv (w_fn i j) s) s := by
            rw [hw1_eq s hs i j hij]; exact hw1_hd s hs i j hij
          have hdy : HasDerivAt (fun τ => y j τ - y i τ) (deriv (y j) s - deriv (y i) s) s :=
            (hhd_y j s hs).sub (hhd_y i s hs)
          exact (hw.mul hdy).const_mul (m j)
      have hfn :
          (∑ j ∈ univ.erase i, fun τ => m j * (w_fn i j τ * (y j τ - y i τ))) =
          (fun τ => ∑ j ∈ univ.erase i, m j * w_fn i j τ * (y j τ - y i τ)) := by
        funext τ
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfn] at hsum
      exact hsum
    have hR : HasDerivAt (fun τ => l τ * y i τ) (deriv l s * y i s + l s * deriv (y i) s) s :=
      (hhd_l s hs).mul (hhd_y i s hs)
    have hL' := (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.2.2.2.2.2.1 i) hR).1
    exact hL.unique hL'
  have hxa1_zero : ∀ s ∈ Set.Ioo t₁ t₂, deriv (x a) s = 0 := fun s hs =>
    (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.2.2.2.2.2.2.2.2.1)
      (hasDerivAt_const s 1)).2
  have hya1_zero : ∀ s ∈ Set.Ioo t₁ t₂, deriv (y a) s = 0 := fun s hs =>
    (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.2.2.2.2.2.2.2.2.2.1)
      (hasDerivAt_const s 0)).2
  have hsum_x1_zero : ∀ s ∈ Set.Ioo t₁ t₂, ∑ i, m i * deriv (x i) s = 0 := by
    intro s hs
    have hL : HasDerivAt (fun τ => ∑ i, m i * x i τ) (∑ i, m i * deriv (x i) s) s := by
      have hsum := HasDerivAt.sum (u := univ) (A := fun i τ => m i * x i τ)
        fun i _ => (hhd_x i s hs).const_mul (m i)
      have hfn : (∑ i : Fin n, fun τ => m i * x i τ) = (fun τ => ∑ i : Fin n, m i * x i τ) := by
        funext τ; exact Finset.sum_apply τ univ _
      rwa [hfn] at hsum
    have hL' := (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.2.2.2.2.2.2.1)
      (hasDerivAt_const s 0)).1
    exact hL.unique hL'
  have hsum_y1_zero : ∀ s ∈ Set.Ioo t₁ t₂, ∑ i, m i * deriv (y i) s = 0 := by
    intro s hs
    have hL : HasDerivAt (fun τ => ∑ i, m i * y i τ) (∑ i, m i * deriv (y i) s) s := by
      have hsum := HasDerivAt.sum (u := univ) (A := fun i τ => m i * y i τ)
        fun i _ => (hhd_y i s hs).const_mul (m i)
      have hfn : (∑ i : Fin n, fun τ => m i * y i τ) = (fun τ => ∑ i : Fin n, m i * y i τ) := by
        funext τ; exact Finset.sum_apply τ univ _
      rwa [hfn] at hsum
    have hL' := (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.2.2.2.2.2.2.2.1)
      (hasDerivAt_const s 0)).1
    exact hL.unique hL'
  -- Nonzero velocity (deriv x i ≠ 0 ∨ deriv y i ≠ 0) at every s ∈ Ioo t₁ t₂
  have hvel_nonzero : ∀ s ∈ Set.Ioo t₁ t₂, ∃ i, deriv (x i) s ≠ 0 ∨ deriv (y i) s ≠ 0 := by
    intro s hs
    by_contra! hzero
    have hdot0 : ∀ i j, dot1 s i j = 0 := fun i j => by
      dsimp [dot1]; rw [(hzero i).1, (hzero j).1, (hzero i).2, (hzero j).2]; ring
    have hd1_0 : ∀ i j, deriv (d i j) s = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.1 i) (hasDerivAt_const s 0)).2
      · have hpos := (hcurve s hs).1 i j hij
        have heq := hdd1_eq s hs i j
        rw [hdot0 i j] at heq
        exact (mul_eq_zero.mp heq).resolve_left hpos.ne'
    have hr1_0 : ∀ i j, deriv (r i j) s = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact (deriv_eq_of_eqOn_Ioo hs (fun τ hτ => (hcurve τ hτ).2.2.2.2.1 i)
          (hasDerivAt_const s 0)).2
      · rw [hr1_eq s hs i j hij, hdot0 i j, mul_zero]
    have hl1_0 : deriv l s = 0 := by
      have heq := hfx1_all s hs a
      have hsum0 : ∑ j ∈ univ.erase a, m j *
          (deriv (w_fn a j) s * (x j s - x a s) + w_fn a j s * (deriv (x j) s - deriv (x a) s)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij : a ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [hw1_eq s hs a j hij, hdot0 a j, (hzero j).1, (hzero a).1]
        ring
      rw [hsum0, (hcurve s hs).2.2.2.2.2.2.2.2.2.2.1, (hzero a).1] at heq
      linarith
    have hid_d : deriv (fun τ : ℝ => τ) s = 1 := deriv_id s
    rcases hparam with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij⟩ | ⟨i, j, hij⟩ | hl_id
    · have h1 := (deriv_eq_of_eqOn_Ioo hs hi (hasDerivAt_id s)).2
      linarith [(hzero i).1]
    · have h1 := (deriv_eq_of_eqOn_Ioo hs hi (hasDerivAt_id s)).2
      linarith [(hzero i).2]
    · have h1 := (deriv_eq_of_eqOn_Ioo hs hij (hasDerivAt_id s)).2
      linarith [hd1_0 i j]
    · have h1 := (deriv_eq_of_eqOn_Ioo hs hij (hasDerivAt_id s)).2
      linarith [hr1_0 i j]
    · have h1 := (deriv_eq_of_eqOn_Ioo hs hl_id (hasDerivAt_id s)).2
      linarith [hl1_0]
  -- Euler homogeneity identity & conservation law l(t)^2 * I(t)^3 = C₀
  have heuler_all : ∀ s ∈ Set.Ioo t₁ t₂,
      deriv l s * (∑ i, m i * (x i s ^ 2 + y i s ^ 2)) =
      -3 * l s * ∑ i, m i * (x i s * deriv (x i) s + y i s * deriv (y i) s) := by
    intro s hs
    let Ax (i j : Fin n) := m i * m j *
      (w_fn i j s * (deriv (x j) s - deriv (x i) s) + (x j s - x i s) * deriv (w_fn i j) s)
    let Ay (i j : Fin n) := m i * m j *
      (w_fn i j s * (deriv (y j) s - deriv (y i) s) + (y j s - y i s) * deriv (w_fn i j) s)
    have hdot_sym (i j : Fin n) : dot1 s j i = dot1 s i j := by dsimp [dot1]; ring
    have hw_sym (i j : Fin n) : w_fn j i s = w_fn i j s := by dsimp [w_fn]; rw [hr_symm s hs j i]
    have hAx_anti (i j : Fin n) (hij : j ≠ i) : Ax j i = -Ax i j := by
      dsimp [Ax]
      rw [hw_sym i j, hw1_eq s hs j i hij, hw1_eq s hs i j hij.symm,
        hr_symm s hs j i, hdot_sym i j]
      ring
    have hAy_anti (i j : Fin n) (hij : j ≠ i) : Ay j i = -Ay i j := by
      dsimp [Ay]
      rw [hw_sym i j, hw1_eq s hs j i hij, hw1_eq s hs i j hij.symm,
        hr_symm s hs j i, hdot_sym i j]
      ring
    have hpx := weighted_antisymm_pair Ax hAx_anti (fun i => x i s)
    have hpy := weighted_antisymm_pair Ay hAy_anti (fun i => y i s)
    have hlx : (∑ i, x i s * ∑ j ∈ univ.erase i, Ax i j) =
        l s * (∑ i, m i * (x i s * deriv (x i) s)) + deriv l s * (∑ i, m i * x i s ^ 2) := by
      calc _ = ∑ i, x i s * m i * (∑ j ∈ univ.erase i, m j *
              (deriv (w_fn i j) s * (x j s - x i s) + w_fn i j s * (deriv (x j) s - deriv (x i) s))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by dsimp [Ax]; ring
        _ = ∑ i, x i s * m i * (deriv l s * x i s + l s * deriv (x i) s) :=
            Finset.sum_congr rfl fun i _ => by rw [hfx1_all s hs i]
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            rw [add_comm]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    have hly : (∑ i, y i s * ∑ j ∈ univ.erase i, Ay i j) =
        l s * (∑ i, m i * (y i s * deriv (y i) s)) + deriv l s * (∑ i, m i * y i s ^ 2) := by
      calc _ = ∑ i, y i s * m i * (∑ j ∈ univ.erase i, m j *
              (deriv (w_fn i j) s * (y j s - y i s) + w_fn i j s * (deriv (y j) s - deriv (y i) s))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by dsimp [Ay]; ring
        _ = ∑ i, y i s * m i * (deriv l s * y i s + l s * deriv (y i) s) :=
            Finset.sum_congr rfl fun i _ => by rw [hfy1_all s hs i]
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            rw [add_comm]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlx] at hpx
    rw [hly] at hpy
    have hux := weighted_antisymm_pair (fun i j => m i * m j * w_fn i j s * (x j s - x i s))
      (fun i j _ => by rw [hw_sym j i]; ring) (fun i => deriv (x i) s)
    have hvy := weighted_antisymm_pair (fun i j => m i * m j * w_fn i j s * (y j s - y i s))
      (fun i j _ => by rw [hw_sym j i]; ring) (fun i => deriv (y i) s)
    have hux_l : (∑ i, deriv (x i) s * ∑ j ∈ univ.erase i, m i * m j * w_fn i j s * (x j s - x i s)) =
        l s * ∑ i, m i * (x i s * deriv (x i) s) := by
      calc _ = ∑ i, m i * deriv (x i) s * (∑ j ∈ univ.erase i, m j * r i j s ^ 3 * (x j s - x i s)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by dsimp [w_fn]; ring
        _ = ∑ i, m i * deriv (x i) s * (l s * x i s) :=
            Finset.sum_congr rfl fun i _ => by rw [(hcurve s hs).2.2.2.2.2.2.1 i]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hvy_l : (∑ i, deriv (y i) s * ∑ j ∈ univ.erase i, m i * m j * w_fn i j s * (y j s - y i s)) =
        l s * ∑ i, m i * (y i s * deriv (y i) s) := by
      calc _ = ∑ i, m i * deriv (y i) s * (∑ j ∈ univ.erase i, m j * r i j s ^ 3 * (y j s - y i s)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by dsimp [w_fn]; ring
        _ = ∑ i, m i * deriv (y i) s * (l s * y i s) :=
            Finset.sum_congr rfl fun i _ => by rw [(hcurve s hs).2.2.2.2.2.2.2.1 i]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hux_l] at hux
    rw [hvy_l] at hvy
    have hbridge :
        (∑ i, ∑ j ∈ univ.erase i, (x j s - x i s) * Ax i j) +
        (∑ i, ∑ j ∈ univ.erase i, (y j s - y i s) * Ay i j) =
        -2 * ((∑ i, ∑ j ∈ univ.erase i, (deriv (x j) s - deriv (x i) s) * (m i * m j * w_fn i j s * (x j s - x i s))) +
              (∑ i, ∑ j ∈ univ.erase i, (deriv (y j) s - deriv (y i) s) * (m i * m j * w_fn i j s * (y j s - y i s)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hrd_sq : r i j s ^ 2 * ((x j s - x i s) ^ 2 + (y j s - y i s) ^ 2) = 1 := by
        rw [← (hcurve s hs).2.2.1 i j]
        have hrd := (hcurve s hs).2.2.2.1 i j hij
        linear_combination (r i j s * d i j s + 1) * hrd
      dsimp [Ax, Ay, w_fn]
      rw [hw1_eq s hs i j hij]
      dsimp [dot1]
      linear_combination (-3 * m i * m j * r i j s ^ 3 *
        ((x j s - x i s) * (deriv (x j) s - deriv (x i) s) +
         (y j s - y i s) * (deriv (y j) s - deriv (y i) s))) * hrd_sq
    have hI_split : (∑ i, m i * (x i s ^ 2 + y i s ^ 2)) =
        (∑ i, m i * x i s ^ 2) + (∑ i, m i * y i s ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    have hD_split : (∑ i, m i * (x i s * deriv (x i) s + y i s * deriv (y i) s)) =
        (∑ i, m i * (x i s * deriv (x i) s)) + (∑ i, m i * (y i s * deriv (y i) s)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hI_split, hD_split]
    linarith [hpx, hpy, hbridge, hux, hvy]
  -- Define Ψ(s) = l(s)^2 * I(s)^3 and prove Ψ is strictly positive and constant on Ioo t₁ t₂
  let I_fn : ℝ → ℝ := fun s => ∑ i, m i * (x i s ^ 2 + y i s ^ 2)
  let Ψ : ℝ → ℝ := fun s => l s ^ 2 * I_fn s ^ 3
  have hΨ_hd : ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt Ψ 0 s := by
    intro s hs
    have hI_hd : HasDerivAt I_fn
        (2 * ∑ i, m i * (x i s * deriv (x i) s + y i s * deriv (y i) s)) s := by
      have hsum := HasDerivAt.sum (u := univ) (A := fun i τ => m i * (x i τ ^ 2 + y i τ ^ 2))
        fun i _ => (((hhd_x i s hs).pow 2).add ((hhd_y i s hs).pow 2)).const_mul (m i)
      have hfn : (∑ i : Fin n, fun τ => m i * (x i τ ^ 2 + y i τ ^ 2)) = I_fn := by
        funext τ; exact Finset.sum_apply τ univ _
      have heq_d :
          (∑ i : Fin n, m i * (((2 : ℕ) : ℝ) * x i s ^ (2 - 1) * deriv (x i) s + ((2 : ℕ) : ℝ) * y i s ^ (2 - 1) * deriv (y i) s)) =
          2 * ∑ i, m i * (x i s * deriv (x i) s + y i s * deriv (y i) s) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfn, heq_d] at hsum
      exact hsum
    have hprod : HasDerivAt Ψ
        ((2 * l s ^ (2 - 1) * deriv l s) * I_fn s ^ 3 +
         l s ^ 2 * (3 * I_fn s ^ (3 - 1) *
           (2 * ∑ i, m i * (x i s * deriv (x i) s + y i s * deriv (y i) s)))) s :=
      ((hhd_l s hs).pow 2).mul (hI_hd.pow 3)
    have heq0 :
        (2 * l s ^ (2 - 1) * deriv l s) * I_fn s ^ 3 +
        l s ^ 2 * (3 * I_fn s ^ (3 - 1) *
          (2 * ∑ i, m i * (x i s * deriv (x i) s + y i s * deriv (y i) s))) = 0 := by
      have he := heuler_all s hs
      dsimp [I_fn]
      calc (2 * l s ^ (2 - 1) * deriv l s) * (∑ i, m i * (x i s ^ 2 + y i s ^ 2)) ^ 3 +
           l s ^ 2 * (3 * (∑ i, m i * (x i s ^ 2 + y i s ^ 2)) ^ (3 - 1) *
             (2 * ∑ i, m i * (x i s * deriv (x i) s + y i s * deriv (y i) s)))
        _ = 2 * l s * (∑ i, m i * (x i s ^ 2 + y i s ^ 2)) ^ 2 *
             (deriv l s * ∑ i, m i * (x i s ^ 2 + y i s ^ 2) +
              3 * l s * ∑ i, m i * (x i s * deriv (x i) s + y i s * deriv (y i) s)) := by ring
        _ = 0 := by rw [he]; ring
    exact heq0 ▸ hprod
  let t₀ := (t₁ + t₂) / 2
  have ht₀ : t₀ ∈ Set.Ioo t₁ t₂ := by dsimp [t₀]; constructor <;> linarith
  let C₀ := Ψ t₀
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀, Ψ, I_fn]
    have hl0 : l t₀ < 0 := (hcurve t₀ ht₀).2.2.2.2.2.1
    have hxa0 : x a t₀ = 1 := (hcurve t₀ ht₀).2.2.2.2.2.2.2.2.2.2.1
    have hya0 : y a t₀ = 0 := (hcurve t₀ ht₀).2.2.2.2.2.2.2.2.2.2.2.1
    have hI0 : 0 < ∑ i, m i * (x i t₀ ^ 2 + y i t₀ ^ 2) := by
      have ha_pos : 0 < m a * (x a t₀ ^ 2 + y a t₀ ^ 2) := by rw [hxa0, hya0]; linarith [hm a]
      exact lt_of_lt_of_le ha_pos (Finset.single_le_sum
        (f := fun i => m i * (x i t₀ ^ 2 + y i t₀ ^ 2))
        (fun i _ => mul_nonneg (hm i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_univ a))
    exact mul_pos (sq_pos_of_ne_zero hl0.ne) (pow_pos hI0 3)
  have hΨ_const : ∀ t ∈ Set.Ioo t₁ t₂, Ψ t = C₀ := fun t ht =>
    const_on_Ioo_of_deriv_zero
      (fun s hs => (hΨ_hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hΨ_hd s hs).deriv) ht ht₀
  refine ⟨C₀, hC₀_pos, hp_injOn, fun t ht => ?_⟩
  obtain ⟨hd_pos, hd_diag, hd_sq, hr_inv, hr_diag, hl_neg, heqx, heqy, hcmx, hcmy,
    hxa, hya, hy_pos⟩ := hcurve t ht
  have hcc_t := hp_cc t ht
  have hcm_t := hp_cm t ht
  have hpa_t : p t a = 1 := Complex.ext hxa hya
  have hcons1_r : l t ^ 2 * I_fn t ^ 3 = C₀ := hΨ_const t ht
  have hvir_r : (∑ i, ∑ j ∈ univ.erase i, m i * m j * r i j t) = -2 * l t * I_fn t := by
    have hvx := weighted_antisymm_pair
      (fun i j => m i * m j * r i j t ^ 3 * (x j t - x i t))
      (fun i j _ => by rw [hr_symm t ht j i]; ring) (fun i => x i t)
    have hvy := weighted_antisymm_pair
      (fun i j => m i * m j * r i j t ^ 3 * (y j t - y i t))
      (fun i j _ => by rw [hr_symm t ht j i]; ring) (fun i => y i t)
    have hvx_l : (∑ i, x i t * ∑ j ∈ univ.erase i, m i * m j * r i j t ^ 3 * (x j t - x i t)) =
        l t * ∑ i, m i * x i t ^ 2 := by
      calc _ = ∑ i, m i * x i t * (∑ j ∈ univ.erase i, m j * r i j t ^ 3 * (x j t - x i t)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, m i * x i t * (l t * x i t) := Finset.sum_congr rfl fun i _ => by rw [heqx i]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hvy_l : (∑ i, y i t * ∑ j ∈ univ.erase i, m i * m j * r i j t ^ 3 * (y j t - y i t)) =
        l t * ∑ i, m i * y i t ^ 2 := by
      calc _ = ∑ i, m i * y i t * (∑ j ∈ univ.erase i, m j * r i j t ^ 3 * (y j t - y i t)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, m i * y i t * (l t * y i t) := Finset.sum_congr rfl fun i _ => by rw [heqy i]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hvx_l] at hvx
    rw [hvy_l] at hvy
    have hsum_r :
        (∑ i, ∑ j ∈ univ.erase i, (x j t - x i t) * (m i * m j * r i j t ^ 3 * (x j t - x i t))) +
        (∑ i, ∑ j ∈ univ.erase i, (y j t - y i t) * (m i * m j * r i j t ^ 3 * (y j t - y i t))) =
        ∑ i, ∑ j ∈ univ.erase i, m i * m j * r i j t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hrd_sq : r i j t ^ 2 * ((x j t - x i t) ^ 2 + (y j t - y i t) ^ 2) = 1 := by
        rw [← hd_sq i j]
        have hrd := hr_inv i j hij
        linear_combination (r i j t * d i j t + 1) * hrd
      linear_combination (m i * m j * r i j t) * hrd_sq
    have hI_sp : l t * I_fn t = l t * (∑ i, m i * x i t ^ 2) + l t * (∑ i, m i * y i t ^ 2) := by
      dsimp [I_fn]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith [hvx, hvy, hsum_r, hI_sp]
  have hcons2_r : I_fn t * (∑ i, ∑ j ∈ univ.erase i, m i * m j * r i j t) ^ 2 = 4 * C₀ := by
    rw [hvir_r, ← hΨ_const t ht]
    dsimp [Ψ]; ring
  -- Extract pure shape-space velocity (u, v) at t and prove Albouy-Chenciner positivity + B_2 = 0
  have hnsq_ne : ∀ i j : Fin n, j ≠ i → (x j t - x i t) ^ 2 + (y j t - y i t) ^ 2 ≠ 0 := by
    intro i j hij
    rw [← hd_sq i j]
    exact pow_ne_zero 2 (hd_pos i j hij.symm).ne'
  have hr2_eq_nsq_inv : ∀ i j : Fin n, j ≠ i →
      r i j t ^ 2 = ((x j t - x i t) ^ 2 + (y j t - y i t) ^ 2)⁻¹ := by
    intro i j hij
    rw [← hd_sq i j]
    have hrd := hr_inv i j hij.symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination (r i j t * d i j t + 1) * hrd
  have hlin_x_t : ∀ i : Fin n, ∑ j ∈ univ.erase i, m j * r i j t ^ 3 *
      ((deriv (x j) t - deriv (x i) t) -
        3 * ((x j t - x i t) ^ 2 + (y j t - y i t) ^ 2)⁻¹ * dot1 t i j * (x j t - x i t)) =
      l t * deriv (x i) t + x i t * deriv l t := by
    intro i
    have h1 := hfx1_all t ht i
    rw [add_comm (deriv l t * x i t), mul_comm (deriv l t) (x i t)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [hw1_eq t ht i j hij.symm, ← hr2_eq_nsq_inv i j hij]
    dsimp [w_fn]; ring
  have hlin_y_t : ∀ i : Fin n, ∑ j ∈ univ.erase i, m j * r i j t ^ 3 *
      ((deriv (y j) t - deriv (y i) t) -
        3 * ((x j t - x i t) ^ 2 + (y j t - y i t) ^ 2)⁻¹ * dot1 t i j * (y j t - y i t)) =
      l t * deriv (y i) t + y i t * deriv l t := by
    intro i
    have h1 := hfy1_all t ht i
    rw [add_comm (deriv l t * y i t), mul_comm (deriv l t) (y i t)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [hw1_eq t ht i j hij.symm, ← hr2_eq_nsq_inv i j hij]
    dsimp [w_fn]; ring
  obtain ⟨α, β, u, v, hb_eq, hx1_decomp, hy1_decomp, huv_nz, hsu, hsv, hdil, hrot, hlx_u, hly_v⟩ :=
    shape_nullvector_with_coeffs m (fun i => x i t) (fun i => y i t)
      (fun i => deriv (x i) t) (fun i => deriv (y i) t)
      (fun i j => r i j t ^ 3) a (l t) (deriv l t)
      hm hl_neg.ne hxa hya hcmx hcmy (hxa1_zero t ht) (hya1_zero t ht) (hvel_nonzero t ht)
      (hsum_x1_zero t ht) (hsum_y1_zero t ht) (heuler_all t ht) hnsq_ne heqx heqy hlin_x_t hlin_y_t
  -- Rewrite hlx_u, hly_v with s_t = (‖p t j - p t i‖ ^ 2)⁻¹ and w_t = (‖p t j - p t i‖ ^ 3)⁻¹
  let wt := fun i j => (‖p t j - p t i‖ ^ 3)⁻¹
  let st := fun i j => (‖p t j - p t i‖ ^ 2)⁻¹
  have hwt_eq : ∀ i j : Fin n, j ≠ i → r i j t ^ 3 = wt i j := by
    intro i j hij; dsimp [wt]; rw [hr_eq_inv t ht i j hij.symm, inv_pow]
  have hst_eq : ∀ i j : Fin n, j ≠ i → r i j t ^ 2 = st i j := by
    intro i j hij; dsimp [st]; rw [hr_eq_inv t ht i j hij.symm, inv_pow]
  have hlx_wt : ∀ i, ∑ j ∈ univ.erase i, m j * wt i j * ((u j - u i) -
      3 * st i j * ((x j t - x i t) * (u j - u i) + (y j t - y i t) * (v j - v i)) * (x j t - x i t)) =
      l t * u i := by
    intro i; rw [← hlx_u i]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := (Finset.mem_erase.mp hj).1
    rw [← hwt_eq i j hij, ← hst_eq i j hij, hr2_eq_nsq_inv i j hij]
  have hly_wt : ∀ i, ∑ j ∈ univ.erase i, m j * wt i j * ((v j - v i) -
      3 * st i j * ((x j t - x i t) * (u j - u i) + (y j t - y i t) * (v j - v i)) * (y j t - y i t)) =
      l t * v i := by
    intro i; rw [← hly_v i]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := (Finset.mem_erase.mp hj).1
    rw [← hwt_eq i j hij, ← hst_eq i j hij, hr2_eq_nsq_inv i j hij]
  -- Albouy-Chenciner strict positivity 0 < Q_B(u) + Q_B(v)
  have hwt_sym (i j : Fin n) : wt j i = wt i j := by dsimp [wt]; rw [norm_sub_rev]
  have hst_sym (i j : Fin n) : st j i = st i j := by dsimp [st]; rw [norm_sub_rev]
  have hbal := shape_nullvector_energy_balance m (fun i => x i t) (fun i => y i t) u v wt st (l t)
    hM_ne hwt_sym hst_sym hsu hsv hlx_wt hly_wt
  have hnot_iso : ¬ ∀ i j : Fin n,
      (x j t - x i t) * (u j - u i) + (y j t - y i t) * (v j - v i) = 0 := by
    intro hiso
    have hzero := noncollinear_isometric_rigidity n m hm (by omega) a (p t) hcm_t hpa_t hy_pos
      u v hsu hsv hrot hiso
    obtain ⟨i, hi⟩ := huv_nz
    exact hi.elim (fun h => h (hzero i).1) (fun h => h (hzero i).2)
  push Not at hnot_iso
  obtain ⟨i₀, j₀, hdot_ne⟩ := hnot_iso
  have hij₀ : j₀ ≠ i₀ := fun h => by subst h; simp at hdot_ne
  have hnorm_pos₀ : 0 < ‖p t j₀ - p t i₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hcc_t.1.ne hij₀))
  have hterm_pos : 0 < m i₀ * m j₀ * wt i₀ j₀ * st i₀ j₀ *
      ((x j₀ t - x i₀ t) * (u j₀ - u i₀) + (y j₀ t - y i₀ t) * (v j₀ - v i₀)) ^ 2 := by
    dsimp [wt, st]
    exact mul_pos (mul_pos (mul_pos (mul_pos (hm i₀) (hm j₀))
      (inv_pos.mpr (pow_pos hnorm_pos₀ 3))) (inv_pos.mpr (pow_pos hnorm_pos₀ 2)))
      (sq_pos_of_ne_zero hdot_ne)
  have hterm_nn (i j : Fin n) :
      0 ≤ m i * m j * wt i j * st i j *
        ((x j t - x i t) * (u j - u i) + (y j t - y i t) * (v j - v i)) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm i).le (hm j).le)
      (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3)))
      (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))) (sq_nonneg _)
  have hi₀_pos : 0 < ∑ j ∈ univ.erase i₀, m i₀ * m j * wt i₀ j * st i₀ j *
      ((x j t - x i₀ t) * (u j - u i₀) + (y j t - y i₀ t) * (v j - v i₀)) ^ 2 :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun j _ => hterm_nn i₀ j)
      (Finset.mem_erase.mpr ⟨hij₀, mem_univ j₀⟩))
  have hrad_pos : 0 < ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * wt i j * st i j *
      ((x j t - x i t) * (u j - u i) + (y j t - y i t) * (v j - v i)) ^ 2 :=
    lt_of_lt_of_le hi₀_pos (Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j) (mem_univ i₀))
  have hQB_pos : 0 < ∑ i : Fin n, ∑ j ∈ univ.erase i,
      m i * m j * (wt i j + l t / (∑ k, m k)) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) := by
    linarith
  -- Second-order differentiation along Ioo t₁ t₂ and exact cubic fold tensor vanishing B_2(u, v) = 0
  let x1 := fun i => deriv (x i) t
  let y1 := fun i => deriv (y i) t
  let x2 := fun i => deriv (deriv (x i)) t
  let y2 := fun i => deriv (deriv (y i)) t
  let dp1_sq := fun i j => (x1 j - x1 i) ^ 2 + (y1 j - y1 i) ^ 2
  let dot2 := fun i j => (x j t - x i t) * (x2 j - x2 i) + (y j t - y i t) * (y2 j - y2 i)
  have hw2_hd : ∀ i j : Fin n, i ≠ j →
      HasDerivAt (deriv (w_fn i j))
        (15 * r i j t ^ 7 * (dot1 t i j) ^ 2 - 3 * r i j t ^ 5 * (dp1_sq i j + dot2 i j)) t := by
    intro i j hij
    have hr5_hd : HasDerivAt (fun s => -3 * r i j s ^ 5)
        (-3 * (5 * r i j t ^ (5 - 1) * (-(r i j t ^ 3) * dot1 t i j))) t := by
      have h1 : HasDerivAt (r i j) (-(r i j t ^ 3) * dot1 t i j) t := by
        rw [← hr1_eq t ht i j hij]; exact hhd_r i j t ht
      exact (h1.pow 5).const_mul (-3)
    have hdot1_hd : HasDerivAt (fun s => dot1 s i j) (dp1_sq i j + dot2 i j) t := by
      have hx_p := ((hhd_x j t ht).sub (hhd_x i t ht)).mul ((hhd_x1 j t ht).sub (hhd_x1 i t ht))
      have hy_p := ((hhd_y j t ht).sub (hhd_y i t ht)).mul ((hhd_y1 j t ht).sub (hhd_y1 i t ht))
      have h1 := hx_p.add hy_p
      have heq_d :
          ((deriv (x j) t - deriv (x i) t) * (deriv (x j) t - deriv (x i) t) +
           (x j t - x i t) * (deriv (deriv (x j)) t - deriv (deriv (x i)) t)) +
          ((deriv (y j) t - deriv (y i) t) * (deriv (y j) t - deriv (y i) t) +
           (y j t - y i t) * (deriv (deriv (y j)) t - deriv (deriv (y i)) t)) =
          dp1_sq i j + dot2 i j := by
        dsimp [dp1_sq, dot2, x1, y1, x2, y2]; ring
      exact heq_d ▸ h1
    have hRHS_hd := hr5_hd.mul hdot1_hd
    have hRHS_simp : HasDerivAt (fun s => -3 * r i j s ^ 5 * dot1 s i j)
        (15 * r i j t ^ 7 * (dot1 t i j) ^ 2 - 3 * r i j t ^ 5 * (dp1_sq i j + dot2 i j)) t := by
      have heq_r :
          (-3 * (5 * r i j t ^ (5 - 1) * (-(r i j t ^ 3) * dot1 t i j))) * dot1 t i j +
          (-3 * r i j t ^ 5) * (dp1_sq i j + dot2 i j) =
          15 * r i j t ^ 7 * (dot1 t i j) ^ 2 - 3 * r i j t ^ 5 * (dp1_sq i j + dot2 i j) := by
        ring
      exact heq_r ▸ hRHS_hd
    exact (deriv_eq_of_eqOn_Ioo ht (fun s hs => hw1_eq s hs i j hij) hRHS_simp).1
  let Vx := fun i j =>
    (15 * r i j t ^ 7 * (dot1 t i j) ^ 2 - 3 * r i j t ^ 5 * dp1_sq i j) * (x j t - x i t) -
    6 * r i j t ^ 5 * dot1 t i j * (x1 j - x1 i)
  let Vy := fun i j =>
    (15 * r i j t ^ 7 * (dot1 t i j) ^ 2 - 3 * r i j t ^ 5 * dp1_sq i j) * (y j t - y i t) -
    6 * r i j t ^ 5 * dot1 t i j * (y1 j - y1 i)
  let Hx2 := fun i j => r i j t ^ 3 * ((x2 j - x2 i) - 3 * r i j t ^ 2 * dot2 i j * (x j t - x i t))
  let Hy2 := fun i j => r i j t ^ 3 * ((y2 j - y2 i) - 3 * r i j t ^ 2 * dot2 i j * (y j t - y i t))
  have hfx2_t : ∀ i : Fin n,
      ∑ j ∈ univ.erase i, m j * (Vx i j + Hx2 i j) =
      deriv (deriv l) t * x i t + 2 * deriv l t * x1 i + l t * x2 i := by
    intro i
    have hL : HasDerivAt
        (fun s => ∑ j ∈ univ.erase i, m j *
          (deriv (w_fn i j) s * (x j s - x i s) + w_fn i j s * (deriv (x j) s - deriv (x i) s)))
        (∑ j ∈ univ.erase i, m j * (Vx i j + Hx2 i j)) t := by
      have hsum := HasDerivAt.sum (u := univ.erase i)
        (A := fun j s => m j *
          (deriv (w_fn i j) s * (x j s - x i s) + w_fn i j s * (deriv (x j) s - deriv (x i) s)))
        fun j hj => by
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hw1 : HasDerivAt (w_fn i j) (-3 * r i j t ^ 5 * dot1 t i j) t := hw1_hd t ht i j hij
          have hw2 := hw2_hd i j hij
          have hdx : HasDerivAt (fun s => x j s - x i s) (deriv (x j) t - deriv (x i) t) t :=
            (hhd_x j t ht).sub (hhd_x i t ht)
          have hdx1 : HasDerivAt (fun s => deriv (x j) s - deriv (x i) s)
              (deriv (deriv (x j)) t - deriv (deriv (x i)) t) t :=
            (hhd_x1 j t ht).sub (hhd_x1 i t ht)
          exact (((hw2.mul hdx).add (hw1.mul hdx1)).const_mul (m j))
      have hfn :
          (∑ j ∈ univ.erase i, fun s => m j *
            (deriv (w_fn i j) s * (x j s - x i s) + w_fn i j s * (deriv (x j) s - deriv (x i) s))) =
          (fun s => ∑ j ∈ univ.erase i, m j *
            (deriv (w_fn i j) s * (x j s - x i s) + w_fn i j s * (deriv (x j) s - deriv (x i) s))) := by
        funext s; exact Finset.sum_apply s (univ.erase i) _
      have heq_s :
          (∑ j ∈ univ.erase i, m j *
            (((15 * r i j t ^ 7 * (dot1 t i j) ^ 2 - 3 * r i j t ^ 5 * (dp1_sq i j + dot2 i j)) *
                (x j t - x i t) +
              deriv (w_fn i j) t * (deriv (x j) t - deriv (x i) t)) +
             ((-3 * r i j t ^ 5 * dot1 t i j) * (deriv (x j) t - deriv (x i) t) +
              w_fn i j t * (deriv (deriv (x j)) t - deriv (deriv (x i)) t)))) =
          ∑ j ∈ univ.erase i, m j * (Vx i j + Hx2 i j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [hw1_eq t ht i j hij]
        dsimp [Vx, Hx2, w_fn, dot2, x1, x2]; ring
      rw [hfn, heq_s] at hsum
      exact hsum
    have hR : HasDerivAt (fun s => deriv l s * x i s + l s * deriv (x i) s)
        (deriv (deriv l) t * x i t + 2 * deriv l t * x1 i + l t * x2 i) t := by
      have h1 := ((hhd_l1 t ht).mul (hhd_x i t ht)).add ((hhd_l t ht).mul (hhd_x1 i t ht))
      have heq_r :
          (deriv (deriv l) t * x i t + deriv l t * deriv (x i) t) +
          (deriv l t * deriv (x i) t + l t * deriv (deriv (x i)) t) =
          deriv (deriv l) t * x i t + 2 * deriv l t * x1 i + l t * x2 i := by
        dsimp [x1, x2]; ring
      exact heq_r ▸ h1
    exact hL.unique (deriv_eq_of_eqOn_Ioo ht (fun s hs => hfx1_all s hs i) hR).1
  have hfy2_t : ∀ i : Fin n,
      ∑ j ∈ univ.erase i, m j * (Vy i j + Hy2 i j) =
      deriv (deriv l) t * y i t + 2 * deriv l t * y1 i + l t * y2 i := by
    intro i
    have hL : HasDerivAt
        (fun s => ∑ j ∈ univ.erase i, m j *
          (deriv (w_fn i j) s * (y j s - y i s) + w_fn i j s * (deriv (y j) s - deriv (y i) s)))
        (∑ j ∈ univ.erase i, m j * (Vy i j + Hy2 i j)) t := by
      have hsum := HasDerivAt.sum (u := univ.erase i)
        (A := fun j s => m j *
          (deriv (w_fn i j) s * (y j s - y i s) + w_fn i j s * (deriv (y j) s - deriv (y i) s)))
        fun j hj => by
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hw1 : HasDerivAt (w_fn i j) (-3 * r i j t ^ 5 * dot1 t i j) t := hw1_hd t ht i j hij
          have hw2 := hw2_hd i j hij
          have hdy : HasDerivAt (fun s => y j s - y i s) (deriv (y j) t - deriv (y i) t) t :=
            (hhd_y j t ht).sub (hhd_y i t ht)
          have hdy1 : HasDerivAt (fun s => deriv (y j) s - deriv (y i) s)
              (deriv (deriv (y j)) t - deriv (deriv (y i)) t) t :=
            (hhd_y1 j t ht).sub (hhd_y1 i t ht)
          exact (((hw2.mul hdy).add (hw1.mul hdy1)).const_mul (m j))
      have hfn :
          (∑ j ∈ univ.erase i, fun s => m j *
            (deriv (w_fn i j) s * (y j s - y i s) + w_fn i j s * (deriv (y j) s - deriv (y i) s))) =
          (fun s => ∑ j ∈ univ.erase i, m j *
            (deriv (w_fn i j) s * (y j s - y i s) + w_fn i j s * (deriv (y j) s - deriv (y i) s))) := by
        funext s; exact Finset.sum_apply s (univ.erase i) _
      have heq_s :
          (∑ j ∈ univ.erase i, m j *
            (((15 * r i j t ^ 7 * (dot1 t i j) ^ 2 - 3 * r i j t ^ 5 * (dp1_sq i j + dot2 i j)) *
                (y j t - y i t) +
              deriv (w_fn i j) t * (deriv (y j) t - deriv (y i) t)) +
             ((-3 * r i j t ^ 5 * dot1 t i j) * (deriv (y j) t - deriv (y i) t) +
              w_fn i j t * (deriv (deriv (y j)) t - deriv (deriv (y i)) t)))) =
          ∑ j ∈ univ.erase i, m j * (Vy i j + Hy2 i j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [hw1_eq t ht i j hij]
        dsimp [Vy, Hy2, w_fn, dot2, y1, y2]; ring
      rw [hfn, heq_s] at hsum
      exact hsum
    have hR : HasDerivAt (fun s => deriv l s * y i s + l s * deriv (y i) s)
        (deriv (deriv l) t * y i t + 2 * deriv l t * y1 i + l t * y2 i) t := by
      have h1 := ((hhd_l1 t ht).mul (hhd_y i t ht)).add ((hhd_l t ht).mul (hhd_y1 i t ht))
      have heq_r :
          (deriv (deriv l) t * y i t + deriv l t * deriv (y i) t) +
          (deriv l t * deriv (y i) t + l t * deriv (deriv (y i)) t) =
          deriv (deriv l) t * y i t + 2 * deriv l t * y1 i + l t * y2 i := by
        dsimp [y1, y2]; ring
      exact heq_r ▸ h1
    exact hL.unique (deriv_eq_of_eqOn_Ioo ht (fun s hs => hfy1_all s hs i) hR).1
  -- Apply cubic_fold_algebra to conclude B_2(u, v) = 0
  have hrd_sq_t : ∀ i j : Fin n, i ≠ j →
      r i j t ^ 2 * ((x j t - x i t) ^ 2 + (y j t - y i t) ^ 2) = 1 := by
    intro i j hij
    rw [← hd_sq i j]
    have hrd := hr_inv i j hij
    linear_combination (r i j t * d i j t + 1) * hrd
  have hlx_rt : ∀ i, ∑ j ∈ univ.erase i, m j * r i j t ^ 3 *
      ((u j - u i) - 3 * r i j t ^ 2 *
        ((x j t - x i t) * (u j - u i) + (y j t - y i t) * (v j - v i)) * (x j t - x i t)) =
      l t * u i := by
    intro i; rw [← hlx_u i]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hr2_eq_nsq_inv i j (Finset.mem_erase.mp hj).1]
  have hly_rt : ∀ i, ∑ j ∈ univ.erase i, m j * r i j t ^ 3 *
      ((v j - v i) - 3 * r i j t ^ 2 *
        ((x j t - x i t) * (u j - u i) + (y j t - y i t) * (v j - v i)) * (y j t - y i t)) =
      l t * v i := by
    intro i; rw [← hly_v i]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hr2_eq_nsq_inv i j (Finset.mem_erase.mp hj).1]
  have hB2_rt := cubic_fold_algebra m (fun i => x i t) (fun i => y i t) x1 y1 x2 y2 u v
    (fun i j => r i j t) (l t) (deriv l t) (deriv (deriv l) t) α β
    (hr_symm t ht) hrd_sq_t hb_eq hx1_decomp hy1_decomp hdil hrot heqx heqy
    hlx_rt hly_rt hfx2_t hfy2_t
  have hQB_r : 0 < ∑ i : Fin n, ∑ j ∈ univ.erase i,
      m i * m j * (r i j t ^ 3 + l t / (∑ k, m k)) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) := by
    have heq : (∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * (r i j t ^ 3 + l t / (∑ k, m k)) * ((u j - u i) ^ 2 + (v j - v i) ^ 2)) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * (wt i j + l t / (∑ k, m k)) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
        rw [hwt_eq i j (Finset.mem_erase.mp hj).1]
    rw [heq]; exact hQB_pos
  exact ⟨hcons1_r, hcons2_r, u, v, huv_nz, hsu, hsv, hdil, hrot, hQB_r, hlx_rt, hly_rt, hB2_rt⟩

end OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2.prove_h2
