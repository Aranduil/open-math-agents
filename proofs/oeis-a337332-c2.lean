import OMAStatements.S_oeis_a337332_c2

namespace A337332Sec1
noncomputable section
open Real Filter intervalIntegral Finset Metric
open Nat (choose centralBinom choose_succ_right_eq choose_mul_succ_eq choose_eq_zero_of_lt succ_mul_centralBinom_succ lt_succ_iff)
open MeasureTheory (volume)
open OMA.S_oeis_a337332_c2 (a)
open Complex (I normSq inv_re reCLM reCLM_apply re_ofReal_mul normSq_apply add_re add_im mul_re mul_im ofReal_re ofReal_im I_re I_im I_sq ofReal_pow ofReal_neg ofReal_mul ofReal_add ofReal_zero ofReal_one real_smul normSq_eq_norm_sq norm_real)
open scoped Topology
private abbrev S2 (x : ℝ) : ℝ := sin x ^ 2
private abbrev pc (n k : ℕ) : ℕ := n.choose k * (n + k).choose k
private abbrev D_ (x y z : ℝ) : ℝ := (1 - x * z) ^ 2 + 4 * y * z
private abbrev r1 (x y : ℝ) : ℝ := 2 * √(y * (x - y))
private abbrev r2 (x y : ℝ) : ℝ := 2 * √(y * (y - x))
private abbrev lb (x y : ℝ) : ℂ := if y ≤ x then I * ↑(r1 x y) else ↑(r2 x y)
private abbrev W (x y φ : ℝ) : ℂ := ↑(x - 2 * y) + lb x y * ↑(cos φ)
private abbrev Lint (n : ℕ) (x y : ℝ) : ℂ := (1 / (π : ℂ)) * ∫ φ in 0..π, W x y φ ^ n
private lemma xm (v : ℝ) : 0 ≤ 32 * S2 v ∧ 32 * S2 v ≤ 32 := ⟨by positivity, by linarith [sin_sq_le_one v]⟩
private lemma ym (u : ℝ) : 0 ≤ 4 * S2 u ∧ 4 * S2 u ≤ 4 := ⟨by positivity, by linarith [sin_sq_le_one u]⟩
private lemma n48 (k : ℕ) : (-1 : ℝ) ^ k * (1 / 48 : ℝ) ^ k = ((-48 : ℝ) ^ k)⁻¹ := by rw [← mul_pow, ← inv_pow]; norm_num
private lemma rs {u v : ℝ} (h : 0 ≤ u * v) : (2 * √(u * v)) ^ 2 = 4 * u * v := by rw [mul_pow, sq_sqrt h]; ring
private lemma cbr {s t : ℝ} : ((1 : ℂ) / (↑s + I * ↑t)).re = s / (s ^ 2 + t ^ 2) := by
  rw [one_div, inv_re]; simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
private lemma bd_nhds {z r : ℝ} (hz : |z| < r) : ∀ᶠ t in 𝓝 z, |t| < r := by
  filter_upwards [ball_mem_nhds z (sub_pos.mpr hz)] with t ht
  linarith [abs_add_le (t - z) z, (show |t - z| < r - |z| by simpa [mem_ball, Real.dist_eq] using ht), (show |t - z + z| = |t| by simp)]
private lemma ci {f : ℝ → ℝ} (h : Continuous f) {u v : ℝ} : IntervalIntegrable f volume u v := h.intervalIntegrable u v
private lemma sm (m : ℕ) : ∫ θ in 0..π / 2, sin θ ^ (2 * m) = π / 2 * ↑((2 * m).choose m) / 4 ^ m := by
  have cs (k : ℕ) : ((k : ℝ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by exact_mod_cast succ_mul_centralBinom_succ k
  suffices ∫ θ in 0..π / 2, sin θ ^ (2 * m) = π / 2 * m.centralBinom / 4 ^ m by rwa [Nat.centralBinom_eq_two_mul_choose] at this
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, integral_sin_pow, ih]; simp [sin_zero, cos_pi_div_two]
    rw [pow_succ]; field_simp; linear_combination -2 * cs m
private lemma sim (c : ℝ) (m : ℕ) {f : ℝ → ℝ} (h : ∀ θ, f θ = c * sin θ ^ (2 * m)) :
    ∫ θ in 0..π / 2, f θ = c * (π / 2 * ↑((2 * m).choose m) / 4 ^ m) := by rw [integral_congr fun θ _ => h θ, integral_const_mul, sm]
theorem wallis_integral (m : ℕ) : (2 / π) * ∫ θ in 0..π / 2, sin θ ^ (2 * m) = (choose (2 * m) m : ℝ) / 4 ^ m := by rw [sm]; field_simp [pi_ne_zero]
def P_poly (n : ℕ) (x y : ℝ) : ℝ := ∑ k ∈ range (n + 1), (n.choose k * (n + k).choose k : ℝ) * (-y) ^ k * x ^ (n - k)
private abbrev Puv (k : ℕ) (v u : ℝ) : ℝ := P_poly k (32 * S2 v) (4 * S2 u)
theorem neg_one_pow_mul_a (n : ℕ) : (-1 : ℝ) ^ n * (a n : ℝ) =
    (4 / π ^ 2) * ∫ v in 0..π / 2, ∫ u in 0..π / 2, P_poly n (32 * sin v ^ 2) (4 * sin u ^ 2) := by
  let C (k : ℕ) : ℝ := (n.choose k * (n + k).choose k : ℝ)
  let K (k : ℕ) : ℝ := π / 2 * ↑((2 * k).choose k) / 4 ^ k
  have hi (v : ℝ) : ∫ u in 0..π / 2, Puv n v u = ∑ k ∈ range (n + 1), C k * (-4) ^ k * (32 * S2 v) ^ (n - k) * K k := by
    unfold Puv P_poly; rw [integral_finsetSum fun _ _ => ci (by fun_prop)]
    exact sum_congr rfl fun k _ => sim _ k fun u => by dsimp [S2]; rw [show -(4 * sin u ^ 2) = (-4) * sin u ^ 2 by ring, mul_pow, ← pow_mul]; ring
  change _ = (4 / π ^ 2) * ∫ v in 0..π / 2, ∫ u in 0..π / 2, Puv n v u
  simp_rw [hi]; rw [integral_finsetSum fun _ _ => ci (by fun_prop)]
  unfold a; push_cast; rw [mul_sum, mul_sum]; refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := lt_succ_iff.mp (mem_range.mp hk)
  rw [sim (C k * (-4) ^ k * 32 ^ (n - k) * K k) (n - k) fun v => by dsimp [S2]; rw [mul_pow, ← pow_mul]; ring, show 2 * n - 2 * k = 2 * (n - k) by omega]
  have hp : ((-4 : ℝ) ^ k / 4 ^ k) * (32 ^ (n - k) / 4 ^ (n - k)) = (-1 : ℝ) ^ n * (-8) ^ (n - k) := by
    rw [← div_pow, ← div_pow, show (-4 : ℝ) / 4 = -1 by norm_num, show (32 : ℝ) / 4 = 8 by norm_num]
    nth_rw 2 [show n = k + (n - k) by omega]; rw [pow_add, show (-8 : ℝ) = (-1) * 8 by ring, mul_pow]
    linear_combination (-1 : ℝ) ^ k * 8 ^ (n - k) * (show (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) = 1 by rw [← mul_pow]; norm_num).symm
  dsimp [K]; rw [show (-1 : ℝ) ^ n * (↑(n.choose k) * ↑((n + k).choose k) * ↑((2 * k).choose k) * ↑((2 * (n - k)).choose (n - k)) * (-8) ^ (n - k)) =
    C k * ↑((2 * k).choose k) * ↑((2 * (n - k)).choose (n - k)) * (((-4 : ℝ) ^ k / 4 ^ k) * (32 ^ (n - k) / 4 ^ (n - k))) by rw [hp]; dsimp [C]; ring]
  field_simp [pi_ne_zero]; ring
private lemma pc_sn (n k : ℕ) (hk : k ≤ n) : (n + 1 - k) * pc (n + 1) k = (n + k + 1) * pc n k := by
  have h1 := (choose_mul_succ_eq n k).symm
  have h2 := (choose_mul_succ_eq (n + k) k).symm; rw [show n + k + 1 - k = n + 1 by omega] at h2
  refine Nat.mul_right_cancel (by omega : 0 < n + 1) ?_
  calc _ = ((n + 1).choose k * (n + 1 - k)) * ((n + k + 1).choose k * (n + 1)) := by dsimp [pc]; rw [show n + 1 + k = n + k + 1 by omega]; ring
    _ = _ := by rw [h1, h2]; dsimp [pc]; ring
private lemma pc_sk (m j : ℕ) : (j + 1) ^ 2 * pc m (j + 1) = (m - j) * (m + j + 1) * pc m j := by
  have h2 : (m + (j + 1)).choose (j + 1) * (j + 1) = (m + j).choose j * (m + j + 1) := by
    rw [show m + (j + 1) = m + j + 1 by omega]; exact (choose_succ_right_eq _ _).trans (choose_mul_succ_eq _ _).symm
  calc _ = (m.choose (j + 1) * (j + 1)) * ((m + (j + 1)).choose (j + 1) * (j + 1)) := by dsimp [pc]; ring
    _ = _ := by rw [choose_succ_right_eq, h2]; dsimp [pc]; ring
private lemma pc_rec (n k : ℕ) (hk : k ≤ n + 2) : (n + 2) * pc (n + 2) k + (n + 1) * pc n k =
    (2 * n + 3) * (pc (n + 1) k + if 1 ≤ k then 2 * pc (n + 1) (k - 1) else 0) := by
  by_cases hk0 : k = 0; · subst hk0; simp [pc]; ring
  by_cases hk2 : k = n + 2
  · subst hk2; have h := succ_mul_centralBinom_succ (n + 1)
    simp [pc, choose_eq_zero_of_lt (by omega : n < n + 2), centralBinom] at h ⊢
    rw [show n + 2 + (n + 2) = 2 * (n + 1 + 1) by omega, show n + 1 + (n + 1) = 2 * (n + 1) by omega]; linarith
  by_cases hk1 : k = n + 1
  · subst hk1; have hA := pc_sn (n + 1) (n + 1) le_rfl; have hB := pc_sk (n + 1) n
    rw [show n + 1 + 1 - (n + 1) = 1 by omega, one_mul, show n + 1 + (n + 1) + 1 = 2 * n + 3 by omega] at hA
    rw [show n + 1 - n = 1 by omega, one_mul, show n + 1 + n + 1 = 2 * (n + 1) by omega] at hB
    have hB' : (n + 1) * pc (n + 1) (n + 1) = 2 * pc (n + 1) n := Nat.mul_left_cancel (by omega : 0 < n + 1) (by linarith)
    simp [pc] at hA hB' ⊢; rw [hA, ← hB']; ring
  let j := k - 1; have hj : k = j + 1 := by omega
  have hA1 := pc_sn n k (by omega); have hA2 := pc_sn (n + 1) k (by omega); have hB := pc_sk (n + 1) j
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + k + 1 = n + k + 2 by omega] at hA2
  rw [← hj, show n + 1 - j = n + 2 - k by omega, show n + 1 + j + 1 = n + k + 1 by omega] at hB
  simp only [show 1 ≤ k by omega, if_true]; zify [show k ≤ n + 1 by omega, show k ≤ n + 2 by omega] at hA1 hA2 hB
  exact_mod_cast mul_left_cancel₀ (mul_ne_zero (by omega) (by omega) : ((n : ℤ) + 2 - k) * (n + k + 1) ≠ 0)
    (show ((n : ℤ) + 2 - k) * (n + k + 1) * (((n : ℤ) + 2) * pc (n + 2) k + (n + 1) * pc n k) =
      ((n : ℤ) + 2 - k) * (n + k + 1) * ((2 * n + 3) * (pc (n + 1) k + 2 * pc (n + 1) j)) by
      dsimp [pc] at hA1 hA2 hB ⊢; linear_combination ((n : ℤ) + 2) * (n + k + 1) * hA2 - (n + 1) * (n + 2 - k) * hA1 + 2 * (2 * n + 3) * hB)
private lemma P_rec (n : ℕ) (x y : ℝ) : ((n : ℝ) + 2) * P_poly (n + 2) x y =
    (2 * n + 3) * (x - 2 * y) * P_poly (n + 1) x y - (n + 1) * x ^ 2 * P_poly n x y := by
  let S := range (n + 3)
  have hP (m : ℕ) (hm : m ≤ n + 2) : x ^ (n + 2 - m) * P_poly m x y = ∑ k ∈ S, ↑(pc m k) * (-y) ^ k * x ^ (n + 2 - k) := by
    rw [← sum_subset (range_mono (by omega : m + 1 ≤ n + 3))]
    · unfold P_poly; rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
      dsimp [pc]; push_cast; rw [show n + 2 - k = (n + 2 - m) + (m - k) by have := lt_succ_iff.mp (mem_range.mp hk); omega, pow_add]; ring
    · intro k _ hk; simp [pc, choose_eq_zero_of_lt (by simp at hk; omega : m < k)]
  have hy : (-2 * y) * P_poly (n + 1) x y = ∑ k ∈ S, ((if 1 ≤ k then 2 * pc (n + 1) (k - 1) else 0 : ℕ) : ℝ) * (-y) ^ k * x ^ (n + 2 - k) := by
    rw [show S = range (n + 2 + 1) from rfl, sum_range_succ', if_neg (by omega : ¬ 1 ≤ 0)]; simp only [Nat.cast_zero, zero_mul, add_zero]
    unfold P_poly; rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [show n + 2 - (j + 1) = n + 1 - j by omega, pow_succ, pc]; ring
  have h2 := hP (n + 2) le_rfl; have h1 := hP (n + 1) (by omega); have h0 := hP n (by omega)
  simp only [Nat.sub_self, pow_zero, one_mul, show n + 2 - (n + 1) = 1 by omega, pow_one, show n + 2 - n = 2 by omega] at h2 h1 h0
  suffices ((n : ℝ) + 2) * P_poly (n + 2) x y + (n + 1) * x ^ 2 * P_poly n x y = (2 * n + 3) * (x - 2 * y) * P_poly (n + 1) x y by linarith
  rw [h2, mul_assoc, h0, show (2 * (n : ℝ) + 3) * (x - 2 * y) * P_poly (n + 1) x y = (2 * n + 3) * (x * P_poly (n + 1) x y + (-2 * y) * P_poly (n + 1) x y) by ring,
    h1, hy, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun k hk => by
    have hr : ((n : ℝ) + 2) * ↑(pc (n + 2) k) + (n + 1) * ↑(pc n k) =
        (2 * n + 3) * (↑(pc (n + 1) k) + ↑(if 1 ≤ k then 2 * pc (n + 1) (k - 1) else 0)) := by
      exact_mod_cast pc_rec n k (lt_succ_iff.mp (mem_range.mp hk))
    linear_combination hr * (-y) ^ k * x ^ (n + 2 - k)
private lemma lb_sq {x y : ℝ} (hy0 : 0 ≤ y) : lb x y ^ 2 = ↑(4 * y * (y - x)) := by
  unfold lb; split_ifs with h
  · rw [mul_pow, I_sq, neg_one_mul, ← ofReal_pow, r1, rs (mul_nonneg hy0 (sub_nonneg.mpr h)), ← ofReal_neg]; congr 1; ring
  · rw [← ofReal_pow, r2, rs (mul_nonneg hy0 (by linarith))]
private lemma Lint_rec (n : ℕ) {x y : ℝ} (hy0 : 0 ≤ y) :
    ((n : ℂ) + 2) * Lint (n + 2) x y = (2 * n + 3) * ↑(x - 2 * y) * Lint (n + 1) x y - (n + 1) * ↑x ^ 2 * Lint n x y := by
  let α : ℂ := ↑(x - 2 * y); let β := lb x y; let w := W x y
  let c0 : ℂ := (n : ℂ) + 2; let c1 : ℂ := (2 * n + 3) * α; let c2 : ℂ := (n + 1) * ↑x ^ 2
  have hdisc : α ^ 2 - β ^ 2 = ↑x ^ 2 := by dsimp [α, β]; rw [lb_sq hy0]; push_cast; ring
  have hd (φ : ℝ) : HasDerivAt (fun t => β * (w t ^ (n + 1) * ((sin t : ℝ) : ℂ))) (c0 * w φ ^ (n + 2) - c1 * w φ ^ (n + 1) + c2 * w φ ^ n) φ := by
    have hc : HasDerivAt (fun t : ℝ => ((cos t : ℝ) : ℂ)) (-((sin φ : ℝ) : ℂ)) φ := (hasDerivAt_cos φ).ofReal_comp.congr_deriv (by simp)
    have hs : HasDerivAt (fun t : ℝ => ((sin t : ℝ) : ℂ)) ((cos φ : ℝ) : ℂ) φ := (hasDerivAt_sin φ).ofReal_comp
    refine (((((hc.const_mul β).const_add α : HasDerivAt w _ φ).pow (n + 1)).mul hs).const_mul β).congr_deriv ?_
    have hbc : β * ↑(cos φ) = w φ - α := by dsimp [w, W, α, β]; ring
    have hbs : β ^ 2 * ↑(sin φ) ^ 2 = (β ^ 2 - α ^ 2) + 2 * α * w φ - w φ ^ 2 := by
      rw [show ((sin φ : ℝ) : ℂ) ^ 2 = 1 - ↑(cos φ) ^ 2 by linear_combination (by exact_mod_cast sin_sq_add_cos_sq φ : ((sin φ : ℝ) : ℂ) ^ 2 + ↑(cos φ) ^ 2 = 1)]
      linear_combination -(β * ↑(cos φ) + (w φ - α)) * hbc
    dsimp [c0, c1, c2]; simp only [Nat.cast_add, Nat.cast_one]
    linear_combination -((n : ℂ) + 1) * w φ ^ n * hbs + w φ ^ (n + 1) * hbc + ((n : ℂ) + 1) * w φ ^ n * hdisc
  have hi (k : ℕ) (c : ℂ) := ((by dsimp [w, W]; fun_prop : Continuous fun φ => w φ ^ k).const_mul c).intervalIntegrable (μ := volume) 0 π
  have hint : ∫ φ in 0..π, c0 * w φ ^ (n + 2) - c1 * w φ ^ (n + 1) + c2 * w φ ^ n = 0 := by
    simpa using integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ) (((hi (n + 2) c0).sub (hi (n + 1) c1)).add (hi n c2))
  rw [integral_add ((hi (n + 2) c0).sub (hi (n + 1) c1)) (hi n c2), integral_sub (hi (n + 2) c0) (hi (n + 1) c1),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hs := congrArg ((1 / (π : ℂ)) * ·) hint; dsimp [Lint, c0, c1, c2, w, α, β] at hs ⊢; linear_combination hs
private lemma P_eq_Lint (n : ℕ) {x y : ℝ} (hy0 : 0 ≤ y) : ↑(P_poly n x y) = Lint n x y := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  induction n using Nat.strong_induction_on with
  | _ n ih => match n with
    | 0 => rw [show P_poly 0 x y = 1 by simp [P_poly]]; simp only [Lint, pow_zero, integral_const, sub_zero, real_smul, ofReal_one]; field_simp [hpi]
    | 1 =>
      rw [show P_poly 1 x y = x - 2 * y by simp [P_poly, sum_range_succ]; ring]; dsimp [Lint, W]; simp only [pow_one]
      rw [integral_add intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_const, integral_const_mul,
        intervalIntegral.integral_ofReal, integral_cos, sin_pi, sin_zero, sub_self, ofReal_zero, mul_zero, add_zero, sub_zero, real_smul]; field_simp [hpi]
    | n + 2 =>
      have hPr : ((n : ℂ) + 2) * ↑(P_poly (n + 2) x y) = (2 * n + 3) * ↑(x - 2 * y) * ↑(P_poly (n + 1) x y) -
          (n + 1) * ↑x ^ 2 * ↑(P_poly n x y) := by exact_mod_cast P_rec n x y
      rw [ih (n + 1) (by omega), ih n (by omega)] at hPr
      exact mul_left_cancel₀ (by exact_mod_cast (by omega : n + 2 ≠ 0) : ((n : ℂ) + 2) ≠ 0) (hPr.trans (Lint_rec n hy0).symm)
private lemma sqy {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (_ : x < y) : r2 x y ≤ 2 * y := by
  dsimp [r2]; linarith [(sqrt_le_sqrt (by nlinarith : y * (y - x) ≤ y ^ 2)).trans_eq (sqrt_sq hy0)]
private lemma iac {p q : ℝ} (h1 : 0 < p - q) (h2 : 0 < p + q) : ∫ φ in 0..π, 1 / (p + q * cos φ) = π / √(p ^ 2 - q ^ 2) := by
  let s := √(p ^ 2 - q ^ 2); let c := √((p - q) / (p + q))
  have hs : 0 < s := sqrt_pos.mpr (by nlinarith); have hc : 0 < c := sqrt_pos.mpr (div_pos h1 h2)
  have hcsq : c ^ 2 = (p - q) / (p + q) := sq_sqrt (div_pos h1 h2).le
  have hdp (φ : ℝ) : 0 < p + q * cos φ := by by_cases hq : 0 ≤ q <;> nlinarith [neg_one_le_cos φ, cos_le_one φ]
  have hgc : Continuous (fun φ => 1 / (p + q * cos φ)) := continuous_const.div (by fun_prop) fun φ => (hdp φ).ne'
  have hGd (φ : ℝ) (hφ : φ ∈ Set.Ico 0 π) : HasDerivAt (fun t => 2 / s * arctan (c * tan (t / 2))) (1 / (p + q * cos φ)) φ := by
    have hc2 : cos (φ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2]⟩).ne'
    refine (((hasDerivAt_arctan _).comp φ (((hasDerivAt_tan hc2).comp φ ((hasDerivAt_id φ).div_const 2)).const_mul c)).const_mul (2 / s)).congr_deriv ?_
    have hcs : c * (p + q) = s := by nlinarith [mul_pos hc h2, show (c * (p + q)) ^ 2 = s ^ 2 by rw [mul_pow, hcsq, sq_sqrt (by nlinarith : 0 ≤ p ^ 2 - q ^ 2)]; field_simp [h2.ne']; ring]
    dsimp only [Function.comp_apply, id_eq]; rw [tan_eq_sin_div_cos]; field_simp [hc2, hs.ne', (hdp φ).ne', (by positivity : 1 + (c * (sin (φ / 2) / cos (φ / 2))) ^ 2 ≠ 0)]
    rw [show cos φ = cos (φ / 2) ^ 2 - sin (φ / 2) ^ 2 by simpa [show 2 * (φ / 2) = φ by ring] using cos_two_mul' (φ / 2),
      show p + q * (cos (φ / 2) ^ 2 - sin (φ / 2) ^ 2) = (p + q) * (cos (φ / 2) ^ 2 + c ^ 2 * sin (φ / 2) ^ 2) by rw [hcsq]; field_simp [h2.ne']; nlinarith [sin_sq_add_cos_sq (φ / 2)], ← hcs]; ring
  have hhalf : Tendsto (· / 2) (𝓝[<] π) (𝓝[<] (π / 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (((continuous_id.div_const 2).tendsto π).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with φ hφ; exact div_lt_div_of_pos_right (show φ < π from hφ) two_pos)
  refine tendsto_nhds_unique (((continuous_primitive (fun a b => ci hgc) 0).tendsto π).mono_left nhdsWithin_le_nhds |>.congr' ?_)
    (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ((tendsto_tan_pi_div_two.comp hhalf).const_mul_atTop hc)).const_mul (2 / s))
  filter_upwards [Ico_mem_nhdsLT pi_pos] with b hb
  have h := integral_eq_sub_of_hasDerivAt (fun φ hφ => hGd φ ⟨(Set.uIcc_of_le hb.1 ▸ hφ).1, lt_of_le_of_lt (Set.uIcc_of_le hb.1 ▸ hφ).2 hb.2⟩) (ci hgc)
  simp only [zero_div, tan_zero, mul_zero, arctan_zero, sub_zero] at h; exact h.trans (by ring)
private lemma ex1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {F : ℕ → ℝ → E} {f : ℝ → E} {M : ℕ → ℝ}
    (hc : ∀ k, Continuous (F k)) (hb : ∀ k t, ‖F k t‖ ≤ M k) (hs : Summable M) (hg : ∀ t, HasSum (fun k => F k t) (f t)) :
    HasSum (fun k => ∫ t in a..b, F k t) (∫ t in a..b, f t) :=
  hasSum_integral_of_dominated_convergence (μ := volume) (a := a) (b := b) (F := F) (f := f) (fun k _ => M k)
    (fun k => (hc k).aestronglyMeasurable) (fun k => Eventually.of_forall fun t _ => hb k t)
    (Eventually.of_forall fun _ _ => hs) intervalIntegrable_const (Eventually.of_forall fun t _ => hg t)
private lemma ex2D {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {M : ℕ → ℝ} (hc : ∀ k, Continuous (Function.uncurry (F k)))
    (hb : ∀ k v u, |F k v u| ≤ M k) (hs : Summable M) (hg : ∀ v u, HasSum (fun k => F k v u) (G v u)) :
    HasSum (fun k => ∫ v in 0..π / 2, ∫ u in 0..π / 2, F k v u) (∫ v in 0..π / 2, ∫ u in 0..π / 2, G v u) :=
  ex1D (fun k => continuous_parametric_intervalIntegral_of_continuous' (hc k) _ _)
    (fun k v => norm_integral_le_of_norm_le_const fun u _ => hb k v u) (hs.mul_right _)
    fun v => ex1D (fun k => (hc k).comp (continuous_const.prodMk continuous_id)) (hb · v) hs (hg v)
private abbrev a_ (n : ℕ) : ℝ := (-1 : ℝ) ^ n * (a n : ℝ)
private lemma sdmaj {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Summable (fun k : ℕ => 32 * (k : ℝ) * r ^ (k - 1)) :=
  (summable_nat_add_iff 1).mp ((((hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rwa [Real.norm_of_nonneg h0.le])).summable.comp_injective
    Nat.succ_injective).mul_left (32 * r⁻¹)).congr fun _ => by simp only [Nat.add_sub_cancel, Function.comp_apply, pow_succ]; field_simp [h0.ne'])
private lemma dmaj_bd {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 32 ^ k) {t r : ℝ} (ht : |t| ≤ r / 32) (k : ℕ) :
    ‖(k : ℝ) * c k * t ^ (k - 1)‖ ≤ 32 * (k : ℝ) * r ^ (k - 1) := by
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
  cases k with | zero => simp | succ k =>
    simp only [Nat.add_sub_cancel]
    calc ((k + 1 : ℕ) : ℝ) * |c (k + 1)| * |t| ^ k ≤ ((k + 1 : ℕ) : ℝ) * 32 ^ (k + 1) * (r / 32) ^ k := by gcongr; exact hc (k + 1)
      _ = _ := by rw [pow_succ, div_pow]; field_simp [(by norm_num : (32 : ℝ) ^ k ≠ 0)]
private lemma hd_ps {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 32 ^ k) {z : ℝ} (hz : |z| < 1 / 35) :
    HasDerivAt (fun t : ℝ => ∑' k : ℕ, c k * t ^ k) (∑' k : ℕ, (k : ℝ) * c k * z ^ (k - 1)) z :=
  hasDerivAt_tsum_of_isPreconnected (g := fun k t => c k * t ^ k) (g' := fun k t => (k : ℝ) * c k * t ^ (k - 1))
    (sdmaj (r := 32 / 35) (by norm_num) (by norm_num)) isOpen_ball (convex_ball 0 (1 / 35)).isPreconnected
    (fun k t _ => ((hasDerivAt_pow k t).const_mul (c k)).congr_deriv (by ring))
    (fun k t ht => dmaj_bd hc (by linarith [show |t| < 1 / 35 by simpa [mem_ball, Real.dist_eq] using ht]) k)
    (mem_ball_self (by norm_num)) (summable_of_ne_finset_zero (s := {0}) fun k hk => by simp [zero_pow (notMem_singleton.mp hk)])
    (by simpa [mem_ball, Real.dist_eq] using hz)
private lemma hasSum_k_mul {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 32 ^ k) {z : ℝ} (hz : |z| < 1 / 35) :
    HasSum (fun k : ℕ => (k : ℝ) * c k * z ^ k) (z * ∑' k : ℕ, (k : ℝ) * c k * z ^ (k - 1)) :=
  ((Summable.of_norm_bounded (sdmaj (r := 32 / 35) (by norm_num) (by norm_num)) (dmaj_bd hc (by linarith))).hasSum.mul_left z).congr_fun
    fun k => by cases k with | zero => simp | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
private lemma lw_le {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 32) (hy0 : 0 ≤ y) (hy : y ≤ 4) (φ : ℝ) : ‖W x y φ‖ ≤ 32 := by
  dsimp [W, lb]; split_ifs with h
  · let u : ℂ := ↑(x - 2 * y) + I * ↑(r1 x y) * ↑(cos φ); have hnn := mul_nonneg hy0 (sub_nonneg.mpr h)
    have hns : normSq u = (x - 2 * y) ^ 2 + (r1 x y * cos φ) ^ 2 := by
      dsimp [u]; simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
    have hsq : ‖u‖ ^ 2 ≤ 32 ^ 2 := by rw [← normSq_eq_norm_sq, hns, mul_pow, r1, rs hnn]; nlinarith [cos_sq_le_one φ, hnn]
    nlinarith [norm_nonneg u]
  · have hs := sqy hx0 hy0 (lt_of_not_ge h); have hr : 0 ≤ r2 x y := by dsimp [r2]; positivity
    rw [← ofReal_mul, ← ofReal_add, norm_real, norm_eq_abs]
    linarith [abs_add_le (x - 2 * y) (r2 x y * cos φ), show |x - 2 * y| = 2 * y - x by rw [abs_of_nonpos (by linarith)]; ring,
      show |r2 x y * cos φ| ≤ 2 * y by rw [abs_mul, abs_of_nonneg hr]; nlinarith [abs_cos_le_one φ]]
theorem abs_P_poly_le (n : ℕ) {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 32) (hy0 : 0 ≤ y) (hy : y ≤ 4) : |P_poly n x y| ≤ 32 ^ n := by
  rw [show |P_poly n x y| = ‖Lint n x y‖ by rw [← P_eq_Lint n hy0, norm_real, norm_eq_abs], Lint, norm_mul, one_div, norm_inv, norm_real, Real.norm_of_nonneg pi_pos.le]
  have hi : ‖∫ φ in 0..π, W x y φ ^ n‖ ≤ 32 ^ n * |π - 0| :=
    norm_integral_le_of_norm_le_const fun φ _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (lw_le hx0 hx hy0 hy φ) n
  rw [sub_zero, abs_of_pos pi_pos] at hi; exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by field_simp [pi_ne_zero])
section Gen
variable {x y z : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 32) (hy0 : 0 ≤ y) (hy : y ≤ 4)
include hx0 hx hy0 hy
private lemma p_pos (_ : y ≤ x) (hz : |z| < 1 / 32) : 0 < 1 - (x - 2 * y) * z := by
  have : |(x - 2 * y) * z| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg z, (show |x - 2 * y| ≤ 32 from abs_le.mpr ⟨by linarith, by linarith⟩)]
  linarith [(abs_lt.mp this).2]
omit hx in
private lemma pq_pos (hxy : x < y) (hz : |z| < 1 / 32) :
    0 < (1 - (x - 2 * y) * z) - (-r2 x y * z) ∧ 0 < (1 - (x - 2 * y) * z) + (-r2 x y * z) ∧
      (1 - (x - 2 * y) * z) ^ 2 - (-r2 x y * z) ^ 2 = D_ x y z := by
  have hs := sqy hx0 hy0 hxy; have hr : 0 ≤ r2 x y := by dsimp [r2]; positivity
  have hle : r2 x y ≤ 2 * y - x := by dsimp [r2]; nlinarith [sq_sqrt (mul_nonneg hy0 (by linarith : 0 ≤ y - x))]
  have h1 : |((x - 2 * y) - r2 x y) * z| < 1 := by rw [abs_mul, abs_of_nonpos (by linarith)]; nlinarith [abs_nonneg z]
  have h2 : |((x - 2 * y) + r2 x y) * z| < 1 := by rw [abs_mul, abs_of_nonpos (by linarith)]; nlinarith [abs_nonneg z]
  exact ⟨by linarith [(abs_lt.mp h1).2], by linarith [(abs_lt.mp h2).2], by rw [mul_pow, neg_sq, r2, rs (mul_nonneg hy0 (by linarith))]; dsimp [D_]; ring⟩
private lemma disc_pos (hz : |z| < 1 / 32) : 0 < D_ x y z := by
  by_cases h : y ≤ x
  · have := p_pos hx0 hx hy0 hy h hz; have : 0 ≤ y * (x - y) := mul_nonneg hy0 (sub_nonneg.mpr h)
    rw [show D_ x y z = (1 - (x - 2 * y) * z) ^ 2 + 4 * y * (x - y) * z ^ 2 by dsimp [D_]; ring]; positivity
  · obtain ⟨h1, h2, hD⟩ := pq_pos hx0 hy0 hy (lt_of_not_ge h) hz; rw [← hD]; nlinarith [mul_pos h1 h2]
private lemma lres (hz : |z| < 1 / 32) : π⁻¹ * ∫ φ in 0..π, ((1 : ℂ) / (1 - W x y φ * ↑z)).re = 1 / √(D_ x y z) := by
  let p := 1 - (x - 2 * y) * z; dsimp [W, lb]; split_ifs with h
  · let r := -r1 x y * z; have hp : 0 < p := p_pos hx0 hx hy0 hy h hz; let d := fun φ => p ^ 2 + r ^ 2 * cos φ ^ 2
    let P := p ^ 2 + r ^ 2 / 2; let Q := r ^ 2 / 2
    have hD : p ^ 2 + r ^ 2 = D_ x y z := by dsimp [r, r1, p, D_]; rw [mul_pow, neg_sq, rs (mul_nonneg hy0 (sub_nonneg.mpr h))]; ring
    have hre (φ : ℝ) : ((1 : ℂ) / (1 - (↑(x - 2 * y) + I * ↑(r1 x y) * ↑(cos φ)) * ↑z)).re = p / d φ := by
      rw [show (1 : ℂ) - _ = ↑p + I * ↑(r * cos φ) by dsimp [p, r]; push_cast; ring, cbr]; dsimp [d]; ring
    have hc1 : Continuous (p / d ·) := continuous_const.div (by dsimp [d]; fun_prop) fun _ => by dsimp [d]; positivity
    have hev : ∫ φ in 0..π, p / d φ = 2 * p * ∫ φ in 0..π / 2, 1 / (P + Q * cos (2 * φ)) := by
      have hm := integral_comp_sub_left (p / d ·) π (a := 0) (b := π / 2)
      rw [show ∫ φ in 0..π / 2, p / d (π - φ) = ∫ φ in 0..π / 2, p / d φ from integral_congr fun φ _ => by dsimp [d]; rw [cos_pi_sub]; ring, sub_zero, show π - π / 2 = π / 2 by ring] at hm
      rw [← integral_add_adjacent_intervals (ci hc1) (ci hc1), ← hm, ← two_mul, show (p / d ·) = fun φ => p * (1 / (P + Q * cos (2 * φ))) from funext fun φ => by dsimp [d, P, Q]; rw [cos_two_mul, mul_one_div]; congr 1; ring, integral_const_mul, mul_assoc]
    have hsub := integral_comp_mul_left (fun θ => 1 / (P + Q * cos θ)) (a := 0) (b := π / 2) (c := (2 : ℝ)) (by norm_num)
    rw [mul_zero, show (2 : ℝ) * (π / 2) = π by ring] at hsub
    have hgi := iac (p := P) (q := Q) (by dsimp [P, Q]; linarith [sq_pos_of_pos hp]) (by dsimp [P, Q]; positivity)
    rw [show P ^ 2 - Q ^ 2 = p ^ 2 * (p ^ 2 + r ^ 2) by dsimp [P, Q]; ring, sqrt_mul (sq_nonneg p), sqrt_sq hp.le] at hgi
    simp_rw [hre]; rw [hev, hsub, smul_eq_mul, hgi, hD]; field_simp [hp.ne', pi_ne_zero]
  · have hs : ∫ φ in 0..π, ((1 : ℂ) / (1 - (↑(x - 2 * y) + ↑(r2 x y) * ↑(cos φ)) * ↑z)).re = ∫ φ in 0..π, 1 / (p + (-r2 x y * z) * cos φ) :=
      integral_congr fun φ _ => by rw [show (1 : ℂ) / _ = ↑(1 / (p + (-r2 x y * z) * cos φ)) by push_cast; congr 1; dsimp [p]; push_cast; ring, ofReal_re]
    obtain ⟨h1, h2, hD⟩ := pq_pos hx0 hy0 hy (lt_of_not_ge h) hz; rw [hs, iac h1 h2, hD]; field_simp [pi_ne_zero]
private lemma hP_lt (hz : |z| < 1 / 32) : HasSum (fun n : ℕ => P_poly n x y * z ^ n) (1 / √(D_ x y z)) := by
  have hlt : 32 * |z| < 1 := by linarith
  have hwb (φ : ℝ) : ‖W x y φ * ↑z‖ ≤ 32 * |z| := by rw [norm_mul, norm_real, norm_eq_abs]; exact mul_le_mul_of_nonneg_right (lw_le hx0 hx hy0 hy φ) (abs_nonneg z)
  have hwlt (φ : ℝ) : ‖W x y φ * ↑z‖ < 1 := lt_of_le_of_lt (hwb φ) hlt
  have hcs := (ex1D (a := 0) (b := π) (F := fun n φ => (W x y φ * ↑z) ^ n) (f := fun φ => (1 : ℂ) / (1 - W x y φ * ↑z))
    (fun _ => by dsimp [W]; fun_prop) (fun n φ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hwb φ) n)
    (summable_geometric_of_lt_one (by positivity) hlt) fun φ => by simpa [one_div] using hasSum_geometric_of_norm_lt_one (hwlt φ)).mul_left (1 / (π : ℂ))
  have ht (n : ℕ) : (1 / (π : ℂ)) * ∫ φ in 0..π, (W x y φ * ↑z) ^ n = ↑(P_poly n x y * z ^ n) := by
    rw [show (fun φ => (W x y φ * ↑z) ^ n) = fun φ => W x y φ ^ n * ↑z ^ n by ext φ; rw [mul_pow], integral_mul_const, ← mul_assoc]
    change Lint n x y * ↑z ^ n = _; rw [← P_eq_Lint n hy0]; push_cast; rfl
  simp_rw [ht] at hcs; have hre := reCLM.hasSum hcs
  have hfc : Continuous (fun φ => (1 : ℂ) / (1 - W x y φ * ↑z)) := continuous_const.div (by dsimp [W]; fun_prop) fun φ h => by linarith [hwlt φ, show ‖W x y φ * ↑z‖ = 1 by rw [← sub_eq_zero.mp h, norm_one]]
  have hrv : reCLM ((1 / (π : ℂ)) * ∫ φ in 0..π, (1 : ℂ) / (1 - W x y φ * ↑z)) = 1 / √(D_ x y z) := by
    rw [show (1 / (π : ℂ)) = ↑(π⁻¹) by push_cast; simp, reCLM_apply, re_ofReal_mul, ← reCLM_apply, ← reCLM.intervalIntegral_comp_comm (hfc.intervalIntegrable _ _)]; exact lres hx0 hx hy0 hy hz
  rw [hrv] at hre; simpa only [reCLM_apply, ofReal_re] using hre
theorem hasSum_P_poly (hz : |z| ≤ 1 / 36) : HasSum (fun n : ℕ => P_poly n x y * z ^ n) (1 / √((1 - x * z) ^ 2 + 4 * y * z)) := hP_lt hx0 hx hy0 hy (by linarith)
theorem hasSum_P_poly_weighted (hz : |z| ≤ 1 / 36) :
    HasSum (fun n : ℕ => (4 * (n : ℝ) + 1) * P_poly n x y * z ^ n)
      ((1 + 2 * x * z - 3 * (x * z) ^ 2 - 4 * y * z) / (((1 - x * z) ^ 2 + 4 * y * z) * √((1 - x * z) ^ 2 + 4 * y * z))) := by
  let D := D_ x y; have hDp : 0 < D z := disc_pos hx0 hx hy0 hy (by linarith); have hsp : 0 < √(D z) := sqrt_pos.mpr hDp
  have h1 := hd_ps (fun n => abs_P_poly_le n hx0 hx hy0 hy) (by linarith : |z| < 1 / 35)
  have heq : (fun t => ∑' n : ℕ, P_poly n x y * t ^ n) =ᶠ[𝓝 z] fun t => 1 / √(D t) := by
    filter_upwards [bd_nhds (by linarith : |z| < 1 / 35)] with t ht; exact (hP_lt hx0 hx hy0 hy (by linarith)).tsum_eq
  have hGd : HasDerivAt (fun t => 1 / √(D t)) ((x * (1 - x * z) - 2 * y) / (D z * √(D z))) z := by
    have hdD : HasDerivAt D (2 * (1 - x * z) * (-x) + 4 * y) z :=
      ((((hasDerivAt_const z 1).sub ((hasDerivAt_id z).const_mul x)).pow 2).add ((hasDerivAt_id z).const_mul (4 * y))).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    refine ((hasDerivAt_const z 1).div (hdD.sqrt hDp.ne') hsp.ne').congr_deriv ?_; field_simp [hDp.ne', hsp.ne']; rw [sq_sqrt hDp.le]; ring
  have hsn := hasSum_k_mul (fun n => abs_P_poly_le n hx0 hx hy0 hy) (z := z) (by linarith)
  rw [(h1.congr_of_eventuallyEq heq.symm).unique hGd] at hsn
  change HasSum _ ((1 + 2 * x * z - 3 * (x * z) ^ 2 - 4 * y * z) / (D z * √(D z)))
  rw [← show 4 * (z * ((x * (1 - x * z) - 2 * y) / (D z * √(D z)))) + 1 / √(D z) = (1 + 2 * x * z - 3 * (x * z) ^ 2 - 4 * y * z) / (D z * √(D z)) by
    field_simp [hDp.ne', hsp.ne']; dsimp [D, D_]; ring]
  exact ((hsn.mul_left 4).add (hasSum_P_poly hx0 hx hy0 hy hz)).congr_fun fun _ => by ring
end Gen
private lemma P_bd (k : ℕ) (v u : ℝ) : |Puv k v u| ≤ 32 ^ k := abs_P_poly_le k (xm v).1 (xm v).2 (ym u).1 (ym u).2
noncomputable def I2D (z : ℝ) : ℝ :=
  (4 / π ^ 2) * ∫ v in 0..π / 2, ∫ u in 0..π / 2, 1 / √((1 - 32 * z * sin v ^ 2) ^ 2 + 16 * z * sin u ^ 2)
private abbrev Jk (v u : ℝ) : ℝ := let t := 2 / 3 * S2 v; let s := 1 / 3 * S2 u; let d := (1 - t) ^ 2 + s; (1 + 2 * t - 3 * t ^ 2 - s) / (d * √d)
noncomputable def J2D_target : ℝ := (4 / π ^ 2) * ∫ v in 0..π / 2, ∫ u in 0..π / 2, Jk v u
private lemma hsu_lt {z : ℝ} (hz : |z| < 1 / 32) : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (a k : ℝ) * z ^ k) (I2D z) :=
  ((ex2D (F := fun k v u => Puv k v u * z ^ k) (G := fun v u => 1 / √((1 - 32 * z * S2 v) ^ 2 + 16 * z * S2 u))
    (fun _ => by dsimp [Function.uncurry, Puv, P_poly]; fun_prop)
    (fun k v u => by rw [abs_mul, abs_pow, mul_pow]; exact mul_le_mul_of_nonneg_right (P_bd k v u) (by positivity))
    (summable_geometric_of_lt_one (by positivity) (by linarith))
    (fun v u => by have h := hP_lt (xm v).1 (xm v).2 (ym u).1 (ym u).2 hz; rwa [show D_ (32 * S2 v) (4 * S2 u) z = (1 - 32 * z * S2 v) ^ 2 + 16 * z * S2 u by dsimp [D_]; ring] at h)).mul_left (4 / π ^ 2)).congr_fun
    fun k => by rw [neg_one_pow_mul_a k]; dsimp [Puv, S2]; simp_rw [integral_mul_const]; ring
theorem hasSum_unweighted (z : ℝ) (hz : |z| ≤ 1 / 36) : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (a k : ℝ) * z ^ k) (I2D z) := hsu_lt (by linarith)
private lemma abs_a_le (n : ℕ) : |a_ n| ≤ 32 ^ n := by
  rw [a_, neg_one_pow_mul_a n, abs_mul, abs_of_nonneg (by positivity)]
  have hbd : ‖∫ v in 0..π / 2, ∫ u in 0..π / 2, Puv n v u‖ ≤ (32 ^ n * |π / 2 - 0|) * |π / 2 - 0| :=
    norm_integral_le_of_norm_le_const fun v _ => norm_integral_le_of_norm_le_const fun u _ => P_bd n v u
  rw [norm_eq_abs, sub_zero, show |π / 2| = π / 2 from abs_of_pos (half_pos pi_pos)] at hbd
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by field_simp [pi_ne_zero]; ring)
theorem hasDerivAt_I2D {z : ℝ} (hz : |z| < 1 / 35) : HasDerivAt I2D (∑' k : ℕ, (k : ℝ) * ((-1 : ℝ) ^ k * (a k : ℝ)) * z ^ (k - 1)) z :=
  (hd_ps abs_a_le hz).congr_of_eventuallyEq (by filter_upwards [bd_nhds hz] with t ht; exact (hsu_lt (by linarith)).tsum_eq.symm)
theorem hasSum_weighted_target : HasSum (fun k : ℕ => (4 * (k : ℝ) + 1) * (a k : ℝ) / (-48 : ℝ) ^ k) J2D_target := by
  let F := fun (k : ℕ) (v u : ℝ) => (4 * (k : ℝ) + 1) * Puv k v u * (1 / 48) ^ k
  have hM := (((hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)).summable.mul_left 4).add
    (summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num))).congr (g := fun k : ℕ => (4 * (k : ℝ) + 1) * (2 / 3) ^ k) fun _ => by ring
  have hb (k : ℕ) (v u : ℝ) : |F k v u| ≤ (4 * (k : ℝ) + 1) * (2 / 3) ^ k := by
    dsimp [F]; rw [abs_mul, abs_mul, abs_pow, show |(1 / 48 : ℝ)| = 1 / 48 by norm_num, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * k + 1)]
    calc _ ≤ (4 * (k : ℝ) + 1) * 32 ^ k * (1 / 48 : ℝ) ^ k := by gcongr; exact P_bd k v u
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  refine ((ex2D (F := F) (G := Jk) (fun _ => by dsimp [Function.uncurry, F, Puv, P_poly]; fun_prop) hb hM
    (fun v u => by
      have h := hasSum_P_poly_weighted (xm v).1 (xm v).2 (ym u).1 (ym u).2 (z := 1 / 48) (by norm_num)
      dsimp [Jk]; rwa [show 2 * (32 * S2 v) * (1 / 48 : ℝ) = 2 * (32 * S2 v * (1 / 48)) by ring,
        show 32 * S2 v * (1 / 48 : ℝ) = 2 / 3 * S2 v by ring, show 4 * (4 * S2 u) * (1 / 48 : ℝ) = 1 / 3 * S2 u by ring] at h)).mul_left (4 / π ^ 2)).congr_fun fun k => ?_
  rw [show ∫ v in 0..π / 2, ∫ u in 0..π / 2, F k v u = ((4 * (k : ℝ) + 1) * (1 / 48) ^ k) * ∫ v in 0..π / 2, ∫ u in 0..π / 2, Puv k v u by
    simp_rw [← integral_const_mul]; exact integral_congr fun v _ => integral_congr fun u _ => by dsimp [F]; ring,
    div_eq_mul_inv, ← n48 k, show (4 * (k : ℝ) + 1) * (a k : ℝ) * ((-1) ^ k * (1 / 48) ^ k) = (4 * k + 1) * ((-1) ^ k * a k) * (1 / 48) ^ k by ring,
    neg_one_pow_mul_a k]; dsimp [Puv, S2]; ring
theorem I2D_plus_deriv_eq_J2D : I2D (1 / 48) + (1 / 12) * deriv I2D (1 / 48) = J2D_target := by
  have h2 : HasSum (fun k : ℕ => 4 * (k : ℝ) * ((-1 : ℝ) ^ k * (a k : ℝ)) * (1 / 48 : ℝ) ^ k) ((1 / 12) * deriv I2D (1 / 48)) := by
    rw [(hasDerivAt_I2D (z := 1 / 48) (by norm_num)).deriv, show (1 / 12 : ℝ) * _ = 4 * ((1 / 48) * _) by ring]
    exact ((hasSum_k_mul abs_a_le (z := 1 / 48) (by norm_num)).mul_left 4).congr_fun fun _ => by ring
  exact (((hasSum_unweighted (1 / 48) (by norm_num)).add h2).congr_fun fun k => by rw [div_eq_mul_inv, ← n48 k]; ring).unique hasSum_weighted_target
theorem tendsto_main_of_J2D (hJ : J2D_target = √(72 + 42 * √3) / π) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, (4 * (k : ℝ) + 1) * (a k : ℝ) / (-48 : ℝ) ^ k) atTop (nhds (√(72 + 42 * √3) / π)) := by
  have h := hasSum_weighted_target; rw [hJ] at h; exact h.tendsto_sum_nat
end
end A337332Sec1

namespace Sec2EllipticODE

open Real MeasureTheory Filter Topology Set

/-! ## 1. 基本定義 -/

noncomputable def K_ell (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), 1 / √(1 - m * sin θ ^ 2)

noncomputable def E_ell (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), √(1 - m * sin θ ^ 2)

noncomputable def I2D (z : ℝ) : ℝ :=
  (4 / π ^ 2) * ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2),
    1 / √((1 - 32 * z * sin v ^ 2) ^ 2 + 16 * z * sin u ^ 2)

noncomputable def W2 (t : ℝ) : ℝ := (1 + 2 * t) * (16 * t ^ 2 - 6 * t + 1)
noncomputable def wFn (t : ℝ) : ℝ := √(W2 t)
noncomputable def XFn (t : ℝ) : ℝ := (1 - 2 * t + wFn t) / 2
noncomputable def pref (t : ℝ) : ℝ := 1 / √(XFn t)
noncomputable def YFn (t : ℝ) : ℝ := (1 - 6 * t) / XFn t
noncomputable def denURed (t : ℝ) : ℝ :=
  (1 - 2 * t + 4 * t ^ 2) * wFn t + (1 - 4 * t + 8 * t ^ 2 + 8 * t ^ 3)
noncomputable def UFn (t : ℝ) : ℝ := 2 * (1 - 4 * t) * (1 - 2 * t) ^ 2 / denURed t
noncomputable def EFn (t : ℝ) : ℝ :=
  4 * ((1 - 4 * t + 20 * t ^ 2) + (1 + 2 * t) * wFn t) / (denURed t * XFn t)
noncomputable def m_plus (t : ℝ) : ℝ := (1 - √(UFn t) + t * √(EFn t)) / 2
noncomputable def m_minus (t : ℝ) : ℝ := (1 - √(UFn t) - t * √(EFn t)) / 2
noncomputable def R (t : ℝ) : ℝ := (4 / π ^ 2) * pref t * K_ell (m_plus t) * K_ell (m_minus t)
noncomputable def theta (f : ℝ → ℝ) (t : ℝ) : ℝ := t * deriv f t

/-! ## 2. `PolyZ`・`Den`・`QF`・`BivZ` 反射エンジン -/

abbrev PolyZ := List ℤ
abbrev BivZ := List (ℕ × ℕ × PolyZ)

def evalZ (p : PolyZ) (t : ℝ) : ℝ := p.foldr (fun c acc => (c : ℝ) + t * acc) 0
def trimZ : PolyZ → PolyZ
  | [] => []
  | c :: cs => match trimZ cs with | [] => if c == 0 then [] else [c] | ts => c :: ts
def addZ : PolyZ → PolyZ → PolyZ
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: addZ p q
def negZ (p : PolyZ) : PolyZ := p.map (- ·)
def subZ (p q : PolyZ) : PolyZ := addZ p (negZ q)
def scaleZ (c : ℤ) (p : PolyZ) : PolyZ := p.map (c * ·)
def mulZ : PolyZ → PolyZ → PolyZ
  | [], _ => [] | a :: p, q => addZ (scaleZ a q) (0 :: mulZ p q)
def powZ (p : PolyZ) : ℕ → PolyZ | 0 => [1] | n + 1 => mulZ p (powZ p n)
def shiftZ : ℕ → PolyZ → PolyZ | 0, p => p | n + 1, p => 0 :: shiftZ n p
def derivAuxZ : ℕ → PolyZ → PolyZ
  | _, [] => [] | k, c :: cs => ((k : ℤ) * c) :: derivAuxZ (k + 1) cs
def derivZ : PolyZ → PolyZ | [] => [] | _ :: cs => derivAuxZ 1 cs

private def W2Z : PolyZ := [1,-4,4,32]
private def W2pZ : PolyZ := [-4,8,96]

private structure Den where
  s : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
private noncomputable def evalDen (x : Den) (t : ℝ) : ℝ :=
  (x.s : ℝ) * t ^ x.a * (1 - 2 * t) ^ x.b * (1 - 4 * t) ^ x.c * W2 t ^ x.d
private def mulFactor (p : PolyZ) (s a b c d : ℕ) : PolyZ :=
  let p := if s = 1 then p else scaleZ (s : ℤ) p
  let p := shiftZ a p
  let p := if b = 0 then p else mulZ (powZ [1,-2] b) p
  let p := if c = 0 then p else mulZ (powZ [1,-4] c) p
  if d = 0 then p else mulZ (powZ W2Z d) p

private structure QF where
  p0 : PolyZ
  p1 : PolyZ
  p2 : PolyZ
  p3 : PolyZ
  den : Den
private noncomputable def evalQF (x : QF) (t : ℝ) : ℝ :=
  (evalZ x.p0 t + evalZ x.p1 t * wFn t + (evalZ x.p2 t + evalZ x.p3 t * wFn t) * √(UFn t)) / evalDen x.den t
private def qfIsZero (x : QF) : Bool :=
  (trimZ x.p0).isEmpty && (trimZ x.p1).isEmpty && (trimZ x.p2).isEmpty && (trimZ x.p3).isEmpty
private def qfAdd (x y : QF) : QF :=
  if qfIsZero x then y else if qfIsZero y then x else
    let g := Nat.gcd x.den.s y.den.s; let sx := y.den.s / g; let sy := x.den.s / g
    let a := max x.den.a y.den.a; let b := max x.den.b y.den.b
    let c := max x.den.c y.den.c; let d := max x.den.d y.den.d
    let fx (p : PolyZ) := mulFactor p sx (a - x.den.a) (b - x.den.b) (c - x.den.c) (d - x.den.d)
    let fy (p : PolyZ) := mulFactor p sy (a - y.den.a) (b - y.den.b) (c - y.den.c) (d - y.den.d)
    ⟨trimZ (addZ (fx x.p0) (fy y.p0)), trimZ (addZ (fx x.p1) (fy y.p1)),
     trimZ (addZ (fx x.p2) (fy y.p2)), trimZ (addZ (fx x.p3) (fy y.p3)), ⟨x.den.s * sx, a, b, c, d⟩⟩
private def qfNeg (x : QF) : QF := ⟨negZ x.p0, negZ x.p1, negZ x.p2, negZ x.p3, x.den⟩
private def qfSub (x y : QF) : QF := qfAdd x (qfNeg y)
private def qfMulPoly (p : PolyZ) (x : QF) : QF :=
  if (trimZ p).isEmpty || qfIsZero x then ⟨[],[],[],[],⟨1,0,0,0,0⟩⟩
  else ⟨trimZ (mulZ p x.p0), trimZ (mulZ p x.p1), trimZ (mulZ p x.p2), trimZ (mulZ p x.p3), x.den⟩
private def qfMulT (x : QF) : QF :=
  if qfIsZero x then ⟨[],[],[],[],⟨1,0,0,0,0⟩⟩
  else if x.den.a > 0 then ⟨x.p0, x.p1, x.p2, x.p3, ⟨x.den.s, x.den.a - 1, x.den.b, x.den.c, x.den.d⟩⟩
  else ⟨0 :: x.p0, 0 :: x.p1, 0 :: x.p2, 0 :: x.p3, x.den⟩
private def qfHalf (x : QF) : QF := ⟨x.p0, x.p1, x.p2, x.p3, ⟨2 * x.den.s, x.den.a, x.den.b, x.den.c, x.den.d⟩⟩
private def mulQW (a1 b1 a2 b2 : PolyZ) : PolyZ × PolyZ :=
  (addZ (mulZ a1 a2) (mulZ (mulZ b1 b2) W2Z), addZ (mulZ a1 b2) (mulZ b1 a2))
private def peel2 (p : PolyZ) : Bool := p.all (fun c => c % 2 == 0)
private def div2 (p : PolyZ) : PolyZ := p.map (· / 2)
private def peelT : PolyZ → Bool | [] => true | c :: _ => c == 0
private def divT : PolyZ → PolyZ | [] => [] | _ :: cs => cs
private def qfSimp : ℕ → QF → QF
  | 0, x => x
  | k + 1, x =>
    if x.den.a > 0 && peelT x.p0 && peelT x.p1 && peelT x.p2 && peelT x.p3 then
      qfSimp k ⟨divT x.p0, divT x.p1, divT x.p2, divT x.p3, ⟨x.den.s, x.den.a - 1, x.den.b, x.den.c, x.den.d⟩⟩
    else if x.den.s % 2 == 0 && peel2 x.p0 && peel2 x.p1 && peel2 x.p2 && peel2 x.p3 then
      qfSimp k ⟨div2 x.p0, div2 x.p1, div2 x.p2, div2 x.p3, ⟨x.den.s / 2, x.den.a, x.den.b, x.den.c, x.den.d⟩⟩
    else x

private def q_U : QF := ⟨[-1,8,-24,24,32],[1,-6,12,-16],[],[],⟨64,5,0,0,0⟩⟩
private def q_Up2U : QF := ⟨[-5,38,-100,-56,544,-256],[5,-36,60,16],[],[],⟨4,1,1,1,1⟩⟩
private def q_plog : QF := ⟨[-3,12,-12,-96],[3,-2],[],[],⟨4,1,0,0,1⟩⟩
private def q_bes : QF := ⟨[],[6,-40,72,-32],[3,-18,44,40,-160,256],[3,-12,20,16],⟨4,1,1,1,1⟩⟩
private def q_als : QF := ⟨[],[],[3,-18,44,40,-160,256],[3,-12,20,16],⟨2,1,1,1,1⟩⟩
private def q_aldsd : QF := ⟨[-1,4,-4,-32],[1,-2,0,-16],[],[],⟨8,3,0,0,1⟩⟩
private def q_bedsd : QF := ⟨[-1,10,-36,24,160,-256],[1,-8,20,-32,96,-128],[0,0,8,-80,224,64,-1536],[0,0,-8,32,-32,-256],⟨16,3,1,1,1⟩⟩
private def q_Dinv : QF := ⟨[1,-8,20,8,-80],[1,-6,8,8],[],[],⟨8,2,2,0,0⟩⟩
private def q_Dp2D : QF := ⟨[-3,14,-20,-88,64],[7,-16,20],[],[],⟨4,1,1,0,1⟩⟩
private def q_v1_0 : QF := ⟨[-3,30,-108,72,480,-768],[-3,20,-36,16],[-3,18,-44,-40,160,-256],[-3,12,-20,-16],⟨4,0,1,1,1⟩⟩
private def q_v1_1 : QF := ⟨[],[],[3,-18,44,40,-160,256],[3,-12,20,16],⟨4,0,1,1,1⟩⟩
private def q_v1_2 : QF := ⟨[-1,4,-4,-32],[1,-2,0,-16],[],[],⟨16,2,0,0,1⟩⟩
private def q_v1_3 : QF := ⟨[],[],[],[],⟨1,0,0,0,0⟩⟩
private def q_v2_0 : QF := ⟨[5,-84,616,-2320,3056,9600,-44416,40960,88064,-147456],[5,-86,588,-1576,-1152,14336,-23552,10240],[5,-86,584,-1632,-1168,18016,-34176,-22016,96256,-114688],[5,-76,432,-848,-1616,8960,-12544,-4096],⟨8,0,1,2,2⟩⟩
private def q_v2_1 : QF := ⟨[-5,62,-328,880,-976,-800,6400,-14848,12288],[-5,52,-224,432,-112,-1024,4352,-6144],[-5,86,-584,1632,1168,-18016,34176,22016,-96256,114688],[-5,76,-432,848,1616,-8960,12544,4096],⟨8,0,1,2,2⟩⟩
private def q_v2_2 : QF := ⟨[-3,22,-6,-476,1400,720,-7744,-1536],[3,-16,-26,288,-184,-736,-1792],[],[],⟨8,1,0,1,2⟩⟩
private def q_v2_3 : QF := ⟨[5,-12,28,-48],[5,-2,24],[],[],⟨4,0,0,1,1⟩⟩
private def q_v3_0 : QF := ⟨[0,31,-540,3720,-10456,-11312,180480,-588288,785024,832000,-6039552,9363456,3276800,-14155776],[0,19,-370,3492,-18128,37872,48544,-181184,-1014016,4600832,-6082560,2392064],[0,19,-400,3728,-18024,30096,102464,-486272,-247936,4449792,-5756928,-9723904,22151168,-19398656],[0,19,-362,3004,-12080,9840,73760,-114496,-678656,2558976,-3321856,-32768],⟨8,0,1,3,3⟩⟩
private def q_v3_1 : QF := ⟨[0,-57,912,-5340,7248,66384,-365184,679872,-19200,-1876992,4042752,-6193152,4718592],[0,-57,798,-3744,-240,65904,-233376,213120,407040,-1062912,1916928,-2359296],[0,-19,400,-3728,18024,-30096,-102464,486272,247936,-4449792,5756928,9723904,-22151168,19398656],[0,-19,362,-3004,12080,-9840,-73760,114496,678656,-2558976,3321856,32768],⟨8,0,1,3,3⟩⟩
private def q_v3_2 : QF := ⟨[-15,110,600,-9496,33424,-6368,-118784,-436352,1808384,1849344,-9945088,-2359296],[15,-80,-760,7368,-15488,-4576,-89664,561408,-222208,-1437696,-1212416],[],[],⟨32,1,0,2,3⟩⟩
private def q_v3_3 : QF := ⟨[0,57,-342,-132,5112,-9600,12672,-18432],[0,57,-228,-588,3936,-1728,9216],[],[],⟨4,0,0,2,2⟩⟩
private def q_v4_0 : QF := ⟨[0,28,-479,2264,9686,-156152,761272,-2116320,5603616,-19096704,40844672,7038464,-192524288,284213248,-300187648,834535424,-578813952,-679477248],[0,22,-432,3802,-17634,16060,225776,-160896,-8851872,50112448,-129193984,228513792,-443179008,773308416,-727711744,244318208],[0,22,-450,3858,-14704,-17128,389008,-871168,-5604992,38903168,-87646464,37362176,106446848,-103727104,577044480,-2248540160,2367684608,-1468006400],[0,22,-406,3046,-8820,-28720,261056,9184,-5868864,25804800,-59900928,112021504,-223854592,380502016,-416546816,60817408],⟨4,0,1,4,4⟩⟩
private def q_v4_1 : QF := ⟨[0,-91,1356,-2658,-79036,750488,-2950128,5717408,-11210560,64337792,-222402816,190484480,693641216,-1921351680,2026831872,-1699741696,1220542464],[0,-91,1174,-310,-79656,591176,-1767776,2181856,-6846848,50644096,-121114624,-51744768,590151680,-741048320,544735232,-610271232],[0,-44,900,-7716,29408,34256,-778016,1742336,11209984,-77806336,175292928,-74724352,-212893696,207454208,-1154088960,4497080320,-4735369216,2936012800],[0,-44,812,-6092,17640,57440,-522112,-18368,11737728,-51609600,119801856,-224043008,447709184,-761004032,833093632,-121634816],⟨8,0,1,4,4⟩⟩
private def q_v4_2 : QF := ⟨[-9,2,2175,-23140,83724,-38840,324256,-8037824,35858624,-37371776,-115545856,221606912,119238656,189153280,-1394081792,-305135616],[9,16,-2143,18478,-46544,8456,-852304,7548192,-19642496,9965952,1390080,88565760,-61071360,-241958912,-91750400],[],[],⟨16,1,0,3,4⟩⟩
private def q_v4_3 : QF := ⟨[0,91,-446,-5078,46496,-98864,71104,-1029664,4720768,-6076928,3659776,-4767744],[0,91,-264,-5606,35284,-28296,14512,-1000640,2719488,-637952,2383872],[],[],⟨4,0,0,3,3⟩⟩
private def q_X : QF := ⟨[1,-2],[1],[],[],⟨2,0,0,0,0⟩⟩
private def q_Y : QF := ⟨[-1,8,-12],[1,-6],[],[],⟨16,3,0,0,0⟩⟩
private def q_D : QF := ⟨[-1,8,-20,-8,80],[1,-6,8,8],[],[],⟨64,5,0,0,0⟩⟩
private def q_PQ : QF := ⟨[1,-8,24,0,-112,128,128],[-1,6,-12,-8,32],[],[],⟨2048,6,0,0,0⟩⟩
private def q_P : QF := ⟨[-1,8,-12,16],[1,-6],[0,0,0,-32],[],⟨64,3,0,0,0⟩⟩
private def q_Q : QF := ⟨[-1,8,-12,16],[1,-6],[0,0,0,32],[],⟨64,3,0,0,0⟩⟩
private def q_v0_0 : QF := ⟨[1],[],[],[],⟨1,0,0,0,0⟩⟩
private def q_v0_1 : QF := ⟨[],[],[],[],⟨1,0,0,0,0⟩⟩
private def q_v0_2 : QF := ⟨[],[],[],[],⟨1,0,0,0,0⟩⟩
private def q_v0_3 : QF := ⟨[],[],[],[],⟨1,0,0,0,0⟩⟩
private def Q0Z : PolyZ := [0,0,-615,3156,1260,224400,-1218624,-135936,552960]
private def Q1Z : PolyZ := [0,30,-2300,11860,9552,710288,-3922432,-499968,2009088]
private def Q2Z : PolyZ := [0,136,-2768,14488,38048,800672,-4319872,-665088,2635776]
private def Q3Z : PolyZ := [20,688,-7088,-8544,104576,344192,-1885184,-387072,1474560]
private def Q4Z : PolyZ := [-20,-64,3520,-21440,36160,88832,-312320,-86016,294912]
private def A0Z : PolyZ := [-615,3156,1260,224400,-1218624,-135936,552960]
private def A1Z : PolyZ := [790,-8636,-3636,188336,1943984,-10439808,-1638144,6414336]
private def A2Z : PolyZ := [-80,1752,608,-161224,604896,2455072,-12161664,-2428416,9123840]
private def A3Z : PolyZ := [0,-100,304,14032,-137184,321536,877184,-3759104,-903168,3244032]
private def A4Z : PolyZ := [0,0,-20,-64,3520,-21440,36160,88832,-312320,-86016,294912]
private def P1B : BivZ := [(0,0,[630,-39527,302154,243158,-5317732,5079672,4738672,-3719424,-9047808]),(0,1,[-1200,5710,-445324,4447988,-6118584,-63144944,176619424,112139264,-131947008,-289529856]),(0,2,[0,4800,-32920,2413728,-22626416,20583808,337663488,-787752448,-524375808,587298816,1302884352]),(1,0,[360,96,-136873,1242102,-1952168,-9069776,10506672,5299040,-6858240,-18095616]),(1,1,[0,9120,195122,-1935708,-3277232,26456992,-8157024,-32457664,-26078208,-7271424]),(1,2,[0,0,-42240,-782264,10225216,-6230976,-92195584,174351488,160094208,68622336,-83607552]),(2,0,[0,-180,-3408,44922,-10332,-677928,-1269264,-4558464,-1721088,1161216]),(2,1,[0,0,0,1260,75960,893520,5605920,-2522880,2557440,1658880])]
private def P2B : BivZ := [(0,0,[-4320,58463,-294594,1103242,-1994012,-5895288,-1420912,3719424,9047808]),(0,1,[3840,78144,-1319840,6198128,-15102992,29315168,43644736,16396160,-19415040,-72382464]),(0,2,[0,-38400,-400896,8406352,-45911392,89010208,-153392320,-45097856,-95147776,-23212032,144764928]),(0,3,[0,0,92160,66048,-11549824,139735040,-299258880,376115200,-258148352,337920000,165445632]),(0,4,[0,0,0,122880,4239360,-48059904,-123773952,575797248,-598437888,602800128,-514916352]),(0,5,[0,0,0,0,-491520,-7938048,117043200,-87392256,-475054080,730202112,-530841600]),(1,0,[-4560,-40846,596981,-94490,-4960252,-18311192,54007904,24425984,-49592832,-72382464]),(1,1,[0,13440,93520,-776744,1471248,-2970784,85657280,-53049600,-37315584,75976704]),(1,2,[0,0,42240,776224,-12542512,-558752,85186880,-233353088,134547968,31991808,-317399040]),(1,3,[0,0,0,-92160,-1925632,24086528,22514688,-176168960,146845696,-86605824,19464192]),(2,0,[0,10080,180558,-2883360,4226676,21112488,-56918256,-31673760,24846336,56609280]),(2,1,[0,0,-27840,-504432,6819456,-2163840,-49443840,90242304,52180992,19574784]),(3,0,[0,0,0,630,37980,446760,2802960,-1261440,1278720,829440])]
private def M1B : BivZ := [(0,1,[8]),(0,2,[0,-32]),(1,0,[-2])]
private def M2B : BivZ := [(0,2,[128]),(0,3,[0,-1024]),(0,4,[0,0,2048]),(1,1,[-96]),(1,2,[0,256]),(2,0,[12])]
private def M3B : BivZ := [(0,3,[3072]),(0,4,[0,-36864]),(0,5,[0,0,147456]),(0,6,[0,0,0,-196608]),(1,2,[-4608]),(1,3,[0,27648]),(1,4,[0,0,-36864]),(2,1,[1440]),(2,2,[0,-3456]),(3,0,[-120])]
private def M4B : BivZ := [(0,4,[98304]),(0,5,[0,-1572864]),(0,6,[0,0,9437184]),(0,7,[0,0,0,-25165824]),(0,8,[0,0,0,0,25165824]),(1,3,[-245760]),(1,4,[0,2359296]),(1,5,[0,0,-7077888]),(1,6,[0,0,0,6291456]),(2,2,[138240]),(2,3,[0,-737280]),(2,4,[0,0,884736]),(3,1,[-26880]),(3,2,[0,61440]),(4,0,[1680])]
private def sUQF : QF := ⟨[],[],[1],[],⟨1,0,0,0,0⟩⟩
private def qfMul (x y : QF) : QF :=
  if qfIsZero x || qfIsZero y then ⟨[],[],[],[],⟨1,0,0,0,0⟩⟩ else
    let (e0a, e0b) := mulQW x.p0 x.p1 y.p0 y.p1
    let (e1a, e1b) := mulQW x.p2 x.p3 y.p2 y.p3
    let (e2a, e2b) := mulQW e1a e1b q_U.p0 q_U.p1
    let (ca, cb) := mulQW x.p0 x.p1 y.p2 y.p3
    let (da, db) := mulQW x.p2 x.p3 y.p0 y.p1
    ⟨trimZ (addZ (mulFactor e0a 64 5 0 0 0) e2a), trimZ (addZ (mulFactor e0b 64 5 0 0 0) e2b),
     trimZ (mulFactor (addZ ca da) 64 5 0 0 0), trimZ (mulFactor (addZ cb db) 64 5 0 0 0),
     ⟨x.den.s * y.den.s * 64, x.den.a + y.den.a + 5, x.den.b + y.den.b, x.den.c + y.den.c, x.den.d + y.den.d⟩⟩
private def dDenPoly (x : Den) : PolyZ :=
  addZ (addZ (scaleZ (x.a : ℤ) (mulFactor [1] 1 0 1 1 1))
             (scaleZ (-2 * (x.b : ℤ)) (mulFactor [1] 1 1 0 1 1)))
       (addZ (scaleZ (-4 * (x.c : ℤ)) (mulFactor [1] 1 1 1 0 1))
             (scaleZ (x.d : ℤ) (mulFactor W2pZ 1 1 1 1 0)))
private def qfDeriv (x : QF) : QF :=
  if qfIsZero x then ⟨[],[],[],[],⟨1,0,0,0,0⟩⟩ else
    let base := mulFactor [1] 2 1 1 1 1
    let dp := scaleZ 2 (dDenPoly x.den)
    let p0' := subZ (mulZ base (derivZ x.p0)) (mulZ dp x.p0)
    let p1' := addZ (subZ (mulZ base (derivZ x.p1)) (mulZ dp x.p1)) (mulFactor (mulZ x.p1 W2pZ) 1 1 1 1 0)
    let p2' := subZ (mulZ base (derivZ x.p2)) (mulZ dp x.p2)
    let p3' := addZ (subZ (mulZ base (derivZ x.p3)) (mulZ dp x.p3)) (mulFactor (mulZ x.p3 W2pZ) 1 1 1 1 0)
    qfSimp 12 (qfAdd ⟨trimZ p0', trimZ p1', trimZ p2', trimZ p3',
      ⟨2 * x.den.s, x.den.a + 1, x.den.b + 1, x.den.c + 1, x.den.d + 1⟩⟩
      (qfMul ⟨[],[],x.p2,x.p3,x.den⟩ q_Up2U))
private def qfEqB (x y : QF) : Bool := qfIsZero (qfSub x y)
private def qfStep (v0 v1 v2 v3 : QF) (j : Fin 4) : QF :=
  let vj := match j with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  let m := match j with
    | 0 => qfAdd (qfMul v0 (qfNeg q_bes)) (qfAdd (qfMul v1 (qfNeg q_bes)) (qfMul v2 (qfNeg (qfMul q_bedsd q_Dinv))))
    | 1 => qfAdd (qfMul v0 (qfHalf q_als)) (qfAdd (qfMul v2 (qfMul q_bedsd q_Dinv)) (qfMul v3 (qfHalf (qfNeg q_bes))))
    | 2 => qfAdd (qfMul v0 (qfHalf q_aldsd)) (qfAdd (qfMul v1 q_bedsd) (qfAdd (qfMul v2 (qfNeg q_Dp2D)) (qfMul v3 (qfHalf q_bedsd))))
    | 3 => qfAdd (qfMul v1 q_als) (qfAdd (qfMul v2 (qfNeg (qfMul q_aldsd q_Dinv))) (qfMul v3 q_bes))
  qfSimp 12 (qfMulT (qfAdd (qfAdd (qfDeriv vj) (qfMul q_plog vj)) m))
private def qfL4 (j : Fin 4) : QF :=
  let (v0,v1,v2,v3,v4) := match j with
    | 0 => (q_v0_0,q_v1_0,q_v2_0,q_v3_0,q_v4_0) | 1 => (q_v0_1,q_v1_1,q_v2_1,q_v3_1,q_v4_1)
    | 2 => (q_v0_2,q_v1_2,q_v2_2,q_v3_2,q_v4_2) | 3 => (q_v0_3,q_v1_3,q_v2_3,q_v3_3,q_v4_3)
  qfAdd (qfMulPoly Q0Z v0) (qfAdd (qfMulPoly Q1Z v1)
    (qfAdd (qfMulPoly Q2Z v2) (qfAdd (qfMulPoly Q3Z v3) (qfMulPoly Q4Z v4))))

/-! ### 事前検証済みの反射証明書(カーネル `rfl`) -/

private theorem cert_v1_0 : qfEqB (qfStep q_v0_0 q_v0_1 q_v0_2 q_v0_3 0) q_v1_0 = true := by rfl
private theorem cert_v1_1 : qfEqB (qfStep q_v0_0 q_v0_1 q_v0_2 q_v0_3 1) q_v1_1 = true := by rfl
private theorem cert_v1_2 : qfEqB (qfStep q_v0_0 q_v0_1 q_v0_2 q_v0_3 2) q_v1_2 = true := by rfl
private theorem cert_v1_3 : qfEqB (qfStep q_v0_0 q_v0_1 q_v0_2 q_v0_3 3) q_v1_3 = true := by rfl
private theorem cert_v2_0 : qfEqB (qfStep q_v1_0 q_v1_1 q_v1_2 q_v1_3 0) q_v2_0 = true := by rfl
private theorem cert_v2_1 : qfEqB (qfStep q_v1_0 q_v1_1 q_v1_2 q_v1_3 1) q_v2_1 = true := by rfl
private theorem cert_v2_2 : qfEqB (qfStep q_v1_0 q_v1_1 q_v1_2 q_v1_3 2) q_v2_2 = true := by rfl
private theorem cert_v2_3 : qfEqB (qfStep q_v1_0 q_v1_1 q_v1_2 q_v1_3 3) q_v2_3 = true := by rfl
private theorem cert_v3_0 : qfEqB (qfStep q_v2_0 q_v2_1 q_v2_2 q_v2_3 0) q_v3_0 = true := by rfl
private theorem cert_v3_1 : qfEqB (qfStep q_v2_0 q_v2_1 q_v2_2 q_v2_3 1) q_v3_1 = true := by rfl
private theorem cert_v3_2 : qfEqB (qfStep q_v2_0 q_v2_1 q_v2_2 q_v2_3 2) q_v3_2 = true := by rfl
private theorem cert_v3_3 : qfEqB (qfStep q_v2_0 q_v2_1 q_v2_2 q_v2_3 3) q_v3_3 = true := by rfl
private theorem cert_v4_0 : qfEqB (qfStep q_v3_0 q_v3_1 q_v3_2 q_v3_3 0) q_v4_0 = true := by rfl
private theorem cert_v4_1 : qfEqB (qfStep q_v3_0 q_v3_1 q_v3_2 q_v3_3 1) q_v4_1 = true := by rfl
private theorem cert_v4_2 : qfEqB (qfStep q_v3_0 q_v3_1 q_v3_2 q_v3_3 2) q_v4_2 = true := by rfl
private theorem cert_v4_3 : qfEqB (qfStep q_v3_0 q_v3_1 q_v3_2 q_v3_3 3) q_v4_3 = true := by rfl
private theorem cert_L4_0 : qfIsZero (qfL4 0) = true := by rfl
private theorem cert_L4_1 : qfIsZero (qfL4 1) = true := by rfl
private theorem cert_L4_2 : qfIsZero (qfL4 2) = true := by rfl
private theorem cert_L4_3 : qfIsZero (qfL4 3) = true := by rfl
private theorem cert_D_eq : qfEqB q_D (qfSub q_U q_Y) = true := by rfl
private theorem cert_Dinv : qfEqB (qfMul q_D q_Dinv) q_v0_0 = true := by rfl
private theorem cert_PQ : qfEqB (qfSub (qfMul (qfAdd q_v0_0 q_Y) (qfAdd q_v0_0 q_Y)) (qfMulPoly [4] q_U)) (qfMulPoly [16] q_PQ) = true := by rfl
private theorem cert_PQ_mul : qfEqB (qfMul q_P q_Q) q_PQ = true := by rfl
private theorem cert_U_deriv : qfEqB (qfDeriv q_U) (qfMul (qfMulPoly [2] q_U) q_Up2U) = true := by rfl
private theorem cert_D_deriv : qfEqB (qfDeriv q_D) (qfMul (qfMulPoly [2] q_D) q_Dp2D) = true := by rfl
private theorem cert_X_deriv : qfEqB (qfDeriv q_X) (qfMul (qfMulPoly [-2] q_X) q_plog) = true := by rfl
private theorem cert_bes : qfEqB (qfDeriv q_P) (qfMul (qfMulPoly [2] q_P) q_bes) = true := by rfl
private theorem cert_bedsd : qfEqB (qfMul q_D (qfAdd (qfMul sUQF q_Up2U) (qfMul (qfSub q_v0_0 sUQF) q_Dp2D))) (qfMul (qfMulPoly [4] q_P) q_bedsd) = true := by rfl
private theorem cert_als :
    let c0 := qfSub (qfAdd q_v0_0 q_Y) (qfMulPoly [2] q_U)
    qfEqB (qfSub (qfMul (qfMulPoly [-1] c0) (qfMul sUQF q_Up2U)) (qfMul (qfMulPoly [2] (qfMul q_D sUQF)) q_Dp2D)) (qfMul (qfMulPoly [8] q_PQ) q_als) = true := by rfl
private theorem cert_aldsd :
    let c0 := qfSub (qfAdd q_v0_0 q_Y) (qfMulPoly [2] q_U)
    qfEqB (qfMul q_D (qfAdd (qfMul (qfMulPoly [2] q_U) q_Up2U) (qfMul c0 q_Dp2D))) (qfMul (qfMulPoly [8] q_PQ) q_aldsd) = true := by rfl

/-! ## 3. `PolyZ`・`QF` 健全性と正値性補題 -/

@[simp] private lemma evalZ_nil (t : ℝ) : evalZ [] t = 0 := rfl
@[simp] private lemma evalZ_cons (c : ℤ) (cs : PolyZ) (t : ℝ) : evalZ (c :: cs) t = (c : ℝ) + t * evalZ cs t := rfl

private lemma evalZ_trimZ (p : PolyZ) (t : ℝ) : evalZ (trimZ p) t = evalZ p t := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [trimZ, evalZ_cons]; split
    · rename_i h; split
      · rename_i hc; simp [beq_iff_eq.mp hc, ← ih, h]
      · simp [← ih, h]
    · simp [← ih]
private lemma evalZ_zero_of_empty (p : PolyZ) (h : (trimZ p).isEmpty = true) (t : ℝ) : evalZ p t = 0 := by
  rw [← evalZ_trimZ, List.isEmpty_iff.mp h]; rfl
private lemma evalZ_addZ (p q : PolyZ) (t : ℝ) : evalZ (addZ p q) t = evalZ p t + evalZ q t := by
  induction p generalizing q with
  | nil => simp [addZ] | cons a p ih => cases q with | nil => simp [addZ] | cons b q => simp [addZ, ih]; ring
private lemma evalZ_negZ (p : PolyZ) (t : ℝ) : evalZ (negZ p) t = -evalZ p t := by
  induction p with
  | nil => simp [negZ]
  | cons a p ih => simp only [negZ, List.map_cons, evalZ_cons, Int.cast_neg]; change -(a : ℝ) + t * evalZ (negZ p) t = _; rw [ih]; ring
private lemma evalZ_subZ (p q : PolyZ) (t : ℝ) : evalZ (subZ p q) t = evalZ p t - evalZ q t := by
  simp [subZ, evalZ_addZ, evalZ_negZ, sub_eq_add_neg]
private lemma evalZ_scaleZ (c : ℤ) (p : PolyZ) (t : ℝ) : evalZ (scaleZ c p) t = (c : ℝ) * evalZ p t := by
  induction p with
  | nil => simp [scaleZ]
  | cons a p ih => simp only [scaleZ, List.map_cons, evalZ_cons, Int.cast_mul]; change (c : ℝ) * a + t * evalZ (scaleZ c p) t = _; rw [ih]; ring
private lemma evalZ_mulZ (p q : PolyZ) (t : ℝ) : evalZ (mulZ p q) t = evalZ p t * evalZ q t := by
  induction p with | nil => simp [mulZ] | cons a p ih => simp [mulZ, evalZ_addZ, evalZ_scaleZ, ih]; ring
private lemma evalZ_powZ (p : PolyZ) (n : ℕ) (t : ℝ) : evalZ (powZ p n) t = evalZ p t ^ n := by
  induction n with | zero => simp [powZ] | succ n ih => simp [powZ, evalZ_mulZ, ih, pow_succ']
private lemma evalZ_shiftZ (n : ℕ) (p : PolyZ) (t : ℝ) : evalZ (shiftZ n p) t = t ^ n * evalZ p t := by
  induction n with | zero => simp [shiftZ] | succ n ih => simp [shiftZ, ih, pow_succ']; ring
private lemma evalZ_W2Z (t : ℝ) : evalZ W2Z t = W2 t := by simp only [W2Z, W2, evalZ_cons, evalZ_nil]; push_cast; ring
private lemma hasDerivAt_W2 (t : ℝ) : HasDerivAt W2 (evalZ W2pZ t) t := by
  unfold W2
  refine (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).mul
    ((((hasDerivAt_pow 2 t).const_mul 16).sub ((hasDerivAt_id t).const_mul 6)).add (hasDerivAt_const t (1 : ℝ)))).congr_deriv ?_
  simp only [W2pZ, evalZ_cons, evalZ_nil, Pi.add_apply, Pi.sub_apply, id_eq]; push_cast; ring
private lemma evalZ_mulFactor (p : PolyZ) (s a b c d : ℕ) (t : ℝ) :
    evalZ (mulFactor p s a b c d) t = evalDen ⟨s,a,b,c,d⟩ t * evalZ p t := by
  have h1 : ∀ (q : PolyZ) (x : ℕ), evalZ (if x = 1 then q else scaleZ (x : ℤ) q) t = (x : ℝ) * evalZ q t := by
    intro q x; split <;> [simp [*]; simp [evalZ_scaleZ]]
  have h2 : ∀ (q : PolyZ) (m : ℕ) (r : PolyZ), evalZ (if m = 0 then q else mulZ (powZ r m) q) t = evalZ r t ^ m * evalZ q t := by
    intro q m r; split <;> [simp [*]; simp [evalZ_mulZ, evalZ_powZ]]
  simp only [mulFactor, evalDen, h2, h1, evalZ_shiftZ, evalZ_W2Z, evalZ_cons, evalZ_nil]; ring
private lemma hasDerivAt_evalZ_aux (p : PolyZ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => s ^ (k + 1) * evalZ p s) (evalZ (derivAuxZ (k + 1) p) t * t ^ k) t := by
  induction p generalizing k with
  | nil =>
    rw [show (fun s : ℝ => s ^ (k + 1) * evalZ [] s) = fun _ => 0 by ext s; rw [evalZ_nil, mul_zero]]
    simpa [derivAuxZ] using hasDerivAt_const t (0 : ℝ)
  | cons c cs ih =>
    have h1 := (hasDerivAt_pow (k + 1) t).const_mul (c : ℝ)
    have h2 : HasDerivAt (fun s => s ^ (k + 2) * evalZ cs s) (evalZ (derivAuxZ (k + 2) cs) t * t ^ (k + 1)) t := ih (k + 1)
    rw [show (fun s : ℝ => s ^ (k + 1) * evalZ (c :: cs) s) = fun s => (c : ℝ) * s ^ (k + 1) + s ^ (k + 2) * evalZ cs s by ext s; rw [evalZ_cons, pow_succ]; ring]
    refine (h1.add h2).congr_deriv ?_
    simp only [derivAuxZ, evalZ_cons, Int.cast_mul, Int.cast_natCast, Nat.add_sub_cancel, pow_succ]; ring
private lemma hasDerivAt_evalZ (p : PolyZ) (t : ℝ) : HasDerivAt (evalZ p) (evalZ (derivZ p) t) t := by
  cases p with
  | nil => change HasDerivAt (fun _ => (0 : ℝ)) 0 t; exact hasDerivAt_const t 0
  | cons c cs =>
    rw [show evalZ (c :: cs) = fun s => (c : ℝ) + s ^ 1 * evalZ cs s by ext; simp]
    refine ((hasDerivAt_const t (c : ℝ)).add (hasDerivAt_evalZ_aux cs 0 t)).congr_deriv ?_
    simp only [derivZ, pow_zero, mul_one, zero_add]
private lemma evalZ_div2 (p : PolyZ) (h : peel2 p = true) (t : ℝ) : 2 * evalZ (div2 p) t = evalZ p t := by
  induction p with
  | nil => simp [div2]
  | cons c cs ih =>
    simp only [peel2, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hcR : (2 : ℝ) * ((c / 2 : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.1)
    simp only [div2, List.map_cons, evalZ_cons]
    have hcs : 2 * evalZ (div2 cs) t = evalZ cs t := ih h.2
    rw [show List.map (· / 2) cs = div2 cs from rfl]
    linear_combination hcR + t * hcs
private lemma evalZ_divT (p : PolyZ) (h : peelT p = true) (t : ℝ) : t * evalZ (divT p) t = evalZ p t := by
  cases p with | nil => simp [divT] | cons c cs => simp only [peelT, beq_iff_eq] at h; simp [divT, h]

private lemma W2_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : 0 < W2 t := by
  unfold W2; exact mul_pos (by linarith [ht.1]) (by nlinarith [sq_nonneg (4 * t - 3 / 4)])
private lemma evalDen_pos_Ioo {x : Den} (hs : x.s ≠ 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : 0 < evalDen x t := by
  unfold evalDen
  have hsp : (0 : ℝ) < (x.s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hW := W2_pos ⟨by linarith [ht.1], ht.2⟩
  have h1 := ht.1
  have h2 : 0 < 1 - 2 * t := by linarith [ht.2]
  have h3 : 0 < 1 - 4 * t := by linarith [ht.2]
  positivity
private lemma evalDen_ne_Ioo {x : Den} (hs : x.s ≠ 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : evalDen x t ≠ 0 :=
  ne_of_gt (evalDen_pos_Ioo hs ht)
private lemma wFn_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : 0 < wFn t := Real.sqrt_pos.mpr (W2_pos ht)
private lemma wFn_sq {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : wFn t ^ 2 = W2 t := Real.sq_sqrt (le_of_lt (W2_pos ht))
private lemma XFn_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : 0 < XFn t := by unfold XFn; linarith [wFn_pos ht, ht.2]
private lemma denURed_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : 0 < denURed t := by
  unfold denURed; have hw := wFn_pos ht
  have h1 : 0 < 1 - 2 * t + 4 * t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1 / 2)]
  have h2 : 0 < 1 - 4 * t + 8 * t ^ 2 + 8 * t ^ 3 := by
    rw [show 1 - 4 * t + 8 * t ^ 2 + 8 * t ^ 3 = (1 - 2 * t) ^ 2 + 4 * t ^ 2 * (1 + 2 * t) by ring]; nlinarith [ht.1]
  nlinarith
private lemma UFn_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : 0 < UFn t := by
  unfold UFn; refine div_pos ?_ (denURed_pos ht)
  have h1 : 0 < 1 - 4 * t := by linarith [ht.2]
  have h2 : 0 < 1 - 2 * t := by linarith [ht.2]
  positivity
private lemma EFn_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : 0 < EFn t := by
  unfold EFn; refine div_pos ?_ (mul_pos (denURed_pos ht) (XFn_pos ht))
  have hw := wFn_pos ht; have h1 : 0 < 1 - 4 * t + 20 * t ^ 2 := by nlinarith [sq_nonneg (4 * t - 1 / 2)]
  nlinarith [ht.1]
private lemma UFn_sub_YFn {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : UFn t - YFn t = t ^ 2 * EFn t := by
  have hd := ne_of_gt (denURed_pos ht); have hX := ne_of_gt (XFn_pos ht)
  have hsq := wFn_sq ht; unfold W2 at hsq
  have hnum : 2 * (1 - 4 * t) * (1 - 2 * t) ^ 2 * XFn t - (1 - 6 * t) * denURed t =
      4 * t ^ 2 * ((1 - 4 * t + 20 * t ^ 2) + (1 + 2 * t) * wFn t) := by
    unfold XFn denURed; ring
  unfold UFn YFn EFn; field_simp [hd, hX]; linarith [hnum]
private lemma one_add_YFn_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : 0 < 1 + YFn t := by
  unfold YFn; have hX := XFn_pos ht
  have hnum : 0 < XFn t + (1 - 6 * t) := by
    unfold XFn; have hw := wFn_sq ht; have hwp := wFn_pos ht
    by_cases h : 0 ≤ 3 - 14 * t
    · linarith
    · have : (3 - 14 * t) ^ 2 < W2 t := by unfold W2; nlinarith [ht.1, ht.2]
      nlinarith
  rw [show 1 + (1 - 6 * t) / XFn t = (XFn t + (1 - 6 * t)) / XFn t by field_simp [ne_of_gt hX]]
  exact div_pos hnum hX
private lemma m_plus_lt_one {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : m_plus t < 1 := by
  unfold m_plus; have hU := UFn_pos ht; have hE := EFn_pos ht; have hsub := UFn_sub_YFn ht
  have hsq_lt : (t * √(EFn t)) ^ 2 < (1 + √(UFn t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hE)]; nlinarith [Real.sq_sqrt (le_of_lt hU), Real.sqrt_pos.mpr hU, one_add_YFn_pos ht]
  nlinarith [Real.sqrt_pos.mpr hU]
private lemma m_minus_lt_one {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : m_minus t < 1 := by
  unfold m_minus; have hU := UFn_pos ht; have hE := EFn_pos ht; have hsub := UFn_sub_YFn ht
  have hsq_lt : (-t * √(EFn t)) ^ 2 < (1 + √(UFn t)) ^ 2 := by
    rw [show (-t * √(EFn t)) ^ 2 = t ^ 2 * √(EFn t) ^ 2 by ring, Real.sq_sqrt (le_of_lt hE)]
    nlinarith [Real.sq_sqrt (le_of_lt hU), Real.sqrt_pos.mpr hU, one_add_YFn_pos ht]
  nlinarith [Real.sqrt_pos.mpr hU]
private lemma UFn_lt_one_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : UFn t < 1 := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  unfold UFn; rw [div_lt_one (denURed_pos ht')]; unfold denURed
  have hw := wFn_sq ht'; unfold W2 at hw; have hwp := wFn_pos ht'
  have hlb : 1 - 2 * t < wFn t := by
    have : (1 - 2 * t) ^ 2 < wFn t ^ 2 := by
      rw [hw]; linarith [show (1 + 2 * t) * (16 * t ^ 2 - 6 * t + 1) - (1 - 2 * t) ^ 2 = 32 * t ^ 3 by ring, pow_pos ht.1 3]
    nlinarith
  nlinarith [ht.1, ht.2, sq_nonneg t]
private lemma evalQF_q_X (t : ℝ) : evalQF q_X t = XFn t := by
  simp only [evalQF, q_X, evalDen, evalZ_cons, evalZ_nil, XFn, pow_zero, mul_one, zero_mul, add_zero]; push_cast; ring
private lemma evalQF_q_Y {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : evalQF q_Y t = YFn t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hsq := wFn_sq ht'; unfold W2 at hsq
  simp only [evalQF, q_Y, evalDen, evalZ_cons, evalZ_nil, YFn]; push_cast
  field_simp [ne_of_gt (XFn_pos ht'), ne_of_gt ht.1]; unfold XFn; linear_combination ((1 - 6 * t) / 2) * hsq
private lemma evalQF_q_U {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : evalQF q_U t = UFn t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hsq := wFn_sq ht'; unfold W2 at hsq
  simp only [evalQF, q_U, evalDen, evalZ_cons, evalZ_nil, UFn]; push_cast
  field_simp [ne_of_gt (denURed_pos ht'), ne_of_gt ht.1]; unfold denURed
  linear_combination (1 - 4 * t) * (1 - 2 * t + 4 * t ^ 2) ^ 2 * hsq

private lemma qfIsZero_sound (x : QF) {t : ℝ} (h : qfIsZero x = true) : evalQF x t = 0 := by
  simp only [qfIsZero, Bool.and_eq_true] at h
  unfold evalQF; rw [evalZ_zero_of_empty _ h.1.1.1, evalZ_zero_of_empty _ h.1.1.2,
    evalZ_zero_of_empty _ h.1.2, evalZ_zero_of_empty _ h.2]; simp
@[simp] private lemma qfAdd_den_ne {x y : QF} (hx : x.den.s ≠ 0) (hy : y.den.s ≠ 0) : (qfAdd x y).den.s ≠ 0 := by
  unfold qfAdd; split
  · exact hy
  · split
    · exact hx
    · exact Nat.mul_ne_zero hx (Nat.ne_of_gt (Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.gcd_dvd_right _ _))
        (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx))))
@[simp] private lemma qfNeg_den_ne {x : QF} (hx : x.den.s ≠ 0) : (qfNeg x).den.s ≠ 0 := hx
@[simp] private lemma qfSub_den_ne {x y : QF} (hx : x.den.s ≠ 0) (hy : y.den.s ≠ 0) : (qfSub x y).den.s ≠ 0 := qfAdd_den_ne hx hy
@[simp] private lemma qfMulPoly_den_ne (p : PolyZ) {x : QF} (hx : x.den.s ≠ 0) : (qfMulPoly p x).den.s ≠ 0 := by
  unfold qfMulPoly; split <;> [decide; exact hx]
@[simp] private lemma qfMulT_den_ne {x : QF} (hx : x.den.s ≠ 0) : (qfMulT x).den.s ≠ 0 := by
  unfold qfMulT; split <;> [decide; (split <;> exact hx)]
@[simp] private lemma qfHalf_den_ne {x : QF} (hx : x.den.s ≠ 0) : (qfHalf x).den.s ≠ 0 := Nat.mul_ne_zero (by decide) hx
@[simp] private lemma qfSimp_den_ne (n : ℕ) {x : QF} (hx : x.den.s ≠ 0) : (qfSimp n x).den.s ≠ 0 := by
  induction n generalizing x with
  | zero => exact hx
  | succ k ih =>
    unfold qfSimp; split
    · exact ih hx
    · split
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hs2 : 2 * (x.den.s / 2) = x.den.s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1.1.1.1)
        exact ih (fun hz => hx (by dsimp only at hz; rw [← hs2, hz, mul_zero]))
      · exact hx
@[simp] private lemma qfMul_den_ne {x y : QF} (hx : x.den.s ≠ 0) (hy : y.den.s ≠ 0) : (qfMul x y).den.s ≠ 0 := by
  unfold qfMul; split <;> [decide; exact Nat.mul_ne_zero (Nat.mul_ne_zero hx hy) (by decide)]
@[simp] private lemma qfDeriv_den_ne {x : QF} (hx : x.den.s ≠ 0) : (qfDeriv x).den.s ≠ 0 := by
  unfold qfDeriv; split <;> [decide; exact qfSimp_den_ne 12 (qfAdd_den_ne (Nat.mul_ne_zero (by decide) hx) (qfMul_den_ne hx (by decide)))]
@[simp] private lemma q_s_ne_U : q_U.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_Up : q_Up2U.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_pl : q_plog.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_be : q_bes.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_al : q_als.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_ald : q_aldsd.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_bed : q_bedsd.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_Di : q_Dinv.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_Dp : q_Dp2D.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_X : q_X.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_Y : q_Y.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_D : q_D.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_PQ : q_PQ.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_P : q_P.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_Q : q_Q.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_v0 : q_v0_0.den.s ≠ 0 := by decide
@[simp] private lemma q_s_ne_sU : sUQF.den.s ≠ 0 := by decide
private lemma qfStep_den_ne {v0 v1 v2 v3 : QF} (h0 : v0.den.s ≠ 0) (h1 : v1.den.s ≠ 0)
    (h2 : v2.den.s ≠ 0) (h3 : v3.den.s ≠ 0) (j : Fin 4) : (qfStep v0 v1 v2 v3 j).den.s ≠ 0 := by
  unfold qfStep; fin_cases j <;> dsimp only
  · exact qfSimp_den_ne 12 (qfMulT_den_ne (qfAdd_den_ne (qfAdd_den_ne (qfDeriv_den_ne h0) (qfMul_den_ne q_s_ne_pl h0))
      (qfAdd_den_ne (qfMul_den_ne h0 (qfNeg_den_ne q_s_ne_be)) (qfAdd_den_ne (qfMul_den_ne h1 (qfNeg_den_ne q_s_ne_be)) (qfMul_den_ne h2 (qfNeg_den_ne (qfMul_den_ne q_s_ne_bed q_s_ne_Di)))))))
  · exact qfSimp_den_ne 12 (qfMulT_den_ne (qfAdd_den_ne (qfAdd_den_ne (qfDeriv_den_ne h1) (qfMul_den_ne q_s_ne_pl h1))
      (qfAdd_den_ne (qfMul_den_ne h0 (qfHalf_den_ne q_s_ne_al)) (qfAdd_den_ne (qfMul_den_ne h2 (qfMul_den_ne q_s_ne_bed q_s_ne_Di)) (qfMul_den_ne h3 (qfHalf_den_ne (qfNeg_den_ne q_s_ne_be)))))))
  · exact qfSimp_den_ne 12 (qfMulT_den_ne (qfAdd_den_ne (qfAdd_den_ne (qfDeriv_den_ne h2) (qfMul_den_ne q_s_ne_pl h2))
      (qfAdd_den_ne (qfMul_den_ne h0 (qfHalf_den_ne q_s_ne_ald)) (qfAdd_den_ne (qfMul_den_ne h1 q_s_ne_bed) (qfAdd_den_ne (qfMul_den_ne h2 (qfNeg_den_ne q_s_ne_Dp)) (qfMul_den_ne h3 (qfHalf_den_ne q_s_ne_bed)))))))
  · exact qfSimp_den_ne 12 (qfMulT_den_ne (qfAdd_den_ne (qfAdd_den_ne (qfDeriv_den_ne h3) (qfMul_den_ne q_s_ne_pl h3))
      (qfAdd_den_ne (qfMul_den_ne h1 q_s_ne_al) (qfAdd_den_ne (qfMul_den_ne h2 (qfNeg_den_ne (qfMul_den_ne q_s_ne_ald q_s_ne_Di))) (qfMul_den_ne h3 q_s_ne_be)))))

private lemma qfAdd_sound (x y : QF) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4))
    (hx : x.den.s ≠ 0) (hy : y.den.s ≠ 0) : evalQF (qfAdd x y) t = evalQF x t + evalQF y t := by
  unfold qfAdd; split
  · rename_i h; rw [qfIsZero_sound x h, zero_add]
  · split
    · rename_i h; rw [qfIsZero_sound y h, add_zero]
    · set g := Nat.gcd x.den.s y.den.s; set sx := y.den.s / g; set sy := x.den.s / g
      have hgx : g ∣ x.den.s := Nat.gcd_dvd_left _ _; have hgy : g ∣ y.den.s := Nat.gcd_dvd_right _ _
      have hsx_pos : 0 < sx := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) hgy) (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx))
      have hs_eq : (x.den.s * sx : ℕ) = y.den.s * sy := by
        have h1 : sx * g = y.den.s := Nat.div_mul_cancel hgy
        have h2 : sy * g = x.den.s := Nat.div_mul_cancel hgx
        have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)
        exact Nat.eq_of_mul_eq_mul_right hg (by calc x.den.s * sx * g = x.den.s * (sx * g) := by ring
          _ = x.den.s * y.den.s := by rw [h1]
          _ = y.den.s * x.den.s := by ring
          _ = y.den.s * (sy * g) := by rw [h2]
          _ = y.den.s * sy * g := by ring)
      have hdx := evalDen_ne_Ioo hx ht; have hdy := evalDen_ne_Ioo hy ht
      have hds := evalDen_ne_Ioo (x := ⟨x.den.s * sx, max x.den.a y.den.a, max x.den.b y.den.b, max x.den.c y.den.c, max x.den.d y.den.d⟩)
        (Nat.mul_ne_zero hx (Nat.ne_of_gt hsx_pos)) ht
      have hfx : ∀ p, evalZ (mulFactor p sx (max x.den.a y.den.a - x.den.a) (max x.den.b y.den.b - x.den.b)
          (max x.den.c y.den.c - x.den.c) (max x.den.d y.den.d - x.den.d)) t * evalDen x.den t =
          evalDen ⟨x.den.s * sx, max x.den.a y.den.a, max x.den.b y.den.b, max x.den.c y.den.c, max x.den.d y.den.d⟩ t * evalZ p t := by
        intro p; rw [evalZ_mulFactor]; unfold evalDen; rw [Nat.cast_mul]
        calc _ = (x.den.s : ℝ) * sx * (t ^ (max x.den.a y.den.a - x.den.a) * t ^ x.den.a) *
                 ((1 - 2 * t) ^ (max x.den.b y.den.b - x.den.b) * (1 - 2 * t) ^ x.den.b) *
                 ((1 - 4 * t) ^ (max x.den.c y.den.c - x.den.c) * (1 - 4 * t) ^ x.den.c) *
                 (W2 t ^ (max x.den.d y.den.d - x.den.d) * W2 t ^ x.den.d) * evalZ p t := by ring
          _ = _ := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
                Nat.sub_add_cancel (le_max_left x.den.a y.den.a),
                Nat.sub_add_cancel (le_max_left x.den.b y.den.b),
                Nat.sub_add_cancel (le_max_left x.den.c y.den.c),
                Nat.sub_add_cancel (le_max_left x.den.d y.den.d)]
      have hfy : ∀ p, evalZ (mulFactor p sy (max x.den.a y.den.a - y.den.a) (max x.den.b y.den.b - y.den.b)
          (max x.den.c y.den.c - y.den.c) (max x.den.d y.den.d - y.den.d)) t * evalDen y.den t =
          evalDen ⟨x.den.s * sx, max x.den.a y.den.a, max x.den.b y.den.b, max x.den.c y.den.c, max x.den.d y.den.d⟩ t * evalZ p t := by
        intro p; rw [evalZ_mulFactor]; unfold evalDen
        have hsR : (y.den.s : ℝ) * sy = (x.den.s : ℝ) * sx := by exact_mod_cast hs_eq.symm
        calc _ = (y.den.s : ℝ) * sy * (t ^ (max x.den.a y.den.a - y.den.a) * t ^ y.den.a) *
                 ((1 - 2 * t) ^ (max x.den.b y.den.b - y.den.b) * (1 - 2 * t) ^ y.den.b) *
                 ((1 - 4 * t) ^ (max x.den.c y.den.c - y.den.c) * (1 - 4 * t) ^ y.den.c) *
                 (W2 t ^ (max x.den.d y.den.d - y.den.d) * W2 t ^ y.den.d) * evalZ p t := by ring
          _ = _ := by
            rw [hsR, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
                Nat.sub_add_cancel (le_max_right x.den.a y.den.a),
                Nat.sub_add_cancel (le_max_right x.den.b y.den.b),
                Nat.sub_add_cancel (le_max_right x.den.c y.den.c),
                Nat.sub_add_cancel (le_max_right x.den.d y.den.d)]
            push_cast; ring
      have hfx_div : ∀ p, evalZ (mulFactor p sx (max x.den.a y.den.a - x.den.a) (max x.den.b y.den.b - x.den.b)
          (max x.den.c y.den.c - x.den.c) (max x.den.d y.den.d - x.den.d)) t /
          evalDen ⟨x.den.s * sx, max x.den.a y.den.a, max x.den.b y.den.b, max x.den.c y.den.c, max x.den.d y.den.d⟩ t =
          evalZ p t / evalDen x.den t := fun p => by
        rw [div_eq_div_iff hds hdx]; linarith [hfx p]
      have hfy_div : ∀ p, evalZ (mulFactor p sy (max x.den.a y.den.a - y.den.a) (max x.den.b y.den.b - y.den.b)
          (max x.den.c y.den.c - y.den.c) (max x.den.d y.den.d - y.den.d)) t /
          evalDen ⟨x.den.s * sx, max x.den.a y.den.a, max x.den.b y.den.b, max x.den.c y.den.c, max x.den.d y.den.d⟩ t =
          evalZ p t / evalDen y.den t := fun p => by
        rw [div_eq_div_iff hds hdy]; linarith [hfy p]
      have h0 := hfx_div x.p0; have h1 := hfx_div x.p1; have h2 := hfx_div x.p2; have h3 := hfx_div x.p3
      have h0' := hfy_div y.p0; have h1' := hfy_div y.p1; have h2' := hfy_div y.p2; have h3' := hfy_div y.p3
      simp only [evalQF, evalZ_trimZ, evalZ_addZ, add_mul, add_div, mul_div_right_comm]
      rw [h0, h1, h2, h3, h0', h1', h2', h3']; ring
private lemma qfNeg_sound (x : QF) (t : ℝ) : evalQF (qfNeg x) t = -evalQF x t := by simp only [evalQF, qfNeg, evalZ_negZ]; ring
private lemma qfSub_sound (x y : QF) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4))
    (hx : x.den.s ≠ 0) (hy : y.den.s ≠ 0) : evalQF (qfSub x y) t = evalQF x t - evalQF y t := by
  rw [qfSub, qfAdd_sound x (qfNeg y) ht hx hy, qfNeg_sound, sub_eq_add_neg]
private lemma qfMulPoly_sound (p : PolyZ) (x : QF) (t : ℝ) : evalQF (qfMulPoly p x) t = evalZ p t * evalQF x t := by
  unfold qfMulPoly; split
  · rename_i h; simp only [Bool.or_eq_true] at h
    cases h with | inl hp => rw [evalZ_zero_of_empty p hp t]; simp [evalQF] | inr hz => rw [qfIsZero_sound x hz]; simp [evalQF]
  · simp only [evalQF, evalZ_trimZ, evalZ_mulZ]; ring
private lemma qfMulT_sound (x : QF) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) (hx : x.den.s ≠ 0) :
    evalQF (qfMulT x) t = t * evalQF x t := by
  unfold qfMulT; split
  · rename_i h; rw [qfIsZero_sound x h]; simp [evalQF]
  · split
    · rename_i ha
      have hden : evalDen x.den t = t * evalDen ⟨x.den.s, x.den.a - 1, x.den.b, x.den.c, x.den.d⟩ t := by
        unfold evalDen; conv_lhs => rw [(Nat.sub_add_cancel ha).symm, pow_succ]
        ring
      have hne := evalDen_ne_Ioo (x := ⟨x.den.s, x.den.a - 1, x.den.b, x.den.c, x.den.d⟩) hx ht
      simp only [evalQF]; rw [hden]; field_simp [ne_of_gt ht.1, hne]
    · simp only [evalQF, evalZ_cons]; ring
private lemma qfHalf_sound (x : QF) (t : ℝ) : evalQF (qfHalf x) t = evalQF x t / 2 := by
  simp only [evalQF, qfHalf, evalDen, Nat.cast_mul, Nat.cast_ofNat]; ring
private lemma qfSimp_sound (n : ℕ) (x : QF) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) (hx : x.den.s ≠ 0) :
    evalQF (qfSimp n x) t = evalQF x t := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    unfold qfSimp; split
    · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      set x' : QF := ⟨divT x.p0, divT x.p1, divT x.p2, divT x.p3, ⟨x.den.s, x.den.a - 1, x.den.b, x.den.c, x.den.d⟩⟩
      have hstep : evalQF x' t = evalQF x t := by
        have hden : evalDen x.den t = t * evalDen x'.den t := by
          unfold evalDen; dsimp [x']; conv_lhs => rw [(Nat.sub_add_cancel h.1.1.1.1).symm, pow_succ]
          ring
        have hne := evalDen_ne_Ioo (x := x'.den) hx ht
        simp only [evalQF]; rw [hden]; field_simp [ne_of_gt ht.1, hne]
        linear_combination evalZ_divT x.p0 h.1.1.1.2 t + evalZ_divT x.p1 h.1.1.2 t * wFn t +
          (evalZ_divT x.p2 h.1.2 t + evalZ_divT x.p3 h.2 t * wFn t) * √(UFn t)
      exact (ih x' hx).trans hstep
    · split
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hs2 : 2 * (x.den.s / 2) = x.den.s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1.1.1.1)
        have hne_s : x.den.s / 2 ≠ 0 := fun hz => hx (by rw [← hs2, hz, mul_zero])
        set x' : QF := ⟨div2 x.p0, div2 x.p1, div2 x.p2, div2 x.p3, ⟨x.den.s / 2, x.den.a, x.den.b, x.den.c, x.den.d⟩⟩
        have hstep : evalQF x' t = evalQF x t := by
          have hden : evalDen x.den t = 2 * evalDen x'.den t := by
            unfold evalDen; dsimp [x']
            have : (x.den.s : ℝ) = 2 * ((x.den.s / 2 : ℕ) : ℝ) := by exact_mod_cast hs2.symm
            rw [this]; ring
          have hne := evalDen_ne_Ioo (x := x'.den) hne_s ht
          simp only [evalQF]; rw [hden]; field_simp [hne]
          linear_combination evalZ_div2 x.p0 h.1.1.1.2 t + evalZ_div2 x.p1 h.1.1.2 t * wFn t +
            (evalZ_div2 x.p2 h.1.2 t + evalZ_div2 x.p3 h.2 t * wFn t) * √(UFn t)
        exact (ih x' hne_s).trans hstep
      · rfl
private lemma eval_mulQW (a1 b1 a2 b2 : PolyZ) {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) :
    evalZ (mulQW a1 b1 a2 b2).1 t + evalZ (mulQW a1 b1 a2 b2).2 t * wFn t =
    (evalZ a1 t + evalZ b1 t * wFn t) * (evalZ a2 t + evalZ b2 t * wFn t) := by
  simp only [mulQW, evalZ_addZ, evalZ_mulZ, evalZ_W2Z]
  linear_combination -(evalZ b1 t * evalZ b2 t) * wFn_sq ht
private lemma qfMul_sound (x y : QF) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4))
    (hx : x.den.s ≠ 0) (hy : y.den.s ≠ 0) : evalQF (qfMul x y) t = evalQF x t * evalQF y t := by
  unfold qfMul; split
  · rename_i h; simp only [Bool.or_eq_true] at h
    cases h with | inl h1 => rw [qfIsZero_sound x h1]; simp [evalQF] | inr h2 => rw [qfIsZero_sound y h2]; simp [evalQF]
  · have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
    have ht5 : (64 : ℝ) * t ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 (ne_of_gt ht.1))
    have hU_sq : evalZ q_U.p0 t + evalZ q_U.p1 t * wFn t = 64 * t ^ 5 * UFn t := by
      have hU := evalQF_q_U ht
      have hp : q_U.p2 = [] ∧ q_U.p3 = [] := ⟨rfl, rfl⟩
      have hd : evalDen q_U.den t = 64 * t ^ 5 := by simp [q_U, evalDen]
      unfold evalQF at hU; rw [hp.1, hp.2, hd] at hU; simp only [evalZ_nil, zero_mul, add_zero] at hU
      have := (div_eq_iff ht5).mp hU; linarith
    have hsU := Real.sq_sqrt (le_of_lt (UFn_pos ht'))
    have hden_eq : evalDen ⟨x.den.s * y.den.s * 64, x.den.a + y.den.a + 5, x.den.b + y.den.b,
        x.den.c + y.den.c, x.den.d + y.den.d⟩ t = evalDen x.den t * evalDen y.den t * (64 * t ^ 5) := by
      unfold evalDen; push_cast; simp only [pow_add]; ring
    have he0 := eval_mulQW x.p0 x.p1 y.p0 y.p1 ht'
    have he1 := eval_mulQW x.p2 x.p3 y.p2 y.p3 ht'
    have he2 := eval_mulQW (mulQW x.p2 x.p3 y.p2 y.p3).1 (mulQW x.p2 x.p3 y.p2 y.p3).2 q_U.p0 q_U.p1 ht'
    have hcc := eval_mulQW x.p0 x.p1 y.p2 y.p3 ht'
    have hdd := eval_mulQW x.p2 x.p3 y.p0 y.p1 ht'
    have hdx := evalDen_ne_Ioo hx ht; have hdy := evalDen_ne_Ioo hy ht
    dsimp only [evalQF]
    simp only [evalZ_trimZ, evalZ_addZ, evalZ_mulFactor]
    rw [show evalDen ⟨x.den.s * y.den.s * 64, x.den.a + y.den.a + 5, x.den.b + y.den.b,
        x.den.c + y.den.c, x.den.d + y.den.d⟩ t = evalDen x.den t * evalDen y.den t * (64 * t ^ 5) from hden_eq]
    field_simp [hdx, hdy, ne_of_gt ht.1]
    simp only [evalDen, Nat.cast_ofNat, pow_zero, mul_one]
    linear_combination 64 * t ^ 5 * he0 + he2 + he1 * (evalZ q_U.p0 t + evalZ q_U.p1 t * wFn t) +
      (evalZ x.p2 t + evalZ x.p3 t * wFn t) * (evalZ y.p2 t + evalZ y.p3 t * wFn t) * (hU_sq - 64 * t ^ 5 * hsU) +
      64 * t ^ 5 * √(UFn t) * (hcc + hdd)
private lemma qfEqB_sound (x y : QF) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4))
    (hx : x.den.s ≠ 0) (hy : y.den.s ≠ 0) (h : qfEqB x y = true) : evalQF x t = evalQF y t := by
  have hz := qfIsZero_sound _ (t := t) h; rw [qfSub_sound x y ht hx hy] at hz; linarith
private lemma hasDerivAt_wFn {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) :
    HasDerivAt wFn (evalZ W2pZ t / (2 * wFn t)) t := (hasDerivAt_W2 t).sqrt (ne_of_gt (W2_pos ht))
private lemma hasDerivAt_evalDen_Ioo (x : Den) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) :
    HasDerivAt (evalDen x) (evalDen x t * evalZ (dDenPoly x) t / (t * (1 - 2 * t) * (1 - 4 * t) * W2 t)) t := by
  have ht0 := ne_of_gt ht.1
  have h12 : 1 - 2 * t ≠ 0 := by linarith [ht.2]
  have h14 : 1 - 4 * t ≠ 0 := by linarith [ht.2]
  have hW0 := ne_of_gt (W2_pos ⟨by linarith [ht.1], ht.2⟩)
  have h1 := (hasDerivAt_pow x.a t).const_mul (x.s : ℝ)
  have h2 : HasDerivAt (fun y => (1 - 2 * y) ^ x.b) ((x.b : ℝ) * (1 - 2 * t) ^ (x.b - 1) * (-2)) t :=
    ((hasDerivAt_pow x.b (1 - 2 * t)).comp t ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2))).congr_deriv (by ring)
  have h3 : HasDerivAt (fun y => (1 - 4 * y) ^ x.c) ((x.c : ℝ) * (1 - 4 * t) ^ (x.c - 1) * (-4)) t :=
    ((hasDerivAt_pow x.c (1 - 4 * t)).comp t ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 4))).congr_deriv (by ring)
  have h4 : HasDerivAt (fun y => W2 y ^ x.d) ((x.d : ℝ) * W2 t ^ (x.d - 1) * evalZ W2pZ t) t :=
    (hasDerivAt_pow x.d (W2 t)).comp t (hasDerivAt_W2 t)
  have hpa : ∀ (r : ℝ) (n : ℕ), r * ((n : ℝ) * r ^ (n - 1)) = (n : ℝ) * r ^ n := fun r n => by
    cases n with | zero => simp | succ n' => simp [pow_succ]; ring
  have hd_raw : HasDerivAt (evalDen x)
      (((x.s : ℝ) * (x.a * t ^ (x.a - 1)) * (1 - 2 * t) ^ x.b + (x.s : ℝ) * t ^ x.a * (x.b * (1 - 2 * t) ^ (x.b - 1) * -2)) *
        (1 - 4 * t) ^ x.c * W2 t ^ x.d +
       ((x.s : ℝ) * t ^ x.a * (1 - 2 * t) ^ x.b) * (x.c * (1 - 4 * t) ^ (x.c - 1) * -4) * W2 t ^ x.d +
       ((x.s : ℝ) * t ^ x.a * (1 - 2 * t) ^ x.b * (1 - 4 * t) ^ x.c) * (x.d * W2 t ^ (x.d - 1) * evalZ W2pZ t)) t := by
    refine (((h1.mul h2).mul h3).mul h4).congr_deriv ?_; simp only [Pi.mul_apply]; ring
  refine hd_raw.congr_deriv ?_
  have hden_d : t * (1 - 2 * t) * (1 - 4 * t) * W2 t *
      (((x.s : ℝ) * (x.a * t ^ (x.a - 1)) * (1 - 2 * t) ^ x.b + (x.s : ℝ) * t ^ x.a * (x.b * (1 - 2 * t) ^ (x.b - 1) * -2)) *
        (1 - 4 * t) ^ x.c * W2 t ^ x.d +
       ((x.s : ℝ) * t ^ x.a * (1 - 2 * t) ^ x.b) * (x.c * (1 - 4 * t) ^ (x.c - 1) * -4) * W2 t ^ x.d +
       ((x.s : ℝ) * t ^ x.a * (1 - 2 * t) ^ x.b * (1 - 4 * t) ^ x.c) * (x.d * W2 t ^ (x.d - 1) * evalZ W2pZ t)) =
      evalDen x t * evalZ (dDenPoly x) t := by
    simp only [dDenPoly, evalZ_addZ, evalZ_scaleZ, evalZ_mulFactor, evalDen,
      Int.cast_natCast, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, pow_zero, pow_one,
      evalZ_cons, evalZ_nil, mul_zero, add_zero, mul_one, one_mul, Nat.cast_one]
    linear_combination
      (x.s : ℝ) * (1 - 2 * t) ^ x.b * (1 - 4 * t) ^ x.c * W2 t ^ x.d * (1 - 2 * t) * (1 - 4 * t) * W2 t * hpa t x.a +
      (x.s : ℝ) * t ^ x.a * (1 - 4 * t) ^ x.c * W2 t ^ x.d * (-2) * t * (1 - 4 * t) * W2 t * hpa (1 - 2 * t) x.b +
      (x.s : ℝ) * t ^ x.a * (1 - 2 * t) ^ x.b * W2 t ^ x.d * (-4) * t * (1 - 2 * t) * W2 t * hpa (1 - 4 * t) x.c +
      (x.s : ℝ) * t ^ x.a * (1 - 2 * t) ^ x.b * (1 - 4 * t) ^ x.c * evalZ W2pZ t * t * (1 - 2 * t) * (1 - 4 * t) * hpa (W2 t) x.d
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ht0 h12) h14) hW0)]
  linear_combination hden_d

private lemma evalDen_succ (d : Den) (t : ℝ) :
    evalDen ⟨2 * d.s, d.a + 1, d.b + 1, d.c + 1, d.d + 1⟩ t =
      2 * t * (1 - 2 * t) * (1 - 4 * t) * W2 t * evalDen d t := by
  simp only [evalDen, Nat.cast_mul, Nat.cast_ofNat, pow_succ]; ring

private lemma qfDeriv_alg {p0 p1 p2 p3 dp0 dp1 dp2 dp3 w W Wp sU uUp D dD t : ℝ}
    (hsq : w ^ 2 = W) (hD : D ≠ 0) (ht : t ≠ 0) (h12 : 1 - 2 * t ≠ 0) (h14 : 1 - 4 * t ≠ 0) (hW : W ≠ 0) (hw : w ≠ 0) :
    ((dp0 + (dp1 * w + p1 * (Wp / (2 * w))) +
      ((dp2 + (dp3 * w + p3 * (Wp / (2 * w)))) * sU + (p2 + p3 * w) * (sU * uUp))) * D -
      (p0 + p1 * w + (p2 + p3 * w) * sU) * (D * dD / (t * (1 - 2 * t) * (1 - 4 * t) * W))) / D ^ 2 =
    ((2 * (t * (1 - 2 * t) * (1 - 4 * t) * W) * dp0 - 2 * dD * p0) +
      ((2 * (t * (1 - 2 * t) * (1 - 4 * t) * W) * dp1 - 2 * dD * p1) + t * (1 - 2 * t) * (1 - 4 * t) * (p1 * Wp)) * w +
      (2 * (t * (1 - 2 * t) * (1 - 4 * t) * W) * dp2 - 2 * dD * p2) * sU +
      ((2 * (t * (1 - 2 * t) * (1 - 4 * t) * W) * dp3 - 2 * dD * p3) + t * (1 - 2 * t) * (1 - 4 * t) * (p3 * Wp)) * w * sU) /
      (2 * (t * (1 - 2 * t) * (1 - 4 * t) * W) * D) +
      (p2 * sU + p3 * w * sU) / D * uUp := by
  set K := t * (1 - 2 * t) * (1 - 4 * t) * W
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ht h12) h14) hW
  field_simp [hD, hK, hw]
  linear_combination -((p1 + p3 * sU) * Wp * t * (1 - 2 * t) * (1 - 4 * t)) * hsq

private lemma hasDerivAt_evalQF_no_sU (x : QF) (hc : x.p2 = []) (hd : x.p3 = [])
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) (hx : x.den.s ≠ 0) :
    HasDerivAt (evalQF x) (evalQF (qfDeriv x) t) t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hwp := ne_of_gt (wFn_pos ht'); have hsq := wFn_sq ht'
  have hW0 := ne_of_gt (W2_pos ht'); have hdt := ne_of_gt (evalDen_pos_Ioo hx ht)
  have ht0 := ne_of_gt ht.1
  have h12 : 1 - 2 * t ≠ 0 := by linarith [ht.2]
  have h14 : 1 - 4 * t ≠ 0 := by linarith [ht.2]
  have hnum_d := (hasDerivAt_evalZ x.p0 t).add ((hasDerivAt_evalZ x.p1 t).mul (hasDerivAt_wFn ht'))
  have hq_d : HasDerivAt (evalQF x) _ t := (hnum_d.div (hasDerivAt_evalDen_Ioo x.den ht) hdt).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp only [evalQF, hc, hd, evalZ_nil, zero_mul, add_zero, Pi.add_apply, Pi.mul_apply, Pi.div_apply])
  refine hq_d.congr_deriv ?_
  unfold qfDeriv; split
  · rename_i hz
    have h0 : evalQF x = fun _ => 0 := funext fun s => qfIsZero_sound x hz
    have hqd0 : deriv (evalQF x) t = 0 := by rw [h0]; exact deriv_const t (0 : ℝ)
    have hq_d' : HasDerivAt (evalQF x) _ t := hq_d
    rw [← hq_d'.deriv, hqd0]; simp only [evalQF, evalZ_nil, zero_mul, add_zero, zero_div]
  · dsimp only
    have hmul_ne : (qfMul ⟨[],[],x.p2,x.p3,x.den⟩ q_Up2U).den.s ≠ 0 := qfMul_den_ne hx q_s_ne_Up
    rw [qfSimp_sound 12 _ ht (qfAdd_den_ne (Nat.mul_ne_zero (by decide) hx) hmul_ne),
        qfAdd_sound _ _ ht (Nat.mul_ne_zero (by decide) hx) hmul_ne,
        qfMul_sound ⟨[],[],x.p2,x.p3,x.den⟩ q_Up2U ht hx q_s_ne_Up]
    have hm0 : evalQF ⟨[],[],x.p2,x.p3,x.den⟩ t = 0 := by simp only [evalQF, hc, hd, evalZ_nil, zero_mul, add_zero, zero_div]
    rw [hm0, zero_mul, add_zero]
    have h := qfDeriv_alg (p0 := evalZ x.p0 t) (p1 := evalZ x.p1 t) (p2 := 0) (p3 := 0)
      (dp0 := evalZ (derivZ x.p0) t) (dp1 := evalZ (derivZ x.p1) t) (dp2 := 0) (dp3 := 0)
      (w := wFn t) (W := W2 t) (Wp := evalZ W2pZ t) (sU := √(UFn t)) (uUp := 0)
      (D := evalDen x.den t) (dD := evalZ (dDenPoly x.den) t) (t := t) hsq hdt ht0 h12 h14 hW0 hwp
    have hRHS : evalQF
        { p0 := trimZ (subZ (mulZ (mulFactor [1] 2 1 1 1 1) (derivZ x.p0)) (mulZ (scaleZ 2 (dDenPoly x.den)) x.p0)),
          p1 := trimZ (addZ (subZ (mulZ (mulFactor [1] 2 1 1 1 1) (derivZ x.p1)) (mulZ (scaleZ 2 (dDenPoly x.den)) x.p1))
            (mulFactor (mulZ x.p1 W2pZ) 1 1 1 1 0)),
          p2 := trimZ (subZ (mulZ (mulFactor [1] 2 1 1 1 1) (derivZ x.p2)) (mulZ (scaleZ 2 (dDenPoly x.den)) x.p2)),
          p3 := trimZ (addZ (subZ (mulZ (mulFactor [1] 2 1 1 1 1) (derivZ x.p3)) (mulZ (scaleZ 2 (dDenPoly x.den)) x.p3))
            (mulFactor (mulZ x.p3 W2pZ) 1 1 1 1 0)),
          den := { s := 2 * x.den.s, a := x.den.a + 1, b := x.den.b + 1, c := x.den.c + 1, d := x.den.d + 1 } } t =
      ((2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) * evalZ (derivZ x.p0) t - 2 * evalZ (dDenPoly x.den) t * evalZ x.p0 t) +
        ((2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) * evalZ (derivZ x.p1) t - 2 * evalZ (dDenPoly x.den) t * evalZ x.p1 t) +
          t * (1 - 2 * t) * (1 - 4 * t) * (evalZ x.p1 t * evalZ W2pZ t)) * wFn t) /
        (2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) * evalDen x.den t) := by
      simp only [evalQF, hc, hd, evalDen_succ, evalZ_trimZ, evalZ_subZ, evalZ_addZ, evalZ_mulZ, evalZ_scaleZ,
        evalZ_mulFactor, evalZ_nil, derivZ, zero_mul, mul_zero]
      have hB : evalDen ⟨2, 1, 1, 1, 1⟩ t = 2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) := by
        simp only [evalDen, Nat.cast_ofNat, pow_one]; ring
      have hB1 : evalDen ⟨1, 1, 1, 1, 0⟩ t = t * (1 - 2 * t) * (1 - 4 * t) := by
        simp only [evalDen, Nat.cast_one, pow_zero, pow_one, one_mul, mul_one]
      rw [hB, hB1]; simp only [evalZ_cons, evalZ_nil, mul_zero, add_zero, Int.cast_one]; ring
    rw [hRHS]
    simpa only [Pi.add_apply, Pi.mul_apply, mul_zero, zero_mul, add_zero, zero_add, sub_zero] using h

private lemma hasDerivAt_UFn {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) :
    HasDerivAt UFn (2 * UFn t * evalQF q_Up2U t) t := by
  have hd := (hasDerivAt_evalQF_no_sU q_U rfl rfl ht (by decide)).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs => (evalQF_q_U hs).symm)
  refine hd.congr_deriv ?_
  rw [qfEqB_sound _ _ ht (qfDeriv_den_ne q_s_ne_U) (qfMul_den_ne (qfMulPoly_den_ne [2] q_s_ne_U) q_s_ne_Up) cert_U_deriv,
      qfMul_sound _ _ ht (qfMulPoly_den_ne [2] q_s_ne_U) q_s_ne_Up, qfMulPoly_sound [2] q_U t, evalQF_q_U ht]
  simp only [evalZ_cons, evalZ_nil]; push_cast; ring

private lemma hasDerivAt_evalQF (x : QF) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) (hx : x.den.s ≠ 0) :
    HasDerivAt (evalQF x) (evalQF (qfDeriv x) t) t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hwp := ne_of_gt (wFn_pos ht'); have hsq := wFn_sq ht'
  have hW0 := ne_of_gt (W2_pos ht'); have hdt := ne_of_gt (evalDen_pos_Ioo hx ht)
  have ht0 := ne_of_gt ht.1
  have h12 : 1 - 2 * t ≠ 0 := by linarith [ht.2]
  have h14 : 1 - 4 * t ≠ 0 := by linarith [ht.2]
  have hsU_d : HasDerivAt (fun s => √(UFn s)) (√(UFn t) * evalQF q_Up2U t) t := by
    refine ((hasDerivAt_UFn ht).sqrt (ne_of_gt (UFn_pos ht'))).congr_deriv ?_
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (UFn_pos ht'))]; rw [Real.sq_sqrt (le_of_lt (UFn_pos ht'))]; ring
  have h1_d := (hasDerivAt_evalZ x.p0 t).add ((hasDerivAt_evalZ x.p1 t).mul (hasDerivAt_wFn ht'))
  have h2_d := ((hasDerivAt_evalZ x.p2 t).add ((hasDerivAt_evalZ x.p3 t).mul (hasDerivAt_wFn ht'))).mul hsU_d
  have hq_d : HasDerivAt (evalQF x) _ t := (h1_d.add h2_d).div (hasDerivAt_evalDen_Ioo x.den ht) hdt
  refine hq_d.congr_deriv ?_
  unfold qfDeriv; split
  · rename_i hz
    have h0 : evalQF x = fun _ => 0 := funext fun s => qfIsZero_sound x hz
    have hqd0 : deriv (evalQF x) t = 0 := by rw [h0]; simp
    rw [← hq_d.deriv, hqd0]; simp [evalQF]
  · dsimp only
    have hmul_ne : (qfMul ⟨[],[],x.p2,x.p3,x.den⟩ q_Up2U).den.s ≠ 0 := qfMul_den_ne hx q_s_ne_Up
    rw [qfSimp_sound 12 _ ht (qfAdd_den_ne (Nat.mul_ne_zero (by decide) hx) hmul_ne),
        qfAdd_sound _ _ ht (Nat.mul_ne_zero (by decide) hx) hmul_ne,
        qfMul_sound ⟨[],[],x.p2,x.p3,x.den⟩ q_Up2U ht hx q_s_ne_Up]
    have h := qfDeriv_alg (p0 := evalZ x.p0 t) (p1 := evalZ x.p1 t) (p2 := evalZ x.p2 t) (p3 := evalZ x.p3 t)
      (dp0 := evalZ (derivZ x.p0) t) (dp1 := evalZ (derivZ x.p1) t) (dp2 := evalZ (derivZ x.p2) t) (dp3 := evalZ (derivZ x.p3) t)
      (w := wFn t) (W := W2 t) (Wp := evalZ W2pZ t) (sU := √(UFn t)) (uUp := evalQF q_Up2U t)
      (D := evalDen x.den t) (dD := evalZ (dDenPoly x.den) t) (t := t) hsq hdt ht0 h12 h14 hW0 hwp
    have hRHS : evalQF
        { p0 := trimZ (subZ (mulZ (mulFactor [1] 2 1 1 1 1) (derivZ x.p0)) (mulZ (scaleZ 2 (dDenPoly x.den)) x.p0)),
          p1 := trimZ (addZ (subZ (mulZ (mulFactor [1] 2 1 1 1 1) (derivZ x.p1)) (mulZ (scaleZ 2 (dDenPoly x.den)) x.p1))
            (mulFactor (mulZ x.p1 W2pZ) 1 1 1 1 0)),
          p2 := trimZ (subZ (mulZ (mulFactor [1] 2 1 1 1 1) (derivZ x.p2)) (mulZ (scaleZ 2 (dDenPoly x.den)) x.p2)),
          p3 := trimZ (addZ (subZ (mulZ (mulFactor [1] 2 1 1 1 1) (derivZ x.p3)) (mulZ (scaleZ 2 (dDenPoly x.den)) x.p3))
            (mulFactor (mulZ x.p3 W2pZ) 1 1 1 1 0)),
          den := { s := 2 * x.den.s, a := x.den.a + 1, b := x.den.b + 1, c := x.den.c + 1, d := x.den.d + 1 } } t +
        evalQF { p0 := [], p1 := [], p2 := x.p2, p3 := x.p3, den := x.den } t * evalQF q_Up2U t =
      ((2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) * evalZ (derivZ x.p0) t - 2 * evalZ (dDenPoly x.den) t * evalZ x.p0 t) +
        ((2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) * evalZ (derivZ x.p1) t - 2 * evalZ (dDenPoly x.den) t * evalZ x.p1 t) +
          t * (1 - 2 * t) * (1 - 4 * t) * (evalZ x.p1 t * evalZ W2pZ t)) * wFn t +
        (2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) * evalZ (derivZ x.p2) t - 2 * evalZ (dDenPoly x.den) t * evalZ x.p2 t) * √(UFn t) +
        ((2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) * evalZ (derivZ x.p3) t - 2 * evalZ (dDenPoly x.den) t * evalZ x.p3 t) +
          t * (1 - 2 * t) * (1 - 4 * t) * (evalZ x.p3 t * evalZ W2pZ t)) * wFn t * √(UFn t)) /
        (2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) * evalDen x.den t) +
        (evalZ x.p2 t * √(UFn t) + evalZ x.p3 t * wFn t * √(UFn t)) / evalDen x.den t * evalQF q_Up2U t := by
      simp only [evalQF, evalDen_succ, evalZ_trimZ, evalZ_subZ, evalZ_addZ, evalZ_mulZ, evalZ_scaleZ, evalZ_mulFactor,
        evalZ_nil, zero_mul, zero_add]
      have hB : evalDen ⟨2, 1, 1, 1, 1⟩ t = 2 * (t * (1 - 2 * t) * (1 - 4 * t) * W2 t) := by
        simp only [evalDen, Nat.cast_ofNat, pow_one]; ring
      have hB1 : evalDen ⟨1, 1, 1, 1, 0⟩ t = t * (1 - 2 * t) * (1 - 4 * t) := by
        simp only [evalDen, Nat.cast_one, pow_zero, pow_one, one_mul, mul_one]
      rw [hB, hB1]; simp only [evalZ_cons, evalZ_nil, mul_zero, add_zero, Int.cast_one]; ring
    rw [hRHS]; simpa only [Pi.add_apply, Pi.mul_apply] using h

/-! ## 4. Legendre 微分方程式と `L_4(R) = 0` -/

private lemma one_sub_m_sin_sq_lb {m : ℝ} (θ : ℝ) : min 1 (1 - m) ≤ 1 - m * sin θ ^ 2 := by
  have hs0 := sq_nonneg (sin θ); have hs1 := sin_sq_le_one θ
  by_cases h : 0 ≤ m
  · exact (min_le_right 1 (1 - m)).trans (by nlinarith)
  · exact (min_le_left 1 (1 - m)).trans (by nlinarith)
private lemma one_sub_m_sin_sq_pos {m : ℝ} (hm : m < 1) (θ : ℝ) : 0 < 1 - m * sin θ ^ 2 :=
  lt_of_lt_of_le (lt_min one_pos (by linarith)) (one_sub_m_sin_sq_lb θ)

private lemma hasDerivAt_K_ell_raw {m : ℝ} (hm : m < 1) :
    HasDerivAt K_ell (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ 2 / (2 * (1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))) m := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
  set δ := min (1 : ℝ) (1 - m) / 4; set ε := min (1 : ℝ) (1 - m) / 2
  have hmin : 0 < min (1 : ℝ) (1 - m) := lt_min one_pos (by linarith)
  have hδ : 0 < δ := div_pos hmin (by norm_num); have hε : 0 < ε := div_pos hmin (by norm_num)
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  let F : ℝ → ℝ → ℝ := fun s θ => 1 / √(1 - s * sin θ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun s θ => sin θ ^ 2 / (2 * (1 - s * sin θ ^ 2) * √(1 - s * sin θ ^ 2))
  have hlb_fn : ∀ θ s, s ∈ Metric.ball m δ → ε ≤ 1 - s * sin θ ^ 2 := fun θ s hs => by
    have hsm := abs_lt.mp (by simpa [Real.dist_eq] using hs : |s - m| < δ)
    have hmul : (s - m) * sin θ ^ 2 ≤ δ := (mul_le_mul_of_nonneg_right (le_of_lt hsm.2) (sq_nonneg _)).trans
      (by nlinarith [sin_sq_le_one θ, hδ])
    linarith [one_sub_m_sin_sq_lb (m := m) θ, show ε = min (1 : ℝ) (1 - m) / 2 from rfl, show δ = min (1 : ℝ) (1 - m) / 4 from rfl]
  have hcontF : ∀ s, s < 1 → Continuous (F s) := fun s hs1 =>
    continuous_const.div ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt)
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hs1 θ)))
  have hcontF' : Continuous (F' m) := (continuous_sin.pow 2).div
    ((continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2)))).mul
     ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt))
    (fun θ => mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (one_sub_m_sin_sq_pos hm θ)))
      (ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm θ))))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds m hδ)
    (eventually_of_mem (Metric.ball_mem_nhds m hδ) fun s hs =>
      (hcontF s (by
        have hsm := abs_lt.mp (by simpa [Real.dist_eq] using hs : |s - m| < δ)
        linarith [hsm.2, show δ = min (1 : ℝ) (1 - m) / 4 from rfl, min_le_right (1 : ℝ) (1 - m)])).aestronglyMeasurable)
    (hcontF m hm).integrableOn_Ioc hcontF'.aestronglyMeasurable
    (Eventually.of_forall fun θ s hs => by
      have hlb := hlb_fn θ s hs; have hd := lt_of_lt_of_le hε hlb
      have hsl := Real.sqrt_le_sqrt hlb
      simp only [F', Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sin θ ^ 2 / (2 * (1 - s * sin θ ^ 2) * √(1 - s * sin θ ^ 2)) by positivity)]
      exact div_le_div₀ (by norm_num) (sin_sq_le_one θ) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hlb (by norm_num)) hsl (Real.sqrt_nonneg _) (by positivity)))
    (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne) (C := (1 / (2 * ε * √ε) : ℝ)))
    (Eventually.of_forall fun θ s hs => by
      have hd := lt_of_lt_of_le hε (hlb_fn θ s hs)
      have hlin : HasDerivAt (fun r => 1 - r * sin θ ^ 2) (-(sin θ ^ 2)) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).mul_const (sin θ ^ 2))).congr_deriv (by ring)
      refine (((hlin.sqrt (ne_of_gt hd)).inv (ne_of_gt (Real.sqrt_pos.mpr hd))).congr_of_eventuallyEq
        (Eventually.of_forall fun r => by simp [F])).congr_deriv ?_
      simp only [F']
      have hsne := ne_of_gt (Real.sqrt_pos.mpr hd)
      field_simp [hsne, ne_of_gt hd]
      have h3 : √(1 - sin θ ^ 2 * s) ^ 3 = (1 - sin θ ^ 2 * s) * √(1 - sin θ ^ 2 * s) := by
        calc √(1 - sin θ ^ 2 * s) ^ 3 = √(1 - sin θ ^ 2 * s) ^ 2 * √(1 - sin θ ^ 2 * s) := by ring
          _ = (1 - sin θ ^ 2 * s) * √(1 - sin θ ^ 2 * s) := by rw [Real.sq_sqrt (by rw [mul_comm]; linarith [hd])]
      rw [h3])).2
  rw [show K_ell = fun s => ∫ θ, F s θ ∂μ by ext s; simp [K_ell, F, μ, intervalIntegral.integral_of_le hpi],
      intervalIntegral.integral_of_le hpi]; exact hres

private lemma hasDerivAt_E_ell_raw {m : ℝ} (hm : m < 1) :
    HasDerivAt E_ell (∫ θ in (0 : ℝ)..(π / 2), -(sin θ ^ 2) / (2 * √(1 - m * sin θ ^ 2))) m := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
  set δ := min (1 : ℝ) (1 - m) / 4; set ε := min (1 : ℝ) (1 - m) / 2
  have hmin : 0 < min (1 : ℝ) (1 - m) := lt_min one_pos (by linarith)
  have hδ : 0 < δ := div_pos hmin (by norm_num); have hε : 0 < ε := div_pos hmin (by norm_num)
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  let F : ℝ → ℝ → ℝ := fun s θ => √(1 - s * sin θ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun s θ => -(sin θ ^ 2) / (2 * √(1 - s * sin θ ^ 2))
  have hlb_fn : ∀ θ s, s ∈ Metric.ball m δ → ε ≤ 1 - s * sin θ ^ 2 := fun θ s hs => by
    have hsm := abs_lt.mp (by simpa [Real.dist_eq] using hs : |s - m| < δ)
    have hmul : (s - m) * sin θ ^ 2 ≤ δ := (mul_le_mul_of_nonneg_right (le_of_lt hsm.2) (sq_nonneg _)).trans
      (by nlinarith [sin_sq_le_one θ, hδ])
    linarith [one_sub_m_sin_sq_lb (m := m) θ, show ε = min (1 : ℝ) (1 - m) / 2 from rfl, show δ = min (1 : ℝ) (1 - m) / 4 from rfl]
  have hcontE : ∀ s, Continuous (F s) := fun s => (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt
  have hcontE' : Continuous (F' m) := (continuous_sin.pow 2).neg.div (continuous_const.mul (hcontE m))
    (fun θ => mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm θ))))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds m hδ)
    (eventually_of_mem (Metric.ball_mem_nhds m hδ) fun s _ => (hcontE s).aestronglyMeasurable)
    (hcontE m).integrableOn_Ioc hcontE'.aestronglyMeasurable
    (Eventually.of_forall fun θ s hs => by
      have hlb := hlb_fn θ s hs; have hd := lt_of_lt_of_le hε hlb
      have hsl := Real.sqrt_le_sqrt hlb
      simp only [F', Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg (sin θ)),
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr hd))]
      exact div_le_div₀ (by norm_num) (sin_sq_le_one θ) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hε)) (by linarith))
    (integrableOn_const (μ := volume) (C := (1 / (2 * √ε) : ℝ)) (hs := measure_Ioc_lt_top.ne))
    (Eventually.of_forall fun θ s hs => by
      have hd := lt_of_lt_of_le hε (hlb_fn θ s hs)
      have hlin : HasDerivAt (fun r => 1 - r * sin θ ^ 2) (-(sin θ ^ 2)) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).mul_const (sin θ ^ 2))).congr_deriv (by ring)
      exact (hlin.sqrt (ne_of_gt hd)).congr_deriv (by simp [F']))).2
  rw [show E_ell = fun s => ∫ θ, F s θ ∂μ by ext s; simp [E_ell, F, μ, intervalIntegral.integral_of_le hpi],
      intervalIntegral.integral_of_le hpi]; exact hres

private lemma int_inv_d32_eq {m : ℝ} (hm : m < 1) (hm0 : m ≠ 0) :
    (∫ θ in (0 : ℝ)..(π / 2), 1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))) = E_ell m / (1 - m) := by
  let g : ℝ → ℝ := fun θ => sin θ * cos θ / √(1 - m * sin θ ^ 2)
  let g' : ℝ → ℝ := fun θ => (√(1 - m * sin θ ^ 2) - (1 - m) * (1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2)))) / m
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 2), HasDerivAt g (g' θ) θ := fun θ _ => by
    have hd := one_sub_m_sin_sq_pos hm θ; have hsne := ne_of_gt (Real.sqrt_pos.mpr hd)
    have hinner : HasDerivAt (fun φ => 1 - m * sin φ ^ 2) (-2 * m * sin θ * cos θ) θ :=
      ((hasDerivAt_const θ (1 : ℝ)).sub (((hasDerivAt_sin θ).pow 2).const_mul m)).congr_deriv (by ring)
    refine (((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).div (hinner.sqrt (ne_of_gt hd)) hsne).congr_deriv ?_
    have hsq := Real.sq_sqrt (le_of_lt hd); have hsc := sin_sq_add_cos_sq θ
    rw [show m * sin θ ^ 2 = sin θ ^ 2 * m by ring] at hd hsne hsq ⊢
    simp only [g']; field_simp [hsne, ne_of_gt hd, hm0]
    rw [show (sin * cos) θ = sin θ * cos θ from rfl, hsq]
    have hcos : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [hsc]
    linear_combination (m - m ^ 2 * sin θ ^ 2) * hcos
  have hI1 : IntervalIntegrable (fun θ => √(1 - m * sin θ ^ 2)) volume 0 (π / 2) :=
    ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun θ => 1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))) volume 0 (π / 2) :=
    (continuous_const.div ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).mul
      ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt))
      (fun θ => mul_ne_zero (ne_of_gt (one_sub_m_sin_sq_pos hm θ))
        (ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm θ))))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hI1.sub (hI2.const_mul (1 - m))).div_const m)
  rw [show g (π / 2) = 0 by simp [g, cos_pi_div_two], show g 0 = 0 by simp [g], sub_self] at hftc
  have hlin : (∫ θ in (0 : ℝ)..(π / 2), g' θ) =
      (E_ell m - (1 - m) * ∫ θ in (0 : ℝ)..(π / 2), 1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))) / m := by
    change (∫ θ in (0 : ℝ)..(π / 2), (√(1 - m * sin θ ^ 2) - (1 - m) * (1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2)))) / m) = _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hI1 (hI2.const_mul (1 - m)), intervalIntegral.integral_const_mul, E_ell]
  rw [hlin, div_eq_zero_iff] at hftc; have := hftc.resolve_right hm0
  field_simp [show 1 - m ≠ 0 by linarith]; linarith

private lemma hasDerivAt_K_ell {m : ℝ} (hm : m < 1) (hm0 : m ≠ 0) :
    HasDerivAt K_ell ((E_ell m - (1 - m) * K_ell m) / (2 * m * (1 - m))) m := by
  refine (hasDerivAt_K_ell_raw hm).congr_deriv ?_
  have hI1 : IntervalIntegrable (fun θ => 1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))) volume 0 (π / 2) :=
    (continuous_const.div ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).mul
      ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt))
      (fun θ => mul_ne_zero (ne_of_gt (one_sub_m_sin_sq_pos hm θ))
        (ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm θ))))).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun θ => 1 / √(1 - m * sin θ ^ 2)) volume 0 (π / 2) :=
    (continuous_const.div ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt)
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm θ)))).intervalIntegrable _ _
  have hrew : (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ 2 / (2 * (1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))) =
      ((∫ θ in (0 : ℝ)..(π / 2), 1 / ((1 - m * sin θ ^ 2) * √(1 - m * sin θ ^ 2))) - K_ell m) / (2 * m) := by
    rw [K_ell, ← intervalIntegral.integral_sub hI1 hI2, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hd := one_sub_m_sin_sq_pos hm θ
    rw [show m * sin θ ^ 2 = sin θ ^ 2 * m by ring] at hd ⊢
    field_simp [ne_of_gt hd, ne_of_gt (Real.sqrt_pos.mpr hd), hm0]; ring
  rw [hrew, int_inv_d32_eq hm hm0]; field_simp [hm0, show 1 - m ≠ 0 by linarith]

private lemma hasDerivAt_E_ell {m : ℝ} (hm : m < 1) (hm0 : m ≠ 0) :
    HasDerivAt E_ell ((E_ell m - K_ell m) / (2 * m)) m := by
  refine (hasDerivAt_E_ell_raw hm).congr_deriv ?_
  have hI1 : IntervalIntegrable (fun θ => √(1 - m * sin θ ^ 2)) volume 0 (π / 2) :=
    ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun θ => 1 / √(1 - m * sin θ ^ 2)) volume 0 (π / 2) :=
    (continuous_const.div ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt)
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm θ)))).intervalIntegrable _ _
  rw [E_ell, K_ell, ← intervalIntegral.integral_sub hI1 hI2, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hd := one_sub_m_sin_sq_pos hm θ
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hd), hm0]; rw [Real.sq_sqrt (by linarith [hd])]; ring

private lemma evalQF_q_D {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : evalQF q_D t = UFn t - YFn t := by
  rw [qfEqB_sound q_D (qfSub q_U q_Y) ht q_s_ne_D (qfSub_den_ne q_s_ne_U q_s_ne_Y) cert_D_eq,
      qfSub_sound q_U q_Y ht q_s_ne_U q_s_ne_Y, evalQF_q_U ht, evalQF_q_Y ht]
private lemma evalQF_q_PQ {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : 16 * evalQF q_PQ t = (1 + YFn t) ^ 2 - 4 * UFn t := by
  have h1 := qfEqB_sound _ _ ht (qfSub_den_ne (qfMul_den_ne (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y) (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y)) (qfMulPoly_den_ne [4] q_s_ne_U)) (qfMulPoly_den_ne [16] q_s_ne_PQ) cert_PQ
  rw [qfSub_sound _ _ ht (qfMul_den_ne (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y) (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y)) (qfMulPoly_den_ne [4] q_s_ne_U),
      qfMul_sound _ _ ht (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y) (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y),
      qfAdd_sound q_v0_0 q_Y ht q_s_ne_v0 q_s_ne_Y, qfMulPoly_sound [4] q_U t,
      qfMulPoly_sound [16] q_PQ t, evalQF_q_Y ht, evalQF_q_U ht] at h1
  simp only [q_v0_0, evalQF, evalDen, evalZ_cons, evalZ_nil, pow_zero, mul_zero, add_zero, mul_one, zero_mul] at h1
  push_cast at h1; norm_num at h1; unfold evalQF evalDen; linarith
private lemma PQ_pos_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : 0 < (1 + YFn t) ^ 2 - 4 * UFn t := by
  rw [← evalQF_q_PQ ht]
  have hsq := wFn_sq ⟨by linarith [ht.1], ht.2⟩; have hwp := wFn_pos ⟨by linarith [ht.1], ht.2⟩
  set a : ℝ := 1 - 8 * t + 24 * t ^ 2 - 112 * t ^ 4 + 128 * t ^ 5 + 128 * t ^ 6
  set b : ℝ := -1 + 6 * t - 12 * t ^ 2 - 8 * t ^ 3 + 32 * t ^ 4
  have ha_pos : 0 < a := by
    have : a = (1 - 4 * t) ^ 2 + 8 * t ^ 2 * (1 - 14 * t ^ 2 + 16 * t ^ 3 + 16 * t ^ 4) := by simp [a]; ring
    rw [this]; have h1 : 0 < 1 - 14 * t ^ 2 + 16 * t ^ 3 + 16 * t ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t, sq_nonneg (t ^ 2)]
    nlinarith [ht.1, ht.2, sq_nonneg (1 - 4 * t), sq_nonneg t]
  have hmb_pos : 0 < -b := by
    have : -b = (1 - 4 * t) * (1 - 2 * t) + 4 * t ^ 2 * (1 + 2 * t - 8 * t ^ 2) := by simp [b]; ring
    rw [this]
    have h1 : 0 < 1 - 4 * t := by linarith [ht.2]
    have h2 : 0 < 1 - 2 * t := by linarith [ht.2]
    have h3 : 0 < 1 + 2 * t - 8 * t ^ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [mul_pos h1 h2, sq_nonneg t]
  have hden_pos : 0 < a - b * wFn t := by nlinarith
  have hnum_eq : a + b * wFn t = 16384 * t ^ 12 / (a - b * wFn t) := by
    field_simp [ne_of_gt hden_pos]
    linear_combination (by simp [a, b, W2]; ring : a ^ 2 - b ^ 2 * W2 t = 16384 * t ^ 12) - b ^ 2 * hsq
  have hPQ_eq : evalQF q_PQ t = (a + b * wFn t) / (2048 * t ^ 6) := by
    simp only [evalQF, q_PQ, evalDen, evalZ_cons, evalZ_nil, a, b]; push_cast; ring
  rw [hPQ_eq, hnum_eq]; have := ht.1; positivity
private lemma m_minus_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : 0 < m_minus t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  unfold m_minus; have hU := UFn_pos ht'; have hU1 := UFn_lt_one_pos ht; have hE := EFn_pos ht'
  have hsU : √(UFn t) < 1 := by nlinarith [Real.sq_sqrt (le_of_lt hU), Real.sqrt_pos.mpr hU]
  have hsub := UFn_sub_YFn ht'; have hY := one_add_YFn_pos ht'; have hPQ := PQ_pos_Ioo ht
  have hkey : 0 < 1 - 2 * √(UFn t) + YFn t := by nlinarith [Real.sq_sqrt (le_of_lt hU), Real.sqrt_pos.mpr hU]
  have hsq : (t * √(EFn t)) ^ 2 < (1 - √(UFn t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hE)]; nlinarith [Real.sq_sqrt (le_of_lt hU)]
  nlinarith [Real.sqrt_pos.mpr hE, ht.1]
private lemma m_plus_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : 0 < m_plus t := by
  have := m_minus_pos ht; unfold m_plus m_minus at *; nlinarith [Real.sqrt_nonneg (EFn t), ht.1]
private lemma evalQF_q_P {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : evalQF q_P t = m_plus t * m_minus t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hP_eq : m_plus t * m_minus t = (1 + YFn t - 2 * √(UFn t)) / 4 := by
    unfold m_plus m_minus; nlinarith [UFn_sub_YFn ht', Real.sq_sqrt (le_of_lt (EFn_pos ht')), Real.sq_sqrt (le_of_lt (UFn_pos ht'))]
  rw [hP_eq, ← evalQF_q_Y ht]
  simp only [evalQF, q_P, q_Y, evalDen, evalZ_cons, evalZ_nil]; push_cast; field_simp [ne_of_gt ht.1]; ring
private lemma evalQF_q_Q {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : evalQF q_Q t = (1 - m_plus t) * (1 - m_minus t) := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hQ_eq : (1 - m_plus t) * (1 - m_minus t) = (1 + YFn t + 2 * √(UFn t)) / 4 := by
    unfold m_plus m_minus; nlinarith [UFn_sub_YFn ht', Real.sq_sqrt (le_of_lt (EFn_pos ht')), Real.sq_sqrt (le_of_lt (UFn_pos ht'))]
  rw [hQ_eq, ← evalQF_q_Y ht]
  simp only [evalQF, q_Q, q_Y, evalDen, evalZ_cons, evalZ_nil]; push_cast; field_simp [ne_of_gt ht.1]; ring

private noncomputable def sDFn (t : ℝ) : ℝ := t * √(EFn t)
private noncomputable def e0Fn (t : ℝ) : ℝ := K_ell (m_plus t) * K_ell (m_minus t)
private noncomputable def e1Fn (t : ℝ) : ℝ := E_ell (m_plus t) * K_ell (m_minus t) + K_ell (m_plus t) * E_ell (m_minus t)
private noncomputable def e2Fn (t : ℝ) : ℝ := (E_ell (m_plus t) * K_ell (m_minus t) - K_ell (m_plus t) * E_ell (m_minus t)) / sDFn t
private noncomputable def e3Fn (t : ℝ) : ℝ := E_ell (m_plus t) * E_ell (m_minus t)
private noncomputable def evalVec (v0 v1 v2 v3 : QF) (t : ℝ) : ℝ :=
  evalQF v0 t * e0Fn t + evalQF v1 t * e1Fn t + evalQF v2 t * e2Fn t + evalQF v3 t * e3Fn t

private lemma hasDerivAt_sDFn {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) :
    HasDerivAt sDFn (sDFn t * evalQF q_Dp2D t) t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hsD_eq : ∀ s ∈ Set.Ioo (0 : ℝ) (1/4), sDFn s = √(evalQF q_D s) := fun s hs => by
    have hs' : s ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [hs.1], hs.2⟩
    rw [evalQF_q_D hs, UFn_sub_YFn hs', Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (le_of_lt hs.1)]; rfl
  have hD_pos : 0 < evalQF q_D t := by rw [evalQF_q_D ht, UFn_sub_YFn ht']; exact mul_pos (sq_pos_of_pos ht.1) (EFn_pos ht')
  refine ((hasDerivAt_evalQF q_D ht (by decide)).sqrt (ne_of_gt hD_pos) |>.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hsD_eq)).congr_deriv ?_
  have h1 := qfEqB_sound _ _ ht (qfDeriv_den_ne q_s_ne_D) (qfMul_den_ne (qfMulPoly_den_ne [2] q_s_ne_D) q_s_ne_Dp) cert_D_deriv
  rw [h1, qfMul_sound _ _ ht (qfMulPoly_den_ne [2] q_s_ne_D) q_s_ne_Dp, qfMulPoly_sound [2] q_D t, hsD_eq t ht]
  simp only [evalZ_cons, evalZ_nil]; push_cast
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hD_pos)]; rw [Real.sq_sqrt (le_of_lt hD_pos)]; ring

private lemma hasDerivAt_pref {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) :
    HasDerivAt pref (pref t * evalQF q_plog t) t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hXp := ne_of_gt (XFn_pos ht'); have hsXp := ne_of_gt (Real.sqrt_pos.mpr (XFn_pos ht'))
  have hX_d := (hasDerivAt_evalQF q_X ht q_s_ne_X).congr_of_eventuallyEq (Eventually.of_forall fun s => (evalQF_q_X s).symm)
  refine ((hX_d.sqrt hXp).inv hsXp |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [pref])).congr_deriv ?_
  rw [qfEqB_sound _ _ ht (qfDeriv_den_ne q_s_ne_X) (qfMul_den_ne (qfMulPoly_den_ne [-2] q_s_ne_X) q_s_ne_pl) cert_X_deriv,
      qfMul_sound _ _ ht (qfMulPoly_den_ne [-2] q_s_ne_X) q_s_ne_pl, qfMulPoly_sound [-2] q_X t, evalQF_q_X t]
  simp only [pref, evalZ_cons, evalZ_nil]; push_cast
  field_simp [hsXp, hXp]; rw [Real.sq_sqrt (le_of_lt (XFn_pos ht'))]; ring

private lemma hasDerivAt_e_basis {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) :
    HasDerivAt e0Fn (evalQF (qfNeg q_bes) t * e0Fn t + evalQF (qfHalf q_als) t * e1Fn t + evalQF (qfHalf q_aldsd) t * e2Fn t) t ∧
    HasDerivAt e1Fn (evalQF (qfNeg q_bes) t * e0Fn t + evalQF q_bedsd t * e2Fn t + evalQF q_als t * e3Fn t) t ∧
    HasDerivAt e2Fn (evalQF (qfNeg (qfMul q_bedsd q_Dinv)) t * e0Fn t + evalQF (qfMul q_bedsd q_Dinv) t * e1Fn t +
      evalQF (qfNeg q_Dp2D) t * e2Fn t + evalQF (qfNeg (qfMul q_aldsd q_Dinv)) t * e3Fn t) t ∧
    HasDerivAt e3Fn (evalQF (qfHalf (qfNeg q_bes)) t * e1Fn t + evalQF (qfHalf q_bedsd) t * e2Fn t + evalQF q_bes t * e3Fn t) t := by
  have ht' : t ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith [ht.1], ht.2⟩
  have hm1_lt := m_plus_lt_one ht'; have hm2_lt := m_minus_lt_one ht'
  have hm1_pos := m_plus_pos ht; have hm2_pos := m_minus_pos ht
  have hm1_ne := ne_of_gt hm1_pos; have hm2_ne := ne_of_gt hm2_pos
  have h1m1 := ne_of_gt (sub_pos.mpr hm1_lt); have h1m2 := ne_of_gt (sub_pos.mpr hm2_lt)
  have hsD_ne : sDFn t ≠ 0 := ne_of_gt (mul_pos ht.1 (Real.sqrt_pos.mpr (EFn_pos ht')))
  have hsD_sq : sDFn t ^ 2 = UFn t - YFn t := by unfold sDFn; rw [mul_pow, Real.sq_sqrt (le_of_lt (EFn_pos ht')), UFn_sub_YFn ht']
  have hsU_sq := Real.sq_sqrt (le_of_lt (UFn_pos ht'))
  have hsU_d : HasDerivAt (fun s => √(UFn s)) (√(UFn t) * evalQF q_Up2U t) t := by
    refine ((hasDerivAt_UFn ht).sqrt (ne_of_gt (UFn_pos ht'))).congr_deriv ?_
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (UFn_pos ht'))]; rw [hsU_sq]; ring
  set m1p := (-√(UFn t) * evalQF q_Up2U t + sDFn t * evalQF q_Dp2D t) / 2
  set m2p := (-√(UFn t) * evalQF q_Up2U t - sDFn t * evalQF q_Dp2D t) / 2
  have hm1_d : HasDerivAt m_plus m1p t := (((hasDerivAt_const t (1 : ℝ)).sub hsU_d).add (hasDerivAt_sDFn ht)).div_const 2 |>.congr_deriv (by simp [m1p])
  have hm2_d : HasDerivAt m_minus m2p t := (((hasDerivAt_const t (1 : ℝ)).sub hsU_d).sub (hasDerivAt_sDFn ht)).div_const 2 |>.congr_deriv (by simp [m2p])
  set al1 := m1p / (2 * m_plus t * (1 - m_plus t)); set al2 := m2p / (2 * m_minus t * (1 - m_minus t))
  set be1 := m1p / (2 * m_plus t); set be2 := m2p / (2 * m_minus t)
  have hK1_d := ((hasDerivAt_K_ell hm1_lt hm1_ne).comp t hm1_d).congr_deriv (by simp only [al1, be1]; field_simp [hm1_ne, h1m1] : _ = al1 * E_ell (m_plus t) - be1 * K_ell (m_plus t))
  have hK2_d := ((hasDerivAt_K_ell hm2_lt hm2_ne).comp t hm2_d).congr_deriv (by simp only [al2, be2]; field_simp [hm2_ne, h1m2] : _ = al2 * E_ell (m_minus t) - be2 * K_ell (m_minus t))
  have hE1_d := ((hasDerivAt_E_ell hm1_lt hm1_ne).comp t hm1_d).congr_deriv (by simp only [be1]; field_simp [hm1_ne] : _ = be1 * E_ell (m_plus t) - be1 * K_ell (m_plus t))
  have hE2_d := ((hasDerivAt_E_ell hm2_lt hm2_ne).comp t hm2_d).congr_deriv (by simp only [be2]; field_simp [hm2_ne] : _ = be2 * E_ell (m_minus t) - be2 * K_ell (m_minus t))
  have hP_ne := ne_of_gt (mul_pos hm1_pos hm2_pos)
  have hPQ_ne := ne_of_gt (by linarith [evalQF_q_PQ ht, PQ_pos_Ioo ht] : 0 < evalQF q_PQ t)
  have hPQ_eq : m_plus t * (1 - m_plus t) * (m_minus t * (1 - m_minus t)) = evalQF q_PQ t := by
    have hcert := qfEqB_sound _ _ ht (qfMul_den_ne q_s_ne_P q_s_ne_Q) q_s_ne_PQ cert_PQ_mul
    rw [qfMul_sound q_P q_Q ht q_s_ne_P q_s_ne_Q, evalQF_q_P ht, evalQF_q_Q ht] at hcert; linarith
  have h1_ev : evalQF q_v0_0 t = 1 := by simp [q_v0_0, evalQF, evalDen]
  have hsU_ev : evalQF sUQF t = √(UFn t) := by simp [sUQF, evalQF, evalDen]
  have hDinv_eq : evalQF q_Dinv t = 1 / sDFn t ^ 2 := by
    have hcert := qfEqB_sound _ _ ht (qfMul_den_ne q_s_ne_D q_s_ne_Di) q_s_ne_v0 cert_Dinv
    rw [qfMul_sound q_D q_Dinv ht q_s_ne_D q_s_ne_Di, evalQF_q_D ht, ← hsD_sq, h1_ev] at hcert
    rw [eq_div_iff (pow_ne_zero 2 hsD_ne)]; linarith
  have hbe_s : be1 + be2 = evalQF q_bes t := by
    have hd_eq : m1p * m_minus t + m_plus t * m2p = evalQF (qfDeriv q_P) t :=
      ((hm1_d.mul hm2_d).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs => evalQF_q_P hs)).unique
        (hasDerivAt_evalQF q_P ht q_s_ne_P)
    have hcert := qfEqB_sound _ _ ht (qfDeriv_den_ne q_s_ne_P) (qfMul_den_ne (qfMulPoly_den_ne [2] q_s_ne_P) q_s_ne_be) cert_bes
    rw [qfMul_sound _ _ ht (qfMulPoly_den_ne [2] q_s_ne_P) q_s_ne_be, qfMulPoly_sound [2] q_P t, evalQF_q_P ht] at hcert
    simp only [evalZ_cons, evalZ_nil] at hcert; push_cast at hcert
    simp only [be1, be2]; field_simp [hm1_ne, hm2_ne]; linarith
  have hbe_d : (be1 - be2) * sDFn t = evalQF q_bedsd t := by
    have hs1 : (qfMul sUQF q_Up2U).den.s ≠ 0 := qfMul_den_ne q_s_ne_sU q_s_ne_Up
    have hs2 : (qfSub q_v0_0 sUQF).den.s ≠ 0 := qfSub_den_ne q_s_ne_v0 q_s_ne_sU
    have hs3 : (qfMul (qfSub q_v0_0 sUQF) q_Dp2D).den.s ≠ 0 := qfMul_den_ne hs2 q_s_ne_Dp
    have hs4 : (qfAdd (qfMul sUQF q_Up2U) (qfMul (qfSub q_v0_0 sUQF) q_Dp2D)).den.s ≠ 0 := qfAdd_den_ne hs1 hs3
    have hcert := qfEqB_sound _ _ ht (qfMul_den_ne q_s_ne_D hs4) (qfMul_den_ne (qfMulPoly_den_ne [4] q_s_ne_P) q_s_ne_bed) cert_bedsd
    rw [qfMul_sound _ _ ht q_s_ne_D hs4, qfAdd_sound _ _ ht hs1 hs3, qfMul_sound _ _ ht q_s_ne_sU q_s_ne_Up,
        qfMul_sound _ _ ht hs2 q_s_ne_Dp, qfSub_sound _ _ ht q_s_ne_v0 q_s_ne_sU,
        qfMul_sound _ _ ht (qfMulPoly_den_ne [4] q_s_ne_P) q_s_ne_bed,
        qfMulPoly_sound [4] q_P t, evalQF_q_D ht, evalQF_q_P ht, hsU_ev, h1_ev] at hcert
    simp only [evalZ_cons, evalZ_nil, mul_zero, add_zero] at hcert; push_cast at hcert
    have hLHS : 4 * (m_plus t * m_minus t) * ((be1 - be2) * sDFn t) =
        sDFn t ^ 2 * (√(UFn t) * evalQF q_Up2U t + (1 - √(UFn t)) * evalQF q_Dp2D t) := by
      simp only [be1, be2, m1p, m2p]; field_simp [hm1_ne, hm2_ne]; unfold m_plus m_minus sDFn; ring
    rw [hsD_sq] at hLHS
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hP_ne) (hLHS.trans (by linarith [hcert]))
  have hMsum : m_plus t * (1 - m_plus t) + m_minus t * (1 - m_minus t) = (1 + YFn t - 2 * UFn t) / 2 := by
    have h : m_plus t * (1 - m_plus t) + m_minus t * (1 - m_minus t) = (1 - √(UFn t) ^ 2 - sDFn t ^ 2) / 2 := by
      unfold m_plus m_minus sDFn; ring
    rw [h, hsU_sq, hsD_sq]; ring
  have hMdiff : m_minus t * (1 - m_minus t) - m_plus t * (1 - m_plus t) = -sDFn t * √(UFn t) := by
    unfold m_plus m_minus sDFn; ring
  have hmp_s : m1p + m2p = -√(UFn t) * evalQF q_Up2U t := by simp [m1p, m2p]; ring
  have hmp_d : m1p - m2p = sDFn t * evalQF q_Dp2D t := by simp [m1p, m2p]; ring
  have hal_s : al1 + al2 = evalQF q_als t := by
    have hc0 : (qfSub (qfAdd q_v0_0 q_Y) (qfMulPoly [2] q_U)).den.s ≠ 0 := qfSub_den_ne (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y) (qfMulPoly_den_ne [2] q_s_ne_U)
    have ht1 : (qfMul (qfMulPoly [-1] (qfSub (qfAdd q_v0_0 q_Y) (qfMulPoly [2] q_U))) (qfMul sUQF q_Up2U)).den.s ≠ 0 := qfMul_den_ne (qfMulPoly_den_ne [-1] hc0) (qfMul_den_ne q_s_ne_sU q_s_ne_Up)
    have ht2 : (qfMul (qfMulPoly [2] (qfMul q_D sUQF)) q_Dp2D).den.s ≠ 0 := qfMul_den_ne (qfMulPoly_den_ne [2] (qfMul_den_ne q_s_ne_D q_s_ne_sU)) q_s_ne_Dp
    have hcert := qfEqB_sound _ _ ht (qfSub_den_ne ht1 ht2) (qfMul_den_ne (qfMulPoly_den_ne [8] q_s_ne_PQ) q_s_ne_al) cert_als
    rw [qfSub_sound _ _ ht ht1 ht2, qfMul_sound _ _ ht (qfMulPoly_den_ne [-1] hc0) (qfMul_den_ne q_s_ne_sU q_s_ne_Up),
        qfMul_sound _ _ ht q_s_ne_sU q_s_ne_Up, qfMulPoly_sound [-1] _ t,
        qfSub_sound _ _ ht (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y) (qfMulPoly_den_ne [2] q_s_ne_U),
        qfAdd_sound _ _ ht q_s_ne_v0 q_s_ne_Y, qfMulPoly_sound [2] q_U t,
        qfMul_sound _ _ ht (qfMulPoly_den_ne [2] (qfMul_den_ne q_s_ne_D q_s_ne_sU)) q_s_ne_Dp,
        qfMulPoly_sound [2] _ t, qfMul_sound _ _ ht q_s_ne_D q_s_ne_sU,
        qfMul_sound _ _ ht (qfMulPoly_den_ne [8] q_s_ne_PQ) q_s_ne_al, qfMulPoly_sound [8] q_PQ t,
        evalQF_q_Y ht, evalQF_q_U ht, evalQF_q_D ht, hsU_ev, h1_ev] at hcert
    simp only [evalZ_cons, evalZ_nil] at hcert; push_cast at hcert
    have hLHS : 8 * evalQF q_PQ t * (al1 + al2) =
        -(1 + YFn t - 2 * UFn t) * (√(UFn t) * evalQF q_Up2U t) -
        2 * ((UFn t - YFn t) * √(UFn t)) * evalQF q_Dp2D t := by
      calc 8 * evalQF q_PQ t * (al1 + al2)
          = 2 * (2 * (m1p * (m_minus t * (1 - m_minus t)) + m2p * (m_plus t * (1 - m_plus t)))) := by
              rw [← hPQ_eq]; simp only [al1, al2]; field_simp [hm1_ne, hm2_ne, h1m1, h1m2]; ring
        _ = 2 * ((m1p + m2p) * (m_plus t * (1 - m_plus t) + m_minus t * (1 - m_minus t)) +
              (m1p - m2p) * (m_minus t * (1 - m_minus t) - m_plus t * (1 - m_plus t))) := by ring
        _ = -(1 + YFn t - 2 * UFn t) * (√(UFn t) * evalQF q_Up2U t) -
              2 * ((UFn t - YFn t) * √(UFn t)) * evalQF q_Dp2D t := by
              rw [hMsum, hMdiff, hmp_s, hmp_d, ← hsD_sq]; ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hPQ_ne) (hLHS.trans (by linarith [hcert]))
  have hal_d : (al1 - al2) * sDFn t = evalQF q_aldsd t := by
    have hc0 : (qfSub (qfAdd q_v0_0 q_Y) (qfMulPoly [2] q_U)).den.s ≠ 0 := qfSub_den_ne (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y) (qfMulPoly_den_ne [2] q_s_ne_U)
    have ht1 : (qfMul (qfMulPoly [2] q_U) q_Up2U).den.s ≠ 0 := qfMul_den_ne (qfMulPoly_den_ne [2] q_s_ne_U) q_s_ne_Up
    have ht2 : (qfMul (qfSub (qfAdd q_v0_0 q_Y) (qfMulPoly [2] q_U)) q_Dp2D).den.s ≠ 0 := qfMul_den_ne hc0 q_s_ne_Dp
    have hcert := qfEqB_sound _ _ ht (qfMul_den_ne q_s_ne_D (qfAdd_den_ne ht1 ht2)) (qfMul_den_ne (qfMulPoly_den_ne [8] q_s_ne_PQ) q_s_ne_ald) cert_aldsd
    rw [qfMul_sound _ _ ht q_s_ne_D (qfAdd_den_ne ht1 ht2), qfAdd_sound _ _ ht ht1 ht2,
        qfMul_sound _ _ ht (qfMulPoly_den_ne [2] q_s_ne_U) q_s_ne_Up, qfMul_sound _ _ ht hc0 q_s_ne_Dp,
        qfMulPoly_sound [2] q_U t, qfSub_sound _ _ ht (qfAdd_den_ne q_s_ne_v0 q_s_ne_Y) (qfMulPoly_den_ne [2] q_s_ne_U),
        qfAdd_sound _ _ ht q_s_ne_v0 q_s_ne_Y, qfMulPoly_sound [2] q_U t,
        qfMul_sound _ _ ht (qfMulPoly_den_ne [8] q_s_ne_PQ) q_s_ne_ald, qfMulPoly_sound [8] q_PQ t,
        evalQF_q_Y ht, evalQF_q_U ht, evalQF_q_D ht, h1_ev] at hcert
    simp only [evalZ_cons, evalZ_nil, mul_zero, add_zero] at hcert; push_cast at hcert
    have hLHS : 8 * evalQF q_PQ t * ((al1 - al2) * sDFn t) =
        (UFn t - YFn t) * (2 * UFn t * evalQF q_Up2U t + (1 + YFn t - 2 * UFn t) * evalQF q_Dp2D t) := by
      calc 8 * evalQF q_PQ t * ((al1 - al2) * sDFn t)
          = 2 * sDFn t * (2 * (m1p * (m_minus t * (1 - m_minus t)) - m2p * (m_plus t * (1 - m_plus t)))) := by
              rw [← hPQ_eq]; simp only [al1, al2]; field_simp [hm1_ne, hm2_ne, h1m1, h1m2]; ring
        _ = 2 * sDFn t * ((m1p - m2p) * (m_plus t * (1 - m_plus t) + m_minus t * (1 - m_minus t)) +
              (m1p + m2p) * (m_minus t * (1 - m_minus t) - m_plus t * (1 - m_plus t))) := by ring
        _ = (UFn t - YFn t) * (2 * UFn t * evalQF q_Up2U t + (1 + YFn t - 2 * UFn t) * evalQF q_Dp2D t) := by
              rw [hMsum, hMdiff, hmp_s, hmp_d, ← hsD_sq]; linear_combination 2 * sDFn t ^ 2 * evalQF q_Up2U t * hsU_sq
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hPQ_ne) (hLHS.trans (by linarith [hcert]))
  refine ⟨(hK1_d.mul hK2_d).congr_deriv ?_, ((hE1_d.mul hK2_d).add (hK1_d.mul hE2_d)).congr_deriv ?_,
          (((hE1_d.mul hK2_d).sub (hK1_d.mul hE2_d)).div (hasDerivAt_sDFn ht) hsD_ne).congr_deriv ?_,
          (hE1_d.mul hE2_d).congr_deriv ?_⟩
  · rw [qfNeg_sound, qfHalf_sound, qfHalf_sound, ← hbe_s, ← hal_s, ← hal_d]; simp only [e0Fn, e1Fn, e2Fn, Function.comp_apply]; field_simp [hsD_ne]; ring
  · rw [qfNeg_sound, ← hbe_s, ← hbe_d, ← hal_s]; simp only [e0Fn, e2Fn, e3Fn, Function.comp_apply]; field_simp [hsD_ne]; ring
  · rw [qfNeg_sound, qfNeg_sound, qfNeg_sound, qfMul_sound _ _ ht q_s_ne_bed q_s_ne_Di,
        qfMul_sound _ _ ht q_s_ne_ald q_s_ne_Di, ← hbe_d, ← hal_d, hDinv_eq]
    simp only [e0Fn, e1Fn, e2Fn, e3Fn, Function.comp_apply, Pi.mul_apply, Pi.sub_apply]; field_simp [hsD_ne]; ring
  · rw [qfHalf_sound, qfNeg_sound, qfHalf_sound, ← hbe_s, ← hbe_d]; simp only [e1Fn, e2Fn, e3Fn, Function.comp_apply]; field_simp [hsD_ne]; ring

private lemma theta_pref_evalVec (v0 v1 v2 v3 w0 w1 w2 w3 : QF)
    (hv0 : v0.den.s ≠ 0) (hv1 : v1.den.s ≠ 0) (hv2 : v2.den.s ≠ 0) (hv3 : v3.den.s ≠ 0)
    (hw0 : w0.den.s ≠ 0) (hw1 : w1.den.s ≠ 0) (hw2 : w2.den.s ≠ 0) (hw3 : w3.den.s ≠ 0)
    (h0 : qfEqB (qfStep v0 v1 v2 v3 0) w0 = true) (h1 : qfEqB (qfStep v0 v1 v2 v3 1) w1 = true)
    (h2 : qfEqB (qfStep v0 v1 v2 v3 2) w2 = true) (h3 : qfEqB (qfStep v0 v1 v2 v3 3) w3 = true)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) :
    theta (fun s => (4 / π ^ 2) * pref s * evalVec v0 v1 v2 v3 s) t =
    (4 / π ^ 2) * pref t * evalVec w0 w1 w2 w3 t := by
  have ⟨he0, he1, he2, he3⟩ := hasDerivAt_e_basis ht
  have hdV := ((((hasDerivAt_evalQF v0 ht hv0).mul he0).add ((hasDerivAt_evalQF v1 ht hv1).mul he1)).add
    ((hasDerivAt_evalQF v2 ht hv2).mul he2)).add ((hasDerivAt_evalQF v3 ht hv3).mul he3)
  have hdAll : HasDerivAt (fun s => (4 / π ^ 2) * pref s * evalVec v0 v1 v2 v3 s) _ t :=
    ((hasDerivAt_pref ht).const_mul (4 / π ^ 2)).mul hdV
  unfold theta; rw [hdAll.deriv]
  have hs0 := qfEqB_sound _ _ ht (qfStep_den_ne hv0 hv1 hv2 hv3 0) hw0 h0
  have hs1 := qfEqB_sound _ _ ht (qfStep_den_ne hv0 hv1 hv2 hv3 1) hw1 h1
  have hs2 := qfEqB_sound _ _ ht (qfStep_den_ne hv0 hv1 hv2 hv3 2) hw2 h2
  have hs3 := qfEqB_sound _ _ ht (qfStep_den_ne hv0 hv1 hv2 hv3 3) hw3 h3
  unfold qfStep at hs0 hs1 hs2 hs3; dsimp only at hs0 hs1 hs2 hs3
  have e_s0 : evalQF w0 t = t * (evalQF (qfDeriv v0) t + evalQF q_plog t * evalQF v0 t +
      evalQF v0 t * (-evalQF q_bes t) + evalQF v1 t * (-evalQF q_bes t) + evalQF v2 t * (-(evalQF q_bedsd t * evalQF q_Dinv t))) := by
    have hd0 := qfDeriv_den_ne hv0; have hpl0 := qfMul_den_ne q_s_ne_pl hv0
    have hm0 := qfMul_den_ne hv0 (qfNeg_den_ne q_s_ne_be)
    have hm1 := qfMul_den_ne hv1 (qfNeg_den_ne q_s_ne_be)
    have hm2 := qfMul_den_ne hv2 (qfNeg_den_ne (qfMul_den_ne q_s_ne_bed q_s_ne_Di))
    rw [← hs0, qfSimp_sound 12 _ ht (qfMulT_den_ne (qfAdd_den_ne (qfAdd_den_ne hd0 hpl0) (qfAdd_den_ne hm0 (qfAdd_den_ne hm1 hm2)))),
        qfMulT_sound _ ht (qfAdd_den_ne (qfAdd_den_ne hd0 hpl0) (qfAdd_den_ne hm0 (qfAdd_den_ne hm1 hm2))),
        qfAdd_sound _ _ ht (qfAdd_den_ne hd0 hpl0) (qfAdd_den_ne hm0 (qfAdd_den_ne hm1 hm2)),
        qfAdd_sound _ _ ht hd0 hpl0, qfMul_sound q_plog v0 ht q_s_ne_pl hv0,
        qfAdd_sound _ _ ht hm0 (qfAdd_den_ne hm1 hm2), qfMul_sound v0 _ ht hv0 (qfNeg_den_ne q_s_ne_be), qfNeg_sound,
        qfAdd_sound _ _ ht hm1 hm2, qfMul_sound v1 _ ht hv1 (qfNeg_den_ne q_s_ne_be), qfNeg_sound,
        qfMul_sound v2 _ ht hv2 (qfNeg_den_ne (qfMul_den_ne q_s_ne_bed q_s_ne_Di)), qfNeg_sound,
        qfMul_sound q_bedsd q_Dinv ht q_s_ne_bed q_s_ne_Di]; ring
  have e_s1 : evalQF w1 t = t * (evalQF (qfDeriv v1) t + evalQF q_plog t * evalQF v1 t +
      evalQF v0 t * (evalQF q_als t / 2) + evalQF v2 t * (evalQF q_bedsd t * evalQF q_Dinv t) + evalQF v3 t * (-evalQF q_bes t / 2)) := by
    have hd1 := qfDeriv_den_ne hv1; have hpl1 := qfMul_den_ne q_s_ne_pl hv1
    have hm0 := qfMul_den_ne hv0 (qfHalf_den_ne q_s_ne_al)
    have hm2 := qfMul_den_ne hv2 (qfMul_den_ne q_s_ne_bed q_s_ne_Di)
    have hm3 := qfMul_den_ne hv3 (qfHalf_den_ne (qfNeg_den_ne q_s_ne_be))
    rw [← hs1, qfSimp_sound 12 _ ht (qfMulT_den_ne (qfAdd_den_ne (qfAdd_den_ne hd1 hpl1) (qfAdd_den_ne hm0 (qfAdd_den_ne hm2 hm3)))),
        qfMulT_sound _ ht (qfAdd_den_ne (qfAdd_den_ne hd1 hpl1) (qfAdd_den_ne hm0 (qfAdd_den_ne hm2 hm3))),
        qfAdd_sound _ _ ht (qfAdd_den_ne hd1 hpl1) (qfAdd_den_ne hm0 (qfAdd_den_ne hm2 hm3)),
        qfAdd_sound _ _ ht hd1 hpl1, qfMul_sound q_plog v1 ht q_s_ne_pl hv1,
        qfAdd_sound _ _ ht hm0 (qfAdd_den_ne hm2 hm3), qfMul_sound v0 _ ht hv0 (qfHalf_den_ne q_s_ne_al), qfHalf_sound,
        qfAdd_sound _ _ ht hm2 hm3, qfMul_sound v2 _ ht hv2 (qfMul_den_ne q_s_ne_bed q_s_ne_Di),
        qfMul_sound q_bedsd q_Dinv ht q_s_ne_bed q_s_ne_Di,
        qfMul_sound v3 _ ht hv3 (qfHalf_den_ne (qfNeg_den_ne q_s_ne_be)), qfHalf_sound, qfNeg_sound]; ring
  have e_s2 : evalQF w2 t = t * (evalQF (qfDeriv v2) t + evalQF q_plog t * evalQF v2 t +
      evalQF v0 t * (evalQF q_aldsd t / 2) + evalQF v1 t * evalQF q_bedsd t + evalQF v2 t * (-evalQF q_Dp2D t) + evalQF v3 t * (evalQF q_bedsd t / 2)) := by
    have hd2 := qfDeriv_den_ne hv2; have hpl2 := qfMul_den_ne q_s_ne_pl hv2
    have hm0 := qfMul_den_ne hv0 (qfHalf_den_ne q_s_ne_ald)
    have hm1 := qfMul_den_ne hv1 q_s_ne_bed
    have hm2 := qfMul_den_ne hv2 (qfNeg_den_ne q_s_ne_Dp)
    have hm3 := qfMul_den_ne hv3 (qfHalf_den_ne q_s_ne_bed)
    rw [← hs2, qfSimp_sound 12 _ ht (qfMulT_den_ne (qfAdd_den_ne (qfAdd_den_ne hd2 hpl2) (qfAdd_den_ne hm0 (qfAdd_den_ne hm1 (qfAdd_den_ne hm2 hm3))))),
        qfMulT_sound _ ht (qfAdd_den_ne (qfAdd_den_ne hd2 hpl2) (qfAdd_den_ne hm0 (qfAdd_den_ne hm1 (qfAdd_den_ne hm2 hm3)))),
        qfAdd_sound _ _ ht (qfAdd_den_ne hd2 hpl2) (qfAdd_den_ne hm0 (qfAdd_den_ne hm1 (qfAdd_den_ne hm2 hm3))),
        qfAdd_sound _ _ ht hd2 hpl2, qfMul_sound q_plog v2 ht q_s_ne_pl hv2,
        qfAdd_sound _ _ ht hm0 (qfAdd_den_ne hm1 (qfAdd_den_ne hm2 hm3)), qfMul_sound v0 _ ht hv0 (qfHalf_den_ne q_s_ne_ald), qfHalf_sound,
        qfAdd_sound _ _ ht hm1 (qfAdd_den_ne hm2 hm3), qfMul_sound v1 _ ht hv1 q_s_ne_bed,
        qfAdd_sound _ _ ht hm2 hm3, qfMul_sound v2 _ ht hv2 (qfNeg_den_ne q_s_ne_Dp), qfNeg_sound,
        qfMul_sound v3 _ ht hv3 (qfHalf_den_ne q_s_ne_bed), qfHalf_sound]; ring
  have e_s3 : evalQF w3 t = t * (evalQF (qfDeriv v3) t + evalQF q_plog t * evalQF v3 t +
      evalQF v1 t * evalQF q_als t + evalQF v2 t * (-(evalQF q_aldsd t * evalQF q_Dinv t)) + evalQF v3 t * evalQF q_bes t) := by
    have hd3 := qfDeriv_den_ne hv3; have hpl3 := qfMul_den_ne q_s_ne_pl hv3
    have hm1 := qfMul_den_ne hv1 q_s_ne_al
    have hm2 := qfMul_den_ne hv2 (qfNeg_den_ne (qfMul_den_ne q_s_ne_ald q_s_ne_Di))
    have hm3 := qfMul_den_ne hv3 q_s_ne_be
    rw [← hs3, qfSimp_sound 12 _ ht (qfMulT_den_ne (qfAdd_den_ne (qfAdd_den_ne hd3 hpl3) (qfAdd_den_ne hm1 (qfAdd_den_ne hm2 hm3)))),
        qfMulT_sound _ ht (qfAdd_den_ne (qfAdd_den_ne hd3 hpl3) (qfAdd_den_ne hm1 (qfAdd_den_ne hm2 hm3))),
        qfAdd_sound _ _ ht (qfAdd_den_ne hd3 hpl3) (qfAdd_den_ne hm1 (qfAdd_den_ne hm2 hm3)),
        qfAdd_sound _ _ ht hd3 hpl3, qfMul_sound q_plog v3 ht q_s_ne_pl hv3,
        qfAdd_sound _ _ ht hm1 (qfAdd_den_ne hm2 hm3), qfMul_sound v1 _ ht hv1 q_s_ne_al,
        qfAdd_sound _ _ ht hm2 hm3, qfMul_sound v2 _ ht hv2 (qfNeg_den_ne (qfMul_den_ne q_s_ne_ald q_s_ne_Di)), qfNeg_sound,
        qfMul_sound q_aldsd q_Dinv ht q_s_ne_ald q_s_ne_Di,
        qfMul_sound v3 _ ht hv3 q_s_ne_be]; ring
  simp only [evalVec, e_s0, e_s1, e_s2, e_s3, qfNeg_sound, qfHalf_sound,
    qfMul_sound q_bedsd q_Dinv ht q_s_ne_bed q_s_ne_Di, qfMul_sound q_aldsd q_Dinv ht q_s_ne_ald q_s_ne_Di]; ring

noncomputable def L4_op (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  evalZ Q0Z t * f t + evalZ Q1Z t * theta f t + evalZ Q2Z t * theta (theta f) t +
  evalZ Q3Z t * theta (theta (theta f)) t + evalZ Q4Z t * theta (theta (theta (theta f))) t

private lemma evalQF_qfL4_zero (j : Fin 4) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) :
    let (v0,v1,v2,v3,v4) := match j with
      | 0 => (q_v0_0,q_v1_0,q_v2_0,q_v3_0,q_v4_0) | 1 => (q_v0_1,q_v1_1,q_v2_1,q_v3_1,q_v4_1)
      | 2 => (q_v0_2,q_v1_2,q_v2_2,q_v3_2,q_v4_2) | 3 => (q_v0_3,q_v1_3,q_v2_3,q_v3_3,q_v4_3)
    evalZ Q0Z t * evalQF v0 t + evalZ Q1Z t * evalQF v1 t + evalZ Q2Z t * evalQF v2 t +
    evalZ Q3Z t * evalQF v3 t + evalZ Q4Z t * evalQF v4 t = 0 := by
  have hz : evalQF (qfL4 j) t = 0 := match j with
    | 0 => qfIsZero_sound _ cert_L4_0 | 1 => qfIsZero_sound _ cert_L4_1
    | 2 => qfIsZero_sound _ cert_L4_2 | 3 => qfIsZero_sound _ cert_L4_3
  fin_cases j <;> dsimp only at hz ⊢ <;> unfold qfL4 at hz <;> dsimp only at hz <;>
    (rw [qfAdd_sound _ _ ht] at hz; swap; exact qfMulPoly_den_ne _ (by decide); swap; exact qfAdd_den_ne (qfMulPoly_den_ne _ (by decide)) (qfAdd_den_ne (qfMulPoly_den_ne _ (by decide)) (qfAdd_den_ne (qfMulPoly_den_ne _ (by decide)) (qfMulPoly_den_ne _ (by decide))));
     rw [qfAdd_sound _ _ ht] at hz; swap; exact qfMulPoly_den_ne _ (by decide); swap; exact qfAdd_den_ne (qfMulPoly_den_ne _ (by decide)) (qfAdd_den_ne (qfMulPoly_den_ne _ (by decide)) (qfMulPoly_den_ne _ (by decide)));
     rw [qfAdd_sound _ _ ht] at hz; swap; exact qfMulPoly_den_ne _ (by decide); swap; exact qfAdd_den_ne (qfMulPoly_den_ne _ (by decide)) (qfMulPoly_den_ne _ (by decide));
     rw [qfAdd_sound _ _ ht] at hz; swap; exact qfMulPoly_den_ne _ (by decide); swap; exact qfMulPoly_den_ne _ (by decide);
     simp only [qfMulPoly_sound] at hz; linarith)

private lemma theta_R_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) :
    theta R t = (4 / π ^ 2) * pref t * evalVec q_v1_0 q_v1_1 q_v1_2 q_v1_3 t := by
  have hR : R = fun s => (4 / π ^ 2) * pref s * evalVec q_v0_0 q_v0_1 q_v0_2 q_v0_3 s := by
    ext s; simp [R, evalVec, e0Fn, q_v0_0, q_v0_1, q_v0_2, q_v0_3, evalQF, evalDen]; ring
  rw [hR]; exact theta_pref_evalVec _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) cert_v1_0 cert_v1_1 cert_v1_2 cert_v1_3 ht

private lemma L4_op_R_zero_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1/4)) : L4_op R t = 0 := by
  have hR0 : R t = (4 / π ^ 2) * pref t * evalVec q_v0_0 q_v0_1 q_v0_2 q_v0_3 t := by
    simp [R, evalVec, e0Fn, q_v0_0, q_v0_1, q_v0_2, q_v0_3, evalQF, evalDen]; ring
  have h2 : ∀ s ∈ Set.Ioo (0 : ℝ) (1/4), theta (theta R) s = (4 / π ^ 2) * pref s * evalVec q_v2_0 q_v2_1 q_v2_2 q_v2_3 s := fun s hs => by
    have hev : theta R =ᶠ[nhds s] fun r => (4 / π ^ 2) * pref r * evalVec q_v1_0 q_v1_1 q_v1_2 q_v1_3 r :=
      eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun _ hr => theta_R_pos hr
    rw [show theta (theta R) s = theta (fun r => (4 / π ^ 2) * pref r * evalVec q_v1_0 q_v1_1 q_v1_2 q_v1_3 r) s by simp [theta, hev.deriv_eq]]
    exact theta_pref_evalVec _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) cert_v2_0 cert_v2_1 cert_v2_2 cert_v2_3 hs
  have h3 : ∀ s ∈ Set.Ioo (0 : ℝ) (1/4), theta (theta (theta R)) s = (4 / π ^ 2) * pref s * evalVec q_v3_0 q_v3_1 q_v3_2 q_v3_3 s := fun s hs => by
    have hev : theta (theta R) =ᶠ[nhds s] fun r => (4 / π ^ 2) * pref r * evalVec q_v2_0 q_v2_1 q_v2_2 q_v2_3 r :=
      eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) h2
    rw [show theta (theta (theta R)) s = theta (fun r => (4 / π ^ 2) * pref r * evalVec q_v2_0 q_v2_1 q_v2_2 q_v2_3 r) s by simp [theta, hev.deriv_eq]]
    exact theta_pref_evalVec _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) cert_v3_0 cert_v3_1 cert_v3_2 cert_v3_3 hs
  have h4 : theta (theta (theta (theta R))) t = (4 / π ^ 2) * pref t * evalVec q_v4_0 q_v4_1 q_v4_2 q_v4_3 t := by
    have hev : theta (theta (theta R)) =ᶠ[nhds t] fun r => (4 / π ^ 2) * pref r * evalVec q_v3_0 q_v3_1 q_v3_2 q_v3_3 r :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) h3
    rw [show theta (theta (theta (theta R))) t = theta (fun r => (4 / π ^ 2) * pref r * evalVec q_v3_0 q_v3_1 q_v3_2 q_v3_3 r) t by simp [theta, hev.deriv_eq]]
    exact theta_pref_evalVec _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) cert_v4_0 cert_v4_1 cert_v4_2 cert_v4_3 ht
  unfold L4_op; rw [hR0, theta_R_pos ht, h2 t ht, h3 t ht, h4]; simp only [evalVec]
  linear_combination (4 / π ^ 2) * pref t *
    (evalQF_qfL4_zero 0 ht * e0Fn t + evalQF_qfL4_zero 1 ht * e1Fn t + evalQF_qfL4_zero 2 ht * e2Fn t + evalQF_qfL4_zero 3 ht * e3Fn t)

/-! ## 5. 2変数発散証明書 (`BivZ`) と `L_4(I2D (· / 8)) = 0` -/

private noncomputable def HFn (x y t : ℝ) : ℝ := (1 - 4 * t * y) ^ 2 + 2 * t * x
private noncomputable def evalBiv (P : BivZ) (x y t : ℝ) : ℝ := P.foldr (fun (i,j,p) acc => x ^ i * y ^ j * evalZ p t + acc) 0
@[simp] private lemma evalBiv_nil (x y t : ℝ) : evalBiv [] x y t = 0 := rfl
@[simp] private lemma evalBiv_cons (i j : ℕ) (p : PolyZ) (P : BivZ) (x y t : ℝ) :
    evalBiv ((i,j,p) :: P) x y t = x ^ i * y ^ j * evalZ p t + evalBiv P x y t := rfl
private def bivInsert (i j : ℕ) (p : PolyZ) : BivZ → BivZ
  | [] => let tp := trimZ p; if tp.isEmpty then [] else [(i,j,tp)]
  | (i',j',q) :: rest =>
    if i == i' && j == j' then let s := trimZ (addZ p q); if s.isEmpty then rest else (i',j',s) :: rest
    else (i',j',q) :: bivInsert i j p rest
private lemma evalBiv_bivInsert (i j : ℕ) (p : PolyZ) (P : BivZ) (x y t : ℝ) :
    evalBiv (bivInsert i j p P) x y t = x ^ i * y ^ j * evalZ p t + evalBiv P x y t := by
  induction P with
  | nil => simp only [bivInsert]; split <;> [simp [evalZ_zero_of_empty p ‹_› t]; simp [evalZ_trimZ]]
  | cons hd rest ih =>
    obtain ⟨i',j',q⟩ := hd; simp only [bivInsert]; split
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; split
      · rename_i hs; have h0 : evalZ p t + evalZ q t = 0 := by rw [← evalZ_addZ]; exact evalZ_zero_of_empty _ hs t
        simp only [evalBiv_cons]; linear_combination -x ^ i * y ^ j * h0
      · simp only [evalBiv_cons, evalZ_trimZ, evalZ_addZ]; ring
    · simp only [evalBiv_cons, ih]; ring
private lemma evalBiv_foldl_ins (P acc : BivZ) (x y t : ℝ) :
    evalBiv (P.foldl (fun a (i,j,p) => bivInsert i j p a) acc) x y t = evalBiv P x y t + evalBiv acc x y t := by
  induction P generalizing acc with
  | nil => simp | cons hd rest ih => obtain ⟨i,j,p⟩ := hd; simp only [List.foldl_cons, ih, evalBiv_bivInsert, evalBiv_cons]; ring
private def bivNorm (P : BivZ) : BivZ := P.foldl (fun a (i,j,p) => bivInsert i j p a) []
private lemma evalBiv_bivNorm (P : BivZ) (x y t : ℝ) : evalBiv (bivNorm P) x y t = evalBiv P x y t := by
  simp [bivNorm, evalBiv_foldl_ins]
private def bivAdd (P Q : BivZ) : BivZ := P.foldl (fun a (i,j,p) => bivInsert i j p a) (bivNorm Q)
private lemma evalBiv_bivAdd (P Q : BivZ) (x y t : ℝ) : evalBiv (bivAdd P Q) x y t = evalBiv P x y t + evalBiv Q x y t := by
  simp [bivAdd, evalBiv_foldl_ins, evalBiv_bivNorm]
private def bivScale (c : ℤ) (P : BivZ) : BivZ := P.map (fun (i,j,p) => (i,j,scaleZ c p))
private lemma evalBiv_bivScale (c : ℤ) (P : BivZ) (x y t : ℝ) : evalBiv (bivScale c P) x y t = (c : ℝ) * evalBiv P x y t := by
  induction P with
  | nil => simp [bivScale]
  | cons hd rest ih => obtain ⟨i,j,p⟩ := hd; simp only [bivScale, List.map_cons, evalBiv_cons, evalZ_scaleZ]; change _ + evalBiv (bivScale c rest) x y t = _; rw [ih]; ring
private def bivSub (P Q : BivZ) : BivZ := bivAdd P (bivScale (-1) Q)
private lemma evalBiv_bivSub (P Q : BivZ) (x y t : ℝ) : evalBiv (bivSub P Q) x y t = evalBiv P x y t - evalBiv Q x y t := by
  simp [bivSub, evalBiv_bivAdd, evalBiv_bivScale]; ring
private def bivMul (P Q : BivZ) : BivZ :=
  P.foldl (fun acc (i1,j1,p1) => Q.foldl (fun acc2 (i2,j2,p2) => bivInsert (i1+i2) (j1+j2) (mulZ p1 p2) acc2) acc) []
private lemma evalBiv_bivMul (P Q : BivZ) (x y t : ℝ) : evalBiv (bivMul P Q) x y t = evalBiv P x y t * evalBiv Q x y t := by
  have hi : ∀ (i1 j1 : ℕ) (p1 : PolyZ) (R acc : BivZ),
      evalBiv (R.foldl (fun a (i2,j2,p2) => bivInsert (i1+i2) (j1+j2) (mulZ p1 p2) a) acc) x y t =
      x ^ i1 * y ^ j1 * evalZ p1 t * evalBiv R x y t + evalBiv acc x y t := by
    intro i1 j1 p1 R; induction R with
    | nil => simp
    | cons hd rest ih =>
      intro acc; obtain ⟨i2,j2,p2⟩ := hd
      simp only [List.foldl_cons, ih, evalBiv_bivInsert, evalBiv_cons, evalZ_mulZ, pow_add]; ring
  have ho : ∀ (R acc : BivZ),
      evalBiv (R.foldl (fun a (i1,j1,p1) => Q.foldl (fun a2 (i2,j2,p2) => bivInsert (i1+i2) (j1+j2) (mulZ p1 p2) a2) a) acc) x y t =
      evalBiv R x y t * evalBiv Q x y t + evalBiv acc x y t := by
    intro R; induction R with
    | nil => simp
    | cons hd rest ih => intro acc; obtain ⟨i1,j1,p1⟩ := hd; simp only [List.foldl_cons, ih, hi, evalBiv_cons]; ring
  simp [bivMul, ho]
private def bivMulPoly (q : PolyZ) (P : BivZ) : BivZ := P.map (fun (i,j,p) => (i,j,mulZ q p))
private lemma evalBiv_bivMulPoly (q : PolyZ) (P : BivZ) (x y t : ℝ) : evalBiv (bivMulPoly q P) x y t = evalZ q t * evalBiv P x y t := by
  induction P with
  | nil => simp [bivMulPoly]
  | cons hd rest ih => obtain ⟨i,j,p⟩ := hd; simp only [bivMulPoly, List.map_cons, evalBiv_cons, evalZ_mulZ]; change _ + evalBiv (bivMulPoly q rest) x y t = _; rw [ih]; ring
private def bivDtM (P : BivZ) : BivZ := P.map (fun (i,j,p) => (i,j,derivZ p))
private lemma hasDerivAt_evalBiv_t (P : BivZ) (x y t : ℝ) : HasDerivAt (fun s => evalBiv P x y s) (evalBiv (bivDtM P) x y t) t := by
  induction P with
  | nil => simpa [bivDtM] using hasDerivAt_const t (0 : ℝ)
  | cons hd rest ih => obtain ⟨i,j,p⟩ := hd; exact ((hasDerivAt_evalZ p t).const_mul (x ^ i * y ^ j)).add ih
private def bivDxM (P : BivZ) : BivZ := P.filterMap (fun (i,j,p) => if i = 0 then none else some (i-1,j,scaleZ (i : ℤ) p))
private lemma hasDerivAt_evalBiv_x (P : BivZ) (x y t : ℝ) : HasDerivAt (fun r => evalBiv P r y t) (evalBiv (bivDxM P) x y t) x := by
  induction P with
  | nil => simpa [bivDxM] using hasDerivAt_const x (0 : ℝ)
  | cons hd rest ih =>
    obtain ⟨i,j,p⟩ := hd
    have hterm := ((hasDerivAt_pow i x).mul_const (y ^ j)).mul_const (evalZ p t)
    cases i with
    | zero => exact (hterm.add ih).congr_deriv (by simp [bivDxM])
    | succ i' => exact (hterm.add ih).congr_deriv (by simp [bivDxM, evalZ_scaleZ]; ring)
private def bivDyM (P : BivZ) : BivZ := P.filterMap (fun (i,j,p) => if j = 0 then none else some (i,j-1,scaleZ (j : ℤ) p))
private lemma hasDerivAt_evalBiv_y (P : BivZ) (x y t : ℝ) : HasDerivAt (fun r => evalBiv P x r t) (evalBiv (bivDyM P) x y t) y := by
  induction P with
  | nil => simpa [bivDyM] using hasDerivAt_const y (0 : ℝ)
  | cons hd rest ih =>
    obtain ⟨i,j,p⟩ := hd
    have hterm := ((hasDerivAt_pow j y).const_mul (x ^ i)).mul_const (evalZ p t)
    cases j with
    | zero => exact (hterm.add ih).congr_deriv (by simp [bivDyM])
    | succ j' => exact (hterm.add ih).congr_deriv (by simp [bivDyM, evalZ_scaleZ]; ring)
private def bivEqB (P Q : BivZ) : Bool := (bivSub P Q).isEmpty
private lemma evalBiv_eq_of_bivEqB {P Q : BivZ} (h : bivEqB P Q = true) (x y t : ℝ) : evalBiv P x y t = evalBiv Q x y t := by
  have hz : evalBiv (bivSub P Q) x y t = 0 := by rw [List.isEmpty_iff.mp h]; rfl
  rw [evalBiv_bivSub] at hz; linarith

private def H3B : BivZ := [(0,0,[1]),(1,0,[0,2]),(0,1,[0,-8]),(0,2,[0,0,16])]
private def H3tB : BivZ := bivDtM H3B
private def H2B : BivZ := bivMul H3B H3B
private def H3pB : BivZ := bivMul H3B H2B
private def H4pB : BivZ := bivMul H2B H2B
private lemma evalBiv_H3B (x y t : ℝ) : evalBiv H3B x y t = HFn x y t := by
  simp only [H3B, HFn, evalBiv_cons, evalBiv_nil, evalZ_cons, evalZ_nil]; push_cast; ring
private def bivStepT (k : ℕ) (P : BivZ) : BivZ :=
  bivSub (bivScale 2 (bivMul (bivDtM P) H3B)) (bivScale (2 * (k : ℤ) + 1) (bivMul P H3tB))
private def M_B : ℕ → BivZ | 0 => [(0,0,[1])] | 1 => M1B | 2 => M2B | 3 => M3B | 4 => M4B | _ => []
private def bivDxB (P : BivZ) : BivZ :=
  bivSub (bivMul (bivAdd (bivMul [(0,0,[1]),(1,0,[-2])] P) (bivScale 2 (bivMul [(1,0,[1]),(2,0,[-1])] (bivDxM P)))) H3B)
         (bivScale 7 (bivMul (bivMul [(1,0,[1]),(2,0,[-1])] P) (bivDxM H3B)))
private def bivDyB (P : BivZ) : BivZ :=
  bivSub (bivMul (bivAdd (bivMul [(0,0,[1]),(0,1,[-2])] P) (bivScale 2 (bivMul [(0,1,[1]),(0,2,[-1])] (bivDyM P)))) H3B)
         (bivScale 7 (bivMul (bivMul [(0,1,[1]),(0,2,[-1])] P) (bivDyM H3B)))
private def lhsDivB : BivZ :=
  bivScale 3 (bivAdd (bivMulPoly (scaleZ 16 A0Z) H4pB)
    (bivAdd (bivMulPoly (scaleZ 8 A1Z) (bivMul M1B H3pB))
      (bivAdd (bivMulPoly (scaleZ 4 A2Z) (bivMul M2B H2B))
        (bivAdd (bivMulPoly (scaleZ 2 A3Z) (bivMul M3B H3B)) (bivMulPoly A4Z M4B)))))
private def rhsDivB : BivZ := bivScale 8 (bivAdd (bivDxB P1B) (bivDyB P2B))

private theorem cert_M1 : bivEqB (bivStepT 0 (M_B 0)) M1B = true := by rfl
private theorem cert_M2 : bivEqB (bivStepT 1 M1B) M2B = true := by rfl
private theorem cert_M3 : bivEqB (bivStepT 2 M2B) M3B = true := by rfl
private theorem cert_M4 : bivEqB (bivStepT 3 M3B) M4B = true := by rfl
private theorem cert_div_biv : bivEqB lhsDivB rhsDivB = true := by rfl

private lemma HFn_lb {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : min (4/5 : ℝ) ((1 - 4 * t) ^ 2) ≤ HFn x y t := by
  unfold HFn; by_cases h : 0 ≤ t
  · have : 0 < 1 - 4 * t := by linarith [ht.2]
    have : 1 - 4 * t ≤ 1 - 4 * t * y := by nlinarith
    exact (min_le_right _ _).trans (by nlinarith)
  · have : 1 ≤ 1 - 4 * t * y := by nlinarith
    exact (min_le_left _ _).trans (by nlinarith [ht.1])
private lemma HFn_pos {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : 0 < HFn x y t :=
  lt_of_lt_of_le (lt_min (by norm_num) (sq_pos_of_pos (by linarith [ht.2]))) (HFn_lb hx0 hx1 hy0 hy1 ht)
private def polyBound (p : PolyZ) : ℝ := p.foldr (fun c acc => |(c : ℝ)| + acc) 0
private def bivBound (P : BivZ) : ℝ := P.foldr (fun (_,_,p) acc => polyBound p + acc) 0
private lemma abs_evalZ_le (p : PolyZ) {t : ℝ} (ht : |t| ≤ 1) : |evalZ p t| ≤ polyBound p := by
  induction p with
  | nil => simp [polyBound]
  | cons c cs ih =>
    simp only [evalZ_cons, polyBound]
    calc |(c : ℝ) + t * evalZ cs t| ≤ |(c : ℝ)| + |t| * |evalZ cs t| := by simpa [abs_mul] using abs_add_le (c : ℝ) (t * evalZ cs t)
      _ ≤ |(c : ℝ)| + 1 * polyBound cs := by gcongr
      _ = |(c : ℝ)| + polyBound cs := by ring
private lemma abs_evalBiv_le (P : BivZ) {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ht : |t| ≤ 1) : |evalBiv P x y t| ≤ bivBound P := by
  induction P with
  | nil => simp [bivBound]
  | cons hd rest ih =>
    obtain ⟨i,j,p⟩ := hd; simp only [evalBiv_cons, bivBound]
    have hxi : |x ^ i| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hx0 i)]; exact pow_le_one₀ hx0 hx1
    have hyj : |y ^ j| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hy0 j)]; exact pow_le_one₀ hy0 hy1
    calc |x ^ i * y ^ j * evalZ p t + evalBiv rest x y t|
        ≤ |x ^ i| * |y ^ j| * |evalZ p t| + |evalBiv rest x y t| := by simpa [abs_mul] using abs_add_le (x ^ i * y ^ j * evalZ p t) (evalBiv rest x y t)
      _ ≤ 1 * 1 * polyBound p + bivBound rest := by gcongr; exact abs_evalZ_le p ht
      _ = polyBound p + bivBound rest := by ring
private lemma bivBound_nonneg (P : BivZ) : 0 ≤ bivBound P := by
  induction P with
  | nil => simp [bivBound]
  | cons hd rest ih =>
    obtain ⟨_,_,p⟩ := hd
    have hp : 0 ≤ polyBound p := by
      induction p with
      | nil => simp [polyBound]
      | cons c cs ihp => rw [show polyBound (c :: cs) = |(c : ℝ)| + polyBound cs from rfl]; linarith [abs_nonneg (c : ℝ), ihp]
    rw [show bivBound ((_, _, p) :: rest) = polyBound p + bivBound rest from rfl]; linarith [hp, ih]

private noncomputable def kernelNH (k : ℕ) (P : BivZ) (t u v : ℝ) : ℝ :=
  evalBiv P (sin u ^ 2) (sin v ^ 2) t / (HFn (sin u ^ 2) (sin v ^ 2) t ^ k * √(HFn (sin u ^ 2) (sin v ^ 2) t))
private lemma continuous_kernelNH (k : ℕ) (P : BivZ) {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) :
    Continuous (fun p : ℝ × ℝ => kernelNH k P t p.1 p.2) := by
  have hcb : Continuous (fun p : ℝ × ℝ => evalBiv P (sin p.1 ^ 2) (sin p.2 ^ 2) t) := by
    induction P with
    | nil => exact continuous_const
    | cons hd rest ih =>
      obtain ⟨i,j,_⟩ := hd
      exact ((((continuous_sin.comp continuous_fst).pow 2).pow i).mul
        (((continuous_sin.comp continuous_snd).pow 2).pow j) |>.mul continuous_const).add ih
  have hcH : Continuous (fun p : ℝ × ℝ => HFn (sin p.1 ^ 2) (sin p.2 ^ 2) t) := by unfold HFn; fun_prop
  refine hcb.div ((hcH.pow k).mul hcH.sqrt) fun p => ?_
  have hp := HFn_pos (sq_nonneg _) (sin_sq_le_one p.1) (sq_nonneg _) (sin_sq_le_one p.2) ht
  exact mul_ne_zero (pow_ne_zero k (ne_of_gt hp)) (ne_of_gt (Real.sqrt_pos.mpr hp))
private lemma hasDerivAt_kernelNH (k : ℕ) (P : BivZ) (u v : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) :
    HasDerivAt (fun s => kernelNH k P s u v) (kernelNH (k + 1) (bivStepT k P) t u v / 2) t := by
  set x := sin u ^ 2; set y := sin v ^ 2
  have hH := HFn_pos (sq_nonneg _) (sin_sq_le_one u) (sq_nonneg _) (sin_sq_le_one v) ht
  have hsH := Real.sqrt_pos.mpr hH
  have hH_d : HasDerivAt (fun s => HFn x y s) (evalBiv H3tB x y t) t :=
    (hasDerivAt_evalBiv_t H3B x y t).congr_of_eventuallyEq (Eventually.of_forall fun s => (evalBiv_H3B x y s).symm)
  have hden_d : HasDerivAt (fun s => HFn x y s ^ k * √(HFn x y s))
      ((k : ℝ) * HFn x y t ^ (k - 1) * evalBiv H3tB x y t * √(HFn x y t) +
        HFn x y t ^ k * (evalBiv H3tB x y t / (2 * √(HFn x y t)))) t :=
    ((hasDerivAt_pow k (HFn x y t)).comp t hH_d).mul (hH_d.sqrt (ne_of_gt hH))
  refine ((hasDerivAt_evalBiv_t P x y t).div hden_d (mul_ne_zero (pow_ne_zero k (ne_of_gt hH)) (ne_of_gt hsH))).congr_deriv ?_
  have hsq : √(HFn x y t) ^ 2 = HFn x y t := Real.sq_sqrt (le_of_lt hH)
  have hpa : HFn x y t * ((k : ℝ) * HFn x y t ^ (k - 1)) = (k : ℝ) * HFn x y t ^ k := by
    cases k with | zero => simp | succ k' => simp [pow_succ]; ring
  have hpow : HFn x y t ^ (k + 1) = HFn x y t ^ k * HFn x y t := pow_succ _ k
  simp only [kernelNH, bivStepT, evalBiv_bivSub, evalBiv_bivScale, evalBiv_bivMul, evalBiv_H3B,
    Int.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  rw [hpow]
  set H := HFn x y t; set sH := √H; set Pv := evalBiv P x y t
  set dP := evalBiv (bivDtM P) x y t; set dH := evalBiv H3tB x y t
  change (dP * (H ^ k * sH) - Pv * ((k : ℝ) * H ^ (k - 1) * dH * sH + H ^ k * (dH / (2 * sH)))) / (H ^ k * sH) ^ 2 =
    (2 * (dP * H) - (2 * (k : ℝ) + 1) * (Pv * dH)) / (H ^ k * H * sH) / 2
  have hHne : H ≠ 0 := ne_of_gt hH; have hsHne : sH ≠ 0 := ne_of_gt hsH
  field_simp [hHne, hsHne, pow_ne_zero k hHne]
  rw [hsq]
  linear_combination -2 * H * Pv * dH * hpa

private lemma hasDerivAt_double_integral_real {K K' : ℝ → ℝ → ℝ → ℝ} {t δ C : ℝ} (hδ : 0 < δ)
    (hK_cont : ∀ s ∈ Metric.ball t δ, Continuous (fun p : ℝ × ℝ => K s p.1 p.2))
    (hK'_cont : ∀ s ∈ Metric.ball t δ, Continuous (fun p : ℝ × ℝ => K' s p.1 p.2))
    (hbd : ∀ s ∈ Metric.ball t δ, ∀ u v : ℝ, ‖K' s u v‖ ≤ C)
    (hd : ∀ s ∈ Metric.ball t δ, ∀ u v : ℝ, HasDerivAt (fun r => K r u v) (K' s u v) s) :
    HasDerivAt (fun r => ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), K r u v)
      (∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), K' t u v) t := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hinner : ∀ v : ℝ, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun r => ∫ u in (0 : ℝ)..(π / 2), K r u v)
        (∫ u in (0 : ℝ)..(π / 2), K' s u v) s := fun v s hs => by
    have hδ' : 0 < δ - dist s t := sub_pos.mpr (Metric.mem_ball.mp hs)
    have hsub' : Metric.ball s (δ - dist s t) ⊆ Metric.ball t δ := fun r hr => by
      rw [Metric.mem_ball] at hr ⊢; linarith [dist_triangle r s t]
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds s hδ')
      (eventually_of_mem (Metric.ball_mem_nhds s hδ') fun r hr =>
        ((hK_cont r (hsub' hr)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (((hK_cont s hs).comp (continuous_id.prodMk continuous_const)).integrableOn_Ioc)
      (((hK'_cont s hs).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun u r hr => hbd r (hsub' hr) u v)
      (integrableOn_const (μ := volume) (C := C) (hs := measure_Ioc_lt_top.ne))
      (Eventually.of_forall fun u r hr => hd r (hsub' hr) u v)).2
    rw [show (fun r => ∫ u in (0 : ℝ)..(π / 2), K r u v) = fun r => ∫ u, K r u v ∂μ by
          ext r; simp [μ, intervalIntegral.integral_of_le hpi], intervalIntegral.integral_of_le hpi]; exact hres
  have hcp : ∀ {G : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ => G p.1 p.2) →
      Continuous (fun v => ∫ u in (0 : ℝ)..(π / 2), G u v) := fun {G} hG =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v u => G u v) (hG.comp continuous_swap) 0 (π / 2)
  have houter := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds t hδ)
    (eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs => (hcp (hK_cont s hs)).aestronglyMeasurable)
    (hcp (hK_cont t (Metric.mem_ball_self hδ))).integrableOn_Ioc
    (hcp (hK'_cont t (Metric.mem_ball_self hδ))).aestronglyMeasurable
    (Eventually.of_forall fun v s hs => by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π / 2)
        (f := fun u => K' s u v) (C := C) (fun u _ => hbd s hs u v)
      rwa [sub_zero, abs_of_nonneg hpi] at h)
    (integrableOn_const (μ := volume) (C := C * (π / 2)) (hs := measure_Ioc_lt_top.ne))
    (Eventually.of_forall fun v s hs => hinner v s hs)).2
  rw [show (fun r => ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), K r u v) =
        fun r => ∫ v, (∫ u in (0 : ℝ)..(π / 2), K r u v) ∂μ by
          ext r; simp [μ, intervalIntegral.integral_of_le hpi], intervalIntegral.integral_of_le hpi]; exact houter

private lemma hasDerivAt_double_integral_complex {K K' : ℂ → ℝ → ℝ → ℂ} {z : ℂ} {r C : ℝ} (hr : 0 < r)
    (hK_cont : ∀ w ∈ Metric.ball z r, Continuous (fun p : ℝ × ℝ => K w p.1 p.2))
    (hK'_cont : ∀ w ∈ Metric.ball z r, Continuous (fun p : ℝ × ℝ => K' w p.1 p.2))
    (hbd : ∀ w ∈ Metric.ball z r, ∀ u v : ℝ, ‖K' w u v‖ ≤ C)
    (hd : ∀ w ∈ Metric.ball z r, ∀ u v : ℝ, HasDerivAt (fun s => K s u v) (K' w u v) w) :
    HasDerivAt (fun w => ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), K w u v)
      (∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), K' z u v) z := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hinner : ∀ v : ℝ, ∀ w ∈ Metric.ball z r,
      HasDerivAt (fun s => ∫ u in (0 : ℝ)..(π / 2), K s u v)
        (∫ u in (0 : ℝ)..(π / 2), K' w u v) w := fun v w hw => by
    have hr' : 0 < r - dist w z := sub_pos.mpr (Metric.mem_ball.mp hw)
    have hsub' : Metric.ball w (r - dist w z) ⊆ Metric.ball z r := fun s hs => by
      rw [Metric.mem_ball] at hs ⊢; linarith [dist_triangle s w z]
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds w hr')
      (eventually_of_mem (Metric.ball_mem_nhds w hr') fun s hs =>
        ((hK_cont s (hsub' hs)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (((hK_cont w hw).comp (continuous_id.prodMk continuous_const)).integrableOn_Ioc)
      (((hK'_cont w hw).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun u s hs => hbd s (hsub' hs) u v)
      (integrableOn_const (μ := volume) (C := C) (hs := measure_Ioc_lt_top.ne))
      (Eventually.of_forall fun u s hs => hd s (hsub' hs) u v)).2
    rw [show (fun s => ∫ u in (0 : ℝ)..(π / 2), K s u v) = fun s => ∫ u, K s u v ∂μ by
          ext s; simp [μ, intervalIntegral.integral_of_le hpi], intervalIntegral.integral_of_le hpi]; exact hres
  have hcp : ∀ {G : ℝ → ℝ → ℂ}, Continuous (fun p : ℝ × ℝ => G p.1 p.2) →
      Continuous (fun v => ∫ u in (0 : ℝ)..(π / 2), G u v) := fun {G} hG =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v u => G u v) (hG.comp continuous_swap) 0 (π / 2)
  have houter := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds z hr)
    (eventually_of_mem (Metric.ball_mem_nhds z hr) fun w hw => (hcp (hK_cont w hw)).aestronglyMeasurable)
    (hcp (hK_cont z (Metric.mem_ball_self hr))).integrableOn_Ioc
    (hcp (hK'_cont z (Metric.mem_ball_self hr))).aestronglyMeasurable
    (Eventually.of_forall fun v w hw => by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π / 2)
        (f := fun u => K' w u v) (C := C) (fun u _ => hbd w hw u v)
      rwa [sub_zero, abs_of_nonneg hpi] at h)
    (integrableOn_const (μ := volume) (C := C * (π / 2)) (hs := measure_Ioc_lt_top.ne))
    (Eventually.of_forall fun v w hw => hinner v w hw)).2
  rw [show (fun w => ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), K w u v) =
        fun w => ∫ v, (∫ u in (0 : ℝ)..(π / 2), K w u v) ∂μ by
          ext w; simp [μ, intervalIntegral.integral_of_le hpi], intervalIntegral.integral_of_le hpi]; exact houter

private noncomputable def I_NH (k : ℕ) (P : BivZ) (t : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), kernelNH k P t u v
private lemma hasDerivAt_I_NH (k : ℕ) (P : BivZ) {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) :
    HasDerivAt (I_NH k P) (I_NH (k + 1) (bivStepT k P) t / 2) t := by
  set δ := min (t + 1/10) (1/4 - t) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) (by norm_num)
  have hsubI : ∀ s ∈ Metric.ball t δ, s ∈ Set.Ioo (-1/10 : ℝ) (1/4) ∧ |s| ≤ 1 ∧ (1 - 4 * t) / 2 ≤ 1 - 4 * s := fun s hs => by
    have hst := abs_lt.mp (by simpa [Real.dist_eq] using hs : |s - t| < δ)
    have h1 : δ ≤ (t + 1/10) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (1/4 - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  set ε := min (4/5 : ℝ) (((1 - 4 * t) / 2) ^ 2)
  have hε : 0 < ε := lt_min (by norm_num) (sq_pos_of_pos (by linarith [ht.2]))
  generalize hQ : bivStepT k P = Q
  set C := bivBound Q / (2 * ε ^ (k + 1) * √ε)
  have hres := hasDerivAt_double_integral_real (K := kernelNH k P) (K' := fun s u v => kernelNH (k + 1) Q s u v / 2)
    hδ (fun s hs => continuous_kernelNH k P (hsubI s hs).1)
    (fun s hs => (continuous_kernelNH (k + 1) Q (hsubI s hs).1).div_const 2)
    (fun s hs u v => by
      have ⟨hsI, hs1, h14⟩ := hsubI s hs
      have hlb : ε ≤ HFn (sin u ^ 2) (sin v ^ 2) s :=
        (min_le_min_left _ (by nlinarith [ht.2, h14] : ((1 - 4 * t) / 2) ^ 2 ≤ (1 - 4 * s) ^ 2)).trans
          (HFn_lb (sq_nonneg _) (sin_sq_le_one u) (sq_nonneg _) (sin_sq_le_one v) hsI)
      have hH := lt_of_lt_of_le hε hlb
      have hnum := abs_evalBiv_le Q (sq_nonneg _) (sin_sq_le_one u) (sq_nonneg _) (sin_sq_le_one v) hs1
      simp only [kernelNH, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (mul_pos (pow_pos hH _) (Real.sqrt_pos.mpr hH))]
      rw [div_div, show HFn (sin u ^ 2) (sin v ^ 2) s ^ (k + 1) * √(HFn (sin u ^ 2) (sin v ^ 2) s) * 2 =
          2 * HFn (sin u ^ 2) (sin v ^ 2) s ^ (k + 1) * √(HFn (sin u ^ 2) (sin v ^ 2) s) by ring]
      exact div_le_div₀ (bivBound_nonneg _) hnum (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hε) hlb (k + 1)) (by norm_num))
          (Real.sqrt_le_sqrt hlb) (Real.sqrt_nonneg _) (by positivity)))
    (fun s hs u v => by rw [← hQ]; exact hasDerivAt_kernelNH k P u v (hsubI s hs).1)
  exact hres.congr_deriv (by simp only [I_NH, intervalIntegral.integral_div])

private lemma I_NH_zero_eq_I2D (t : ℝ) : I2D (t / 8) = (4 / π ^ 2) * I_NH 0 (M_B 0) t := by
  simp only [I2D, I_NH, kernelNH, M_B, evalBiv_cons, evalBiv_nil, evalZ_cons, evalZ_nil, HFn,
    pow_zero, one_mul, mul_one, Int.cast_one, mul_zero, add_zero]
  congr 1; refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun u _ => ?_; congr 2; ring
private lemma iteratedDeriv_I2D_eq (k : ℕ) (hk : k ≤ 4) {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) :
    iteratedDeriv k (fun s => I2D (s / 8)) t = (4 / π ^ 2) * (I_NH k (M_B k) t / (2 : ℝ) ^ k) := by
  induction k generalizing t with
  | zero => simp [I_NH_zero_eq_I2D]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun s => I2D (s / 8)) =ᶠ[nhds t] fun s => (4 / π ^ 2) * (I_NH k (M_B k) s / (2 : ℝ) ^ k) :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs => ih (by omega) hs
    rw [hev.deriv_eq, (((hasDerivAt_I_NH k (M_B k) ht).div_const ((2 : ℝ) ^ k)).const_mul (4 / π ^ 2)).deriv]
    have hstep : I_NH (k + 1) (bivStepT k (M_B k)) t = I_NH (k + 1) (M_B (k + 1)) t := by
      simp only [I_NH]; refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun u _ => ?_
      simp only [kernelNH]
      have hEq : evalBiv (bivStepT k (M_B k)) (sin u ^ 2) (sin v ^ 2) t = evalBiv (M_B (k + 1)) (sin u ^ 2) (sin v ^ 2) t := by
        have hk4 : k < 4 := by omega
        interval_cases k
        · exact evalBiv_eq_of_bivEqB cert_M1 _ _ _
        · exact evalBiv_eq_of_bivEqB cert_M2 _ _ _
        · exact evalBiv_eq_of_bivEqB cert_M3 _ _ _
        · exact evalBiv_eq_of_bivEqB cert_M4 _ _ _
      rw [hEq]
    rw [hstep, pow_succ]; ring

private lemma L4_op_eq_t2_L4_ord {f : ℝ → ℝ} {t : ℝ}
    (hdiff : ∀ k < 4, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (iteratedDeriv k f) s) :
    L4_op f t = t ^ 2 * (evalZ A0Z t * f t + evalZ A1Z t * deriv f t +
      evalZ A2Z t * iteratedDeriv 2 f t + evalZ A3Z t * iteratedDeriv 3 f t + evalZ A4Z t * iteratedDeriv 4 f t) := by
  have h1 : theta f = fun s => s * deriv f s := rfl
  have h2 : ∀ᶠ s in 𝓝 t, theta (theta f) s = s * deriv f s + s ^ 2 * iteratedDeriv 2 f s := by
    filter_upwards [hdiff 1 (by omega)] with s hs
    have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
      have heq : iteratedDeriv 2 f s = deriv (deriv f) s := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]; simp only [iteratedDeriv_one]
      rw [heq]; exact (show DifferentiableAt ℝ (deriv f) s by simpa [iteratedDeriv_one] using hs).hasDerivAt
    have hd := (hasDerivAt_id s).mul hd1
    rw [show theta (theta f) s = s * deriv (fun r => r * deriv f r) s from rfl]
    change s * deriv (id * deriv f) s = _
    rw [hd.deriv]; simp only [id_eq]; ring
  have h3 : ∀ᶠ s in 𝓝 t, theta (theta (theta f)) s = s * deriv f s + 3 * s ^ 2 * iteratedDeriv 2 f s + s ^ 3 * iteratedDeriv 3 f s := by
    filter_upwards [h2.eventually_nhds, hdiff 1 (by omega), hdiff 2 (by omega)] with s hev hd1 hd2
    have hd1' : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
      have heq : iteratedDeriv 2 f s = deriv (deriv f) s := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]; simp only [iteratedDeriv_one]
      rw [heq]; exact (show DifferentiableAt ℝ (deriv f) s by simpa [iteratedDeriv_one] using hd1).hasDerivAt
    have hd2' : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f s) s := by
      have heq : iteratedDeriv 3 f s = deriv (iteratedDeriv 2 f) s := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      rw [heq]; exact hd2.hasDerivAt
    have hdt := ((hasDerivAt_id s).mul hd1').add (((hasDerivAt_pow 2 s).congr_deriv (by ring : _ = 2 * s)).mul hd2')
    change s * deriv (theta (theta f)) s = _; rw [Filter.EventuallyEq.deriv_eq hev]
    change s * deriv ((id * deriv f) + ((fun r => r ^ 2) * iteratedDeriv 2 f)) s = _; rw [hdt.deriv]; simp only [id_eq]; ring
  have h4 : theta (theta (theta (theta f))) t =
      t * deriv f t + 7 * t ^ 2 * iteratedDeriv 2 f t + 6 * t ^ 3 * iteratedDeriv 3 f t + t ^ 4 * iteratedDeriv 4 f t := by
    have hd1' : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
      have heq : iteratedDeriv 2 f t = deriv (deriv f) t := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]; simp only [iteratedDeriv_one]
      rw [heq]; exact (show DifferentiableAt ℝ (deriv f) t by simpa [iteratedDeriv_one] using (hdiff 1 (by omega)).self_of_nhds).hasDerivAt
    have hd2' : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f t) t := by
      have heq : iteratedDeriv 3 f t = deriv (iteratedDeriv 2 f) t := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      rw [heq]; exact (hdiff 2 (by omega)).self_of_nhds.hasDerivAt
    have hd3' : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f t) t := by
      have heq : iteratedDeriv 4 f t = deriv (iteratedDeriv 3 f) t := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ]
      rw [heq]; exact (hdiff 3 (by omega)).self_of_nhds.hasDerivAt
    have hdt := (((hasDerivAt_id t).mul hd1').add ((((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by ring : _ = 6 * t)).mul hd2')).add
      (((hasDerivAt_pow 3 t).congr_deriv (by ring : _ = 3 * t ^ 2)).mul hd3')
    change t * deriv (theta (theta (theta f))) t = _; rw [Filter.EventuallyEq.deriv_eq h3]
    change t * deriv (((id * deriv f) + ((fun r => 3 * r ^ 2) * iteratedDeriv 2 f)) + ((fun r => r ^ 3) * iteratedDeriv 3 f)) t = _
    rw [hdt.deriv]; simp only [id_eq]; ring
  unfold L4_op; rw [show theta f t = t * deriv f t from rfl, h2.self_of_nhds, h3.self_of_nhds, h4]
  simp only [Q0Z,Q1Z,Q2Z,Q3Z,Q4Z,A0Z,A1Z,A2Z,A3Z,A4Z,evalZ_cons,evalZ_nil]; push_cast; ring

private lemma evalBiv_bivDxB (P : BivZ) (x y t : ℝ) :
    evalBiv (bivDxB P) x y t =
      ((1 - 2 * x) * evalBiv P x y t + 2 * x * (1 - x) * evalBiv (bivDxM P) x y t) * HFn x y t -
      7 * x * (1 - x) * evalBiv P x y t * evalBiv (bivDxM H3B) x y t := by
  simp only [bivDxB, evalBiv_bivSub, evalBiv_bivMul, evalBiv_bivAdd, evalBiv_bivScale,
    evalBiv_H3B, evalBiv_cons, evalBiv_nil, evalZ_cons, evalZ_nil]; push_cast; ring
private lemma evalBiv_bivDyB (P : BivZ) (x y t : ℝ) :
    evalBiv (bivDyB P) x y t =
      ((1 - 2 * y) * evalBiv P x y t + 2 * y * (1 - y) * evalBiv (bivDyM P) x y t) * HFn x y t -
      7 * y * (1 - y) * evalBiv P x y t * evalBiv (bivDyM H3B) x y t := by
  simp only [bivDyB, evalBiv_bivSub, evalBiv_bivMul, evalBiv_bivAdd, evalBiv_bivScale,
    evalBiv_H3B, evalBiv_cons, evalBiv_nil, evalZ_cons, evalZ_nil]; push_cast; ring

private lemma bivDiv_alg (φ H Pv dP dH : ℝ) (hH : 0 < H) :
    (((1 - 2 * sin φ ^ 2) * Pv + sin φ * cos φ * (dP * (2 * sin φ * cos φ))) * (H ^ 3 * √H) -
      sin φ * cos φ * Pv *
        (3 * H ^ 2 * (dH * (2 * sin φ * cos φ)) * √H + H ^ 3 * (dH * (2 * sin φ * cos φ) / (2 * √H)))) /
      (H ^ 3 * √H) ^ 2 =
    (((1 - 2 * sin φ ^ 2) * Pv + 2 * sin φ ^ 2 * (1 - sin φ ^ 2) * dP) * H -
      7 * sin φ ^ 2 * (1 - sin φ ^ 2) * Pv * dH) / (H ^ 4 * √H) := by
  have hsH : 0 < √H := Real.sqrt_pos.mpr hH
  have hsq : √H ^ 2 = H := Real.sq_sqrt (le_of_lt hH)
  have hsc : sin φ ^ 2 * cos φ ^ 2 = sin φ ^ 2 * (1 - sin φ ^ 2) := by nlinarith [sin_sq_add_cos_sq φ]
  field_simp [ne_of_gt hH, ne_of_gt hsH]
  rw [hsq]
  linear_combination (2 * dP * H ^ 2 - 7 * Pv * dH * H) * hsc

private lemma int_bivDiv_zero (isX : Bool) (P : BivZ) (w : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) :
    (∫ φ in (0 : ℝ)..(π / 2), kernelNH 4 (if isX then bivDxB P else bivDyB P) t (if isX then φ else w) (if isX then w else φ)) = 0 := by
  let g : ℝ → ℝ := fun φ =>
    let u := if isX then φ else w; let v := if isX then w else φ
    sin φ * cos φ * evalBiv P (sin u ^ 2) (sin v ^ 2) t / (HFn (sin u ^ 2) (sin v ^ 2) t ^ 3 * √(HFn (sin u ^ 2) (sin v ^ 2) t))
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt g (kernelNH 4 (if isX then bivDxB P else bivDyB P) t (if isX then φ else w) (if isX then w else φ)) φ := fun φ _ => by
    cases isX <;> dsimp only [g]
    · have hH := HFn_pos (sq_nonneg _) (sin_sq_le_one w) (sq_nonneg _) (sin_sq_le_one φ) ht
      have hsH := ne_of_gt (Real.sqrt_pos.mpr hH); have hHne := ne_of_gt hH
      have hy_d : HasDerivAt (fun r => sin r ^ 2) (2 * sin φ * cos φ) φ := ((hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
      have hsc_d : HasDerivAt (fun r => sin r * cos r) (1 - 2 * sin φ ^ 2) φ :=
        ((hasDerivAt_sin φ).mul (hasDerivAt_cos φ)).congr_deriv (by linarith [sin_sq_add_cos_sq φ])
      have hH_d := ((hasDerivAt_evalBiv_y H3B (sin w ^ 2) (sin φ ^ 2) t).comp φ hy_d).congr_of_eventuallyEq
        (Eventually.of_forall fun r => (evalBiv_H3B (sin w ^ 2) (sin r ^ 2) t).symm)
      have hden_d := ((hasDerivAt_pow 3 (HFn (sin w ^ 2) (sin φ ^ 2) t)).comp φ hH_d).mul (hH_d.sqrt hHne)
      refine ((hsc_d.mul ((hasDerivAt_evalBiv_y P (sin w ^ 2) (sin φ ^ 2) t).comp φ hy_d)).div hden_d (mul_ne_zero (pow_ne_zero 3 hHne) hsH)).congr_deriv ?_
      simp only [kernelNH, Bool.false_eq_true, ↓reduceIte, Pi.mul_apply, Function.comp_apply, Nat.cast_ofNat, evalBiv_bivDyB]
      exact bivDiv_alg φ (HFn (sin w ^ 2) (sin φ ^ 2) t) (evalBiv P (sin w ^ 2) (sin φ ^ 2) t)
        (evalBiv (bivDyM P) (sin w ^ 2) (sin φ ^ 2) t) (evalBiv (bivDyM H3B) (sin w ^ 2) (sin φ ^ 2) t) hH
    · have hH := HFn_pos (sq_nonneg _) (sin_sq_le_one φ) (sq_nonneg _) (sin_sq_le_one w) ht
      have hsH := ne_of_gt (Real.sqrt_pos.mpr hH); have hHne := ne_of_gt hH
      have hx_d : HasDerivAt (fun r => sin r ^ 2) (2 * sin φ * cos φ) φ := ((hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
      have hsc_d : HasDerivAt (fun r => sin r * cos r) (1 - 2 * sin φ ^ 2) φ :=
        ((hasDerivAt_sin φ).mul (hasDerivAt_cos φ)).congr_deriv (by linarith [sin_sq_add_cos_sq φ])
      have hH_d := ((hasDerivAt_evalBiv_x H3B (sin φ ^ 2) (sin w ^ 2) t).comp φ hx_d).congr_of_eventuallyEq
        (Eventually.of_forall fun r => (evalBiv_H3B (sin r ^ 2) (sin w ^ 2) t).symm)
      have hden_d := ((hasDerivAt_pow 3 (HFn (sin φ ^ 2) (sin w ^ 2) t)).comp φ hH_d).mul (hH_d.sqrt hHne)
      refine ((hsc_d.mul ((hasDerivAt_evalBiv_x P (sin φ ^ 2) (sin w ^ 2) t).comp φ hx_d)).div hden_d (mul_ne_zero (pow_ne_zero 3 hHne) hsH)).congr_deriv ?_
      simp only [kernelNH, ↓reduceIte, Pi.mul_apply, Function.comp_apply, Nat.cast_ofNat, evalBiv_bivDxB]
      exact bivDiv_alg φ (HFn (sin φ ^ 2) (sin w ^ 2) t) (evalBiv P (sin φ ^ 2) (sin w ^ 2) t)
        (evalBiv (bivDxM P) (sin φ ^ 2) (sin w ^ 2) t) (evalBiv (bivDxM H3B) (sin φ ^ 2) (sin w ^ 2) t) hH
  have hint : IntervalIntegrable (fun φ => kernelNH 4 (if isX then bivDxB P else bivDyB P) t (if isX then φ else w) (if isX then w else φ)) volume 0 (π / 2) := by
    cases isX
    · exact ((continuous_kernelNH 4 (bivDyB P) ht).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact ((continuous_kernelNH 4 (bivDxB P) ht).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [g, cos_pi_div_two]

private lemma dblInt_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    (∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), f u v) +
    (∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), g u v) =
    ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), (f u v + g u v) := by
  have hv : ∀ {h : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ => h p.1 p.2) →
      IntervalIntegrable (fun v => ∫ u in (0 : ℝ)..(π / 2), h u v) volume 0 (π / 2) := fun {h} hh =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v u => h u v) (hh.comp continuous_swap) 0 (π / 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add (hv hf) (hv hg)]
  exact intervalIntegral.integral_congr fun v _ =>
    (intervalIntegral.integral_add
      ((hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm

private lemma dblInt_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) :
    c * (∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), f u v) =
    ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), (c * f u v) := by
  simp only [← intervalIntegral.integral_const_mul]

private lemma I_NH_lin5 (t : ℝ) (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4))
    (a0 a1 a2 a3 a4 : ℝ) (Q0 Q1 Q2 Q3 Q4 : BivZ) :
    a0 * I_NH 4 Q0 t + (a1 * I_NH 4 Q1 t + (a2 * I_NH 4 Q2 t + (a3 * I_NH 4 Q3 t + a4 * I_NH 4 Q4 t))) =
      ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2),
        (a0 * kernelNH 4 Q0 t u v + (a1 * kernelNH 4 Q1 t u v + (a2 * kernelNH 4 Q2 t u v +
          (a3 * kernelNH 4 Q3 t u v + a4 * kernelNH 4 Q4 t u v)))) := by
  have hc : ∀ (a : ℝ) (Q : BivZ), Continuous (fun p : ℝ × ℝ => a * kernelNH 4 Q t p.1 p.2) :=
    fun a Q => continuous_const.mul (continuous_kernelNH 4 Q ht)
  have h0 := hc a0 Q0; have h1 := hc a1 Q1; have h2 := hc a2 Q2; have h3 := hc a3 Q3; have h4 := hc a4 Q4
  unfold I_NH
  rw [dblInt_const_mul a0, dblInt_const_mul a1, dblInt_const_mul a2, dblInt_const_mul a3, dblInt_const_mul a4,
      dblInt_add h3 h4, dblInt_add h2 (h3.add h4), dblInt_add h1 (h2.add (h3.add h4)), dblInt_add h0 (h1.add (h2.add (h3.add h4)))]

private lemma I_NH_pow_eq (k : ℕ) (P Q : BivZ) (hk : k ≤ 4) {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4))
    (hQ : ∀ x y, evalBiv Q x y t = HFn x y t ^ (4 - k)) :
    I_NH k P t = I_NH 4 (bivMul P Q) t := by
  simp only [I_NH]; refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun u _ => ?_
  have hH := HFn_pos (sq_nonneg _) (sin_sq_le_one u) (sq_nonneg _) (sin_sq_le_one v) ht
  simp only [kernelNH, evalBiv_bivMul, hQ]
  rw [show HFn (sin u ^ 2) (sin v ^ 2) t ^ 4 = HFn (sin u ^ 2) (sin v ^ 2) t ^ k * HFn (sin u ^ 2) (sin v ^ 2) t ^ (4 - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
  field_simp [pow_ne_zero k (ne_of_gt hH), pow_ne_zero (4 - k) (ne_of_gt hH), ne_of_gt (Real.sqrt_pos.mpr hH)]

private lemma L4_op_I2D_zero {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) :
    L4_op (fun s => I2D (s / 8)) t = 0 := by
  have hdiff : ∀ k < 4, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (iteratedDeriv k (fun r => I2D (r / 8))) s := fun k hk => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (((hasDerivAt_I_NH k (M_B k) hs).div_const ((2 : ℝ) ^ k)).const_mul (4 / π ^ 2) |>.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun _ hr => iteratedDeriv_I2D_eq k (by omega) hr)).differentiableAt
  rw [L4_op_eq_t2_L4_ord hdiff]
  have hI0 := iteratedDeriv_I2D_eq 0 (by omega) ht; simp only [iteratedDeriv_zero, pow_zero, div_one] at hI0
  have hI1 := iteratedDeriv_I2D_eq 1 (by omega) ht; simp only [iteratedDeriv_one, pow_one] at hI1
  rw [hI0, hI1, iteratedDeriv_I2D_eq 2 (by omega) ht, iteratedDeriv_I2D_eq 3 (by omega) ht, iteratedDeriv_I2D_eq 4 (by omega) ht]
  have h4p : ∀ x y, evalBiv H4pB x y t = HFn x y t ^ 4 := fun x y => by simp only [H4pB, H2B, evalBiv_bivMul, evalBiv_H3B]; ring
  have h3p : ∀ x y, evalBiv H3pB x y t = HFn x y t ^ 3 := fun x y => by simp only [H3pB, H2B, evalBiv_bivMul, evalBiv_H3B]; ring
  have h2p : ∀ x y, evalBiv H2B x y t = HFn x y t ^ 2 := fun x y => by simp only [H2B, evalBiv_bivMul, evalBiv_H3B]; ring
  have h1p : ∀ x y, evalBiv H3B x y t = HFn x y t ^ 1 := fun x y => by simp only [pow_one, evalBiv_H3B]
  have h0_eq : I_NH 0 (M_B 0) t = I_NH 4 H4pB t := by
    simp only [I_NH]; refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun u _ => ?_
    have hH := HFn_pos (sq_nonneg _) (sin_sq_le_one u) (sq_nonneg _) (sin_sq_le_one v) ht
    simp only [kernelNH, h4p, pow_zero, one_mul, M_B, evalBiv_cons, evalBiv_nil, evalZ_cons, evalZ_nil, Int.cast_one, mul_zero, add_zero, mul_one]
    field_simp [pow_ne_zero 4 (ne_of_gt hH), ne_of_gt (Real.sqrt_pos.mpr hH)]
  have h_lhs : 3 * 16 * (evalZ A0Z t * I_NH 0 (M_B 0) t + evalZ A1Z t * (I_NH 1 (M_B 1) t / 2) +
      evalZ A2Z t * (I_NH 2 (M_B 2) t / 4) + evalZ A3Z t * (I_NH 3 (M_B 3) t / 8) + evalZ A4Z t * (I_NH 4 (M_B 4) t / 16)) =
      I_NH 4 lhsDivB t := by
    rw [h0_eq,
        show M_B 1 = M1B from rfl, show M_B 2 = M2B from rfl, show M_B 3 = M3B from rfl, show M_B 4 = M4B from rfl,
        I_NH_pow_eq 1 M1B H3pB (by omega) ht h3p,
        I_NH_pow_eq 2 M2B H2B (by omega) ht h2p,
        I_NH_pow_eq 3 M3B H3B (by omega) ht h1p]
    rw [show 3 * 16 * (evalZ A0Z t * I_NH 4 H4pB t + evalZ A1Z t * (I_NH 4 (bivMul M1B H3pB) t / 2) +
          evalZ A2Z t * (I_NH 4 (bivMul M2B H2B) t / 4) + evalZ A3Z t * (I_NH 4 (bivMul M3B H3B) t / 8) +
          evalZ A4Z t * (I_NH 4 M4B t / 16)) =
        (3 * (16 * evalZ A0Z t)) * I_NH 4 H4pB t +
        ((3 * (8 * evalZ A1Z t)) * I_NH 4 (bivMul M1B H3pB) t +
        ((3 * (4 * evalZ A2Z t)) * I_NH 4 (bivMul M2B H2B) t +
        ((3 * (2 * evalZ A3Z t)) * I_NH 4 (bivMul M3B H3B) t + (3 * evalZ A4Z t) * I_NH 4 M4B t))) by ring,
        I_NH_lin5 t ht]
    unfold I_NH; refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun u _ => ?_
    unfold kernelNH lhsDivB
    rw [evalBiv_bivScale, evalBiv_bivAdd, evalBiv_bivAdd, evalBiv_bivAdd, evalBiv_bivAdd,
        evalBiv_bivMulPoly, evalBiv_bivMulPoly, evalBiv_bivMulPoly, evalBiv_bivMulPoly, evalBiv_bivMulPoly,
        evalZ_scaleZ, evalZ_scaleZ, evalZ_scaleZ, evalZ_scaleZ]
    push_cast; ring
  have h_eq_r : I_NH 4 lhsDivB t = I_NH 4 rhsDivB t := by
    unfold I_NH; refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun u _ => ?_
    unfold kernelNH; rw [evalBiv_eq_of_bivEqB cert_div_biv]
  have h_rhs0 : I_NH 4 rhsDivB t = 0 := by
    have hsplit : I_NH 4 rhsDivB t = 8 * (I_NH 4 (bivDxB P1B) t + I_NH 4 (bivDyB P2B) t) := by
      unfold I_NH
      rw [dblInt_add (continuous_kernelNH 4 (bivDxB P1B) ht) (continuous_kernelNH 4 (bivDyB P2B) ht), dblInt_const_mul 8]
      refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun u _ => ?_
      unfold kernelNH rhsDivB; rw [evalBiv_bivScale, evalBiv_bivAdd]; push_cast; ring
    have hDx0 : I_NH 4 (bivDxB P1B) t = 0 := by
      simp only [I_NH]; simp [show ∀ v, (∫ u in (0 : ℝ)..(π / 2), kernelNH 4 (bivDxB P1B) t u v) = 0 from fun v => int_bivDiv_zero true P1B v ht]
    have hDy0 : I_NH 4 (bivDyB P2B) t = 0 := by
      have hpi : (0 : ℝ) ≤ π / 2 := by positivity
      let μ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
      have hint : Integrable (Function.uncurry fun v u => kernelNH 4 (bivDyB P2B) t u v) (μ.prod μ) := by
        have hcomp : IntegrableOn (fun p : ℝ × ℝ => kernelNH 4 (bivDyB P2B) t p.2 p.1)
            (Set.Icc 0 (π / 2) ×ˢ Set.Icc 0 (π / 2)) (volume.prod volume) :=
          ((continuous_kernelNH 4 (bivDyB P2B) ht).comp continuous_swap).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        rw [Integrable, Measure.prod_restrict]
        exact hcomp.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [show I_NH 4 (bivDyB P2B) t = ∫ v, ∫ u, kernelNH 4 (bivDyB P2B) t u v ∂μ ∂μ by
            simp [I_NH, μ, intervalIntegral.integral_of_le hpi],
          MeasureTheory.integral_integral_swap hint]
      simp [show ∀ u, (∫ v, kernelNH 4 (bivDyB P2B) t u v ∂μ) = 0 from fun u => by
        rw [← intervalIntegral.integral_of_le hpi]; exact int_bivDiv_zero false P2B u ht]
    rw [hsplit, hDx0, hDy0]; ring
  have hord0 : evalZ A0Z t * I_NH 0 (M_B 0) t + evalZ A1Z t * (I_NH 1 (M_B 1) t / 2) +
      evalZ A2Z t * (I_NH 2 (M_B 2) t / 4) + evalZ A3Z t * (I_NH 3 (M_B 3) t / 8) + evalZ A4Z t * (I_NH 4 (M_B 4) t / 16) = 0 := by
    linarith [h_lhs, h_eq_r, h_rhs0]
  linear_combination t ^ 2 * (4 / π ^ 2) * hord0

/-! ## 6. 実解析性・初期条件・一意性・`t = 1/6` の評価 -/

private lemma cpow_neg_half_ofReal {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ (-(1/2 : ℂ))) = ((1 / √x : ℝ) : ℂ) := by
  have h := Complex.ofReal_cpow (le_of_lt hx) (-(1/2 : ℝ))
  have hc : ((-(1/2 : ℝ) : ℝ) : ℂ) = -(1/2 : ℂ) := by push_cast; rfl
  rw [hc] at h; rw [← h]; congr 1
  rw [Real.rpow_neg (le_of_lt hx), Real.sqrt_eq_rpow, ← one_div]
private lemma norm_cpow_neg_three_halves {w : ℂ} (hw : 0 < w.re) : ‖w ^ (-(3/2 : ℂ))‖ ≤ w.re ^ (-(3/2 : ℝ)) := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have h1 : ‖w ^ (-(3/2 : ℂ))‖ = ‖w‖ ^ (-(3/2 : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.mpr hw0)]
    congr 1; simp [Complex.mul_re, Complex.log_re]
  rw [h1]; exact Real.rpow_le_rpow_of_nonpos hw (Complex.re_le_norm w) (by norm_num)

private lemma analyticOnNhd_K_ell : AnalyticOnNhd ℝ K_ell (Set.Iio 1) := by
  let KC : ℂ → ℂ := fun z => ∫ θ in (0 : ℝ)..(π / 2), (1 - z * (sin θ : ℂ) ^ 2) ^ (-(1/2 : ℂ))
  let U : Set ℂ := {z : ℂ | z.re < 1}
  have hdiff : DifferentiableOn ℂ KC U := fun z hz => by
    have hz1 : z.re < 1 := hz; set δ := min (1 : ℝ) (1 - z.re) / 4; set ε := min (1 : ℝ) (1 - z.re) / 2
    have hmin : 0 < min (1 : ℝ) (1 - z.re) := lt_min one_pos (by linarith)
    have hδ : 0 < δ := div_pos hmin (by norm_num); have hε : 0 < ε := div_pos hmin (by norm_num)
    have hpi : (0 : ℝ) ≤ π / 2 := by positivity
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
    let F : ℂ → ℝ → ℂ := fun w θ => (1 - w * (sin θ : ℂ) ^ 2) ^ (-(1/2 : ℂ))
    let F' : ℂ → ℝ → ℂ := fun w θ => (1/2 : ℂ) * (sin θ : ℂ) ^ 2 * (1 - w * (sin θ : ℂ) ^ 2) ^ (-(3/2 : ℂ))
    have hre : ∀ θ w, w ∈ Metric.ball z δ → ε ≤ (1 - w * (sin θ : ℂ) ^ 2).re := fun θ w hw => by
      have hwre : |w.re - z.re| < δ := by
        have h1 : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm (w - z)
        rw [Complex.sub_re] at h1; rw [← dist_eq_norm] at h1; exact lt_of_le_of_lt h1 (Metric.mem_ball.mp hw)
      have hre_eq : (1 - w * (sin θ : ℂ) ^ 2).re = 1 - w.re * sin θ ^ 2 := by
        rw [show (sin θ : ℂ) ^ 2 = ((sin θ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre_eq]
      have hmul : (w.re - z.re) * sin θ ^ 2 ≤ δ := (mul_le_mul_of_nonneg_right (le_of_lt (abs_lt.mp hwre).2) (sq_nonneg _)).trans
        (by nlinarith [sin_sq_le_one θ, hδ])
      linarith [one_sub_m_sin_sq_lb (m := z.re) θ, show ε = min (1 : ℝ) (1 - z.re) / 2 from rfl, show δ = min (1 : ℝ) (1 - z.re) / 4 from rfl]
    have hslit : ∀ θ w, w ∈ Metric.ball z δ → 1 - w * (sin θ : ℂ) ^ 2 ∈ Complex.slitPlane :=
      fun θ w hw => Or.inl (lt_of_lt_of_le hε (hre θ w hw))
    have hcF : ∀ w ∈ Metric.ball z δ, Continuous (F w) := fun w hw =>
      Continuous.cpow (by fun_prop) continuous_const (fun θ => hslit θ w hw)
    have hcF' : Continuous (F' z) := (by fun_prop : Continuous _).mul
      (Continuous.cpow (by fun_prop) continuous_const (fun θ => hslit θ z (Metric.mem_ball_self hδ)))
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds z hδ)
      (eventually_of_mem (Metric.ball_mem_nhds z hδ) fun w hw => (hcF w hw).aestronglyMeasurable)
      (hcF z (Metric.mem_ball_self hδ)).integrableOn_Ioc hcF'.aestronglyMeasurable
      (Eventually.of_forall fun θ w hw => by
        have hr := hre θ w hw
        have hsin : ‖(sin θ : ℂ) ^ 2‖ ≤ 1 := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact sin_sq_le_one θ
        simp only [F', norm_mul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
        calc (1/2 : ℝ) * ‖(sin θ : ℂ) ^ 2‖ * ‖(1 - w * (sin θ : ℂ) ^ 2) ^ (-(3/2 : ℂ))‖
            ≤ (1/2) * 1 * ε ^ (-(3/2 : ℝ)) := by gcongr; exact (norm_cpow_neg_three_halves (lt_of_lt_of_le hε hr)).trans (Real.rpow_le_rpow_of_nonpos hε hr (by norm_num))
          _ = (1/2) * ε ^ (-(3/2 : ℝ)) := by ring)
      (integrableOn_const (μ := volume) (C := (1/2) * ε ^ (-(3/2 : ℝ))) (hs := measure_Ioc_lt_top.ne))
      (Eventually.of_forall fun θ w hw => by
        have hlin : HasDerivAt (fun r : ℂ => 1 - r * (sin θ : ℂ) ^ 2) (-(sin θ : ℂ) ^ 2) w :=
          ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).mul_const ((sin θ : ℂ) ^ 2))).congr_deriv (by ring)
        refine (hlin.cpow_const (hslit θ w hw)).congr_deriv ?_
        simp only [F', show (-(1/2 : ℂ)) - 1 = -(3/2 : ℂ) by norm_num]; ring)).2
    rw [show KC = fun w => ∫ θ, F w θ ∂μ by ext w; simp [KC, F, μ, intervalIntegral.integral_of_le hpi]]
    exact hres.differentiableAt.differentiableWithinAt
  have hana := hdiff.analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const)
  intro m hm
  have hKc : AnalyticAt ℝ (fun s : ℝ => (KC (s : ℂ)).re) m :=
    ((Complex.reCLM.analyticAt (KC (m : ℂ))).comp ((hana (m : ℂ) (by simpa [U] using hm)).restrictScalars)).comp (Complex.ofRealCLM.analyticAt m)
  refine hKc.congr (eventually_of_mem (Iio_mem_nhds hm) fun s hs => ?_)
  have hEq : KC (s : ℂ) = ((K_ell s : ℝ) : ℂ) := by
    simp only [KC, K_ell, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show (1 - (s : ℂ) * (sin θ : ℂ) ^ 2) = ((1 - s * sin θ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        cpow_neg_half_ofReal (one_sub_m_sin_sq_pos hs θ)]
  simp [hEq]

private lemma analyticOnNhd_I2D : AnalyticOnNhd ℝ (fun t => I2D (t / 8)) (Set.Ioo (-1/10 : ℝ) (1/4)) := by
  let HC : ℂ → ℝ → ℝ → ℂ := fun z u v => (1 - 4 * z * (sin v ^ 2 : ℝ)) ^ 2 + 2 * z * (sin u ^ 2 : ℝ)
  let I2DC : ℂ → ℂ := fun z => ((4 / π ^ 2 : ℝ) : ℂ) *
    ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), (HC z u v) ^ (-(1/2 : ℂ))
  intro t ht
  set ε := min (4/5 : ℝ) (((1 - 4 * t) / 2) ^ 2) / 2
  have hε : 0 < ε := div_pos (lt_min (by norm_num) (sq_pos_of_pos (by linarith [ht.2]))) (by norm_num)
  set δ := min (min (t + 1/10) (1/4 - t) / 2) (√ε / 4)
  have hδ : 0 < δ := lt_min (div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) (by norm_num)) (div_pos (Real.sqrt_pos.mpr hε) (by norm_num))
  have hδ1 : δ ≤ (t + 1/10) / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hδ2 : δ ≤ (1/4 - t) / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hre : ∀ z ∈ Metric.ball (t : ℂ) δ, ∀ u v : ℝ, ε ≤ (HC z u v).re := fun z hz u v => by
    have hzt := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at hzt
    have hre_d : |z.re - t| < δ := by
      have h1 : |(z - (t : ℂ)).re| ≤ ‖z - (t : ℂ)‖ := Complex.abs_re_le_norm (z - (t : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at h1; exact lt_of_le_of_lt h1 hzt
    have him_d : |z.im| < δ := by
      have h1 : |(z - (t : ℂ)).im| ≤ ‖z - (t : ℂ)‖ := Complex.abs_im_le_norm (z - (t : ℂ))
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1; exact lt_of_le_of_lt h1 hzt
    have hre_l := abs_lt.mp hre_d; have him_l := abs_lt.mp him_d
    have hzI : z.re ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith, by linarith⟩
    have : (HC z u v).re = HFn (sin u ^ 2) (sin v ^ 2) z.re - 16 * z.im ^ 2 * (sin v ^ 2) ^ 2 := by
      simp only [HC, HFn, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [this]
    have hlb2 : 2 * ε ≤ HFn (sin u ^ 2) (sin v ^ 2) z.re := by
      have h14 : (1 - 4 * t) / 2 ≤ 1 - 4 * z.re := by linarith
      rw [show 2 * ε = min (4/5 : ℝ) (((1 - 4 * t) / 2) ^ 2) by dsimp only [ε]; ring]
      exact (min_le_min_left _ (by nlinarith [ht.2, h14] : ((1 - 4 * t) / 2) ^ 2 ≤ (1 - 4 * z.re) ^ 2)).trans
        (HFn_lb (sq_nonneg _) (sin_sq_le_one u) (sq_nonneg _) (sin_sq_le_one v) hzI)
    have hsy : (sin v ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sin v), sin_sq_le_one v]
    have hδ3 : δ ≤ √ε / 4 := min_le_right _ _
    have hzsq : z.im ^ 2 ≤ ε / 16 := by
      have := sq_le_sq' (by linarith [Real.sqrt_pos.mpr hε] : -(√ε / 4) ≤ z.im) (by linarith : z.im ≤ √ε / 4)
      nlinarith [Real.sq_sqrt (le_of_lt hε)]
    nlinarith [sq_nonneg z.im]
  have hdiff : DifferentiableOn ℂ I2DC (Metric.ball (t : ℂ) δ) := fun z hz => by
    set r := δ - dist z (t : ℂ); have hr : 0 < r := sub_pos.mpr (Metric.mem_ball.mp hz)
    have hsub : Metric.ball z r ⊆ Metric.ball (t : ℂ) δ := fun w hw => by
      rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w z (t : ℂ)]
    let F : ℂ → ℝ → ℝ → ℂ := fun w u v => (HC w u v) ^ (-(1/2 : ℂ))
    let gF : ℂ → ℝ → ℝ → ℂ := fun w u v =>
      -(1/2 : ℂ) * (-8 * (sin v ^ 2 : ℝ) * (1 - 4 * w * (sin v ^ 2 : ℝ)) + 2 * (sin u ^ 2 : ℝ))
    let F' : ℂ → ℝ → ℝ → ℂ := fun w u v => gF w u v * (HC w u v) ^ (-(3/2 : ℂ))
    set C := (1/2 : ℝ) * (8 * (1 + 4 * (|t| + δ)) + 2) * ε ^ (-(3/2 : ℝ))
    have hcH : ∀ w : ℂ, Continuous (fun p : ℝ × ℝ => HC w p.1 p.2) := fun w => by unfold HC; fun_prop
    have hcF : ∀ w ∈ Metric.ball z r, Continuous (fun p : ℝ × ℝ => F w p.1 p.2) := fun w hw =>
      (hcH w).cpow continuous_const (fun p => Or.inl (lt_of_lt_of_le hε (hre w (hsub hw) p.1 p.2)))
    have hcgF : ∀ w : ℂ, Continuous (fun p : ℝ × ℝ => gF w p.1 p.2) := fun w => by unfold gF; fun_prop
    have hcF' : ∀ w ∈ Metric.ball z r, Continuous (fun p : ℝ × ℝ => F' w p.1 p.2) := fun w hw =>
      (hcgF w).mul ((hcH w).cpow continuous_const (fun p => Or.inl (lt_of_lt_of_le hε (hre w (hsub hw) p.1 p.2))))
    have houter := hasDerivAt_double_integral_complex hr hcF hcF'
      (fun w hw u v => by
        have hrw := hre w (hsub hw) u v
        have hwn : ‖w‖ ≤ |t| + δ := by
          have hwd := Metric.mem_ball.mp (hsub hw); rw [dist_eq_norm] at hwd
          calc ‖w‖ = ‖(w - (t : ℂ)) + (t : ℂ)‖ := by ring_nf
            _ ≤ ‖w - (t : ℂ)‖ + |t| := by simpa [Complex.norm_real] using norm_add_le (w - (t : ℂ)) (t : ℂ)
            _ ≤ |t| + δ := by linarith
        set su : ℂ := ((sin u ^ 2 : ℝ) : ℂ); set sv : ℂ := ((sin v ^ 2 : ℝ) : ℂ)
        have hsx : ‖su‖ ≤ 1 := by simp only [su, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (sin u))]; exact sin_sq_le_one u
        have hsy : ‖sv‖ ≤ 1 := by simp only [sv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (sin v))]; exact sin_sq_le_one v
        have h1w : ‖1 - 4 * w * sv‖ ≤ 1 + 4 * (|t| + δ) := by
          have h0 := norm_sub_le (1 : ℂ) (4 * w * sv)
          simp only [norm_one, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at h0
          nlinarith [norm_nonneg w, norm_nonneg sv, abs_nonneg t]
        have hHp : ‖-8 * sv * (1 - 4 * w * sv) + 2 * su‖ ≤ 8 * (1 + 4 * (|t| + δ)) + 2 := by
          have h0 := norm_add_le (-8 * sv * (1 - 4 * w * sv)) (2 * su)
          simp only [norm_mul, norm_neg, show ‖(8 : ℂ)‖ = 8 by norm_num, show ‖(2 : ℂ)‖ = 2 by norm_num] at h0
          nlinarith [norm_nonneg sv, norm_nonneg su, norm_nonneg (1 - 4 * w * sv)]
        have hpow := (norm_cpow_neg_three_halves (lt_of_lt_of_le hε hrw)).trans (Real.rpow_le_rpow_of_nonpos hε hrw (by norm_num))
        simp only [F', gF, norm_mul, show ‖-(1/2 : ℂ)‖ = 1/2 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hHp (by norm_num)) hpow (norm_nonneg _) (by positivity))
      (fun w hw u v => by
        have hlin : HasDerivAt (fun q : ℂ => HC q u v) (-8 * (sin v ^ 2 : ℝ) * (1 - 4 * w * (sin v ^ 2 : ℝ)) + 2 * (sin u ^ 2 : ℝ)) w := by
          unfold HC
          exact ((((hasDerivAt_const w (1 : ℂ)).sub (((hasDerivAt_id w).const_mul 4).mul_const ((sin v ^ 2 : ℝ) : ℂ))).pow 2).add
            (((hasDerivAt_id w).const_mul 2).mul_const ((sin u ^ 2 : ℝ) : ℂ))).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
        refine (hlin.cpow_const (Or.inl (lt_of_lt_of_le hε (hre w (hsub hw) u v)))).congr_deriv ?_
        simp only [F', gF, show (-(1/2 : ℂ)) - 1 = -(3/2 : ℂ) by norm_num]; ring)
    exact (houter.const_mul ((4 / π ^ 2 : ℝ) : ℂ)).differentiableAt.differentiableWithinAt
  have hreal : AnalyticAt ℝ (fun s : ℝ => (I2DC (s : ℂ)).re) t :=
    ((Complex.reCLM.analyticAt (I2DC (t : ℂ))).comp (((hdiff.analyticOnNhd Metric.isOpen_ball) (t : ℂ) (Metric.mem_ball_self hδ)).restrictScalars)).comp (Complex.ofRealCLM.analyticAt t)
  refine hreal.congr (eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs => ?_)
  have hst := abs_lt.mp (by simpa [Real.dist_eq] using hs : |s - t| < δ)
  have hsI : s ∈ Set.Ioo (-1/10 : ℝ) (1/4) := ⟨by linarith, by linarith⟩
  have hEq : I2DC (s : ℂ) = ((I2D (s / 8) : ℝ) : ℂ) := by
    simp only [I2DC, I2D, Complex.ofReal_mul]; congr 1; rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun v _ => ?_; rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show HC (s : ℂ) u v = ((HFn (sin u ^ 2) (sin v ^ 2) s : ℝ) : ℂ) by simp [HC, HFn],
        cpow_neg_half_ofReal (HFn_pos (sq_nonneg _) (sin_sq_le_one u) (sq_nonneg _) (sin_sq_le_one v) hsI)]
    congr 3; unfold HFn; ring
  simp [hEq]

private lemma analyticAt_sqrt_pos {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) (hp : 0 < f t) :
    AnalyticAt ℝ (fun s => √(f s)) t := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => w ^ (1/2 : ℂ)) Complex.slitPlane :=
    fun w hw => (hasDerivAt_id w |>.cpow_const hw).differentiableAt.differentiableWithinAt
  have ha := hd.analyticOnNhd Complex.isOpen_slitPlane
  have hsr : AnalyticAt ℝ (fun x : ℝ => (((x : ℂ) ^ (1/2 : ℂ)).re)) (f t) :=
    (Complex.reCLM.analyticAt _).comp (((ha (f t : ℂ) (Or.inl hp)).restrictScalars).comp (Complex.ofRealCLM.analyticAt (f t)))
  have hsq : AnalyticAt ℝ Real.sqrt (f t) := hsr.congr (eventually_of_mem (Ioi_mem_nhds hp) fun x hx => by
    have h := Complex.ofReal_cpow (le_of_lt hx) (1/2 : ℝ)
    rw [show (((1/2 : ℝ) : ℝ) : ℂ) = (1/2 : ℂ) by push_cast; rfl] at h
    dsimp only; rw [← h, Complex.ofReal_re, Real.sqrt_eq_rpow])
  exact hsq.comp hf

private lemma analyticOnNhd_R : AnalyticOnNhd ℝ R (Set.Ioo (-1/10 : ℝ) (1/4)) := fun t ht => by
  have hW2 : AnalyticAt ℝ W2 t := by unfold W2; fun_prop
  have hw : AnalyticAt ℝ wFn t := analyticAt_sqrt_pos hW2 (W2_pos ht)
  have h2t : AnalyticAt ℝ (fun s => 2 * s) t := analyticAt_const.mul analyticAt_id
  have h4t : AnalyticAt ℝ (fun s => 4 * s) t := analyticAt_const.mul analyticAt_id
  have hX : AnalyticAt ℝ XFn t := ((analyticAt_const.sub h2t).add hw).div analyticAt_const (by norm_num)
  have hpref : AnalyticAt ℝ pref t :=
    analyticAt_const.div (analyticAt_sqrt_pos hX (XFn_pos ht)) (ne_of_gt (Real.sqrt_pos.mpr (XFn_pos ht)))
  have hdenU : AnalyticAt ℝ denURed t :=
    (((analyticAt_const.sub h2t).add (analyticAt_const.mul (analyticAt_id.pow 2))).mul hw).add
      (((analyticAt_const.sub h4t).add (analyticAt_const.mul (analyticAt_id.pow 2))).add (analyticAt_const.mul (analyticAt_id.pow 3)))
  have hU : AnalyticAt ℝ UFn t := ((analyticAt_const.mul (analyticAt_const.sub h4t)).mul
    ((analyticAt_const.sub h2t).pow 2)).div hdenU (ne_of_gt (denURed_pos ht))
  have hE : AnalyticAt ℝ EFn t := (analyticAt_const.mul (((analyticAt_const.sub h4t).add (analyticAt_const.mul (analyticAt_id.pow 2))).add
    ((analyticAt_const.add h2t).mul hw))).div (hdenU.mul hX)
    (mul_ne_zero (ne_of_gt (denURed_pos ht)) (ne_of_gt (XFn_pos ht)))
  have hm1 : AnalyticAt ℝ m_plus t := ((analyticAt_const.sub (analyticAt_sqrt_pos hU (UFn_pos ht))).add (analyticAt_id.mul (analyticAt_sqrt_pos hE (EFn_pos ht)))).div analyticAt_const (by norm_num)
  have hm2 : AnalyticAt ℝ m_minus t := ((analyticAt_const.sub (analyticAt_sqrt_pos hU (UFn_pos ht))).sub (analyticAt_id.mul (analyticAt_sqrt_pos hE (EFn_pos ht)))).div analyticAt_const (by norm_num)
  exact ((analyticAt_const.mul hpref).mul ((analyticOnNhd_K_ell (m_plus t) (m_plus_lt_one ht)).comp hm1)).mul
    ((analyticOnNhd_K_ell (m_minus t) (m_minus_lt_one ht)).comp hm2)

private lemma analyticAt_evalZ (p : PolyZ) (t : ℝ) : AnalyticAt ℝ (evalZ p) t := by
  induction p with | nil => exact analyticAt_const | cons _ _ ih => exact analyticAt_const.add (analyticAt_id.mul ih)
private lemma analyticOnNhd_theta {f : ℝ → ℝ} {s : Set ℝ} (hf : AnalyticOnNhd ℝ f s) : AnalyticOnNhd ℝ (theta f) s :=
  fun t ht => analyticAt_id.mul (hf t ht).deriv
private lemma analyticOnNhd_L4 {f : ℝ → ℝ} {s : Set ℝ} (hf : AnalyticOnNhd ℝ f s) : AnalyticOnNhd ℝ (L4_op f) s := by
  have h1 := analyticOnNhd_theta hf; have h2 := analyticOnNhd_theta h1
  have h3 := analyticOnNhd_theta h2; have h4 := analyticOnNhd_theta h3
  intro t ht
  exact (((((analyticAt_evalZ Q0Z t).mul (hf t ht)).add ((analyticAt_evalZ Q1Z t).mul (h1 t ht))).add
    ((analyticAt_evalZ Q2Z t).mul (h2 t ht))).add ((analyticAt_evalZ Q3Z t).mul (h3 t ht))).add
    ((analyticAt_evalZ Q4Z t).mul (h4 t ht))
private lemma L4_op_R_zero_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1/10 : ℝ) (1/4)) : L4_op R t = 0 :=
  (analyticOnNhd_L4 analyticOnNhd_R).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
    (by norm_num : (1/8 : ℝ) ∈ Set.Ioo (-1/10 : ℝ) (1/4))
    (eventually_of_mem (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1/8) (by norm_num : (1/8 : ℝ) < 1/4)) fun _ hs => L4_op_R_zero_pos hs) ht

private lemma int_sin_sq_pi_div_two : (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ 2) = π / 4 := by
  rw [integral_sin_sq]; simp [sin_pi_div_two, cos_pi_div_two]; ring
private lemma I2D_zero : I2D 0 = 1 := by simp [I2D]; field_simp [ne_of_gt pi_pos]; ring
private lemma R_zero : R 0 = 1 := by
  have h2 : √(2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp [R, pref, XFn, wFn, W2, m_plus, m_minus, UFn, denURed, K_ell]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, div_self h2]; simp; field_simp [ne_of_gt pi_pos]; ring
private lemma deriv_I2D_zero : deriv (fun t => I2D (t / 8)) 0 = 3 / 2 := by
  rw [show (fun t => I2D (t / 8)) = fun t => (4 / π ^ 2) * I_NH 0 (M_B 0) t by ext; exact I_NH_zero_eq_I2D _,
      ((hasDerivAt_I_NH 0 (M_B 0) (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1/10 : ℝ) (1/4))).const_mul (4 / π ^ 2)).deriv]
  have hI : I_NH 1 (bivStepT 0 (M_B 0)) 0 =
      ∫ v in (0 : ℝ)..(π / 2), ∫ u in (0 : ℝ)..(π / 2), (8 * sin v ^ 2 - 2 * sin u ^ 2) := by
    simp only [I_NH, kernelNH, evalBiv_eq_of_bivEqB cert_M1, M1B, HFn, evalBiv_cons, evalBiv_nil,
      evalZ_cons, evalZ_nil, pow_zero, pow_one, mul_zero, add_zero, zero_mul, one_mul, mul_one]; push_cast
    exact intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun u _ => by ring
  rw [hI]
  have hi : ∀ v, (∫ u in (0 : ℝ)..(π / 2), (8 * sin v ^ 2 - 2 * sin u ^ 2)) = 4 * π * sin v ^ 2 - π / 2 := fun v => by
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun u => 2 * sin u ^ 2) by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const,
        show (∫ u in (0 : ℝ)..(π / 2), 2 * sin u ^ 2) = 2 * ∫ u in (0 : ℝ)..(π / 2), sin u ^ 2 from intervalIntegral.integral_const_mul 2 _,
        int_sin_sq_pi_div_two]; simp; ring
  simp_rw [hi]
  rw [intervalIntegral.integral_sub ((show Continuous (fun v => 4 * π * sin v ^ 2) by fun_prop).intervalIntegrable _ _) intervalIntegrable_const,
      show (∫ v in (0 : ℝ)..(π / 2), 4 * π * sin v ^ 2) = 4 * π * ∫ v in (0 : ℝ)..(π / 2), sin v ^ 2 from intervalIntegral.integral_const_mul (4 * π) _,
      int_sin_sq_pi_div_two, intervalIntegral.integral_const]
  simp; field_simp [ne_of_gt pi_pos]; ring
private lemma deriv_R_zero : deriv R 0 = 3 / 2 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1/10 : ℝ) (1/4) := by norm_num
  have hW_d : HasDerivAt W2 (-4) 0 := by simpa [W2pZ, evalZ_cons, evalZ_nil] using hasDerivAt_W2 0
  have hw_d : HasDerivAt wFn (-2) 0 := (hW_d.sqrt (by norm_num [W2])).congr_deriv (by norm_num [W2])
  have hX_d : HasDerivAt XFn (-2) 0 :=
    (((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 2)).add hw_d).div_const 2 |>.congr_deriv (by norm_num)
  have hpref_d : HasDerivAt pref 1 0 :=
    (((hX_d.sqrt (by norm_num [XFn, wFn, W2])).inv (by norm_num [XFn, wFn, W2])).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp [pref])).congr_deriv (by norm_num [XFn, wFn, W2])
  have hdenU_d : HasDerivAt denURed (-8) 0 :=
    ((((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 2)).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4)).mul hw_d).add
      ((((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 4)).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 8)).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 8))
    |>.congr_deriv (by norm_num [wFn, W2])
  have hU_d : HasDerivAt UFn (-4) 0 :=
    ((((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 4)).const_mul 2).mul
      (((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 2)).pow 2)).div hdenU_d (by norm_num [denURed, wFn, W2])
    |>.congr_deriv (by norm_num [denURed, wFn, W2])
  have hsU_d : HasDerivAt (fun s => √(UFn s)) (-2) 0 :=
    (hU_d.sqrt (by norm_num [UFn, denURed, wFn, W2])).congr_deriv (by norm_num [UFn, denURed, wFn, W2])
  have hE_d : DifferentiableAt ℝ EFn 0 := by
    unfold EFn; refine DifferentiableAt.div ?_ (hdenU_d.differentiableAt.mul hX_d.differentiableAt)
      (mul_ne_zero (ne_of_gt (denURed_pos h0)) (ne_of_gt (XFn_pos h0)))
    have := hw_d.differentiableAt; fun_prop
  have hsE_d : HasDerivAt (fun s => s * √(EFn s)) 2 0 :=
    ((hasDerivAt_id 0).mul (hE_d.hasDerivAt.sqrt (by norm_num [EFn, denURed, XFn, wFn, W2]))).congr_deriv
      (by simp only [one_mul, zero_mul, add_zero]; norm_num [EFn, denURed, XFn, wFn, W2])
  have hm1_d := (((hasDerivAt_const 0 (1 : ℝ)).sub hsU_d).add hsE_d).div_const 2 |>.congr_deriv (by norm_num : _ = (2 : ℝ))
  have hm2_d := (((hasDerivAt_const 0 (1 : ℝ)).sub hsU_d).sub hsE_d).div_const 2 |>.congr_deriv (by norm_num : _ = (0 : ℝ))
  have hK0_d : HasDerivAt K_ell (π / 8) 0 :=
    (hasDerivAt_K_ell_raw (by norm_num : (0 : ℝ) < 1)).congr_deriv (by simp [intervalIntegral.integral_div]; ring)
  have hK1_d : HasDerivAt (K_ell ∘ m_plus) (π / 4) 0 := ((show HasDerivAt K_ell (π / 8) (m_plus 0) by rwa [show m_plus 0 = 0 by norm_num [m_plus, UFn, denURed, wFn, W2]]).comp 0 hm1_d).congr_deriv (by ring)
  have hK2_d : HasDerivAt (K_ell ∘ m_minus) 0 0 := ((show HasDerivAt K_ell (π / 8) (m_minus 0) by rwa [show m_minus 0 = 0 by norm_num [m_minus, UFn, denURed, wFn, W2]]).comp 0 hm2_d).congr_deriv (by ring)
  rw [show R = ((fun s => (4 / π ^ 2) * pref s) * (K_ell ∘ m_plus * K_ell ∘ m_minus)) by ext s; simp [R]; ring,
      ((hpref_d.const_mul (4 / π ^ 2)).mul (hK1_d.mul hK2_d)).deriv]
  simp only [pref, XFn, wFn, W2, m_plus, m_minus, UFn, denURed, K_ell, Function.comp_apply, Pi.mul_apply]; norm_num [intervalIntegral.integral_const]
  field_simp [ne_of_gt pi_pos]; ring

private lemma iteratedDeriv_pow_mul_zero (r n : ℕ) {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    iteratedDeriv n (fun t => t ^ r * g t) 0 = (n.descFactorial r : ℝ) * iteratedDeriv (n - r) g 0 := by
  rw [show (fun t : ℝ => t ^ r * g t) = ((fun t : ℝ => t ^ r) * g) from rfl,
      iteratedDeriv_mul (show ContDiffAt ℝ n (fun t : ℝ => t ^ r) 0 from contDiffAt_id.pow r) (hg.contDiffAt.of_le le_top)]
  simp only [iteratedDeriv_pow]
  by_cases h : r ≤ n
  · rw [Finset.sum_eq_single r]
    · simp [Nat.descFactorial_self]
      have hd : (n.choose r * r.factorial : ℕ) = n.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      exact Or.inl (by exact_mod_cast hd)
    · intro k _ hkr
      by_cases hle : k ≤ r
      · simp [zero_pow (by omega : r - k ≠ 0)]
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : r < k)]
    · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun k hk => by
      have : k < r := by have := Finset.mem_range.mp hk; omega
      simp [zero_pow (by omega : r - k ≠ 0)]
private lemma iteratedDeriv_theta_pow_zero (d n : ℕ) {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    iteratedDeriv n (theta^[d] g) 0 = (n : ℝ) ^ d * iteratedDeriv n g 0 := by
  induction d generalizing g with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih (show AnalyticAt ℝ (theta g) 0 from analyticAt_id.mul hg.deriv)]
    have ht1 : iteratedDeriv n (theta g) 0 = (n : ℝ) * iteratedDeriv n g 0 := by
      unfold theta; rw [show (fun t : ℝ => t * deriv g t) = fun t => t ^ 1 * deriv g t by ext; simp,
        iteratedDeriv_pow_mul_zero 1 n hg.deriv]
      cases n with
      | zero => simp
      | succ n' => simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel, ← iteratedDeriv_succ']; push_cast; ring
    rw [ht1]; ring
private lemma iteratedDeriv_poly_mul_zero (p : PolyZ) (n : ℕ) {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hvan : ∀ k < n, iteratedDeriv k g 0 = 0) :
    iteratedDeriv n (fun t => evalZ p t * g t) 0 = (p.headD 0 : ℝ) * iteratedDeriv n g 0 := by
  induction p generalizing n with
  | nil => simp
  | cons c cs ih =>
    have h1 : ContDiffAt ℝ n (fun t => (c : ℝ) * g t) 0 := (analyticAt_const.mul hg).contDiffAt.of_le le_top
    have h2 : ContDiffAt ℝ n (fun t => t ^ 1 * (evalZ cs t * g t)) 0 :=
      ((analyticAt_id.pow 1).mul ((analyticAt_evalZ cs 0).mul hg)).contDiffAt.of_le le_top
    have hcm : iteratedDeriv n (fun t => (c : ℝ) * g t) 0 = (c : ℝ) * iteratedDeriv n g 0 := by
      rw [iteratedDeriv_const_mul]; exact hg.contDiffAt.of_le le_top
    rw [show (fun t => evalZ (c :: cs) t * g t) = (fun t => (c : ℝ) * g t) + fun t => t ^ 1 * (evalZ cs t * g t) by ext; simp; ring,
        iteratedDeriv_add h1 h2, hcm,
        iteratedDeriv_pow_mul_zero 1 n (g := fun t => evalZ cs t * g t) ((analyticAt_evalZ cs 0).mul hg)]
    cases n with
    | zero => simp
    | succ n' =>
      have := ih n' (fun k hk => hvan k (by omega))
      simp only [Nat.add_sub_cancel]
      rw [this, hvan n' (by omega)]; simp only [mul_zero, add_zero, List.headD_cons]

/-- 主要定理1: `Ioo (-1/10) (1/4)` 上で `I2D (t / 8) = R t`。 -/
theorem I2D_eq_R_Ioo : ∀ t ∈ Set.Ioo (-1/10 : ℝ) (1/4), I2D (t / 8) = R t := by
  let D : ℝ → ℝ := fun t => I2D (t / 8) - R t
  have hD_ana : AnalyticOnNhd ℝ D (Set.Ioo (-1/10 : ℝ) (1/4)) := analyticOnNhd_I2D.sub analyticOnNhd_R
  have hD_ode : ∀ t ∈ Set.Ioo (-1/10 : ℝ) (1/4), L4_op D t = 0 := fun t ht => by
    have hlt : ∀ (f g : ℝ → ℝ), AnalyticAt ℝ f t → AnalyticAt ℝ g t →
        theta (fun s => f s - g s) =ᶠ[nhds t] fun s => theta f s - theta g s := fun f g hf hg => by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with s hfs hgs
      unfold theta
      rw [show deriv (fun s => f s - g s) s = deriv f s - deriv g s from (hfs.differentiableAt.hasDerivAt.sub hgs.differentiableAt.hasDerivAt).deriv]; ring
    have ht1 := hlt _ _ (analyticOnNhd_I2D t ht) (analyticOnNhd_R t ht)
    have ht2 : theta (theta D) =ᶠ[nhds t] fun s => theta (theta (fun r => I2D (r / 8))) s - theta (theta R) s := by
      filter_upwards [ht1.eventually_nhds, hlt _ _ (analyticOnNhd_theta analyticOnNhd_I2D t ht) (analyticOnNhd_theta analyticOnNhd_R t ht)] with s h1 h2
      change s * deriv (theta D) s = _; rw [Filter.EventuallyEq.deriv_eq h1]; exact h2
    have ht3 : theta (theta (theta D)) =ᶠ[nhds t] fun s => theta (theta (theta (fun r => I2D (r / 8)))) s - theta (theta (theta R)) s := by
      filter_upwards [ht2.eventually_nhds, hlt _ _ (analyticOnNhd_theta (analyticOnNhd_theta analyticOnNhd_I2D) t ht) (analyticOnNhd_theta (analyticOnNhd_theta analyticOnNhd_R) t ht)] with s h1 h2
      change s * deriv (theta (theta D)) s = _; rw [Filter.EventuallyEq.deriv_eq h1]; exact h2
    have ht4 : theta (theta (theta (theta D))) t = theta (theta (theta (theta (fun r => I2D (r / 8))))) t - theta (theta (theta (theta R))) t := by
      have h2 := hlt _ _ (analyticOnNhd_theta (analyticOnNhd_theta (analyticOnNhd_theta analyticOnNhd_I2D)) t ht)
        (analyticOnNhd_theta (analyticOnNhd_theta (analyticOnNhd_theta analyticOnNhd_R)) t ht)
      change t * deriv (theta (theta (theta D))) t = _; rw [Filter.EventuallyEq.deriv_eq ht3]; exact h2.self_of_nhds
    have hEq : L4_op D t = L4_op (fun s => I2D (s / 8)) t - L4_op R t := by
      unfold L4_op; rw [ht1.self_of_nhds, ht2.self_of_nhds, ht3.self_of_nhds, ht4]; simp [D]; ring
    rw [hEq, L4_op_I2D_zero ht, L4_op_R_zero_Ioo ht, sub_self]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1/10 : ℝ) (1/4) := by norm_num
  have hD_a0 : AnalyticAt ℝ D 0 := hD_ana 0 h0_mem
  have hvan : ∀ n : ℕ, iteratedDeriv n D 0 = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [D, I2D_zero, R_zero]
      | 1 =>
        simp only [iteratedDeriv_one]
        change deriv (fun t => I2D (t / 8) - R t) 0 = 0
        rw [show deriv (fun t => I2D (t / 8) - R t) 0 = deriv (fun t => I2D (t / 8)) 0 - deriv R 0 from
              ((analyticOnNhd_I2D 0 h0_mem).differentiableAt.hasDerivAt.sub (analyticOnNhd_R 0 h0_mem).differentiableAt.hasDerivAt).deriv,
            deriv_I2D_zero, deriv_R_zero, sub_self]
      | m + 2 =>
        set n := m + 2
        have hL0 : iteratedDeriv n (L4_op D) 0 = 0 := by
          have hEvL : L4_op D =ᶠ[nhds (0 : ℝ)] fun _ => 0 :=
            eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1/10 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1/4)) hD_ode
          rw [hEvL.iteratedDeriv_eq n, iteratedDeriv_const, if_neg (by omega)]
        have hta : ∀ d, AnalyticAt ℝ (theta^[d] D) 0 := fun d => by
          induction d with | zero => exact hD_a0 | succ d ihd => rw [Function.iterate_succ_apply']; exact analyticAt_id.mul ihd.deriv
        have hterm : ∀ (p : PolyZ) (d : ℕ), iteratedDeriv n (fun t => evalZ p t * theta^[d] D t) 0 = (p.headD 0 : ℝ) * (n : ℝ) ^ d * iteratedDeriv n D 0 :=
          fun p d => by
            rw [iteratedDeriv_poly_mul_zero p n (hta d) (fun k hk => by rw [iteratedDeriv_theta_pow_zero d k hD_a0, ih k hk, mul_zero]),
                iteratedDeriv_theta_pow_zero d n hD_a0]; ring
        have hc : ∀ (p : PolyZ) (d : ℕ), ContDiffAt ℝ n (fun t => evalZ p t * theta^[d] D t) 0 :=
          fun p d => ((analyticAt_evalZ p 0).mul (hta d)).contDiffAt.of_le le_top
        have hL_ev : iteratedDeriv n (L4_op D) 0 = ((Q0Z.headD 0 : ℝ) + (Q1Z.headD 0 : ℝ) * n + (Q2Z.headD 0 : ℝ) * n ^ 2 +
            (Q3Z.headD 0 : ℝ) * n ^ 3 + (Q4Z.headD 0 : ℝ) * n ^ 4) * iteratedDeriv n D 0 := by
          have hadd : ∀ {f g : ℝ → ℝ}, ContDiffAt ℝ n f 0 → ContDiffAt ℝ n g 0 →
              iteratedDeriv n (fun t => f t + g t) 0 = iteratedDeriv n f 0 + iteratedDeriv n g 0 := fun hf hg =>
            iteratedDeriv_add hf hg
          have hc' : ∀ {f g : ℝ → ℝ}, ContDiffAt ℝ n f 0 → ContDiffAt ℝ n g 0 →
              ContDiffAt ℝ n (fun t => f t + g t) 0 := fun hf hg => hf.add hg
          rw [show L4_op D = fun t => ((((evalZ Q0Z t * theta^[0] D t + evalZ Q1Z t * theta^[1] D t) +
                evalZ Q2Z t * theta^[2] D t) + evalZ Q3Z t * theta^[3] D t) + evalZ Q4Z t * theta^[4] D t) by
                ext t; simp [L4_op, theta],
              hadd (hc' (hc' (hc' (hc Q0Z 0) (hc Q1Z 1)) (hc Q2Z 2)) (hc Q3Z 3)) (hc Q4Z 4),
              hadd (hc' (hc' (hc Q0Z 0) (hc Q1Z 1)) (hc Q2Z 2)) (hc Q3Z 3),
              hadd (hc' (hc Q0Z 0) (hc Q1Z 1)) (hc Q2Z 2),
              hadd (hc Q0Z 0) (hc Q1Z 1),
              hterm Q0Z 0, hterm Q1Z 1, hterm Q2Z 2, hterm Q3Z 3, hterm Q4Z 4]; ring
        rw [hL_ev] at hL0
        have hcoeff : ((Q0Z.headD 0 : ℝ) + (Q1Z.headD 0 : ℝ) * n + (Q2Z.headD 0 : ℝ) * n ^ 2 +
            (Q3Z.headD 0 : ℝ) * n ^ 3 + (Q4Z.headD 0 : ℝ) * n ^ 4) ≠ 0 := by
          simp only [Q0Z,Q1Z,Q2Z,Q3Z,Q4Z,List.headD_cons,Int.cast_zero,Int.cast_ofNat,Int.cast_neg]
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          have hfac : (-20 : ℝ) * (n : ℝ) ^ 3 * ((n : ℝ) - 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by linarith))) (by linarith)
          exact fun h => hfac (by linarith [h])
        exact (mul_eq_zero.mp hL0).resolve_left hcoeff
  have hEv0 : D =ᶠ[nhds (0 : ℝ)] 0 := by
    filter_upwards [hasFPowerSeriesAt_iff'.mp hD_a0.hasFPowerSeriesAt] with s hs
    simp only [hvan, zero_div, FormalMultilinearSeries.coeff_ofScalars, smul_zero] at hs
    exact hs.unique hasSum_zero
  intro t ht
  exact sub_eq_zero.mp (hD_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0_mem hEv0 ht)

/-- 主要定理2: `[0, 1/5]` 上で `I2D (t / 8) = R t`。 -/
theorem I2D_eq_R : ∀ t ∈ Set.Icc (0 : ℝ) (1/5), I2D (t / 8) = R t :=
  fun t ht => I2D_eq_R_Ioo t ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- 主要定理3: `t = 1/6` (`z = 1/48`) での1階線形結合の一致。 -/
theorem I2D_combo_eq_R_combo :
    I2D (1/48) + (1/12) * deriv I2D (1/48) = R (1/6) + (2/3) * deriv R (1/6) := by
  have hmem : (1/6 : ℝ) ∈ Set.Ioo (-1/10 : ℝ) (1/4) := by norm_num
  have hEq : (fun t => I2D (t / 8)) =ᶠ[nhds (1/6 : ℝ)] R := eventually_of_mem (Ioo_mem_nhds hmem.1 hmem.2) I2D_eq_R_Ioo
  have hval : I2D (1/48) = R (1/6) := by have := I2D_eq_R_Ioo (1/6) hmem; norm_num at this; exact this
  have hI_d : HasDerivAt (fun t => I2D (t / 8)) (deriv (fun t => I2D (t / 8)) (1/6)) (1/6) :=
    (analyticOnNhd_I2D (1/6) hmem).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt I2D (deriv (fun t => I2D (t / 8)) (1/6) * 8) (1/48) := by
    have hmul : HasDerivAt (fun z : ℝ => 8 * z) 8 (1/48) := by simpa using (hasDerivAt_id (1/48 : ℝ)).const_mul (8 : ℝ)
    have hI_d' : HasDerivAt (fun t => I2D (t / 8)) (deriv (fun t => I2D (t / 8)) (1/6)) (8 * (1/48 : ℝ)) := by
      rwa [show (8 : ℝ) * (1/48) = 1/6 by norm_num]
    exact (hI_d'.comp (1/48 : ℝ) hmul).congr_of_eventuallyEq (Eventually.of_forall fun z => by dsimp only [Function.comp_apply]; congr 1; ring)
  rw [hval, hEq.deriv_eq.symm]
  have := hcomp.deriv; linarith

private lemma wFn_one_sixth : wFn (1/6) = 4 * √3 / 9 := by
  unfold wFn W2
  rw [show ((1 : ℝ) + 2 * (1/6)) * (16 * (1/6) ^ 2 - 6 * (1/6) + 1) = (4/9) ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
private lemma XFn_one_sixth : XFn (1/6) = (3 + 2 * √3) / 9 := by unfold XFn; rw [wFn_one_sixth]; ring
private lemma UFn_one_sixth : UFn (1/6) = 14 * √3 - 24 := by
  unfold UFn denURed; rw [wFn_one_sixth]
  have hd : 0 < (1 - 2 * (1/6 : ℝ) + 4 * (1/6) ^ 2) * (4 * √3 / 9) + (1 - 4 * (1/6) + 8 * (1/6) ^ 2 + 8 * (1/6) ^ 3) := by positivity
  field_simp [ne_of_gt hd]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
private lemma EFn_one_sixth : EFn (1/6) = 36 * (14 * √3 - 24) := by
  have hsub := UFn_sub_YFn (by norm_num : (1/6 : ℝ) ∈ Set.Ioo (-1/10 : ℝ) (1/4))
  rw [show YFn (1/6) = 0 by unfold YFn; norm_num, sub_zero, UFn_one_sixth] at hsub; linarith

theorem pref_one_sixth : pref (1/6) = √(6 * √3 - 9) := by
  unfold pref; rw [XFn_one_sixth]
  have hinv : ((3 + 2 * √3) / 9 : ℝ)⁻¹ = 6 * √3 - 9 := by
    have hd : 0 < (3 + 2 * √3) / 9 := by positivity
    field_simp [ne_of_gt hd]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [one_div, ← Real.sqrt_inv, hinv]
theorem m_plus_one_sixth : m_plus (1/6) = 1/2 := by
  unfold m_plus; rw [UFn_one_sixth, EFn_one_sixth, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36), show √36 = 6 by norm_num]; ring
theorem m_minus_one_sixth : m_minus (1/6) = (1 - 2 * √(14 * √3 - 24)) / 2 := by
  unfold m_minus; rw [UFn_one_sixth, EFn_one_sixth, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36), show √36 = 6 by norm_num]; ring

/-- 主要定理4: `R (1/6) + (2/3) * deriv R (1/6)` の `K_ell`, `E_ell` 明示線形結合。 -/
theorem R_combo_explicit :
    let sU0 := √(14 * √3 - 24)
    R (1/6) + (2/3) * deriv R (1/6) =
      (4 / π ^ 2) * √(6 * √3 - 9) *
        (((-2 - 2 * √3) + (-10 - (11/2) * √3) * sU0) * K_ell (1/2) * K_ell (m_minus (1/6)) +
          ((-18 + 12 * √3) / sU0) * E_ell (1/2) * K_ell (m_minus (1/6)) +
          (4 * √3 / sU0) * K_ell (1/2) * E_ell (m_minus (1/6))) := by
  dsimp only; have hth := theta_R_pos (by norm_num : (1/6 : ℝ) ∈ Set.Ioo (0 : ℝ) (1/4)); unfold theta at hth
  rw [show R (1/6) + (2/3) * deriv R (1/6) = R (1/6) + 4 * ((1/6) * deriv R (1/6)) by ring, hth]
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hU0_pos : 0 < 14 * √3 - 24 := by nlinarith [hs3, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  set sU0 := √(14 * √3 - 24); have hsU0_pos := Real.sqrt_pos.mpr hU0_pos; have hsU0_sq := Real.sq_sqrt (le_of_lt hU0_pos)
  have hsD_val : sDFn (1/6) = sU0 := by unfold sDFn; rw [EFn_one_sixth, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36), show √36 = 6 by norm_num]; ring
  have hW6 : W2 (1/6) = 16 / 27 := by unfold W2; norm_num
  have hv0 : 1 + 4 * evalQF q_v1_0 (1/6) = (-2 - 2 * √3) + (-10 - (11/2) * √3) * sU0 := by
    simp only [evalQF, q_v1_0, evalDen, evalZ_cons, evalZ_nil, wFn_one_sixth, UFn_one_sixth, hW6]; push_cast
    rw [show √(14 * √3 - 24) = sU0 from rfl]
    field_simp [ne_of_gt hsU0_pos]; nlinarith [hs3, hsU0_sq]
  have hv1 : 4 * evalQF q_v1_1 (1/6) = (-9 + 8 * √3) / sU0 := by
    have hsU0_ne : sU0 ≠ 0 := ne_of_gt hsU0_pos
    simp only [evalQF, q_v1_1, evalDen, evalZ_cons, evalZ_nil, wFn_one_sixth, UFn_one_sixth, hW6]; push_cast
    rw [show √(14 * √3 - 24) = sU0 from rfl, eq_div_iff hsU0_ne]
    field_simp [hsU0_ne]; nlinarith [hs3, hsU0_sq]
  have hv2 : 4 * evalQF q_v1_2 (1/6) = -9 + 4 * √3 := by
    have hsU0_ne : sU0 ≠ 0 := ne_of_gt hsU0_pos
    simp only [evalQF, q_v1_2, evalDen, evalZ_cons, evalZ_nil, wFn_one_sixth, UFn_one_sixth, hW6]; push_cast
    rw [show √(14 * √3 - 24) = sU0 from rfl]
    field_simp [hsU0_ne]; nlinarith [hs3, hsU0_sq]
  have hv3 : evalQF q_v1_3 (1/6) = 0 := by simp [evalQF, q_v1_3]
  have hcomb : R (1/6) + 4 * ((4 / π ^ 2) * pref (1/6) * evalVec q_v1_0 q_v1_1 q_v1_2 q_v1_3 (1/6)) =
      (4 / π ^ 2) * √(6 * √3 - 9) * ((1 + 4 * evalQF q_v1_0 (1/6)) * K_ell (1/2) * K_ell (m_minus (1/6)) +
        (4 * evalQF q_v1_1 (1/6) + 4 * evalQF q_v1_2 (1/6) / sU0) * E_ell (1/2) * K_ell (m_minus (1/6)) +
        (4 * evalQF q_v1_1 (1/6) - 4 * evalQF q_v1_2 (1/6) / sU0) * K_ell (1/2) * E_ell (m_minus (1/6))) := by
    simp only [R, evalVec, e0Fn, e1Fn, e2Fn, e3Fn, pref_one_sixth, m_plus_one_sixth, hsD_val, hv3]; ring
  rw [hcomb, hv0, hv1, hv2]
  field_simp [ne_of_gt hsU0_pos]; ring

end Sec2EllipticODE

namespace OMA.A337332.Sec3

open Real MeasureTheory Filter Set
open scoped Topology

/-- 第1種完全楕円積分(母数`m`) -/
noncomputable def K_ell (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / sqrt (1 - m * sin θ ^ 2)

/-- 第2種完全楕円積分(母数`m`) -/
noncomputable def E_ell (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), sqrt (1 - m * sin θ ^ 2)

private lemma sq3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
private lemma sq3_3 : sqrt 3 ^ 3 = 3 * sqrt 3 := by rw [pow_succ, sq3]
private lemma sq3_4 : sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq3]; norm_num

private lemma hd_lin (a b x : ℝ) : HasDerivAt (fun t : ℝ => a + b * t) b x :=
  (((hasDerivAt_id x).const_mul b).const_add a).congr_deriv (by ring)

private lemma hd_sub_lin (a b x : ℝ) : HasDerivAt (fun t : ℝ => a - b * t) (-b) x :=
  (((hasDerivAt_id x).const_mul b).const_sub a).congr_deriv (by ring)

private lemma hd_cpow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => c * t ^ n) (c * n * x ^ (n - 1)) x :=
  ((hasDerivAt_pow n x).const_mul c).congr_deriv (by ring)

private lemma sqrt_16_27 : sqrt (16 / 27 : ℝ) = 4 / (3 * sqrt 3) := by
  rw [sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  field_simp [(sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne']; nlinarith [sq3]

private lemma sqrt_49_48 : sqrt (1 + 4 * (1 / 192 : ℝ)) = 7 / (4 * sqrt 3) := by
  rw [sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  field_simp [(sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne']; nlinarith [sq3]

/-! ## 1. 置換積分補助と `[0, 1]` 上の代数形 -/

private lemma int_Ioo_comp {a b : ℝ} {f f' g : ℝ → ℝ}
    (h_inj : InjOn f (Ioo a b))
    (h_d : ∀ x ∈ Ioo a b, HasDerivWithinAt f (f' x) (Ioo a b) x)
    (h_nn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    ∫ x in Ioo a b, g (f x) * f' x = ∫ y in f '' Ioo a b, g y := by
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo h_d h_inj g]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp [abs_of_nonneg (h_nn x hx), mul_comm]

private lemma iIoo_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (h : a ≤ b) {f : ℝ → E} :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]

private lemma sin_image_Ioo : sin '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo 0 1 := by
  ext y; constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    exact ⟨sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos]),
      by simpa [sin_pi_div_two] using
        strictMonoOn_sin ⟨by linarith [pi_pos], h1.le⟩ ⟨by linarith [pi_pos], le_rfl⟩ h1⟩
  · intro ⟨h0, h1⟩
    exact ⟨arcsin y, ⟨arcsin_pos.2 h0, arcsin_lt_pi_div_two.2 h1⟩,
      sin_arcsin (by linarith) h1.le⟩

private lemma cos_image_Ioo : cos '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo 0 1 := by
  ext y; constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    exact ⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩,
      by simpa [cos_zero] using
        strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨h0.le, by linarith [pi_pos]⟩ h0⟩
  · intro ⟨h0, h1⟩
    exact ⟨arccos y, ⟨arccos_pos.2 h1, arccos_lt_pi_div_two.2 h0⟩,
      cos_arccos (by linarith) h1.le⟩

private lemma K_ell_eq_Ioo {m : ℝ} :
    K_ell m = ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), 1 / sqrt (1 - m * sin θ ^ 2) :=
  iIoo_eq (by positivity)

private lemma E_ell_eq_Ioo {m : ℝ} :
    E_ell m = ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), sqrt (1 - m * sin θ ^ 2) :=
  iIoo_eq (by positivity)

private lemma one_sub_mul_sin_sq_pos {m : ℝ} (hm : m < 1) (θ : ℝ) :
    0 < 1 - m * sin θ ^ 2 := by
  have hs0 : 0 ≤ sin θ ^ 2 := sq_nonneg _
  have hs1 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
  by_cases h0 : 0 ≤ m <;> nlinarith

private lemma sin_injOn_Ioo : InjOn sin (Ioo (0 : ℝ) (Real.pi / 2)) :=
  strictMonoOn_sin.injOn.mono (by intro x hx; exact ⟨by linarith [hx.1, pi_pos], hx.2.le⟩)

private lemma cos_injOn_Ioo : InjOn cos (Ioo (0 : ℝ) (Real.pi / 2)) :=
  strictAntiOn_cos.injOn.mono (by intro x hx; exact ⟨hx.1.le, by linarith [hx.2, pi_pos]⟩)

private lemma cont_K_trig {m : ℝ} (hm : m < 1) :
    ContinuousOn (fun θ : ℝ => 1 / sqrt (1 - m * sin θ ^ 2)) (Icc 0 (Real.pi / 2)) :=
  ContinuousOn.div continuousOn_const (continuous_sqrt.comp_continuousOn (by fun_prop))
    fun θ _ => (sqrt_pos.2 (one_sub_mul_sin_sq_pos hm θ)).ne'

private lemma int_K_trig {m : ℝ} (hm : m < 1) :
    IntegrableOn (fun θ : ℝ => 1 / sqrt (1 - m * sin θ ^ 2)) (Ioo 0 (Real.pi / 2)) :=
  (cont_K_trig hm).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma int_E_trig (m : ℝ) :
    IntegrableOn (fun θ : ℝ => sqrt (1 - m * sin θ ^ 2)) (Ioo 0 (Real.pi / 2)) :=
  (continuous_sqrt.comp_continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- `K_ell m` の `[0, 1]` 上代数表現 -/
theorem K_ell_eq_alg {m : ℝ} (hm : m < 1) :
    K_ell m = ∫ t in (0 : ℝ)..1, 1 / sqrt ((1 - t ^ 2) * (1 - m * t ^ 2)) := by
  rw [K_ell_eq_Ioo, iIoo_eq zero_le_one, ← sin_image_Ioo, ← int_Ioo_comp sin_injOn_Ioo
    (fun x _ => (hasDerivAt_sin x).hasDerivWithinAt)
    (fun x hx => (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩).le)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have h1 : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [h1, sqrt_mul (sq_nonneg _), sqrt_sq hc.le]
  field_simp [hc.ne', (sqrt_pos.2 (one_sub_mul_sin_sq_pos hm θ)).ne']

/-- `E_ell m` の `[0, 1]` 上代数表現 -/
theorem E_ell_eq_alg {m : ℝ} (_hm : m < 1) :
    E_ell m = ∫ t in (0 : ℝ)..1, sqrt (1 - m * t ^ 2) / sqrt (1 - t ^ 2) := by
  rw [E_ell_eq_Ioo, iIoo_eq zero_le_one, ← sin_image_Ioo, ← int_Ioo_comp sin_injOn_Ioo
    (fun x _ => (hasDerivAt_sin x).hasDerivWithinAt)
    (fun x hx => (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩).le)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have h1 : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [h1, sqrt_sq hc.le]; field_simp [hc.ne']

/-- `K_ell m` の被積分関数の可積分性 -/
lemma integrable_K_alg {m : ℝ} (hm : m < 1) :
    IntegrableOn (fun t : ℝ => 1 / sqrt ((1 - t ^ 2) * (1 - m * t ^ 2))) (Ioo 0 1) := by
  have hmap := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioo (0 : ℝ) (Real.pi / 2)) (f := sin) (f' := cos) measurableSet_Ioo
    (fun x _ => (hasDerivAt_sin x).hasDerivWithinAt) sin_injOn_Ioo
    (g := fun t : ℝ => 1 / sqrt ((1 - t ^ 2) * (1 - m * t ^ 2)))
  rw [sin_image_Ioo] at hmap
  refine hmap.2 ((int_K_trig hm).congr_fun (fun θ hθ => ?_) measurableSet_Ioo)
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have h1 : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  simp only [smul_eq_mul, abs_of_pos hc, h1, sqrt_mul (sq_nonneg _), sqrt_sq hc.le]
  field_simp [hc.ne', (sqrt_pos.2 (one_sub_mul_sin_sq_pos hm θ)).ne']

/-- `K_ell m` の正値性 -/
theorem K_ell_pos {m : ℝ} (hm : m < 1) : 0 < K_ell m := by
  rw [K_ell]
  exact intervalIntegral.integral_pos (by positivity) (cont_K_trig hm)
    (fun θ _ => (div_pos one_pos (sqrt_pos.2 (one_sub_mul_sin_sq_pos hm θ))).le)
    ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩

/-! ## 2. `m = 1/2` における Legendre 関係式 (Beta/Gamma積分) -/

private lemma rpow_image_Ioo {p : ℝ} (hp : 0 < p) :
    (fun x : ℝ => x ^ p) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  ext y; constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    exact ⟨rpow_pos_of_pos h0 p, rpow_lt_one h0.le h1 hp⟩
  · intro ⟨h0, h1⟩
    refine ⟨y ^ p⁻¹, ⟨rpow_pos_of_pos h0 p⁻¹, rpow_lt_one h0.le h1 (inv_pos.2 hp)⟩, ?_⟩
    dsimp only; rw [← rpow_mul h0.le, inv_mul_cancel₀ hp.ne', rpow_one]

private lemma real_beta_eq_Gamma_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1) =
      Gamma u * Gamma v / Gamma (u + v) := by
  have hC := congrArg Complex.re
    (Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) (by simpa using hu) (by simpa using hv))
  have hcast : ∀ t ∈ Ioo (0 : ℝ) 1,
      (t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1) =
        ((t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) := fun t ht => by
    rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (v : ℂ) - 1 = ((v - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (by linarith [ht.2] : 0 ≤ 1 - t),
      Complex.ofReal_mul]
  have hconv := Complex.betaIntegral_convergent (u := (u : ℂ)) (v := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
  have hlhs : (Complex.betaIntegral (u : ℂ) (v : ℂ)).re =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1) := by
    rw [Complex.betaIntegral, iIoo_eq zero_le_one, setIntegral_congr_fun measurableSet_Ioo hcast]
    exact (Complex.reCLM.integral_comp_comm
      (hconv.congr_fun hcast measurableSet_Ioo)).symm.trans (by simp [Complex.reCLM_apply])
  have hrhs : (Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ) /
      Complex.Gamma ((u : ℂ) + (v : ℂ))).re = Gamma u * Gamma v / Gamma (u + v) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  linarith

private lemma beta_quarter_eval (p : ℝ) (hp : p = -3 / 4 ∨ p = -1 / 4) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (4 * p + 3) / sqrt (1 - x ^ 4) =
      (1 / 4 : ℝ) * (Gamma (p + 1) * Gamma (1 / 2) / Gamma (p + 3 / 2)) := by
  have hp1 : 0 < p + 1 := by rcases hp with rfl | rfl <;> norm_num
  have hsub := int_Ioo_comp (a := 0) (b := 1) (f := fun x : ℝ => x ^ (4 : ℝ))
    (f' := fun x : ℝ => 4 * x ^ (3 : ℝ))
    (g := fun t : ℝ => t ^ p * (1 - t) ^ (-1 / 2 : ℝ))
    (fun x hx y hy hxy => by
      have h := congrArg (fun z : ℝ => z ^ ((4 : ℝ)⁻¹)) hxy
      dsimp only at h; rw [← rpow_mul hx.1.le, ← rpow_mul hy.1.le] at h; norm_num at h; exact h)
    (fun x hx => ((hasDerivAt_rpow_const (x := x) (p := (4 : ℝ))
      (Or.inl hx.1.ne')).congr_deriv (by norm_num)).hasDerivWithinAt)
    (fun x hx => by positivity [hx.1.le])
  rw [rpow_image_Ioo (by norm_num : (0 : ℝ) < 4)] at hsub
  have hbeta := real_beta_eq_Gamma_div hp1 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show p + 1 - 1 = p by ring, show (1 / 2 : ℝ) - 1 = -1 / 2 by ring,
    show p + 1 + 1 / 2 = p + 3 / 2 by ring] at hbeta
  have hlhs : ∫ x in Ioo (0 : ℝ) 1, x ^ (4 * p + 3) / sqrt (1 - x ^ 4) =
      (1 / 4 : ℝ) * ∫ x in Ioo (0 : ℝ) 1,
        (x ^ (4 : ℝ)) ^ p * (1 - x ^ (4 : ℝ)) ^ (-1 / 2 : ℝ) * (4 * x ^ (3 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have h4 : x ^ (4 : ℝ) = x ^ (4 : ℕ) := rpow_natCast x 4
    have h3 : x ^ (3 : ℝ) = x ^ (3 : ℕ) := rpow_natCast x 3
    have h1x : 0 < 1 - x ^ (4 : ℕ) := by
      linarith [pow_lt_one₀ hx.1.le hx.2 (by norm_num : 4 ≠ 0)]
    rw [h4, h3,
      show (1 - x ^ (4 : ℕ)) ^ (-1 / 2 : ℝ) = (sqrt (1 - x ^ (4 : ℕ)))⁻¹ by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg h1x.le, ← sqrt_eq_rpow],
      ← rpow_natCast x 4, ← rpow_mul hx.1.le, ← rpow_natCast x 3,
      ← show x ^ ((4 : ℕ) * p) * x ^ ((3 : ℕ) : ℝ) = x ^ (4 * p + 3) by
        rw [← rpow_add hx.1]; push_cast; rfl]
    ring
  rw [hlhs, hsub, hbeta]

private lemma int_half_cos (f : ℝ → ℝ) :
    ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), f (cos θ) / sqrt (1 - (1 / 2) * sin θ ^ 2) =
      sqrt 2 * ∫ x in Ioo (0 : ℝ) 1, f x / sqrt (1 - x ^ 4) := by
  have hmap := integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) (Real.pi / 2)) (f := cos) (f' := fun θ => -sin θ)
    measurableSet_Ioo (fun x _ => (hasDerivAt_cos x).hasDerivWithinAt) cos_injOn_Ioo
    (fun x : ℝ => sqrt 2 * (f x / sqrt (1 - x ^ 4)))
  rw [cos_image_Ioo] at hmap
  rw [← integral_const_mul, hmap]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hsc := sin_sq_add_cos_sq θ
  have hfac : 1 - cos θ ^ 4 = sin θ ^ 2 * (1 + cos θ ^ 2) := by nlinarith
  have hu : 0 < 1 - (1 / 2) * sin θ ^ 2 := one_sub_mul_sin_sq_pos (by norm_num) θ
  have hsq2 : sqrt (1 - (1 / 2) * sin θ ^ 2) * sqrt 2 = sqrt (1 + cos θ ^ 2) := by
    rw [← sqrt_mul hu.le]; congr 1; linarith
  simp only [smul_eq_mul, abs_neg, abs_of_pos hs, hfac, sqrt_mul (sq_nonneg _), sqrt_sq hs.le,
    ← hsq2]
  field_simp [hs.ne', (sqrt_pos.2 hu).ne', (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']

private lemma K_ell_half_eq_Gamma :
    K_ell (1 / 2) = (sqrt 2 / 4) * (Gamma (1 / 4) * Gamma (1 / 2) / Gamma (3 / 4)) := by
  have hbq := beta_quarter_eval (-3 / 4) (Or.inl rfl)
  norm_num at hbq
  rw [K_ell_eq_Ioo, int_half_cos (fun _ => 1),
    setIntegral_congr_fun measurableSet_Ioo (fun x _ => one_div (sqrt (1 - x ^ 4))), hbq]
  ring

private lemma two_E_sub_K_half_eq_Gamma :
    2 * E_ell (1 / 2) - K_ell (1 / 2) =
      (sqrt 2 / 4) * (Gamma (3 / 4) * Gamma (1 / 2) / Gamma (5 / 4)) := by
  have hcomb : 2 * E_ell (1 / 2) - K_ell (1 / 2) =
      ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), cos θ ^ 2 / sqrt (1 - (1 / 2) * sin θ ^ 2) := by
    rw [E_ell_eq_Ioo, K_ell_eq_Ioo, ← integral_const_mul,
      ← integral_sub ((int_E_trig (1 / 2)).const_mul 2) (int_K_trig (by norm_num))]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hu : 0 < 1 - (1 / 2) * sin θ ^ 2 := one_sub_mul_sin_sq_pos (by norm_num) θ
    rw [show 2 * sqrt (1 - (1 / 2) * sin θ ^ 2) - 1 / sqrt (1 - (1 / 2) * sin θ ^ 2) =
      (2 * sqrt (1 - (1 / 2) * sin θ ^ 2) ^ 2 - 1) / sqrt (1 - (1 / 2) * sin θ ^ 2) by
        field_simp [(sqrt_pos.2 hu).ne'], sq_sqrt hu.le]
    congr 1; linarith [sin_sq_add_cos_sq θ]
  have hbq := beta_quarter_eval (-1 / 4) (Or.inr rfl)
  norm_num at hbq
  rw [hcomb, int_half_cos (fun x => x ^ 2), hbq]; ring

/-- 補題1: `m = 1/2` における Legendre 関係式 -/
theorem legendre_half : K_ell (1 / 2) * (2 * E_ell (1 / 2) - K_ell (1 / 2)) = Real.pi / 2 := by
  rw [two_E_sub_K_half_eq_Gamma, K_ell_half_eq_Gamma]
  have hG54 : Gamma (5 / 4) = (1 / 4 : ℝ) * Gamma (1 / 4) := by
    have := Gamma_add_one (s := (1 / 4 : ℝ)) (by norm_num); norm_num at this; exact this
  rw [hG54, Gamma_one_half_eq]
  field_simp [(Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne',
    (Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne']
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt pi_pos.le]; ring

/-! ## 3. 任意の `a ∈ (0, 1)` に対する普遍3次 Jacobi 変換 -/

/-- 3次 Jacobi 変換の起点母数 `k^2(a)` -/
noncomputable def cubicK (a : ℝ) : ℝ := a ^ 3 * (2 + a) / (1 + 2 * a)

/-- 3次 Jacobi 変換の終点母数 `l^2(a)` -/
noncomputable def cubicL (a : ℝ) : ℝ := a * (2 + a) ^ 3 / (1 + 2 * a) ^ 3

lemma cubicK_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : cubicK a < 1 := by
  rw [cubicK, div_lt_one (by linarith)]
  nlinarith [sq_nonneg (1 - a), mul_pos ha0 (sub_pos.2 ha1)]

lemma cubicL_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : cubicL a < 1 := by
  rw [cubicL, div_lt_one (by positivity)]
  have h : (1 + 2 * a) ^ 3 - a * (2 + a) ^ 3 = (1 - a) ^ 3 * (1 + a) := by ring
  nlinarith [pow_pos (sub_pos.2 ha1) 3, show 0 < 1 + a by linarith]

lemma cubicK_pos {a : ℝ} (ha0 : 0 < a) : 0 < cubicK a := by unfold cubicK; positivity

lemma cubicL_pos {a : ℝ} (ha0 : 0 < a) : 0 < cubicL a := by unfold cubicL; positivity

private noncomputable def cubicMap (a t : ℝ) : ℝ :=
  t * (1 + 2 * a + a ^ 2 * t ^ 2) / (1 + a * (2 + a) * t ^ 2)

private lemma cubicMap_deriv {a t : ℝ} (ha0 : 0 < a) :
    HasDerivAt (cubicMap a)
      ((1 + 2 * a) * (1 - a ^ 2 * t ^ 2) * (1 - a * (2 + a) / (1 + 2 * a) * t ^ 2) /
        (1 + a * (2 + a) * t ^ 2) ^ 2) t := by
  have hd : 1 + a * (2 + a) * t ^ 2 ≠ 0 := by positivity
  have hm : 1 + 2 * a ≠ 0 := by linarith
  have h2 := (hd_cpow (a ^ 2) 2 t).const_add (1 + 2 * a)
  have hden := (hd_cpow (a * (2 + a)) 2 t).const_add 1
  exact (((hasDerivAt_id t).mul h2).div hden hd).congr_deriv (by
    norm_num; field_simp [hd, hm]; ring)

private lemma cubicMap_deriv_pos {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (1 + 2 * a) * (1 - a ^ 2 * t ^ 2) * (1 - a * (2 + a) / (1 + 2 * a) * t ^ 2) /
      (1 + a * (2 + a) * t ^ 2) ^ 2 := by
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h1 : 0 < 1 - a ^ 2 * t ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg t]
  have hq : a * (2 + a) / (1 + 2 * a) < 1 := by rw [div_lt_one (by linarith)]; nlinarith
  have h2 : 0 < 1 - a * (2 + a) / (1 + 2 * a) * t ^ 2 := by
    have : 0 < a * (2 + a) / (1 + 2 * a) := by positivity
    nlinarith [sq_nonneg t]
  positivity

private lemma cubicMap_strictMono {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (cubicMap a) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ _ => by positivity)
    fun _ ht => by
      rw [interior_Icc] at ht; rw [(cubicMap_deriv ha0).deriv]
      exact cubicMap_deriv_pos ha0 ha1 ht

private lemma cubicMap_image_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    cubicMap a '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  have hmono := cubicMap_strictMono ha0 ha1
  have h0 : cubicMap a 0 = 0 := by simp [cubicMap]
  have h1 : cubicMap a 1 = 1 := by
    simp only [cubicMap, one_mul, one_pow, mul_one]
    have hd : 1 + a * (2 + a) ≠ 0 := by positivity
    field_simp [hd]; ring
  have hcont : ContinuousOn (cubicMap a) (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ _ => by positivity
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hx) hx.1,
      h1 ▸ hmono (Ioo_subset_Icc_self hx) ⟨zero_le_one, le_rfl⟩ hx.2⟩
  · intro hy
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc zero_le_one hcont
      (by rw [h0, h1]; exact Ioo_subset_Icc_self hy)
    refine ⟨x, ⟨?_, ?_⟩, hxy⟩
    · by_contra hle; rw [le_antisymm (not_lt.1 hle) hx.1, h0] at hxy; linarith [hy.1]
    · by_contra hge; rw [le_antisymm hx.2 (not_lt.1 hge), h1] at hxy; linarith [hy.2]

private lemma one_sub_cubicMap_sq {a t : ℝ} (ha0 : 0 < a) :
    1 - cubicMap a t ^ 2 =
      (1 - t ^ 2) * (1 - a ^ 2 * t ^ 2) ^ 2 / (1 + a * (2 + a) * t ^ 2) ^ 2 := by
  have hd : 1 + a * (2 + a) * t ^ 2 ≠ 0 := by positivity
  simp only [cubicMap]; field_simp [hd]; ring

private lemma one_sub_cubicL_cubicMap_sq {a t : ℝ} (ha0 : 0 < a) :
    1 - cubicL a * cubicMap a t ^ 2 =
      (1 - cubicK a * t ^ 2) * (1 - a * (2 + a) / (1 + 2 * a) * t ^ 2) ^ 2 /
        (1 + a * (2 + a) * t ^ 2) ^ 2 := by
  have hd : 1 + a * (2 + a) * t ^ 2 ≠ 0 := by positivity
  have hm : 1 + 2 * a ≠ 0 := by linarith
  simp only [cubicMap, cubicL, cubicK]; field_simp [hd, hm]; ring

/-- 補題2a: 普遍3次 Jacobi 変換 (`K_ell`) -/
theorem K_ell_cubic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    K_ell (cubicL a) = (1 + 2 * a) * K_ell (cubicK a) := by
  have hsub := int_Ioo_comp (a := (0 : ℝ)) (b := 1) (f := cubicMap a)
    (g := fun s : ℝ => 1 / sqrt ((1 - s ^ 2) * (1 - cubicL a * s ^ 2)))
    ((cubicMap_strictMono ha0 ha1).injOn.mono Ioo_subset_Icc_self)
    (fun _ _ => (cubicMap_deriv ha0).hasDerivWithinAt)
    (fun _ ht => (cubicMap_deriv_pos ha0 ha1 ht).le)
  rw [cubicMap_image_Ioo ha0 ha1] at hsub
  rw [K_ell_eq_alg (cubicL_lt_one ha0 ha1), K_ell_eq_alg (cubicK_lt_one ha0 ha1),
    iIoo_eq zero_le_one, iIoo_eq zero_le_one, ← hsub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have hd : 0 < 1 + a * (2 + a) * t ^ 2 := by positivity
  have hf1 : 0 < 1 - a ^ 2 * t ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg t]
  have hq : a * (2 + a) / (1 + 2 * a) < 1 := by rw [div_lt_one (by linarith)]; nlinarith
  have hf2 : 0 < 1 - a * (2 + a) / (1 + 2 * a) * t ^ 2 := by
    have : 0 < a * (2 + a) / (1 + 2 * a) := by positivity
    nlinarith [sq_nonneg t]
  have hk : 0 < 1 - cubicK a * t ^ 2 := by
    have := cubicK_lt_one ha0 ha1; have := cubicK_pos ha0; nlinarith [sq_nonneg t]
  have h1t : 0 < 1 - t ^ 2 := by linarith
  rw [one_sub_cubicMap_sq ha0, one_sub_cubicL_cubicMap_sq ha0]
  have hprod :
      ((1 - t ^ 2) * (1 - a ^ 2 * t ^ 2) ^ 2 / (1 + a * (2 + a) * t ^ 2) ^ 2) *
      ((1 - cubicK a * t ^ 2) * (1 - a * (2 + a) / (1 + 2 * a) * t ^ 2) ^ 2 /
        (1 + a * (2 + a) * t ^ 2) ^ 2) =
      ((1 - t ^ 2) * (1 - cubicK a * t ^ 2)) *
        (((1 - a ^ 2 * t ^ 2) * (1 - a * (2 + a) / (1 + 2 * a) * t ^ 2) /
          (1 + a * (2 + a) * t ^ 2) ^ 2) ^ 2) := by field_simp [hd.ne']
  rw [hprod, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have hf2' : 1 + a * 2 - t ^ 2 * a * (2 + a) ≠ 0 := by
    have := (div_lt_one (by linarith : 0 < 1 + 2 * a)).1 hq; nlinarith [sq_nonneg t]
  field_simp [hd.ne', hf1.ne', hf2.ne', hf2', (by nlinarith [hf1] : 1 - t ^ 2 * a ^ 2 ≠ 0),
    (sqrt_pos.2 (mul_pos h1t hk)).ne']

/-- 補題2b: 普遍3次 Jacobi 変換 (`E_ell`) -/
theorem E_ell_cubic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    E_ell (cubicL a) =
      (3 / (1 + 2 * a)) * E_ell (cubicK a) -
      (2 * (1 - a ^ 2) / (1 + 2 * a)) * K_ell (cubicK a) := by
  set m := 1 + 2 * a; set c := a * (2 + a); set q := c / m; set k := cubicK a
  have hm : 0 < m := by positivity
  have hk0 : 0 < k := cubicK_pos ha0
  have hk1 : k < 1 := cubicK_lt_one ha0 ha1
  let R : ℝ → ℝ := fun t => sqrt ((1 - t ^ 2) * (1 - k * t ^ 2))
  let D : ℝ → ℝ := fun t => 1 + c * t ^ 2
  let N : ℝ → ℝ := fun t =>
    (1 - 2 * (1 + k) * t ^ 2 + 3 * k * t ^ 4) * D t - 2 * c * t ^ 2 * (1 - t ^ 2) * (1 - k * t ^ 2)
  have hR_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < R t := fun t ht =>
    sqrt_pos.2 (mul_pos (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2]))
  have hE_sub : E_ell (cubicL a) =
      ∫ t in Ioo (0 : ℝ) 1, m * (1 - k * t ^ 2) * (1 - q * t ^ 2) ^ 2 / D t ^ 2 / R t := by
    have hsub := int_Ioo_comp (a := (0 : ℝ)) (b := 1) (f := cubicMap a)
      (g := fun s : ℝ => sqrt (1 - cubicL a * s ^ 2) / sqrt (1 - s ^ 2))
      ((cubicMap_strictMono ha0 ha1).injOn.mono Ioo_subset_Icc_self)
      (fun _ _ => (cubicMap_deriv ha0).hasDerivWithinAt)
      (fun _ ht => (cubicMap_deriv_pos ha0 ha1 ht).le)
    rw [cubicMap_image_Ioo ha0 ha1] at hsub
    rw [E_ell_eq_alg (cubicL_lt_one ha0 ha1), iIoo_eq zero_le_one, ← hsub]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have hd : 0 < D t := by positivity
    have hf1 : 0 < 1 - a ^ 2 * t ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg t]
    have hq1 : q < 1 := by rw [show q = c / m from rfl, div_lt_one hm]; nlinarith
    have hf2 : 0 < 1 - q * t ^ 2 := by
      have : 0 < q := by positivity
      nlinarith [sq_nonneg t]
    have hkt : 0 < 1 - k * t ^ 2 := by nlinarith [sq_nonneg t]
    have h1t : 0 < 1 - t ^ 2 := by linarith
    rw [one_sub_cubicMap_sq ha0, one_sub_cubicL_cubicMap_sq ha0]
    have hsqA : sqrt ((1 - k * t ^ 2) * (1 - q * t ^ 2) ^ 2 / D t ^ 2) =
        sqrt (1 - k * t ^ 2) * ((1 - q * t ^ 2) / D t) := by
      rw [mul_div_assoc, ← div_pow, sqrt_mul hkt.le, sqrt_sq (by positivity)]
    have hsqB : sqrt ((1 - t ^ 2) * (1 - a ^ 2 * t ^ 2) ^ 2 / D t ^ 2) =
        sqrt (1 - t ^ 2) * ((1 - a ^ 2 * t ^ 2) / D t) := by
      rw [mul_div_assoc, ← div_pow, sqrt_mul h1t.le, sqrt_sq (by positivity)]
    rw [show a * (2 + a) / (1 + 2 * a) = q from rfl, show a * (2 + a) = c from rfl,
      show 1 + 2 * a = m from rfl, show 1 + c * t ^ 2 = D t from rfl, hsqA, hsqB]
    show sqrt (1 - k * t ^ 2) * ((1 - q * t ^ 2) / D t) /
      (sqrt (1 - t ^ 2) * ((1 - a ^ 2 * t ^ 2) / D t)) *
      (m * (1 - a ^ 2 * t ^ 2) * (1 - q * t ^ 2) / D t ^ 2) =
      m * (1 - k * t ^ 2) * (1 - q * t ^ 2) ^ 2 / D t ^ 2 / sqrt ((1 - t ^ 2) * (1 - k * t ^ 2))
    rw [sqrt_mul h1t.le]
    field_simp [hd.ne', hf1.ne', hf2.ne', (by nlinarith [hf1] : 1 - t ^ 2 * a ^ 2 ≠ 0),
      (sqrt_pos.2 h1t).ne', (sqrt_pos.2 hkt).ne']
    rw [sq_sqrt hkt.le]
  let g : ℝ → ℝ := fun t => t * R t / D t
  let g' : ℝ → ℝ := fun t => N t / (D t ^ 2 * R t)
  have hg_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
    have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have hp : 0 < (1 - t ^ 2) * (1 - k * t ^ 2) := mul_pos (by linarith) (by nlinarith [sq_nonneg t])
    have hd : 0 < D t := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
      ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    have h2 : HasDerivAt (fun x : ℝ => 1 - k * x ^ 2) (-2 * k * t) t :=
      ((hd_cpow k 2 t).const_sub 1).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    have hden : HasDerivAt D (2 * c * t) t :=
      ((hd_cpow c 2 t).const_add 1).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    refine (((hasDerivAt_id t).mul ((h1.mul h2).sqrt hp.ne')).div hden hd.ne').congr_deriv ?_
    simp only [g', N, R, D, Pi.mul_apply, id_eq]
    have hsr : sqrt ((1 - t ^ 2) * (1 - t ^ 2 * k)) ^ 2 = (1 - t ^ 2) * (1 - t ^ 2 * k) :=
      sq_sqrt (by nlinarith [hp])
    field_simp [hd.ne', (sqrt_pos.2 hp).ne']; rw [hsr]; ring
  have hint_K : IntegrableOn (fun t : ℝ => 1 / R t) (Ioo 0 1) := integrable_K_alg hk1
  have hint_g' : IntegrableOn g' (Ioo 0 1) := by
    have hC : IntegrableOn (fun t : ℝ => (10 : ℝ) / R t) (Ioo 0 1) :=
      IntegrableOn.congr_fun (hint_K.const_mul 10) (fun t _ => by ring) measurableSet_Ioo
    refine hC.mono'
      (ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by dsimp [N, D]; fun_prop)
          (ContinuousOn.mul (by dsimp [D]; fun_prop) (continuous_sqrt.comp_continuousOn (by fun_prop)))
          fun t ht => (mul_pos (by dsimp [D]; positivity) (hR_pos t ht)).ne')
        measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_))
    have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [ht.1, ht.2]⟩
    have hkt : 0 ≤ 1 - k * t ^ 2 ∧ 1 - k * t ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have h1t : 0 ≤ 1 - t ^ 2 ∧ 1 - t ^ 2 ≤ 1 := ⟨by linarith, by linarith⟩
    have hc0 : 0 ≤ c := by positivity
    have hc3 : c ≤ 3 := by dsimp [c]; nlinarith
    have hd1 : 1 ≤ D t := by dsimp [D]; nlinarith
    have ht4 : 0 ≤ t ^ 4 ∧ t ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hb1 : |1 - 2 * (1 + k) * t ^ 2 + 3 * k * t ^ 4| ≤ 4 := by
      rw [abs_le]; constructor <;> nlinarith
    have hb2 : |2 * c * t ^ 2 * (1 - t ^ 2) * (1 - k * t ^ 2)| ≤ 6 := by
      rw [abs_of_nonneg (by nlinarith [mul_nonneg h1t.1 hkt.1])]
      nlinarith [mul_le_one₀ h1t.2 hkt.1 hkt.2]
    have htri := abs_sub ((1 - 2 * (1 + k) * t ^ 2 + 3 * k * t ^ 4) * D t)
      (2 * c * t ^ 2 * (1 - t ^ 2) * (1 - k * t ^ 2))
    rw [abs_mul, abs_of_pos (by positivity : 0 < D t)] at htri
    have hnum_abs : |N t| ≤ 10 * D t ^ 2 := by dsimp [N]; nlinarith
    have hp := hR_pos t ht
    rw [norm_eq_abs, show g' t = N t / (D t ^ 2 * R t) from rfl,
      abs_div, abs_of_pos (mul_pos (by positivity) hp),
      div_le_div_iff₀ (mul_pos (by positivity) hp) hp]
    nlinarith
  have hg_zero : ∫ t in Ioo (0 : ℝ) 1, g' t = 0 := by
    have hcont_g : ContinuousOn g (Icc 0 1) := ContinuousOn.div
      (continuousOn_id.mul (continuous_sqrt.comp_continuousOn (by fun_prop)))
      (by dsimp [D]; fun_prop) fun _ _ => by dsimp [D]; positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hg_d
      (by rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one])
      ((hcont_g 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx; exact Ioo_subset_Icc_self hx)))
      ((hcont_g 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx; exact Ioo_subset_Icc_self hx)))
    rw [iIoo_eq zero_le_one] at hftc; simpa [g, R] using hftc
  have hint_E : IntegrableOn (fun t : ℝ => (1 - k * t ^ 2) / R t) (Ioo 0 1) :=
    hint_K.mono'
      (ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by fun_prop) (continuous_sqrt.comp_continuousOn (by fun_prop))
          fun t ht => (hR_pos t ht).ne') measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => by
        have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [ht.1, ht.2]⟩
        rw [norm_eq_abs, abs_div, abs_of_nonneg (by nlinarith), abs_of_pos (hR_pos t ht)]
        exact div_le_div_of_nonneg_right (by nlinarith) (hR_pos t ht).le))
  have hE_alg : E_ell k = ∫ t in Ioo (0 : ℝ) 1, (1 - k * t ^ 2) / R t := by
    rw [E_ell_eq_alg hk1, iIoo_eq zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hkt : 0 < 1 - k * t ^ 2 := by nlinarith [ht.1, ht.2]
    dsimp [R]; rw [sqrt_mul h1t.le]
    field_simp [(sqrt_pos.2 h1t).ne', (sqrt_pos.2 hkt).ne']; exact sq_sqrt hkt.le
  have hpoint : ∀ t ∈ Ioo (0 : ℝ) 1,
      m * (1 - k * t ^ 2) * (1 - q * t ^ 2) ^ 2 / D t ^ 2 / R t =
      (3 / m) * ((1 - k * t ^ 2) / R t) - (2 * (1 - a ^ 2) / m) * (1 / R t) + (2 * q) * g' t := by
    intro t ht
    have hd : D t ≠ 0 := by dsimp [D]; positivity
    simp only [g', N, D, q, c, k, cubicK, m] at hd ⊢
    field_simp [hm.ne', hd, (hR_pos t ht).ne']; ring
  rw [hE_sub, setIntegral_congr_fun measurableSet_Ioo hpoint]
  have h1 := hint_E.const_mul (3 / m)
  have h2 := hint_K.const_mul (2 * (1 - a ^ 2) / m)
  have h12 : IntegrableOn (fun t =>
      (3 / m) * ((1 - k * t ^ 2) / R t) - (2 * (1 - a ^ 2) / m) * (1 / R t)) (Ioo 0 1) := h1.sub h2
  rw [integral_add h12 (hint_g'.const_mul (2 * q)), integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, hg_zero, mul_zero, add_zero,
    ← hE_alg, K_ell_eq_alg hk1, iIoo_eq zero_le_one]

/-! ## 4. `t = 1/6` の CM 定数と `m_+ = m(3i), m_- = m(i/3)` の厳密関係式 -/

/-- `M = √(3 + 2√3) = K(m_-)/K(1/2)` -/
noncomputable def M_cm : ℝ := sqrt (3 + 2 * sqrt 3)

/-- `M3 = 3 / M = √(6√3 - 9) = K(1/2)/K(m_+)` -/
noncomputable def M3_cm : ℝ := 3 / M_cm

/-- 変換 `1/2 → m_-` のパラメータ -/
noncomputable def α_cm : ℝ := (M_cm - 1) / 2

/-- 変換 `m_+ → 1/2` のパラメータ -/
noncomputable def α3_cm : ℝ := (M3_cm - 1) / 2

/-- CM 母数 `m_- = m(i/3)` -/
noncomputable def m_minus : ℝ := cubicL α_cm

/-- CM 母数 `m_+ = m(3i)` -/
noncomputable def m_plus : ℝ := cubicK α3_cm

lemma M_cm_sq : M_cm ^ 2 = 3 + 2 * sqrt 3 := sq_sqrt (by positivity)
lemma M_cm_pos : 0 < M_cm := sqrt_pos.2 (by positivity)
lemma M_cm_quartic : M_cm ^ 4 = 6 * M_cm ^ 2 + 3 := by nlinarith [M_cm_sq, sq3]
lemma M3_cm_pos : 0 < M3_cm := div_pos (by norm_num) M_cm_pos
lemma M3_cm_sq : M3_cm ^ 2 = 6 * sqrt 3 - 9 := by
  unfold M3_cm; field_simp [M_cm_pos.ne']; nlinarith [M_cm_sq, sq3]
lemma M3_cm_quartic : M3_cm ^ 4 + 18 * M3_cm ^ 2 - 27 = 0 := by nlinarith [M3_cm_sq, sq3]

lemma α_cm_mem : 0 < α_cm ∧ α_cm < 1 := by
  have hs3 : (1 : ℝ) < sqrt 3 ∧ sqrt 3 < 2 :=
    ⟨by rw [lt_sqrt zero_le_one]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩
  have hM1 : 1 < M_cm := by rw [M_cm, lt_sqrt zero_le_one]; linarith
  have hM3 : M_cm < 3 := by rw [M_cm, sqrt_lt' (by norm_num)]; linarith
  unfold α_cm; constructor <;> linarith

lemma α3_cm_mem : 0 < α3_cm ∧ α3_cm < 1 := by
  have hM1 : 1 < M3_cm := by
    have : (5 : ℝ) / 3 < sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
    nlinarith [M3_cm_sq, M3_cm_pos]
  have hM3 : M3_cm < 3 := by
    have : sqrt 3 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
    nlinarith [M3_cm_sq, M3_cm_pos]
  unfold α3_cm; constructor <;> linarith

lemma one_add_two_α_cm : 1 + 2 * α_cm = M_cm := by unfold α_cm; ring
lemma one_add_two_α3_cm : 1 + 2 * α3_cm = M3_cm := by unfold α3_cm; ring

lemma cubicK_α_cm : cubicK α_cm = 1 / 2 := by
  rw [cubicK, one_add_two_α_cm]; unfold α_cm; field_simp [M_cm_pos.ne']; nlinarith [M_cm_quartic]

lemma cubicL_α3_cm : cubicL α3_cm = 1 / 2 := by
  rw [cubicL, one_add_two_α3_cm]; unfold α3_cm; field_simp [M3_cm_pos.ne']; nlinarith [M3_cm_quartic]

lemma m_plus_add_m_minus : m_plus + m_minus = 1 := by
  unfold m_plus m_minus cubicK cubicL; rw [one_add_two_α_cm, one_add_two_α3_cm]
  unfold α_cm α3_cm M3_cm; field_simp [M_cm_pos.ne']; ring

lemma m_plus_lt_half : m_plus < 1 / 2 := by
  have hs3 : (1.7 : ℝ) < sqrt 3 ∧ sqrt 3 < 1.8 :=
    ⟨by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩
  have hM3_lo : 1 < M3_cm := by linarith [α3_cm_mem.1, one_add_two_α3_cm]
  have hM3 : M3_cm < 1.5 := by nlinarith [M3_cm_sq, M3_cm_pos]
  unfold m_plus cubicK; rw [one_add_two_α3_cm, div_lt_iff₀ M3_cm_pos]
  unfold α3_cm
  have h0 : 0 ≤ (M3_cm - 1) / 2 := by linarith
  have h1 : (M3_cm - 1) / 2 < 1 / 4 := by linarith
  have hp3 : ((M3_cm - 1) / 2) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h1.le 3
  nlinarith

lemma m_plus_mem : 0 < m_plus ∧ m_plus < 1 :=
  ⟨cubicK_pos α3_cm_mem.1, cubicK_lt_one α3_cm_mem.1 α3_cm_mem.2⟩

lemma m_minus_mem : 0 < m_minus ∧ m_minus < 1 :=
  ⟨cubicL_pos α_cm_mem.1, cubicL_lt_one α_cm_mem.1 α_cm_mem.2⟩

lemma m_plus_mul_m_minus : m_plus * m_minus = (7 - 4 * sqrt 3) ^ 2 / 4 := by
  unfold m_plus m_minus cubicK cubicL; rw [one_add_two_α_cm, one_add_two_α3_cm]
  unfold α_cm α3_cm M3_cm; field_simp [M_cm_pos.ne']
  have h3 : sqrt 3 ^ 2 = 3 := sq3
  have h6 : M_cm ^ 6 = 3 * sqrt 3 * (2 + sqrt 3) ^ 3 := by
    calc M_cm ^ 6 = (M_cm ^ 2) ^ 3 := by ring
      _ = (3 + 2 * sqrt 3) ^ 3 := by rw [M_cm_sq]
      _ = 3 * sqrt 3 * (2 + sqrt 3) ^ 3 := by ring_nf; rw [sq3_4, sq3_3, sq3]; ring
  have hprod : (M_cm - 1) * (M_cm + 3) ^ 3 * ((3 - M_cm) ^ 3 * (M_cm + 1)) =
      192 * sqrt 3 * (2 - sqrt 3) := by
    have : (M_cm - 1) * (M_cm + 3) ^ 3 * ((3 - M_cm) ^ 3 * (M_cm + 1)) =
        (M_cm ^ 2 - 1) * (9 - M_cm ^ 2) ^ 3 := by ring
    rw [this, M_cm_sq]; ring_nf; rw [sq3_4, sq3_3, sq3]; ring
  have hpow : (2 - sqrt 3) = (7 - 4 * sqrt 3) ^ 2 * (2 + sqrt 3) ^ 3 := by
    rw [show (7 - 4 * sqrt 3) ^ 2 = (2 - sqrt 3) ^ 4 by nlinarith [h3]]
    calc (2 - sqrt 3) = (2 - sqrt 3) * ((2 - sqrt 3) * (2 + sqrt 3)) ^ 3 := by
          rw [show (2 - sqrt 3) * (2 + sqrt 3) = 1 by nlinarith [h3]]; ring
      _ = (2 - sqrt 3) ^ 4 * (2 + sqrt 3) ^ 3 := by ring
  nlinarith [h6, hprod, hpow]

lemma m_minus_sub_m_plus : m_minus - m_plus = 2 * (3 - sqrt 3) / M_cm := by
  have hpos : 0 < m_minus - m_plus := by linarith [m_plus_lt_half, m_plus_add_m_minus]
  have hsq : (m_minus - m_plus) ^ 2 = (2 * (3 - sqrt 3) / M_cm) ^ 2 := by
    rw [show (m_minus - m_plus) ^ 2 = (m_plus + m_minus) ^ 2 - 4 * (m_plus * m_minus) by ring,
      m_plus_add_m_minus, m_plus_mul_m_minus]
    field_simp [M_cm_pos.ne']; rw [M_cm_sq]; nlinarith [sq3]
  have hrpos : 0 < 2 * (3 - sqrt 3) / M_cm :=
    div_pos (by linarith [show sqrt 3 < 3 by rw [sqrt_lt' (by norm_num)]; norm_num]) M_cm_pos
  nlinarith

/-- `K_ell m_- = √(3 + 2√3) * K_ell (1/2)` -/
theorem K_ell_m_minus : K_ell m_minus = M_cm * K_ell (1 / 2) := by
  have h := K_ell_cubic α_cm_mem.1 α_cm_mem.2; rwa [one_add_two_α_cm, cubicK_α_cm] at h

/-- `K_ell (1/2) = (3 / √(3 + 2√3)) * K_ell m_+` -/
theorem K_ell_half_eq_m_plus : K_ell (1 / 2) = M3_cm * K_ell m_plus := by
  have h := K_ell_cubic α3_cm_mem.1 α3_cm_mem.2; rwa [one_add_two_α3_cm, cubicL_α3_cm] at h

/-- `K_ell m_+ = (√(3 + 2√3) / 3) * K_ell (1/2)` -/
theorem K_ell_m_plus : K_ell m_plus = (M_cm / 3) * K_ell (1 / 2) := by
  have h := K_ell_half_eq_m_plus; unfold M3_cm at h
  field_simp [M_cm_pos.ne'] at h ⊢; linarith

/-- 補題2の主要帰結: `K_ell m_- = 3 * K_ell m_+` -/
theorem K_ell_m_minus_eq_three_m_plus : K_ell m_minus = 3 * K_ell m_plus := by
  rw [K_ell_m_minus, K_ell_m_plus]; ring

/-- `E_ell m_-` の `E_ell (1/2), K_ell (1/2)` 表示 -/
theorem E_ell_m_minus :
    E_ell m_minus = (3 / M_cm) * E_ell (1 / 2) - (2 * (1 - α_cm ^ 2) / M_cm) * K_ell (1 / 2) := by
  have h := E_ell_cubic α_cm_mem.1 α_cm_mem.2; rwa [one_add_two_α_cm, cubicK_α_cm] at h

/-- `E_ell (1/2)` の `E_ell m_+, K_ell m_+` 表示 -/
theorem E_ell_half_eq_m_plus :
    E_ell (1 / 2) = M_cm * E_ell m_plus - (2 * (1 - α3_cm ^ 2) / M3_cm) * K_ell m_plus := by
  have h := E_ell_cubic α3_cm_mem.1 α3_cm_mem.2
  rw [one_add_two_α3_cm, cubicL_α3_cm] at h
  rwa [show 3 / M3_cm = M_cm by unfold M3_cm; field_simp [M_cm_pos.ne']] at h

/-- `E_ell m_+` の `E_ell (1/2), K_ell (1/2)` 表示 -/
theorem E_ell_m_plus :
    E_ell m_plus =
      (M3_cm / 3) * E_ell (1 / 2) + (M_cm * (2 - sqrt 3) + 1) / 3 * K_ell (1 / 2) := by
  have hE := E_ell_half_eq_m_plus
  have h1a : 2 * (1 - α3_cm ^ 2) / 3 = 2 - sqrt 3 + M3_cm / 3 := by
    unfold α3_cm; nlinarith [M3_cm_sq]
  have hcoef : (2 * (1 - α3_cm ^ 2) / M3_cm) * (M_cm / 3) =
      (M_cm * (2 - sqrt 3) + 1) * (M_cm / 3) := by
    unfold M3_cm at h1a ⊢; field_simp [M_cm_pos.ne'] at h1a ⊢; nlinarith [h1a]
  rw [K_ell_m_plus, ← mul_assoc, hcoef] at hE
  unfold M3_cm; field_simp [M_cm_pos.ne']; linarith [hE]

end OMA.A337332.Sec3

namespace A337332Bridge

open Real OMA.A337332.Sec3

private lemma sq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sU0_eq : √(14 * √3 - 24) = (3 - √3) / M_cm := by
  have h3lt : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr_pos : 0 < (3 - √3) / M_cm := div_pos (sub_pos.mpr h3lt) M_cm_pos
  have h14_nn : 0 ≤ 14 * √3 - 24 := by
    have : (12 : ℝ) / 7 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  rw [Real.sqrt_eq_iff_eq_sq h14_nn hr_pos.le]
  field_simp [M_cm_pos.ne']
  rw [M_cm_sq]
  nlinarith [sq3]

private lemma sqrt_pref_eq : √(6 * √3 - 9) = M3_cm := by
  rw [← M3_cm_sq, Real.sqrt_sq M3_cm_pos.le]

private lemma sec2_m_minus_eq_sec3_m_plus :
    Sec2EllipticODE.m_minus (1 / 6) = OMA.A337332.Sec3.m_plus := by
  rw [Sec2EllipticODE.m_minus_one_sixth, sU0_eq]
  have hsum := m_plus_add_m_minus
  have hdiff := m_minus_sub_m_plus
  rw [mul_div_assoc] at hdiff
  linarith

theorem J2D_target_eq : A337332Sec1.J2D_target = √(72 + 42 * √3) / π := by
  have h1 : A337332Sec1.J2D_target =
      Sec2EllipticODE.I2D (1 / 48) + (1 / 12) * deriv Sec2EllipticODE.I2D (1 / 48) :=
    A337332Sec1.I2D_plus_deriv_eq_J2D.symm
  rw [h1, Sec2EllipticODE.I2D_combo_eq_R_combo, Sec2EllipticODE.R_combo_explicit]
  change (4 / π ^ 2) * √(6 * √3 - 9) *
      (((-2 - 2 * √3) + (-10 - (11 / 2) * √3) * √(14 * √3 - 24)) *
          K_ell (1 / 2) * K_ell (Sec2EllipticODE.m_minus (1 / 6)) +
        ((-18 + 12 * √3) / √(14 * √3 - 24)) *
          E_ell (1 / 2) * K_ell (Sec2EllipticODE.m_minus (1 / 6)) +
        (4 * √3 / √(14 * √3 - 24)) *
          K_ell (1 / 2) * E_ell (Sec2EllipticODE.m_minus (1 / 6))) =
    √(72 + 42 * √3) / π
  rw [sqrt_pref_eq, sec2_m_minus_eq_sec3_m_plus, sU0_eq, K_ell_m_plus, E_ell_m_plus]
  have h3lt : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3sub : (3 : ℝ) - √3 ≠ 0 := by linarith
  have hM : M_cm ≠ 0 := M_cm_pos.ne'
  have hT1 :
      M3_cm * (((-2 - 2 * √3) + (-10 - (11 / 2) * √3) * ((3 - √3) / M_cm)) *
          K_ell (1 / 2) * ((M_cm / 3) * K_ell (1 / 2))) =
        ((-2 - 2 * √3) + (-27 / 2 - (13 / 2) * √3) / M_cm) * K_ell (1 / 2) ^ 2 := by
    unfold M3_cm
    field_simp [hM]
    nlinarith [sq3]
  have hc2 : (-18 + 12 * √3) / (3 - √3) = 3 * √3 - 3 := by
    field_simp [h3sub]; nlinarith [sq3]
  have hc3 : 12 * √3 / (3 - √3) = 6 * (√3 + 1) := by
    field_simp [h3sub]; nlinarith [sq3]
  have hc3k : (√3 + 1) * (2 - √3) = √3 - 1 := by nlinarith [sq3]
  have hT2 :
      M3_cm * (((-18 + 12 * √3) / ((3 - √3) / M_cm)) *
          E_ell (1 / 2) * ((M_cm / 3) * K_ell (1 / 2))) =
        ((3 * √3 - 3) * M_cm) * (K_ell (1 / 2) * E_ell (1 / 2)) := by
    have hstep :
        M3_cm * (((-18 + 12 * √3) / ((3 - √3) / M_cm)) *
            E_ell (1 / 2) * ((M_cm / 3) * K_ell (1 / 2))) =
          (((-18 + 12 * √3) / (3 - √3)) * M_cm) * (K_ell (1 / 2) * E_ell (1 / 2)) := by
      unfold M3_cm; field_simp [hM, h3sub]
    rw [hstep, hc2]
  have hT3 :
      M3_cm * ((4 * √3 / ((3 - √3) / M_cm)) * K_ell (1 / 2) *
          ((M3_cm / 3) * E_ell (1 / 2) + (M_cm * (2 - √3) + 1) / 3 * K_ell (1 / 2))) =
        (6 * (√3 + 1) / M_cm) * (K_ell (1 / 2) * E_ell (1 / 2)) +
          (2 * (√3 - 1) * M_cm + (2 * √3 + 2)) * K_ell (1 / 2) ^ 2 := by
    have hstep :
        M3_cm * ((4 * √3 / ((3 - √3) / M_cm)) * K_ell (1 / 2) *
            ((M3_cm / 3) * E_ell (1 / 2) + (M_cm * (2 - √3) + 1) / 3 * K_ell (1 / 2))) =
          (12 * √3 / (3 - √3)) * K_ell (1 / 2) *
            ((1 / M_cm) * E_ell (1 / 2) + (M_cm * (2 - √3) + 1) / 3 * K_ell (1 / 2)) := by
      unfold M3_cm; field_simp [hM, h3sub]; ring
    rw [hstep, hc3]
    linear_combination 2 * M_cm * K_ell (1 / 2) ^ 2 * hc3k
  have hKE : (3 * √3 - 3) * M_cm + 6 * (√3 + 1) / M_cm = (15 + 9 * √3) / M_cm := by
    field_simp [hM]; ring_nf; rw [M_cm_sq]; nlinarith [sq3]
  have hKK :
      ((-2 - 2 * √3) + (-27 / 2 - (13 / 2) * √3) / M_cm) +
          (2 * (√3 - 1) * M_cm + (2 * √3 + 2)) =
        -(15 + 9 * √3) / (2 * M_cm) := by
    field_simp [hM]; ring_nf; rw [M_cm_sq]; nlinarith [sq3]
  have halg :
      M3_cm *
        (((-2 - 2 * √3) + (-10 - (11 / 2) * √3) * ((3 - √3) / M_cm)) *
            K_ell (1 / 2) * ((M_cm / 3) * K_ell (1 / 2)) +
          ((-18 + 12 * √3) / ((3 - √3) / M_cm)) *
            E_ell (1 / 2) * ((M_cm / 3) * K_ell (1 / 2)) +
          (4 * √3 / ((3 - √3) / M_cm)) *
            K_ell (1 / 2) *
            ((M3_cm / 3) * E_ell (1 / 2) + (M_cm * (2 - √3) + 1) / 3 * K_ell (1 / 2))) =
      ((15 + 9 * √3) / (2 * M_cm)) * (K_ell (1 / 2) * (2 * E_ell (1 / 2) - K_ell (1 / 2))) := by
    rw [mul_add, mul_add, hT1, hT2, hT3]
    linear_combination hKE * (K_ell (1 / 2) * E_ell (1 / 2)) + hKK * K_ell (1 / 2) ^ 2
  have hrad : √(72 + 42 * √3) = (15 + 9 * √3) / M_cm := by
    have hr_pos : 0 < (15 + 9 * √3) / M_cm := div_pos (by positivity) M_cm_pos
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hr_pos.le]
    field_simp [hM]
    rw [M_cm_sq]
    nlinarith [sq3]
  rw [mul_assoc (4 / π ^ 2), halg, legendre_half, hrad]
  field_simp [hM, Real.pi_ne_zero]
  ring

end A337332Bridge

theorem OMA.solution : type_of% @OMA.S_oeis_a337332_c2.main :=
  A337332Sec1.tendsto_main_of_J2D A337332Bridge.J2D_target_eq
