import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Tie-free extraction of the sharp logarithmic window and 6/5 tie band

Given that both the Gaussian–Poisson master descent and master ascent criteria
fail at `(h, l)` with `50 ≤ h`, `12 ≤ l`, `2 * h + 1 < 2 * l ^ 2`, and
`3 * l < 5 * (2 * h + 1)`, proves `tie_log_window` and `tie_band` with constant `6/5`.
-/

namespace SharpWindowExtract

open Finset Real

/-- For `x ≥ 0`, `x^4 / 24 ≤ exp x`. -/
lemma pow4_div_24_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 4 / 24 ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one] at h
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  norm_num at h
  linarith

/-- For `x ≥ 0`, `x^6 / 720 ≤ exp x`. -/
lemma pow6_div_720_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 6 / 720 ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one] at h
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by positivity
  norm_num at h
  linarith

/-- For `0 ≤ x < 1`, `log (1 - x) ≤ -x - x^2 / 2 - x^3 / 3`. -/
lemma log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => -t - t ^ 2 / 2 - t ^ 3 / 3 - log (1 - t)
  have hf_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (t ^ 3 / (1 - t)) t := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have d0 : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2 - s ^ 3 / 3) (-1 - t - t ^ 2) t := by
      have a := (hasDerivAt_id t).neg
      have b := (hasDerivAt_pow 2 t).div_const 2
      have c := (hasDerivAt_pow 3 t).div_const 3
      have h : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2 - s ^ 3 / 3)
          (-1 - (2 : ℕ) * t ^ (2 - 1) / 2 - (3 : ℕ) * t ^ (3 - 1) / 3) t := (a.sub b).sub c
      convert h using 1; norm_num
    have d1 : HasDerivAt (fun s => log (1 - s)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1
      simpa using (show HasDerivAt (fun s => log (1 - s)) ((0 - 1) / (1 - t)) t from h)
    have h := (show HasDerivAt f ((-1 - t - t ^ 2) - (-1 / (1 - t))) t from d0.sub d1)
    convert h using 1
    field_simp [h1] <;> ring
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ico] at ht
      exact (hf_deriv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ico] at ht
      rw [(hf_deriv t ⟨ht.1.le, ht.2⟩).deriv]
      exact div_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.2])
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-- For `0 ≤ x ≤ 1/3`, `-x - x^2 / 2 - x^3 / 2 ≤ log (1 - x)`. -/
lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    -x - x ^ 2 / 2 - x ^ 3 / 2 ≤ log (1 - x) := by
  let f : ℝ → ℝ := fun t => log (1 - t) + t + t ^ 2 / 2 + t ^ 3 / 2
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt f (t ^ 2 * (1 - 3 * t) / (2 * (1 - t))) t := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have d1 : HasDerivAt (fun s => log (1 - s)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1
      simpa using (show HasDerivAt (fun s => log (1 - s)) ((0 - 1) / (1 - t)) t from h)
    have d2a := hasDerivAt_id t
    have d2b := (hasDerivAt_pow 2 t).div_const 2
    have d2c := (hasDerivAt_pow 3 t).div_const 2
    have h : HasDerivAt f
        (-1 / (1 - t) + 1 + (2 : ℕ) * t ^ (2 - 1) / 2 + (3 : ℕ) * t ^ (3 - 1) / 2) t :=
      ((d1.add d2a).add d2b).add d2c
    convert h using 1
    norm_num; field_simp [h1] <;> ring
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hf_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hf_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.2])) (by linarith [ht.2])
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-- For `0 ≤ x`, `x - x^2 / 2 ≤ log (1 + x)` and `log (1 + x) ≤ x - x^2 / 2 + x^3 / 3`. -/
lemma log_one_add_ge {x : ℝ} (hx0 : 0 ≤ x) : x - x ^ 2 / 2 ≤ log (1 + x) := by
  let f : ℝ → ℝ := fun t => log (1 + t) - (t - t ^ 2 / 2)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have d1 : HasDerivAt (fun s => log (1 + s)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1
      simpa using (show HasDerivAt (fun s => log (1 + s)) ((0 + 1) / (1 + t)) t from h)
    have d2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have h : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - (2 : ℕ) * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1; norm_num
    have h : HasDerivAt f (1 / (1 + t) - (1 - t)) t := d1.sub d2
    convert h using 1
    field_simp [h1] <;> ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      exact (hf_deriv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hf_deriv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).deriv]
      exact div_nonneg (sq_nonneg t) (by linarith [Set.mem_Ioi.mp ht])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

lemma log_one_add_le {x : ℝ} (hx0 : 0 ≤ x) : log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - log (1 + t)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have d1 : HasDerivAt (fun s => log (1 + s)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1
      simpa using (show HasDerivAt (fun s => log (1 + s)) ((0 + 1) / (1 + t)) t from h)
    have d2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3)
          (1 - (2 : ℕ) * t ^ (2 - 1) / 2 + (3 : ℕ) * t ^ (3 - 1) / 3) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)
      convert h using 1; norm_num
    have h : HasDerivAt f ((1 - t + t ^ 2) - 1 / (1 + t)) t := d2.sub d1
    convert h using 1
    field_simp [h1] <;> ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      exact (hf_deriv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hf_deriv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).deriv]
      exact div_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le 3) (by linarith [Set.mem_Ioi.mp ht])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-! ## Section 6: Clean Closed-Form Band, Log Window, and Uniqueness -/

/-- Bounds on the log-prefactor `P(n, l)` for `n = k + 1 ≥ 101` and `1 ≤ l`. -/
private lemma log_pref_bounds {n l : ℝ} (hn : 101 ≤ n) (hl : 12 ≤ l) :
    let P := l * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
        1 / 2 * log ((n + 1) / n)
    1 / (2 * n) + l / (8 * n ^ 2) - 1 / (4 * n ^ 2) - l / (2 * (n + 1) ^ 3) ≤ P ∧
    P ≤ 1 / (2 * n) + l / (8 * n ^ 2) - 1 / (4 * n ^ 2) + 5 * l / (16 * n ^ 3) + 1 / (6 * n ^ 3) := by
  intro P
  have h1_hi := log_one_sub_le (x := 1 / (n + 1)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
  have h1_lo := log_one_sub_ge (x := 1 / (n + 1)) (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have h2_hi := log_one_sub_le (x := 1 / (2 * n)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
  have h2_lo := log_one_sub_ge (x := 1 / (2 * n)) (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have h3_lo := log_one_add_ge (x := 1 / n) (by positivity)
  have h3_hi := log_one_add_le (x := 1 / n) (by positivity)
  have hratio : (n + 1) / n = 1 + 1 / n := by field_simp [show n ≠ 0 by linarith]
  have halg : -(1 / (n + 1)) - (1 / (n + 1)) ^ 2 / 2 + 1 / (2 * (n + 1)) +
      (1 / (2 * n) + (1 / (2 * n)) ^ 2 / 2) =
      1 / (8 * n ^ 2) + 1 / (2 * n * (n + 1) ^ 2) := by
    field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith] <;> ring
  constructor
  · have hlin : 1 / (8 * n ^ 2) - 1 / (2 * (n + 1) ^ 3) ≤
        log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n)) := by
      have hpos : 0 ≤ 1 / (2 * n * (n + 1) ^ 2) + (1 / (2 * n)) ^ 3 / 3 := by positivity
      have hrew : (1 / (n + 1)) ^ 3 / 2 = 1 / (2 * (n + 1) ^ 3) := by
        field_simp [show n + 1 ≠ 0 by linarith] <;> ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (by linarith : 0 ≤ l)
    have hdist : l * (1 / (8 * n ^ 2) - 1 / (2 * (n + 1) ^ 3)) =
        l / (8 * n ^ 2) - l / (2 * (n + 1) ^ 3) := by ring
    have hsq : 1 / 2 * (1 / n - (1 / n) ^ 2 / 2) = 1 / (2 * n) - 1 / (4 * n ^ 2) := by ring
    dsimp only [P]; rw [hratio]; linarith
  · have hlin : log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n)) ≤
        1 / (8 * n ^ 2) + 5 / (16 * n ^ 3) := by
      have hcube : 1 / (2 * n * (n + 1) ^ 2) - (1 / (n + 1)) ^ 3 / 3 + (1 / (2 * n)) ^ 3 / 2 ≤
          5 / (16 * n ^ 3) := by
        have hrew : 1 / (2 * n * (n + 1) ^ 2) - (1 / (n + 1)) ^ 3 / 3 + (1 / (2 * n)) ^ 3 / 2 =
            1 / (2 * n * (n + 1) ^ 2) - 1 / (3 * (n + 1) ^ 3) + 1 / (16 * n ^ 3) := by
          field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith] <;> ring
        rw [hrew]
        have h1 : 1 / (2 * n * (n + 1) ^ 2) - 1 / (3 * (n + 1) ^ 3) ≤ 1 / (4 * n ^ 3) := by
          have hsub : 1 / (2 * n * (n + 1) ^ 2) - 1 / (3 * (n + 1) ^ 3) =
              (n + 3) / (6 * n * (n + 1) ^ 3) := by
            field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith] <;> ring
          rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
          have hcub : n ^ 3 ≤ (n + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          have hlin' : 4 * (n + 3) ≤ 6 * n := by linarith
          calc (n + 3) * (4 * n ^ 3) = (4 * (n + 3)) * n ^ 3 := by ring
            _ ≤ (6 * n) * (n + 1) ^ 3 := mul_le_mul hlin' hcub (by positivity) (by positivity)
            _ = 1 * (6 * n * (n + 1) ^ 3) := by ring
        have hadd : 1 / (4 * n ^ 3) + 1 / (16 * n ^ 3) = 5 / (16 * n ^ 3) := by
          field_simp [show n ≠ 0 by linarith] <;> ring
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (by linarith : 0 ≤ l)
    have hdist : l * (1 / (8 * n ^ 2) + 5 / (16 * n ^ 3)) =
        l / (8 * n ^ 2) + 5 * l / (16 * n ^ 3) := by ring
    have hsq : 1 / 2 * (1 / n - (1 / n) ^ 2 / 2 + (1 / n) ^ 3 / 3) =
        1 / (2 * n) - 1 / (4 * n ^ 2) + 1 / (6 * n ^ 3) := by ring
    dsimp only [P]; rw [hratio]; linarith

/-- Helper: `((k + 1) / (2k + 1))^l` is tiny when `k + 1 < 2 l^2`. -/
private lemma extraN_le_of_le30 {h l : ℕ} (hh : 50 ≤ h) (hl : 12 ≤ l) (hlo : 2 * h + 1 < 2 * l ^ 2) :
    (((2 * (h : ℝ) + 1) / (4 * (h : ℝ) + 1)) ^ l) ≤ 1 / (4 * (2 * (h : ℝ) + 1)) := by
  let n : ℝ := 2 * (h : ℝ) + 1
  have hn101 : 101 ≤ n := by
    have : (50 : ℝ) ≤ h := by exact_mod_cast hh
    unfold n; linarith
  have hbase : n / (2 * n - 1) ≤ 101 / 201 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hpow_nat : ∀ m : ℕ, 12 ≤ m → (101 / 201 : ℝ) ^ m * (2 * (m : ℝ) ^ 2) ≤ 1 / 4 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hmR : (12 : ℝ) ≤ m := by exact_mod_cast hm
      have hrat : (101 / 201 : ℝ) * (((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 2) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by positivity)]
        nlinarith
      rw [pow_succ, Nat.cast_succ]
      calc (101 / 201 : ℝ) ^ m * (101 / 201) * (2 * ((m : ℝ) + 1) ^ 2)
          = ((101 / 201 : ℝ) ^ m * (2 * (m : ℝ) ^ 2)) *
              ((101 / 201 : ℝ) * (((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 2)) := by
            field_simp [show (m : ℝ) ≠ 0 by linarith] <;> ring
        _ ≤ (1 / 4) * 1 := mul_le_mul ih hrat (by positivity) (by norm_num)
        _ = 1 / 4 := mul_one _
  have h1 : (n / (2 * n - 1)) ^ l ≤ (101 / 201 : ℝ) ^ l :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hbase l
  have hn_lt : n < 2 * (l : ℝ) ^ 2 := by
    unfold n; exact_mod_cast hlo
  have h2 := hpow_nat l hl
  rw [show 4 * (h : ℝ) + 1 = 2 * n - 1 by unfold n; ring]
  rw [le_div_iff₀ (by positivity)]
  calc (n / (2 * n - 1)) ^ l * (4 * n)
      ≤ (101 / 201 : ℝ) ^ l * (4 * (2 * (l : ℝ) ^ 2)) := by
        apply mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 4 * ((101 / 201 : ℝ) ^ l * (2 * (l : ℝ) ^ 2)) := by ring
    _ ≤ 1 := by linarith

private lemma extraN_le_of_ge31 {h l : ℕ} (hh : 50 ≤ h) (hl : 31 ≤ l) (hlo : 2 * h + 1 < 2 * l ^ 2) :
    (((2 * (h : ℝ) + 1) / (4 * (h : ℝ) + 1)) ^ l) ≤ 1 / (1000 * (2 * (h : ℝ) + 1)) := by
  let n : ℝ := 2 * (h : ℝ) + 1
  have hn101 : 101 ≤ n := by
    have : (50 : ℝ) ≤ h := by exact_mod_cast hh
    unfold n; linarith
  have hbase : n / (2 * n - 1) ≤ 101 / 201 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hpow_nat : ∀ m : ℕ, 31 ≤ m → (101 / 201 : ℝ) ^ m * (2 * (m : ℝ) ^ 2) ≤ 1 / 1000 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hmR : (31 : ℝ) ≤ m := by exact_mod_cast hm
      have hrat : (101 / 201 : ℝ) * (((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 2) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith
      rw [pow_succ, Nat.cast_succ]
      calc (101 / 201 : ℝ) ^ m * (101 / 201) * (2 * ((m : ℝ) + 1) ^ 2)
          = ((101 / 201 : ℝ) ^ m * (2 * (m : ℝ) ^ 2)) *
              ((101 / 201 : ℝ) * (((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 2)) := by
            field_simp [show (m : ℝ) ≠ 0 by linarith] <;> ring
        _ ≤ (1 / 1000) * 1 := mul_le_mul ih hrat (by positivity) (by norm_num)
        _ = 1 / 1000 := mul_one _
  have h1 : (n / (2 * n - 1)) ^ l ≤ (101 / 201 : ℝ) ^ l :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hbase l
  have hn_lt : n < 2 * (l : ℝ) ^ 2 := by unfold n; exact_mod_cast hlo
  have h2 := hpow_nat l hl
  rw [show 4 * (h : ℝ) + 1 = 2 * n - 1 by unfold n; ring, le_div_iff₀ (by positivity)]
  calc (n / (2 * n - 1)) ^ l * (1000 * n)
      ≤ (101 / 201 : ℝ) ^ l * (1000 * (2 * (l : ℝ) ^ 2)) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 1000 * ((101 / 201 : ℝ) ^ l * (2 * (l : ℝ) ^ 2)) := by ring
    _ ≤ 1 := by linarith

private lemma div_mul_inv (a b x : ℝ) : a / (b * x) = (a / b) * x⁻¹ := by
  rw [div_mul_eq_div_div, div_eq_mul_inv]

private lemma div_mul_inv2 (a b x y : ℝ) : a / (b * x * y) = (a / b) * (x * y)⁻¹ := by
  rw [mul_assoc, div_mul_eq_div_div, div_eq_mul_inv]

private lemma log_window_bounds_l {n l : ℝ} (hn : 101 ≤ n) (hl_pos : 0 < l)
    (hw_lo : π ^ 2 * n < 2 * l * log (9 * n))
    (hw_hi : 2 * l * log (6 * n) < π ^ 2 * (n + 1)) :
    73 ≤ l ∧ l ≤ (8 / 10 : ℝ) * n := by
  have hpi2_lo : (9.869 : ℝ) < π ^ 2 := by nlinarith only [pi_gt_d4, pi_pos]
  have hpi2_hi : π ^ 2 < (9.87 : ℝ) := by nlinarith only [pi_lt_d4, pi_pos]
  constructor
  · have hlog9 : log (9 * n) ≤ (6.82 / 101) * n := by
      have hex : (909 : ℝ) ≤ exp 6.82 := by
        have h1 : (2.71828 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
        have h6 : exp 6.82 = (exp 1) ^ 6 * exp (41 / 50) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
        have hf : (226 / 100 : ℝ) ≤ exp (41 / 50 : ℝ) := by
          have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 41 / 50 by norm_num) 5
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            Nat.cast_one, pow_zero, pow_one] at this
          norm_num at this; linarith
        have hp6 : (2.71828 : ℝ) ^ 6 ≤ (exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
        rw [h6]
        calc (909 : ℝ) ≤ (2.71828 : ℝ) ^ 6 * (226 / 100) := by norm_num
          _ ≤ (exp 1) ^ 6 * exp (41 / 50) :=
            mul_le_mul hp6 hf (by norm_num) (by positivity)
      rw [show 9 * n = 909 * (n / 101) by ring, log_mul (by norm_num) (by positivity)]
      have h1 := log_le_sub_one_of_pos (show 0 < n / 101 by positivity)
      have h2 : log 909 ≤ 6.82 := by rw [← exp_le_exp, exp_log (by norm_num)]; exact hex
      linarith [show n / 101 - 1 = (n - 101) / 101 by ring]
    have hlt : π ^ 2 * n < 2 * l * ((6.82 / 101) * n) :=
      hw_lo.trans_le (mul_le_mul_of_nonneg_left hlog9 (by positivity))
    have hcancel : π ^ 2 < 2 * l * (6.82 / 101) := by nlinarith only [hlt, hn]
    linarith
  · have hlog6 : (6.4 : ℝ) ≤ log (6 * n) := by
      have hex : exp 6.4 ≤ 606 := by
        have h1 : exp 1 < (2.7183 : ℝ) := by linarith [exp_one_lt_d9]
        have h6 : exp 6.4 = (exp 1) ^ 6 * exp (2 / 5) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
        have h25 : exp (2 / 5 : ℝ) ≤ 3 / 2 := by
          have hpow : (exp (2 / 5 : ℝ)) ^ 5 < (3 / 2 : ℝ) ^ 5 := by
            rw [← Real.exp_nat_mul, show (5 : ℕ) * (2 / 5 : ℝ) = 2 by norm_num]
            have h2 : exp 2 = (exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
            rw [h2]
            calc (exp 1) ^ 2 < (2.7183 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (exp_pos 1).le (by decide)
              _ < (3 / 2 : ℝ) ^ 5 := by norm_num
          exact le_of_lt (lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow)
        rw [h6]
        have hpow6 : (exp 1) ^ 6 ≤ (2.7183 : ℝ) ^ 6 := pow_le_pow_left₀ (exp_pos 1).le h1.le 6
        calc (exp 1) ^ 6 * exp (2 / 5) ≤ (2.7183 : ℝ) ^ 6 * (3 / 2) :=
              mul_le_mul hpow6 h25 (exp_pos _).le (by positivity)
          _ ≤ 606 := by norm_num
      have h606 : (606 : ℝ) ≤ 6 * n := by linarith
      rw [← exp_le_exp, exp_log (by positivity)]; linarith
    have hlt : 2 * l * 6.4 < π ^ 2 * (n + 1) :=
      (mul_le_mul_of_nonneg_left hlog6 (by positivity)).trans_lt hw_hi
    have hpi_n : π ^ 2 * (n + 1) < 9.87 * (n + 1) :=
      mul_lt_mul_of_pos_right hpi2_hi (by linarith)
    linarith

private lemma tie_log_window_lo_log_ineq {h l : ℕ} {n β0 β1 : ℝ}
    (hh : 50 ≤ h) (hl : 12 ≤ l) (hlo : 2 * h + 1 < 2 * l ^ 2)
    (hn_eq : n = 2 * (h : ℝ) + 1) (hβ0_eq : β0 = π ^ 2 * n / (2 * (l : ℝ)))
    (hn101 : 101 ≤ n) (hl12 : (12 : ℝ) ≤ l) (hpi2_lo : (9.869 : ℝ) < π ^ 2)
    (_hβ0_gt : (2.9 : ℝ) < β0)
    (hP_pos_lo : 1 / (2 * n) - 1 / (4 * n ^ 2) ≤
      (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
        1 / 2 * log ((n + 1) / n))
    (he0 : exp (-β0) ≤ 1 / (9 * n)) (he1 : exp (-β1) ≤ exp (-β0))
    (he3 : exp (-3 * β0) ≤ 1 / 100) :
    log (1 + (n / (2 * n - 1)) ^ l) + log (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
      (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
        1 / 2 * log ((n + 1) / n) +
        log (1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * (l : ℝ))) := by
  have h2n1 : 0 < 2 * n - 1 := by linarith
  have hpos_e3 : 0 < 1 - exp (-3 * β0) := by linarith
  have h1 : log (1 + (n / (2 * n - 1)) ^ l) ≤ (n / (2 * n - 1)) ^ l := by
    linarith [log_le_sub_one_of_pos (show 0 < 1 + (n / (2 * n - 1)) ^ l by positivity)]
  have h2 : log (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) ≤
      2 * exp (-β0) / (1 - exp (-3 * β0)) := by
    linarith [log_le_sub_one_of_pos (show 0 < 1 + 2 * exp (-β0) / (1 - exp (-3 * β0)) by positivity)]
  have hu_le : 2 * exp (-β1) + 4 / (5 * (n + 1) * (l : ℝ)) ≤ 1 / 3 := by
    have : 2 * exp (-β1) ≤ 2 / (9 * 101) := by
      have : 1 / (9 * n) ≤ 1 / (9 * 101) := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have : 4 / (5 * (n + 1) * (l : ℝ)) ≤ 4 / (5 * 102 * 12) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hn101, hl12]
    linarith
  have h3 : -(2 * exp (-β1) + 4 / (5 * (n + 1) * (l : ℝ))) -
      (2 * exp (-β1) + 4 / (5 * (n + 1) * (l : ℝ))) ^ 2 ≤
      log (1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * (l : ℝ))) := by
    let u := 2 * exp (-β1) + 4 / (5 * (n + 1) * (l : ℝ))
    have hu0 : 0 ≤ u := by positivity
    have hg := log_one_sub_ge (x := u) hu0 hu_le
    have hcu : u ^ 3 ≤ u ^ 2 := by nlinarith only [hu0, hu_le]
    rw [show 1 - u = 1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * (l : ℝ)) by unfold u; ring] at hg
    linarith
  have hsq_tiny : (2 * exp (-β1) + 4 / (5 * (n + 1) * (l : ℝ))) ^ 2 ≤ 1 / (100 * n) := by
    have hA : 2 * exp (-β1) + 4 / (5 * (n + 1) * (l : ℝ)) ≤ 1 / (3 * n) := by
      have hqA : 4 / (5 * (n + 1) * (l : ℝ)) ≤ 1 / (15 * n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl12]
      have he1' : 2 * exp (-β1) ≤ 2 / (9 * n) := by
        linarith [show 2 * (1 / (9 * n)) = 2 / (9 * n) by ring]
      have hsumA : 2 / (9 * n) + 1 / (15 * n) ≤ 1 / (3 * n) := by
        have hposn : 0 < n⁻¹ := by positivity
        simp only [div_mul_inv]; linarith
      linarith
    have hB : (2 * exp (-β1) + 4 / (5 * (n + 1) * (l : ℝ))) ^ 2 ≤ (1 / (3 * n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA 2
    have hC : (1 / (3 * n)) ^ 2 ≤ 1 / (100 * n) := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hn101]
    linarith
  have h4 : 1 / (4 * n ^ 2) ≤ 1 / (400 * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101]
  have hposn : 0 < n⁻¹ := by positivity
  by_cases hl30 : l ≤ 30
  · have hl30R : (l : ℝ) ≤ 30 := by exact_mod_cast hl30
    have he_tiny : exp (-β0) ≤ 1 / (100 * n) := by
      have h16 : 100 * n ≤ exp β0 := by
        have hbn : (3 / 20 : ℝ) * n ≤ β0 := by
          rw [hβ0_eq, le_div_iff₀ (by positivity)]
          have h1 : (9.869 : ℝ) * n < π ^ 2 * n := mul_lt_mul_of_pos_right hpi2_lo (by linarith)
          nlinarith only [h1, hl30R, hn101]
        have h6e := pow6_div_720_le_exp (show (0 : ℝ) ≤ β0 by linarith)
        have hpow : ((3 / 20 : ℝ) * n) ^ 6 / 720 ≤ β0 ^ 6 / 720 := by gcongr
        have hn5 : (101 : ℝ) ^ 5 ≤ n ^ 5 := pow_le_pow_left₀ (by norm_num) hn101 5
        have h100' : (100 : ℝ) ≤ (3 / 20 : ℝ) ^ 6 / 720 * n ^ 5 := by
          linarith [show (100 : ℝ) ≤ (3 / 20 : ℝ) ^ 6 / 720 * 101 ^ 5 by norm_num]
        have h100 : 100 * n ≤ ((3 / 20 : ℝ) * n) ^ 6 / 720 := by
          have := mul_le_mul_of_nonneg_right h100' (show (0 : ℝ) ≤ n by linarith)
          linarith [show (3 / 20 : ℝ) ^ 6 / 720 * n ^ 5 * n = ((3 / 20 : ℝ) * n) ^ 6 / 720 by ring]
        linarith
      rw [exp_neg, one_div]; exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h16
    have hfrac : 2 * exp (-β0) / (1 - exp (-3 * β0)) ≤ 3 / (100 * n) := by
      rw [div_le_iff₀ hpos_e3]
      have h99 : (99 / 100 : ℝ) ≤ 1 - exp (-3 * β0) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h99 (show (0 : ℝ) ≤ 3 / (100 * n) by positivity)
      have hcoef : 2 * (1 / (100 * n)) ≤ 3 / (100 * n) * (99 / 100) := by
        simp only [div_mul_inv]; linarith
      linarith
    have he1' : 2 * exp (-β1) ≤ 2 / (100 * n) := by
      linarith [show 2 * (1 / (100 * n)) = 2 / (100 * n) by ring]
    have hq : 4 / (5 * (n + 1) * (l : ℝ)) ≤ 7 / (100 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl12]
    have hexN : (n / (2 * n - 1)) ^ l ≤ 25 / (100 * n) := by
      have := extraN_le_of_le30 hh hl hlo
      rw [hn_eq.symm, show 4 * (h : ℝ) + 1 = 2 * n - 1 by rw [hn_eq]; ring] at this
      have heq : 1 / (4 * n) = 25 / (100 * n) := by simp only [div_mul_inv]; ring
      linarith
    have hbudget : 25 / (100 * n) + 3 / (100 * n) + 2 / (100 * n) + 7 / (100 * n) +
        1 / (100 * n) + 1 / (400 * n) < 1 / (2 * n) := by
      simp only [div_mul_inv]; linarith
    linarith only [hP_pos_lo, h1, h2, h3, hsq_tiny, h4, hfrac, he1', hq, hexN, hbudget]
  · have hl31 : 31 ≤ l := by omega
    have hl31R : (31 : ℝ) ≤ l := by exact_mod_cast hl31
    have hfrac : 2 * exp (-β0) / (1 - exp (-3 * β0)) ≤ 225 / (1000 * n) := by
      rw [div_le_iff₀ hpos_e3]
      have h99 : (99 / 100 : ℝ) ≤ 1 - exp (-3 * β0) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h99 (show (0 : ℝ) ≤ 225 / (1000 * n) by positivity)
      have hcoef : 2 * (1 / (9 * n)) ≤ 225 / (1000 * n) * (99 / 100) := by
        simp only [div_mul_inv]; linarith
      linarith
    have he1' : 2 * exp (-β1) ≤ 223 / (1000 * n) := by
      have hcoef : 2 * (1 / (9 * n)) ≤ 223 / (1000 * n) := by simp only [div_mul_inv]; linarith
      linarith
    have hq : 4 / (5 * (n + 1) * (l : ℝ)) ≤ 3 / (100 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl31R]
    have hexN : (n / (2 * n - 1)) ^ l ≤ 1 / (1000 * n) := by
      have := extraN_le_of_ge31 hh hl31 hlo
      rw [hn_eq.symm, show 4 * (h : ℝ) + 1 = 2 * n - 1 by rw [hn_eq]; ring] at this
      exact this
    have hbudget : 1 / (1000 * n) + 225 / (1000 * n) + 223 / (1000 * n) + 3 / (100 * n) +
        1 / (100 * n) + 1 / (400 * n) < 1 / (2 * n) := by
      simp only [div_mul_inv]; linarith
    linarith only [hP_pos_lo, h1, h2, h3, hsq_tiny, h4, hfrac, he1', hq, hexN, hbudget]

private lemma tie_log_window_lo (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l)
    (hlo : 2 * h + 1 < 2 * l ^ 2) (hhi : 3 * l < 5 * (2 * h + 1))
    (hndesc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
        (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ))))) :
    π ^ 2 * (2 * (h : ℝ) + 1) < 2 * (l : ℝ) * log (9 * (2 * (h : ℝ) + 1)) := by
  let k : ℝ := 2 * (h : ℝ)
  let n : ℝ := k + 1
  let β0 := π ^ 2 * n / (2 * (l : ℝ))
  let β1 := π ^ 2 * (n + 1) / (2 * (l : ℝ))
  have hβ1_eq : π ^ 2 * (2 * (h : ℝ) + 2) / (2 * (l : ℝ)) = β1 := by unfold β1 n k; ring
  have hn101 : 101 ≤ n := by
    have : (50 : ℝ) ≤ h := by exact_mod_cast hh
    unfold n k; linarith
  have hl12 : (12 : ℝ) ≤ l := by exact_mod_cast hl
  have hpi2_lo : (9.869 : ℝ) < π ^ 2 := by nlinarith only [pi_gt_d4, pi_pos]
  have hhiR : 3 * (l : ℝ) < 5 * n := by unfold n k; exact_mod_cast hhi
  have hβ0_gt : (2.9 : ℝ) < β0 := by
    unfold β0; rw [lt_div_iff₀ (by positivity)]
    have : (9.869 : ℝ) * n < π ^ 2 * n := mul_lt_mul_of_pos_right hpi2_lo (by linarith)
    linarith
  have hβ1_gt : β0 < β1 := by
    unfold β0 β1; rw [div_lt_div_iff_of_pos_right (by positivity)]
    have : 0 < π ^ 2 := by linarith
    linarith
  have hP := log_pref_bounds hn101 hl12
  have h1m2n : 0 < 1 - 1 / (2 * n) := by
    have : 1 / (2 * n) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1mn1 : 0 < 1 - 1 / (n + 1) := by
    have : 1 / (n + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hP_pos_lo : 1 / (2 * n) - 1 / (4 * n ^ 2) ≤
      (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
        1 / 2 * log ((n + 1) / n) := by
    have : (l : ℝ) / (2 * (n + 1) ^ 3) ≤ (l : ℝ) / (8 * n ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : 8 * n ^ 2 ≤ 2 * (n + 1) ^ 3 := by
        have h1 : 4 ≤ n + 1 := by linarith
        have h2 : n ^ 2 ≤ (n + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith only [h1, h2]
      nlinarith only [h8, hl12]
    linarith [hP.1]
  by_contra hle
  push Not at hle
  have hβ0_ge : log (9 * n) ≤ β0 := by
    unfold β0; rw [le_div_iff₀ (by positivity), mul_comm]; exact hle
  have he0 : exp (-β0) ≤ 1 / (9 * n) := by
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
      (by simpa [exp_log (show 0 < 9 * n by positivity)] using exp_le_exp.mpr hβ0_ge)
  have he1 : exp (-β1) ≤ exp (-β0) := exp_le_exp.mpr (by linarith)
  have he3 : exp (-3 * β0) ≤ 1 / 100 := by
    have : exp (-3 * β0) ≤ exp (-8) := exp_le_exp.mpr (by linarith)
    have h8 : (100 : ℝ) ≤ exp 8 := by
      have := pow4_div_24_le_exp (show (0 : ℝ) ≤ 8 by norm_num)
      linarith [show (100 : ℝ) ≤ 8 ^ 4 / 24 by norm_num]
    have hinv : exp (-8 : ℝ) ≤ 1 / 100 := by
      rw [exp_neg, one_div]; exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr h8
    linarith
  have hdesc : (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
        (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
      (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
        (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ))) := by
    have hfac1_pos : 0 < 1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * (l : ℝ)) := by
      have : 2 * exp (-β1) ≤ 2 / (9 * 101) := by
        have : 1 / (9 * n) ≤ 1 / (9 * 101) := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have : 4 / (5 * (n + 1) * (l : ℝ)) ≤ 4 / (5 * 102 * 12) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hn101, hl12]
      linarith
    have hlog_lhs_lt_rhs :=
      tie_log_window_lo_log_ineq hh hl hlo rfl rfl hn101 hl12 hpi2_lo hβ0_gt hP_pos_lo he0 he1 he3
    rw [show 2 * k + 2 = 2 * n by unfold n; ring, show k + 1 = n from rfl,
        show k + 2 = n + 1 by unfold n; ring, show 2 * k + 1 = 2 * n - 1 by unfold n; ring]
    have h2n1 : 0 < 2 * n - 1 := by linarith
    have hpos_e3 : 0 < 1 - exp (-3 * β0) := by linarith
    have hposL : 0 < (1 - 1 / (2 * n)) ^ l * (1 + (n / (2 * n - 1)) ^ l) *
        (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) := by positivity
    have hposR : 0 < (1 - 1 / (n + 1)) ^ l * exp ((l : ℝ) / (2 * (n + 1))) *
        Real.sqrt ((n + 1) / n) * (1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * (l : ℝ))) := by positivity
    rw [← log_lt_log_iff hposL hposR]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp, log_sqrt (by positivity)]
    have hmul : (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) =
        (l : ℝ) * log (1 - 1 / (n + 1)) + (l : ℝ) / (2 * (n + 1)) - (l : ℝ) * log (1 - 1 / (2 * n)) := by ring
    linarith [hlog_lhs_lt_rhs, hmul]
  exact hndesc_in (by dsimp only; rw [hβ1_eq]; exact hdesc)

private lemma tie_log_window_hi (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l)
    (hhi : 3 * l < 5 * (2 * h + 1))
    (hnasc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
        (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ))))) :
    2 * (l : ℝ) * log (6 * (2 * (h : ℝ) + 1)) < π ^ 2 * (2 * (h : ℝ) + 2) := by
  let k : ℝ := 2 * (h : ℝ)
  let n : ℝ := k + 1
  let β0 := π ^ 2 * n / (2 * (l : ℝ))
  let β1 := π ^ 2 * (n + 1) / (2 * (l : ℝ))
  have hβ1_eq : π ^ 2 * (2 * (h : ℝ) + 2) / (2 * (l : ℝ)) = β1 := by unfold β1 n k; ring
  have hn101 : 101 ≤ n := by
    have : (50 : ℝ) ≤ h := by exact_mod_cast hh
    unfold n k; linarith
  have hl12 : (12 : ℝ) ≤ l := by exact_mod_cast hl
  have hpi2_lo : (9.869 : ℝ) < π ^ 2 := by nlinarith only [pi_gt_d4, pi_pos]
  have hpi2_hi : π ^ 2 < (9.87 : ℝ) := by nlinarith only [pi_lt_d4, pi_pos]
  have hhiR : 3 * (l : ℝ) < 5 * n := by unfold n k; exact_mod_cast hhi
  have hβ0_gt : (2.9 : ℝ) < β0 := by
    unfold β0; rw [lt_div_iff₀ (by positivity)]
    have : (9.869 : ℝ) * n < π ^ 2 * n := mul_lt_mul_of_pos_right hpi2_lo (by linarith)
    linarith
  have hβ1_gt : β0 < β1 := by
    unfold β0 β1; rw [div_lt_div_iff_of_pos_right (by positivity)]
    have : 0 < π ^ 2 := by linarith
    linarith
  have hP := log_pref_bounds hn101 hl12
  have h1m2n : 0 < 1 - 1 / (2 * n) := by
    have : 1 / (2 * n) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1mn1 : 0 < 1 - 1 / (n + 1) := by
    have : 1 / (n + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  by_contra hle
  push Not at hle
  have hle' : π ^ 2 * (n + 1) ≤ 2 * (l : ℝ) * log (6 * n) := by
    rw [show n + 1 = 2 * (h : ℝ) + 2 by unfold n k; ring]; exact hle
  have hβ1_le : β1 ≤ log (6 * n) := by
    unfold β1; rw [div_le_iff₀ (by positivity)]
    linarith [hle', show log (6 * n) * (2 * (l : ℝ)) = 2 * (l : ℝ) * log (6 * n) by ring]
  have he1_ge : 1 / (6 * n) ≤ exp (-β1) := by
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (by positivity) (exp_pos _)).mpr
      (by simpa [exp_log (show 0 < 6 * n by positivity)] using exp_le_exp.mpr hβ1_le)
  have he0_ge : exp (-β1) ≤ exp (-β0) := exp_le_exp.mpr (by linarith)
  have he1_le : exp (-β1) ≤ 1 / 18 := by
    have h29 : (2.9 : ℝ) < β1 := by linarith
    have h18 : (18 : ℝ) ≤ exp (2.9 : ℝ) := by
      have h1 : (2.7182 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      have hsp : exp (2.9 : ℝ) = (exp 1) ^ 2 * exp (9 / 10) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
      have hf : (245 / 100 : ℝ) ≤ exp (9 / 10 : ℝ) := by
        have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one] at this
        norm_num at this; linarith
      have hp2 : (2.7182 : ℝ) ^ 2 ≤ (exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      rw [hsp]
      calc (18 : ℝ) ≤ (2.7182 : ℝ) ^ 2 * (245 / 100) := by norm_num
        _ ≤ (exp 1) ^ 2 * exp (9 / 10) := mul_le_mul hp2 hf (by norm_num) (by positivity)
    have h18' : (18 : ℝ) ≤ exp β1 := h18.trans (exp_le_exp.mpr h29.le)
    rw [exp_neg, one_div]; exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr h18'
  have hasc : (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
        (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
      (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ))) := by
    have hl_ge70 : (70 : ℝ) ≤ (l : ℝ) := by
      have hlog_le : log (6 * n) ≤ 7 * n / 101 := by
        have hex7 : (606 : ℝ) ≤ exp 7 := by
          have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
          have h7 : exp 7 = (exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
          rw [h7]
          calc (606 : ℝ) ≤ (2.7 : ℝ) ^ 7 := by norm_num
            _ ≤ (exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h1 7
        have hlin : log (6 * n) ≤ log 606 + (n - 101) / 101 := by
          rw [show 6 * n = 606 * (n / 101) by ring, log_mul (by norm_num) (by positivity)]
          have := log_le_sub_one_of_pos (show 0 < n / 101 by positivity)
          linarith [show n / 101 - 1 = (n - 101) / 101 by ring]
        have h606 : log 606 ≤ 7 := by
          rw [← exp_le_exp, exp_log (by norm_num)]; exact hex7
        linarith
      have hle2 : (9.869 : ℝ) * n ≤ 2 * (l : ℝ) * (7 * n / 101) := by
        have h1 : (9.869 : ℝ) * n < π ^ 2 * (n + 1) := by
          have := mul_lt_mul_of_pos_right hpi2_lo (show 0 < n + 1 by linarith)
          linarith
        have h2 : 2 * (l : ℝ) * log (6 * n) ≤ 2 * (l : ℝ) * (7 * n / 101) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        linarith
      nlinarith only [hle2, hn101]
    have hpos1 : 0 < 1 - 2 * exp (-β1) + 2 * exp (-4 * β1) := by
      linarith [exp_pos (-4 * β1)]
    have hpos2 : 0 < 1 + 2 * exp (-β0) - 4 / (5 * n * (l : ℝ)) := by
      have : 4 / (5 * n * (l : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hn101, hl_ge70]
      linarith [exp_pos (-β0)]
    have hlog_ineq :
        (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
          1 / 2 * log ((n + 1) / n) + log (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
        log (1 + 2 * exp (-β0) - 4 / (5 * n * (l : ℝ))) := by
      let t := exp (-β1)
      have ht0 : 0 < t := exp_pos _
      have ht18 : t ≤ 1 / 18 := he1_le
      have ht4 : exp (-4 * β1) = t ^ 4 := by unfold t; rw [← Real.exp_nat_mul]; congr 1; ring
      have hL1 : log (1 - 2 * t + 2 * t ^ 4) ≤ -2 * t + 2 * t ^ 4 := by
        have hpos : 0 < 1 - 2 * t + 2 * t ^ 4 := by
          have : 0 ≤ t ^ 4 := by positivity
          linarith
        linarith [log_le_sub_one_of_pos hpos]
      have hR1 : (2 * t - 4 / (5 * n * (l : ℝ))) - (2 * t) ^ 2 / 2 ≤
          log (1 + 2 * exp (-β0) - 4 / (5 * n * (l : ℝ))) := by
        have hge_arg : 1 + (2 * t - 4 / (5 * n * (l : ℝ))) ≤ 1 + 2 * exp (-β0) - 4 / (5 * n * (l : ℝ)) := by
          linarith
        have harg_nn : 0 ≤ 2 * t - 4 / (5 * n * (l : ℝ)) := by
          have hq70 : 4 / (5 * n * (l : ℝ)) ≤ 4 / (350 * n) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl_ge70]
          have hcmp : 4 / (350 * n) ≤ 2 * (1 / (6 * n)) := by
            have hposn : 0 < n⁻¹ := by positivity
            simp only [div_mul_inv]; linarith
          linarith [he1_ge]
        have hlogm := log_le_log (by linarith) hge_arg
        have hlogg := log_one_add_ge harg_nn
        have hsq : (2 * t - 4 / (5 * n * (l : ℝ))) ^ 2 ≤ (2 * t) ^ 2 :=
          pow_le_pow_left₀ harg_nn (by linarith [show 0 ≤ 4 / (5 * n * (l : ℝ)) by positivity]) 2
        linarith
      have hgap : (388 / 100 : ℝ) * t ≤ 4 * t - 2 * t ^ 2 - 2 * t ^ 4 := by
        have h1 : t ^ 2 ≤ (1 / 18) * t := by nlinarith only [ht0, ht18]
        have h2 : t ^ 4 ≤ (1 / 324) * t ^ 2 := by
          have : t ^ 2 ≤ 1 / 324 := by nlinarith only [ht0, ht18]
          nlinarith only [this, sq_nonneg t]
        linarith only [h1, h2, ht0]
      have hq : 4 / (5 * n * (l : ℝ)) ≤ 2 / (100 * n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl_ge70]
      have hP_hi : (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
          1 / 2 * log ((n + 1) / n) ≤ 1 / (2 * n) + (l : ℝ) / (8 * n ^ 2) + 1 / (100 * n) := by
        have hc1 : 5 * (l : ℝ) / (16 * n ^ 3) ≤ 1 / (100 * n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 500 * (l : ℝ) ≤ 16 * n ^ 2 := by nlinarith only [hn101, hhiR]
          nlinarith only [h1, hn101]
        have hc2 : 1 / (6 * n ^ 3) ≤ 1 / (4 * n ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 4 ≤ 6 * n := by linarith
          nlinarith only [h1, sq_nonneg n]
        linarith [hP.2]
      rw [ht4]
      by_cases hβ6 : 6 ≤ β1
      · have hl_ub : (l : ℝ) ≤ (84 / 100 : ℝ) * n := by
          have h1 : 6 * (2 * (l : ℝ)) ≤ π ^ 2 * (n + 1) := by
            have := (le_div_iff₀ (show 0 < 2 * (l : ℝ) by positivity)).mp hβ6
            linarith
          have h2 : π ^ 2 * (n + 1) < 9.87 * (n + 1) :=
            mul_lt_mul_of_pos_right hpi2_hi (by linarith)
          linarith
        have hln : (l : ℝ) / (8 * n ^ 2) ≤ 11 / (100 * n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl_ub]
        have hbudget : 1 / (2 * n) + 11 / (100 * n) + 1 / (100 * n) + 2 / (100 * n) <
            (388 / 100 : ℝ) * (1 / (6 * n)) := by
          have hposn : 0 < n⁻¹ := by positivity
          simp only [div_mul_inv]; linarith
        linarith [he1_ge]
      · push Not at hβ6
        have he6 : exp 6 < 404 := by
          have h1 : exp 1 < (2.7183 : ℝ) := by linarith [exp_one_lt_d9]
          have h6 : exp 6 = (exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
          rw [h6]
          calc (exp 1) ^ 6 < (2.7183 : ℝ) ^ 6 := pow_lt_pow_left₀ h1 (exp_pos 1).le (by decide)
            _ < 404 := by norm_num
        have ht_gt : (1 / 404 : ℝ) < t := by
          unfold t; rw [exp_neg, one_div]
          exact (inv_lt_inv₀ (by norm_num) (exp_pos _)).mpr ((exp_lt_exp.mpr hβ6).trans he6)
        have hln : (l : ℝ) / (8 * n ^ 2) ≤ 21 / (100 * n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hhiR]
        have hbudget : 1 / (2 * n) + 21 / (100 * n) + 1 / (100 * n) + 2 / (100 * n) <
            (388 / 100 : ℝ) * (1 / 404) := by
          have hninv : n⁻¹ ≤ 1 / 101 := by rw [one_div]; exact inv_anti₀ (by norm_num) hn101
          simp only [div_mul_inv]; linarith
        linarith
    rw [show 2 * k + 2 = 2 * n by unfold n; ring, show k + 1 = n from rfl,
        show k + 2 = n + 1 by unfold n; ring]
    have hposL : 0 < (1 - 1 / (n + 1)) ^ l * exp ((l : ℝ) / (2 * (n + 1))) *
        Real.sqrt ((n + 1) / n) * (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) := by positivity
    have hposR : 0 < (1 - 1 / (2 * n)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * n * (l : ℝ))) := by positivity
    rw [← log_lt_log_iff hposL hposR]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, log_exp, log_sqrt (by positivity)]
    have hmul : (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) =
        (l : ℝ) * log (1 - 1 / (n + 1)) + (l : ℝ) / (2 * (n + 1)) - (l : ℝ) * log (1 - 1 / (2 * n)) := by ring
    linarith [hlog_ineq, hmul]
  exact hnasc_in (by dsimp only; rw [hβ1_eq]; exact hasc)

/-- Stage 1: Logarithmic window for any tie at even `k = 2 * h ≥ 100`. -/
theorem tie_log_window (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l)
    (hlo : 2 * h + 1 < 2 * l ^ 2) (hhi : 3 * l < 5 * (2 * h + 1))
    (hndesc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
        (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))))
    (hnasc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
        (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ))))) :
    π ^ 2 * (2 * (h : ℝ) + 1) < 2 * (l : ℝ) * log (9 * (2 * (h : ℝ) + 1)) ∧
    2 * (l : ℝ) * log (6 * (2 * (h : ℝ) + 1)) < π ^ 2 * (2 * (h : ℝ) + 2) :=
  ⟨tie_log_window_lo h l hh hl hlo hhi hndesc_in, tie_log_window_hi h l hh hl hhi hnasc_in⟩

private lemma cosh_midpoint_bounds {n l βm δ : ℝ} (hn101 : 101 ≤ n) (hl73 : 73 ≤ l)
    (hδ_pos : 0 < δ) (hδ_eq : δ = π ^ 2 / (4 * l)) (hem_hi : exp (-βm) ≤ 1 / (5 * n)) :
    2 * exp (-βm) ≤ exp (-(βm - δ)) + exp (-(βm + δ)) ∧
    exp (-(βm - δ)) + exp (-(βm + δ)) ≤ 2 * exp (-βm) + 7 / (200 * n * l) := by
  have hpi2_lo : (9.869 : ℝ) < π ^ 2 := by nlinarith only [pi_gt_d4, pi_pos]
  have hpi2_hi : π ^ 2 < (9.87 : ℝ) := by nlinarith only [pi_lt_d4, pi_pos]
  have hδ_le : δ ≤ 1 / 25 := by
    rw [hδ_eq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have heq : exp (-(βm - δ)) + exp (-(βm + δ)) = exp (-βm) * (exp δ + exp (-δ)) := by
    rw [mul_add, ← exp_add, ← exp_add]; congr 1 <;> (congr 1; ring)
  rw [heq]
  constructor
  · have ham : 2 ≤ exp δ + exp (-δ) := by
      have hsq : 0 ≤ (exp δ - 1) ^ 2 := sq_nonneg _
      rw [exp_neg]
      have hp : 0 < exp δ := exp_pos δ
      have : 2 * exp δ ≤ (exp δ) ^ 2 + 1 := by nlinarith only [hsq]
      calc (2 : ℝ) = (2 * exp δ) / exp δ := by field_simp [hp.ne']
        _ ≤ ((exp δ) ^ 2 + 1) / exp δ := div_le_div_of_nonneg_right this hp.le
        _ = exp δ + (exp δ)⁻¹ := by field_simp [hp.ne']
    nlinarith only [ham, exp_pos (-βm)]
  · have hu1 : exp δ ≤ 1 / (1 - δ) := by
      rw [← inv_inv (exp δ), ← exp_neg, one_div]
      exact (inv_le_inv₀ (exp_pos _) (by linarith)).mpr (by linarith [add_one_le_exp (-δ)])
    have hu2 : exp (-δ) ≤ 1 / (1 + δ) := by
      rw [exp_neg, one_div]
      exact (inv_le_inv₀ (exp_pos _) (by linarith)).mpr (by linarith [add_one_le_exp δ])
    have hsum : 1 / (1 - δ) + 1 / (1 + δ) = 2 / (1 - δ ^ 2) := by
      field_simp [show 1 - δ ≠ 0 by linarith, show 1 + δ ≠ 0 by linarith,
        show 1 - δ ^ 2 ≠ 0 by nlinarith only [hδ_pos, hδ_le]]; ring
    have hbound : 2 / (1 - δ ^ 2) ≤ 2 * (1 + 101 / 100 * δ ^ 2) := by
      rw [div_le_iff₀ (by nlinarith only [hδ_pos, hδ_le])]
      have hδ2 : δ ^ 2 ≤ 1 / 625 := by nlinarith only [hδ_pos, hδ_le]
      nlinarith only [hδ2, sq_nonneg δ]
    have hle1 : exp (-βm) * (exp δ + exp (-δ)) ≤ 2 * exp (-βm) * (1 + 101 / 100 * δ ^ 2) := by
      nlinarith only [hu1, hu2, hsum, hbound, exp_pos (-βm)]
    have hδsq : δ ^ 2 ≤ 25 / (4 * l ^ 2) := by
      rw [hδ_eq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : π ^ 4 ≤ 100 := by nlinarith only [hpi2_hi, hpi2_lo]
      have h1 : (π ^ 2) ^ 2 * 4 ≤ 25 * 16 := by linarith [show (π ^ 2) ^ 2 = π ^ 4 by ring]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg l)
      linarith [show (4 * l) ^ 2 = 16 * l ^ 2 by ring]
    have herr : 2 * exp (-βm) * (101 / 100 * δ ^ 2) ≤ 7 / (200 * n * l) := by
      calc 2 * exp (-βm) * (101 / 100 * δ ^ 2)
          ≤ 2 * (1 / (5 * n)) * (101 / 100 * (25 / (4 * l ^ 2))) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hem_hi (by norm_num))
              (mul_le_mul_of_nonneg_left hδsq (by norm_num)) (by positivity) (by positivity)
        _ = 101 / (40 * n * l ^ 2) := by
            field_simp [show n ≠ 0 by linarith, show l ≠ 0 by linarith]; ring
        _ ≤ 7 / (200 * n * l) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : (101 * 200 : ℝ) ≤ 7 * 40 * l := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ n * l by positivity)
            linarith
    linarith

private lemma tie_band_lower_extraN {h l : ℕ} {n : ℝ}
    (hn_eq : n = 2 * (h : ℝ) + 1) (hlo : 2 * h + 1 < 2 * l ^ 2)
    (hn101 : 101 ≤ n) (hl73 : (73 : ℝ) ≤ l) :
    log (1 + (n / (2 * n - 1)) ^ l) ≤ 1 / (100 * n * (l : ℝ)) := by
  have h2n1 : 0 < 2 * n - 1 := by linarith
  have hlog := log_le_sub_one_of_pos (show 0 < 1 + (n / (2 * n - 1)) ^ l by positivity)
  have hbase : n / (2 * n - 1) ≤ 101 / 201 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h73 : 73 ≤ l := by exact_mod_cast hl73
  have hpow : (101 / 201 : ℝ) ^ l * (2 * (l : ℝ) ^ 3) ≤ 1 / 100 := by
    have hind : ∀ m : ℕ, 73 ≤ m → (101 / 201 : ℝ) ^ m * (2 * (m : ℝ) ^ 3) ≤ 1 / 100 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hmR : (73 : ℝ) ≤ m := by exact_mod_cast hm
        have hrat : (101 / 201 : ℝ) * (((m : ℝ) + 1) ^ 3 / (m : ℝ) ^ 3) ≤ 1 := by
          rw [mul_div_assoc', div_le_one (by positivity)]
          have hm2 : 73 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hmR]
          nlinarith only [hmR, hm2]
        rw [pow_succ, Nat.cast_succ]
        calc (101 / 201 : ℝ) ^ m * (101 / 201) * (2 * ((m : ℝ) + 1) ^ 3)
            = ((101 / 201 : ℝ) ^ m * (2 * (m : ℝ) ^ 3)) *
                ((101 / 201 : ℝ) * (((m : ℝ) + 1) ^ 3 / (m : ℝ) ^ 3)) := by
              field_simp [show (m : ℝ) ≠ 0 by linarith]
          _ ≤ (1 / 100) * 1 := mul_le_mul ih hrat (by positivity) (by norm_num)
          _ = 1 / 100 := mul_one _
    exact hind l h73
  have hn_lt : n < 2 * (l : ℝ) ^ 2 := by rw [hn_eq]; exact_mod_cast hlo
  have hle : (n / (2 * n - 1)) ^ l ≤ 1 / (100 * n * (l : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hnl : 100 * n * (l : ℝ) ≤ 100 * (2 * (l : ℝ) ^ 2) * (l : ℝ) := by
      nlinarith only [hn_lt, hl73]
    calc (n / (2 * n - 1)) ^ l * (100 * n * (l : ℝ))
        ≤ (101 / 201 : ℝ) ^ l * (100 * (2 * (l : ℝ) ^ 2) * (l : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hbase l) hnl (by positivity) (by positivity)
      _ = 100 * ((101 / 201 : ℝ) ^ l * (2 * (l : ℝ) ^ 3)) := by ring
      _ ≤ 1 := by linarith
  linarith

private lemma tie_band_lower_log_sub {n l β1 : ℝ}
    (hn101 : 101 ≤ n) (hl73 : 73 ≤ l) (hl_ub : l ≤ (8 / 10 : ℝ) * n)
    (he1_hi : exp (-β1) ≤ 1 / (6 * n)) :
    -(2 * exp (-β1) + 4 / (5 * (n + 1) * l)) - 6 / (100 * n * l) ≤
      log (1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * l)) := by
  let u := 2 * exp (-β1) + 4 / (5 * (n + 1) * l)
  have hu0 : 0 ≤ u := by positivity
  have hu_tight : u ≤ 7 / (20 * n) := by
    unfold u
    have hq60 : 4 / (5 * (n + 1) * l) ≤ 1 / (60 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl73]
    have hsumU : 2 * (1 / (6 * n)) + 1 / (60 * n) = 7 / (20 * n) := by
      simp only [div_mul_inv]; ring
    linarith [he1_hi]
  have hu100 : u ≤ 1 / 100 := by
    have : 7 / (20 * n) ≤ 1 / 100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hg := log_one_sub_ge hu0 (by linarith : u ≤ 1 / 3)
  rw [show 1 - u = 1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * l) by unfold u; ring] at hg
  have hsq : u ^ 2 / 2 + u ^ 3 / 2 ≤ 6 / (100 * n * l) := by
    have hsq' : u ^ 2 ≤ 49 / (400 * n ^ 2) := by
      calc u ^ 2 ≤ (7 / (20 * n)) ^ 2 := pow_le_pow_left₀ hu0 hu_tight 2
        _ = 49 / (400 * n ^ 2) := by rw [div_pow, mul_pow]; norm_num
    have hcu : u ^ 3 ≤ 49 / (400 * n ^ 2) * (1 / 100) := by
      calc u ^ 3 = u ^ 2 * u := by ring
        _ ≤ 49 / (400 * n ^ 2) * (1 / 100) := mul_le_mul hsq' hu100 hu0 (by positivity)
    have hfin : 49 / (800 * n ^ 2) + 49 / (80000 * n ^ 2) ≤ 6 / (100 * n * l) := by
      have hadd : 49 / (800 * n ^ 2) + 49 / (80000 * n ^ 2) = 4949 / (80000 * n ^ 2) := by
        simp only [div_mul_inv]; ring
      rw [hadd, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 4949 * 100 * l ≤ 6 * 80000 * n := by linarith
      nlinarith only [h1, hn101]
    have h1' : (49 / (400 * n ^ 2)) / 2 = 49 / (800 * n ^ 2) := by
      rw [div_div]; congr 1; ring
    have h2' : (49 / (400 * n ^ 2) * (1 / 100)) / 2 = 49 / (80000 * n ^ 2) := by
      rw [div_mul_div_comm, div_div]; congr 1 <;> ring
    linarith
  linarith

private lemma tie_band_lower_log_e0 {n l β0 : ℝ}
    (hn101 : 101 ≤ n) (hl73 : 73 ≤ l) (hl_ub : l ≤ (8 / 10 : ℝ) * n)
    (he0_hi : exp (-β0) ≤ 1 / (5 * n)) (he3_tiny : exp (-3 * β0) ≤ 1 / (125 * n ^ 3))
    (hpos_e3 : 0 < 1 - exp (-3 * β0)) :
    log (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) ≤
      2 * exp (-β0) + 1 / (100 * n * l) := by
  have hlog := log_le_sub_one_of_pos (show 0 < 1 + 2 * exp (-β0) / (1 - exp (-3 * β0)) by positivity)
  have hdiff : 2 * exp (-β0) / (1 - exp (-3 * β0)) - 2 * exp (-β0) =
      2 * exp (-β0) * exp (-3 * β0) / (1 - exp (-3 * β0)) := by
    have hne := hpos_e3.ne'
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
  have hden : 1 / 2 ≤ 1 - exp (-3 * β0) := by
    have hn3 : (101 : ℝ) ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ (by norm_num) hn101 3
    have : 1 / (125 * n ^ 3) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [show (2 : ℝ) ≤ 125 * 101 ^ 3 by norm_num]
    linarith
  have hrem : 2 * exp (-β0) * exp (-3 * β0) / (1 - exp (-3 * β0)) ≤ 1 / (100 * n * l) := by
    rw [div_le_iff₀ hpos_e3]
    have hmul : 2 * exp (-β0) * exp (-3 * β0) ≤ 2 * (1 / (5 * n)) * (1 / (125 * n ^ 3)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he0_hi (by norm_num)) he3_tiny (exp_pos _).le (by positivity)
    have hsm : 2 * (1 / (5 * n)) * (1 / (125 * n ^ 3)) ≤ (1 / (100 * n * l)) * (1 / 2) := by
      have hlhs : 2 * (1 / (5 * n)) * (1 / (125 * n ^ 3)) = 2 / (625 * n ^ 4) := by
        rw [mul_one_div (2 : ℝ), div_mul_div_comm, mul_one]; congr 1; ring
      have hrhs : (1 / (100 * n * l)) * (1 / 2) = 1 / (200 * n * l) := by
        rw [div_mul_div_comm, mul_one]; congr 1; ring
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 400 * l ≤ 625 * n ^ 3 := by
        have hn2 : (101 : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) hn101 2
        have hn3 : 101 ^ 2 * n ≤ n ^ 3 := by nlinarith only [hn2, hn101]
        linarith
      nlinarith only [h1, hn101]
    have hmul2 := mul_le_mul_of_nonneg_left hden (show (0 : ℝ) ≤ 1 / (100 * n * l) by positivity)
    linarith
  linarith

private lemma tie_band_lower (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l)
    (hlo : 2 * h + 1 < 2 * l ^ 2) (hhi : 3 * l < 5 * (2 * h + 1))
    (hndesc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
        (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))))
    (hnasc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
        (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ))))) :
    let k : ℝ := 2 * (h : ℝ);
    -(6 / (5 * (k + 1) * (l : ℝ))) <
      4 * exp (-(π ^ 2 * (k + 3 / 2) / (2 * (l : ℝ)))) -
        (1 / (2 * (k + 1)) + (l : ℝ) / (8 * (k + 1) ^ 2)) := by
  intro k
  let n : ℝ := k + 1
  let β0 := π ^ 2 * n / (2 * (l : ℝ))
  let β1 := π ^ 2 * (n + 1) / (2 * (l : ℝ))
  let βm := π ^ 2 * (k + 3 / 2) / (2 * (l : ℝ))
  let δ := π ^ 2 / (4 * (l : ℝ))
  have hβ_mid0 : β0 = βm - δ := by unfold β0 βm δ n; ring
  have hβ_mid1 : β1 = βm + δ := by unfold β1 βm δ n; ring
  have hβ1_eq : π ^ 2 * (2 * (h : ℝ) + 2) / (2 * (l : ℝ)) = β1 := by unfold β1 n k; ring
  obtain ⟨hw_lo, hw_hi⟩ := tie_log_window h l hh hl hlo hhi hndesc_in hnasc_in
  have hn101 : 101 ≤ n := by
    have : (50 : ℝ) ≤ h := by exact_mod_cast hh
    unfold n k; linarith
  have hpi2_hi : π ^ 2 < (9.87 : ℝ) := by nlinarith only [pi_lt_d4, pi_pos]
  have hw_lo' : π ^ 2 * n < 2 * (l : ℝ) * log (9 * n) := hw_lo
  have hw_hi' : 2 * (l : ℝ) * log (6 * n) < π ^ 2 * (n + 1) := by
    rw [show n + 1 = 2 * (h : ℝ) + 2 by unfold n k; ring]; exact hw_hi
  obtain ⟨hl73, hl_ub⟩ := log_window_bounds_l hn101 (by exact_mod_cast (show 0 < l by omega)) hw_lo' hw_hi'
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_le : δ ≤ 1 / 25 := by
    unfold δ; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he1_hi : exp (-β1) ≤ 1 / (6 * n) := by
    have h1 : log (6 * n) < β1 := by
      unfold β1; rw [lt_div_iff₀ (by positivity), mul_comm]; exact hw_hi'
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
      (by simpa [exp_log (show 0 < 6 * n by positivity)] using exp_le_exp.mpr h1.le)
  have he2δ : exp (2 * δ) ≤ 11 / 10 := by
    have h1 : 1 - 2 * δ ≤ exp (-(2 * δ)) := by linarith [add_one_le_exp (-(2 * δ))]
    have h2 : exp (2 * δ) ≤ 1 / (1 - 2 * δ) := by
      rw [← inv_inv (exp (2 * δ)), ← exp_neg, one_div]
      exact (inv_le_inv₀ (exp_pos _) (by linarith)).mpr h1
    have h3 : 1 / (1 - 2 * δ) ≤ 11 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have he0_hi : exp (-β0) ≤ 1 / (5 * n) := by
    have hrel : exp (-β0) = exp (-β1) * exp (2 * δ) := by
      rw [← exp_add, hβ_mid0, hβ_mid1]; congr 1; ring
    rw [hrel]
    calc exp (-β1) * exp (2 * δ) ≤ (1 / (6 * n)) * (11 / 10) :=
          mul_le_mul he1_hi he2δ (exp_pos _).le (by positivity)
      _ ≤ 1 / (5 * n) := by rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hem_hi : exp (-βm) ≤ 1 / (5 * n) :=
    (exp_le_exp.mpr (by rw [hβ_mid0]; linarith)).trans he0_hi
  have hcosh_le : exp (-β0) + exp (-β1) ≤ 2 * exp (-βm) + 7 / (200 * n * (l : ℝ)) := by
    rw [hβ_mid0, hβ_mid1]
    exact (cosh_midpoint_bounds hn101 hl73 hδ_pos rfl hem_hi).2
  have hP_lo : 1 / (2 * n) + (l : ℝ) / (8 * n ^ 2) - 1 / (4 * n ^ 2) ≤
      (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
        1 / 2 * log ((n + 1) / n) := by
    have h1 := log_one_sub_ge (x := 1 / (n + 1)) (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have h2 := log_one_sub_le (x := 1 / (2 * n)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
    have h3 := log_one_add_ge (x := 1 / n) (by positivity)
    have hrat : (n + 1) / n = 1 + 1 / n := by field_simp [show n ≠ 0 by linarith]
    rw [hrat]
    have halg : -(1 / (n + 1)) - (1 / (n + 1)) ^ 2 / 2 - (1 / (n + 1)) ^ 3 / 2 + 1 / (2 * (n + 1)) +
        (1 / (2 * n) + (1 / (2 * n)) ^ 2 / 2 + (1 / (2 * n)) ^ 3 / 3) =
        1 / (8 * n ^ 2) + 1 / (2 * n * (n + 1) ^ 3) + 1 / (24 * n ^ 3) := by
      field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]; ring
    have hpos : 0 ≤ 1 / (2 * n * (n + 1) ^ 3) + 1 / (24 * n ^ 3) := by positivity
    have hlin : 1 / (8 * n ^ 2) ≤ log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ l)
    have hdist : (l : ℝ) * (1 / (8 * n ^ 2)) = (l : ℝ) / (8 * n ^ 2) := by ring
    have hsq : 1 / 2 * (1 / n - (1 / n) ^ 2 / 2) = 1 / (2 * n) - 1 / (4 * n ^ 2) := by ring
    linarith
  have h1m2n : 0 < 1 - 1 / (2 * n) := by
    have : 1 / (2 * n) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1mn1 : 0 < 1 - 1 / (n + 1) := by
    have : 1 / (n + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hndesc : ¬ ((1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
        (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
      (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
        (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))) :=
    fun hc => hndesc_in (by dsimp only; rw [hβ1_eq]; exact hc)
  push Not at hndesc
  have he3_tiny : exp (-3 * β0) ≤ 1 / (125 * n ^ 3) := by
    have h1 : exp (-3 * β0) = (exp (-β0)) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]
    calc (exp (-β0)) ^ 3 ≤ (1 / (5 * n)) ^ 3 := pow_le_pow_left₀ (exp_pos _).le he0_hi 3
      _ = 1 / (125 * n ^ 3) := by rw [div_pow, one_pow, mul_pow]; norm_num
  have hpos_d1 : 0 < 1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * (l : ℝ)) := by
    have : 2 * exp (-β1) ≤ 1 / 300 := by
      have : 1 / (6 * n) ≤ 1 / 606 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have : 4 / (5 * (n + 1) * (l : ℝ)) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hn101, hl73]
    linarith
  have hpos_e3 : 0 < 1 - exp (-3 * β0) := by
    have hn3 : (101 : ℝ) ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ (by norm_num) hn101 3
    have : 1 / (125 * n ^ 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [show (2 : ℝ) < 125 * 101 ^ 3 by norm_num]
    linarith
  have h2n1 : 0 < 2 * n - 1 := by linarith
  have hlog_ndesc : (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
        1 / 2 * log ((n + 1) / n) + log (1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * (l : ℝ))) ≤
      log (1 + (n / (2 * n - 1)) ^ l) + log (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) := by
    have hnd := hndesc
    rw [show 2 * k + 2 = 2 * n by unfold n; ring, show k + 1 = n from rfl,
        show k + 2 = n + 1 by unfold n; ring, show 2 * k + 1 = 2 * n - 1 by unfold n; ring] at hnd
    have hL : 0 < (1 - 1 / (n + 1)) ^ l * exp ((l : ℝ) / (2 * (n + 1))) *
        Real.sqrt ((n + 1) / n) * (1 - 2 * exp (-β1) - 4 / (5 * (n + 1) * (l : ℝ))) := by positivity
    have hR : 0 < (1 - 1 / (2 * n)) ^ l * (1 + (n / (2 * n - 1)) ^ l) *
        (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) := by positivity
    have h := (log_le_log_iff hL hR).mpr hnd
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp, log_sqrt (by positivity)] at h
    have hmul : (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) =
        (l : ℝ) * log (1 - 1 / (n + 1)) + (l : ℝ) / (2 * (n + 1)) - (l : ℝ) * log (1 - 1 / (2 * n)) := by ring
    linarith [h, hmul]
  have h1 := tie_band_lower_extraN (n := n) rfl hlo hn101 hl73
  have h2 := tie_band_lower_log_e0 hn101 hl73 hl_ub he0_hi he3_tiny hpos_e3
  have h3 := tie_band_lower_log_sub hn101 hl73 hl_ub he1_hi
  have h4 : 1 / (4 * n ^ 2) ≤ 20 / (100 * n * (l : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl_ub]
  have h5 : 4 / (5 * (n + 1) * (l : ℝ)) ≤ 80 / (100 * n * (l : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl73]
  have hcomb : 1 / (2 * n) + (l : ℝ) / (8 * n ^ 2) - 108 / (100 * n * (l : ℝ)) ≤
      2 * (exp (-β0) + exp (-β1)) := by
    have hsumB : 1 / (100 * n * (l : ℝ)) + 1 / (100 * n * (l : ℝ)) + 6 / (100 * n * (l : ℝ)) +
        20 / (100 * n * (l : ℝ)) + 80 / (100 * n * (l : ℝ)) = 108 / (100 * n * (l : ℝ)) := by ring
    linarith only [hP_lo, hlog_ndesc, h1, h2, h3, h4, h5, hsumB]
  have hmid : 2 * (exp (-β0) + exp (-β1)) ≤ 4 * exp (-βm) + 7 / (100 * n * (l : ℝ)) := by
    have h2' : 2 * (7 / (200 * n * (l : ℝ))) = 7 / (100 * n * (l : ℝ)) := by
      rw [mul_div_assoc', show (200 : ℝ) * n * (l : ℝ) = 2 * (100 * n * (l : ℝ)) by ring,
          mul_div_mul_left _ _ (by norm_num)]
    linarith only [hcosh_le, h2']
  have hbudget : 108 / (100 * n * (l : ℝ)) + 7 / (100 * n * (l : ℝ)) < 6 / (5 * n * (l : ℝ)) := by
    rw [show 108 / (100 * n * (l : ℝ)) + 7 / (100 * n * (l : ℝ)) = 115 / (100 * n * (l : ℝ)) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hn101, hl73]
  dsimp only [n, βm] at hcomb hmid hbudget ⊢
  linarith only [hcomb, hmid, hbudget]

private lemma tie_band_upper_log_add {n l β0 : ℝ}
    (hn101 : 101 ≤ n) (hl73 : 73 ≤ l) (hl_ub : l ≤ (8 / 10 : ℝ) * n)
    (he0_lo : 1 / (9 * n) ≤ exp (-β0)) (he0_hi : exp (-β0) ≤ 1 / (5 * n)) :
    2 * exp (-β0) - 4 / (5 * n * l) - 8 / (100 * n * l) ≤
      log (1 + 2 * exp (-β0) - 4 / (5 * n * l)) := by
  let u := 2 * exp (-β0) - 4 / (5 * n * l)
  have hu0 : 0 ≤ u := by
    unfold u
    have hq9 : 4 / (5 * n * l) ≤ 1 / (9 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hn101, hl73]
    linarith [he0_lo, hq9, exp_pos (-β0)]
  have hu_hi : u ≤ 2 / (5 * n) := by
    unfold u
    linarith [he0_hi, show (0 : ℝ) ≤ 4 / (5 * n * l) by positivity,
      show 2 * (1 / (5 * n)) = 2 / (5 * n) by ring]
  have hg := log_one_add_ge hu0
  rw [show 1 + u = 1 + 2 * exp (-β0) - 4 / (5 * n * l) by unfold u; ring] at hg
  have hsq : u ^ 2 / 2 ≤ 8 / (100 * n * l) := by
    have h1' : u ^ 2 ≤ (2 / (5 * n)) ^ 2 := pow_le_pow_left₀ hu0 hu_hi 2
    have h2' : (2 / (5 * n)) ^ 2 / 2 ≤ 8 / (100 * n * l) := by
      have hrew : (2 / (5 * n)) ^ 2 / 2 = 2 / (25 * n ^ 2) := by
        rw [div_pow, mul_pow, div_div]; simp only [div_mul_inv]; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hn101, hl_ub]
    linarith
  linarith

private lemma tie_band_upper (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l)
    (hlo : 2 * h + 1 < 2 * l ^ 2) (hhi : 3 * l < 5 * (2 * h + 1))
    (hndesc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
        (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))))
    (hnasc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
        (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ))))) :
    let k : ℝ := 2 * (h : ℝ)
    4 * exp (-(π ^ 2 * (k + 3 / 2) / (2 * (l : ℝ)))) -
        (1 / (2 * (k + 1)) + (l : ℝ) / (8 * (k + 1) ^ 2)) <
      6 / (5 * (k + 1) * (l : ℝ)) := by
  intro k
  let n : ℝ := k + 1
  let β0 := π ^ 2 * n / (2 * (l : ℝ))
  let β1 := π ^ 2 * (n + 1) / (2 * (l : ℝ))
  let βm := π ^ 2 * (k + 3 / 2) / (2 * (l : ℝ))
  let δ := π ^ 2 / (4 * (l : ℝ))
  have hβ_mid0 : β0 = βm - δ := by unfold β0 βm δ n; ring
  have hβ_mid1 : β1 = βm + δ := by unfold β1 βm δ n; ring
  have hβ1_eq : π ^ 2 * (2 * (h : ℝ) + 2) / (2 * (l : ℝ)) = β1 := by unfold β1 n k; ring
  obtain ⟨hw_lo, hw_hi⟩ := tie_log_window h l hh hl hlo hhi hndesc_in hnasc_in
  have hn101 : 101 ≤ n := by
    have : (50 : ℝ) ≤ h := by exact_mod_cast hh
    unfold n k; linarith
  have hpi2_hi : π ^ 2 < (9.87 : ℝ) := by nlinarith only [pi_lt_d4, pi_pos]
  have hw_lo' : π ^ 2 * n < 2 * (l : ℝ) * log (9 * n) := hw_lo
  have hw_hi' : 2 * (l : ℝ) * log (6 * n) < π ^ 2 * (n + 1) := by
    rw [show n + 1 = 2 * (h : ℝ) + 2 by unfold n k; ring]; exact hw_hi
  obtain ⟨hl73, hl_ub⟩ := log_window_bounds_l hn101 (by exact_mod_cast (show 0 < l by omega)) hw_lo' hw_hi'
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_le : δ ≤ 1 / 25 := by
    unfold δ; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he1_hi : exp (-β1) ≤ 1 / (6 * n) := by
    have h1 : log (6 * n) < β1 := by
      unfold β1; rw [lt_div_iff₀ (by positivity), mul_comm]; exact hw_hi'
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
      (by simpa [exp_log (show 0 < 6 * n by positivity)] using exp_le_exp.mpr h1.le)
  have he0_lo : 1 / (9 * n) ≤ exp (-β0) := by
    have h1 : β0 < log (9 * n) := by
      unfold β0; rw [div_lt_iff₀ (by positivity)]
      linarith [hw_lo', show log (9 * n) * (2 * (l : ℝ)) = 2 * (l : ℝ) * log (9 * n) by ring]
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (by positivity) (exp_pos _)).mpr
      (by simpa [exp_log (show 0 < 9 * n by positivity)] using exp_le_exp.mpr h1.le)
  have he2δ : exp (2 * δ) ≤ 11 / 10 := by
    have h1 : 1 - 2 * δ ≤ exp (-(2 * δ)) := by linarith [add_one_le_exp (-(2 * δ))]
    have h2 : exp (2 * δ) ≤ 1 / (1 - 2 * δ) := by
      rw [← inv_inv (exp (2 * δ)), ← exp_neg, one_div]
      exact (inv_le_inv₀ (exp_pos _) (by linarith)).mpr h1
    have h3 : 1 / (1 - 2 * δ) ≤ 11 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have he0_hi : exp (-β0) ≤ 1 / (5 * n) := by
    have hrel : exp (-β0) = exp (-β1) * exp (2 * δ) := by
      rw [← exp_add, hβ_mid0, hβ_mid1]; congr 1; ring
    rw [hrel]
    calc exp (-β1) * exp (2 * δ) ≤ (1 / (6 * n)) * (11 / 10) :=
          mul_le_mul he1_hi he2δ (exp_pos _).le (by positivity)
      _ ≤ 1 / (5 * n) := by rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hem_hi : exp (-βm) ≤ 1 / (5 * n) :=
    (exp_le_exp.mpr (by rw [hβ_mid0]; linarith)).trans he0_hi
  have hcosh_ge : 2 * exp (-βm) ≤ exp (-β0) + exp (-β1) := by
    rw [hβ_mid0, hβ_mid1]
    exact (cosh_midpoint_bounds hn101 hl73 hδ_pos rfl hem_hi).1
  have hP_hi : (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
        1 / 2 * log ((n + 1) / n) ≤ 1 / (2 * n) + (l : ℝ) / (8 * n ^ 2) + 1 / (100 * n * (l : ℝ)) := by
    have hP := (log_pref_bounds (n := n) (l := (l : ℝ)) hn101 (by linarith)).2
    have hc : 5 * (l : ℝ) / (16 * n ^ 3) - 1 / (4 * n ^ 2) + 1 / (6 * n ^ 3) ≤ 1 / (100 * n * (l : ℝ)) := by
      have h1 : 5 * (l : ℝ) / (16 * n ^ 3) ≤ 1 / (4 * n ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hlin : 5 * (l : ℝ) * 4 ≤ 16 * n := by linarith
        nlinarith only [hlin, sq_nonneg n]
      have h2 : 1 / (6 * n ^ 3) ≤ 1 / (100 * n * (l : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hlin : 100 * (l : ℝ) ≤ 6 * n ^ 2 := by nlinarith only [hn101, hl_ub]
        nlinarith only [hlin, hn101]
      linarith
    linarith
  have h1m2n : 0 < 1 - 1 / (2 * n) := by
    have : 1 / (2 * n) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1mn1 : 0 < 1 - 1 / (n + 1) := by
    have : 1 / (n + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hnasc : ¬ ((1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
        (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
      (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ)))) :=
    fun hc => hnasc_in (by dsimp only; rw [hβ1_eq]; exact hc)
  push Not at hnasc
  have he4_tiny : exp (-4 * β1) ≤ 1 / (1296 * n ^ 4) := by
    have h1 : exp (-4 * β1) = (exp (-β1)) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]
    calc (exp (-β1)) ^ 4 ≤ (1 / (6 * n)) ^ 4 := pow_le_pow_left₀ (exp_pos _).le he1_hi 4
      _ = 1 / (1296 * n ^ 4) := by rw [div_pow, one_pow, mul_pow]; norm_num
  have hpos_d2 : 0 < 1 + 2 * exp (-β0) - 4 / (5 * n * (l : ℝ)) := by
    have : 4 / (5 * n * (l : ℝ)) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hn101, hl73]
    linarith [exp_pos (-β0)]
  have hpos_e4 : 0 < 1 - 2 * exp (-β1) + 2 * exp (-4 * β1) := by
    have : 2 * exp (-β1) ≤ 1 / 300 := by
      have : 1 / (6 * n) ≤ 1 / 606 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    linarith [exp_pos (-4 * β1)]
  have hlog_nasc : log (1 + 2 * exp (-β0) - 4 / (5 * n * (l : ℝ))) ≤
      (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) +
        1 / 2 * log ((n + 1) / n) + log (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) := by
    have hna := hnasc
    rw [show 2 * k + 2 = 2 * n by unfold n; ring, show k + 1 = n from rfl,
        show k + 2 = n + 1 by unfold n; ring] at hna
    have hL : 0 < (1 - 1 / (2 * n)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * n * (l : ℝ))) := by positivity
    have hR : 0 < (1 - 1 / (n + 1)) ^ l * exp ((l : ℝ) / (2 * (n + 1))) *
        Real.sqrt ((n + 1) / n) * (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) := by positivity
    have h := (log_le_log_iff hL hR).mpr hna
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, log_exp, log_sqrt (by positivity)] at h
    have hmul : (l : ℝ) * (log (1 - 1 / (n + 1)) + 1 / (2 * (n + 1)) - log (1 - 1 / (2 * n))) =
        (l : ℝ) * log (1 - 1 / (n + 1)) + (l : ℝ) / (2 * (n + 1)) - (l : ℝ) * log (1 - 1 / (2 * n)) := by ring
    linarith [h, hmul]
  have h1 : log (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) ≤
      -2 * exp (-β1) + 1 / (100 * n * (l : ℝ)) := by
    have hlog := log_le_sub_one_of_pos hpos_e4
    have he4' : 2 * exp (-4 * β1) ≤ 1 / (100 * n * (l : ℝ)) := by
      have : 2 / (1296 * n ^ 4) ≤ 1 / (100 * n * (l : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn2 : (101 : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) hn101 2
        have hn3 : 101 ^ 2 * n ≤ n ^ 3 := by nlinarith only [hn2, hn101]
        have h1 : 200 * (l : ℝ) ≤ 1296 * n ^ 3 := by linarith
        nlinarith only [h1, hn101]
      linarith [he4_tiny, this, show 2 * (1 / (1296 * n ^ 4)) = 2 / (1296 * n ^ 4) by ring]
    linarith
  have h2 := tie_band_upper_log_add hn101 hl73 hl_ub he0_lo he0_hi
  have hcomb : 2 * (exp (-β0) + exp (-β1)) ≤
      1 / (2 * n) + (l : ℝ) / (8 * n ^ 2) + 90 / (100 * n * (l : ℝ)) := by
    have hq80 : 4 / (5 * n * (l : ℝ)) = 80 / (100 * n * (l : ℝ)) := by
      rw [show (100 : ℝ) * n * (l : ℝ) = 20 * (5 * n * (l : ℝ)) by ring,
          show (80 : ℝ) = 20 * 4 by norm_num, mul_div_mul_left _ _ (by norm_num)]
    have hsumB : 1 / (100 * n * (l : ℝ)) + 1 / (100 * n * (l : ℝ)) +
        80 / (100 * n * (l : ℝ)) + 8 / (100 * n * (l : ℝ)) = 90 / (100 * n * (l : ℝ)) := by ring
    linarith only [hP_hi, hlog_nasc, h1, h2, hq80, hsumB]
  have hmid : 4 * exp (-βm) ≤ 2 * (exp (-β0) + exp (-β1)) := by linarith only [hcosh_ge]
  have hbudget : 90 / (100 * n * (l : ℝ)) < 6 / (5 * n * (l : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hn101, hl73]
  dsimp only [n, βm] at hcomb hmid hbudget ⊢
  linarith only [hcomb, hmid, hbudget]

/-- Stage 2: Razor-thin closed-form band for any tie at even `k = 2 * h ≥ 100`. -/
theorem tie_band (h l : ℕ) (hh : 50 ≤ h) (hl : 12 ≤ l)
    (hlo : 2 * h + 1 < 2 * l ^ 2) (hhi : 3 * l < 5 * (2 * h + 1))
    (hndesc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * exp (-β0) / (1 - exp (-3 * β0))) <
        (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))))
    (hnasc_in : ¬ (
      let k : ℝ := 2 * (h : ℝ)
      let β0 := π ^ 2 * (k + 1) / (2 * (l : ℝ))
      let β1 := π ^ 2 * (k + 2) / (2 * (l : ℝ))
      (1 - 1 / (k + 2)) ^ l * exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * exp (-β1) + 2 * exp (-4 * β1)) <
        (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ))))) :
    let k : ℝ := 2 * (h : ℝ)
    |4 * exp (-(π ^ 2 * (k + 3 / 2) / (2 * (l : ℝ)))) -
      (1 / (2 * (k + 1)) + (l : ℝ) / (8 * (k + 1) ^ 2))| < 6 / (5 * (k + 1) * (l : ℝ)) := by
  intro k
  rw [abs_lt]
  exact ⟨tie_band_lower h l hh hl hlo hhi hndesc_in hnasc_in, tie_band_upper h l hh hl hlo hhi hndesc_in hnasc_in⟩

end SharpWindowExtract

theorem OMA.solution :
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h l hh hl hlo hhi
  dsimp only
  intro hndesc hnasc
  obtain ⟨hw_lo, hw_hi⟩ := SharpWindowExtract.tie_log_window h l hh hl hlo hhi hndesc hnasc
  exact ⟨hw_lo, hw_hi, SharpWindowExtract.tie_band h l hh hl hlo hhi hndesc hnasc⟩
