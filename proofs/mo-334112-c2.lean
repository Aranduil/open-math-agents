import OMAStatements.S_mo_334112_c2

-- Credit: @bigdegenenergy
-- Source: https://mathoverflow.net/questions/334112
-- As in #419618, the positive constant here is (1 - α) * (1 / 2)^k / 2.
open OMA.S_mo_334112_c2

private theorem pmf_zero (ps : List ℝ) (m : ℕ) (h : ps.length < m) :
    bernoulliPMF ps m = 0 := by
  induction ps generalizing m with
  | nil =>
    cases m with
    | zero => simp at h
    | succ m => rfl
  | cons p ps ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp only [List.length_cons] at h
      rw [bernoulliPMF, ih (m + 1) (by omega), ih m (by omega)]
      ring

private theorem expect_cons (p : ℝ) (ps : List ℝ) (f : ℕ → ℝ) :
    expect (p :: ps) f = (1 - p) * expect ps f + p * expect ps (fun m => f (m + 1)) := by
  unfold expect
  simp only [List.length_cons]
  have hsplit (m : ℕ) :
      bernoulliPMF (p :: ps) m * f m =
        (1 - p) * (bernoulliPMF ps m * f m) +
          (match m with
           | 0 => 0
           | n + 1 => p * (bernoulliPMF ps n * f (n + 1))) := by
    cases m <;> simp [bernoulliPMF] <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ]
  conv_lhs =>
    arg 2
    rw [Finset.sum_range_succ']
  simp [pmf_zero ps (ps.length + 1) (by omega), Finset.mul_sum]

private theorem expect_mono (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    {f g : ℕ → ℝ} (h : ∀ m, f m ≤ g m) : expect ps f ≤ expect ps g := by
  induction ps generalizing f g with
  | nil => simpa [expect, bernoulliPMF] using h 0
  | cons p ps ih =>
    obtain ⟨⟨a, b⟩, ht⟩ := List.forall_mem_cons.mp hp
    rw [expect_cons, expect_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih ht h) (sub_nonneg.mpr b))
      (mul_le_mul_of_nonneg_left
        (ih ht (f := fun m => f (m + 1)) (g := fun m => g (m + 1)) (fun m => h (m + 1))) a)

private theorem expect_bounds (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    expect ps (fun _ => 1) = 1 ∧
    0 ≤ expect ps (fun m => (m : ℝ)) ∧
    0 ≤ expect ps (fun m => (1 / 2 : ℝ) ^ m) ∧
    expect ps (fun m => (1 / 2 : ℝ) ^ m) * (2 + expect ps (fun m => (m : ℝ))) ≤ 2 := by
  induction ps with
  | nil => norm_num [expect, bernoulliPMF]
  | cons p ps ih =>
    obtain ⟨⟨hp0, hp1⟩, ht⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hmass, hmean, hgen, hbound⟩ := ih ht
    have hshift : expect ps (fun m => ((m + 1 : ℕ) : ℝ)) =
        expect ps (fun m => (m : ℝ)) + 1 := by
      conv_rhs => rw [← hmass]
      unfold expect
      simp only [Nat.cast_add, Nat.cast_one, mul_add, Finset.sum_add_distrib]
    have hpow : expect ps (fun m => (1 / 2 : ℝ) ^ (m + 1)) =
        expect ps (fun m => (1 / 2 : ℝ) ^ m) * (1 / 2) := by
      simp only [expect, pow_succ, ← mul_assoc, Finset.sum_mul]
    simp only [expect_cons, hmass, hshift, hpow]
    have hfactor : 0 ≤ 1 - p / 2 := by linarith
    have hstep : (1 - p / 2) * (2 + expect ps (fun m => (m : ℝ)) + p) ≤
        2 + expect ps (fun m => (m : ℝ)) := by
      nlinarith [mul_nonneg hp0 hmean, sq_nonneg p]
    refine ⟨by ring, by nlinarith, ?_, ?_⟩
    · nlinarith [mul_nonneg hgen hfactor]
    · calc
        _ = expect ps (fun m => (1 / 2 : ℝ) ^ m) *
            ((1 - p / 2) * (2 + expect ps (fun m => (m : ℝ)) + p)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hstep hgen).trans hbound

theorem OMA.solution : type_of% @OMA.S_mo_334112_c2.main := by
  intro k hk α _ hα
  let r : ℝ := (1 / 2) ^ k
  let d : ℝ := (1 - α) * r
  have hr : 0 < r := pow_pos (by norm_num) _
  have hd : 0 < d := mul_pos (sub_pos.mpr hα) hr
  refine ⟨d / 2, by positivity, ?_⟩
  intro ps hp _ htail
  obtain ⟨hmass, hmean, _, hbound⟩ := expect_bounds ps hp
  have hexpect (f : ℕ → ℝ) (a : ℝ) :
      expect ps (fun m => a * (1 - f m)) = a * (1 - expect ps f) := by
    conv_rhs => rw [← hmass]
    simp only [expect, mul_comm a, ← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  have hlow : d ≤ expect ps (fun m => (1 / 2 : ℝ) ^ m) := by
    have hpoint (m : ℕ) : r * (1 - (if k < m then 1 else 0)) ≤ (1 / 2 : ℝ) ^ m := by
      split_ifs with hm
      · simpa using (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m)
      · simp only [sub_zero, mul_one]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h := expect_mono ps hp hpoint
    rw [hexpect] at h
    simpa only [d, mul_comm (1 - α) r] using
      (mul_le_mul_of_nonneg_left (sub_le_sub_left htail.le 1) hr.le).trans h
  have htrunc : 1 - expect ps (fun m => (1 / 2 : ℝ) ^ m) ≤
      expect ps (fun m => ((min m k : ℕ) : ℝ)) := by
    have h := expect_mono ps hp (f := fun m => 1 * (1 - (1 / 2 : ℝ) ^ m))
      (g := fun m => ((min m k : ℕ) : ℝ)) (fun m => by
        by_cases hm : m = 0
        · simp [hm]
        · have : (1 : ℝ) ≤ ((min m k : ℕ) : ℝ) := by
            exact_mod_cast (le_min (by omega) (by omega) : 1 ≤ min m k)
          have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
          linarith)
    rw [hexpect, one_mul] at h
    exact h
  -- With g = E[2^(-X)] the three inequalities give d E[X] ≤ g E[X] ≤ 2(1-g).
  linarith only [hbound, htrunc, mul_le_mul_of_nonneg_right hlow hmean]
