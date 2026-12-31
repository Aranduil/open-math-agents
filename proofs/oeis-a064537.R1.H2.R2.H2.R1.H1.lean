-- Credit: @dynamicwebpaige
import OMAReductions.R_oeis_a064537_R1_H2_R2_H2_R1

namespace OMA.Sol_oeis_a064537_R1_H2_R2_H2_R1_H1

private noncomputable def r : ℝ := 25 / 9

private lemma hr_pos : (0 : ℝ) < r := by
  unfold r
  norm_num

private lemma hr_pow_pos (j : ℕ) : (0 : ℝ) < r ^ j :=
  pow_pos hr_pos j

private noncomputable def y (z : ℕ → ℕ) (j : ℕ) : ℝ :=
  (z j : ℝ) - 3 / 2

private noncomputable def x (z : ℕ → ℕ) (j : ℕ) : ℝ :=
  y z j / r ^ j

private lemma abs_y_step {z : ℕ → ℕ}
    (hz : ∀ j, 9 * z (j + 1) + 8 ≤ 25 * z j ∧ 25 * z j ≤ 9 * z (j + 1) + 40)
    (j : ℕ) :
    |y z (j + 1) - r * y z j| ≤ 16 / 9 := by
  have h1 : 9 * (z (j + 1) : ℝ) + 8 ≤ 25 * (z j : ℝ) := by
    exact_mod_cast (hz j).1
  have h2 : 25 * (z j : ℝ) ≤ 9 * (z (j + 1) : ℝ) + 40 := by
    exact_mod_cast (hz j).2
  unfold y r
  rw [abs_le]
  constructor <;> linarith

private lemma abs_x_step {z : ℕ → ℕ}
    (hz : ∀ j, 9 * z (j + 1) + 8 ≤ 25 * z j ∧ 25 * z j ≤ 9 * z (j + 1) + 40)
    (j : ℕ) :
    |x z (j + 1) - x z j| ≤ 1 / r ^ j - 1 / r ^ (j + 1) := by
  have hp : (0 : ℝ) < r ^ (j + 1) := hr_pow_pos (j + 1)
  have hsub : x z (j + 1) - x z j = (y z (j + 1) - r * y z j) / r ^ (j + 1) := by
    unfold x
    rw [pow_succ']
    field_simp [ne_of_gt hr_pos, ne_of_gt (hr_pow_pos j)]
  have htel : (16 / 9 : ℝ) / r ^ (j + 1) = 1 / r ^ j - 1 / r ^ (j + 1) := by
    have hdiff : (16 / 9 : ℝ) = r - 1 := by
      unfold r
      norm_num
    rw [hdiff, pow_succ']
    field_simp [ne_of_gt hr_pos, ne_of_gt (hr_pow_pos j)]
  rw [hsub, abs_div, abs_of_pos hp, ← htel]
  exact div_le_div_of_nonneg_right (abs_y_step hz j) hp.le

private lemma abs_x_add {z : ℕ → ℕ}
    (hz : ∀ j, 9 * z (j + 1) + 8 ≤ 25 * z j ∧ 25 * z j ≤ 9 * z (j + 1) + 40)
    (j k : ℕ) :
    |x z (j + k) - x z j| ≤ 1 / r ^ j - 1 / r ^ (j + k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep := abs_x_step hz (j + k)
    have htri : |x z (j + (k + 1)) - x z j| ≤
        |x z (j + k + 1) - x z (j + k)| + |x z (j + k) - x z j| := by
      have heq : x z (j + (k + 1)) - x z j =
          (x z (j + k + 1) - x z (j + k)) + (x z (j + k) - x z j) := by
        rw [Nat.add_assoc]
        ring
      rw [heq]
      exact abs_add_le _ _
    have hidx : j + (k + 1) = j + k + 1 := by omega
    rw [hidx] at htri ⊢
    linarith

private lemma dist_x_step {z : ℕ → ℕ}
    (hz : ∀ j, 9 * z (j + 1) + 8 ≤ 25 * z j ∧ 25 * z j ≤ 9 * z (j + 1) + 40)
    (j : ℕ) :
    dist (x z j) (x z (j + 1)) ≤ (16 / 25 : ℝ) * (9 / 25 : ℝ) ^ j := by
  rw [Real.dist_eq, abs_sub_comm]
  refine (abs_x_step hz j).trans_eq ?_
  unfold r
  have h1 : (1 : ℝ) / (25 / 9 : ℝ) ^ j = (9 / 25 : ℝ) ^ j := by
    rw [one_div, ← inv_pow]
    norm_num
  have h2 : (1 : ℝ) / (25 / 9 : ℝ) ^ (j + 1) = (9 / 25 : ℝ) ^ (j + 1) := by
    rw [one_div, ← inv_pow]
    norm_num
  rw [h1, h2, pow_succ]
  ring

private lemma cauchySeq_x {z : ℕ → ℕ}
    (hz : ∀ j, 9 * z (j + 1) + 8 ≤ 25 * z j ∧ 25 * z j ≤ 9 * z (j + 1) + 40) :
    CauchySeq (x z) :=
  cauchySeq_of_le_geometric (9 / 25) (16 / 25) (by norm_num) (dist_x_step hz)

lemma shadow_cauchy :
    ∀ z : ℕ → ℕ, (∀ j, 9 * z (j + 1) + 8 ≤ 25 * z j ∧ 25 * z j ≤ 9 * z (j + 1) + 40) →
      ∃ b : ℝ, ∀ j : ℕ, b * (25 / 9 : ℝ) ^ j + 1 / 2 ≤ z j ∧
        (z j : ℝ) ≤ b * (25 / 9 : ℝ) ^ j + 5 / 2 := by
  intro z hz
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_x hz)
  refine ⟨b, fun j => ?_⟩
  have hshift : Filter.Tendsto (fun k : ℕ => j + k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_add_left k j) Filter.tendsto_id
  have hlim : Filter.Tendsto (fun k => |x z (j + k) - x z j|) Filter.atTop
      (nhds |b - x z j|) :=
    ((hb.comp hshift).sub_const (x z j)).abs
  have hbound : ∀ k : ℕ, |x z (j + k) - x z j| ≤ 1 / r ^ j := by
    intro k
    have hpos : (0 : ℝ) < 1 / r ^ (j + k) := div_pos one_pos (hr_pow_pos (j + k))
    linarith [abs_x_add hz j k]
  have habs : |b - x z j| ≤ 1 / r ^ j :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  rw [abs_le] at habs
  have hrj : (0 : ℝ) < r ^ j := hr_pow_pos j
  have hlo : -(1 : ℝ) ≤ (b - x z j) * r ^ j := by
    have h := mul_le_mul_of_nonneg_right habs.1 hrj.le
    rw [neg_mul, one_div_mul_cancel (ne_of_gt hrj)] at h
    exact h
  have hhi : (b - x z j) * r ^ j ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right habs.2 hrj.le
    rw [one_div_mul_cancel (ne_of_gt hrj)] at h
    exact h
  have hxmul : x z j * r ^ j = (z j : ℝ) - 3 / 2 :=
    div_mul_cancel₀ _ (ne_of_gt hrj)
  rw [sub_mul, hxmul] at hlo hhi
  change b * r ^ j + 1 / 2 ≤ (z j : ℝ) ∧ (z j : ℝ) ≤ b * r ^ j + 5 / 2
  constructor <;> linarith

end OMA.Sol_oeis_a064537_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a064537_R1_H2_R2_H2_R1.H1 :=
  OMA.Sol_oeis_a064537_R1_H2_R2_H2_R1_H1.shadow_cauchy
