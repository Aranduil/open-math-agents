import OMAReductions.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: https://arxiv.org/abs/1304.7385 (Conjecture 4.7)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404279
-- Background on the sharp two-point condition for C^{1,1} interpolation:
-- https://matthewhirn.com/wp-content/uploads/2020/06/2017-herbert-voss-hirn-and-mccollum-computing-minimal-interpolants-in-c11.pdf

/-
Replace permutation scores by a geometric obstruction for first-order data.
A placement with no profitable assignment has difference potentials u.
Set X = 4(z - z_a) + s and h = 8u + |s|². The two directed inequalities
on a pair become one symmetric inequality of Whitney type. In particular
the slopes must be 1-Lipschitz in X, including at the two roots.
The special minimum row gives the obstacle h >= |s|² everywhere.

In the new problem only the slopes are prescribed. Each vertex needs
one unknown position and one scalar, with one test per unordered pair.
We allow the simpler edge estimate with budget 4K+1. Inverting the
coordinate change costs at most another unit of the original budget.
No smooth extension theorem or generic-position hypothesis is assumed.
-/

open OMA.S_g_dmn_metric_regularity

namespace OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1

/-- Assignment optimality gives anchored difference potentials. -/
def H1 : Prop :=
  ∀ (m : ℕ) (a : Fin m) (F : Fin m → Fin m → ℝ), (∀ i, F i i = 0) →
    (∀ σ : Equiv.Perm (Fin m), (∑ i, F i (σ i)) ≤ 0) →
      ∃ u : Fin m → ℝ, u a = 0 ∧ ∀ i j, F i j ≤ u j - u i

/-- No simultaneous placement and scalar labels pass all pair tests. -/
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (K : ℕ) (_ : 0 < K),
    ∃ (m : ℕ) (a b : Fin m) (p : Fin m → Fin m) (s : Fin m → Space n),
      a ≠ b ∧ s a = 0 ∧ s b = 0 ∧ (∀ i, i ≠ a → i ≠ b → p i < i) ∧
      ∀ (X : Fin m → Space n) (h : Fin m → ℝ),
        X a = 0 → ‖X b‖ = 4 → h a = 0 → (∀ i, ‖s i‖ ^ 2 ≤ h i) →
        (∀ i, i ≠ a → i ≠ b →
          ‖X i - X (p i)‖ ≤ (4 * (K : ℝ) + 1) * ‖s i - s (p i)‖) →
        ∃ i j, ‖X j - X i‖ ^ 2 < ‖s j - s i‖ ^ 2 +
          2 * |h j - h i - inner ℝ (s i + s j) (X j - X i)|

private lemma directed {n : ℕ} (u v : ℝ) (s t d : Space n)
    (huv : inner ℝ s d - ‖d‖ ^ 2 ≤ v - u) :
    let D := (4 : ℝ) • d + (t - s)
    ‖t - s‖ ^ 2 - 2 * ((8*v + ‖t‖ ^ 2) - (8*u + ‖s‖ ^ 2) -
      inner ℝ (s+t) D) ≤ ‖D‖ ^ 2 := by
  dsimp only
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    real_inner_smul_left, inner_sub_right, inner_add_right, real_inner_smul_right,
    inner_add_left, inner_sub_right, inner_add_left, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm t s,
    real_inner_comm t d, real_inner_comm s d]
  linarith only [huv]

theorem main : H1 → H2 → OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1.H2 := by
  intro dual obstruct n hn K hK
  obtain ⟨m, a, b, p, s, hab, ha, hb, hp, test⟩ := obstruct n hn K hK
  refine ⟨m, a, b, p, s, hab, ha, hb, hp, ?_⟩
  intro z sep edge
  let F (i j : Fin m) := if i = a then (0 : ℝ)
    else inner ℝ (s i) (z j - z i) - dist (z j) (z i) ^ 2
  by_contra bad
  have opt (σ : Equiv.Perm (Fin m)) : (∑ i, F i (σ i)) ≤ 0 :=
    le_of_not_gt (fun h => bad ⟨σ, h⟩)
  obtain ⟨u, ua, prices⟩ := dual m a F (by intro i; simp [F]) opt
  let X (i : Fin m) := (4 : ℝ) • (z i - z a) + s i
  let h (i : Fin m) := 8 * u i + ‖s i‖ ^ 2
  have diff (i j) : X j - X i = (4 : ℝ) • (z j - z i) + (s j - s i) := by
    simp only [X, smul_sub]
    abel
  have four (v : Space n) : ‖(4 : ℝ) • v‖ = 4 * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have nonneg (i) : 0 ≤ u i := by simpa [F, ua] using prices a i
  have bound (i j) : ‖s j - s i‖ ^ 2 -
      2 * (h j - h i - inner ℝ (s i + s j) (X j - X i)) ≤ ‖X j - X i‖ ^ 2 := by
    rw [diff]
    apply directed
    by_cases hi : i = a
    · subst i
      simp only [ha, inner_zero_left, ua]
      linarith only [nonneg j, sq_nonneg ‖z j - z a‖]
    · simpa only [F, if_neg hi, dist_eq_norm] using prices i j
  have xb : ‖X b‖ = 4 := by
    rw [dist_eq_norm] at sep
    simp only [X, hb, add_zero, four, sep, mul_one]
  have edges (i) (hi : i ≠ a) (hj : i ≠ b) :
      ‖X i - X (p i)‖ ≤ (4 * (K : ℝ) + 1) * ‖s i - s (p i)‖ := by
    have e := edge i hi hj
    rw [dist_eq_norm, dist_eq_norm] at e
    rw [diff]
    refine (norm_add_le _ _).trans ?_
    rw [four]
    linarith only [e]
  obtain ⟨i, j, fail⟩ := test X h (by simp [X, ha]) xb (by simp [h, ua, ha])
    (fun i => le_add_of_nonneg_left (mul_nonneg (by norm_num) (nonneg i))) edges
  have rev := bound j i
  rw [norm_sub_rev (s i), norm_sub_rev (X i), ← neg_sub (X j), inner_neg_right,
    add_comm (s j) (s i)] at rev
  rcases le_total 0 (h j - h i - inner ℝ (s i + s j) (X j - X i)) with pos | neg
  · rw [abs_of_nonneg pos] at fail
    linarith only [fail, rev]
  · rw [abs_of_nonpos neg] at fail
    linarith only [fail, bound i j]

end OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1_H2_R1
