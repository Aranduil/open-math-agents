import OMAReductions.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a390642.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a390642.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @sashaMSU
-- Source: https://oeis.org/A390642
-- The parent reduction contains @Zihanbubu's tally for the requested
-- quadratic estimate. We prove a linear estimate for general sequences.

namespace A390Var

theorem drop_bound (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hg : Monotone (fun i : ℕ => (i : ℝ)^2 * u i)) (m j : ℕ)
    (hm : 0 < m) (hj : m ≤ j) :
    u j - u (j+1) ≤ 2 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hj' : (m : ℝ) ≤ j := Nat.cast_le.mpr hj
  have pos : 0 < (j : ℝ) + 1 := by linarith
  refine le_trans (b := 2 / ((j : ℝ) + 1)) ?_
    (div_le_div_of_nonneg_left (by norm_num) hm' (by linarith))
  apply (le_div_iff₀ pos).mpr
  apply (mul_le_mul_iff_left₀ pos).mp
  have step : (j : ℝ)^2 * u j ≤ ((j : ℝ) + 1)^2 * u (j+1) := by
    simpa only [Nat.cast_succ] using hg (Nat.le_succ j)
  have aux := mul_le_mul_of_nonneg_left (hu j).2
    (show 0 ≤ 2 * (j : ℝ) + 1 by linarith)
  linarith only [step, aux]

end A390Var

namespace A390Var
open Finset

/-- Abel summation on the tail. A nonnegative shifted prefix lets us charge
only decreases of u. This gives linear dependence on B. -/
theorem linear_bound (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hg : Monotone (fun i : ℕ => (i:ℝ)^2 * u i))
    (m B : ℕ) (hm : 0 < m) (hB : 0 < B) (c E : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : ∀ j ≤ m*B, |∑ i ∈ range j, (u i - c)| ≤ E) :
    (∑ i ∈ range (m*B), (u i - c)^2) ≤ m + (4*(B:ℝ) - 2)*E := by
  let D (i : ℕ) := u i - c
  let P (j : ℕ) := (∑ i ∈ range j, D i) + E
  have pbd (j : ℕ) (hj : j ≤ m*B) : 0 ≤ P j ∧ P j ≤ 2*E := by
    obtain ⟨hl, hr⟩ := abs_le.mp (h j hj)
    dsimp only [P, D]
    constructor <;> linarith
  have hmb := Nat.le_mul_of_pos_right m hB
  have aux (j : ℕ) (hj : m ≤ j) (hn : j ≤ m*B) :
      (∑ i ∈ range j, D i ^ 2) ≤
        m + 2*c*E + P j * D j + ((j:ℝ) - m) * (2*E*(2/(m:ℝ))) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hsum : (∑ i ∈ range m, D i ^ 2) ≤ m := calc
        _ ≤ ∑ _i ∈ range m, (1:ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [D]
          obtain ⟨hl, hr⟩ := hu i
          linarith [mul_nonneg (show 0 ≤ 1 - (u i - c) by linarith)
            (show 0 ≤ 1 + (u i - c) by linarith)]
        _ = _ := by simp
      obtain ⟨pl, pr⟩ := pbd m hmb
      rw [sub_self, zero_mul, add_zero]
      have h1 : -c ≤ D m := by dsimp only [D]; linarith [(hu m).1]
      linarith [mul_le_mul_of_nonneg_left h1 pl, mul_le_mul_of_nonneg_right pr hc]
    | succ j hj ih =>
      have ih' := ih (by omega)
      have recP : P (j+1) = P j + D j := by
        dsimp only [P]
        rw [sum_range_succ]
        ring
      have drop : D j - D (j+1) ≤ 2/(m:ℝ) := by
        dsimp only [D]
        rw [sub_sub_sub_cancel_right]
        exact drop_bound u hu hg m j hm hj
      obtain ⟨pl, pr⟩ := pbd _ hn
      have loss := (mul_le_mul_of_nonneg_left drop pl).trans
        (mul_le_mul_of_nonneg_right pr (by positivity))
      rw [recP] at loss
      rw [sum_range_succ, recP, Nat.cast_succ]
      linarith
  have last : P (m*B) * D (m*B) ≤ 2*E*(1-c) := by
    obtain ⟨pl, pr⟩ := pbd (m*B) le_rfl
    have dmax : D (m*B) ≤ 1 - c := by dsimp only [D]; linarith [(hu (m*B)).2]
    exact (mul_le_mul_of_nonneg_left dmax pl).trans
      (mul_le_mul_of_nonneg_right pr (sub_nonneg.mpr hc'))
  have cost : (((m*B:ℕ):ℝ) - m) * (2*E*(2/(m:ℝ))) = 4*((B:ℝ)-1)*E := by
    rw [Nat.cast_mul]
    field_simp
    ring
  have hf := aux (m*B) hmb le_rfl
  rw [cost] at hf
  change (∑ i ∈ range (m*B), D i ^ 2) ≤ _
  linarith

end A390Var

namespace A390Var
open OMA.S_oeis_a390642 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403908
-- Credit: @Zihanbubu
private lemma upper (k : ℕ) : a k ≤ k^2 := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := card_filter_le (range k ×ˢ range k)
      (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ a (ij.1+1) + a (ij.2+1) ≤ a (k+1))
    rw [card_product,card_range] at h
    nlinarith [OMA.R_oeis_a390642_R1.greedy_invariants.2 k]

lemma seq_bounds :
    (∀ i : ℕ, 0 ≤ (a i:ℝ)/(i:ℝ)^2 ∧ (a i:ℝ)/(i:ℝ)^2 ≤ 1) ∧
    Monotone (fun i : ℕ => (i:ℝ)^2 * ((a i:ℝ)/(i:ℝ)^2)) := by
  constructor
  · intro i
    refine ⟨by positivity, ?_⟩
    by_cases hz : i = 0
    · simp [hz]
    apply (div_le_iff₀ (by positivity : 0 < (i:ℝ)^2)).mpr
    rw [one_mul]
    exact_mod_cast upper i
  · have cancel (i : ℕ) : (i:ℝ)^2 * ((a i:ℝ)/(i:ℝ)^2) = a i := by
      by_cases hi : i = 0
      · rw [hi, show a 0 = 0 from rfl]; simp
      exact mul_div_cancel₀ _ (by positivity)
    intro i j hij
    dsimp only
    rw [cancel, cancel]
    exact_mod_cast OMA.R_oeis_a390642_R1.greedy_invariants.1.monotone hij

end A390Var

theorem OMA.solution : OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m B hm hB c E hc hc' h
  obtain ⟨hu, hg⟩ := A390Var.seq_bounds
  have he : 0 ≤ E := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  refine (A390Var.linear_bound _ hu hg m B hm hB c E hc hc' h).trans ?_
  have hcoef : 4*(B:ℝ) - 2 ≤ 4*(B:ℝ)^2 := by nlinarith [sq_nonneg (2*(B:ℝ)-1)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef he)
