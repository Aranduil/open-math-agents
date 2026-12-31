import OMAReductions.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace AnomalousTransportH1

open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108 Finset

private lemma stateAt_succ (t : ℕ) : stateAt (t + 1) = walkStep (stateAt t) := by
  unfold stateAt
  exact Function.iterate_succ_apply' walkStep t initState

private lemma stateAt_support :
    ∀ (t : ℕ) (x : ℤ), (x < -(t : ℤ) ∨ (t : ℤ) < x) → stateAt t x = (0, 0)
  | 0, x, hx => by
    have hne : x ≠ 0 := by omega
    simp [stateAt, initState, hne]
  | t + 1, x, hx => by
    rw [stateAt_succ]
    have h1 : stateAt t (x - 1) = (0, 0) := stateAt_support t (x - 1) (by omega)
    have h2 : stateAt t (x + 1) = (0, 0) := stateAt_support t (x + 1) (by omega)
    simp [walkStep, h1, h2]

private lemma probAt_nonneg (t : ℕ) (x : ℤ) : 0 ≤ probAt t x :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private lemma probAt_eq_zero_of_not_mem (t : ℕ) {x : ℤ}
    (hx : x ∉ Finset.Icc (-(t : ℤ)) (t : ℤ)) : probAt t x = 0 := by
  have hlt : x < -(t : ℤ) ∨ (t : ℤ) < x := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hx
    exact hx
  unfold probAt
  rw [stateAt_support t x hlt]
  simp

private lemma real_orth_normSq (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (a b : ℂ) :
    Complex.normSq ((u : ℂ) * a + (v : ℂ) * b) +
      Complex.normSq (-((v : ℂ)) * a + (u : ℂ) * b) =
    Complex.normSq a + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h

private lemma coin_unitary (x : ℤ) (a b : ℂ) :
    Complex.normSq (coinU x * a + coinV x * b) +
      Complex.normSq (-coinV x * a + coinU x * b) =
    Complex.normSq a + Complex.normSq b := by
  unfold coinU coinV
  split_ifs
  · have h := real_orth_normSq (3 / 5) (4 / 5) (by norm_num) a b
    push_cast at h
    exact h
  · have h := real_orth_normSq (12 / 13) (5 / 13) (by norm_num) a b
    push_cast at h
    exact h

private lemma sum_probAt_eq_one : ∀ t : ℕ, ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), probAt t x = 1
  | 0 => by simp [probAt, stateAt, initState]
  | t + 1 => by
    let S : Finset ℤ := Finset.Icc (-(t : ℤ)) (t : ℤ)
    let S' : Finset ℤ := Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ)
    change ∑ x ∈ S', probAt (t + 1) x = 1
    unfold probAt
    rw [Finset.sum_add_distrib, stateAt_succ]
    let f : ℤ → ℝ := fun y => Complex.normSq (coinU y * (stateAt t y).1 + coinV y * (stateAt t y).2)
    let g : ℤ → ℝ := fun y => Complex.normSq (-coinV y * (stateAt t y).1 + coinU y * (stateAt t y).2)
    have hf0 : ∀ y : ℤ, y ∉ S → f y = 0 := by
      intro y hy
      have hlt : y < -(t : ℤ) ∨ (t : ℤ) < y := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hy
        exact hy
      simp [f, stateAt_support t y hlt]
    have hg0 : ∀ y : ℤ, y ∉ S → g y = 0 := by
      intro y hy
      have hlt : y < -(t : ℤ) ∨ (t : ℤ) < y := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hy
        exact hy
      simp [g, stateAt_support t y hlt]
    have hsum1 : ∑ x ∈ S', Complex.normSq (walkStep (stateAt t) x).1 = ∑ y ∈ S, f y := by
      change ∑ x ∈ S', f (x - 1) = ∑ y ∈ S, f y
      have himg : ∑ x ∈ S', f (x - 1) = ∑ y ∈ S'.image (fun x => x - 1), f y := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        dsimp only at hab
        omega
      rw [himg]
      symm
      apply Finset.sum_subset
      · intro y hy
        simp only [S, S', Finset.mem_Icc, Finset.mem_image] at hy ⊢
        exact ⟨y + 1, by omega, by omega⟩
      · intro y _ hyS
        exact hf0 y hyS
    have hsum2 : ∑ x ∈ S', Complex.normSq (walkStep (stateAt t) x).2 = ∑ y ∈ S, g y := by
      change ∑ x ∈ S', g (x + 1) = ∑ y ∈ S, g y
      have himg : ∑ x ∈ S', g (x + 1) = ∑ y ∈ S'.image (fun x => x + 1), g y := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        dsimp only at hab
        omega
      rw [himg]
      symm
      apply Finset.sum_subset
      · intro y hy
        simp only [S, S', Finset.mem_Icc, Finset.mem_image] at hy ⊢
        exact ⟨y - 1, by omega, by omega⟩
      · intro y _ hyS
        exact hg0 y hyS
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hpt : ∀ y ∈ S, f y + g y = probAt t y := fun y _ => by
      dsimp only [f, g, probAt]
      exact coin_unitary y (stateAt t y).1 (stateAt t y).2
    rw [Finset.sum_congr rfl hpt]
    exact sum_probAt_eq_one t

theorem h1_proof : ∀ t : ℕ, (∑' x : ℤ, (x : ℝ) ^ 2 * probAt t x) ≤ (t : ℝ) ^ 2 := by
  intro t
  rw [tsum_eq_sum (s := Finset.Icc (-(t : ℤ)) (t : ℤ))
    (fun x hx => by rw [probAt_eq_zero_of_not_mem t hx, mul_zero])]
  calc ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), (x : ℝ) ^ 2 * probAt t x
      ≤ ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), (t : ℝ) ^ 2 * probAt t x := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (probAt_nonneg t x)
        simp only [Finset.mem_Icc] at hx
        have hx1 : -((t : ℝ)) ≤ (x : ℝ) := by exact_mod_cast hx.1
        have hx2 : (x : ℝ) ≤ (t : ℝ) := by exact_mod_cast hx.2
        nlinarith
    _ = (t : ℝ) ^ 2 * ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), probAt t x := (Finset.mul_sum _ _ _).symm
    _ = (t : ℝ) ^ 2 := by rw [sum_probAt_eq_one t, mul_one]

end AnomalousTransportH1

theorem OMA.solution : OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1_H1_R1.H1 := AnomalousTransportH1.h1_proof
