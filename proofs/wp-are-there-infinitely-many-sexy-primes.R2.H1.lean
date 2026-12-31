import OMAReductions.R_wp_are_there_infinitely_many_sexy_primes_R2
import Mathlib

open ArithmeticFunction Finset Filter
open OMA.S_wp_are_there_infinitely_many_sexy_primes

namespace OMA.P_wp_are_there_infinitely_many_sexy_primes_R2

lemma gap (x : ℕ) :
    (∑ n ∈ (Icc 0 x).filter (fun n => ¬ Nat.Prime n), vonMangoldt n) =
      Chebyshev.psi x - Chebyshev.theta x := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, eq_sub_iff_add_eq, add_comm]
  have hp : Chebyshev.theta x =
      ∑ n ∈ (Icc 0 x).filter Nat.Prime, vonMangoldt n := by
    unfold Chebyshev.theta
    simp only [Nat.floor_natCast]
    apply sum_congr rfl
    intro n hn
    exact (vonMangoldt_apply_prime (mem_filter.mp hn).2).symm
  rw [hp]
  exact sum_filter_add_sum_filter_not _ _ _

lemma part (s : Finset ℕ) (k l y : ℕ) (hy : 1 ≤ (y : ℝ))
    (h : ∀ n ∈ s, ¬ Nat.Prime (n + k) ∧ n + k ≤ y ∧ 1 ≤ n + l ∧ n + l ≤ y) :
    (∑ n ∈ s, vonMangoldt (n + k) * vonMangoldt (n + l)) ≤
      2 * Real.sqrt y * Real.log y * Real.log y := by
  have hs : s.image (fun n => n + k) ⊆ (Icc 0 y).filter (fun n => ¬ Nat.Prime n) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (h n hn).2.1⟩, (h n hn).1⟩
  have hinj : Set.InjOn (fun n : ℕ => n + k) (↑s : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.add_right_cancel hab
  have hsum : (∑ n ∈ s, vonMangoldt (n + k)) ≤ 2 * Real.sqrt y * Real.log y := by
    calc
      _ = ∑ m ∈ s.image (fun n => n + k), vonMangoldt m := (sum_image hinj).symm
      _ ≤ ∑ m ∈ (Icc 0 y).filter (fun n => ¬ Nat.Prime n), vonMangoldt m :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
      _ ≤ _ := by rw [gap]; exact Chebyshev.psi_sub_theta_le hy
  calc
    _ ≤ (∑ n ∈ s, vonMangoldt (n + k)) * Real.log y := by
      rw [sum_mul]
      apply sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      apply vonMangoldt_le_log.trans
      apply Real.log_le_log
      · exact_mod_cast (show 0 < n + l from (h n hn).2.2.1)
      · exact_mod_cast (h n hn).2.2.2
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Real.log_nonneg hy)

lemma small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, (Real.log y) ^ 2 ≤ ε / 8 * Real.sqrt y := by
  have ho := (isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).pow (by norm_num : 0 < (2 : ℕ))
  filter_upwards [ho.bound (show 0 < ε / 8 by positivity), eventually_gt_atTop (0 : ℝ)] with y hy hp
  change ‖Real.log y ^ 2‖ ≤ ε / 8 * ‖(y ^ (1 / 4 : ℝ)) ^ 2‖ at hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)] at hy
  have heq : (y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt y := by
    rw [sq, ← Real.rpow_add hp, Real.sqrt_eq_rpow]
    norm_num
  rwa [heq] at hy

end OMA.P_wp_are_there_infinitely_many_sexy_primes_R2

open OMA.P_wp_are_there_infinitely_many_sexy_primes_R2 in
theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_sexy_primes_R2.H1 := by
  unfold OMA.R_wp_are_there_infinitely_many_sexy_primes_R2.H1
  intro ε hε
  classical
  have hev : ∀ᶠ y : ℕ in atTop, (Real.log (y : ℝ)) ^ 2 ≤ ε / 8 * Real.sqrt y :=
    tendsto_natCast_atTop_atTop.eventually (small ε hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max N 6, ?_⟩
  intro x hx
  have hx6 : 6 ≤ x := le_trans (le_max_right _ _) hx
  let y := x + 6
  have hy : 1 ≤ (y : ℝ) := by exact_mod_cast (show 1 ≤ y by dsimp [y]; omega)
  have hyx : (y : ℝ) ≤ 2 * x := by exact_mod_cast (show y ≤ 2 * x by dsimp [y]; omega)
  have hlog := hN y (by dsimp [y]; omega)
  let s := (Icc 1 x).filter (fun n => ¬ IsSexyPrime n)
  have ha := part (s.filter Nat.Prime) 6 0 y hy (by
    intro n hn
    simp only [s, mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnx⟩, hnsex⟩, hnp⟩ := hn
    refine ⟨fun hp => hnsex ⟨hnp, hp⟩, ?_, ?_, ?_⟩ <;> omega)
  have hb := part (s.filter (fun n => ¬ Nat.Prime n)) 0 6 y hy (by
    intro n hn
    simp only [s, mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnx⟩, _⟩, hnp⟩ := hn
    refine ⟨by simpa using hnp, ?_, ?_, ?_⟩ <;> omega)
  simp only [Nat.add_zero] at ha hb
  change (∑ n ∈ s, vonMangoldt n * vonMangoldt (n + 6)) ≤ _
  rw [← sum_filter_add_sum_filter_not s Nat.Prime]
  calc
    _ ≤ 2 * Real.sqrt y * Real.log y * Real.log y +
        2 * Real.sqrt y * Real.log y * Real.log y := by
      apply add_le_add _ hb
      simpa only [mul_comm] using ha
    _ = 4 * Real.sqrt y * (Real.log y) ^ 2 := by ring
    _ ≤ 4 * Real.sqrt y * (ε / 8 * Real.sqrt y) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ε / 2 * (y : ℝ) := by
      rw [show 4 * Real.sqrt y * (ε / 8 * Real.sqrt y) = ε / 2 * (Real.sqrt y) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
    _ ≤ ε / 2 * (2 * x) := mul_le_mul_of_nonneg_left hyx (by positivity)
    _ = ε * x := by ring