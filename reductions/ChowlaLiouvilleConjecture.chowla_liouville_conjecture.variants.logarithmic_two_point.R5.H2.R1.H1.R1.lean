import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1
import Mathlib

/-
# Reduction of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R5.H2.R1.H1`

Reduces the small-constant bound `‖ζ(σ + iτ)‖ ≤ ε log |τ|` (`1 ≤ σ ≤ 2`, `|τ| ≥ t₀(ε)`) to:
1. (`H1`) Vinogradov–Korobov dyadic exponential sum bound
   `‖∑_{N < n ≤ M} n^{-iτ}‖ ≤ C * N * exp(-c * (log N)^3 / (log |τ|)^2)` for `2 ≤ N ≤ M ≤ 2N`, `N ≤ |τ|^2`.
2. (`H2`) Euler–Maclaurin truncation of `ζ(σ + iτ)` at `⌊|τ|^2⌋₊`.

Splitting the dyadic blocks at `K₀ = ⌊(log |τ|)^(3/4)⌋₊` gives
`‖ζ(σ + iτ)‖ ≤ C₂ + 2 + C₁ (log |τ|)^(3/4) + 4 C₁ (log |τ|) exp(-(c/8) (log |τ|)^(1/4)) = o(log |τ|)`.
-/

open Finset Real
open scoped BigOperators

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1_H1_R1

private lemma abel_sum_Ioc (N M : ℕ) (hNM : N ≤ M) (w : ℕ → ℝ) (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc N M, (w n : ℂ) * a n =
      (w M : ℂ) * (∑ n ∈ Finset.Ioc N M, a n) +
        ∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hNk ih =>
    have hIoc : Finset.Ioc N (k + 1) = insert (k + 1) (Finset.Ioc N k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIco : Finset.Ico N (k + 1) = insert k (Finset.Ico N k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Ioc N k := by simp only [Finset.mem_Ioc]; omega
    have hnot2 : k ∉ Finset.Ico N k := by simp only [Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_insert hnot1, Finset.sum_insert hnot1, hIco, Finset.sum_insert hnot2, ih]
    push_cast; ring

private lemma telescope_Ico (N M : ℕ) (hNM : N ≤ M) (w : ℕ → ℝ) :
    w M + ∑ m ∈ Finset.Ico N M, (w m - w (m + 1)) = w N := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hNk ih =>
    have hIco : Finset.Ico N (k + 1) = insert k (Finset.Ico N k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ico N k := by simp only [Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert hnot]
    linarith

private lemma abel_norm_bound_Ioc (N M : ℕ) (hNM : N ≤ M) (w : ℕ → ℝ) (a : ℕ → ℂ) (B : ℝ)
    (hw_nonneg : 0 ≤ w M)
    (hw_anti : ∀ m ∈ Finset.Ico N M, w (m + 1) ≤ w m)
    (hS : ∀ m ∈ Finset.Icc N M, ‖∑ n ∈ Finset.Ioc N m, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc N M, (w n : ℂ) * a n‖ ≤ w N * B := by
  rw [abel_sum_Ioc N M hNM w a]
  have h1 : ‖(w M : ℂ) * (∑ n ∈ Finset.Ioc N M, a n)‖ ≤ w M * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nonneg]
    exact mul_le_mul_of_nonneg_left (hS M (Finset.mem_Icc.mpr ⟨hNM, le_rfl⟩)) hw_nonneg
  have h2 : ‖∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖ ≤
      ∑ m ∈ Finset.Ico N M, (w m - w (m + 1)) * B := by
    calc ‖∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖
        ≤ ∑ m ∈ Finset.Ico N M, ‖((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico N M, (w m - w (m + 1)) * B := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hdiff_nn : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hm)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          have hm_mem : m ∈ Finset.Icc N M := by
            have := Finset.mem_Ico.mp hm
            exact Finset.mem_Icc.mpr ⟨this.1, this.2.le⟩
          exact mul_le_mul_of_nonneg_left (hS m hm_mem) hdiff_nn
  calc ‖(w M : ℂ) * (∑ n ∈ Finset.Ioc N M, a n) +
        ∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖
      ≤ ‖(w M : ℂ) * (∑ n ∈ Finset.Ioc N M, a n)‖ +
        ‖∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖ :=
        norm_add_le _ _
    _ ≤ w M * B + ∑ m ∈ Finset.Ico N M, (w m - w (m + 1)) * B := add_le_add h1 h2
    _ = (w M + ∑ m ∈ Finset.Ico N M, (w m - w (m + 1))) * B := by
        rw [← Finset.sum_mul, add_mul]
    _ = w N * B := by rw [telescope_Ico N M hNM w]

private lemma cpow_neg_split (n : ℕ) (hn : 1 ≤ n) (σ τ : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) =
      (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne')]
    congr 1; ring
  rw [h1]
  congr 1
  rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; ring]
  exact (Complex.ofReal_cpow hn_pos.le (-σ)).symm

/-- Vinogradov–Korobov dyadic exponential sum bound. -/
def H1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (τ : ℝ) (N M : ℕ), 3 ≤ |τ| → 2 ≤ N → N ≤ M → M ≤ 2 * N → (N : ℝ) ≤ |τ| ^ 2 →
      ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
        C * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)

/-- Euler–Maclaurin truncation of `riemannZeta` in the strip `1/2 ≤ σ ≤ 2`, `3 ≤ |τ|`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → 3 ≤ |τ| →
      ‖riemannZeta (σ + Complex.I * τ) -
        ∑ n ∈ Finset.Icc 1 ⌊|τ| ^ 2⌋₊, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤ C

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1.H1 := by
  rintro ⟨c, C₁, hc, hC₁, hVK⟩ ⟨C₂, hC₂, hEM⟩ ε hε
  -- Choose L₀ ≥ 1 so that for all L ≥ L₀:
  --   (C₂ + 2) / L ≤ ε / 3,  C₁ * L ^ (-1/4) ≤ ε / 3,  4 * C₁ * exp(-(c/8) * L ^ (1/4)) ≤ ε / 3
  set A1 : ℝ := (3 * (C₂ + 2)) / ε
  set A2 : ℝ := (3 * C₁ / ε) ^ (4 : ℕ)
  set A3 : ℝ := (8 / c * (Real.log (12 * C₁ / ε) + 1)) ^ (4 : ℕ)
  set L₀ : ℝ := max (max (max A1 A2) A3) 2
  have hL₀_ge2 : 2 ≤ L₀ := le_max_right _ _
  refine ⟨max (Real.exp L₀) 3, le_max_right _ _, fun σ τ hσ_lo hσ_hi hτ_ge => ?_⟩
  have hτ : 3 ≤ |τ| := (le_max_right _ _).trans hτ_ge
  have hτ_exp : Real.exp L₀ ≤ |τ| := (le_max_left _ _).trans hτ_ge
  have hL_ge : L₀ ≤ Real.log |τ| := by
    have := Real.log_le_log (Real.exp_pos L₀) hτ_exp
    rwa [Real.log_exp] at this
  set L : ℝ := Real.log |τ|
  have hL_ge2 : 2 ≤ L := hL₀_ge2.trans hL_ge
  have hL_pos : 0 < L := by linarith
  set N₀ : ℕ := ⌊|τ| ^ 2⌋₊
  have hN₀_ge3 : 3 ≤ N₀ := Nat.le_floor (by push_cast; nlinarith)
  set K : ℕ := Nat.log 2 N₀
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2K_le : 2 ^ K ≤ N₀ := Nat.pow_log_le_self 2 (by omega)
  let blk : ℕ → Finset ℕ := fun k => Finset.Ioc (2 ^ k) (min (2 ^ (k + 1)) N₀)
  have hdisj_blk : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) blk := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hna hnb
    simp only [blk, Finset.mem_Ioc] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt; omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt; omega
  have hdisj_12 : Disjoint (Finset.Icc 1 2) ((Finset.Icc 1 K).biUnion blk) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Icc] at hn1
    rw [Finset.mem_biUnion] at hn2
    rcases hn2 with ⟨k, hk, hnk⟩
    simp only [Finset.mem_Icc, blk, Finset.mem_Ioc] at hk hnk
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1
    omega
  have hunion : Finset.Icc 1 N₀ = Finset.Icc 1 2 ∪ (Finset.Icc 1 K).biUnion blk := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, blk, Finset.mem_Ioc]
    constructor
    · rintro ⟨hn1, hnN⟩
      by_cases hn2 : n ≤ 2
      · exact Or.inl ⟨hn1, hn2⟩
      · right
        set k := Nat.log 2 (n - 1)
        have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hkK : k ≤ K := Nat.log_mono_right (by omega)
        have hlo : 2 ^ k ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
        have hhi : n - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
        exact ⟨k, ⟨hk1, hkK⟩, by omega, le_min (by omega) hnN⟩
    · rintro (⟨h1, h2⟩ | ⟨k, ⟨hk1, _⟩, hlo, hhi⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, (le_min_iff.mp hhi).2⟩
  have h12_bound : ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤ 2 := by
    calc ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖
        ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 2, ‖(n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [Complex.norm_natCast_cpow_of_pos (by omega)]
          have hre : (-((σ : ℂ) + Complex.I * (τ : ℂ))).re = -σ := by simp
          rw [hre]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
      _ = 2 := by simp
  set K₀ : ℕ := ⌊L ^ (3 / 4 : ℝ)⌋₊
  have hblk_bound : ∀ k ∈ Finset.Icc 1 K,
      ‖∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤
        if k ≤ K₀ then C₁ else C₁ * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    set N : ℕ := 2 ^ k
    set M : ℕ := min (2 ^ (k + 1)) N₀
    have hN2 : 2 ≤ N := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hN_le_N₀ : N ≤ N₀ := (Nat.pow_le_pow_right (by norm_num) hkK).trans h2K_le
    have hNM : N ≤ M := le_min (Nat.pow_le_pow_right (by norm_num) (by omega)) hN_le_N₀
    have hM_le_2N : M ≤ 2 * N := (min_le_left _ _).trans (by rw [pow_succ'])
    have hN_le_τ : (N : ℝ) ≤ |τ| ^ 2 :=
      (Nat.cast_le.mpr hN_le_N₀).trans (Nat.floor_le (by positivity))
    have hsum_eq : ∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) =
        ∑ n ∈ Finset.Ioc N M, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      exact cpow_neg_split n hn1 σ τ
    rw [hsum_eq]
    have habel := abel_norm_bound_Ioc N M hNM (fun n => (n : ℝ) ^ (-σ))
      (fun n => (n : ℂ) ^ (-Complex.I * (τ : ℂ)))
      (C₁ * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / L ^ 2))
      (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      (fun m hm => by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have := (Finset.mem_Ico.mp hm).1; exact_mod_cast (by omega : 0 < m)
        exact Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast Nat.le_succ m) (by linarith))
      (fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        exact hVK τ N m hτ hN2 hm'.1 (hm'.2.trans hM_le_2N) hN_le_τ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_mul : (N : ℝ) ^ (-σ) * (N : ℝ) ≤ 1 := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have hbase : ‖∑ n ∈ Finset.Ioc N M, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
        C₁ * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / L ^ 2) := by
      calc ‖∑ n ∈ Finset.Ioc N M, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖
          ≤ (N : ℝ) ^ (-σ) * (C₁ * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / L ^ 2)) := habel
        _ = C₁ * ((N : ℝ) ^ (-σ) * (N : ℝ)) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / L ^ 2) := by ring
        _ ≤ C₁ * 1 * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / L ^ 2) := by gcongr
        _ = C₁ * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / L ^ 2) := by ring
    split_ifs with hleK₀
    · have hexp1 : Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / L ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        have hnn : 0 ≤ c * (Real.log (N : ℝ)) ^ 3 / L ^ 2 := by positivity
        have heq : -c * (Real.log (N : ℝ)) ^ 3 / L ^ 2 = -(c * (Real.log (N : ℝ)) ^ 3 / L ^ 2) := by ring
        linarith
      calc _ ≤ C₁ * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / L ^ 2) := hbase
        _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hexp1 hC₁.le
        _ = C₁ := mul_one C₁
    · push Not at hleK₀
      have hk_gt : L ^ (3 / 4 : ℝ) < (k : ℝ) := by
        have h1 : (K₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hleK₀
        have h2 : L ^ (3 / 4 : ℝ) < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      have hlogN_ge : (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) ≤ Real.log (N : ℝ) := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hN_eq : Real.log (N : ℝ) = (k : ℝ) * Real.log 2 := by
          dsimp [N]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        rw [hN_eq]
        nlinarith [Real.rpow_pos_of_pos hL_pos (3 / 4 : ℝ)]
      have hcube : (1 / 8 : ℝ) * (L ^ (3 / 4 : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ 3 := by
        have h := pow_le_pow_left₀ (by positivity) hlogN_ge 3
        have : ((1 / 2 : ℝ) * L ^ (3 / 4 : ℝ)) ^ 3 = (1 / 8 : ℝ) * (L ^ (3 / 4 : ℝ)) ^ 3 := by ring
        linarith
      have hrpow_eq : (L ^ (3 / 4 : ℝ)) ^ 3 / L ^ 2 = L ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (L ^ (3 / 4 : ℝ)) 3, ← Real.rpow_mul hL_pos.le,
          ← Real.rpow_natCast L 2, ← Real.rpow_sub hL_pos]
        congr 1; norm_num
      have hexp_le : -c * (Real.log (N : ℝ)) ^ 3 / L ^ 2 ≤ -(c / 8) * L ^ (1 / 4 : ℝ) := by
        have hdiv : (1 / 8 : ℝ) * L ^ (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 / L ^ 2 := by
          rw [← hrpow_eq]
          have : (1 / 8 : ℝ) * ((L ^ (3 / 4 : ℝ)) ^ 3 / L ^ 2) =
              ((1 / 8 : ℝ) * (L ^ (3 / 4 : ℝ)) ^ 3) / L ^ 2 := by ring
          rw [this]
          exact div_le_div_of_nonneg_right hcube (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hdiv hc.le
        have hl : -c * (Real.log (N : ℝ)) ^ 3 / L ^ 2 = -(c * ((Real.log (N : ℝ)) ^ 3 / L ^ 2)) := by ring
        linarith
      exact hbase.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC₁.le)
  have hK_le : (K : ℝ) ≤ 4 * L := by
    have h1 : (2 : ℝ) ^ K ≤ |τ| ^ 2 := by
      have : ((2 ^ K : ℕ) : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr h2K_le
      have h2 : (N₀ : ℝ) ≤ |τ| ^ 2 := Nat.floor_le (by positivity)
      simpa using this.trans h2
    have h2 : (K : ℝ) * Real.log 2 ≤ 2 * L := by
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at this
      simpa [L] using this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K]
  have hblks : ‖∑ k ∈ Finset.Icc 1 K, ∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤
      C₁ * L ^ (3 / 4 : ℝ) + 4 * C₁ * L * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)) := by
    calc ‖∑ k ∈ Finset.Icc 1 K, ∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖
        ≤ ∑ k ∈ Finset.Icc 1 K, ‖∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            (if k ≤ K₀ then C₁ else C₁ * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ))) :=
          Finset.sum_le_sum hblk_bound
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            ((if k ≤ K₀ then C₁ else 0) + C₁ * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs <;> linarith [mul_pos hC₁ (Real.exp_pos (-(c / 8) * L ^ (1 / 4 : ℝ)))]
      _ = (∑ k ∈ (Finset.Icc 1 K).filter (· ≤ K₀), C₁) +
            (K : ℝ) * (C₁ * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          congr 1
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ C₁ * L ^ (3 / 4 : ℝ) + 4 * C₁ * L * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)) := by
          have hcard : (((Finset.Icc 1 K).filter (· ≤ K₀)).card : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
            have hsub : (Finset.Icc 1 K).filter (· ≤ K₀) ⊆ Finset.Icc 1 K₀ := fun k hk => by
              have h := Finset.mem_filter.mp hk
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h.1).1, h.2⟩
            have hc1 : ((Finset.Icc 1 K).filter (· ≤ K₀)).card ≤ K₀ := by
              calc _ ≤ (Finset.Icc 1 K₀).card := Finset.card_le_card hsub
                _ = K₀ := by simp
            exact (Nat.cast_le.mpr hc1).trans (Nat.floor_le (by positivity))
          have hpart1 : ∑ _k ∈ (Finset.Icc 1 K).filter (· ≤ K₀), C₁ ≤ C₁ * L ^ (3 / 4 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left hcard hC₁.le
          have hpart2 : (K : ℝ) * (C₁ * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ))) ≤
              4 * C₁ * L * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)) := by
            calc (K : ℝ) * (C₁ * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)))
                ≤ (4 * L) * (C₁ * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ))) :=
                  mul_le_mul_of_nonneg_right hK_le (by positivity)
              _ = 4 * C₁ * L * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)) := by ring
          linarith
  have hEM_bound := hEM σ τ (by linarith) hσ_hi hτ
  have htotal : ‖riemannZeta (σ + Complex.I * τ)‖ ≤
      (C₂ + 2) + C₁ * L ^ (3 / 4 : ℝ) + 4 * C₁ * L * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)) := by
    have hsplit : riemannZeta (σ + Complex.I * τ) =
        (riemannZeta (σ + Complex.I * τ) -
          ∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))) +
        (∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) +
          ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))) := by
      rw [← Finset.sum_biUnion hdisj_blk, ← Finset.sum_union hdisj_12, ← hunion]; ring
    rw [hsplit]
    calc _ ≤ ‖riemannZeta (σ + Complex.I * τ) -
              ∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ +
            (‖∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ +
              ‖∑ k ∈ Finset.Icc 1 K, ∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ C₂ + (2 + (C₁ * L ^ (3 / 4 : ℝ) + 4 * C₁ * L * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)))) := by
          linarith
      _ = _ := by ring
  -- Each of the three terms is ≤ (ε / 3) * L
  have ht1 : C₂ + 2 ≤ (ε / 3) * L := by
    have hA1 : A1 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_ge)
    dsimp [A1] at hA1
    have := (div_le_iff₀ hε).mp hA1
    linarith
  have ht2 : C₁ * L ^ (3 / 4 : ℝ) ≤ (ε / 3) * L := by
    have hA2 : A2 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_ge)
    have h14 : 3 * C₁ / ε ≤ L ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hA2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      dsimp [A2] at h
      rw [← Real.rpow_natCast (3 * C₁ / ε) 4, ← Real.rpow_mul (by positivity)] at h
      norm_num at h
      exact h
    have hmul : C₁ ≤ (ε / 3) * L ^ (1 / 4 : ℝ) := by
      have := (div_le_iff₀ hε).mp h14
      linarith
    have hpow : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by
      rw [← Real.rpow_add hL_pos]; norm_num
    calc C₁ * L ^ (3 / 4 : ℝ) ≤ ((ε / 3) * L ^ (1 / 4 : ℝ)) * L ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (ε / 3) * (L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by ring
      _ = (ε / 3) * L := by rw [hpow]
  have ht3 : 4 * C₁ * L * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)) ≤ (ε / 3) * L := by
    have hA3 : A3 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL_ge)
    have h14 : 8 / c * (Real.log (12 * C₁ / ε) + 1) ≤ L ^ (1 / 4 : ℝ) := by
      by_cases hlog : 0 ≤ Real.log (12 * C₁ / ε) + 1
      · have h := Real.rpow_le_rpow (by positivity) hA3 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        dsimp [A3] at h
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at h
        norm_num at h
        exact h
      · push Not at hlog
        have hneg : 8 / c * (Real.log (12 * C₁ / ε) + 1) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) hlog
        have hpos : 0 < L ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)
        linarith
    have hexp_le : Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ)) ≤ ε / (12 * C₁) := by
      have h1 : Real.log (12 * C₁ / ε) ≤ (c / 8) * L ^ (1 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h14 (by positivity : 0 ≤ c / 8)
        have hsimp : c / 8 * (8 / c * (Real.log (12 * C₁ / ε) + 1)) =
            Real.log (12 * C₁ / ε) + 1 := by field_simp [hc.ne']
        linarith
      have h2 : -(c / 8) * L ^ (1 / 4 : ℝ) ≤ -Real.log (12 * C₁ / ε) := by linarith
      calc Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ))
          ≤ Real.exp (-Real.log (12 * C₁ / ε)) := Real.exp_le_exp.mpr h2
        _ = (Real.exp (Real.log (12 * C₁ / ε)))⁻¹ := Real.exp_neg _
        _ = (12 * C₁ / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / (12 * C₁) := by field_simp
    calc 4 * C₁ * L * Real.exp (-(c / 8) * L ^ (1 / 4 : ℝ))
        ≤ 4 * C₁ * L * (ε / (12 * C₁)) := by gcongr
      _ = (ε / 3) * L := by field_simp [hC₁.ne']; ring
  linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H2_R1_H1_R1
