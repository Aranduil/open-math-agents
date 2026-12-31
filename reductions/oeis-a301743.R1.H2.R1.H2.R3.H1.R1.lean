import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R3
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# A301743. Power-scale full growth from quadratic significant-part and linear trailing-zero moments

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The full-growth target `OMA.R_oeis_a301743_R1_H2_R1_H2_R3.H1` was merged in PR #404030.

Reduces `OMA.R_oeis_a301743_R1_H2_R1_H2_R3.H1` (power-scale full growth of `Set.range a`)
to two completely scale-free, mutually independent cumulative moment bounds separating the
two orthogonal growth mechanisms of `a i = sigPart (a i) * 10 ^ (v10 (a i))`:

* `H1` (Quadratic significant-part moment):
  `∃ C N, ∀ M ≥ N, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C * M ^ 2`.
  (Strictly weaker than `∑_{i < M} a i ≤ C * M ^ 2`; empirically on A301743 through `M = 30000`,
  `∑_{i < M} sigPart (a i) ≈ 2.6 * M ^ 2`, so `C = 3` suffices.)
* `H2` (Linear trailing-zero moment):
  `∃ C N, ∀ M ≥ N, ∑ i ∈ Finset.range M, v10 (a i) ≤ C * M`.
  (Permits unbounded and even sparse linear `v10 (a i)` spikes while controlling the average;
  empirically on A301743 through `M = 30000`, `∑_{i < M} v10 (a i) ≈ 0.19 * M`, so `C = 1` suffices.)

Neither hypothesis implies the other (`a i = 10 ^ i` satisfies `H1` and fails `H2`;
`a i = 10 ^ (i ^ 2) + 1` satisfies `H2` and fails `H1`), and neither requires any pointwise
`v10` bound or guarded-cut uniqueness assumption.

Proof sketch: given `C1, C2 ≥ 1`, set `T := 4 * C2` and `B := 4 * C1 * 10 ^ T`.
For any base `b > 1` and sufficiently large `k`, put `M := b ^ k / B`. By Markov's
inequality, at most `M / 4` indices `i < M` have `v10 (a i) ≥ T` and at most `M / 4` indices
`i < M` have `sigPart (a i) * 10 ^ T ≥ b ^ k`. Every remaining index (`≥ M / 2` of them)
satisfies `a i = 10 ^ (v10 (a i)) * sigPart (a i) ≤ 10 ^ T * sigPart (a i) < b ^ k`,
producing at least `M / 2 > (b - 1) ^ k` distinct values `< b ^ k` by injectivity of `a`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R3_H1_R1

open OMA.S_oeis_a301743
open scoped Classical

private theorem pow_ten_v10_dvd (x : ℕ) :
    10 ^ min (x.factorization 2) (x.factorization 5) ∣ x := by
  let t := min (x.factorization 2) (x.factorization 5)
  have h2 : 2 ^ t ∣ x :=
    (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd x 2)
  have h5 : 5 ^ t ∣ x :=
    (Nat.pow_dvd_pow 5 (min_le_right _ _)).trans (Nat.ordProj_dvd x 5)
  have hcop : Nat.Coprime (2 ^ t) (5 ^ t) := Nat.Coprime.pow t t (by decide)
  have hmul : 2 ^ t * 5 ^ t ∣ x := hcop.mul_dvd_of_dvd_of_dvd h2 h5
  rw [← mul_pow] at hmul
  simpa using hmul

private theorem eq_pow_ten_mul_sigPart (x : ℕ) :
    10 ^ min (x.factorization 2) (x.factorization 5) *
      (x / 10 ^ min (x.factorization 2) (x.factorization 5)) = x :=
  Nat.mul_div_cancel' (pow_ten_v10_dvd x)

private theorem double_step (u : ℕ) (hu : 0 < u) : 2 * u ^ u ≤ (u + 1) ^ u := by
  have aux (n : ℕ) : (u + n) * u ^ n ≤ u * (u + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (u + (n + 1)) * u ^ (n + 1) ≤ (u + 1) * ((u + n) * u ^ n) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (n * u ^ n)]
      have h2 : (u + 1) * ((u + n) * u ^ n) ≤ (u + 1) * (u * (u + 1) ^ n) :=
        Nat.mul_le_mul_left _ ih
      have h3 : (u + 1) * (u * (u + 1) ^ n) = u * (u + 1) ^ (n + 1) := by
        rw [pow_succ]; ring
      exact h1.trans (h2.trans_eq h3)
  have h := aux u
  have h2u : (u + u) * u ^ u = u * (2 * u ^ u) := by ring
  rw [h2u] at h
  exact Nat.le_of_mul_le_mul_left h hu

/-- Quadratic cumulative bound on the trailing-zero-stripped significant parts `sigPart (a i)`. -/
def H1 : Prop :=
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let sigPart := fun x : ℕ => x / 10 ^ v10 x
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C * M ^ 2

/-- Linear cumulative bound on the decimal trailing-zero valuations `v10 (a i)`. -/
def H2 : Prop :=
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, v10 (a i) ≤ C * M

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R3.H1 := by
  intro hSig hV10 a ha hv b hb
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let sigPart := fun x : ℕ => x / 10 ^ v10 x
  obtain ⟨C1raw, N1, hC1raw⟩ := hSig a ha hv
  obtain ⟨C2raw, N2, hC2raw⟩ := hV10 a ha hv
  let C1 := C1raw + 1
  let C2 := C2raw + 1
  have hC1 : ∀ M ≥ N1, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C1 * M ^ 2 := by
    intro M hM
    exact (hC1raw M hM).trans (Nat.mul_le_mul_right _ (Nat.le_succ C1raw))
  have hC2 : ∀ M ≥ N2, ∑ i ∈ Finset.range M, v10 (a i) ≤ C2 * M := by
    intro M hM
    exact (hC2raw M hM).trans (Nat.mul_le_mul_right _ (Nat.le_succ C2raw))
  let T := 4 * C2
  let B := 4 * C1 * 10 ^ T
  have hT_pos : 0 < T := by dsimp only [T, C2]; positivity
  have hB_pos : 0 < B := by dsimp only [B, C1]; positivity
  let u := b - 1
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hu1 : u + 1 = b := by dsimp only [u]; omega
  let m := 3 * B + B * max N1 N2 + 4
  let k := u * m
  have hstep : 2 * u ^ u ≤ b ^ u := by
    simpa [hu1] using double_step u hu_pos
  have hpow_m : 2 ^ m * u ^ k ≤ b ^ k := by
    have h1 := Nat.pow_le_pow_left hstep m
    rw [mul_pow, ← pow_mul u u m, ← pow_mul b u m] at h1
    exact h1
  have hm_lt : m < 2 ^ m := Nat.lt_pow_self (by decide : 1 < 2)
  have hu_pow_pos : 1 ≤ u ^ k := Nat.one_le_pow k u hu_pos
  have hbk_big : B * max N1 N2 ≤ b ^ k := by
    calc
      B * max N1 N2 ≤ m := by dsimp only [m]; omega
      _ ≤ 2 ^ m := hm_lt.le
      _ ≤ 2 ^ m * u ^ k := Nat.le_mul_of_pos_right _ hu_pow_pos
      _ ≤ b ^ k := hpow_m
  have hbk_dom : 2 * B * u ^ k + B < b ^ k := by
    have h1 : 3 * B + 1 ≤ 2 ^ m := (show 3 * B + 1 ≤ m by dsimp only [m]; omega).trans hm_lt.le
    have h2 : (3 * B + 1) * u ^ k ≤ 2 ^ m * u ^ k := Nat.mul_le_mul_right _ h1
    have h3 : 2 * B * u ^ k + B < (3 * B + 1) * u ^ k := by
      have : B ≤ B * u ^ k := Nat.le_mul_of_pos_right B hu_pow_pos
      nlinarith
    exact h3.trans_le (h2.trans hpow_m)
  refine ⟨k, fun S hS => ?_⟩
  let M := b ^ k / B
  have hM_ge : max N1 N2 ≤ M := (Nat.le_div_iff_mul_le hB_pos).mpr (by rw [Nat.mul_comm]; exact hbk_big)
  have hBM_le : B * M ≤ b ^ k := Nat.mul_div_le (b ^ k) B
  have hM_low : 2 * u ^ k < M := by
    have hgt : b ^ k < B * (M + 1) := by
      have hdm : B * M + b ^ k % B = b ^ k := Nat.div_add_mod (b ^ k) B
      have hmod := Nat.mod_lt (b ^ k) hB_pos
      nlinarith
    nlinarith
  let U := Finset.range M
  let BadV := U.filter (fun i => T ≤ v10 (a i))
  let BadS := U.filter (fun i => b ^ k ≤ sigPart (a i) * 10 ^ T)
  let Good := U.filter (fun i => v10 (a i) < T ∧ sigPart (a i) * 10 ^ T < b ^ k)
  have hBadV : 4 * BadV.card ≤ M := by
    have hsum : T * BadV.card ≤ C2 * M := by
      calc
        T * BadV.card = ∑ _i ∈ BadV, T := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ BadV, v10 (a i) :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ U, v10 (a i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ C2 * M := hC2 M ((le_max_right N1 N2).trans hM_ge)
    have hT_eq : T = 4 * C2 := rfl
    rw [hT_eq] at hsum
    have hmul : C2 * (4 * BadV.card) ≤ C2 * M := by linarith
    exact Nat.le_of_mul_le_mul_left hmul (by dsimp only [C2]; positivity)
  have hBadS : 4 * BadS.card ≤ M := by
    have hsum : b ^ k * BadS.card ≤ (C1 * 10 ^ T * M) * M := by
      calc
        b ^ k * BadS.card = ∑ _i ∈ BadS, b ^ k := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ BadS, sigPart (a i) * 10 ^ T :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ U, sigPart (a i) * 10 ^ T :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∑ i ∈ U, sigPart (a i)) * 10 ^ T := (Finset.sum_mul U _ (10 ^ T)).symm
        _ ≤ (C1 * M ^ 2) * 10 ^ T :=
          Nat.mul_le_mul_right _ (hC1 M ((le_max_left N1 N2).trans hM_ge))
        _ = (C1 * 10 ^ T * M) * M := by ring
    have h4sum := Nat.mul_le_mul_left 4 hsum
    have h4rhs : 4 * ((C1 * 10 ^ T * M) * M) = (B * M) * M := by dsimp only [B]; ring
    rw [h4rhs] at h4sum
    have hle : b ^ k * (4 * BadS.card) ≤ b ^ k * M := by
      calc
        b ^ k * (4 * BadS.card) = 4 * (b ^ k * BadS.card) := by ring
        _ ≤ (B * M) * M := h4sum
        _ ≤ b ^ k * M := Nat.mul_le_mul_right M hBM_le
    exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by omega : 0 < b))
  have hcover : U ⊆ Good ∪ (BadV ∪ BadS) := by
    intro i hi
    by_cases hv1 : T ≤ v10 (a i)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hv1⟩))
    · by_cases hs1 : b ^ k ≤ sigPart (a i) * 10 ^ T
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hs1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, by omega, by omega⟩)
  have hGood_card : M ≤ 2 * Good.card := by
    have hU : M = U.card := (Finset.card_range M).symm
    have hle := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  have himg_sub : Good.image a ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hv_lt, hs_lt⟩ := Finset.mem_filter.mp hi
    apply hS i
    have hpow : 10 ^ v10 (a i) ≤ 10 ^ T := Nat.pow_le_pow_right (by decide) hv_lt.le
    calc
      a i = 10 ^ v10 (a i) * sigPart (a i) := (eq_pow_ten_mul_sigPart (a i)).symm
      _ ≤ 10 ^ T * sigPart (a i) := Nat.mul_le_mul_right _ hpow
      _ = sigPart (a i) * 10 ^ T := Nat.mul_comm _ _
      _ < b ^ k := hs_lt
  have hGood_le_S : Good.card ≤ S.card := by
    have hinj : (Good.image a).card = Good.card :=
      Finset.card_image_of_injective Good hv.2.1
    rw [← hinj]
    exact Finset.card_le_card himg_sub
  change u ^ k < S.card
  omega

end OMA.R_oeis_a301743_R1_H2_R1_H2_R3_H1_R1
