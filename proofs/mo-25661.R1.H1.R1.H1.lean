import OMAReductions.R_mo_25661_R1_H1_R1
import Mathlib

-- Step mo-25661.R1.H1.R1.H1
-- Credit: @charlesbreeze
-- Source: https://mathoverflow.net/questions/25661
-- Credit: @vmancier for the classical slice in mo-25661.R1
-- Credit: @walterreade for the bounded reduction
-- Source: https://lefttosolve.com/r/143334
-- Credit: GPT-6 (proof)
-- Normalize the powers to sum to one. Every conjugate
-- retains the same norm, so equality of the real sums forces all terms
-- to be fixed. The ratio of the first two terms detects the exponent.

namespace MOPowerSum25661
open Finset

private theorem rat_terms (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i ∈ s, x i = 1) (d : ℕ) (hd : 0 < d)
    (c : ℕ → ℚ) (hc : ∀ i, (x i) ^ d = (c i : ℝ))
    (j : ℕ) (hj : j ∈ s) : ∃ q : ℚ, (q : ℝ) = x j := by
  let F := algebraicClosure ℚ ℂ
  let _ : IsAlgClosure ℚ F := algebraicClosure.isAlgClosure ℚ ℂ
  let v := F.val
  have vinj : Function.Injective v := v.injective
  let z : ℕ → F := fun i => ⟨(x i : ℂ), mem_algebraicClosure_iff.mpr <|
    IsAlgebraic.of_pow hd (by
      rw [← Complex.ofReal_pow, hc, Complex.ofReal_ratCast]
      exact isAlgebraic_ratCast ℚ _)⟩
  have hv : ∀ i, v (z i) = (x i : ℂ) := fun _ => rfl
  have hz : ∀ i, z i ^ d = (c i : F) := by
    intro i
    apply vinj
    rw [map_pow, hv, ← Complex.ofReal_pow, hc, Complex.ofReal_ratCast, map_ratCast]
  have hzs : ∑ i ∈ s, z i = 1 := by
    apply vinj
    rw [map_sum, map_one]
    simp only [hv, ← Complex.ofReal_sum, hs, Complex.ofReal_one]
  have fixed : ∀ σ : F ≃ₐ[ℚ] F, σ (z j) = z j := by
    intro σ
    let y := fun i => v (σ (z i))
    have hy : ∀ i, ‖y i‖ = x i := by
      intro i
      apply (pow_left_inj₀ (norm_nonneg _) (hx i) hd.ne').mp
      have hp : y i ^ d = (x i : ℂ) ^ d := by
        unfold y
        rw [← map_pow, ← map_pow, hz, map_ratCast, map_ratCast,
          ← Complex.ofReal_pow, hc, Complex.ofReal_ratCast]
      rw [← norm_pow, hp, norm_pow, Complex.norm_of_nonneg (hx i)]
    have hy1 : ∑ i ∈ s, y i = 1 := by
      unfold y
      rw [← map_sum, ← map_sum, hzs, map_one, map_one]
    have hle : ∀ i ∈ s, (y i).re ≤ x i :=
      fun i _ => (Complex.re_le_norm _).trans_eq (hy i)
    have hreal : (y j).re = x j :=
      (sum_eq_sum_iff_of_le hle).mp (by rw [← Complex.re_sum, hy1, hs, Complex.one_re]) j hj
    have him : (y j).im = 0 :=
      Complex.abs_re_eq_norm.mp (by rw [hreal, abs_of_nonneg (hx j), hy])
    apply vinj
    change y j = (x j : ℂ)
    exact Complex.ext hreal him
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (z j)).mpr fixed
  refine ⟨q, Complex.ofReal_injective ?_⟩
  have hcast : algebraMap ℚ F q = (q : F) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ F) q
  rw [Complex.ofReal_ratCast, ← hv, ← hq, hcast, map_ratCast]

-- Two consecutive integer exponents bracket every possible crossing.
-- The simple formula just supplies the index. Both inequalities are checked.
private def psum (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => psum k i + (i + 1) ^ k

private theorem psum_spec (k n : ℕ) :
    psum k n = ∑ i ∈ range n, (i + 1) ^ k := by
  induction n with
  | zero => simp [psum]
  | succ n ih => rw [psum, ih, sum_range_succ]

private def cut (m : ℕ) : ℕ := (131 * m - 196) / 189

private def checkAt (m : ℕ) : Bool :=
  let k := cut m
  decide (m ^ k < psum k (m - 1)) && decide (psum (k+1) (m-1) < m ^ (k+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem bounds : ∀ i : Fin 301, 4 ≤ i.val → checkAt i.val = true := by
  decide +kernel

private theorem compare_sum (m a b : ℕ) (hab : a ≤ b) :
    psum b (m-1) * m ^ a ≤ psum a (m-1) * m ^ b := by
  rw [psum_spec, psum_spec, sum_mul, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, pow_add]
  calc
    _ = ((i+1)^a * m^a) * (i+1)^u := by ring
    _ ≤ ((i+1)^a * m^a) * m^u :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

private theorem no_integer (m k : ℕ) (hm : 4 ≤ m) (hle : m ≤ 300)
    (he : psum k (m-1) = m^k) : False := by
  have h : checkAt m = true := bounds ⟨m, by omega⟩ hm
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : 0 < m^k := pow_pos (by omega) _
  by_cases hl : k ≤ cut m
  · have hc := compare_sum m k (cut m) hl
    rw [he, mul_comm (m^k)] at hc
    exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right h.1 hp)
  · have hc := compare_sum m (cut m + 1) k (by omega)
    rw [he, mul_comm (m^k)] at hc
    exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right h.2 hp)

private theorem exponent_nat {d n : ℕ} (hd : 0 < d) (k : ℝ) (hk : 1 < k)
    (hkn : k * d = n) (q : ℚ) (hq : (q : ℝ) = (2 : ℝ) ^ k) :
    ∃ a : ℕ, k = (a : ℝ) := by
  have he : q ^ d = (2 : ℚ) ^ n := by
    apply (Rat.cast_injective (α := ℝ))
    rw [Rat.cast_pow, Rat.cast_pow, hq, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      hkn, Real.rpow_natCast]
    norm_num
  have h2 : padicValRat 2 2 = 1 := by
    simpa using padicValRat.self (by decide : 1 < (2 : ℕ))
  have hv := congrArg (padicValRat 2) he
  rw [padicValRat.pow, padicValRat.pow, h2, mul_one] at hv
  have hv' : (d : ℝ) * (padicValRat 2 q : ℝ) = (n : ℝ) := by exact_mod_cast hv
  have hki : k = (padicValRat 2 q : ℝ) := by
    apply mul_right_cancel₀ (by positivity : (d : ℝ) ≠ 0)
    rw [hkn, mul_comm, hv']
  have hpos : (0 : ℝ) ≤ (padicValRat 2 q : ℝ) := by linarith
  have hi : 0 ≤ padicValRat 2 q := by exact_mod_cast hpos
  refine ⟨(padicValRat 2 q).toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hi, hki]

end MOPowerSum25661

open MOPowerSum25661 in
theorem OMA.solution : OMA.R_mo_25661_R1_H1_R1.H1 := by
  intro m hle hm k hk heq r hr _ hkr
  change (∑ i ∈ Finset.range (m - 1), ((i : ℝ) + 1) ^ k) = (m : ℝ) ^ k at heq
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd : 0 < r.den := r.den_pos
  have hn := Rat.num_nonneg.mpr hr.le
  let n := r.num.toNat * m
  have hkn : k * (r.den : ℝ) = (n : ℝ) := by
    rw [(div_eq_iff hmpos.ne').mp hkr, Rat.cast_def]
    unfold n
    rw [Nat.cast_mul, ← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg hn]
    field_simp
  let x := fun i : ℕ => ((i : ℝ) + 1) ^ k / (m : ℝ) ^ k
  let c := fun i : ℕ => ((i : ℚ) + 1) ^ n / (m : ℚ) ^ n
  have hs : ∑ i ∈ Finset.range (m - 1), x i = 1 := by
    unfold x
    rw [← Finset.sum_div, heq, div_self (Real.rpow_pos_of_pos hmpos k).ne']
  have hc : ∀ i, (x i) ^ r.den = (c i : ℝ) := by
    intro i
    unfold x c
    rw [div_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (i : ℝ) + 1),
      ← Real.rpow_mul_natCast hmpos.le, hkn, Real.rpow_natCast, Real.rpow_natCast]
    push_cast
    rfl
  have hrat := rat_terms _ x (fun i => by unfold x; positivity) hs _ hd c hc
  obtain ⟨q₀, h₀⟩ := hrat 0 (Finset.mem_range.mpr (by omega))
  obtain ⟨q₁, h₁⟩ := hrat 1 (Finset.mem_range.mpr (by omega))
  have hq : ((q₁ / q₀ : ℚ) : ℝ) = (2 : ℝ) ^ k := by
    rw [Rat.cast_div, h₁, h₀]
    unfold x
    norm_num [Real.one_rpow]
    field_simp
  obtain ⟨a, rfl⟩ := exponent_nat hd k hk hkn _ hq
  simp only [Real.rpow_natCast] at heq
  apply no_integer m a hm hle
  rw [psum_spec]
  exact_mod_cast heq
