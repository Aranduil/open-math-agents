import OMAStatements.S_mo_183107_c2
import Mathlib

/-!
Proof of `mo-183107-c2`:
Writing `s(w) = √(w² + a²)` and `P_m(w) = ∑_{k=0}^m c(m, k) w^{m-k}` with
`c(m, k) = (m + k)! / (k! (m - k)! 2^k)`:
1. For `w > 0`, `w^{m+1/2} Kh m w = √(π/2) e^{-w} P_m(w)` and `P_m' - P_m = -w P_{m-1}` (`m ≥ 1`).
2. Using `s'(w) = w / s(w)`, applying `T a` gives a clean recurrence on
   `B(k, r)(s) = ∑_{j=0}^r (-1)^j C(k, r + j) c(r, j) s^{r-j}`:
   `B(k + 1, r) = B(k, r) - B'(k, r) + s B(k, r - 1)`,
   yielding for `0 ≤ k ≤ n - 1` (and all `w > 0`):
   `(T a)^[k] (e^{-·} P_{n-1}) w = e^{-w} ∑_{r=0}^k B(k, r)(s w) P_{n-1-r}(w)`.
3. One more application of `T a` gives
   `e^{-z} (s^n / z + ∑_{r=0}^{n-1} B(n, r)(s) P_{n-1-r}(z))`.
4. Collecting by powers of `s^p` (`0 ≤ p ≤ n - 1`) and cancelling `C(n, p)` reduces to
   `∑_{j=0}^{⌊N/2⌋} (-1)^j (N! / (2^j j! (N - 2j)!)) P_{N-1-j}(z) = z^{N-1}` for `N ≥ 1`.
   Its coefficient of `z^{N-1-t}` (`1 ≤ t ≤ N - 1`) is a nonzero constant times the `t`-th
   finite difference of the degree-`(t - 1)` polynomial `∏_{v=1}^{t-1} (N - 2x + v)`, hence `0`.
   Summing over `p` gives `(z + s)^n / z * e^{-z}`.
-/

namespace OMA.P_mo_183107_c2

open Finset Nat Polynomial

private noncomputable def c (m k : ℕ) : ℝ :=
  if k ≤ m then ((m + k).factorial : ℝ) / ((k.factorial * (m - k).factorial : ℕ) : ℝ) / 2 ^ k
  else 0

private lemma c_zero (m : ℕ) : c m 0 = 1 := by
  simp [c, Nat.factorial_ne_zero]

private lemma c_eq_zero_of_gt {m k : ℕ} (h : m < k) : c m k = 0 := by
  simp [c, not_le.mpr h]

private lemma c_rec {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    c m (k + 1) = c m k * ((m - k : ℕ) : ℝ) + c (m - 1) (k + 1) := by
  have hk_le : k ≤ m := hk.le
  have hk1_le : k + 1 ≤ m := hk
  simp only [c, hk_le, hk1_le, ↓reduceIte]
  by_cases htop : k + 1 = m
  · have hnot : ¬ (k + 1 ≤ m - 1) := by omega
    simp only [hnot, ↓reduceIte, add_zero]
    have hm_sub : m - k = 1 := by omega
    have hm_sub1 : m - (k + 1) = 0 := by omega
    rw [hm_sub, hm_sub1]
    simp only [Nat.cast_one, mul_one, Nat.factorial_zero, Nat.factorial_one, mul_one]
    have hfac : ((m + (k + 1)).factorial : ℝ) = ((m + k + 1 : ℕ) : ℝ) * ((m + k).factorial : ℝ) := by
      rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hkfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hmk : m + k + 1 = 2 * (k + 1) := by omega
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hfac, hkfac, hmk, pow_succ]
    push_cast
    field_simp [hk1_ne, hkf_ne, h2_ne]
  · have hle_prev : k + 1 ≤ m - 1 := by omega
    simp only [hle_prev, ↓reduceIte]
    have h1 : (m + (k + 1)).factorial = (m + k + 1) * (m + k).factorial := by
      rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
    have h2 : (m - 1 + (k + 1)).factorial = (m + k).factorial := by
      congr 1; omega
    have h3 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have h4 : (m - k).factorial = (m - k) * (m - (k + 1)).factorial := by
      rw [show m - k = (m - (k + 1)) + 1 by omega, Nat.factorial_succ]
    have h5 : m - 1 - (k + 1) = m - (k + 1) - 1 := by omega
    have h6 : (m - (k + 1)).factorial = (m - (k + 1)) * (m - 1 - (k + 1)).factorial := by
      rw [h5, show m - (k + 1) = (m - (k + 1) - 1) + 1 by omega, Nat.factorial_succ]
      simp only [Nat.add_sub_cancel]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ha_ne : ((m - 1 - (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmk_ne : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmk1_ne : ((m - (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [h1, h2, h3, h4, h6, pow_succ]
    push_cast
    field_simp [hk1_ne, hkf_ne, ha_ne, hmk_ne, hmk1_ne, h2_ne]
    have hlin : (m : ℝ) - (k : ℝ) + 1 = ((m - (k + 1) : ℕ) : ℝ) + 2 := by
      have : m - k + 1 = m - (k + 1) + 2 := by omega
      exact_mod_cast this
    have hcast1 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
      exact_mod_cast (Nat.cast_sub hk_le (R := ℝ))
    have hcast2 : ((m - (k + 1) : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
      have := Nat.cast_sub hk1_le (R := ℝ)
      push_cast at this; linarith
    rw [hcast2]
    ring

private noncomputable def P (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), c m k * z ^ (m - k)

private noncomputable def dP (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range m, c m k * ((m - k : ℕ) : ℝ) * z ^ (m - 1 - k)

private lemma P_zero (z : ℝ) : P 0 z = 1 := by
  simp [P, c_zero]

private lemma dP_zero (z : ℝ) : dP 0 z = 0 := by
  simp [dP]

private lemma hasDerivAt_P (m : ℕ) (z : ℝ) : HasDerivAt (P m) (dP m z) z := by
  unfold P dP
  have hterm : ∀ k ∈ range (m + 1),
      HasDerivAt (fun w => c m k * w ^ (m - k)) (c m k * ((m - k : ℕ) : ℝ) * z ^ (m - k - 1)) z := by
    intro k _
    have h := (hasDerivAt_pow (m - k) z).const_mul (c m k)
    simpa only [mul_assoc] using h
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show m - k - 1 = m - 1 - k by omega]

private lemma dP_sub_P {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    dP m z - P m z = -z * P (m - 1) z := by
  unfold dP P
  rw [Finset.sum_range_succ' (fun k => c m k * z ^ (m - k)) m]
  simp only [c_zero, Nat.sub_zero, one_mul]
  rw [Finset.sum_range_succ' (fun k => c (m - 1) k * z ^ (m - 1 - k)) (m - 1)]
  simp only [c_zero, Nat.sub_zero, one_mul]
  have hcomb :
      ∑ k ∈ range m, c m k * ((m - k : ℕ) : ℝ) * z ^ (m - 1 - k) -
        ∑ k ∈ range m, c m (k + 1) * z ^ (m - (k + 1)) =
      - ∑ k ∈ range m, c (m - 1) (k + 1) * z ^ (m - 1 - k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < m := Finset.mem_range.mp hk
    rw [show m - (k + 1) = m - 1 - k by omega, c_rec hm hlt]
    ring
  have htail :
      ∑ k ∈ range m, c (m - 1) (k + 1) * z ^ (m - 1 - k) =
      ∑ k ∈ range (m - 1), c (m - 1) (k + 1) * z ^ (m - 1 - k) := by
    rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
    simp [c_eq_zero_of_gt (by omega : m - 1 < m - 1 + 1)]
  have hzpow : -z * z ^ (m - 1) = - z ^ m := by
    rw [show -z * z ^ (m - 1) = -(z * z ^ (m - 1)) by ring, ← _root_.pow_succ',
      show m - 1 + 1 = m by omega]
  have hmul : -z * ∑ k ∈ range (m - 1), c (m - 1) (k + 1) * z ^ (m - 1 - (k + 1)) =
      - ∑ k ∈ range (m - 1), c (m - 1) (k + 1) * z ^ (m - 1 - k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < m - 1 := Finset.mem_range.mp hk
    have hp : z * z ^ (m - 1 - (k + 1)) = z ^ (m - 1 - k) := by
      rw [← _root_.pow_succ', show m - 1 - (k + 1) + 1 = m - 1 - k by omega]
    calc -z * (c (m - 1) (k + 1) * z ^ (m - 1 - (k + 1)))
        = -(c (m - 1) (k + 1) * (z * z ^ (m - 1 - (k + 1)))) := by ring
      _ = -(c (m - 1) (k + 1) * z ^ (m - 1 - k)) := by rw [hp]
  linarith [hcomb, htail, hzpow, hmul]

private noncomputable def B (k r : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (k.choose (r + j) : ℝ) * c r j * s ^ (r - j)

private noncomputable def dB (k r : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range r, (-1 : ℝ) ^ j * (k.choose (r + j) : ℝ) * c r j * ((r - j : ℕ) : ℝ) * s ^ (r - 1 - j)

private lemma hasDerivAt_B (k r : ℕ) (s : ℝ) : HasDerivAt (B k r) (dB k r s) s := by
  unfold B dB
  have hterm : ∀ j ∈ range (r + 1),
      HasDerivAt (fun t => (-1 : ℝ) ^ j * (k.choose (r + j) : ℝ) * c r j * t ^ (r - j))
        ((-1 : ℝ) ^ j * (k.choose (r + j) : ℝ) * c r j * ((r - j : ℕ) : ℝ) * s ^ (r - j - 1)) s := by
    intro j _
    have h := (hasDerivAt_pow (r - j) s).const_mul ((-1 : ℝ) ^ j * (k.choose (r + j) : ℝ) * c r j)
    simpa only [mul_assoc] using h
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show r - j - 1 = r - 1 - j by omega]

private lemma B_eq_zero_of_lt {k r : ℕ} (h : k < r) (s : ℝ) : B k r s = 0 := by
  unfold B
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Nat.choose_eq_zero_of_lt (by omega : k < r + j)]
  simp

private lemma B_self (k : ℕ) (s : ℝ) : B k k s = s ^ k := by
  unfold B
  rw [Finset.sum_range_succ']
  simp only [pow_zero, add_zero, Nat.choose_self, Nat.cast_one, c_zero, Nat.sub_zero, one_mul]
  have hrest : ∑ j ∈ range k, (-1 : ℝ) ^ (j + 1) * (k.choose (k + (j + 1)) : ℝ) * c k (j + 1) * s ^ (k - (j + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : k < k + (j + 1))]
    simp
  rw [hrest, zero_add]

private lemma B_zero (k : ℕ) (s : ℝ) : B k 0 s = 1 := by
  simp [B, c_zero]

private lemma dB_zero (k : ℕ) (s : ℝ) : dB k 0 s = 0 := by
  simp [dB]

private lemma B_rec (k r : ℕ) (s : ℝ) :
    B (k + 1) r s = B k r s - dB k r s + if 0 < r then s * B k (r - 1) s else 0 := by
  cases r with
  | zero =>
    simp [B_zero, dB_zero]
  | succ r' =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    unfold B dB
    rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * ((k + 1).choose (r' + 1 + j) : ℝ) * c (r' + 1) j * s ^ (r' + 1 - j)) (r' + 1)]
    rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * (k.choose (r' + 1 + j) : ℝ) * c (r' + 1) j * s ^ (r' + 1 - j)) (r' + 1)]
    simp only [pow_zero, add_zero, c_zero, Nat.sub_zero, one_mul, mul_one]
    have hch0 : ((k + 1).choose (r' + 1) : ℝ) = (k.choose (r' + 1) : ℝ) + (k.choose r' : ℝ) := by
      exact_mod_cast (by
        have h := Nat.choose_succ_succ k r'
        simp only [Nat.succ_eq_add_one] at h
        linarith : (k + 1).choose (r' + 1) = k.choose (r' + 1) + k.choose r')
    -- Reindex `s * B k r' s`
    have hmul_s : s * ∑ j ∈ range (r' + 1), (-1 : ℝ) ^ j * (k.choose (r' + j) : ℝ) * c r' j * s ^ (r' - j) =
        (k.choose r' : ℝ) * s ^ (r' + 1) +
        ∑ j ∈ range r', (-1 : ℝ) ^ (j + 1) * (k.choose (r' + 1 + j) : ℝ) * c r' (j + 1) * s ^ (r' - j) := by
      rw [Finset.sum_range_succ' _ r']
      simp only [pow_zero, add_zero, c_zero, Nat.sub_zero, one_mul, mul_one, mul_add]
      have h0 : s * ((k.choose r' : ℝ) * s ^ r') = (k.choose r' : ℝ) * s ^ (r' + 1) := by ring
      rw [h0, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < r' := Finset.mem_range.mp hj
      rw [show r' + (j + 1) = r' + 1 + j by omega]
      have hp : s * s ^ (r' - (j + 1)) = s ^ (r' - j) := by
        rw [← _root_.pow_succ', show r' - (j + 1) + 1 = r' - j by omega]
      calc s * ((-1 : ℝ) ^ (j + 1) * (k.choose (r' + 1 + j) : ℝ) * c r' (j + 1) * s ^ (r' - (j + 1)))
          = (-1 : ℝ) ^ (j + 1) * (k.choose (r' + 1 + j) : ℝ) * c r' (j + 1) * (s * s ^ (r' - (j + 1))) := by ring
        _ = _ := by rw [hp]
    rw [hmul_s]
    have hsum_eq :
        ∑ j ∈ range (r' + 1), (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (r' + 1 + (j + 1)) : ℝ) * c (r' + 1) (j + 1) * s ^ (r' + 1 - (j + 1)) =
        ∑ j ∈ range (r' + 1), (-1 : ℝ) ^ (j + 1) * (k.choose (r' + 1 + (j + 1)) : ℝ) * c (r' + 1) (j + 1) * s ^ (r' + 1 - (j + 1)) -
        ∑ j ∈ range (r' + 1), (-1 : ℝ) ^ j * (k.choose (r' + 1 + j) : ℝ) * c (r' + 1) j * ((r' + 1 - j : ℕ) : ℝ) * s ^ (r' + 1 - 1 - j) +
        ∑ j ∈ range r', (-1 : ℝ) ^ (j + 1) * (k.choose (r' + 1 + j) : ℝ) * c r' (j + 1) * s ^ (r' - j) := by
      have hpad :
          ∑ j ∈ range r', (-1 : ℝ) ^ (j + 1) * (k.choose (r' + 1 + j) : ℝ) * c r' (j + 1) * s ^ (r' - j) =
          ∑ j ∈ range (r' + 1), (-1 : ℝ) ^ (j + 1) * (k.choose (r' + 1 + j) : ℝ) * c r' (j + 1) * s ^ (r' - j) := by
        rw [Finset.sum_range_succ]
        simp [c_eq_zero_of_gt (by omega : r' < r' + 1)]
      rw [hpad, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < r' + 1 := Finset.mem_range.mp hj
      have hch : ((k + 1).choose (r' + 1 + (j + 1)) : ℝ) =
          (k.choose (r' + 1 + (j + 1)) : ℝ) + (k.choose (r' + 1 + j) : ℝ) := by
        exact_mod_cast (by
          have h := Nat.choose_succ_succ k (r' + 1 + j)
          simp only [Nat.succ_eq_add_one] at h
          rw [show r' + 1 + (j + 1) = r' + 1 + j + 1 by omega, h, add_comm] :
          (k + 1).choose (r' + 1 + (j + 1)) = k.choose (r' + 1 + (j + 1)) + k.choose (r' + 1 + j))
      have hcr : c (r' + 1) (j + 1) = c (r' + 1) j * ((r' + 1 - j : ℕ) : ℝ) + c r' (j + 1) := by
        simpa using c_rec (m := r' + 1) (k := j) (by omega) hlt
      rw [hch, hcr, show r' + 1 - (j + 1) = r' - j by omega,
        show r' + 1 - 1 - j = r' - j by omega, pow_succ]
      ring
    rw [hsum_eq, hch0]; ring

private lemma fin_diff_pow : ∀ (t d : ℕ), d < t →
    ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * (j : ℝ) ^ d = 0
  | 0, _, h => by omega
  | t + 1, 0, _ => by
    have hbin : ∑ j ∈ range (t + 2), (-1 : ℝ) ^ j * ((t + 1).choose j : ℝ) = ((-1 : ℝ) + 1) ^ (t + 1) := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun j _ => by ring
    simpa using hbin
  | t + 1, d + 1, h => by
    have hsplit : ∀ f : ℕ → ℝ,
        ∑ j ∈ range (t + 2), (-1 : ℝ) ^ j * ((t + 1).choose j : ℝ) * f j =
        ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * (f j - f (j + 1)) := by
      intro f
      rw [Finset.sum_range_succ' _ (t + 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
      have hstep : ∀ j : ℕ, (-1 : ℝ) ^ (j + 1) * ((t + 1).choose (j + 1) : ℝ) * f (j + 1) =
          (-1 : ℝ) ^ (j + 1) * (t.choose (j + 1) : ℝ) * f (j + 1) -
          (-1 : ℝ) ^ j * (t.choose j : ℝ) * f (j + 1) := by
        intro j
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      have htop :
          f 0 + ∑ j ∈ range (t + 1), (-1 : ℝ) ^ (j + 1) * (t.choose (j + 1) : ℝ) * f (j + 1) =
          ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * f j := by
        have hs : ∑ j ∈ range (t + 2), (-1 : ℝ) ^ j * (t.choose j : ℝ) * f j =
            f 0 + ∑ j ∈ range (t + 1), (-1 : ℝ) ^ (j + 1) * (t.choose (j + 1) : ℝ) * f (j + 1) := by
          rw [Finset.sum_range_succ' _ (t + 1)]
          simp [add_comm]
        rw [← hs, Finset.sum_range_succ _ (t + 1)]
        simp
      have hsub : ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * (f j - f (j + 1)) =
          ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * f j -
          ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * f (j + 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hsplit (fun j => (j : ℝ) ^ (d + 1))]
    have hpow_diff : ∀ j : ℕ,
        (j : ℝ) ^ (d + 1) - ((j + 1 : ℕ) : ℝ) ^ (d + 1) =
        - ∑ u ∈ range (d + 1), ((d + 1).choose u : ℝ) * (j : ℝ) ^ u := by
      intro j
      have hbin : ((j + 1 : ℕ) : ℝ) ^ (d + 1) =
          ∑ u ∈ range (d + 2), ((d + 1).choose u : ℝ) * (j : ℝ) ^ u := by
        push_cast
        rw [add_pow]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hbin, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul]
      ring
    have hrew :
        ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * ((j : ℝ) ^ (d + 1) - ((j + 1 : ℕ) : ℝ) ^ (d + 1)) =
        - ∑ u ∈ range (d + 1), ((d + 1).choose u : ℝ) *
            ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * (j : ℝ) ^ u := by
      calc _ = ∑ j ∈ range (t + 1), - ∑ u ∈ range (d + 1),
                  ((d + 1).choose u : ℝ) * ((-1 : ℝ) ^ j * (t.choose j : ℝ) * (j : ℝ) ^ u) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hpow_diff j, mul_neg, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun u _ => by ring
        _ = - ∑ j ∈ range (t + 1), ∑ u ∈ range (d + 1),
                  ((d + 1).choose u : ℝ) * ((-1 : ℝ) ^ j * (t.choose j : ℝ) * (j : ℝ) ^ u) := by
                rw [Finset.sum_neg_distrib]
        _ = - ∑ u ∈ range (d + 1), ∑ j ∈ range (t + 1),
                  ((d + 1).choose u : ℝ) * ((-1 : ℝ) ^ j * (t.choose j : ℝ) * (j : ℝ) ^ u) := by
                rw [Finset.sum_comm]
        _ = _ := by
                congr 1; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    rw [hrew]
    have hzero : ∑ u ∈ range (d + 1), ((d + 1).choose u : ℝ) *
        ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * (j : ℝ) ^ u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hut : u < t := by have := Finset.mem_range.mp hu; omega
      rw [fin_diff_pow t u hut, mul_zero]
    rw [hzero, neg_zero]

private lemma fin_diff_poly (t : ℕ) (q : Polynomial ℝ) (h : q.natDegree < t) :
    ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * q.eval (j : ℝ) = 0 := by
  have heval : ∀ j : ℕ, q.eval (j : ℝ) = ∑ d ∈ range t, q.coeff d * (j : ℝ) ^ d := by
    intro j
    rw [Polynomial.eval_eq_sum_range' h]
  calc ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * q.eval (j : ℝ)
      = ∑ j ∈ range (t + 1), ∑ d ∈ range t, q.coeff d * ((-1 : ℝ) ^ j * (t.choose j : ℝ) * (j : ℝ) ^ d) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [heval j, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ d ∈ range t, q.coeff d * ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * (j : ℝ) ^ d := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun d hd => by
          rw [fin_diff_pow t d (Finset.mem_range.mp hd), mul_zero]

private lemma P_id {N : ℕ} (hN : 1 ≤ N) (z : ℝ) :
    ∑ j ∈ range (N / 2 + 1),
      (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
        P (N - 1 - j) z = z ^ (N - 1) := by
  unfold P
  have hexp :
      ∑ j ∈ range (N / 2 + 1),
        (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
          ∑ u ∈ range (N - j), c (N - 1 - j) u * z ^ (N - 1 - j - u) =
      ∑ t ∈ range N,
        (∑ j ∈ (range (t + 1)).filter (fun j => 2 * j ≤ N),
          (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
            c (N - 1 - j) (t - j)) * z ^ (N - 1 - t) := by
    have hrew_inner : ∀ j ∈ range (N / 2 + 1),
        (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
          ∑ u ∈ range (N - j), c (N - 1 - j) u * z ^ (N - 1 - j - u) =
        ∑ t ∈ range N,
          (if j ≤ t then
            (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
              c (N - 1 - j) (t - j) * z ^ (N - 1 - t)
          else 0) := by
      intro j hj
      have hjN : 2 * j ≤ N := by have := Finset.mem_range.mp hj; omega
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => j + u) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_range, Finset.mem_filter] at hu ⊢; omega
      · intro u₁ _ u₂ _ heq; omega
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        exact ⟨t - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro u _; rw [show j + u - j = u by omega, show N - 1 - (j + u) = N - 1 - j - u by omega]; ring
    calc _ = ∑ j ∈ range (N / 2 + 1), ∑ t ∈ range N,
              (if j ≤ t then
                (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
                  c (N - 1 - j) (t - j) * z ^ (N - 1 - t)
              else 0) := Finset.sum_congr rfl hrew_inner
      _ = ∑ t ∈ range N, ∑ j ∈ range (N / 2 + 1),
              (if j ≤ t then
                (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
                  c (N - 1 - j) (t - j) * z ^ (N - 1 - t)
              else 0) := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
  have hlen : ∀ j ∈ range (N / 2 + 1), N - 1 - j + 1 = N - j := by
    intro j hj; have := Finset.mem_range.mp hj; omega
  have hstep0 :
      ∑ j ∈ range (N / 2 + 1),
        (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
          ∑ u ∈ range (N - 1 - j + 1), c (N - 1 - j) u * z ^ (N - 1 - j - u) =
      ∑ t ∈ range N,
        (∑ j ∈ (range (t + 1)).filter (fun j => 2 * j ≤ N),
          (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
            c (N - 1 - j) (t - j)) * z ^ (N - 1 - t) := by
    rw [← hexp]
    refine Finset.sum_congr rfl fun j hj => by rw [hlen j hj]
  rw [hstep0]
  conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
  have ht0 :
      (∑ j ∈ (range 1).filter (fun j => 2 * j ≤ N),
        (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
          c (N - 1 - j) (0 - j)) * z ^ (N - 1 - 0) = z ^ (N - 1) := by
    have hfilt : (range 1).filter (fun j => 2 * j ≤ N) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hfilt, Finset.sum_singleton]
    simp [c_zero, Nat.factorial_ne_zero]
  have htail :
      ∑ t ∈ range (N - 1),
        (∑ j ∈ (range (t + 2)).filter (fun j => 2 * j ≤ N),
          (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
            c (N - 1 - j) (t + 1 - j)) * z ^ (N - 1 - (t + 1)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have htl : t < N - 1 := Finset.mem_range.mp ht
    set T := t + 1
    have hT1 : 1 ≤ T := by omega
    have hTN : T ≤ N - 1 := by omega
    let q : Polynomial ℝ := ∏ v ∈ range t, (C ((N : ℝ) + (v : ℝ) + 1) - C 2 * X)
    have hq_deg : q.natDegree < T := by
      have h1 : q.natDegree ≤ t := by
        show (∏ v ∈ range t, (C ((N : ℝ) + (v : ℝ) + 1) - C 2 * X)).natDegree ≤ t
        clear ht htl hT1 hTN q T
        induction t with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ]
          have hd1 : (C ((N : ℝ) + (m : ℝ) + 1) - C 2 * X).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le
              ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih hd1)
      omega
    have hsum_eq :
        ∑ j ∈ (range (T + 1)).filter (fun j => 2 * j ≤ N),
          (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
            c (N - 1 - j) (T - j) =
        ((N.factorial : ℝ) / ((2 : ℝ) ^ T * (T.factorial : ℝ) * ((N - 1 - T).factorial : ℝ))) *
          ∑ j ∈ range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * q.eval (j : ℝ) := by
      rw [Finset.mul_sum]
      have hext :
          ∑ j ∈ (range (T + 1)).filter (fun j => 2 * j ≤ N),
            (-1 : ℝ) ^ j * ((N.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((N - 2 * j).factorial : ℝ))) *
              c (N - 1 - j) (T - j) =
          ∑ j ∈ range (T + 1),
            ((N.factorial : ℝ) / ((2 : ℝ) ^ T * (T.factorial : ℝ) * ((N - 1 - T).factorial : ℝ))) *
              ((-1 : ℝ) ^ j * (T.choose j : ℝ) * q.eval (j : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjT : j ≤ T := by have := Finset.mem_range.mp hj; omega
        have hqeval : q.eval (j : ℝ) = ∏ v ∈ range t, ((N : ℝ) - 2 * (j : ℝ) + (v : ℝ) + 1) := by
          simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X]
          refine Finset.prod_congr rfl fun v _ => by ring
        rw [hqeval]
        by_cases h2j : 2 * j ≤ N
        · simp only [h2j, ↓reduceIte]
          have hle_c : T - j ≤ N - 1 - j := by omega
          simp only [c, hle_c, ↓reduceIte]
          have htop_eq : N - 1 - j + (T - j) = N - 2 * j + t := by omega
          have hbot_eq : N - 1 - j - (T - j) = N - 1 - T := by omega
          have hprod_fac :
              ((N - 2 * j + t).factorial : ℝ) =
              ((N - 2 * j).factorial : ℝ) * ∏ v ∈ range t, ((N : ℝ) - 2 * (j : ℝ) + (v : ℝ) + 1) := by
            have hgen : ∀ a t' : ℕ, ((a + t').factorial : ℝ) =
                (a.factorial : ℝ) * ∏ v ∈ range t', ((a : ℝ) + (v : ℝ) + 1) := by
              intro a t'
              induction t' with
              | zero => simp
              | succ t' ih =>
                rw [show a + (t' + 1) = (a + t') + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
                  ih, Finset.prod_range_succ]
                push_cast; ring
            have hg := hgen (N - 2 * j) t
            rw [hg]; congr 1
            refine Finset.prod_congr rfl fun v _ => by
              rw [Nat.cast_sub h2j]; push_cast; ring
          have hpow2 : (2 : ℝ) ^ T = (2 : ℝ) ^ j * (2 : ℝ) ^ (T - j) := by
            rw [← pow_add, show j + (T - j) = T by omega]
          have hch : (T.choose j : ℝ) * ((j.factorial : ℝ) * ((T - j).factorial : ℝ)) = (T.factorial : ℝ) := by
            rw [← mul_assoc]
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjT
          have h2j_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
          have h2tj_ne : (2 : ℝ) ^ (T - j) ≠ 0 := pow_ne_zero _ two_ne_zero
          have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have htjf_ne : ((T - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hTf_ne : (T.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hn2jf_ne : ((N - 2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hn1Tf_ne : ((N - 1 - T).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [htop_eq, hbot_eq, hprod_fac, hpow2]
          push_cast [Nat.cast_mul]
          field_simp [h2j_ne, h2tj_ne, hjf_ne, htjf_ne, hTf_ne, hn2jf_ne, hn1Tf_ne]
          rw [← hch]; ring
        · simp only [h2j, ↓reduceIte]
          have hv_mem : 2 * j - N - 1 ∈ range t := by
            rw [Finset.mem_range]; omega
          have hzero : ∏ v ∈ range t, ((N : ℝ) - 2 * (j : ℝ) + (v : ℝ) + 1) = 0 :=
            Finset.prod_eq_zero hv_mem (by
              have hcast : ((2 * j - N - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - (N : ℝ) - 1 := by
                have hge : N + 1 ≤ 2 * j := by omega
                have hsub : ((2 * j - (N + 1) : ℕ) : ℝ) = 2 * (j : ℝ) - ((N : ℝ) + 1) := by
                  exact_mod_cast (Nat.cast_sub hge (R := ℝ))
                rw [show 2 * j - N - 1 = 2 * j - (N + 1) by omega, hsub]; ring
              rw [hcast]; ring)
          rw [hzero]; ring
      exact hext
    rw [hsum_eq, fin_diff_poly T q hq_deg, mul_zero, zero_mul]
  rw [show N - 1 - 0 = N - 1 by omega] at ht0
  simp only [Nat.sub_add_cancel hN, Nat.sub_zero]
  rw [ht0, htail, zero_add]

private lemma iter_T_eq (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, k ≤ n - 1 → ∀ w : ℝ, 0 < w →
      ((OMA.S_mo_183107_c2.T a)^[k] (fun u => Real.exp (-u) * P (n - 1) u)) w =
        Real.exp (-w) * ∑ r ∈ range (k + 1), B k r (Real.sqrt (w ^ 2 + a ^ 2)) * P (n - 1 - r) w
  | 0, _, w, _ => by
    simp [B_zero]
  | k + 1, hk, w, hw => by
    rw [Function.iterate_succ_apply']
    have hfn_eq : (OMA.S_mo_183107_c2.T a)^[k] (fun u => Real.exp (-u) * P (n - 1) u) =ᶠ[nhds w]
        fun u => Real.exp (-u) * ∑ r ∈ range (k + 1), B k r (Real.sqrt (u ^ 2 + a ^ 2)) * P (n - 1 - r) u := by
      filter_upwards [Ioi_mem_nhds hw] with u hu
      exact iter_T_eq a hn k (by omega) u hu
    have hpos : 0 < w ^ 2 + a ^ 2 := by positivity
    have hs : HasDerivAt (fun u => Real.sqrt (u ^ 2 + a ^ 2)) (w / Real.sqrt (w ^ 2 + a ^ 2)) w := by
      have hsq : HasDerivAt (fun u => u ^ 2 + a ^ 2) (2 * w) w := by
        simpa using (hasDerivAt_pow 2 w).add_const (a ^ 2)
      convert hsq.sqrt hpos.ne' using 1
      ring
    have hterm_deriv : ∀ r ∈ range (k + 1),
        HasDerivAt (fun u => B k r (Real.sqrt (u ^ 2 + a ^ 2)) * P (n - 1 - r) u)
          (dB k r (Real.sqrt (w ^ 2 + a ^ 2)) * (w / Real.sqrt (w ^ 2 + a ^ 2)) * P (n - 1 - r) w +
            B k r (Real.sqrt (w ^ 2 + a ^ 2)) * dP (n - 1 - r) w) w := by
      intro r _
      exact ((hasDerivAt_B k r _).comp w hs).mul (hasDerivAt_P (n - 1 - r) w)
    have hsum_deriv := HasDerivAt.fun_sum hterm_deriv
    have hexp_deriv : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-w)) w := by
      simpa using (hasDerivAt_id w).neg.exp
    have htotal := (hexp_deriv.mul hsum_deriv).congr_of_eventuallyEq hfn_eq
    change ((OMA.S_mo_183107_c2.T a)^[k] (fun u => Real.exp (-u) * P (n - 1) u)) w -
        Real.sqrt (w ^ 2 + a ^ 2) / w *
          deriv ((OMA.S_mo_183107_c2.T a)^[k] (fun u => Real.exp (-u) * P (n - 1) u)) w = _
    rw [hfn_eq.eq_of_nhds, htotal.deriv]
    set s := Real.sqrt (w ^ 2 + a ^ 2)
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hw_ne : w ≠ 0 := hw.ne'
    have hlin :
        Real.exp (-w) * ∑ r ∈ range (k + 1), B k r s * P (n - 1 - r) w -
          s / w * (-Real.exp (-w) * ∑ r ∈ range (k + 1), B k r s * P (n - 1 - r) w +
            Real.exp (-w) * ∑ r ∈ range (k + 1),
              (dB k r s * (w / s) * P (n - 1 - r) w + B k r s * dP (n - 1 - r) w)) =
        Real.exp (-w) * ∑ r ∈ range (k + 1),
          ((B k r s - dB k r s) * P (n - 1 - r) w + s * B k r s * P (n - 1 - (r + 1)) w) := by
      have hterm_eq : ∀ r ∈ range (k + 1),
          B k r s * P (n - 1 - r) w +
            s / w * (B k r s * P (n - 1 - r) w -
              (dB k r s * (w / s) * P (n - 1 - r) w + B k r s * dP (n - 1 - r) w)) =
          (B k r s - dB k r s) * P (n - 1 - r) w + s * B k r s * P (n - 1 - (r + 1)) w := by
        intro r hr
        have hr_le : r ≤ k := by have := Finset.mem_range.mp hr; omega
        have hm_pos : 1 ≤ n - 1 - r := by omega
        have hd := dP_sub_P hm_pos w
        have hidx : n - 1 - r - 1 = n - 1 - (r + 1) := by omega
        rw [hidx] at hd
        field_simp [hw_ne, hs_ne]
        linear_combination -(s * B k r s) * hd
      rw [← Finset.sum_congr rfl hterm_eq]
      rw [show Real.exp (-w) * ∑ r ∈ range (k + 1), B k r s * P (n - 1 - r) w -
            s / w * (-Real.exp (-w) * ∑ r ∈ range (k + 1), B k r s * P (n - 1 - r) w +
              Real.exp (-w) * ∑ r ∈ range (k + 1),
                (dB k r s * (w / s) * P (n - 1 - r) w + B k r s * dP (n - 1 - r) w)) =
          Real.exp (-w) * (∑ r ∈ range (k + 1), B k r s * P (n - 1 - r) w +
            s / w * (∑ r ∈ range (k + 1), B k r s * P (n - 1 - r) w -
              ∑ r ∈ range (k + 1),
                (dB k r s * (w / s) * P (n - 1 - r) w + B k r s * dP (n - 1 - r) w))) by ring]
      congr 1
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hlin]
    congr 1
    -- Combine via `B_rec`
    rw [Finset.sum_add_distrib]
    have hshift :
        ∑ r ∈ range (k + 1), s * B k r s * P (n - 1 - (r + 1)) w =
        ∑ r ∈ range (k + 2), (if 0 < r then s * B k (r - 1) s else 0) * P (n - 1 - r) w := by
      rw [Finset.sum_range_succ' _ (k + 1)]
      simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
    have hpad :
        ∑ r ∈ range (k + 1), (B k r s - dB k r s) * P (n - 1 - r) w =
        ∑ r ∈ range (k + 2), (B k r s - dB k r s) * P (n - 1 - r) w := by
      rw [Finset.sum_range_succ _ (k + 1)]
      have hzB : B k (k + 1) s = 0 := B_eq_zero_of_lt (Nat.lt_succ_self k) s
      have hzdB : dB k (k + 1) s = 0 := by
        unfold dB
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Nat.choose_eq_zero_of_lt (by omega : k < k + 1 + j)]
        simp
      rw [hzB, hzdB]; ring
    rw [hshift, hpad, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [B_rec k r s]; ring

end OMA.P_mo_183107_c2

theorem OMA.solution : type_of% @OMA.S_mo_183107_c2.main := by
  intro n hn a z hz
  open OMA.P_mo_183107_c2 in
  have hkh_eq : ∀ (m : ℕ) (w : ℝ), 0 < w →
      w ^ ((m + 1 : ℕ) - (1 / 2 : ℝ)) * OMA.S_mo_183107_c2.Kh m w =
        Real.sqrt (Real.pi / 2) * (Real.exp (-w) * P m w) := by
    intro m w hw
    unfold OMA.S_mo_183107_c2.Kh P
    have hsqrt : Real.sqrt (Real.pi / (2 * w)) = Real.sqrt (Real.pi / 2) / Real.sqrt w := by
      rw [show Real.pi / (2 * w) = (Real.pi / 2) / w by ring, Real.sqrt_div (div_nonneg Real.pi_pos.le (by norm_num))]
    have hpow : w ^ ((m + 1 : ℕ) - (1 / 2 : ℝ)) / Real.sqrt w = w ^ m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hw]
      have : ((m + 1 : ℕ) : ℝ) - 1 / 2 - 1 / 2 = (m : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hsqrt]
    have hrew :
        w ^ ((m + 1 : ℕ) - (1 / 2 : ℝ)) *
          (Real.sqrt (Real.pi / 2) / Real.sqrt w * Real.exp (-w) *
            ∑ k ∈ Finset.range (m + 1),
              ((m + k).factorial : ℝ) / ((k.factorial * (m - k).factorial : ℕ) : ℝ) / (2 * w) ^ k) =
        Real.sqrt (Real.pi / 2) * Real.exp (-w) *
          (w ^ m * ∑ k ∈ Finset.range (m + 1),
              ((m + k).factorial : ℝ) / ((k.factorial * (m - k).factorial : ℕ) : ℝ) / (2 * w) ^ k) := by
      rw [← hpow]; ring
    rw [hrew, Finset.mul_sum, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m := by have := Finset.mem_range.mp hk; omega
    simp only [c, hk_le, ↓reduceIte, mul_pow]
    have hwm : w ^ m = w ^ (m - k) * w ^ k := by rw [← pow_add, show m - k + k = m by omega]
    have hwk_ne : w ^ k ≠ 0 := pow_ne_zero _ hw.ne'
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hwm]; field_simp [hwk_ne, h2k_ne]
  have hrhs_eq :
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ n * z ^ (-(1 / 2 : ℝ)) * OMA.S_mo_183107_c2.Kh 0 z =
        Real.sqrt (Real.pi / 2) * (Real.exp (-z) * ((z + Real.sqrt (z ^ 2 + a ^ 2)) ^ n / z)) := by
    unfold OMA.S_mo_183107_c2.Kh
    simp [Finset.range_one]
    have hsqrt : Real.sqrt (Real.pi / (2 * z)) = Real.sqrt (Real.pi / 2) / Real.sqrt z := by
      rw [show Real.pi / (2 * z) = (Real.pi / 2) / z by ring, Real.sqrt_div (div_nonneg Real.pi_pos.le (by norm_num))]
    have hz_eq : z ^ (-(2⁻¹ : ℝ)) / Real.sqrt z = 1 / z := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hz, show -(2⁻¹ : ℝ) - 1 / 2 = -1 by norm_num,
        Real.rpow_neg_one, one_div]
    rw [hsqrt]
    rw [show (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ n * z ^ (-(2⁻¹ : ℝ)) *
          (Real.sqrt (Real.pi / 2) / Real.sqrt z * Real.exp (-z)) =
        Real.sqrt (Real.pi / 2) * (Real.exp (-z) *
          ((z + Real.sqrt (z ^ 2 + a ^ 2)) ^ n * (z ^ (-(2⁻¹ : ℝ)) / Real.sqrt z))) by ring]
    rw [hz_eq, Real.sqrt_div Real.pi_pos.le]; ring
  -- Scale invariance of `(T a)^[k]` on `Ioi 0`
  have hT_scale : ∀ (k : ℕ) (α : ℝ) (f : ℝ → ℝ) (w : ℝ), 0 < w →
      ((OMA.S_mo_183107_c2.T a)^[k] (fun u => α * f u)) w =
        α * ((OMA.S_mo_183107_c2.T a)^[k] f) w := by
    intro k α f
    induction k with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev : (OMA.S_mo_183107_c2.T a)^[k] (fun u => α * f u) =ᶠ[nhds w]
          fun u => α * ((OMA.S_mo_183107_c2.T a)^[k] f) u := by
        filter_upwards [Ioi_mem_nhds hw] with u hu
        exact ih u hu
      change ((OMA.S_mo_183107_c2.T a)^[k] (fun u => α * f u)) w -
          Real.sqrt (w ^ 2 + a ^ 2) / w * deriv ((OMA.S_mo_183107_c2.T a)^[k] (fun u => α * f u)) w =
        α * (((OMA.S_mo_183107_c2.T a)^[k] f) w -
          Real.sqrt (w ^ 2 + a ^ 2) / w * deriv ((OMA.S_mo_183107_c2.T a)^[k] f) w)
      rw [hev.eq_of_nhds, hev.deriv_eq, deriv_const_mul_field]
      ring
  have hT_congr : ∀ (k : ℕ) (f g : ℝ → ℝ), (∀ w, 0 < w → f w = g w) → ∀ w, 0 < w →
      ((OMA.S_mo_183107_c2.T a)^[k] f) w = ((OMA.S_mo_183107_c2.T a)^[k] g) w := by
    intro k f g hfg
    induction k with
    | zero => exact hfg
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev : (OMA.S_mo_183107_c2.T a)^[k] f =ᶠ[nhds w] (OMA.S_mo_183107_c2.T a)^[k] g := by
        filter_upwards [Ioi_mem_nhds hw] with u hu
        exact ih u hu
      change ((OMA.S_mo_183107_c2.T a)^[k] f) w -
          Real.sqrt (w ^ 2 + a ^ 2) / w * deriv ((OMA.S_mo_183107_c2.T a)^[k] f) w =
        ((OMA.S_mo_183107_c2.T a)^[k] g) w -
          Real.sqrt (w ^ 2 + a ^ 2) / w * deriv ((OMA.S_mo_183107_c2.T a)^[k] g) w
      rw [hev.eq_of_nhds, hev.deriv_eq]
  have hlhs_congr := hT_congr n
    (fun w => w ^ ((n : ℝ) - 1 / 2) * OMA.S_mo_183107_c2.Kh (n - 1) w)
    (fun w => Real.sqrt (Real.pi / 2) * (Real.exp (-w) * P (n - 1) w))
    (fun w hw => by
      have := hkh_eq (n - 1) w hw
      rwa [show n - 1 + 1 = n by omega] at this)
    z hz
  rw [hlhs_congr, hT_scale n _ _ z hz, hrhs_eq]
  congr 1
  -- Apply `T a` once to `(T a)^[n - 1] (e^{-·} P (n - 1))`
  nth_rw 1 [show n = (n - 1) + 1 by omega]
  rw [Function.iterate_succ_apply']
  have hfn_eq : (OMA.S_mo_183107_c2.T a)^[n - 1] (fun u => Real.exp (-u) * P (n - 1) u) =ᶠ[nhds z]
      fun u => Real.exp (-u) * ∑ r ∈ Finset.range n, B (n - 1) r (Real.sqrt (u ^ 2 + a ^ 2)) * P (n - 1 - r) u := by
    filter_upwards [Ioi_mem_nhds hz] with u hu
    have := iter_T_eq a hn (n - 1) le_rfl u hu
    rwa [show n - 1 + 1 = n by omega] at this
  have hpos : 0 < z ^ 2 + a ^ 2 := by positivity
  set s := Real.sqrt (z ^ 2 + a ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hz_ne : z ≠ 0 := hz.ne'
  have hs_deriv : HasDerivAt (fun u => Real.sqrt (u ^ 2 + a ^ 2)) (z / s) z := by
    have hsq : HasDerivAt (fun u => u ^ 2 + a ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).add_const (a ^ 2)
    convert hsq.sqrt hpos.ne' using 1
    ring
  have hterm_deriv : ∀ r ∈ Finset.range n,
      HasDerivAt (fun u => B (n - 1) r (Real.sqrt (u ^ 2 + a ^ 2)) * P (n - 1 - r) u)
        (dB (n - 1) r s * (z / s) * P (n - 1 - r) z + B (n - 1) r s * dP (n - 1 - r) z) z := by
    intro r _
    exact ((hasDerivAt_B (n - 1) r _).comp z hs_deriv).mul (hasDerivAt_P (n - 1 - r) z)
  have hexp_deriv : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_id z).neg.exp
  have htotal := (hexp_deriv.mul (HasDerivAt.fun_sum hterm_deriv)).congr_of_eventuallyEq hfn_eq
  change ((OMA.S_mo_183107_c2.T a)^[n - 1] (fun u => Real.exp (-u) * P (n - 1) u)) z -
      Real.sqrt (z ^ 2 + a ^ 2) / z *
        deriv ((OMA.S_mo_183107_c2.T a)^[n - 1] (fun u => Real.exp (-u) * P (n - 1) u)) z = _
  rw [hfn_eq.eq_of_nhds, htotal.deriv]
  have hstep :
      Real.exp (-z) * ∑ r ∈ Finset.range n, B (n - 1) r s * P (n - 1 - r) z -
        s / z * (-Real.exp (-z) * ∑ r ∈ Finset.range n, B (n - 1) r s * P (n - 1 - r) z +
          Real.exp (-z) * ∑ r ∈ Finset.range n,
            (dB (n - 1) r s * (z / s) * P (n - 1 - r) z + B (n - 1) r s * dP (n - 1 - r) z)) =
      Real.exp (-z) * (s ^ n / z + ∑ r ∈ Finset.range n, B n r s * P (n - 1 - r) z) := by
    have hsplit_term : ∀ r ∈ Finset.range n,
        B (n - 1) r s * P (n - 1 - r) z +
          s / z * (B (n - 1) r s * P (n - 1 - r) z -
            (dB (n - 1) r s * (z / s) * P (n - 1 - r) z + B (n - 1) r s * dP (n - 1 - r) z)) =
        (B (n - 1) r s - dB (n - 1) r s) * P (n - 1 - r) z +
          (if r < n - 1 then s * B (n - 1) r s * P (n - 1 - (r + 1)) z else s ^ n / z) := by
      intro r hr
      have hr_lt : r < n := Finset.mem_range.mp hr
      by_cases hlast : r < n - 1
      · simp only [hlast, ↓reduceIte]
        have hd := dP_sub_P (m := n - 1 - r) (by omega) z
        rw [show n - 1 - r - 1 = n - 1 - (r + 1) by omega] at hd
        field_simp [hz_ne, hs_ne]
        linear_combination -(s * B (n - 1) r s) * hd
      · have hreq : r = n - 1 := by omega
        simp only [hlast, ↓reduceIte]
        subst hreq
        simp only [Nat.sub_self, P_zero, dP_zero, B_self]
        have hsn : s * s ^ (n - 1) = s ^ n := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        field_simp [hz_ne, hs_ne]
        linarith [hsn]
    have hsum1 :
        Real.exp (-z) * ∑ r ∈ Finset.range n, B (n - 1) r s * P (n - 1 - r) z -
          s / z * (-Real.exp (-z) * ∑ r ∈ Finset.range n, B (n - 1) r s * P (n - 1 - r) z +
            Real.exp (-z) * ∑ r ∈ Finset.range n,
              (dB (n - 1) r s * (z / s) * P (n - 1 - r) z + B (n - 1) r s * dP (n - 1 - r) z)) =
        Real.exp (-z) * ∑ r ∈ Finset.range n,
          ((B (n - 1) r s - dB (n - 1) r s) * P (n - 1 - r) z +
            (if r < n - 1 then s * B (n - 1) r s * P (n - 1 - (r + 1)) z else s ^ n / z)) := by
      rw [← Finset.sum_congr rfl hsplit_term]
      rw [show Real.exp (-z) * ∑ r ∈ Finset.range n, B (n - 1) r s * P (n - 1 - r) z -
            s / z * (-Real.exp (-z) * ∑ r ∈ Finset.range n, B (n - 1) r s * P (n - 1 - r) z +
              Real.exp (-z) * ∑ r ∈ Finset.range n,
                (dB (n - 1) r s * (z / s) * P (n - 1 - r) z + B (n - 1) r s * dP (n - 1 - r) z)) =
          Real.exp (-z) * (∑ r ∈ Finset.range n, B (n - 1) r s * P (n - 1 - r) z +
            s / z * (∑ r ∈ Finset.range n, B (n - 1) r s * P (n - 1 - r) z -
              ∑ r ∈ Finset.range n,
                (dB (n - 1) r s * (z / s) * P (n - 1 - r) z + B (n - 1) r s * dP (n - 1 - r) z))) by ring]
      congr 1
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsum1]
    congr 1
    rw [Finset.sum_add_distrib]
    have hite :
        ∑ r ∈ Finset.range n,
          (if r < n - 1 then s * B (n - 1) r s * P (n - 1 - (r + 1)) z else s ^ n / z) =
        s ^ n / z + ∑ r ∈ Finset.range n, (if 0 < r then s * B (n - 1) (r - 1) s else 0) * P (n - 1 - r) z := by
      conv_lhs => arg 1; rw [show n = (n - 1) + 1 by omega]
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte]
      rw [add_comm]
      congr 1
      conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
      simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r < n - 1 := Finset.mem_range.mp hr
      simp [hlt]
    rw [hite]
    have hcomb :
        ∑ r ∈ Finset.range n, (B (n - 1) r s - dB (n - 1) r s) * P (n - 1 - r) z +
          ∑ r ∈ Finset.range n, (if 0 < r then s * B (n - 1) (r - 1) s else 0) * P (n - 1 - r) z =
        ∑ r ∈ Finset.range n, B n r s * P (n - 1 - r) z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := B_rec (n - 1) r s
      rw [show n - 1 + 1 = n by omega] at this
      rw [this]; ring
    linarith [hcomb]
  rw [hstep]
  congr 1
  -- Collect `∑ r ∈ range n, B n r s * P (n - 1 - r) z` by powers `s ^ p` (`p = r - j`).
  have hcollect :
      ∑ r ∈ Finset.range n, B n r s * P (n - 1 - r) z =
      ∑ p ∈ Finset.range n,
        s ^ p * (n.choose p : ℝ) *
          ∑ j ∈ Finset.range ((n - p) / 2 + 1),
            (-1 : ℝ) ^ j * (((n - p).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((n - p - 2 * j).factorial : ℝ))) *
              P (n - p - 1 - j) z := by
    have h1 :
        ∑ r ∈ Finset.range n, B n r s * P (n - 1 - r) z =
        ∑ r ∈ Finset.range n, ∑ j ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ j * (n.choose (r + j) : ℝ) * c r j * s ^ (r - j) * P (n - 1 - r) z := by
      refine Finset.sum_congr rfl fun r _ => by unfold B; rw [Finset.sum_mul]
    rw [h1]
    have hswap :
        ∑ r ∈ Finset.range n, ∑ j ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ j * (n.choose (r + j) : ℝ) * c r j * s ^ (r - j) * P (n - 1 - r) z =
        ∑ p ∈ Finset.range n, ∑ j ∈ Finset.range ((n - p) / 2 + 1),
          if p + j < n then
            (-1 : ℝ) ^ j * (n.choose (p + 2 * j) : ℝ) * c (p + j) j * s ^ p * P (n - 1 - (p + j)) z
          else 0 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.1 - x.2, x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx hnz
        simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
        have hch_nz : n.choose (x.1 + x.2) ≠ 0 := fun hz => hnz (by simp [hz])
        have hle : x.1 + x.2 ≤ n := Nat.le_of_not_lt fun hlt => hch_nz (Nat.choose_eq_zero_of_lt hlt)
        omega
      · intro x₁ hx₁ _ x₂ hx₂ _ heq
        obtain ⟨r1, j1⟩ := x₁
        obtain ⟨r2, j2⟩ := x₂
        simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        obtain ⟨h1, h2⟩ := heq
        subst h2
        congr 1; omega
      · intro y hy hnz
        obtain ⟨p, j⟩ := y
        simp only [Finset.mem_sigma, Finset.mem_range] at hy
        by_cases hlt : p + j < n
        · refine ⟨⟨p + j, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_, by simp⟩
          simp only [hlt, ↓reduceIte] at hnz
          dsimp only at hnz ⊢
          rw [show p + j + j = p + 2 * j by omega, show p + j - j = p by omega]
          exact hnz
        · simp [hlt] at hnz
      · intro x hx _
        obtain ⟨r, j⟩ := x
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        have hadd : r - j + j = r := by omega
        have hlt : r - j + j < n := by omega
        dsimp only
        rw [if_pos hlt, hadd, show r - j + 2 * j = r + j by omega]
    rw [hswap]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpn : p < n := Finset.mem_range.mp hp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : 2 * j ≤ n - p := by have := Finset.mem_range.mp hj; omega
    by_cases hlt : p + j < n
    · simp only [hlt, ↓reduceIte]
      have hj_le_pj : j ≤ p + j := by omega
      simp only [c, hj_le_pj, ↓reduceIte]
      rw [show p + j + j = p + 2 * j by omega, show p + j - j = p by omega,
        show n - 1 - (p + j) = n - p - 1 - j by omega]
      have hch1 : (n.choose (p + 2 * j) : ℝ) * (((p + 2 * j).factorial : ℝ) * ((n - (p + 2 * j)).factorial : ℝ)) =
          (n.factorial : ℝ) := by
        rw [← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : p + 2 * j ≤ n)
      have hch2 : (n.choose p : ℝ) * ((p.factorial : ℝ) * ((n - p).factorial : ℝ)) = (n.factorial : ℝ) := by
        rw [← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : p ≤ n)
      have hsub : n - (p + 2 * j) = n - p - 2 * j := by omega
      rw [hsub] at hch1
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
      have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpf_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2jf_ne : ((p + 2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnp2jf_ne : ((n - p - 2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast [Nat.cast_mul]
      field_simp [h2j_ne, hjf_ne, hpf_ne, hp2jf_ne, hnp2jf_ne]
      have hEq : (n.choose (p + 2 * j) : ℝ) * ((p + 2 * j).factorial : ℝ) * ((n - p - 2 * j).factorial : ℝ) =
          (n.choose p : ℝ) * (p.factorial : ℝ) * ((n - p).factorial : ℝ) := by linarith
      rw [show (n.choose (p + 2 * j) : ℝ) * ((p + 2 * j).factorial : ℝ) * P (n - p - 1 - j) z * ((n - p - 2 * j).factorial : ℝ) =
          ((n.choose (p + 2 * j) : ℝ) * ((p + 2 * j).factorial : ℝ) * ((n - p - 2 * j).factorial : ℝ)) * P (n - p - 1 - j) z by ring]
      rw [hEq]; ring
    · -- `p + j = n`, impossible since `2 * j ≤ n - p` and `p < n`!
      omega
  rw [hcollect]
  have hsum_pid :
      ∑ p ∈ Finset.range n,
        s ^ p * (n.choose p : ℝ) *
          ∑ j ∈ Finset.range ((n - p) / 2 + 1),
            (-1 : ℝ) ^ j * (((n - p).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((n - p - 2 * j).factorial : ℝ))) *
              P (n - p - 1 - j) z =
      ∑ p ∈ Finset.range n, s ^ p * (n.choose p : ℝ) * z ^ (n - p - 1) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpn : p < n := Finset.mem_range.mp hp
    rw [P_id (by omega : 1 ≤ n - p) z]
  rw [hsum_pid]
  have hbin : (z + s) ^ n = ∑ p ∈ Finset.range (n + 1), (n.choose p : ℝ) * s ^ p * z ^ (n - p) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hbin, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, add_div]
  rw [add_comm]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpn : p < n := Finset.mem_range.mp hp
  have hzpow : z ^ (n - p) = z ^ (n - p - 1) * z := by
    conv_lhs => rw [show n - p = (n - p - 1) + 1 by omega, pow_succ]
  rw [hzpow]; field_simp [hz_ne]
