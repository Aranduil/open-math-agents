import OMAReductions.R_bb25_two_mode_2x_5_3_R1

-- Credit: @PythonProgrammer77. Parent reduction by @MattGaiser.
-- The two estimates are proved on paper with an integer checker, not
-- yet in Lean. The first is a uniform specialization of Matveev's
-- inequality for three rational numbers. See Theorem 2 of
-- https://math.colgate.edu/~integers/n33/n33.pdf .
namespace OMA.R_bb25_two_mode_2x_5_3_R1_H2_R1

-- Relative separation for an arbitrary coefficient of at most j bits.
def H1 : Prop :=
  ∀ j n r a : ℕ, 4 ≤ j → 1 ≤ n → 1 ≤ r → 2 ≤ a →
    n < 2^j → r < 2^j → a < 2^j → 2^n < 3^r*a →
    2^n < 2^(100000000000 * (j+1)^2) * (3^r*a - 2^n)

-- Finite rotation check. The lower bound here uses just 56 bits of
-- relative precision. A tangent interval and a modular search suffice.
def H2 : Prop :=
  ∀ k r p : ℕ, 64 ≤ k → k < 2^48 → r < k+4 → (p = 9 ∨ p = 11) →
    2^(k+4) < 3^r * (3*k+p) →
    2^(k+4) < 2^56 * (3^r * (3*k+p) - 2^(k+4))

theorem tail_exponent (i : ℕ) (hi : 48 ≤ i) :
    100000000000 * (i+3+1)^2 + (i+3) ≤ 2^i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2 i]
    have h : 4 * i ≤ i^2 := by nlinarith
    nlinarith

theorem short_error (k : ℕ) (h : 64 ≤ k) :
    2^56 * (3*k+5) ≤ 2^(k+4) := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1+4 = k+4+1 by omega, pow_succ]
    omega

set_option maxHeartbeats 2500000 in
theorem initial : ∀ k : Fin 64, ∀ r : Fin 68,
    (3^r.val*(3*k.val+9) < 2^(k.val+4)+k.val+5 ∨
      2^(k.val+4)+3*k.val+5 < 3^r.val*(3*k.val+9)) ∧
    (3^r.val*(3*k.val+11) < 2^(k.val+4)+k.val+5 ∨
      2^(k.val+4)+3*k.val+5 < 3^r.val*(3*k.val+11)) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_bb25_two_mode_2x_5_3_R1.H2 := by
  intro large finite k r p q hk hp hq e
  have pow : 2^(k+4) = 16*2^k := by rw [pow_add, Nat.mul_comm]; rfl
  have small : k < 2^k := Nat.lt_pow_self (by decide)
  have hr : r < k+4 := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) bad
    have h' := Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) (k+4)
    have h'' := Nat.mul_le_mul_left (3^r) (show 2 ≤ 3*k+p by omega)
    omega
  have above : 2^(k+4) < 3^r*(3*k+p) := by omega
  have diff : 3^r*(3*k+p) - 2^(k+4) = k+5+2*q := by omega
  by_cases lo : k < 64
  · have h := initial ⟨k,lo⟩ ⟨r,by omega⟩
    simp only at h
    rcases hp with rfl | rfl <;> omega
  by_cases mid : k < 2^48
  · have h := finite k r p (by omega) mid hr hp above
    rw [diff] at h
    have l := short_error k (by omega)
    omega
  let i := Nat.log 2 k
  have ip : 2^i ≤ k := Nat.pow_log_le_self 2 (by omega)
  have iq : k < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) k
  have hi : 48 ≤ i := (Nat.le_log_iff_pow_le (by decide : 1 < (2:ℕ))
    (by omega : k ≠ 0)).mpr (by omega)
  have wide : 4*k < 2^(i+3) := by
    rw [show i+3 = i+1+2 by omega, pow_add]
    omega
  have rp : 1 ≤ r := by
    by_contra! h
    have er : r = 0 := by omega
    rw [er,pow_zero,one_mul] at above
    omega
  have h := large (i+3) (k+4) r (3*k+p) (by omega) (by omega) rp
    (by omega) (by omega) (by omega) (by omega) above
  rw [diff] at h
  have l := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 100000000000 * (i+3+1)^2 + (i+3) ≤ k+4 from
      le_trans (tail_exponent i hi) (by omega))
  rw [pow_add] at l
  exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_left _
    (show k+5+2*q ≤ 2^(i+3) by omega)) l)) h

end OMA.R_bb25_two_mode_2x_5_3_R1_H2_R1
