import OMAReductions.R_Kurepa_kurepa_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @s618392
-- For an odd prime p the alternating series gives (p-1)! e⁻¹ = d - 1/p + δ with |δ| ≤ 1/4 (Real.exp_bound),
-- where d = D_{p-1} is the derangement number. The window in the hypothesis then forces D_{p-1} = p q,
-- and the kernel checks D_{p-1} mod p ≠ 0 for every 3 ≤ p ≤ 600 (here 300 < p ≤ 600).

namespace OMA.KurepaExpWindow

open Finset

/-- `d n = n! * ∑_{i ≤ n} (-1)^i / i!` (the derangement numbers), as an integer recursion. -/
def d : ℕ → ℤ
  | 0 => 1
  | n + 1 => (n + 1) * d n + (-1) ^ (n + 1)

theorem d_real (n : ℕ) :
    (d n : ℝ) = (n.factorial : ℝ) * ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [d]
  | succ n ih =>
    rw [d, sum_range_succ, Nat.factorial_succ]
    push_cast
    rw [ih]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp

/-- `n! e⁻¹` is within `1/4` of `d n + (-1)^(n+1)/(n+1)`, for `n ≥ 2`. -/
theorem near (n : ℕ) (hn : 2 ≤ n) :
    |(n.factorial : ℝ) * Real.exp (-1) - ((d n : ℝ) + (-1) ^ (n + 1) / ((n : ℝ) + 1))| ≤ 1 / 4 := by
  have hb := Real.exp_bound (x := -1) (by simp) (n := n + 2) (by omega)
  have hT : (n.factorial : ℝ) * ∑ m ∈ range (n + 2), (-1 : ℝ) ^ m / (m.factorial : ℝ) =
      (d n : ℝ) + (-1) ^ (n + 1) / ((n : ℝ) + 1) := by
    rw [sum_range_succ, mul_add, ← d_real, Nat.factorial_succ]
    push_cast
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [← hT, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n.factorial)]
  simp only [abs_neg, abs_one, one_pow, one_mul] at hb
  have hf : (0 : ℝ) < n.factorial := by positivity
  calc (n.factorial : ℝ) * |Real.exp (-1) - ∑ m ∈ range (n + 2), (-1 : ℝ) ^ m / (m.factorial : ℝ)|
      ≤ (n.factorial : ℝ) * (((n + 2).succ : ℕ) / (((n + 2).factorial : ℝ) * ((n + 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hb hf.le
    _ = ((n : ℝ) + 3) / (((n : ℝ) + 2) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        field_simp
        ring
    _ ≤ 1 / 4 := by
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have ht : (0 : ℝ) ≤ n - 2 := by linarith
        nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]

def rn (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n + 1 => ((n + 1) * rn p n + (if (n + 1) % 2 = 0 then 1 else p - 1)) % p

theorem cast_rn (p : ℕ) (hp : 1 ≤ p) (n : ℕ) : ((rn p n : ℕ) : ZMod p) = ((d n : ℤ) : ZMod p) := by
  induction n with
  | zero => simp [rn, d, ZMod.natCast_mod]
  | succ n ih =>
    rw [rn, d, ZMod.natCast_mod]
    push_cast
    rw [ih]
    congr 1
    split_ifs with h
    · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), Nat.cast_sub hp, ZMod.natCast_self]
      simp

/-- If `p` is odd, `p ≥ 3` and `rn p (p-1) ≠ 0`, the window around `(p-1)! e⁻¹` is empty. -/
theorem window (p q : ℕ) (h3 : 3 ≤ p) (ho : Odd p) (hr : rn p (p - 1) ≠ 0) :
    ¬ ((p : ℝ) * q - 1 / p < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      ((p - 1).factorial : ℝ) * Real.exp (-1) < (p : ℝ) * q - 1 / ((p : ℝ) + 1)) := by
  rintro ⟨hlo, hhi⟩
  have hnear := near (p - 1) (by omega)
  have hsign : (-1 : ℝ) ^ (p - 1 + 1) = -1 := by
    rw [show p - 1 + 1 = p by omega]; exact ho.neg_one_pow
  have hcast : ((p - 1 : ℕ) : ℝ) + 1 = p := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsign, hcast] at hnear
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hinv : 1 / (p : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinv0 : 0 < 1 / ((p : ℝ) + 1) := by positivity
  have hab := abs_le.mp hnear
  have hneg : (-1 : ℝ) / p = -(1 / p) := by ring
  rw [hneg] at hab
  have hlt : ((d (p - 1) - (p : ℤ) * q : ℤ) : ℝ) < 1 := by push_cast; linarith [hab.1, hab.2]
  have hgt : (-1 : ℝ) < ((d (p - 1) - (p : ℤ) * q : ℤ) : ℝ) := by push_cast; linarith [hab.1, hab.2]
  have hlt' : d (p - 1) - (p : ℤ) * q < 1 := by exact_mod_cast hlt
  have hgt' : -1 < d (p - 1) - (p : ℤ) * q := by exact_mod_cast hgt
  have heq : d (p - 1) = (p : ℤ) * q := by omega
  have hz : ((rn p (p - 1) : ℕ) : ZMod p) = 0 := by
    rw [cast_rn p (by omega), heq]; push_cast; simp
  have hdvd : p ∣ rn p (p - 1) := (ZMod.natCast_eq_zero_iff _ p).mp hz
  have hlt2 : rn p (p - 1) < p := by
    rw [show p - 1 = (p - 2) + 1 by omega, rn]; exact Nat.mod_lt _ (by omega)
  exact hr (Nat.eq_zero_of_dvd_of_lt hdvd hlt2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table : (List.range 598).all (fun i => rn (i + 3) (i + 2) != 0) = true := by
  decide +kernel

theorem rn_ne (p : ℕ) (h3 : 3 ≤ p) (h6 : p ≤ 600) : rn p (p - 1) ≠ 0 := by
  have h := List.all_eq_true.mp table (p - 3) (List.mem_range.mpr (by omega))
  rw [show p - 3 + 3 = p by omega, show p - 3 + 2 = p - 1 by omega] at h
  simpa using h

end OMA.KurepaExpWindow

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro p q hlo hle h2 hp
  exact OMA.KurepaExpWindow.window p q (by omega) (hp.odd_of_ne_two (by omega))
    (OMA.KurepaExpWindow.rn_ne p (by omega) hle)
