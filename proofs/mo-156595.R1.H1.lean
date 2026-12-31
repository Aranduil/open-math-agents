import OMAReductions.R_mo_156595_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_156595_R1.H1 := by
  open OMA.S_mo_156595 in
  intro m t s hm he
  obtain ⟨he, hs⟩ := he
  change |((t.choose 3 + s.choose 2 : ℕ) : ℝ) - (Real.sqrt (2 * (m : ℝ))) ^ 3 / 6| ≤ 12 * (m : ℝ)
  have ht : 2 ≤ t := by
    by_contra h
    have : t = 0 ∨ t = 1 := by omega
    rcases this with h | h <;> subst t <;> simp at * <;> omega
  have h2 := Nat.choose_succ_right_eq t 1
  have h3 := Nat.choose_succ_right_eq t 2
  have hS := Nat.choose_succ_right_eq s 1
  rw [Nat.choose_one_right] at h2 hS
  have h2r : (t.choose 2 : ℝ) * 2 = (t:ℝ)*((t:ℝ)-1) := by
    have hh : (t.choose 2 : ℝ)*2 = (t:ℝ) * (↑(t-1):ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega : 1 ≤ t)] at hh
    simpa using hh
  have h3r : (t.choose 3 : ℝ) * 3 = (t.choose 2 : ℝ) * ((t:ℝ)-2) := by
    have hh : (t.choose 3 : ℝ)*3 = (t.choose 2 : ℝ) * (↑(t-2):ℝ) := by exact_mod_cast h3
    rw [Nat.cast_sub ht] at hh
    simpa using hh
  have hSr : (s.choose 2 : ℝ) * 2 = (s:ℝ)*((s:ℝ)-1) := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · have hs1 : 1 ≤ s := by omega
      have hh : (s.choose 2 : ℝ)*2 = (s:ℝ)*(↑(s-1):ℝ) := by exact_mod_cast hS
      rw [Nat.cast_sub hs1] at hh
      simpa using hh
  have hm' : (m:ℝ) = t.choose 2 + (s:ℝ) := by exact_mod_cast he
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hs' : (s:ℝ) < t := by exact_mod_cast hs
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  let x : ℝ := Real.sqrt (2*(m:ℝ))
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = 2*(m:ℝ) := Real.sq_sqrt (by positivity)
  have hlow : (t:ℝ)-1 ≤ x := by nlinarith
  have hhigh : x ≤ (t:ℝ)+1 := by
    have : (s:ℝ)+1 ≤ t := by exact_mod_cast hs
    nlinarith
  have hcl : ((t:ℝ)-1)^3 ≤ x^3 := pow_le_pow_left₀ (by linarith) hlow _
  have hch : x^3 ≤ ((t:ℝ)+1)^3 := pow_le_pow_left₀ hx hhigh _
  have hts : 0 ≤ (t:ℝ) - 1 := by linarith
  have htpos : 0 ≤ (t:ℝ) := by positivity
  have hs1 : (s:ℝ) + 1 ≤ t := by exact_mod_cast hs
  have hprod : (t.choose 3 : ℝ)*6 = (t:ℝ)*((t:ℝ)-1)*((t:ℝ)-2) := by
    linear_combination 2*h3r + ((t:ℝ)-2)*h2r
  have hsq : (t:ℝ)^2 ≤ 4*(m:ℝ) := by nlinarith
  rw [Nat.cast_add]
  change |(t.choose 3 : ℝ) + (s.choose 2 : ℝ) - x^3/6| ≤ _
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((t:ℝ)-(s:ℝ)), mul_nonneg hs0 (show 0 ≤ (t:ℝ)-(s:ℝ) by linarith)]
