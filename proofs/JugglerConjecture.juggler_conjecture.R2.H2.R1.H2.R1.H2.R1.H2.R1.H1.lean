import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: FormalConjectures/Wikipedia/JugglerConjecture.lean
namespace OMA.JugglerTime
open JugglerConjecture

def jump (n : ℕ) := if n % 2 = 0 then Nat.sqrt n else Nat.sqrt (n ^ 3)

theorem integer_step : jugglerStep = jump := by
  funext n
  unfold jugglerStep jump
  simp only [Nat.even_iff]
  rw [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt,
      show (3 / 2 : ℝ) = (↑(3 : ℕ) : ℝ) * (1 / 2) by norm_num,
      Real.rpow_natCast_mul (Nat.cast_nonneg n) 3, ← Nat.cast_pow, ← Real.sqrt_eq_rpow,
      Real.nat_floor_real_sqrt_eq_nat_sqrt]

theorem sharp : jugglerStep^[66] 425 = 2 := by
  rw [integer_step]
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem uniform (n : ℕ) (lo : 300 < n) (hi : n ≤ 600) :
    jugglerStep^[67] n = 1 := by
  rw [integer_step]
  have tab : ∀ i : Fin 300, jump^[67] (i.val + 301) = 1 := by
    decide +kernel
  have h := tab ⟨n - 301, by omega⟩
  change jump^[67] (n - 301 + 301) = 1 at h
  rwa [Nat.sub_add_cancel (by omega)] at h

theorem unique {n k : ℕ} (hk : 0 < k) (ret : Function.IsPeriodicPt jugglerStep k n)
    {t : ℕ} (hit : jugglerStep^[t] n = 1) : n = 1 := by
  have one : Function.IsFixedPt jugglerStep 1 := by
    rw [integer_step]
    change jump 1 = 1
    decide +kernel
  have back : jugglerStep^[k * t] n = n := ret.mul_const t
  have ht : t ≤ k * t := Nat.le_mul_of_pos_left _ hk
  calc
    n = jugglerStep^[k * t - t + t] n := by rw [Nat.sub_add_cancel ht, back]
    _ = 1 := by rw [Function.iterate_add_apply, hit]; exact one.iterate _

end OMA.JugglerTime

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k lo hi hn _ hk _ ret
  have := OMA.JugglerTime.unique (n := n) (k := k) (by omega) ret
    (OMA.JugglerTime.uniform n lo hi)
  omega
