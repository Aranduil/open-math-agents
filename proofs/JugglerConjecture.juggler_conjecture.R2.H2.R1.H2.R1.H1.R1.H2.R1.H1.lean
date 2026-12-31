import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: FormalConjectures/Wikipedia/JugglerConjecture.lean
namespace OMA.JugglerDrop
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

/-- Test at the current value and at most b further terms, stopping at a strict drop. -/
def below (n : ℕ) : ℕ → ℕ → Bool
  | 0, z => decide (z < n)
  | b + 1, z => if z < n then true else below n b (jump z)

theorem sound (n b z : ℕ) (h : below n b z = true) :
    ∃ j ≤ b, jump^[j] z < n := by
  induction b generalizing z with
  | zero =>
    exact ⟨0, le_rfl, of_decide_eq_true (show decide (z < n) = true from h)⟩
  | succ b ih =>
    by_cases hz : z < n
    · exact ⟨0, by omega, hz⟩
    · rw [below, if_neg hz] at h
      obtain ⟨j, hj, hlt⟩ := ih _ h
      exact ⟨j + 1, by omega, by rw [Function.iterate_succ_apply]; exact hlt⟩

set_option maxHeartbeats 3000000 in
theorem descent (n : ℕ) (hn : 1 < n) (hl : n ≤ 2048) :
    ∃ j ≤ 70, jugglerStep^[j] n < n := by
  rw [integer_step]
  have tab : (List.range 2049).all (fun m => if m < 2 then true else below m 70 m) =
      true := by
    decide +kernel
  have h := List.all_eq_true.mp tab n (List.mem_range.mpr (by omega))
  rw [if_neg (by omega)] at h
  exact sound _ _ _ h

theorem sharp : ∀ i : Fin 70, 193 ≤ jugglerStep^[i.val] 193 := by
  rw [integer_step]
  decide +kernel

theorem converge (n : ℕ) (hn : 0 < n) (hl : n ≤ 2048) :
    ∃ j : ℕ, jugglerStep^[j] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · exact ⟨0, h⟩
    obtain ⟨u, _, hu⟩ := descent n (by omega) hl
    have hp := OMA.R_JugglerConjecture_juggler_conjecture_R2.iterate_pos hn u
    obtain ⟨v, hv⟩ := ih _ hu hp (hu.le.trans hl)
    exact ⟨v + u, by rw [Function.iterate_add_apply, hv]⟩

end OMA.JugglerDrop

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n k _ hi hn _ hk _ ret
  obtain ⟨j, hj⟩ := OMA.JugglerDrop.converge n (by omega) (by omega)
  have atOne : Function.IsFixedPt JugglerConjecture.jugglerStep 1 := by
    rw [OMA.JugglerDrop.integer_step]
    change OMA.JugglerDrop.jump 1 = 1
    decide +kernel
  have per : Function.IsPeriodicPt JugglerConjecture.jugglerStep k n := ret
  have back : JugglerConjecture.jugglerStep^[k * j] n = n := per.mul_const j
  have le : j ≤ k * j := Nat.le_mul_of_pos_left _ (by omega)
  have h := show JugglerConjecture.jugglerStep^[k * j - j] 1 = 1 from atOne.iterate _
  have h' : n = 1 := by
    calc
      n = JugglerConjecture.jugglerStep^[k * j - j + j] n := by
        rw [Nat.sub_add_cancel le, back]
      _ = 1 := by rw [Function.iterate_add_apply, hj, h]
  omega
