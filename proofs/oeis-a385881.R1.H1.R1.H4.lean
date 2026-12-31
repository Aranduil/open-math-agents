import OMAReductions.R_oeis_a385881_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

theorem OMA.solution : OMA.R_oeis_a385881_R1_H1_R1.H4 := by
  intro L c r hL eval h
  have van : analyticOrderAt L 1 = (r : ℕ∞) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hL).mpr
    constructor
    · intro k hk
      by_contra ne
      exact hk.not_ge (h.2 (show k ∈ {m : ℕ | c m ≠ 0} from
        by change c k ≠ 0; rw [eval k]; exact mul_ne_zero (pow_ne_zero k (by norm_num : (-1:ℂ) ≠ 0)) ne))
    · intro zero
      exact h.1 (by rw [eval r,zero,mul_zero])
  rw [hL.meromorphicOrderAt_eq,van,ENat.map_natCast]
  rfl
