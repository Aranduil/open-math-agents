import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1_H1_R2

/-
A212844: closing the last even case through 10000.
Credit: @retiredrats
Source: https://oeis.org/A212844

Using the prime-cofactor search with m = 1091906 gives p = 22367.
We verify the resulting index directly. The casting argument follows
@AlfredMelson's witness for 114 in the parent reduction.
-/

theorem OMA.solution : OMA.R_OeisA212844_conjecture_R1_H2_R1_H1_R2.H2 := by
  refine ⟨24422661502, by decide, ?_⟩
  have bridge (n w : ℕ) (hw : w < n) (c : (2 : ZMod n)^(n+2) = w) :
      OeisA212844.a n = w := by
    apply Nat.mod_eq_of_modEq _ hw
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using c
  apply bridge _ _ (by decide)
  change (2 : ZMod 24422661502)^24422661504 = 4794
  reduce_mod_char
