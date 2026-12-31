import OMAReductions.R_OeisA108301_conjecture_R2

/-!
Proof of `OMA.R_OeisA108301_conjecture_R2.H2`, establishing Lucas primality criterion for odd
integers `s >= 5` not divisible by `3`. We cast the witness base `g` into `ZMod s`, translate
the modular remainder hypotheses into equations and disequations in `ZMod s`, and apply
Mathlib's `lucas_primality`.
-/

private lemma natCast_pow_eq_one_iff_mod {s g k : ℕ} (hs : 1 < s) :
    ((g : ZMod s) ^ k = 1) ↔ g ^ k % s = 1 := by
  have h1 : (1 : ZMod s) = ((1 : ℕ) : ZMod s) := by simp
  rw [← Nat.cast_pow, h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs]

theorem OMA.solution : OMA.R_OeisA108301_conjecture_R2.H2 := by
  intro s hs _ _ ⟨g, hg1, hgq⟩
  have hs1 : 1 < s := by omega
  refine lucas_primality s (g : ZMod s) ((natCast_pow_eq_one_iff_mod hs1).mpr hg1) ?_
  intro q hq hqdvd hcontra
  exact hgq q hq hqdvd ((natCast_pow_eq_one_iff_mod hs1).mp hcontra)
