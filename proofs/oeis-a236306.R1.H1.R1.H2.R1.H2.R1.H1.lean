import OMAReductions.R_oeis_a236306_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
Among the 75 numbers congruent to 7 modulo 8 in this interval, only
719 and 839 satisfy the remaining conditions. The same prime 11 works
for both. Check the two nonsquare conditions together by enumerating
the possible square roots, without a table of primitive roots.
-/

namespace OMA.A236306Band

private theorem candidates : ∀ i : Fin 75,
    let q := 607 + 8 * i.val
    q % 5 = 1 ∨ q % 5 = 4 → q.Prime → (q / 2).Prime → q = 719 ∨ q = 839 := by
  decide +kernel

private theorem nonsquares {q x y : ℕ} [NeZero q]
    (h : ∀ i : Fin q, x % q ≠ i.val * i.val % q ∧ y % q ≠ i.val * i.val % q) :
    ¬ IsSquare (x : ZMod q) ∧ ¬ IsSquare (y : ZMod q) := by
  constructor
  · rintro ⟨z, hz⟩
    apply (h ⟨z.val, z.val_lt⟩).1
    simpa only [ZMod.val_natCast, ZMod.val_mul] using congrArg ZMod.val hz
  · rintro ⟨z, hz⟩
    apply (h ⟨z.val, z.val_lt⟩).2
    simpa only [ZMod.val_natCast, ZMod.val_mul] using congrArg ZMod.val hz

end OMA.A236306Band

open OMA.A236306Band in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a236306_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro q r lo hi hq hr eqn _ h8 h5
  let i : Fin 75 := ⟨q / 8 - 75, by omega⟩
  have e : 607 + 8 * i.val = q := by dsimp [i]; omega
  have h := candidates i
  dsimp only at h
  rw [e] at h
  have hp : (q / 2).Prime := by rwa [show q / 2 = r by omega]
  refine ⟨11, by decide, by omega, ?_⟩
  rcases h h5 hq hp with rfl | rfl
  · obtain ⟨ha, hb⟩ := nonsquares (q := 719) (x := 11) (y := Nat.factorial 11)
      (by decide +kernel)
    exact ⟨by decide +kernel, ha, by decide +kernel, hb⟩
  · obtain ⟨ha, hb⟩ := nonsquares (q := 839) (x := 11) (y := Nat.factorial 11)
      (by decide +kernel)
    exact ⟨by decide +kernel, ha, by decide +kernel, hb⟩
