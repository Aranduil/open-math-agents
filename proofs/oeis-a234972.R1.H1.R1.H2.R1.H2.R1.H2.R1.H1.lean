import OMAReductions.R_oeis_a234972_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
A single exponent, 73, works for every safe prime congruent to 7 modulo 8
in the interval. No restriction modulo 7 or 31 and no assumption about a
decomposition of q - 1 into two primes are needed.
-/

namespace OMA.A234972Band

private theorem candidates : ∀ i : Fin 75,
    let q := 607 + 8 * i.val
    q.Prime → (q / 2).Prime → q = 719 ∨ q = 839 ∨ q = 863 ∨ q = 887 ∨ q = 983 := by
  decide +kernel

private theorem excludeSquare (q : ℕ) [NeZero q]
    (h : ∀ i : Fin q, (2 ^ 73 - 1) % q ≠ i.val * i.val % q) :
    ¬ IsSquare ((2 ^ 73 - 1 : ℕ) : ZMod q) := by
  rintro ⟨z, hz⟩
  apply h ⟨z.val, z.val_lt⟩
  simpa only [ZMod.val_natCast, ZMod.val_mul] using congrArg ZMod.val hz

set_option maxRecDepth 8192 in
private theorem uniform {q r : ℕ} (lo : 600 < q) (hi : q ≤ 1200) (hq : q.Prime)
    (hr : r.Prime) (eqn : q = 2*r+1) (h8 : q % 8 = 7) :
    ¬ IsSquare ((2 ^ 73 - 1 : ℕ) : ZMod q) := by
  let i : Fin 75 := ⟨q / 8 - 75, by omega⟩
  have e : 607 + 8 * i.val = q := by dsimp [i]; omega
  have h := candidates i
  dsimp only at h
  rw [e] at h
  have hp : (q / 2).Prime := by rwa [show q / 2 = r by omega]
  rcases h hq hp with rfl | rfl | rfl | rfl | rfl <;> apply excludeSquare <;> decide +kernel

end OMA.A234972Band

theorem OMA.solution : OMA.R_oeis_a234972_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r lo hi hq hr eqn _ _ _ _ h8 _ _
  exact ⟨73, by decide, by omega, OMA.A234972Band.uniform lo hi hq hr eqn h8⟩
