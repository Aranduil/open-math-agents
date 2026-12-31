import OMAReductions.R_oeis_a381055_R2

-- Credit: @retiredrats
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/701b27453b86ff2d20823f045c0f8b1854c2a030/proofs/oeis-a381055.R2.H2.lean

/-!
# A381055: the initial signed interval

Source: https://oeis.org/A381055
Credit: @retiredrats

The checker includes both signs and evaluates the original map. Only zero
is skipped. The positive start 435 first hits 1 at step 200.
-/

namespace Small381

open OMA.S_oeis_a381055

def hit : ℕ → ℤ → Bool :=
  Nat.rec (fun x => decide (x=1)) (fun _ r x => if x=1 then true else r (a x))

theorem sound (n : ℕ) (x : ℤ) (h : hit n x = true) : ∃ j : ℕ, a^[j] x = 1 := by
  induction n generalizing x with
  | zero =>
    change decide (x=1) = true at h
    exact ⟨0,of_decide_eq_true h⟩
  | succ n ih =>
    change (if x=1 then true else hit n (a x)) = true at h
    split at h
    · exact ⟨0,by simp_all⟩
    · obtain ⟨j,hj⟩ := ih _ h
      exact ⟨j+1,by rw [Function.iterate_succ_apply,hj]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem full : ∀ i : Fin 1024, i.val ≠ 512 →
    hit 200 ((i.val : ℤ) - 512) = true := by decide +kernel

end Small381

open Small381

theorem OMA.solution : OMA.R_oeis_a381055_R2.H2 := by
  intro x hx h
  let i : Fin 1024 := ⟨(x+512).toNat, by omega⟩
  have hi : (i.val : ℤ) = x+512 := Int.toNat_of_nonneg (by omega)
  have cert := full i (by omega)
  rw [show (i.val : ℤ) - 512 = x by omega] at cert
  exact sound _ x cert
