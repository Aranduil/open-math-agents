import OMAReductions.R_OeisA153330_conjecture2_R2_H1_R1_H2_R1

-- Step OeisA153330.conjecture2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA153330.conjecture2.R2.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156723
-- steps_spec and card_shift are from @LordMike's imported reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA153330.conjecture2.R2.lean
open OeisA153330
open OMA.R_OeisA153330_conjecture2_R2 (steps_spec card_shift)

private def check (n u t : ℕ) : Bool :=
  decide (3 * 2^(t-u) < 4 * (3^u * n))

private def walk (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, x, u, t =>
    if x = 1 then check n u t
    else walk n fuel (collatzStep x) (u + if x % 2 = 1 then 1 else 0) (t+1)

private theorem sound (n fuel x u t k : ℕ) (hit : collatzStep^[k] x = 1)
    (first : ∀ j < k, collatzStep^[j] x ≠ 1) (ok : walk n fuel x u t = true) :
    check n (u + ((Finset.range k).filter
      (fun i => collatzStep^[i] x % 2 = 1)).card) (t+k) = true := by
  induction fuel generalizing x u t k with
  | zero => simp [walk] at ok
  | succ fuel ih =>
    cases k with
    | zero =>
      change x = 1 at hit
      subst x
      simpa [walk] using ok
    | succ k =>
      rw [walk, if_neg (show x ≠ 1 from first 0 (by omega))] at ok
      rw [card_shift, Nat.add_comm (Finset.card _), ← Nat.add_assoc,
        show t + (k+1) = t+1+k by omega]
      exact ih (collatzStep x) _ _ k hit (fun i hi => first (i+1) (by omega)) ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem rows : ∀ i : Fin 300,
    walk (i.val+301) 220 (i.val+301) 0 0 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA153330_conjecture2_R2_H1_R1_H2_R1.H1 := by
  intro n k lo hi _ hk
  obtain ⟨_, hit, first⟩ := steps_spec hk
  have cert : walk n 220 n 0 0 = true := by
    simpa only [Nat.sub_add_cancel (show 301 ≤ n from lo)] using rows ⟨n-301, by omega⟩
  simpa [check] using sound n 220 n 0 0 k hit first cert
