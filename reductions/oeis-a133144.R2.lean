-- Credit: @sunidhiashtekar
import OMAStatements.S_oeis_a133144

/-!
A zero digit at the base of a positive exponent gives a terminal powerback value.
Look along the 96 multiples obtained from a first image by repeatedly multiplying
by three. A bounded suffix check supplies a zero somewhere in this list (H1).
It suffices to transfer convergence back across adjacent entries of the list (H2).
The earlier smooth-core reduction by @manolosake motivates working on first images.
-/

namespace OMA.R_oeis_a133144_R2
open OMA.S_oeis_a133144

def H1 : Prop := ∀ n : ℕ, ∃ j < 96, powerback (3 ^ j * n) = 0

def H2 : Prop :=
  let converges := fun n : ℕ => ∃ k : ℕ, powerback (powerback^[k] n) = powerback^[k] n ∨
    powerback^[k] n = 175 ∨ powerback^[k] n = 78125
  ∀ n j : ℕ, j < 95 →
  converges (3 ^ (j + 1) * powerback n) → converges (3 ^ j * powerback n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133144.main := by
  intro hit transfer n
  let converges := fun x : ℕ => ∃ k : ℕ, powerback (powerback^[k] x) = powerback^[k] x ∨
    powerback^[k] x = 175 ∨ powerback^[k] x = 78125
  have prepend (x : ℕ) (h : converges (powerback x)) : converges x := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
  change converges n
  apply prepend
  obtain ⟨j, hj, hz⟩ := hit (powerback n)
  have terminal : converges (3 ^ j * powerback n) := by
    apply prepend
    rw [hz]
    exact ⟨0, Or.inl (by decide)⟩
  have descend (k : ℕ) (hk : k < 96) (h : converges (3 ^ k * powerback n)) :
      converges (powerback n) := by
    induction k with
    | zero => simpa using h
    | succ k ih => exact ih (by omega) (transfer n k (by omega) h)
  exact descend j hj terminal
end OMA.R_oeis_a133144_R2
