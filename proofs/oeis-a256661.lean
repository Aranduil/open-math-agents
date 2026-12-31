import OMAStatements.S_oeis_a256661
import Mathlib.Data.Nat.Fib.Basic

-- Problem: oeis-a256661, the first two entries of every row of Kimberling's alternating Fibonacci array
-- Upstream: formal-conjectures statements/oeis-a256661.lean:0 (declaration OMA.S_oeis_a256661.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
--
-- Shortening of the existing proof. The odd doubling formula and the Fibonacci
-- recurrence suffice throughout. No claim of a new solution is intended.

open Nat OMA.S_oeis_a256661

/-- Keep the largest entry z below F(2t+4) alongside the first two entries.
Reflecting the least entry in F(2t+5) gives the next row's least entry.
Reflecting z in F(2t+6) gives its second entry, and reflecting the least
entry in that same endpoint gives its new z. -/
theorem OMA.A256661.bounds (t : ℕ) :
    inRow (t + 1) (fib (t + 2) ^ 2) ∧ inRow (t + 1) (threeSquares t) ∧
    ∃ z, inRow (t + 1) z ∧ z + fib (t + 1) ^ 2 = fib (2 * t + 4) ∧
      ∀ x, inRow (t + 1) x →
        (x = fib (t + 2) ^ 2 ∨ threeSquares t ≤ x) ∧
        (x < fib (2 * t + 4) → x ≤ z) := by
  induction t with
  | zero =>
    have h : inRow 1 2 := by
      rw [inRow]
      exact .inr ⟨0, 0, by decide, rfl, by rw [inRow]⟩
    refine ⟨?_, h, 2, h, rfl, ?_⟩
    · rw [inRow]
      exact .inl ⟨rfl, rfl⟩
    · intro x hx
      change (x = 1 ∨ 2 ≤ x) ∧ (x < 3 → x ≤ 2)
      rw [inRow] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨j, _, hj, _⟩
      · omega
      · have : 1 ≤ fib (j + 2) := fib_pos.mpr (by omega)
        omega
  | succ t ih =>
    obtain ⟨hm, _, z, hz, he, bounds⟩ := ih
    have h1 := fib_two_mul_add_one t
    have h3 := fib_two_mul_add_one (t + 1)
    have h5 := fib_two_mul_add_one (t + 2)
    rw [Nat.mul_succ] at h3 ⊢
    rw [Nat.mul_succ, Nat.mul_succ] at h5
    have e3 := fib_add_two (n := 2 * t + 1)
    have e5 := fib_add_two (n := 2 * t + 3)
    have e6 := fib_add_two (n := 2 * t + 4)
    have mono := fib_le_fib_succ (n := 2 * t + 3)
    have pos : 0 < fib (t + 1) ^ 2 := Nat.pow_pos (fib_pos.mpr (by omega))
    unfold threeSquares at bounds ⊢
    simp only [Nat.add_assoc, Nat.reduceAdd] at h3 h5 e3 e5 e6 mono ⊢
    refine ⟨?_, ?_, fib (2 * t + 6) - fib (t + 2) ^ 2, ?_, by omega, ?_⟩
    · rw [inRow]
      refine .inr ⟨2 * t + 2, _, ?_, ?_, hm⟩ <;>
        simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega
    · rw [inRow]
      refine .inr ⟨2 * t + 3, _, ?_, ?_, hz⟩ <;>
        simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega
    · rw [inRow]
      refine .inr ⟨2 * t + 3, _, ?_, ?_, hm⟩ <;>
        simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega
    · intro x hx
      rw [inRow] at hx
      rcases hx with ⟨h, _⟩ | ⟨j, r, lo, eq, hr⟩
      · omega
      have b := bounds r hr
      have recj := fib_add_two (n := j + 1)
      simp only [Nat.add_assoc, Nat.reduceAdd] at recj
      by_cases small : j < 2 * t + 2
      · have := fib_mono (show j + 1 ≤ 2 * t + 2 by omega)
        omega
      by_cases large : 2 * t + 3 < j
      · have := fib_mono (show 2 * t + 6 ≤ j + 2 by omega)
        omega
      have : j = 2 * t + 2 ∨ j = 2 * t + 3 := by omega
      rcases this with rfl | rfl <;>
        simp only [Nat.add_assoc, Nat.reduceAdd] at lo eq recj <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a256661.main := by
  intro t
  obtain ⟨hm, hs, _, _, _, b⟩ := OMA.A256661.bounds t
  refine ⟨hm, hs, ?_, fun x hx => (b x hx).1⟩
  have : 0 < fib (t + 1) ^ 2 := Nat.pow_pos (fib_pos.mpr (by omega))
  unfold threeSquares
  omega
