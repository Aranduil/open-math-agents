import OMAReductions.R_oeis_a392329_R2_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-! A finite invariant set absorbs every trajectory in this band within 22 steps. -/

namespace OMA.A392329Bound

open OMA.S_oeis_a392329

-- Both cycles and the values on at least twenty of the 600 forward orbits.
-- The proof only uses the bound and closure checked below.
private def core : List ℕ := [
  7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
  71, 73, 79, 89, 97, 103, 107, 109, 113, 131, 139, 167, 181, 197,
  223, 227, 239, 283, 367, 439, 523, 547, 593, 619, 643, 719, 743,
  769, 787, 863, 1087, 1373, 1429, 1543, 1667, 1699, 2039, 2203,
  2447, 3559, 4271, 4723, 5179, 8009, 13219, 14683]

private lemma stable (x : ℕ) (hx : x ∈ core) : x ≤ 1374019 ∧ g x ∈ core := by
  have h : core.all (fun y => decide (y ≤ 1374019) && core.contains (g y)) = true := by
    decide +kernel
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] using
    List.all_eq_true.mp h x hx

private lemma bounded_core (x : ℕ) (hx : x ∈ core) (k : ℕ) : g^[k] x ≤ 1374019 := by
  induction k generalizing x with
  | zero => exact (stable x hx).1
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (stable x hx).2

-- Each step outside the core must respect the same numerical bound.
private def enters : ℕ → ℕ → Bool
  | 0, x => core.contains x
  | t + 1, x => core.contains x || (decide (x ≤ 1374019) && enters t (g x))

private lemma bounded (t x : ℕ) (h : enters t x = true) :
    ∀ k : ℕ, g^[k] x ≤ 1374019 := by
  induction t generalizing x with
  | zero =>
    simp only [enters, List.contains_iff_mem] at h
    exact bounded_core x h
  | succ t ih =>
    simp only [enters, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
      decide_eq_true_eq] at h
    rcases h with hx | ⟨hx, hnext⟩
    · exact bounded_core x hx
    intro k
    cases k with
    | zero => exact hx
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact ih _ hnext k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem checked (b : ℕ) (hb : b < 12) :
    ∀ i : Fin 50, enters 22 (601 + 50 * b + i.val) = true := by
  interval_cases b <;> decide +kernel

end OMA.A392329Bound

open OMA.A392329Bound in
theorem OMA.solution : OMA.R_oeis_a392329_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  let i : Fin 50 := ⟨(n - 601) % 50, Nat.mod_lt _ (by decide)⟩
  have h := checked ((n - 601) / 50) (by omega) i
  rw [show 601 + 50 * ((n - 601) / 50) + i.val = n by dsimp [i]; omega] at h
  exact ⟨1374019, bounded 22 n h⟩
