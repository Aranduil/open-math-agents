import OMAReductions.R_oeis_a069228_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a069228.R1.H1.R1.H2.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A069228
-- The parent circuit proves H1. We use it for the return and divisor
-- product, and adapt its iteration and pair induction to prove primitivity.
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402778
-- Cycle list in the preceding reduction by @Deldor14.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/276201 (via LTS Wiki)

namespace Cycle069228

open Finset OMA.R_oeis_a069228_R1_H1_R1_H2_R1

/-- One kernel computation of the minimum over the interior of the cycle. -/
lemma interior (x : ℕ → ℕ) (h0 : x 0 = 44) (h1 : x 1 = 117)
    (rule : ∀ k, x (k+2) = (x (k+1)+x k) / (x (k+1)+x k).gcd 4)
    (i : ℕ) (hi : 0 < i) (hi' : i < 36) : 48 ≤ x i := by
  let step (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    let s := p.2.1 + p.1
    (p.2.1, s / s.gcd 4, min p.2.2 p.2.1)
  have walk (k : ℕ) : ∃ r, step^[k] (44,117,117) = (x k,x (k+1),r) ∧
      ∀ j, 0 < j → j ≤ k → r ≤ x j := by
    induction k with
    | zero => exact ⟨117, by simp [h0,h1], by intros; omega⟩
    | succ k ih =>
      obtain ⟨r, e, low⟩ := ih
      refine ⟨min r (x (k+1)), ?_, ?_⟩
      · rw [Function.iterate_succ_apply', e, rule k]
      · intro j hj hkj
        by_cases h : j ≤ k
        · exact le_trans (min_le_left _ _) (low j hj h)
        · rw [show j = k+1 by omega]
          exact min_le_right _ _
  have cert : step^[35] (44,117,117) = (73,44,48) := by
    unfold step
    decide +kernel
  obtain ⟨r, e, low⟩ := walk 35
  have er : r = 48 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) (e.symm.trans cert)
  exact er ▸ low i hi (by omega)

lemma cycle (x : ℕ → ℕ) (h0 : x 0 = 44) (h1 : x 1 = 117)
    (rule : ∀ k, x (k+2) = (x (k+1)+x k) / (x (k+1)+x k).gcd 4)
    (j : ℕ) : x (j+36) = x j ∧ x (j+37) = x (j+1) := by
  obtain ⟨hx,hy,_⟩ := circuit x h0 h1 rule
  induction j with
  | zero => exact ⟨hx.trans h0.symm,hy.trans h1.symm⟩
  | succ j ih =>
    refine ⟨by rw [show j+1+36=j+37 by omega, ih.2], ?_⟩
    rw [show j+1+37=j+36+2 by omega, rule (j+36), rule j, ih.1, ih.2]

/-- The minimum identifies a unique phase, even after arbitrarily many laps. -/
lemma returns (x : ℕ → ℕ) (h0 : x 0 = 44) (h1 : x 1 = 117)
    (rule : ∀ k, x (k+2) = (x (k+1)+x k) / (x (k+1)+x k).gcd 4)
    (n : ℕ) : x n = 44 ↔ 36 ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 36
    · by_cases hz : n = 0
      · simp [hz, h0]
      have hl := interior x h0 h1 rule n (by omega) small
      have nd : ¬ 36 ∣ n := fun h => small.not_ge (Nat.le_of_dvd (by omega) h)
      exact iff_of_false (by omega) nd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [Nat.add_comm 36 m, (cycle x h0 h1 rule m).1, ih m (by omega)]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q+1, by omega⟩
    · rintro ⟨q, hq⟩
      exact ⟨q-1, by omega⟩

/-- Passing to a tail cannot shorten the period. -/
lemma periods (x : ℕ → ℕ) (h0 : x 0 = 44) (h1 : x 1 = 117)
    (rule : ∀ k, x (k+2) = (x (k+1)+x k) / (x (k+1)+x k).gcd 4)
    (p : ℕ) : (∃ N, ∀ j ≥ N, x (j+p) = x j) ↔ 36 ∣ p := by
  constructor
  · rintro ⟨N,h⟩
    have e := (returns x h0 h1 rule (36*N)).mpr (dvd_mul_right _ _)
    have hd := (returns x h0 h1 rule (36*N+p)).mp ((h (36*N) (by omega)).trans e)
    obtain ⟨q,hq⟩ := hd
    exact ⟨q-N, by omega⟩
  · rintro ⟨m,rfl⟩
    refine ⟨0, fun j _ => ?_⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, (cycle x h0 h1 rule _).1, ih]

end Cycle069228

theorem OMA.solution : OMA.R_oeis_a069228_R1_H1_R1_H2_R1.H1 := by
  intro x h0 h1 rule
  have h := Cycle069228.cycle x h0 h1 rule 0
  exact ⟨h.1.trans h0, h.2.trans h1,
    (OMA.R_oeis_a069228_R1_H1_R1_H2_R1.circuit x h0 h1 rule).2.2⟩
