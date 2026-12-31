import OMAStatements.S_oeis_a188819

open OMA.S_oeis_a188819 Finset

-- States with the same successors have the same continuation counts.
private theorem step (n : ℕ) :
    continuations (n+1) 2 = 3+continuations n 5 ∧
    continuations (n+1) 5 = 1+continuations n 2 ∧
    continuations (n+1) 7 = 3+3*continuations n 2+continuations n 5+continuations n 7 := by
  obtain ⟨a,b,c,d⟩ : allowed 0 = {0} ∧ allowed 2 = {0,1,4,5} ∧ allowed 5 = {0,2} ∧
      allowed 7 = {0,1,2,3,4,5,6,7} := by decide +kernel
  have eq (i j) (h : allowed i = allowed j) : continuations n i = continuations n j := by
    cases n <;> simp [continuations, h]
  have z : continuations n 0 = 1 := by
    clear eq
    induction n with
    | zero => rfl
    | succ n ih => simp [continuations,a,ih]
  simp (disch := decide) [continuations, b, c, d, eq 1 0 (by decide +kernel),
    eq 4 0 (by decide +kernel), eq 3 2 (by decide +kernel), eq 6 2 (by decide +kernel), z]
  omega

-- The two intermediate states have linear total. Thus two steps remove the alternation.
private theorem jump (n : ℕ) :
    continuations (n+2) 7 = continuations n 7+16*n+24 := by
  have total : continuations n 2 + continuations n 5 = 4*n+2 := by
    induction n with
    | zero => rfl
    | succ n ih => have := step n; omega
  have h := step n
  have t := step (n+1)
  linarith [h.1,h.2.1,h.2.2,t.2.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a188819.main := by
  have arr (n : ℕ) (hn : 0 < n) : arrays n = 4*(n:ℤ)+4*(n:ℤ)^2+1-(n%2 : ℕ) := by
    rw [arrays, if_neg hn.ne']
    clear hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · decide +kernel
      rw [jump, ih n (by omega), show (n+1+1)%2 = n%2 by omega]
      push_cast
      ring
  refine ⟨fun n hn he => ?_, fun n hn ho => ?_, fun n => ?_⟩
  · rw [arr n hn, Nat.even_iff.mp he]; omega
  · rw [arr n hn, Nat.odd_iff.mp ho]; omega
  by_cases hn : n ≤ 4
  · interval_cases n <;> decide +kernel
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ n by omega)
  simp (disch := omega) [delayed,numerator,arrays]
  linear_combination (norm := (push_cast; ring)) jump (m+3)-2*jump (m+2)+jump (m+1)