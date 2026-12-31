import OMAStatements.S_mo_372054

-- Problem: the two bouncing Dyck path enumeration conjectures in MathOverflow 372054.
-- Credit: @i-qedaudit. Source: https://mathoverflow.net/questions/372054

namespace BouncingDyckProof

open OMA.S_mo_372054

private theorem interiorBlock (h : ℕ) (source : Bool) :
    blockWitness (h + 1) false source ↔ 2 ≤ h := by
  constructor
  · rintro ⟨d, hd, hb, _, hh⟩
    simp at hb
    omega
  · intro hlarge
    exact ⟨h, by omega, Or.inl (by omega), Or.inl hlarge, by omega⟩

private theorem sinkBlock (h : ℕ) (source : Bool) :
    blockWitness (h + 1) true source ↔ 1 ≤ h ∨ source = true := by
  constructor
  · rintro ⟨d, _, hb, hd, _⟩
    simp at hb
    rcases hd with hd | hs
    · left; omega
    · exact Or.inr hs
  · intro hh
    exact ⟨h + 1, by omega, Or.inr ⟨rfl, rfl⟩, hh.imp (by omega) id, by omega⟩

private theorem interiorWitnesses (tail : List ℕ) :
    hasWitness false tail ↔ ∃ h ∈ tail, 2 ≤ h := by
  induction tail with
  | nil => simp [hasWitness]
  | cons h t ih => simp [hasWitness, interiorBlock, ih]

private def safe (w : List Bool) : Prop := ¬ List.IsInfix [false, false] w

private theorem safe_cons (b : Bool) (w : List Bool) :
    safe (b :: w) ↔ (b = true ∨ w.head? ≠ some false) ∧ safe w := by
  cases b <;> cases w with
  | nil => simp [safe, List.infix_cons_iff, List.cons_prefix_cons]
  | cons t ts =>
    cases t <;> simp [safe, List.infix_cons_iff, List.cons_prefix_cons]

private theorem safe_reverse (w : List Bool) : safe w.reverse ↔ safe w := by
  unfold safe
  exact not_congr (List.reverse_infix (l₁ := [false, false]) (l₂ := w))

private theorem safe_snoc_true (w : List Bool) : safe (w ++ [true]) ↔ safe w := by
  rw [← safe_reverse (w ++ [true]), List.reverse_append]
  simpa [safe_cons] using (safe_reverse w)

private theorem blocks_head_zero (w : List Bool) :
    (blocks w).1 = 0 ↔ w.head? ≠ some false := by
  cases w with
  | nil => simp [blocks]
  | cons b w => cases b <;> simp [blocks]

private theorem blocks_small (w : List Bool) :
    safe w ↔ (blocks w).1 ≤ 1 ∧ ∀ h ∈ (blocks w).2, h ≤ 1 := by
  induction w with
  | nil => simp [safe, blocks]
  | cons b w ih =>
    rw [safe_cons, ih, ← blocks_head_zero]
    cases b <;> simp [blocks] <;> omega

private def rightFail (w : List Bool) : Prop := w.head? = some true ∧ safe w

private theorem rightFailure (w : List Bool) : ¬ rightUC w ↔ rightFail w := by
  classical
  simp only [rightUC, hasWitness, sinkBlock, interiorWitnesses, rightFail, blocks_small]
  cases w with
  | nil => simp [blocks]
  | cons b w =>
    cases b <;> simp [blocks]

private theorem sumExt {n : ℕ} (f g : List Bool → ℕ)
    (h : ∀ w, f w = g w) : wordSum n f = wordSum n g :=
  congrArg (wordSum n) (funext h)

private theorem sumConst (n c : ℕ) : wordSum n (fun _ => c) = 2 ^ n * c := by
  induction n with
  | zero => simp [wordSum]
  | succ n ih => simp only [wordSum, ih, pow_succ]; ring

private theorem sumAdd (n : ℕ) (f g : List Bool → ℕ) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [wordSum,ih,ih]
    simp only [wordSum];omega

private theorem sumSnoc (n : ℕ) (f : List Bool → ℕ) :
    wordSum (n + 1) f = wordSum n (fun w => f (w ++ [true])) +
      wordSum n (fun w => f (w ++ [false])) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [wordSum,ih,ih]
    simp only [wordSum,List.cons_append];omega

private theorem sumReverse (n : ℕ) (f : List Bool → ℕ) :
    wordSum n (fun w => f w.reverse) = wordSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumSnoc n f]
    simp only [wordSum, List.reverse_cons]
    exact congrArg₂ (· + ·) (ih (fun w => f (w ++ [true]))) (ih (fun w => f (w ++ [false])))

private theorem indFalse : indicator False = 0 := by simp [indicator]

private theorem safeTrue (w : List Bool) : safe (true :: w) ↔ safe w := by
  simp [safe_cons]

private theorem countSafeInitialFalse (n : ℕ) :
    wordSum (n + 1) (fun w => indicator (safe (false :: w))) =
      wordSum n (fun w => indicator (safe w)) := by
  rw [wordSum]
  simp [safe_cons,indFalse,sumConst]

private theorem countSafe : ∀ n, wordSum n (fun w => indicator (safe w)) = Nat.fib (n + 2)
  | 0 => by simp [wordSum, indicator, safe]
  | 1 => by
    simp [wordSum, indicator, safe, List.infix_cons_iff, List.cons_prefix_cons]
    decide
  | n + 2 => by
    rw [wordSum]
    simp only [safeTrue, countSafeInitialFalse, countSafe (n + 1), countSafe n]
    rw [Nat.fib_add_two (n := n + 2)]
    exact Nat.add_comm _ _

private theorem countFail (n : ℕ) :
    wordSum (n+1) (fun w => indicator (rightFail w)) = Nat.fib (n+2) := by
  rw [wordSum]
  simp [rightFail,safeTrue,indFalse,sumConst,countSafe]

private def failBoth (w : List Bool) : Prop := rightFail w ∧ rightFail w.reverse

private theorem commonFalse (w : List Bool) : ¬ failBoth (false :: w) := by
  simp [failBoth, rightFail]

private theorem commonTrueTrue (w : List Bool) :
    failBoth (true :: (w ++ [true])) ↔ safe w := by
  simp [failBoth, List.reverse_cons, List.reverse_append, rightFail,safeTrue, safe_snoc_true, safe_reverse]

private theorem commonTrueFalse (w : List Bool) : ¬ failBoth (true :: (w ++ [false])) := by
  simp [failBoth, List.reverse_cons, List.reverse_append, rightFail]

private theorem countCommon (n : ℕ) :
    wordSum (n+2) (fun w => indicator (failBoth w)) = Nat.fib (n+2) := by
  rw [wordSum]
  simp only [commonFalse, indFalse, sumConst, Nat.mul_zero, Nat.add_zero]
  rw [sumSnoc]
  simp only [commonTrueTrue, commonTrueFalse, indFalse, sumConst, Nat.mul_zero, Nat.add_zero,
    countSafe]

private theorem rightBalance (n : ℕ) :
    wordSum n (fun w => indicator (rightUC w)) +
      wordSum n (fun w => indicator (rightFail w)) = 2 ^ n := by
  have h := sumExt (n := n) (fun w => indicator (rightUC w) + indicator (rightFail w))
    (fun _ => 1) (by
      intro w
      by_cases h : rightUC w <;> simp [← rightFailure, indicator, h])
  simpa only [sumAdd, sumConst, Nat.mul_one] using h

private theorem bothBalance (n : ℕ) :
    wordSum n (fun w => indicator (bothUC w)) + wordSum n (fun w => indicator (rightFail w)) +
      wordSum n (fun w => indicator (rightFail w)) =
      2 ^ n + wordSum n (fun w => indicator (failBoth w)) := by
  have h := sumExt (n := n)
    (fun w => indicator (bothUC w) + indicator (rightFail w) + indicator (rightFail w.reverse))
    (fun w => 1 + indicator (failBoth w)) (by
      intro w
      by_cases h : rightUC w <;> by_cases hr : rightUC w.reverse <;>
        simp [bothUC, failBoth, ← rightFailure, indicator, h, hr])
  simpa only [sumAdd, sumConst, Nat.mul_one, sumReverse n (fun w => indicator (rightFail w))]
    using h

end BouncingDyckProof

open OMA.S_mo_372054 BouncingDyckProof

theorem OMA.solution : type_of% @OMA.S_mo_372054.main := by
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := rightBalance (k+1)
    rw [countFail] at h
    simpa using h
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := bothBalance (k+2)
    rw [countCommon, countFail (k+1)] at h
    change wordSum (k+2) (fun w => indicator (bothUC w)) +
      Nat.fib (k+3) + Nat.fib (k+3) = 2^(k+2) + Nat.fib (k+2) at h
    have hf := Nat.fib_add_two (n := k+1)
    change Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) at hf
    simpa using (show wordSum (k+2) (fun w => indicator (bothUC w)) +
      Nat.fib (k+1) + Nat.fib (k+3) = 2^(k+2) by omega)
