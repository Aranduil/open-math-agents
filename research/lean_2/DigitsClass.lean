import Mathlib

private def descending (base n : ℕ) : Prop :=
  (Nat.digits base n).reverse.Pairwise (· ≥ ·)

private instance (base n : ℕ) : Decidable (descending base n) :=
  inferInstanceAs (Decidable ((Nat.digits base n).reverse.Pairwise (· ≥ ·)))

theorem boundedPairs : ∀ a b : Fin 19, b.val ≤ a.val →
    let n := 2^a.val - 2^b.val
    descending 3 n → descending 4 n →
      n ∈ ([0,1,2,3,4,8,12,63,240] : List ℕ) := by decide +kernel

theorem boundedMersenne : ∀ a : Fin 19,
    let n := 2^a.val - 1
    descending 3 n → descending 4 n → n < 241 := by decide +kernel

example : 531441 < 2^20 := by decide
