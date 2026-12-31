-- corrects: oeis-a065069
import Mathlib

/-!
OEIS A065069. The next primitive index after 979.
Source: https://oeis.org/A065069
Credit: @gaudinfrederic

The entry lists 979 as its twelfth term. This asks for the next index
without assuming that every displayed value is correct.
-/

namespace OMA.S_oeis_a065069_c2

def PrimitiveIndex (n : ℕ) : Prop :=
  ¬ Squarefree (Nat.fib n) ∧
    ∀ k : ℕ, 0 < k → k < n → k ∣ n → Squarefree (Nat.fib k)

theorem main :
    PrimitiveIndex 1431 ∧
      ∀ n : ℕ, 979 < n → n < 1431 → ¬ PrimitiveIndex n := by
  sorry

end OMA.S_oeis_a065069_c2
