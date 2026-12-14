import OMAStatements.S_mo_377545

/-!
Reduction R3 for `mo-377545`.

Splits primes `p > 3` by residue modulo `4` into:
* `H1`: primes `p > 3` with `p % 4 = 1`;
* `H2`: primes `p > 3` with `p % 4 = 3`.
-/

namespace OMA.R_mo_377545_R3

open OMA.S_mo_377545

/-- No homotopy group of a sphere is isomorphic to `ZMod p` for prime `p > 3` with `p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p % 4 = 1 →
    ∀ (n k : ℕ) (x : Sphere n),
      ¬ Nonempty (HomotopyGroup.Pi (k + 1) (Sphere n) x ≃* Multiplicative (ZMod p))

/-- No homotopy group of a sphere is isomorphic to `ZMod p` for prime `p > 3` with `p % 4 = 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p % 4 = 3 →
    ∀ (n k : ℕ) (x : Sphere n),
      ¬ Nonempty (HomotopyGroup.Pi (k + 1) (Sphere n) x ≃* Multiplicative (ZMod p))

theorem main : H1 → H2 → type_of% @OMA.S_mo_377545.main := by
  intro h1 h2 p hp hp3 n k x
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1m | h3m
  · exact h1 p hp hp3 h1m n k x
  · exact h2 p hp hp3 h3m n k x

end OMA.R_mo_377545_R3
