import OMAStatements.S_mo_151396

/-!
Reduction R2 for `mo-151396`.

Splits Fermat-prime indices `k ≥ 1` into:
* `H1`: the four known Fermat primes (`1 ≤ k ≤ 4`);
* `H2`: any hypothetical higher Fermat prime (`5 ≤ k`).
-/

namespace OMA.R_mo_151396_R2

open Classical OMA.S_mo_151396

/-- Structure of the Tate-Shafarevich group for the four known Fermat primes (`1 ≤ k ≤ 4`). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 4 → (fermatNumber k).Prime →
    let E := fermatCurve (fermatNumber k)
    let modulus := 2 ^ (k - 1)
    ∃ equiv : TateShafarevichClasses E ≃ ZMod modulus × ZMod modulus,
      ∀ c d : LocalCocycles E,
        ∃ sum : LocalCocycles E,
          (∀ g, sum.val g = c.val g + d.val g) ∧
          equiv (shaClass sum) = equiv (shaClass c) + equiv (shaClass d)

/-- Structure of the Tate-Shafarevich group for Fermat primes with `5 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → (fermatNumber k).Prime →
    let E := fermatCurve (fermatNumber k)
    let modulus := 2 ^ (k - 1)
    ∃ equiv : TateShafarevichClasses E ≃ ZMod modulus × ZMod modulus,
      ∀ c d : LocalCocycles E,
        ∃ sum : LocalCocycles E,
          (∀ g, sum.val g = c.val g + d.val g) ∧
          equiv (shaClass sum) = equiv (shaClass c) + equiv (shaClass d)

theorem main : H1 → H2 → type_of% @OMA.S_mo_151396.main := by
  intro h1 h2 k hk hprime
  by_cases hk4 : k ≤ 4
  · exact h1 k hk hk4 hprime
  · exact h2 k (by omega) hprime

end OMA.R_mo_151396_R2
