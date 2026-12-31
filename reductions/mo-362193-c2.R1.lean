import OMAStatements.S_mo_362193_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_362193_c2

namespace OMA.R_mo_362193_c2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 →
    (2 ^ ((p - 1) / 3) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + 27 * y ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    (2 ^ ((p - 1) / 4) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + 64 * y ^ 2)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 5 = 1 →
    (2 ^ ((p - 1) / 5) % p = 1 ↔
      ∃ x u v w : ℤ,
        16 * (p : ℤ) = x ^ 2 + 50 * u ^ 2 + 50 * v ^ 2 + 125 * w ^ 2 ∧
        x * w = v ^ 2 - 4 * u * v - u ^ 2 ∧
        x % 5 = 1 ∧ (2 : ℤ) ∣ x)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_362193_c2.main :=
  fun h1 h2 h3 => ⟨h1, h2, h3⟩

end OMA.R_mo_362193_c2_R1
