import OMAStatements.S_mo_357473_c2

-- Reduction mo-357473-c2.R1 of Is there a smallest $r$ such that $n+\varphi(n)=\displaystyle \prod_{i=1}^r q_i$ always has solutions for mutually different odd primes $q_i $?
-- Credit: @adavidzh

namespace OMA.R_mo_357473_c2_R1
open OMA.S_mo_357473_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (r : ℕ), r % 2 = 0 ∧ 1 ≤ r ∧ ∀ q : Fin r → ℕ,
    (∀ i, Nat.Prime (q i) ∧ q i ≠ 2) → Function.Injective q →
    ∃ n : ℕ, n + Nat.totient n = ∏ i, q i

/-- Second half. -/
def H2 : Prop :=
  ∃ (r : ℕ), r % 2 ≠ 0 ∧ 1 ≤ r ∧ ∀ q : Fin r → ℕ,
    (∀ i, Nat.Prime (q i) ∧ q i ≠ 2) → Function.Injective q →
    ∃ n : ℕ, n + Nat.totient n = ∏ i, q i

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_357473_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨r, _hc, hrest⟩
  exact ⟨r, hrest⟩

end OMA.R_mo_357473_c2_R1
