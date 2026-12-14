import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1

/-!
# Prime Residue Mod 8 Split (`p ≡ 1` vs. `p ≡ 5 (mod 8)`) for `RowlandSequence.rowland_generates_all_odd_primes.R1.H2.R1.H1`

Splits the `p ≡ 1 (mod 4)` Rowland jump-orbit branch
`OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1.H1` cleanly by the quadratic
character of `2` modulo `p` (residue class modulo `8`):
- `H1`: primes `p ≥ 17`, `p % 8 = 1`;
- `H2`: primes `p ≥ 29`, `p % 8 = 5`, `p ≠ 101`.
-/

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1_H1_R1

/-- Primes `p ≡ 1 (mod 8)` (`17 ≤ p`) along Rowland's jump orbit. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → p % 8 = 1 →
    ∃ t : ℕ, (2 * ((fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3) - 1).minFac = p

/-- Primes `p ≡ 5 (mod 8)` (`29 ≤ p`, `p ≠ 101`) along Rowland's jump orbit. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 29 ≤ p → p % 8 = 5 → p ≠ 101 →
    ∃ t : ℕ, (2 * ((fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3) - 1).minFac = p

theorem main :
    H1 → H2 → OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1.H1 := by
  intro h1 h5 p hp hp17 hmod4 hne101
  have hmod8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases hmod8 with hm1 | hm5
  · exact h1 p hp hp17 hm1
  · have hp29 : 29 ≤ p := by
      by_contra hlt
      have hp21 : p = 21 := by omega
      subst hp21
      exact absurd hp (by decide)
    exact h5 p hp hp29 hm5 hne101

end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1_H1_R1
