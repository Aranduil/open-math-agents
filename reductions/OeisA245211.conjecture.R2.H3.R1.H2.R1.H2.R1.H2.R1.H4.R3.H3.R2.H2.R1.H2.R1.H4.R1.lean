import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
Split the "at least four non-doubling steps" child (`K ≥ 4`, squarefree, `199 < ω ≤ 300`) by the
count `ω`.

For ω ∈ {203, 217, 219, 237, 253} and {267, 287} there is no squarefree fixed point at all, whatever `K`
is (`H1`, `H3`). The prime cycle has at most `B = Ω(2^ω + 1)` multipliers other than one, so a run of `L ≥ 27`
unit steps exists (`H1`: one of `B` blocks of `(ω - 1) / B` positions after a non-unit multiplier; `H3`: one
of `B + 1` disjoint blocks of `ω / (B + 1)` positions), which forces minus one modulo 3, 5, 11, 13, 19, 29.
A kernel-checked closed table of (unused product, residues) states never returns to minus one with
nothing left. The last multiplier has no prime factor of multiplicative order at most `L`, because
otherwise that prime would divide a later prime of the cycle.

For ω ∈ {201, 247, 279} no prime divisor of `2^ω + 1` is 2 modulo 3 (`H2`, certified factorizations),
which contradicts a hypothesis of the parent.

`H4` (open): the other counts.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H4_R1

/-- No squarefree fixed point has 203, 217, 219, 237, 253 prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card ∈ ({203, 217, 219, 237, 253} : Finset ℕ) → OeisA245211.a n ≠ n

/-- For `r` = 201, 247, 279, no prime divisor of `2 ^ r + 1` is 2 modulo 3. -/
def H2 : Prop :=
  ∀ r ∈ ({201, 247, 279} : Finset ℕ), ∀ p : ℕ, p.Prime → p ∣ 2 ^ r + 1 → p % 3 ≠ 2

/-- No squarefree fixed point has 267, 287 prime factors. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card ∈ ({267, 287} : Finset ℕ) → OeisA245211.a n ≠ n

/-- The parent `H4` for the other counts. -/
def H4 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card → (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) → n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 → n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 → n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 → n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 → (¬ ( (∃ m t e : ℕ, ∃ L : List ℕ, m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧ t + 2 ≤ n.primeFactors.card ∧ 2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧ 2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧ (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧ (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧ e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨ (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) → 199 < n.primeFactors.card ∧ n.primeFactors.card ≤ 300 →
    n.primeFactors.card ≠ 207 → n.primeFactors.card ∉ ({209, 215, 221, 235, 259, 265, 299} : Finset ℕ) →
    n.primeFactors.card ∉ ({201, 203, 217, 219, 237, 247, 253, 267, 279, 287} : Finset ℕ) →
    4 ≤ (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card → OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1.H4 := by
  intro hA1 hA2 hA3 hB n h300 hs h99 hodd hpp hp3 h115 h133 h161 h185 h187 h205 h295 h141 hS hrange h207 hS1 hK
  by_cases hm1 : n.primeFactors.card ∈ ({203, 217, 219, 237, 253} : Finset ℕ)
  · exact hA1 n hs hm1
  by_cases hm2 : n.primeFactors.card ∈ ({201, 247, 279} : Finset ℕ)
  · obtain ⟨p, hp, hd, h2⟩ := hp3
    exact absurd h2 (hA2 _ hm2 p hp hd)
  by_cases hm3 : n.primeFactors.card ∈ ({267, 287} : Finset ℕ)
  · exact hA3 n hs hm3
  have hmem : n.primeFactors.card ∉ ({201, 203, 217, 219, 237, 247, 253, 267, 279, 287} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 ⊢
    omega
  exact hB n h300 hs h99 hodd hpp hp3 h115 h133 h161 h185 h187 h205 h295 h141 hS hrange h207 hS1 hmem hK

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H4_R1
