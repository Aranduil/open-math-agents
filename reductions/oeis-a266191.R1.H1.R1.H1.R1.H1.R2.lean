import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1

/-!
# A266191. Odd-value tail R1.H1.R1.H1.R1.H1 from critical cubic-moment Markov bounds

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H1` (merged PR #400372).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

This is a clean, pure-`ℕ` moment-method sibling of `R1.H1.R1.H1.R1.H1.R1` (#403797).
Whereas #403797 tracked mod-3 excursions through narrow crossing bands, here we exploit
the critical integer moment exponent `p = 3` for the scale ratio `11` vs `16`:
- `p = 1`: `11^2 = 121 > 80 = 5 * 16^1` (insufficient for linear-growth `a(n) ≈ n`),
- `p = 2`: `11^3 = 1331 > 1280 = 5 * 16^2` (still insufficient),
- `p = 3`: `11^4 = 14641 < 20480 = 5 * 16^3` (first integer moment with an exponential
  `(20480 / 14641)^d ≈ 1.40^d` safety margin over linear growth!).

By cubic Markov counting on `(terms (11^d)).toFinset` split by residue class modulo 4,
the target tail `#{x ∈ terms (11^d) | Odd x ∧ 16^d ≤ x} ≤ 5^d` reduces directly to two
decoupled class-wise cubic-moment bounds (empirical ratios at `d = 5`: `0.0090` and
`0.0614` of `20480^5`, shrinking geometrically every scale):
- `H1`: class `1 mod 4` cubic odd-value sum `2 * ∑ x^3 ≤ 20480^d` for all large `d`.
- `H2`: class `3 mod 4` cubic odd-value sum `2 * ∑ x^3 ≤ 20480^d` on arbitrarily large `d`.

Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R2

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

/-- Class `1 mod 4` cubic odd-value moment bound on `terms (11^d)` for all large `d`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ x ∈ (terms (11 ^ d)).toFinset.filter (fun x => x % 4 = 1), x ^ 3) ≤ 20480 ^ d

/-- Class `3 mod 4` cubic odd-value moment bound on `terms (11^d)` on arbitrarily large scales. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
    2 * (∑ x ∈ (terms (11 ^ d)).toFinset.filter (fun x => x % 4 = 3), x ^ 3) ≤ 20480 ^ d

section Helpers

private lemma pow_20480_eq (d : ℕ) : 20480 ^ d = 5 ^ d * (16 ^ d) ^ 3 := by
  have h : (16 ^ d) ^ 3 = (16 ^ 3) ^ d := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  calc 20480 ^ d = (5 * 16 ^ 3) ^ d := by norm_num
    _ = 5 ^ d * (16 ^ 3) ^ d := mul_pow 5 (16 ^ 3) d
    _ = 5 ^ d * (16 ^ d) ^ 3 := by rw [h]

private lemma odd_filter_subset_union (F : Finset ℕ) :
    F.filter Odd ⊆ F.filter (fun x => x % 4 = 1) ∪ F.filter (fun x => x % 4 = 3) := by
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hxF, hodd⟩
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  have hmod := Nat.odd_iff.mp hodd
  rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h1 | h3
  · exact Or.inl ⟨hxF, h1⟩
  · exact Or.inr ⟨hxF, h3⟩

private lemma mod1_mod3_disjoint (F : Finset ℕ) :
    Disjoint (F.filter (fun x => x % 4 = 1)) (F.filter (fun x => x % 4 = 3)) := by
  rw [Finset.disjoint_left]
  intro x h1 h3
  have hm1 := (Finset.mem_filter.mp h1).2
  have hm3 := (Finset.mem_filter.mp h3).2
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 B
  rcases h1 with ⟨D, hD⟩
  obtain ⟨d, hd, hsum3⟩ := h2 (max B D)
  have hdB : B ≤ d := (le_max_left B D).trans hd
  have hdD : D ≤ d := (le_max_right B D).trans hd
  have hsum1 := hD d hdD
  refine ⟨d, hdB, ?_⟩
  let F := (terms (11 ^ d)).toFinset
  let S := F.filter (fun x => Odd x ∧ 16 ^ d ≤ x)
  have hS_sub : S ⊆ F.filter Odd := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxF, hodd, _⟩
    exact Finset.mem_filter.mpr ⟨hxF, hodd⟩
  have hmarkov : (16 ^ d) ^ 3 * S.card ≤ ∑ x ∈ S, x ^ 3 := by
    calc (16 ^ d) ^ 3 * S.card = ∑ _x ∈ S, (16 ^ d) ^ 3 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, x ^ 3 := Finset.sum_le_sum fun x hx =>
          Nat.pow_le_pow_left (Finset.mem_filter.mp hx).2.2 3
  have hsum_le : ∑ x ∈ S, x ^ 3 ≤
      (∑ x ∈ F.filter (fun x => x % 4 = 1), x ^ 3) +
      (∑ x ∈ F.filter (fun x => x % 4 = 3), x ^ 3) := by
    calc ∑ x ∈ S, x ^ 3
        ≤ ∑ x ∈ F.filter Odd, x ^ 3 := Finset.sum_le_sum_of_subset hS_sub
      _ ≤ ∑ x ∈ F.filter (fun x => x % 4 = 1) ∪ F.filter (fun x => x % 4 = 3), x ^ 3 :=
            Finset.sum_le_sum_of_subset (odd_filter_subset_union F)
      _ = (∑ x ∈ F.filter (fun x => x % 4 = 1), x ^ 3) +
          (∑ x ∈ F.filter (fun x => x % 4 = 3), x ^ 3) :=
            Finset.sum_union (mod1_mod3_disjoint F)
  have h2le : 2 * ((16 ^ d) ^ 3 * S.card) ≤ 2 * (5 ^ d * (16 ^ d) ^ 3) := by
    calc 2 * ((16 ^ d) ^ 3 * S.card)
        ≤ 2 * (∑ x ∈ S, x ^ 3) := Nat.mul_le_mul_left 2 hmarkov
      _ ≤ 2 * ((∑ x ∈ F.filter (fun x => x % 4 = 1), x ^ 3) +
               (∑ x ∈ F.filter (fun x => x % 4 = 3), x ^ 3)) := Nat.mul_le_mul_left 2 hsum_le
      _ = 2 * (∑ x ∈ F.filter (fun x => x % 4 = 1), x ^ 3) +
          2 * (∑ x ∈ F.filter (fun x => x % 4 = 3), x ^ 3) := by ring
      _ ≤ 20480 ^ d + 20480 ^ d := Nat.add_le_add hsum1 hsum3
      _ = 2 * 20480 ^ d := by ring
      _ = 2 * (5 ^ d * (16 ^ d) ^ 3) := by rw [pow_20480_eq]
  have hpos : 0 < 2 * (16 ^ d) ^ 3 := by positivity
  have hrearr : (2 * (16 ^ d) ^ 3) * S.card ≤ (2 * (16 ^ d) ^ 3) * 5 ^ d := by
    linarith
  exact Nat.le_of_mul_le_mul_left hrearr hpos

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R2
