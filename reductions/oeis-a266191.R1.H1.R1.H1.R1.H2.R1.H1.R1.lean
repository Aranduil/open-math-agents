import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1

/-!
# A266191. Reducing doubly-exponential odd-value sparsity R1.H1.R1.H1.R1.H2.R1.H1 via linear sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1.H1` (merged PR #403426).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R1.H1.R1.H1.R1.H2.R1.H1` asks that for all sufficiently large `d`, at most `3^d` distinct odd
values in `terms (11^d)` exceed the doubly-exponential threshold `2^(2^(d / 2))`.

By sharp first-moment Markov counting split by residue class modulo 4, this reduces cleanly to
two decoupled class-wise linear odd-value sums bounded by `(1/2) * 3^d * 2^(2^(d / 2))`:
- `H1`: `2 * ∑_{x ∈ terms (11^d), x ≡ 1 (mod 4)} x ≤ 3^d * 2^(2^(d / 2))` for all large `d`.
- `H2`: `2 * ∑_{x ∈ terms (11^d), x ≡ 3 (mod 4)} x ≤ 3^d * 2^(2^(d / 2))` for all large `d`.

Compared to the expected linear-growth sum `~ 121^d / 4`, the doubly-exponential cap
`3^d * 2^(2^(d / 2))` provides a super-exponential safety margin. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1
open Classical

/-- Class `1 mod 4` doubly-exponential first-moment odd-value sum bound on `terms (11^d)`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ x ∈ (terms (11 ^ d)).toFinset.filter (fun x => x % 4 = 1), x) ≤
      3 ^ d * 2 ^ (2 ^ (d / 2))

/-- Class `3 mod 4` doubly-exponential first-moment odd-value sum bound on `terms (11^d)`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ x ∈ (terms (11 ^ d)).toFinset.filter (fun x => x % 4 = 3), x) ≤
      3 ^ d * 2 ^ (2 ^ (d / 2))

section Helpers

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

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  rcases h1 with ⟨D1, hD1⟩
  rcases h2 with ⟨D2, hD2⟩
  refine ⟨max D1 D2, fun d hd => ?_⟩
  have hsum1 := hD1 d ((le_max_left D1 D2).trans hd)
  have hsum3 := hD2 d ((le_max_right D1 D2).trans hd)
  let F := (terms (11 ^ d)).toFinset
  let T := 2 ^ (2 ^ (d / 2))
  let S := F.filter (fun x => Odd x ∧ T ≤ x)
  have hS_sub : S ⊆ F.filter Odd := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxF, hodd, _⟩
    exact Finset.mem_filter.mpr ⟨hxF, hodd⟩
  have hmarkov : T * S.card ≤ ∑ x ∈ S, x := by
    calc T * S.card = ∑ _x ∈ S, T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.2
  have hsum_le : ∑ x ∈ S, x ≤
      (∑ x ∈ F.filter (fun x => x % 4 = 1), x) +
      (∑ x ∈ F.filter (fun x => x % 4 = 3), x) := by
    calc ∑ x ∈ S, x
        ≤ ∑ x ∈ F.filter Odd, x := Finset.sum_le_sum_of_subset hS_sub
      _ ≤ ∑ x ∈ F.filter (fun x => x % 4 = 1) ∪ F.filter (fun x => x % 4 = 3), x :=
            Finset.sum_le_sum_of_subset (odd_filter_subset_union F)
      _ = (∑ x ∈ F.filter (fun x => x % 4 = 1), x) +
          (∑ x ∈ F.filter (fun x => x % 4 = 3), x) :=
            Finset.sum_union (mod1_mod3_disjoint F)
  have h2le : (2 * T) * S.card ≤ (2 * T) * 3 ^ d := by
    calc (2 * T) * S.card = 2 * (T * S.card) := by ring
      _ ≤ 2 * (∑ x ∈ S, x) := Nat.mul_le_mul_left 2 hmarkov
      _ ≤ 2 * ((∑ x ∈ F.filter (fun x => x % 4 = 1), x) +
               (∑ x ∈ F.filter (fun x => x % 4 = 3), x)) := Nat.mul_le_mul_left 2 hsum_le
      _ = 2 * (∑ x ∈ F.filter (fun x => x % 4 = 1), x) +
          2 * (∑ x ∈ F.filter (fun x => x % 4 = 3), x) := by ring
      _ ≤ 3 ^ d * T + 3 ^ d * T := Nat.add_le_add hsum1 hsum3
      _ = (2 * T) * 3 ^ d := by ring
  exact Nat.le_of_mul_le_mul_left h2le (by dsimp only [T]; positivity)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1_H1_R1
