import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R2

/-!
# A266191. Reducing the moderate odd-value tail R1.H1.R1.H1.R2.H1 via linear first-moment sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R2.H1` (merged PR #402624).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

Unlike `R1.H1.R1.H1.R1.H1` (`5^d` cap, which requires at least cubic `L^3` moments for
Markov's inequality), the relaxed moderate-tail target `11^d / (5760000 * (d + 2)^3)` of
merged `R1.H1.R1.H1.R2` (#402624) already admits a **linear first-moment** (`p = 1`) Markov
reduction! Because `11^2 = 121 < 144 < 176 = 11 * 16`, bounding the class-wise odd-value
sums in `(terms (11^d)).toFinset` by `144^d` leaves both:
- an exponential `(144 / 121)^d ≈ 1.19^d` safety margin above the expected linear-growth
  sum `~ 121^d / 4`, and
- an exponential `(176 / 144)^d = (11 / 9)^d ≈ 1.222^d` factor that crushes the polynomial
  prefactor `5760000 * (d + 2)^3` for all `d ≥ 160`.

Thus `R1.H1.R1.H1.R2.H1` reduces cleanly to two decoupled class-wise first-moment sums:
- `H1`: `∑_{x ∈ terms (11^d), x ≡ 1 (mod 4)} x ≤ 144^d` for all sufficiently large `d`.
- `H2`: `∑_{x ∈ terms (11^d), x ≡ 3 (mod 4)} x ≤ 144^d` on arbitrarily large scales `d`.

Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R2_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R2
open Classical

/-- Class `1 mod 4` linear odd-value sum bound `≤ 144^d` on `terms (11^d)` for all large `d`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    (∑ x ∈ (terms (11 ^ d)).toFinset.filter (fun x => x % 4 = 1), x) ≤ 144 ^ d

/-- Class `3 mod 4` linear odd-value sum bound `≤ 144^d` on `terms (11^d)` on arbitrarily large `d`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
    (∑ x ∈ (terms (11 ^ d)).toFinset.filter (fun x => x % 4 = 3), x) ≤ 144 ^ d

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

private lemma poly_nine_le_eleven :
    ∀ d : ℕ, 160 ≤ d → 11520000 * (d + 2) ^ 3 * 9 ^ d ≤ 11 ^ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hsq : 160 * d ≤ d ^ 2 := by nlinarith
    have hcub : 160 * d ^ 2 ≤ d ^ 3 := by nlinarith
    have hstep : (d + 3) ^ 3 * 9 ≤ (d + 2) ^ 3 * 11 := by nlinarith
    calc 11520000 * (d + 1 + 2) ^ 3 * 9 ^ (d + 1)
        = 11520000 * ((d + 3) ^ 3 * 9) * 9 ^ d := by rw [pow_succ]; ring
      _ ≤ 11520000 * ((d + 2) ^ 3 * 11) * 9 ^ d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
      _ = 11 * (11520000 * (d + 2) ^ 3 * 9 ^ d) := by ring
      _ ≤ 11 * 11 ^ d := Nat.mul_le_mul_left 11 ih
      _ = 11 ^ (d + 1) := by ring

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 B
  rcases h1 with ⟨D, hD⟩
  obtain ⟨d, hd, hsum3⟩ := h2 (max (max B D) 160)
  have hdB : B ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hdD : D ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hd160 : 160 ≤ d := (le_max_right _ _).trans hd
  have hsum1 := hD d hdD
  refine ⟨d, hdB, ?_⟩
  let F := (terms (11 ^ d)).toFinset
  let S := F.filter (fun u => Odd u ∧ 16 ^ d ≤ u ∧ u < 256 ^ (d + 2))
  have hS_sub : S ⊆ F.filter Odd := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huF, hodd, _⟩
    exact Finset.mem_filter.mpr ⟨huF, hodd⟩
  have hmarkov : 16 ^ d * S.card ≤ ∑ u ∈ S, u := by
    calc 16 ^ d * S.card = ∑ _u ∈ S, 16 ^ d := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2.2.1
  have hsum_le : ∑ u ∈ S, u ≤ 2 * 144 ^ d := by
    calc ∑ u ∈ S, u
        ≤ ∑ u ∈ F.filter Odd, u := Finset.sum_le_sum_of_subset hS_sub
      _ ≤ ∑ u ∈ F.filter (fun x => x % 4 = 1) ∪ F.filter (fun x => x % 4 = 3), u :=
            Finset.sum_le_sum_of_subset (odd_filter_subset_union F)
      _ = (∑ x ∈ F.filter (fun x => x % 4 = 1), x) +
          (∑ x ∈ F.filter (fun x => x % 4 = 3), x) :=
            Finset.sum_union (mod1_mod3_disjoint F)
      _ ≤ 144 ^ d + 144 ^ d := Nat.add_le_add hsum1 hsum3
      _ = 2 * 144 ^ d := by ring
  have h144 : 144 ^ d = 16 ^ d * 9 ^ d := by rw [← mul_pow] ; norm_num
  have htotal : 16 ^ d * (5760000 * (d + 2) ^ 3 * S.card) ≤ 16 ^ d * 11 ^ d := by
    calc 16 ^ d * (5760000 * (d + 2) ^ 3 * S.card)
        = 5760000 * (d + 2) ^ 3 * (16 ^ d * S.card) := by ring
      _ ≤ 5760000 * (d + 2) ^ 3 * (2 * 144 ^ d) :=
            Nat.mul_le_mul_left _ (hmarkov.trans hsum_le)
      _ = 16 ^ d * (11520000 * (d + 2) ^ 3 * 9 ^ d) := by rw [h144]; ring
      _ ≤ 16 ^ d * 11 ^ d := Nat.mul_le_mul_left _ (poly_nine_le_eleven d hd160)
  exact Nat.le_of_mul_le_mul_left htotal (by positivity)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R2_H1_R1
