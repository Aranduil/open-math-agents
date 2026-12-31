import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R2

/-!
# A266191. Reducing the extreme binary-length tail R1.H1.R1.H1.R2.H2 via super-exponentially slack linear sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R2.H2` (merged PR #402624).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R1.H1.R1.H1.R2.H2` asks that for all large `d`, the total binary length
`∑ (Nat.log 2 u + 1)` of distinct odd values `u ≥ 256^(d + 2)` in `terms (11^d)` is at most
`11^d / (720000 * (d + 2)^2)`.

Using the elementary pure-`ℕ` inequality
`256^(d + 2) * (Nat.log 2 u + 1) ≤ (8 * d + 17) * u` for every `u ≥ 256^(d + 2)`, we reduce
this extreme tail cleanly to two decoupled class-wise linear odd-value sums bounded by
`2000^d` — leaving an enormous `(2000 / 121)^d ≈ 16.5^d` exponential safety factor above the
expected linear-growth sum `~ 121^d / 4`, while `(2816 / 2000)^d = (176 / 125)^d` crushes
`1440000 * (d + 2)^2 * (8 * d + 17)` for all `d ≥ 55`. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R2_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R2
open Classical

/-- Class `1 mod 4` linear odd-value sum bound `≤ 2000^d` on `terms (11^d)` for all large `d`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    (∑ x ∈ (terms (11 ^ d)).toFinset.filter (fun x => x % 4 = 1), x) ≤ 2000 ^ d

/-- Class `3 mod 4` linear odd-value sum bound `≤ 2000^d` on `terms (11^d)` for all large `d`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    (∑ x ∈ (terms (11 ^ d)).toFinset.filter (fun x => x % 4 = 3), x) ≤ 2000 ^ d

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

private lemma log_linear_bound {d u : ℕ} (hu : 256 ^ (d + 2) ≤ u) :
    256 ^ (d + 2) * (Nat.log 2 u + 1) ≤ (8 * d + 17) * u := by
  have h256 : 256 ^ (d + 2) = 2 ^ (8 * d + 16) := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
    congr 1
  rw [h256] at hu ⊢
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
  set k := Nat.log 2 u
  have hk_ge : 8 * d + 16 ≤ k := Nat.le_log_of_pow_le (by decide) hu
  have hpow_le : 2 ^ k ≤ u := Nat.pow_log_le_self 2 hu_pos.ne'
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk_ge
  have ht_pow : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have hlin : 8 * d + 17 + t ≤ (8 * d + 17) * 2 ^ t := by nlinarith
  calc 2 ^ (8 * d + 16) * (k + 1)
      = 2 ^ (8 * d + 16) * (8 * d + 17 + t) := by rw [ht]; ring
    _ ≤ 2 ^ (8 * d + 16) * ((8 * d + 17) * 2 ^ t) := Nat.mul_le_mul_left _ hlin
    _ = (8 * d + 17) * (2 ^ (8 * d + 16) * 2 ^ t) := by ring
    _ = (8 * d + 17) * 2 ^ k := by rw [← pow_add, ← ht]
    _ ≤ (8 * d + 17) * u := Nat.mul_le_mul_left _ hpow_le

private lemma exp_extreme_bound :
    ∀ d : ℕ, 55 ≤ d →
      1440000 * (d + 2) ^ 2 * (8 * d + 17) * 2000 ^ d ≤ 256 ^ (d + 2) * 11 ^ d := by
  intro d hd
  have hreduce : ∀ n : ℕ, 55 ≤ n →
      1440000 * (n + 2) ^ 2 * (8 * n + 17) * 125 ^ n ≤ 65536 * 176 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hsq : 55 * n ≤ n ^ 2 := by nlinarith
      have hcub : 55 * n ^ 2 ≤ n ^ 3 := by nlinarith
      have hstep : (n + 3) ^ 2 * (8 * n + 25) * 125 ≤ (n + 2) ^ 2 * (8 * n + 17) * 176 := by
        nlinarith
      calc 1440000 * (n + 1 + 2) ^ 2 * (8 * (n + 1) + 17) * 125 ^ (n + 1)
          = 1440000 * ((n + 3) ^ 2 * (8 * n + 25) * 125) * 125 ^ n := by rw [pow_succ]; ring
        _ ≤ 1440000 * ((n + 2) ^ 2 * (8 * n + 17) * 176) * 125 ^ n :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
        _ = 176 * (1440000 * (n + 2) ^ 2 * (8 * n + 17) * 125 ^ n) := by ring
        _ ≤ 176 * (65536 * 176 ^ n) := Nat.mul_le_mul_left 176 ih
        _ = 65536 * 176 ^ (n + 1) := by rw [pow_succ]; ring
  have h2000 : 2000 ^ d = 16 ^ d * 125 ^ d := by rw [← mul_pow]; norm_num
  have h2816 : 256 ^ (d + 2) * 11 ^ d = 16 ^ d * (65536 * 176 ^ d) := by
    have hmul : 256 ^ d * 11 ^ d = 16 ^ d * 176 ^ d := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc 256 ^ (d + 2) * 11 ^ d
        = 65536 * (256 ^ d * 11 ^ d) := by rw [pow_add]; ring
      _ = 65536 * (16 ^ d * 176 ^ d) := by rw [hmul]
      _ = 16 ^ d * (65536 * 176 ^ d) := by ring
  rw [h2000, h2816]
  calc 1440000 * (d + 2) ^ 2 * (8 * d + 17) * (16 ^ d * 125 ^ d)
      = 16 ^ d * (1440000 * (d + 2) ^ 2 * (8 * d + 17) * 125 ^ d) := by ring
    _ ≤ 16 ^ d * (65536 * 176 ^ d) := Nat.mul_le_mul_left _ (hreduce d hd)

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2
  rcases h1 with ⟨D1, hD1⟩
  rcases h2 with ⟨D2, hD2⟩
  refine ⟨max (max D1 D2) 55, fun d hd => ?_⟩
  have hd1 : D1 ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hd2 : D2 ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hd55 : 55 ≤ d := (le_max_right _ _).trans hd
  have hsum1 := hD1 d hd1
  have hsum3 := hD2 d hd2
  let F := (terms (11 ^ d)).toFinset
  let S := F.filter (fun u => Odd u ∧ 256 ^ (d + 2) ≤ u)
  have hS_sub : S ⊆ F.filter Odd := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huF, hodd, _⟩
    exact Finset.mem_filter.mpr ⟨huF, hodd⟩
  have hsum_log : 256 ^ (d + 2) * (∑ u ∈ S, (Nat.log 2 u + 1)) ≤ (8 * d + 17) * (∑ u ∈ S, u) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu => log_linear_bound (Finset.mem_filter.mp hu).2.2
  have hsum_u : ∑ u ∈ S, u ≤ 2 * 2000 ^ d := by
    calc ∑ u ∈ S, u
        ≤ ∑ u ∈ F.filter Odd, u := Finset.sum_le_sum_of_subset hS_sub
      _ ≤ ∑ u ∈ F.filter (fun x => x % 4 = 1) ∪ F.filter (fun x => x % 4 = 3), u :=
            Finset.sum_le_sum_of_subset (odd_filter_subset_union F)
      _ = (∑ x ∈ F.filter (fun x => x % 4 = 1), x) +
          (∑ x ∈ F.filter (fun x => x % 4 = 3), x) :=
            Finset.sum_union (mod1_mod3_disjoint F)
      _ ≤ 2000 ^ d + 2000 ^ d := Nat.add_le_add hsum1 hsum3
      _ = 2 * 2000 ^ d := by ring
  have htotal :
      256 ^ (d + 2) * (720000 * (d + 2) ^ 2 * ∑ u ∈ S, (Nat.log 2 u + 1)) ≤
        256 ^ (d + 2) * 11 ^ d := by
    calc 256 ^ (d + 2) * (720000 * (d + 2) ^ 2 * ∑ u ∈ S, (Nat.log 2 u + 1))
        = 720000 * (d + 2) ^ 2 * (256 ^ (d + 2) * ∑ u ∈ S, (Nat.log 2 u + 1)) := by ring
      _ ≤ 720000 * (d + 2) ^ 2 * ((8 * d + 17) * (2 * 2000 ^ d)) :=
            Nat.mul_le_mul_left _ (hsum_log.trans (Nat.mul_le_mul_left _ hsum_u))
      _ = 1440000 * (d + 2) ^ 2 * (8 * d + 17) * 2000 ^ d := by ring
      _ ≤ 256 ^ (d + 2) * 11 ^ d := exp_extreme_bound d hd55
  exact Nat.le_of_mul_le_mul_left htotal (by positivity)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R2_H2_R1
