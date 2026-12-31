import OMAReductions.R_OeisA114137_conjecture1_R1_H2_R1
import Mathlib

/-!
# Bounding odd perfect powers in the shifted binary sequence

Replace the exponent by a prime divisor d, absorbing the cofactor into x.
Since 3 x^d - 1 is a power of two, its valuation is at least
d times the floor of log base two of x. Comparing with H1 gives
d ≤ 16 C² independently of x. For each remaining d, writing the odd index as 2t+1
puts (x, 2^t) on a fixed curve. Neither input requires a prime index.
-/

namespace OMA.R_OeisA114137_conjecture1_R1_H2_R1_H2_R1

/-- A uniform upper bound for the 2-adic valuation, logarithmic in each
of the base and the prime exponent. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ x d m : ℕ, 2 ≤ x → d.Prime → 3 ≤ d → 2 ^ m ∣ 3 * x ^ d - 1 →
    m ≤ C * (Nat.log 2 x + 1) * (Nat.log 2 d + 1)

/-- Finiteness of integral abscissas on each fixed curve, with no
restriction on the prime factors of either coordinate. -/
def H2 : Prop :=
  ∀ d : ℕ, d.Prime → 3 ≤ d →
    {x : ℕ | ∃ y : ℕ, 3 * x ^ d = 2 * y ^ 2 + 1}.Finite

private theorem log_square {d : ℕ} (hd : 0 < d) :
    (Nat.log 2 d + 1) ^ 2 ≤ 4 * d := by
  have aux (n : ℕ) : (n + 1) ^ 2 ≤ 4 * 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
      by_cases hn : n < 2
      · interval_cases n <;> decide
      rw [pow_succ 2 n]
      nlinarith
  exact (aux _).trans (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hd.ne'))

private theorem degree_bound {x d m C : ℕ} (hx : 2 ≤ x) (hd : 0 < d)
    (he : 3 * x ^ d = 2 ^ m + 1)
    (hv : m ≤ C * (Nat.log 2 x + 1) * (Nat.log 2 d + 1)) :
    d ≤ 16 * C ^ 2 := by
  have hL : 0 < Nat.log 2 x := Nat.log_pos (by decide) hx
  have hlo : Nat.log 2 x * d ≤ m := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    rw [pow_mul]
    have hpos : 0 < x ^ d := pow_pos (by omega) _
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : x ≠ 0)) d).trans
      (by omega)
  have hlin : d ≤ 2 * C * (Nat.log 2 d + 1) := by
    apply Nat.le_of_mul_le_mul_left _ hL
    calc
      Nat.log 2 x * d ≤ m := hlo
      _ ≤ C * (Nat.log 2 x + 1) * (Nat.log 2 d + 1) := hv
      _ ≤ C * (2 * Nat.log 2 x) * (Nat.log 2 d + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = Nat.log 2 x * (2 * C * (Nat.log 2 d + 1)) := by ring
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    d * d = d ^ 2 := (sq d).symm
    _ ≤ (2 * C * (Nat.log 2 d + 1)) ^ 2 := Nat.pow_le_pow_left hlin 2
    _ = (2 * C) ^ 2 * (Nat.log 2 d + 1) ^ 2 := mul_pow _ _ _
    _ ≤ (2 * C) ^ 2 * (4 * d) := Nat.mul_le_mul_left _ (log_square hd)
    _ = 16 * C ^ 2 * d := by ring

theorem main : H1 → H2 → OMA.R_OeisA114137_conjecture1_R1_H2_R1.H2 := by
  rintro ⟨C, hv⟩ hfin
  let D := {d : ℕ | d ≤ 16 * C ^ 2 ∧ d.Prime ∧ 3 ≤ d}
  have hD : D.Finite := (Set.finite_Iic (16 * C ^ 2)).subset (fun _ h => h.1)
  let values := fun d : ℕ =>
    (fun x : ℕ => 3 * x ^ d) '' {x : ℕ | ∃ y : ℕ, 3 * x ^ d = 2 * y ^ 2 + 1}
  have hvalues : (⋃ d ∈ D, values d).Finite :=
    hD.biUnion fun d hd => (hfin d hd.2.1 hd.2.2).image _
  obtain ⟨B, hB⟩ := hvalues.bddAbove
  refine ⟨max 2 B, ?_⟩
  intro p q k hp hprime hq hk hk1 he
  obtain ⟨d, hd, hdk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hd3 : 3 ≤ d := by
    obtain ⟨u, hu⟩ := hk.of_dvd_nat hdk
    have := hd.two_le
    omega
  let x := q ^ (k / d)
  have hx : 2 ≤ x := by
    have hpos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hd.pos
    exact hq.two_le.trans (by simpa using Nat.pow_le_pow_right hq.pos hpos)
  have he' : 3 * x ^ d = 2 ^ p + 1 := by
    rw [show x ^ d = q ^ k by unfold x; rw [← pow_mul, Nat.div_mul_cancel hdk]]
    exact he
  have hdiv : 2 ^ p ∣ 3 * x ^ d - 1 := by rw [he', Nat.add_sub_cancel]
  have hdD : d ∈ D :=
    ⟨degree_bound hx hd.pos he' (hv x d p hx hd hd3 hdiv), hd, hd3⟩
  obtain ⟨t, ht⟩ := hprime.odd_of_ne_two (by omega)
  have hmem : 3 * x ^ d ∈ values d := by
    refine ⟨x, ⟨2 ^ t, ?_⟩, rfl⟩
    rw [he', ht, pow_succ, mul_comm 2 t, pow_mul, mul_comm]
  have hle : 3 * x ^ d ≤ B := hB (Set.mem_iUnion₂.mpr ⟨d, hdD, hmem⟩)
  have hlt : p < 2 ^ p := Nat.lt_two_pow_self
  omega

end OMA.R_OeisA114137_conjecture1_R1_H2_R1_H2_R1
