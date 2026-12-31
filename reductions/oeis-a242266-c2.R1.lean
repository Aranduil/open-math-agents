import OMAStatements.S_oeis_a242266_c2
import Mathlib

/-!
# Reduction oeis-a242266-c2.R1

Split at `p = 1500`. `H1` is the finite range `p ≤ 1500`; it is proved below as `H1_holds`. The first
`14` prime sums are certified (each prime by counting primes below it). For every odd prime
`p ≤ 1500` the kernel finds `k ≤ 14` with `s = primeSum k < p`, `s ^ (p - 1) ≡ 1` and
`s ^ ((p - 1) / q) ≢ 1 (mod p)` for every divisor `q ≥ 2` of `p - 1`, so `s` has order `p - 1`.
Primality below `1521 = 39 ^ 2` is decided by trial division by `d < 39`. `H2` is the open tail.
-/

namespace OMA.R_oeis_a242266_c2_R1

open OMA.S_oeis_a242266_c2

/-- The finite range `p ≤ 1500`. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 1500 → p.Prime → p ≠ 2 → ∃ k : ℕ, 1 ≤ k ∧ primeSum k < p ∧
      orderOf (primeSum k : ZMod p) = p - 1

/-- The open tail `1500 < p`. -/
def H2 : Prop := ∀ p : ℕ, 1500 < p → p.Prime → p ≠ 2 → ∃ k : ℕ, 1 ≤ k ∧ primeSum k < p ∧
      orderOf (primeSum k : ZMod p) = p - 1

/-- Trial division by `d < 39` decides primality below `1521`. -/
theorem tp_iff {p : ℕ} (hp : p < 1521) : (decide (2 ≤ p) && (List.range 39).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) = true ↔ p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hn
    have hpos : 0 < p := by omega
    have hsq := Nat.minFac_sq_le_self hpos hn
    have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hm2 := hmp.two_le
    have hlt : Nat.minFac p < 39 := by nlinarith
    rcases h _ hlt with (h' | h') | h'
    · omega
    · nlinarith
    · exact h' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  · intro hpr
    refine ⟨hpr.two_le, fun d _ => ?_⟩
    by_cases hd : d < 2
    · exact Or.inl (Or.inl hd)
    by_cases hdd : p < d * d
    · exact Or.inl (Or.inr hdd)
    refine Or.inr fun hmod => ?_
    rcases (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · subst h1
      nlinarith

theorem count_eq {n : ℕ} (hn : n < 1521) :
    Nat.count Nat.Prime n = Nat.count (fun q => (decide (2 ≤ q) && (List.range 39).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [Finset.mem_range] at hx
  exact (tp_iff (by omega)).symm

theorem sums_ok : ∀ k < 14, ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD (k + 1) 0 - ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0 < 1521 ∧
    (decide (2 ≤ (([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD (k + 1) 0 - ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0)) && (List.range 39).all (fun d => decide (d < 2) || decide ((([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD (k + 1) 0 - ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0) < d * d) || decide ((([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD (k + 1) 0 - ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0) % d ≠ 0))) = true ∧
    Nat.count (fun q => (decide (2 ≤ q) && (List.range 39).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) (([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD (k + 1) 0 - ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0) = k ∧ ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0 ≤ ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD (k + 1) 0 := by
  decide +kernel

theorem primeSum_eq : ∀ k, k ≤ 14 → primeSum k = ([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0 := by
  intro k
  induction k with
  | zero => intro _; simp [primeSum]
  | succ k ih =>
    intro hk
    obtain ⟨hl, htp, hc, hle⟩ := sums_ok k (by omega)
    rw [← count_eq hl] at hc
    have hnth := Nat.nth_count ((tp_iff hl).mp htp)
    rw [hc] at hnth
    unfold primeSum at ih ⊢
    rw [Finset.sum_range_succ, ih (by omega), hnth]
    omega

theorem pow_one_iff {p a m : ℕ} : (a : ZMod p) ^ m = 1 ↔ a ^ m % p = 1 % p := by
  have h1 : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
  rw [← h1, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']

theorem table : (List.range 1501).all (fun p => !(decide (2 ≤ p) && (List.range 39).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) || decide (p = 2) ||
    (List.range 15).any (fun k => decide (1 ≤ k) && decide (([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0 < p) &&
      decide (([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0 ^ (p - 1) % p = 1 % p) &&
      (List.range p).all (fun q => decide (q < 2) || decide ((p - 1) % q ≠ 0) ||
        decide (([0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281] : List ℕ).getD k 0 ^ ((p - 1) / q) % p ≠ 1 % p)))) = true := by
  decide +kernel

theorem H1_holds : H1 := by
  intro p hN hp h2
  have h := List.all_eq_true.mp table p (List.mem_range.mpr (by omega))
  have htp : (decide (2 ≤ p) && (List.range 39).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) = true := (tp_iff (by omega)).mpr hp
  rw [htp] at h
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨k, hk, ⟨⟨⟨hk1, hlt⟩, hpow⟩, hall⟩⟩
  · exact absurd h h2
  have hps := primeSum_eq k (by omega)
  refine ⟨k, hk1, by rw [hps]; exact hlt, ?_⟩
  rw [hps]
  apply orderOf_eq_of_pow_and_pow_div_prime (by have := hp.two_le; omega)
  · exact pow_one_iff.mpr hpow
  · intro q hq hqd
    rw [Ne, pow_one_iff]
    rw [List.all_eq_true] at hall
    have := hall q (List.mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hqd)
      (by have := hp.two_le; omega)))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (h' | h') | h'
    · exact absurd hq.two_le (by omega)
    · exact absurd (Nat.mod_eq_zero_of_dvd hqd) h'
    · exact h'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242266_c2.main := by
  intro h1 h2 p hp hp2
  by_cases h : p ≤ 1500
  · exact h1 p h hp hp2
  · exact h2 p (by omega) hp hp2

end OMA.R_oeis_a242266_c2_R1
