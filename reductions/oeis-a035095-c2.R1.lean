import OMAStatements.S_oeis_a035095_c2
import Mathlib

/-!
# Reduction oeis-a035095-c2.R1

Split at the value of the prime `q = Nat.nth Nat.Prime n`. `H1` covers `q ≤ 1000` and is proved
below as `H1_holds`: for each prime `q ≤ 1000` the kernel finds the least `k ≥ 1` with `k * q + 1`
prime and checks `k ≤ q`. Then `k * q + 1` is the least prime congruent to `1` modulo `q`, and
every prime factor of `k * q` is at most `q`, so both sides equal `k * q + 1`. All tested numbers
lie below `1001 ^ 2`, where trial division by `d < 1001` decides primality. `H2` is the tail
`1000 < q`.
-/

namespace OMA.R_oeis_a035095_c2_R1

open OMA.S_oeis_a035095_c2

/-- Primes `q ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, Nat.nth Nat.Prime n ≤ 1000 →
  a n = smallestPrimeWithGpf (Nat.nth Nat.Prime n)

/-- Primes `q > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < Nat.nth Nat.Prime n →
  a n = smallestPrimeWithGpf (Nat.nth Nat.Prime n)

/-- Trial division by `d < B` decides primality below `B ^ 2`. -/
theorem tp_iff {B p : ℕ} (hp : p < B * B) : (decide (2 ≤ p) && (List.range B).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) = true ↔ p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hn
    have hpos : 0 < p := by omega
    have hsq := Nat.minFac_sq_le_self hpos hn
    have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hm2 := hmp.two_le
    have hlt : Nat.minFac p < B := by
      by_contra hge
      rw [not_lt] at hge
      nlinarith [Nat.mul_le_mul hge hge]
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

theorem table : ∀ q < 1001, (decide (2 ≤ q) && (List.range 1001).all (fun d => decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = false ∨
    ∃ k < q + 1, 0 < k ∧ (decide (2 ≤ (k * q + 1)) && (List.range 1001).all (fun d => decide (d < 2) || decide ((k * q + 1) < d * d) || decide ((k * q + 1) % d ≠ 0))) = true ∧ ∀ j < k, (decide (2 ≤ (j * q + 1)) && (List.range 1001).all (fun d => decide (d < 2) || decide ((j * q + 1) < d * d) || decide ((j * q + 1) % d ≠ 0))) = false := by
  decide +kernel

/-- A least prime `p₀ ≡ 1 (mod q)` with `q` the greatest prime factor of `p₀ - 1` is both
sides of the identity. -/
theorem key {q p₀ : ℕ} (hq : q.Prime) (hp₀ : p₀.Prime) (hmod : p₀ % q = 1)
    (hg : IsGreatestPrimeFactor q (p₀ - 1)) (hmin : ∀ p < p₀, p.Prime → p % q ≠ 1) :
    sInf {p : ℕ | Nat.Prime p ∧ p % q = 1} = p₀ ∧ smallestPrimeWithGpf q = p₀ := by
  constructor
  · exact le_antisymm (Nat.sInf_le ⟨hp₀, hmod⟩)
      (le_csInf ⟨p₀, hp₀, hmod⟩ fun p ⟨hp, hm⟩ => not_lt.1 fun h => hmin p h hp hm)
  · unfold smallestPrimeWithGpf
    refine le_antisymm (Nat.sInf_le ⟨hp₀, hg⟩)
      (le_csInf ⟨p₀, hp₀, hg⟩ fun p ⟨hp, hg'⟩ => not_lt.1 fun h => hmin p h hp ?_)
    obtain ⟨c, hc⟩ := hg'.2.1
    have h2 := hp.two_le
    have hpc : p = 1 + q * c := by omega
    rw [hpc, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hq.one_lt

theorem H1_holds : H1 := by
  intro n hn
  set q := Nat.nth Nat.Prime n with hqdef
  have hq : q.Prime := Nat.prime_nth_prime n
  rcases table q (by omega) with h | ⟨k, hk, hk0, hkp, hj⟩
  · rw [(tp_iff (by nlinarith)).mpr hq] at h
    exact Bool.noConfusion h
  have hkq : k * q ≤ 1000 * 1000 := Nat.mul_le_mul (by omega) hn
  have hp₀ : (k * q + 1).Prime := (tp_iff (by omega)).mp hkp
  have hmod : (k * q + 1) % q = 1 := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hq.one_lt
  have hg : IsGreatestPrimeFactor q (k * q + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    refine ⟨hq, dvd_mul_left q k, fun r hr hrd => ?_⟩
    rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
    · exact (Nat.le_of_dvd hk0 h).trans (by omega)
    · exact Nat.le_of_dvd hq.pos h
  have hmin : ∀ p < k * q + 1, p.Prime → p % q ≠ 1 := by
    intro p hp hpr hpm
    have hdm := Nat.div_add_mod p q
    rw [hpm] at hdm
    have hjk : p / q < k := by
      by_contra hge
      rw [not_lt] at hge
      have := Nat.mul_le_mul_left q hge
      nlinarith
    have hf := hj (p / q) hjk
    have hpe : p / q * q + 1 = p := by rw [Nat.mul_comm]; exact hdm
    rw [hpe, (tp_iff (by omega)).mpr hpr] at hf
    exact Bool.noConfusion hf
  obtain ⟨h1, h2⟩ := key hq hp₀ hmod hg hmin
  unfold a
  rw [h1, h2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a035095_c2.main := by
  intro h1 h2 n
  by_cases h : Nat.nth Nat.Prime n ≤ 1000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a035095_c2_R1
