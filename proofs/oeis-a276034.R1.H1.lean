import OMAReductions.R_oeis_a276034_R1
import Mathlib

-- Step oeis-a276034.R1.H1
-- Credit: @shingokmg

namespace OeisA276034H1
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
/-- `p` is in A274987, with the exponent `e = log 3 (2 p - 1)` found by search. -/
def i (p : ℕ) : Bool := pb p && (List.range 9).any fun e =>
  Nat.ble (3 ^ e) (2 * p - 1) && Nat.blt (2 * p - 1) (3 ^ (e + 1)) && pb (2 * 3 ^ e - p)
lemma I {p : ℕ} (h : i p = true) : OMA.S_oeis_a276034.inA274987 p := by
  simp only [i, Bool.and_eq_true, List.any_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨a, e, -, ⟨b, c⟩, d⟩ := h
  refine ⟨L a, ?_⟩
  rw [Nat.log_eq_of_pow_le_of_lt_pow b c]
  exact L d
/-- The test for one `n`: `p` and `2 n - p` are both in A274987. -/
def r (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun p => Nat.ble 2 p && i p && i (2 * n - p)
lemma T : ((List.range 1042).all fun k => r (959 + k)) = true := by
  decide +kernel
end OeisA276034H1
open OeisA276034H1 in
theorem OMA.solution : OMA.R_oeis_a276034_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 959) (List.mem_range.2 (by omega))
  rw [show 959 + (n - 959) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, List.mem_range] at h
  obtain ⟨p, a, ⟨b, c⟩, d⟩ := h
  classical
  exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨b, by omega⟩, I c, I d⟩⟩
