import OMAReductions.R_oeis_a154940_R1
import Mathlib

-- Step oeis-a154940.R1.H1

namespace OeisA154940H1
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
open OMA.S_oeis_a154940
/-- The test for one `n`: `n - L(s) - C(t)` is an odd prime. -/
def r (n : ℕ) : Bool :=
  (List.range 13).any fun s => (List.range 7).any fun t =>
    Nat.ble (lucas s + (2 * t).choose t / (t + 1)) n && pb (n - lucas s - (2 * t).choose t / (t + 1)) &&
      (n - lucas s - (2 * t).choose t / (t + 1)) % 2 == 1
lemma T : ((List.range 296).all fun k => r (5 + k)) = true := by
  decide +kernel
end OeisA154940H1
open OeisA154940H1 in
theorem OMA.solution : OMA.R_oeis_a154940_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 5) (List.mem_range.2 (by omega))
  rw [show 5 + (n - 5) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨s, -, t, -, ⟨a, d⟩, e⟩ := h
  refine ⟨_, s, t, L d, Nat.odd_iff.2 e, ?_⟩
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  generalize (2 * t).choose t / (t + 1) = v at *
  omega
