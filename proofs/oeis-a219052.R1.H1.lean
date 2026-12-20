import OMAReductions.R_oeis_a219052_R1
import Mathlib

-- Step oeis-a219052.R1.H1

namespace OeisA219052H1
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
/-- A sound primality test; it finds the primes below 1147041. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 1070 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- The test for one `n`: primes `q` and `n - q c(n)` with `(n - q c(n)) ^ 2 + q ^ 2 - 1` prime. -/
def r (n : ℕ) : Bool :=
  (List.range n).any fun q => Nat.ble (2 * q) n && Nat.ble (q * OMA.S_oeis_a219052.c n) n && pb q &&
    pb (n - q * OMA.S_oeis_a219052.c n) && pb ((n - q * OMA.S_oeis_a219052.c n) ^ 2 + q ^ 2 - 1)
lemma T : ((List.range 300).all fun k => r (785 + k)) = true := by
  decide +kernel
end OeisA219052H1
open OeisA219052H1 in
theorem OMA.solution : OMA.R_oeis_a219052_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 785) (List.mem_range.2 (by omega))
  rw [show 785 + (n - 785) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨q, -, ⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩ := h
  exact ⟨_, q, by omega, a, L e, L d, L f⟩
