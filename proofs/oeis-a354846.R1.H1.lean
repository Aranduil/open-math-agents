import OMAReductions.R_oeis_a354846_R1
import Mathlib

-- Step oeis-a354846.R1.H1

namespace OeisA354846H1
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
/-- The test for one `k`: `k` is prime, or `totativeSum k - t` is prime for a totative `t`. -/
def r (k : ℕ) : Bool :=
  pb k || (List.range k).any fun t => Nat.ble 1 t && t.gcd k == 1 &&
    pb (OMA.S_oeis_a354846.totativeSum k - t)
lemma T : ((List.range 499).all fun k => r (2 + k)) = true := by
  decide +kernel
end OeisA354846H1
open OeisA354846H1 in
theorem OMA.solution : OMA.R_oeis_a354846_R1.H1 := fun k h1 h2 hk => by
  have h := List.all_eq_true.1 T (k - 2) (List.mem_range.2 (by omega))
  rw [show 2 + (k - 2) = k by omega] at h
  simp only [r, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, Nat.ble_eq,
    beq_iff_eq] at h
  rcases h with h | ⟨t, ht, ⟨a, b⟩, c⟩
  · exact absurd (L h) hk
  exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨a, ht⟩, b⟩, L c⟩
