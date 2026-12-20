import OMAReductions.R_oeis_a185091_R1
import Mathlib

-- Step oeis-a185091.R1.H1

namespace OeisA185091H1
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
/-- `1` or a prime. -/
def t (m : ℕ) : Bool := m == 1 || pb m
lemma U {m : ℕ} (h : t m = true) : m = 1 ∨ m.Prime := by
  simp only [t, Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp_right L
/-- The test for one `n`: `2 n - 1 = 2 p + q` with `p`, `q` each `1` or prime. -/
def r (n : ℕ) : Bool :=
  (List.range 42).any fun p => Nat.ble (2 * p) (2 * n - 1) && t p && t (2 * n - 1 - 2 * p)
lemma T : ((List.range 399).all fun k => r (2 + k)) = true := by
  decide +kernel
end OeisA185091H1
open OeisA185091H1 in
theorem OMA.solution : OMA.R_oeis_a185091_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 2) (List.mem_range.2 (by omega))
  rw [show 2 + (n - 2) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨p, -, ⟨a, b⟩, c⟩ := h
  exact ⟨p, _, U b, U c, by omega⟩
