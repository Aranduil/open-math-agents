import OMAReductions.R_OeisA216265_conjecture_R1_H2_R1
import Mathlib

-- Step OeisA216265.conjecture.R1.H2.R1.H1

namespace OeisA216265H1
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
/-- A sound primality test; it finds the primes below 8590138489. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 92682 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- The test for one `n`: `n ^ 3 - d` is prime for some `d < n`. -/
def r (n : ℕ) : Bool :=
  (List.range 134).any fun d => Nat.blt d n && pb (n ^ 3 - d)
lemma T : ((List.range 48).all fun k => r (2001 + k)) = true := by
  decide +kernel
end OeisA216265H1
open OeisA216265H1 in
theorem OMA.solution : OMA.R_OeisA216265_conjecture_R1_H2_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 2001) (List.mem_range.2 (by omega))
  rw [show 2001 + (n - 2001) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨d, -, a, b⟩ := h
  have := (L b).two_le
  exact ⟨_, L b, by omega, by omega⟩
