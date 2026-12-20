import OMAReductions.R_oeis_a281543_R1
import Mathlib

-- Step oeis-a281543.R1.H1

namespace OeisA281543H1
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
/-- A sound primality test; it finds the primes below 100020001. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 10000 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- The test for one `n`: `x ^ 2 + (n - x) ^ 2` or its half is prime for some `x ≤ n - x`. -/
def r (n : ℕ) : Bool :=
  (List.range 96).any fun x => Nat.ble 1 x && Nat.ble x (n - x) &&
    (pb (x ^ 2 + (n - x) ^ 2) || (x ^ 2 + (n - x) ^ 2) % 2 == 0 && pb ((x ^ 2 + (n - x) ^ 2) / 2))
lemma T : ((List.range 9999).all fun k => r (2 + k)) = true := by
  decide +kernel
end OeisA281543H1
open OeisA281543H1 in
theorem OMA.solution : OMA.R_oeis_a281543_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 2) (List.mem_range.2 (by omega))
  rw [show 2 + (n - 2) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨x, -, ⟨a, b⟩, c⟩ := h
  exact Finset.card_pos.2 ⟨(x, n - x), Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨Finset.mem_Icc.2 ⟨a, by omega⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, b, by omega,
    c.imp L fun h => ⟨Nat.dvd_of_mod_eq_zero h.1, L h.2⟩⟩⟩
