import OMAReductions.R_oeis_a303998_R1
import Mathlib

-- Step oeis-a303998.R1.H1

namespace OeisA303998H1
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
/-- The test for one `n`: `2 n + 1 - 2 ^ k - C(2 m, m)` is prime for small `k`, `m`. -/
def r (n : ℕ) : Bool :=
  (List.range 15).any fun k => (List.range 8).any fun m => Nat.ble (k + 1) n && Nat.ble (m + 1) n &&
    Nat.blt (2 ^ (k + 1) + (2 * (m + 1)).choose (m + 1)) (2 * n + 1) &&
      pb (2 * n + 1 - 2 ^ (k + 1) - (2 * (m + 1)).choose (m + 1))
lemma T : ((List.range 9998).all fun k => r (3 + k)) = true := by
  decide +kernel
end OeisA303998H1
open OeisA303998H1 in
theorem OMA.solution : OMA.R_oeis_a303998_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 3) (List.mem_range.2 (by omega))
  rw [show 3 + (n - 3) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨k, -, m, -, ⟨⟨a, b⟩, c⟩, d⟩ := h
  refine Finset.card_pos.2 ⟨(_, k + 1, m + 1), Finset.mem_filter.2 ⟨?_, L d, ?_⟩⟩
  all_goals try simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  all_goals generalize 2 ^ (k + 1) = u at *
  all_goals generalize (2 * (m + 1)).choose (m + 1) = v at *
  all_goals omega
