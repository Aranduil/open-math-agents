import OMAReductions.R_oeis_a350399_R1
import Mathlib

-- Step oeis-a350399.R1.H1
-- Credit: @LordMike

namespace OeisA350399H1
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
/-- Primes `p`. -/
def xs : List ℕ :=
  [31, 233, 61, 197, 43, 227, 7, 461, 3, 419, 313, 431, 487, 293, 677, 19, 283, 1049, 967, 911, 13, 1181, 1861, 257, 1109, 307, 443, 331, 281, 127, 613, 719, 457, 659, 263, 79, 1087, 557, 73, 1259, 1321, 1607, 463, 773, 1063, 641, 1237, 587, 631, 977, 97, 1459, 1871, 491, 937, 151, 383, 691, 881, 509, 1973, 1093, 827, 859, 373, 1307, 1543, 563, 1019, 1741, 103, 1511, 181, 251, 1613, 929, 467, 757, 601, 59, 733, 1289, 439, 167, 499, 743, 1297, 1733, 811, 1487, 41, 541, 1283, 1303, 337, 761, 1777, 1879, 2003, 173, 347, 109, 397, 1223, 1531, 2099, 17, 179, 271, 1423, 1429, 1637, 23, 157, 191, 401, 523, 1433, 2011, 5, 367, 839, 1051, 1361, 1619, 1811, 211, 449, 863, 1061, 1373, 1979, 1993, 11, 37, 47, 89, 101, 113, 421, 619, 769, 809, 983, 1201, 1471, 2017]
lemma W : xs.all pb = true := by
  decide +kernel
/-- The test for one `n`: a listed prime `p ≤ n` with `2 n - p` and `p (2 n - p) % 2 n` prime. -/
def r (n : ℕ) : Bool :=
  xs.any fun p => Nat.ble p n && pb (2 * n - p) && pb (p * (2 * n - p) % (2 * n))
lemma T : ((List.range 21998).all fun k => r (3 + k)) = true := by
  decide +kernel
end OeisA350399H1
open OeisA350399H1 in
theorem OMA.solution : OMA.R_oeis_a350399_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 3) (List.mem_range.2 (by omega))
  rw [show 3 + (n - 3) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨p, hp, ⟨a, b⟩, c⟩ := h
  have d := L (List.all_eq_true.1 W p hp)
  exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨d.two_le, a⟩, d, L b, L c⟩⟩
