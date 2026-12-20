import OMAReductions.R_oeis_a219157_R1
import Mathlib

-- Step oeis-a219157.R1.H1

namespace OeisA219157H1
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
/-- Lesser twin primes. -/
def xs : List ℕ :=
  [4229, 4217, 4001, 3467, 4271, 5, 2729, 3461, 4337, 191, 3299, 2267, 4049, 1667, 1931, 3329, 11,
  1787, 4259, 1427, 2381, 857, 3581, 1031, 419, 347, 2129, 311, 827, 1451, 1319, 107, 569, 4127,
  4721, 5231, 4787, 1289, 41, 197, 5009, 1697, 2999, 71, 2969, 641, 3167, 3767, 2081, 5849, 3671,
  2687, 6449, 3389, 3917, 4091, 1277, 809, 4517, 521, 1481, 7331, 7949, 17, 2657, 4481, 1049,
  1619, 8087, 227, 1151, 1721, 1877, 2141, 6359, 10937, 137, 281, 431, 1949, 2801, 4019, 239,
  1997, 2087, 3527, 15137, 17921, 3, 29, 101, 269, 617, 3119, 4547, 4799, 10499]
lemma W : (xs.all fun q => pb q && pb (q + 2)) = true := by
  decide +kernel
/-- The partner `p` of `q`. -/
def pp (n q : ℕ) : ℕ := if n % 6 = 2 then n + q else n - (1 + (6 - n % 6) % 6) * q
/-- The size condition on `q`. -/
def c (n q : ℕ) : Bool := if n % 6 = 2 then Nat.blt (2 * q) n else Nat.ble ((1 + (6 - n % 6) % 6) * q) n
/-- The test for one `n`: a twin pair `q`, `q + 2` from `xs` with partner `p` and `p - 2` prime. -/
def r (n : ℕ) : Bool :=
  n == 38451 || xs.any fun q => c n q && Nat.blt q (pp n q) && pb (pp n q) && pb (pp n q - 2)
lemma T : ((List.range 10000).all fun k => r (30001 + k)) = true := by
  decide +kernel
end OeisA219157H1
open OeisA219157H1 in
theorem OMA.solution : OMA.R_oeis_a219157_R1.H1 := fun n h1 h2 h3 => by
  have h := List.all_eq_true.1 T (n - 30001) (List.mem_range.2 (by omega))
  rw [show 30001 + (n - 30001) = n by omega] at h
  simp only [r, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with rfl | ⟨q, hq, ⟨⟨⟨k, d⟩, e⟩, f⟩⟩
  · exact absurd (by simp) h3
  have w := List.all_eq_true.1 W q hq
  simp only [Bool.and_eq_true] at w
  refine ⟨_, _, L e, L w.1, d, L f, L w.2, ?_⟩
  unfold pp c at *
  split_ifs at * <;> simp only [Nat.blt_eq, Nat.ble_eq] at k <;> omega
