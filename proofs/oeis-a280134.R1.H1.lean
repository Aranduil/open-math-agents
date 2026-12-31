import OMAReductions.R_oeis_a280134_R1
import Mathlib

-- Step oeis-a280134.R1.H1
-- Credit: @LordMike

namespace OeisA280134H1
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
/-- Numbers `k` with `4 k + 3` prime. -/
def xs : List ℕ :=
  [0, 1, 2, 4, 20, 164, 142, 56, 40, 26, 52, 32, 16, 34, 5, 14, 151, 115, 122, 146, 172, 86, 124, 44, 82, 62, 76, 170, 94, 157, 59, 25, 110, 49, 149, 109, 95, 130, 7, 91]
lemma W : xs.all (fun k => pb (4 * k + 3)) = true := by
  decide +kernel
/-- The test for one `n`: a listed `k` with `4 k + 3 ≤ n` and `4 (n - k - 1) + 3` prime. -/
def r (n : ℕ) : Bool :=
  xs.any fun k => Nat.ble (4 * k + 3) n && pb (4 * (n - k - 1) + 3)
lemma T : ((List.range 29990).all fun k => r (11 + k)) = true := by
  decide +kernel
end OeisA280134H1
open OeisA280134H1 in
theorem OMA.solution : OMA.R_oeis_a280134_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 11) (List.mem_range.2 (by omega))
  rw [show 11 + (n - 11) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨k, hk, a, b⟩ := h
  exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), a,
    L (List.all_eq_true.1 W k hk), L b⟩⟩
