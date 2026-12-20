import OMAReductions.R_oeis_a230516_R1
import Mathlib

-- Step oeis-a230516.R1.H1
-- Credit: @manolosake

namespace OeisA230516H1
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
/-- A sound primality test; it finds the primes below 1004004. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 1001 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- `x ^ 2 + x ∓ 1` are both prime. -/
def t (x : ℕ) : Bool := pb (x ^ 2 + x - 1) && pb (x ^ 2 + x + 1)
lemma Q {x : ℕ} (h : t x = true) : OMA.S_oeis_a230516.IsTwinPair x := by
  simp only [t, Bool.and_eq_true] at h
  exact ⟨L h.1, L h.2⟩
/-- The test for one `n`: a sum `a + b + (n - a - b)` of three twin-pair generators. -/
def r (n : ℕ) : Bool :=
  (List.range n).any fun a => t a && (List.range n).any fun b =>
    Nat.ble 1 a && Nat.ble a b && Nat.ble (a + 2 * b) n && t b && t (n - a - b)
lemma T : ((List.range 995).all fun k => r (6 + k)) = true := by
  decide +kernel
end OeisA230516H1
open OeisA230516H1 in
theorem OMA.solution : OMA.R_oeis_a230516_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 6) (List.mem_range.2 (by omega))
  rw [show 6 + (n - 6) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨a, -, ha, b, -, ⟨⟨⟨⟨x, y⟩, z⟩, hb⟩, hc⟩⟩ := h
  exact ⟨a, b, n - a - b, x, y, by omega, by omega, Q ha, Q hb, Q hc⟩
