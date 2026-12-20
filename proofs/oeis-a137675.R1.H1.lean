import OMAReductions.R_oeis_a137675_R1
import Mathlib

-- Step oeis-a137675.R1.H1
-- Credit: @mkahugu

namespace OeisA137675H1
/-- A sound primality test; it finds the primes below 10816. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && Nat.blt n 10816 && Nat.beq (n.gcd (n - 1 - (n - 1 - 103)).factorial) 1
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h.1.1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h4 : m ≤ 103 := by nlinarith [h.1.2]
  have h5 : m < n := by nlinarith
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by omega : m ≤ n - 1 - (n - 1 - 103)))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
lemma X {p E : ℕ} (hp : p.Prime) (h : E < p) : p.gcd E.factorial = 1 :=
  (Nat.coprime_or_dvd_of_prime hp _).resolve_right fun d => by
    have := hp.dvd_factorial.1 d
    omega
/-- `0 < y`, `6 y < p` and `p ∓ 6 y` are both prime. -/
def s (p y : ℕ) : Bool := Nat.blt 0 y && Nat.blt (6 * y) p && pb (p - 6 * y) && pb (p + 6 * y)
lemma S {p y : ℕ} (h : s p y = true) : 0 < 6 * y ∧ 6 * y < p ∧ OMA.S_oeis_a137675.SymPrime p (6 * y) := by
  simp only [s, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨by omega, h.1.1.2, L h.1.2, L h.2⟩
/-- The test for one `p`: `p` is composite, or it has four offsets `6 a < 6 b < 6 c < 6 d < p`. -/
def r (p : ℕ) : Bool :=
  Nat.blt 97 p && p.gcd (Nat.factorial 97) != 1 || p.gcd (Nat.factorial 61) != 1 ||
    (List.range 92).any fun a => s p a && (List.range 92).any fun b => Nat.blt a b && (s p b &&
      (List.range 92).any fun c => Nat.blt b c && (s p c &&
        (List.range 92).any fun d => Nat.blt c d && s p d))
lemma T : ((List.range 9939).all fun k => r (62 + k)) = true := by
  decide +kernel
end OeisA137675H1
open OeisA137675H1 in
theorem OMA.solution : OMA.R_oeis_a137675_R1.H1 := fun p h1 hp h2 => by
  have h := List.all_eq_true.1 T (p - 62) (List.mem_range.2 (by omega))
  rw [show 62 + (p - 62) = p by omega] at h
  simp only [r, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, List.any_eq_true] at h
  rcases h with (⟨a, b⟩ | b) | ⟨a, -, ha, b, -, ab, hb, c, -, bc, hc, d, -, cd, hd⟩
  · exact absurd (X hp a) b
  · exact absurd (X hp h2) b
  exact ⟨6 * a, 6 * b, 6 * c, 6 * d, (S ha).1, by omega, by omega, by omega, (S hd).2.1, (S ha).2.2,
    (S hb).2.2, (S hc).2.2, (S hd).2.2⟩
