import OMAReductions.R_oeis_a187754_R1
import Mathlib

-- Step oeis-a187754.R1.H1

namespace OeisA187754H1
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
lemma X {p E : ℕ} (hp : p.Prime) (h : E < p) : p.gcd E.factorial = 1 :=
  (Nat.coprime_or_dvd_of_prime hp _).resolve_right fun d => by
    have := hp.dvd_factorial.1 d
    omega
/-- `m` has a factor below `min (m - 1) 54`. -/
def c (m : ℕ) : Bool := m.gcd (m - 1 - (m - 1 - 54)).factorial != 1
lemma N {m : ℕ} (h : c m = true) : ¬ m.Prime := fun hp => by
  simp only [c, bne_iff_ne] at h
  exact h (X hp (by have := hp.two_le; omega))
/-- `x` is a twin prime. -/
def w (x : ℕ) : Bool := pb x && (pb (x + 2) || pb (x - 2))
lemma W {x : ℕ} (h : w x = true) : OMA.S_oeis_a187754.Tw x := by
  simp only [w, Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨L h.1, h.2.imp L L⟩
/-- The test for one twin prime `p`: a sum of three twin primes `s ≤ r ≤ p - s - r`. -/
def r (p : ℕ) : Bool :=
  c p || c (p + 2) && c (p - 2) || (List.range p).any fun s => w s && (List.range p).any fun r =>
    Nat.ble s r && Nat.ble (s + 2 * r) p && w r && w (p - s - r)
lemma T : ((List.range 2990).all fun k => r (11 + k)) = true := by
  decide +kernel
end OeisA187754H1
open OeisA187754H1 in
theorem OMA.solution : OMA.R_oeis_a187754_R1.H1 := fun p h1 hp h2 => by
  have h := List.all_eq_true.1 T (p - 11) (List.mem_range.2 (by omega))
  rw [show 11 + (p - 11) = p by omega] at h
  simp only [r, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, List.any_eq_true] at h
  rcases h with (h | ⟨h, k⟩) | ⟨s, -, hs, r, -, ⟨⟨⟨x, y⟩, hr⟩, hq⟩⟩
  · exact absurd hp.1 (N h)
  · exact False.elim (hp.2.elim (N h) (N k))
  exact ⟨p - s - r, r, s, W hq, W hr, W hs, x, by omega, by omega⟩
