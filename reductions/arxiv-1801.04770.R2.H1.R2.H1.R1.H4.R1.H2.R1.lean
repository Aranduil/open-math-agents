import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1
import Mathlib

/-!
# Simple prime factors of a tenth power minus two

Source: https://github.com/lefttosolve2/open-math-agents/pull/405955
Source: https://arxiv.org/abs/1801.04770, Conjecture 32
Source: https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI
Source: https://github.com/dawncx0825/JSP-000300-Lean/tree/d1344db5b7ea267daa381975388b9969ba17aa5e
Source: https://github.com/lefttosolve2/open-math-agents/pull/398591
Credit: @Antimony67. The tensor crossing obstruction is due to OpenAI,
with a project formalization by @wojcik-kacper. The two prime classes
use Xiru An's work over the quadratic field of discriminant 12.

Separate two inputs to the quadratic spectral argument. For the first
we use just one dyadic denominator for a whole sum of contractions.
For the second we use theta and interval Mertens estimates with either
choice of endpoints, for the two Frobenius classes. The remaining
conditional estimate has no square-class parameter or square root.
It counts every prime of multiplicity one exactly once, and drops all
primes with higher multiplicity, including odd ones. This makes a stronger
arithmetic statement than a bound on the squarefree kernel.

All three propositions below have only Mathlib parameters.
-/

namespace OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1_H2_R1
open Filter Real
open scoped Classical

def H1 : Prop :=
  ¬∀ A D : ℕ, 0<D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ)
      (t : Fin 4 → ∀ i, Fin (2^w) → Fin (2^(u i)) → Fin (2^(v i)) → ℤ),
    r ≤ 2^(w/D) ∧ (∀ i, u i + v i ≤ w ∧ ∀ l x j a, |t l i x j a| ≤ 2^(3*C*w)) ∧
    ∀ x y z q, ∃ b : ℤ,
      |(if x=z ∧ y=q then (1:ℝ) else 0) -
        (2:ℝ)^(-(↑(C*w):ℤ)) * ↑(∑ i, ∑ j, ∑ k, ∑ a, ∑ d,
          t 0 i x j d * t 1 i y j a * t 2 i z k a * t 3 i q k d) -
        2^(A*w)*b| ≤ (2^(A*w))⁻¹

def H2 : Prop :=
  ∀ S : Nat.Primes → Prop,
    (S = (fun p => p.val%12=1 ∨ p.val%12=11) ∨ S = (fun p => p.val%12=5 ∨ p.val%12=7)) →
    (∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop, ∀ s : Finset Nat.Primes,
      (∀ p, p ∈ s ↔ log p.val ≤ x) →
      |(∑ p ∈ s.filter S, log p.val) - exp x/2| ≤ exp (x-c*√x)) ∧
    (∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℝ, x ≤ y → ∀ s : Finset Nat.Primes,
        (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
        (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
        |(∑ p ∈ s.filter S, log p.val / p.val) - (y-x)/2| ≤ exp (-c*√x))

def H3 : Prop :=
  (¬∀ A D : ℕ, 0<D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ)
      (t : Fin 4 → ∀ i, Fin (2^w) → Fin (2^(u i)) → Fin (2^(v i)) → ℤ),
    r ≤ 2^(w/D) ∧ (∀ i, u i + v i ≤ w ∧ ∀ l x j a, |t l i x j a| ≤ 2^(3*C*w)) ∧
    ∀ x y z q, ∃ b : ℤ,
      |(if x=z ∧ y=q then (1:ℝ) else 0) -
        (2:ℝ)^(-(↑(C*w):ℤ)) * ↑(∑ i, ∑ j, ∑ k, ∑ a, ∑ d,
          t 0 i x j d * t 1 i y j a * t 2 i z k a * t 3 i q k d) -
        2^(A*w)*b| ≤ (2^(A*w))⁻¹) →
  (∀ S : Nat.Primes → Prop,
    (S = (fun p => p.val%12=1 ∨ p.val%12=11) ∨ S = (fun p => p.val%12=5 ∨ p.val%12=7)) →
    (∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop, ∀ s : Finset Nat.Primes,
      (∀ p, p ∈ s ↔ log p.val ≤ x) →
      |(∑ p ∈ s.filter S, log p.val) - exp x/2| ≤ exp (x-c*√x)) ∧
    (∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℝ, x ≤ y → ∀ s : Finset Nat.Primes,
        (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
        (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
        |(∑ p ∈ s.filter S, log p.val / p.val) - (y-x)/2| ≤ exp (-c*√x))) →
  ∀ a : ℕ, 2^120 < a →
    let n := a^10-2
    a^6 ≤ 2^240 * (∏ p ∈ n.primeFactors.filter (fun p => ¬p^2 ∣ n), p)^5

lemma one_prime {p d n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hm : ¬p^2 ∣ n)
    {w : ℤ} (hw : (d:ℤ)*n=w^2) : p ∣ d := by
  have he : d*n = w.natAbs^2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hw
  have hv : p ∣ w.natAbs^2 := he ▸ dvd_mul_of_dvd_right hpn d
  have hu := hp.dvd_of_dvd_pow hv
  by_contra hn
  exact hm (((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left
    (by rw [he]; exact pow_dvd_pow_of_dvd hu 2))

lemma simple_primes {n d : ℕ} {w : ℤ} (hw : (d:ℤ)*n=w^2) :
    (∏ p ∈ n.primeFactors.filter (fun p => ¬p^2 ∣ n), p) ∣ d := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.prime
  · intro p hp
    obtain ⟨hf,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hf
    exact one_prime hpr hpn hm hw

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1.H2 := by
  rintro cross primes height a d ha hd ⟨w,hw⟩
  by_cases h : 2^120 < a
  · have ha' : 2≤a^10 := (show 2≤2^10 by decide).trans
      (Nat.pow_le_pow_left (by omega) 10)
    have hw' : (d:ℤ)*((a^10-2:ℕ):ℤ)=w^2 := by
      rw [Nat.cast_sub ha',Nat.cast_pow,Nat.cast_ofNat]
      exact hw
    have hp := Nat.le_of_dvd hd (simple_primes hw')
    exact (height cross primes a h).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by decide : 240≤720)) (Nat.pow_le_pow_left hp 5))
  · have hb := Nat.pow_le_pow_left (le_of_not_gt h) 6
    rw [← pow_mul] at hb
    exact hb.trans (Nat.le_mul_of_pos_right _ (pow_pos hd 5))

end OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1_H2_R1
