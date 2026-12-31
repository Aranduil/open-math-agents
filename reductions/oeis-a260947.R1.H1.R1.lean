import OMAReductions.R_oeis_a260947_R1

-- uses note #1937577
/-!
For p = 7 modulo 12, split the ordinary-sum obstruction into an order-certificate
sieve, a multiplicative-character estimate, and a finite carry count. The explicit
sieve alternatives are supplied by testing prime factors of p-1 or a small witness.
-/
namespace OMA.R_oeis_a260947_R1_H1_R1

open Finset

/-- A numerical cover by prime factors, or a short direct order certificate. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → p % 4 = 3 → 3 ∣ p - 1 →
    let N := p - 1
    let Q := N.primeFactors.erase 2
    let b := fun q : ℕ => min 4 (q-1)
    let works := fun J : Finset ℕ =>
      J ⊆ Q ∧ (3 * Real.sqrt p * (1 + Real.log p) / (2 * N) *
        ∏ q ∈ J, (1 + Real.sqrt (((q - 1 : ℕ) : ℝ) * b q / (q - b q : ℕ)))) <
        (1/2 : ℝ) - ∑ q ∈ Q \ J, (b q : ℝ) / q
    (∃ J, works J) ∨ ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧ a+b ≤ 410 ∧
      ∀ x ∈ [a,b,a+b,a*b*(a+b)], (x : ZMod p)^N = 1 ∧
        ∀ q ∈ N.primeFactors, (x : ZMod p)^(N/q) ≠ 1

/-- The Fourier bound gives a positive surplus of ordinary sums over the
number of exceptions from primes omitted from the character test. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → p % 4 = 3 → 3 ∣ p - 1 →
    let N := p - 1
    let Q := N.primeFactors.erase 2
    let b := fun q : ℕ => min 4 (q-1)
    let works := fun J : Finset ℕ =>
      J ⊆ Q ∧ (3 * Real.sqrt p * (1 + Real.log p) / (2 * N) *
        ∏ q ∈ J, (1 + Real.sqrt (((q - 1 : ℕ) : ℝ) * b q / (q - b q : ℕ)))) <
        (1/2 : ℝ) - ∑ q ∈ Q \ J, (b q : ℝ) / q
    (∃ J, works J) →
    ∃ s bad : Finset (ZMod p × ZMod p), bad ⊆ s ∧
      (∀ e ∈ s \ bad, e.1 ≠ e.2 ∧
        IsPrimitiveRoot e.1 N ∧ IsPrimitiveRoot e.2 N ∧
        IsPrimitiveRoot (e.1+e.2) N ∧ IsPrimitiveRoot (e.1*e.2*(e.1+e.2)) N) ∧
      (∑ e ∈ s, (e.1.val + e.2.val - (e.1+e.2).val)) + p*bad.card < p*s.card

/-- Extract a pair adding without a carry even if as many as bad.card pairs
must be discarded. -/
def H3 : Prop :=
  ∀ (p : ℕ) [NeZero p] (s bad : Finset (ZMod p × ZMod p)), bad ⊆ s →
    (∑ e ∈ s, (e.1.val + e.2.val - (e.1+e.2).val)) + p*bad.card < p*s.card →
    ∃ e ∈ s \ bad, e.1.val + e.2.val < p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a260947_R1.H1 := by
  intro cover moment extract p hp h37 h4 h3
  letI : Fact p.Prime := ⟨hp⟩
  rcases cover p hp h37 h4 h3 with analytic | ⟨a,b,ha,hab,hs,_,cert⟩
  · obtain ⟨s,bad,hsub,hgood,hm⟩ := moment p hp h37 h4 h3 analytic
    obtain ⟨e,he,hshort⟩ := extract p s bad hsub hm
    exact ⟨e.1,e.2,hgood e he,hshort⟩
  · have root (x : ℕ) (hx : x ∈ [a,b,a+b,a*b*(a+b)]) :
        IsPrimitiveRoot (x : ZMod p) (p-1) := by
      obtain ⟨hpow,hq⟩ := cert x hx
      exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime
        (by omega) hpow (fun q hprime hd => hq q (Nat.mem_primeFactors.mpr ⟨hprime,hd,by omega⟩)))
    have va : (a : ZMod p).val = a := ZMod.val_natCast_of_lt (by omega)
    have vb : (b : ZMod p).val = b := ZMod.val_natCast_of_lt (by omega)
    refine ⟨(a : ZMod p),(b : ZMod p),?_,by simpa only [va,vb] using hs⟩
    refine ⟨?_,root a (by simp),root b (by simp),?_,?_⟩
    · intro h
      have := congrArg ZMod.val h
      omega
    · simpa only [Nat.cast_add] using root (a+b) (by simp)
    · simpa only [Nat.cast_mul,Nat.cast_add] using root (a*b*(a+b)) (by simp)

end OMA.R_oeis_a260947_R1_H1_R1
