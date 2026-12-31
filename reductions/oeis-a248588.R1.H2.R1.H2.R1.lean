import OMAReductions.R_oeis_a248588_R1_H2_R1

/-!
For prime powers and products of two distinct primes, the divisor
sum is at most twice the argument. If m+n divides it with n>0,
the quotient must be one.
-/

namespace OMA.R_oeis_a248588_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  (∀ n p e : ℕ, 0 < n → p.Prime →
    ((p^e+n ∣ sigma 1 (p^e)) ↔ n = ∑ j ∈ Finset.range e, p^j)) ∧
  ∀ n p q : ℕ, 0 < n → p.Prime → q.Prime → p ≠ q →
    ((p*q+n ∣ sigma 1 (p*q)) ↔ n = p+q+1)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    (∀ p e : ℕ, p.Prime → n ≠ ∑ j ∈ Finset.range e, p^j) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → n ≠ p+q+1) →
    ∃ m : ℕ, 0 < m ∧ m+n ∣ sigma 1 m

theorem main : H1 → H2 → OMA.R_oeis_a248588_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hp : ∃ p e : ℕ, p.Prime ∧ n = ∑ j ∈ Finset.range e, p^j
  · obtain ⟨p,e,hp,he⟩ := hp
    exact ⟨p^e,pow_pos hp.pos _,(h1.1 n p e (by omega) hp).mpr he⟩
  by_cases hs : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p+q+1
  · obtain ⟨p,q,hp,hq,hne,he⟩ := hs
    exact ⟨p*q,Nat.mul_pos hp.pos hq.pos,(h1.2 n p q (by omega) hp hq hne).mpr he⟩
  · exact h2 n hn (fun p e hpr he => hp ⟨p,e,hpr,he⟩)
      (fun p q hP hQ hne he => hs ⟨p,q,hP,hQ,hne,he⟩)

end OMA.R_oeis_a248588_R1_H2_R1_H2_R1
