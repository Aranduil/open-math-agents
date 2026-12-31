import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1

/-! # Exponent classes and a finite order sieve for the hyperperfect power-shift family

For the prime parameter p and exponent k, the polynomial X^k-X+1 has a sixth
cyclotomic factor when k is 2 modulo 6. At k=2 this is the whole polynomial.
At every admissible exponent, each prime q up to the square root of the value
excludes at most one residue class of k modulo the order of p when q does not divide p.
The remaining step asks for unbounded witnesses surviving this sieve or the original
linear prime pair. The polynomial criterion uses Selmer's reciprocal trinomial method.
-/

-- Credit: @para1lel
namespace OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1_H2_R1
open Polynomial

def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
  (Irreducible (X^k-X+1 : ℤ[X]) ↔ k = 2 ∨ k % 6 ≠ 2)

def H2 : Prop := ∀ p k : ℕ, 3 ≤ p → 2 ≤ k →
  ((p^k+1-p).Prime ↔ (k=2 ∨ k%6 ≠ 2) ∧ ∀ q : ℕ, q.Prime → q^2 ≤ p^k+1-p →
    (p : ZMod q)^(k % orderOf (p : ZMod q)) ≠ (p : ZMod q)-1)

def H3 : Prop := ∀ B : ℕ,
  (∃ t : ℕ, B ≤ t ∧ (6*t+5).Prime ∧ (12*t+13).Prime) ∨
  ∃ r e : ℕ, 1 ≤ e ∧ (B ≤ 2*r+3 ∨ B ≤ e) ∧ (2*r+3).Prime ∧
    Irreducible (X^(e+1)-X+1 : ℤ[X]) ∧ ∀ q : ℕ, q.Prime → q^2 ≤ (2*r+3)^(e+1)+1-(2*r+3) →
    ((2*r+3 : ℕ) : ZMod q)^((e+1) % orderOf ((2*r+3 : ℕ) : ZMod q)) ≠ ((2*r+3 : ℕ) : ZMod q)-1

theorem main : H1 → H2 → H3 → OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H2 := by
  intro h1 h2 h3 B
  rcases h3 B with h | ⟨r,e,he,hb,hp,hr,hs⟩
  · exact Or.inl h
  · refine Or.inr ⟨r,e,he,hb,hp,?_⟩
    have hi := (h1 (e+1) (by omega)).1 hr
    have hprime := (h2 (2*r+3) (e+1) (by omega) (by omega)).2 ⟨hi,hs⟩
    have hg : (∑ i ∈ Finset.range e, (2*r+3)^i)*(2*r+2)+1 = (2*r+3)^e := geom_sum_mul_add (2*r+2) e
    rw [pow_succ,← hg] at hprime
    convert hprime using 1
    symm; apply Nat.sub_eq_of_eq_add; ring

end OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1_H2_R1
