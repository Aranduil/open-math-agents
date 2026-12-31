import OMAStatements.S_mo_376777
import Mathlib

/-!
# Sun's two problems after cancelling identical prime-power blocks

Source: https://mathoverflow.net/questions/376777, Zhi-Wei Sun.
Credit: @JeremyDevs (statement), @WahajAB (same-exponent cancellation
in the ratio problem in mo-376777.R1.H2.R2). Generalize that cancellation
to any nonvanishing multiplicative weight, including the product.
The companion lemmas use Justin Dehorty's Number Rosette analysis
of geometric sums in MO 461219. The two unresolved assertions exclude
only collisions surviving both the block tests and all cancellations.
-/
namespace OMA.R_mo_376777_R2
open ArithmeticFunction

private theorem strip {A : Type} [CommMonoidWithZero A] [IsCancelMulZero A]
    (w : ℕ → A) (nz : ∀ m : ℕ, 0 < m → w m ≠ 0)
    (mul : ∀ a b : ℕ, a.Coprime b → w (a*b)=w a*w b)
    (reduced : ∀ m n : ℕ, 0 < m → m < n →
      (∀ q ∈ (m*n).primeFactors, m.factorization q ≠ n.factorization q) → w m ≠ w n)
    (s : ℕ) : ∀ m n : ℕ, m+n=s → 0 < m → 0 < n → w m=w n → m=n := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n sum hm hn eq
    by_cases ne : ∀ q ∈ (m*n).primeFactors, m.factorization q ≠ n.factorization q
    · rcases lt_trichotomy m n with lt|same|gt
      · exact (reduced m n hm lt ne eq).elim
      · exact same
      · exact (reduced n m hn gt (fun q hq => (ne q (by rwa [mul_comm] at hq)).symm) eq.symm).elim
    push Not at ne
    obtain ⟨p,pm,same⟩ := ne
    have hp := Nat.prime_of_mem_primeFactors pm
    have hpos : 0 < m.factorization p := by
      rcases hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors pm) with hd | hd
      · exact hp.factorization_pos_of_dvd hm.ne' hd
      · rw [same]; exact hp.factorization_pos_of_dvd hn.ne' hd
    have small : ordCompl[p] m + ordCompl[p] n < s := by
      have := Nat.div_lt_self hm (one_lt_pow₀ hp.one_lt hpos.ne')
      have := Nat.ordCompl_le n p
      omega
    have split (t : ℕ) (ht : 0 < t) :
        w t = w (p ^ t.factorization p) * w (ordCompl[p] t) := by
      rw [←mul _ _ ((Nat.coprime_ordCompl hp ht.ne').pow_left (t.factorization p))]
      exact congrArg w (Nat.ordProj_mul_ordCompl_eq_self t p).symm
    have scaled : w (p^m.factorization p) = w (p^n.factorization p) := by rw [same]
    rw [split m hm,split n hn,scaled] at eq
    have sameRest := ih _ small _ _ rfl (Nat.ordCompl_pos p hm.ne') (Nat.ordCompl_pos p hn.ne')
      (mul_left_cancel₀ (nz _ (pow_pos hp.pos _)) eq)
    calc
      m = p ^ m.factorization p * ordCompl[p] m := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
      _ = p ^ n.factorization p * ordCompl[p] n := by rw [sameRest,same]
      _ = n := Nat.ordProj_mul_ordCompl_eq_self n p

/-- Restrict product collisions, including an explicit cutoff for prime powers. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → Nat.totient (m^2)*sigma 1 (m^2) = Nat.totient (n^2)*sigma 1 (n^2) →
    300 < m ∧ ¬m.Prime ∧ (∀ p a : ℕ, p.Prime → 0 < a → n ≠ p^a) ∧
    3 ≤ (m*n).primeFactors.card ∧
    (∀ p a : ℕ, p.Prime → 0 < a → m=p^a →
      p%8=1 ∧ p ≠ 97 ∧ (∀ t : ℕ, p-1 ≠ 2^t) ∧
      3 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ (p-1).factorization 2 ∧
      a < 3*6^n.primeFactors.card ∧ ((n^2).totient).factorization p ≤ 1 ∧
      ∃ x : ZMod p, x ≠ 1 ∧ IsSquare (x-1) ∧
        ∃ e : ℕ, 0 < e ∧ orderOf x=2*e+1 ∧ 2*e+1∣p-1)

/-- Exclude the remaining product collisions after exact component cancellation. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → (∀ q ∈ (m*n).primeFactors, m.factorization q ≠ n.factorization q) →
    (300 < m ∧ ¬m.Prime ∧ (∀ p a : ℕ, p.Prime → 0 < a → n ≠ p^a) ∧
    3 ≤ (m*n).primeFactors.card ∧
    (∀ p a : ℕ, p.Prime → 0 < a → m=p^a →
      p%8=1 ∧ p ≠ 97 ∧ (∀ t : ℕ, p-1 ≠ 2^t) ∧
      3 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ (p-1).factorization 2 ∧
      a < 3*6^n.primeFactors.card ∧ ((n^2).totient).factorization p ≤ 1 ∧
      ∃ x : ZMod p, x ≠ 1 ∧ IsSquare (x-1) ∧
        ∃ e : ℕ, 0 < e ∧ orderOf x=2*e+1 ∧ 2*e+1∣p-1)) →
    Nat.totient (m^2)*sigma 1 (m^2) ≠ Nat.totient (n^2)*sigma 1 (n^2)

/-- Restrict ratio collisions by the reduced denominator and the input shapes. -/
def H3 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → (sigma 1 (m^2):ℚ)/(Nat.totient (m^2):ℚ) = (sigma 1 (n^2):ℚ)/(Nat.totient (n^2):ℚ) →
    8 ∣ ((sigma 1 (m^2):ℚ)/(Nat.totient (m^2):ℚ)).den ∧
    ¬ ((m=1 ∨ (∃ p a : ℕ, p.Prime ∧ 0 < a ∧ m=p^a) ∨
             ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q < p ∧ m=q*p) ∧
       (n=1 ∨ (∃ p a : ℕ, p.Prime ∧ 0 < a ∧ n=p^a) ∨
             ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q < p ∧ n=q*p)) ∧
    (∀ p a : ℕ, p.Prime → 0 < a → p^a=m →
       3 ≤ n.primeFactors.card ∧ (p%8=1 ∨ (p=2 ∧ 2 ≤ a))) ∧
    (∀ p a : ℕ, p.Prime → 0 < a → p^a=n →
       3 ≤ m.primeFactors.card ∧ (p%8=1 ∨ (p=2 ∧ 2 ≤ a)))

/-- Exclude residual ratio collisions after exact component cancellation. -/
def H4 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → (∀ q ∈ (m*n).primeFactors, m.factorization q ≠ n.factorization q) →
    (8 ∣ ((sigma 1 (m^2):ℚ)/(Nat.totient (m^2):ℚ)).den ∧
    ¬ ((m=1 ∨ (∃ p a : ℕ, p.Prime ∧ 0 < a ∧ m=p^a) ∨
             ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q < p ∧ m=q*p) ∧
       (n=1 ∨ (∃ p a : ℕ, p.Prime ∧ 0 < a ∧ n=p^a) ∨
             ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q < p ∧ n=q*p)) ∧
    (∀ p a : ℕ, p.Prime → 0 < a → p^a=m →
       3 ≤ n.primeFactors.card ∧ (p%8=1 ∨ (p=2 ∧ 2 ≤ a))) ∧
    (∀ p a : ℕ, p.Prime → 0 < a → p^a=n →
       3 ≤ m.primeFactors.card ∧ (p%8=1 ∨ (p=2 ∧ 2 ≤ a)))) →
    (sigma 1 (m^2):ℚ)/(Nat.totient (m^2):ℚ) ≠ (sigma 1 (n^2):ℚ)/(Nat.totient (n^2):ℚ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_376777.main := by
  intro product rest ratio remaining
  constructor
  · intro m n hm hn
    refine strip (fun t => (t^2).totient * sigma 1 (t^2)) ?_ ?_ ?_ _ m n rfl hm hn
    · intro t ht
      exact (Nat.mul_pos (Nat.totient_pos.mpr (pow_pos ht _))
        (sigma_pos _ _ (pow_ne_zero _ ht.ne'))).ne'
    · intro a b cp
      have c := (cp.pow_left 2).pow_right 2
      rw [mul_pow,Nat.totient_mul c,isMultiplicative_sigma.map_mul_of_coprime c]
      ring
    · intro a b ha lt ne eq
      exact rest a b ha lt ne (product a b ha lt eq) eq
  · intro m n hm hn
    refine strip (fun t => (sigma 1 (t^2) : ℚ) / (t^2).totient) ?_ ?_ ?_ _ m n rfl hm hn
    · intro t ht
      exact div_ne_zero (Nat.cast_ne_zero.mpr (sigma_pos _ _ (pow_ne_zero _ ht.ne')).ne')
        (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos ht _)).ne')
    · intro a b cp
      have c := (cp.pow_left 2).pow_right 2
      simp only [mul_pow,Nat.totient_mul c,isMultiplicative_sigma.map_mul_of_coprime c,
        Nat.cast_mul,div_mul_div_comm]
    · intro a b ha lt ne eq
      exact remaining a b ha lt ne (ratio a b ha lt eq) eq

end OMA.R_mo_376777_R2
