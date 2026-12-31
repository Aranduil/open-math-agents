import OMAReductions.R_mo_243771_R2
import Mathlib

/-!
For odd primes r with r+6 < p set a=(p-r-2)/2. The condition on
(r!!)^2 detects (a!)^2 = 4 modulo p. The two signs give prime
remainders at a or a+1. The second step treats the other moduli.
The square modulus uses the Wilson witness also used in mo-243771.R1.
-/
namespace OMA.R_mo_243771_R2_H2_R1

/-- The double factorial test at a pair of consecutive indices. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → Odd r → r+6 < p →
    (r.doubleFactorial : ZMod p)^2 = (-1 : ZMod p)^(p/2+1) * 4^(r/2) →
    let a := (p-r-2)/2
    2 ≡ a.factorial [MOD p] ∨ r ≡ (a+1).factorial [MOD p]

/-- Prime moduli outside the family detected by the test. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p →
    (∀ r : ℕ, r.Prime → Odd r → r+6 < p →
      (r.doubleFactorial : ZMod p)^2 ≠ (-1 : ZMod p)^(p/2+1) * 4^(r/2)) →
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

lemma shift_ascFactorial (p k : ℕ) :
    (p + 1).ascFactorial k ≡ k.factorial [MOD p] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.factorial_succ]
    apply Nat.ModEq.mul _ ih
    rw [show p + 1 + k = p + (k + 1) by omega]
    exact Nat.add_mod_left _ _

/-- The second conjecture for every prime, including 2. -/
theorem square_modulus (p : ℕ) (hp : p.Prime) :
    ∃ q m : ℕ, q.Prime ∧ q < p ^ 2 ∧ 2 < m ∧ m < p ^ 2 ∧
      q ≡ m.factorial [MOD p ^ 2] := by
  have hp2 := hp.two_le
  have hle : 2 * p ≤ p ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right p hp2
  refine ⟨p, p + (p - 1), hp, by omega, by omega, by omega, ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hw : 1 ≡ (p - 1).factorial * (p - 1).factorial [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [ZMod.wilsons_lemma p]
  have h := hw.trans ((shift_ascFactorial p (p - 1)).symm.mul_left (p - 1).factorial)
  have hfac : p.factorial = p * (p - 1).factorial := by
    simpa only [Nat.sub_add_cancel hp.pos] using Nat.factorial_succ (p - 1)
  rw [pow_two, ← Nat.factorial_mul_ascFactorial, hfac, mul_assoc]
  simpa only [mul_one] using h.mul_left' p



theorem main : H1 → H2 → OMA.R_mo_243771_R2.H2 := by
  intro h₁ h₂
  refine ⟨?_,fun p hp _ => square_modulus p hp⟩
  intro p hp hl
  by_cases h : ∃ r : ℕ, r.Prime ∧ Odd r ∧ r+6 < p ∧
      (r.doubleFactorial : ZMod p)^2 = (-1 : ZMod p)^(p/2+1) * 4^(r/2)
  · obtain ⟨r,hr,ho,hrp,hd⟩ := h
    have hpo := hp.eq_two_or_odd.resolve_left (by omega)
    have hro := Nat.odd_iff.mp ho
    rcases h₁ p r hp hr ho hrp hd with ha|ha
    · exact ⟨2,(p-r-2)/2,Nat.prime_two,by omega,by omega,by omega,ha⟩
    · exact ⟨r,(p-r-2)/2+1,hr,by omega,by omega,by omega,ha⟩
  · exact h₂ p hp hl (fun r hr ho hrp hd => h ⟨r,hr,ho,hrp,hd⟩)

end OMA.R_mo_243771_R2_H2_R1
