import OMAStatements.S_oeis_a171870
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic
open Polynomial OMA.S_oeis_a171870

def oddPart (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

lemma shift (n j : ℕ) : oddTerm n (j + 1) = oddTerm (oddTerm n 1) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [oddTerm] at ih ⊢; rw [ih]

lemma oddPart_odd {m : ℕ} (h : ¬ 2 ∣ m) : oddPart m = m := by
  simp [oddPart, Nat.factorization_eq_zero_of_not_dvd h]

lemma oddPart_half {m : ℕ} (hm : 0 < m) (h : 2 ∣ m) : oddPart (m / 2) = oddPart m := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 0 := by omega
  simp only [oddPart, Nat.mul_div_cancel_left k two_pos]
  rw [Nat.factorization_mul two_ne_zero hk, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, pow_add, pow_one,
    Nat.mul_div_mul_left _ _ two_pos]

lemma reach (t : ℕ) : ∀ m, 0 < m → (collatzStep^[t]) m = 1 → ∃ j, oddTerm (oddPart m) j = 1 := by
  induction t with
  | zero => intro m _ h; subst h; exact ⟨0, by simp [oddPart, oddTerm]⟩
  | succ t ih =>
    intro m hm h
    rw [Function.iterate_succ_apply,collatzStep] at h
    split at h
    next he => rw [←oddPart_half hm he]; exact ih _ (by omega) h
    next he =>
      obtain ⟨j,hj⟩ := ih _ (by omega) h
      exact ⟨j+1,by rw [oddPart_odd he,shift]; exact hj⟩

lemma evalNum (n j : ℕ) :
    (numerator n j).eval 3 = 2 ^ totalHalvings n j * (oddTerm n j : ℤ) := by
  induction j with
  | zero => simp [numerator, totalHalvings, oddTerm]
  | succ j ih =>
    simp only [numerator, eval_add, eval_mul, eval_X, eval_C, ih, totalHalvings,
      Finset.sum_range_succ, pow_add, oddTerm]
    have hd : 2 ^ halvings (oddTerm n j) ∣ 3 * oddTerm n j + 1 :=
      Nat.ordProj_dvd _ _
    have e : (2:ℤ)^halvings (oddTerm n j) * ↑((3*oddTerm n j+1)/2^halvings (oddTerm n j):ℕ)
        = 3*oddTerm n j+1 := by exact_mod_cast Nat.mul_div_cancel' hd
    rw [mul_assoc,e]
    ring

lemma numForm (n p : ℕ) : numerator n p = C (n : ℤ) * X ^ p +
    ∑ j ∈ Finset.range p, C (2 ^ totalHalvings n j) * X ^ (p - 1 - j) := by
  induction p with
  | zero => simp [numerator]
  | succ p ih =>
    rw [numerator, ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,←add_assoc]
    congr 2
    · rw [pow_succ];ring
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show p-i=p-1-i+1 by omega,pow_succ]
    ring

-- Starting at 3n+1 gives a positive hitting time even when n=1.
theorem OMA.solution : type_of% @OMA.S_oeis_a171870.main := by
  intro hc n _
  obtain ⟨t,h⟩ := hc (3*n+1) (by omega)
  obtain ⟨j,hj⟩ := reach t _ (by omega) h
  have hex : ∃ p, 0 < p ∧ oddTerm n p = 1 :=
    ⟨j+1,by omega,by rw [shift]; exact hj⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hkp h => Nat.find_min hex hkp ⟨hk, h⟩, ?_, ?_⟩
  · rw [trajectoryPolynomial, numForm]
  · rw [dvd_iff_isRoot, IsRoot, trajectoryPolynomial, eval_sub, evalNum, eval_C,
      (Nat.find_spec hex).2]
    simp
