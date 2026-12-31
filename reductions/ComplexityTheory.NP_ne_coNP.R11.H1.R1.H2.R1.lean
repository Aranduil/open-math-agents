import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R11_H1_R1

/-
# Polynomial-to-Monomial Normalization for `ComplexityTheory.NP_ne_coNP.R11.H1.R1.H2` (`TFNP` Completeness, `deg q > 3`)

Reduces `OMA.R_ComplexityTheory_NP_ne_coNP_R11_H1_R1.H2` (no `TFNP`-complete total
polynomial-time search problem has witness-length polynomial `q` of degree `> 3`) by proving
two unconditional polynomial bounds inside `main`:
1. **Strict Positivity of `q.eval 1` (`poly_eval_one_pos`):** any `q : Polynomial ℕ` with
   `3 < q.natDegree` is nonzero and satisfies `1 ≤ q.eval 1`.
2. **Uniform Monomial Domination (`poly_le_eval_one_mul_pow_add_one`):** every `q : Polynomial ℕ`
   satisfies `∀ n : ℕ, q.eval n ≤ q.eval 1 * (n ^ q.natDegree + 1)`, eliminating arbitrary
   `Polynomial ℕ` quantification completely in favor of the explicit two-parameter monomial bound
   `C * (x.length ^ d + 1)` with `4 ≤ d` and `1 ≤ C`.

Splits the normalized monomial exponents `4 ≤ d` into:
- `H1`: `4 ≤ d ≤ 100` (with `1 ≤ C`),
- `H2`: `100 < d` (with `1 ≤ C`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R11_H1_R1_H2_R1

open ComplexityTheory

/- #### Part 1: Unconditional Monomial Domination for `Polynomial ℕ` -/

private lemma nat_poly_eval_zero_le_one (q : Polynomial ℕ) : q.eval 0 ≤ q.eval 1 := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add h₁ h₂
  | monomial k c =>
    simp only [Polynomial.eval_monomial, one_pow, mul_one]
    cases k with
    | zero => simp
    | succ k' => simp

private lemma mem_support_le_natDegree {q : Polynomial ℕ} {e : ℕ} (he : e ∈ q.support) :
    e ≤ q.natDegree := by
  have hmax : (e : WithBot ℕ) ≤ q.degree := Finset.le_max he
  unfold Polynomial.natDegree
  cases hdeg : q.degree with
  | bot =>
    rw [hdeg] at hmax
    exact False.elim (not_le_of_gt (WithBot.bot_lt_coe e) hmax)
  | coe m =>
    rw [hdeg] at hmax
    exact WithBot.coe_le_coe.mp hmax

private lemma poly_eval_ge_coeff (q : Polynomial ℕ) (k : ℕ) :
    q.coeff k ≤ q.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  by_cases hk : k ∈ q.support
  · have h := Finset.single_le_sum (f := fun e => q.coeff e * 1 ^ e)
      (fun _ _ => Nat.zero_le _) hk
    simpa only [one_pow, mul_one] using h
  · have hz : q.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hz]
    exact Nat.zero_le _

private lemma poly_eval_one_pos {q : Polynomial ℕ} (hq : q ≠ 0) : 1 ≤ q.eval 1 := by
  have hlc : 1 ≤ q.leadingCoeff := Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq)
  exact le_trans hlc (poly_eval_ge_coeff q q.natDegree)

private lemma poly_eval_le_eval_one_mul_pow (q : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    q.eval n ≤ q.eval 1 * n ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (mem_support_le_natDegree he))

private lemma poly_le_eval_one_mul_pow_add_one (q : Polynomial ℕ) (n : ℕ) :
    q.eval n ≤ q.eval 1 * (n ^ q.natDegree + 1) := by
  cases n with
  | zero =>
    have h0 := nat_poly_eval_zero_le_one q
    have h1 : q.eval 1 ≤ q.eval 1 * (0 ^ q.natDegree + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact le_trans h0 h1
  | succ m =>
    have h := poly_eval_le_eval_one_mul_pow q (m + 1) (Nat.succ_pos m)
    have h2 : q.eval 1 * (m + 1) ^ q.natDegree ≤ q.eval 1 * ((m + 1) ^ q.natDegree + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact le_trans h h2

/-- No `TFNP`-complete total polynomial-time search problem has a monomial witness bound
`C * (|x| ^ d + 1)` with `4 ≤ d ≤ 100` and `1 ≤ C`. -/
def H1 : Prop :=
  ¬ ∃ (d C : ℕ) (R : List Bool × List Bool → Bool), 4 ≤ d ∧ d ≤ 100 ∧ 1 ≤ C ∧
    (IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ C * (x.length ^ d + 1) ∧ R (x, w) = true) ∧
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ (f : List Bool → List Bool) (g : List Bool × List Bool → Bool),
        IsPolyTime f ∧ IsPolyTime g ∧ ∀ x w : List Bool, R (f x, w) = true → g (x, w) = L x)

/-- No `TFNP`-complete total polynomial-time search problem has a monomial witness bound
`C * (|x| ^ d + 1)` with `100 < d` and `1 ≤ C`. -/
def H2 : Prop :=
  ¬ ∃ (d C : ℕ) (R : List Bool × List Bool → Bool), 100 < d ∧ 1 ≤ C ∧
    (IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ C * (x.length ^ d + 1) ∧ R (x, w) = true) ∧
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ (f : List Bool → List Bool) (g : List Bool × List Bool → Bool),
        IsPolyTime f ∧ IsPolyTime g ∧ ∀ x w : List Bool, R (f x, w) = true → g (x, w) = L x)

/-- Main reduction theorem: replaces arbitrary `Polynomial ℕ` bounds (`3 < q.natDegree`) with
uniform monomial bounds `q.eval 1 * (|x| ^ q.natDegree + 1)` (`1 ≤ q.eval 1`) and splits
`4 ≤ d` at `d = 100`. -/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R11_H1_R1.H2 := by
  rintro h₁ h₂ ⟨q, R, hdeg, hRpoly, htot, hcomp⟩
  have hqne : q ≠ 0 := by
    intro h0
    subst h0
    simp at hdeg
  have hCpos : 1 ≤ q.eval 1 := poly_eval_one_pos hqne
  have htot' : ∀ x : List Bool, ∃ w : List Bool,
      w.length ≤ q.eval 1 * (x.length ^ q.natDegree + 1) ∧ R (x, w) = true := by
    intro x
    obtain ⟨w, hw, hRw⟩ := htot x
    exact ⟨w, le_trans hw (poly_le_eval_one_mul_pow_add_one q x.length), hRw⟩
  by_cases h100 : q.natDegree ≤ 100
  · exact h₁ ⟨q.natDegree, q.eval 1, R, by omega, h100, hCpos, hRpoly, htot', hcomp⟩
  · exact h₂ ⟨q.natDegree, q.eval 1, R, by omega, hCpos, hRpoly, htot', hcomp⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R11_H1_R1_H2_R1
