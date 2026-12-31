import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1

/-
# Monomial Super-Polynomiality & `coNP`-Completeness Factoring for `ComplexityTheory.NP_ne_coNP.R1.H2.R1.H2`

Reduces `OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H2` (Krajíček–Pudlák hard polynomial-time
generator conjecture for some inhabited `coNP` language) by proving an unconditional
polynomial-to-monomial domination theorem inside `main`:
1. **Unconditional Polynomial Elimination (`poly_le_pow_add_deg`):** proves that for every
   `q : Polynomial ℕ`, setting `d := q.natDegree + q.eval 1 + 1` (`1 ≤ d`) yields
   `∀ n : ℕ, q.eval n ≤ n ^ d + d`. Consequently, beating the single-parameter monomial family
   `u.length ^ d + d` (`1 ≤ d`) unconditionally implies beating every `q : Polynomial ℕ`.
2. **Factoring via an Inhabited `coNP`-Complete Language:** splits into:
   - `H1` (classical `coNP`-completeness): existence of an inhabited `coNP`-complete language
     `L ∈ coNP` under polynomial-time many-one reductions;
   - `H2` (monomial Krajíček–Pudlák conjecture): every inhabited `coNP`-complete language `L`
     has, for every polynomial-time proof system `F`, a polynomial-time generator `E` of
     `L`-instances beating every monomial bound `u.length ^ d + d` (`1 ≤ d`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1

open ComplexityTheory

/- #### Part 1: Unconditional Polynomial-to-Monomial Domination (`q.eval n ≤ n ^ d + d`) -/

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

private lemma poly_eval_le_eval_one_mul_pow (q : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    q.eval n ≤ q.eval 1 * n ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (mem_support_le_natDegree he))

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

private lemma poly_le_pow_add_deg (q : Polynomial ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, q.eval n ≤ n ^ d + d := by
  refine ⟨q.natDegree + q.eval 1 + 1, by omega, fun n => ?_⟩
  by_cases h0 : n = 0
  · subst h0
    have h0' := nat_poly_eval_zero_le_one q
    omega
  · by_cases h1 : n = 1
    · subst h1
      simp only [one_pow]
      omega
    · have hn1 : 1 ≤ n := by omega
      have hn2 : 2 ≤ n := by omega
      have hq := poly_eval_le_eval_one_mul_pow q n hn1
      have ha : q.eval 1 ≤ 2 ^ q.eval 1 := Nat.le_of_lt Nat.lt_two_pow_self
      have hb : 2 ^ q.eval 1 ≤ n ^ q.eval 1 := Nat.pow_le_pow_left hn2 (q.eval 1)
      have hc : q.eval 1 * n ^ q.natDegree ≤ n ^ q.eval 1 * n ^ q.natDegree :=
        Nat.mul_le_mul_right _ (le_trans ha hb)
      have hd : n ^ q.eval 1 * n ^ q.natDegree = n ^ (q.eval 1 + q.natDegree) :=
        (pow_add _ _ _).symm
      have he : n ^ (q.eval 1 + q.natDegree) ≤ n ^ (q.natDegree + q.eval 1 + 1) :=
        Nat.pow_le_pow_right hn1 (by omega)
      omega

/-- Existence of an inhabited `coNP`-complete language under polynomial-time many-one reductions. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∃ a : List Bool, L a = true) ∧
    ∀ M : DecisionProblem, M ∈ coNP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, M x = L (f x)

/-- Monomial Krajíček–Pudlák hard generator conjecture for inhabited `coNP`-complete languages:
for every proof system `F`, some polynomial-time generator `E` of `L`-instances beats every
monomial length bound `u.length ^ d + d` (`1 ≤ d`). -/
def H2 : Prop :=
  ∀ L : DecisionProblem, L ∈ coNP → (∃ a : List Bool, L a = true) →
    (∀ M : DecisionProblem, M ∈ coNP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, M x = L (f x)) →
    ∀ F : List Bool → List Bool,
      IsPolyTime F → (∀ x : List Bool, L x = true ↔ ∃ v : List Bool, F v = x) →
      ∃ E : List Bool → List Bool, IsPolyTime E ∧ (∀ u : List Bool, L (E u) = true) ∧
        ∀ d : ℕ, 1 ≤ d → ∃ u : List Bool, ∀ v : List Bool, F v = E u →
          u.length ^ d + d < v.length

/-- Main reduction theorem: combines `coNP`-completeness (`H1`) with the monomial Krajíček–Pudlák
conjecture (`H2`), upgrading monomial super-polynomiality (`u.length ^ d + d`) to arbitrary
polynomials `q : Polynomial ℕ` via `poly_le_pow_add_deg`. -/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H2 := by
  rintro ⟨L, hLco, ha, hcomp⟩ h₂
  refine ⟨L, hLco, ha, fun F hFpoly hFsys => ?_⟩
  obtain ⟨E, hEpoly, hEsound, hEmono⟩ := h₂ L hLco ha hcomp F hFpoly hFsys
  refine ⟨E, hEpoly, hEsound, fun q => ?_⟩
  obtain ⟨d, hd1, hqle⟩ := poly_le_pow_add_deg q
  obtain ⟨u, hu⟩ := hEmono d hd1
  exact ⟨u, fun v hv => lt_of_le_of_lt (hqle u.length) (hu v hv)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1
