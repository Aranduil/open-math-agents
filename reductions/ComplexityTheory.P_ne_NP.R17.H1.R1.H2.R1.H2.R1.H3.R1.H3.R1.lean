import OMAReductions.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1_H3_R1

/-
# Monomial Simulation Normalization & Nonzero-Time Elimination for `ComplexityTheory.P_ne_NP.R17.H1.R1.H2.R1.H2.R1.H3.R1.H3`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1_H3_R1.H3` (no length-optimal
polynomial-time proof system for `nae3Unsat`) by proving three unconditional theorems inside
`main`:
1. **Unconditional Polynomial-to-Monomial Simulation Domination (`poly_le_pow_add_deg`):**
   every `p : Polynomial ℕ` satisfies `∀ n, p.eval n ≤ n ^ d + d` with
   `d := p.natDegree + p.eval 1 + 1 ≥ 1`, eliminating arbitrary `Polynomial ℕ` simulation bounds
   completely in favor of the one-parameter monomial family `π.length ^ d + d` (`1 ≤ d`).
2. **Unconditional Non-Empty Output Invariant (`nae3Unsat_nil_false`):** `undelimit [] = none`
   forces `nae3Unsat [] = false`, so every sound proof system `Q` for `nae3Unsat` satisfies
   `∀ π, Q π ≠ []`.
3. **Unconditional Nonzero `FinTM2` Runtime (`tm2_time_ne_zero`):** since
   `(Turing.initList tm _).l = some tm.main ≠ none = (Turing.haltList tm _).l`, no `FinTM2`
   can halt in `0` steps, forcing `c.time ≠ 0`.

Splits the remaining normalized `FinTM2` proof systems `Q` (with `c.time ≠ 0`, `∀ π, Q π ≠ []`,
and monomial simulation bounds `π.length ^ d + d`) between `c.time.natDegree ≤ 1` (`H1`) and
`2 ≤ c.time.natDegree` (`H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

open ComplexityTheory BitstringEncoding Turing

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

private lemma tm2_time_ne_zero (Q : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode Q) :
    c.time ≠ 0 := by
  intro h0
  obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun []
  have hm0 : m = 0 := by
    have h1 : m ≤ c.time.eval
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode []).length :=
      hmle
    rw [h0, Polynomial.eval_zero] at h1
    omega
  subst hm0
  simp only [Function.iterate_zero, id_eq, Option.map_some, Option.some.injEq] at hmeval
  have hl := congrArg (fun cfg : c.tm.Cfg => cfg.l) hmeval
  dsimp only [Turing.initList, Turing.haltList] at hl
  exact Option.some_ne_none _ hl

/-- No proof system `Q` for `nae3Unsat` computable in at most linear `FinTM2` time
(`c.time ≠ 0 ∧ c.time.natDegree ≤ 1`, `∀ π, Q π ≠ []`) achieves monomial length simulation
`π.length ^ d + d` (`1 ≤ d`) over all proof systems `Q'`. -/
def H1 : Prop :=
  let nae3Unsat : DecisionProblem := fun x =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => false
      | some cs =>
        let n := nBits.length
        @decide (0 < n ∧
          (∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n) ∧
          ¬ ∃ a : Fin n → Bool, ∀ c ∈ cs,
            ∀ (h1 : c.1.2 < n) (h2 : c.2.1.2 < n) (h3 : c.2.2.2 < n),
              let b1 := a ⟨c.1.2, h1⟩ == c.1.1
              let b2 := a ⟨c.2.1.2, h2⟩ == c.2.1.1
              let b3 := a ⟨c.2.2.2, h3⟩ == c.2.2.1
              ¬(b1 = b2 ∧ b2 = b3))
          (Classical.propDecidable _)
  let sys := fun Q : List Bool → List Bool =>
    IsPolyTime Q ∧ ∀ y, nae3Unsat y = true ↔ ∃ π, Q π = y
  ¬ ∃ (Q : List Bool → List Bool)
      (c : Turing.TM2ComputableInPolyTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode Q),
    c.time ≠ 0 ∧ c.time.natDegree ≤ 1 ∧ (∀ π, Q π ≠ []) ∧
    (∀ y, nae3Unsat y = true ↔ ∃ π, Q π = y) ∧
    ∀ Q', sys Q' →
      ∃ d : ℕ, 1 ≤ d ∧ ∀ π : List Bool, ∃ π' : List Bool,
        π'.length ≤ π.length ^ d + d ∧ Q π' = Q' π

/-- No proof system `Q` for `nae3Unsat` computable in super-linear polynomial `FinTM2` time
(`2 ≤ c.time.natDegree`, `∀ π, Q π ≠ []`) achieves monomial length simulation
`π.length ^ d + d` (`1 ≤ d`) over all proof systems `Q'`. -/
def H2 : Prop :=
  let nae3Unsat : DecisionProblem := fun x =>
    match undelimit x with
    | none => false
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
      | none => false
      | some cs =>
        let n := nBits.length
        @decide (0 < n ∧
          (∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n) ∧
          ¬ ∃ a : Fin n → Bool, ∀ c ∈ cs,
            ∀ (h1 : c.1.2 < n) (h2 : c.2.1.2 < n) (h3 : c.2.2.2 < n),
              let b1 := a ⟨c.1.2, h1⟩ == c.1.1
              let b2 := a ⟨c.2.1.2, h2⟩ == c.2.1.1
              let b3 := a ⟨c.2.2.2, h3⟩ == c.2.2.1
              ¬(b1 = b2 ∧ b2 = b3))
          (Classical.propDecidable _)
  let sys := fun Q : List Bool → List Bool =>
    IsPolyTime Q ∧ ∀ y, nae3Unsat y = true ↔ ∃ π, Q π = y
  ¬ ∃ (Q : List Bool → List Bool)
      (c : Turing.TM2ComputableInPolyTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode Q),
    2 ≤ c.time.natDegree ∧ (∀ π, Q π ≠ []) ∧
    (∀ y, nae3Unsat y = true ↔ ∃ π, Q π = y) ∧
    ∀ Q', sys Q' →
      ∃ d : ℕ, 1 ≤ d ∧ ∀ π : List Bool, ∃ π' : List Bool,
        π'.length ≤ π.length ^ d + d ∧ Q π' = Q' π

/-- Main reduction theorem: proves `c.time ≠ 0`, `∀ π, Q π ≠ []`, and upgrades arbitrary
`Polynomial ℕ` simulation bounds to monomial bounds `π.length ^ d + d` (`1 ≤ d`), splitting
`c.time.natDegree ≤ 1` (`H1`) from `2 ≤ c.time.natDegree` (`H2`). -/
theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  rintro h₁ h₂ ⟨Q, ⟨⟨c⟩, hQsys⟩, hopt⟩
  have hcne : c.time ≠ 0 := tm2_time_ne_zero Q c
  have hQnil : ∀ π : List Bool, Q π ≠ [] := by
    intro π hnil
    have htrue : (match undelimit ([] : List Bool) with
        | none => false
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
          | none => false
          | some cs =>
            let n := nBits.length
            @decide (0 < n ∧
              (∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n) ∧
              ¬ ∃ a : Fin n → Bool, ∀ c ∈ cs,
                ∀ (h1 : c.1.2 < n) (h2 : c.2.1.2 < n) (h3 : c.2.2.2 < n),
                  let b1 := a ⟨c.1.2, h1⟩ == c.1.1
                  let b2 := a ⟨c.2.1.2, h2⟩ == c.2.1.1
                  let b3 := a ⟨c.2.2.2, h3⟩ == c.2.2.1
                  ¬(b1 = b2 ∧ b2 = b3))
              (Classical.propDecidable _)) = true := (hQsys []).mpr ⟨π, hnil⟩
    have hfalse : undelimit ([] : List Bool) = none := rfl
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  have hopt_mono : ∀ Q', (IsPolyTime Q' ∧ ∀ y,
      (match undelimit y with
        | none => false
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)))) with
          | none => false
          | some cs =>
            let n := nBits.length
            @decide (0 < n ∧
              (∀ c ∈ cs, c.1.2 < n ∧ c.2.1.2 < n ∧ c.2.2.2 < n) ∧
              ¬ ∃ a : Fin n → Bool, ∀ c ∈ cs,
                ∀ (h1 : c.1.2 < n) (h2 : c.2.1.2 < n) (h3 : c.2.2.2 < n),
                  let b1 := a ⟨c.1.2, h1⟩ == c.1.1
                  let b2 := a ⟨c.2.1.2, h2⟩ == c.2.1.1
                  let b3 := a ⟨c.2.2.2, h3⟩ == c.2.2.1
                  ¬(b1 = b2 ∧ b2 = b3))
              (Classical.propDecidable _)) = true ↔ ∃ π, Q' π = y) →
      ∃ d : ℕ, 1 ≤ d ∧ ∀ π : List Bool, ∃ π' : List Bool,
        π'.length ≤ π.length ^ d + d ∧ Q π' = Q' π := by
    intro Q' hQ'
    obtain ⟨p, hp⟩ := hopt Q' hQ'
    obtain ⟨d, hd1, hple⟩ := poly_le_pow_add_deg p
    refine ⟨d, hd1, fun π => ?_⟩
    obtain ⟨π', hlen, heq⟩ := hp π
    exact ⟨π', le_trans hlen (hple π.length), heq⟩
  by_cases hdeg1 : c.time.natDegree ≤ 1
  · exact h₁ ⟨Q, c, hcne, hdeg1, hQnil, hQsys, hopt_mono⟩
  · exact h₂ ⟨Q, c, by omega, hQnil, hQsys, hopt_mono⟩

end OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
