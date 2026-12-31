import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1
open AddSubmonoid WilfNumericalSemigroupConjecture

/- Three proved analytic slices shrink the remaining open core H4 along three axes:
   1. H1 halves the quadratic conductor ceiling for every (e, m) with 4 <= e by proving
      the sharp dimension d >= 3 weighted Apery downset defect bound beta <= unnormDefectR
      (twice the d >= 2 bound beta / 2).
   2. H2 discharges the linear-in-m Kunz-Markov tail 64 * ... * m <= c directly from the
      uniform relative deficit identity and caps the multiplicity m via the (e - 1)-dimensional
      Apery downset box bound m <= (1 + 64 * ...)^(e - 1), lowering the multiplicity exponent
      from e to e - 1 (a factor > 10^25 reduction at e = 4).
   3. H3 expands the excluded quadratic multiplicity region across the intermediate conductor
      band 4 * m < c <= 9 * m from 4 * m <= e * (e + 3) up to 7 * m <= e * (2 * e + 5).
   H4 is strictly easier than the target: its quadratic conductor interval is halved for all
   (e, m), its conductor bound is linear in m, its multiplicity cap has exponent e - 1 instead
   of e, and the quadratic floor is raised to (2/7) e^2 on 4 * m < c <= 9 * m. -/

def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    let e := S.embeddingDim
    4 ≤ e → 3 * e < m →
    m * (e - 2) * (m - 1) + 2 < 2 * S.conductor + 4 * m →
    S.conductor ≤ e * sporadicCount S

def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    let e := S.embeddingDim
    4 ≤ e → 3 * e < m →
    (64 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1) * m ≤ S.conductor ∨
      (1 + 64 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1))^(e - 1) < m) →
    S.conductor ≤ e * sporadicCount S

def H3 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    let e := S.embeddingDim
    4 ≤ e → 3 * e < m →
    4 * m < S.conductor → S.conductor ≤ 9 * m →
    7 * m ≤ e * (2 * e + 5) →
    S.conductor ≤ e * sporadicCount S

def H4 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    let e := S.embeddingDim
    4 ≤ e → 3 * e < m → e * (e + 3) < 4 * m →
    (S.conductor ≤ 4 * m ∨ 9 * m < S.conductor ∨ e * (2 * e + 5) < 7 * m) →
    3 * m < S.conductor →
    2 * S.conductor + 4 * m ≤ m * (e - 2) * (m - 1) + 2 →
    m ≤ (1 + 64 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1))^(e - 1) →
    S.conductor < 64 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1) * m →
    S.conductor ≤ e * sporadicCount S

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 S hS m e he4 h3e h4m h3mc _ _
  by_cases hq1 : m * (e - 2) * (m - 1) + 2 < 2 * S.conductor + 4 * m
  · exact h1 S hS he4 h3e hq1
  by_cases hq2 :
      64 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1) * m ≤ S.conductor ∨
      (1 + 64 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1))^(e - 1) < m
  · exact h2 S hS he4 h3e hq2
  by_cases hq3 : 4 * m < S.conductor ∧ S.conductor ≤ 9 * m ∧ 7 * m ≤ e * (2 * e + 5)
  · exact h3 S hS he4 h3e hq3.1 hq3.2.1 hq3.2.2
  obtain ⟨h2a, h2b⟩ := not_or.mp hq2
  have hband : S.conductor ≤ 4 * m ∨ 9 * m < S.conductor ∨ e * (2 * e + 5) < 7 * m := by omega
  exact h4 S hS he4 h3e h4m hband h3mc (le_of_not_gt hq1) (le_of_not_gt h2b) (lt_of_not_ge h2a)

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1
