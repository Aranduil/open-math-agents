import OMAReductions.R_Erdos312_erdos_312_R3_H2_R1
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- Credit: reduction of higher-composite expander families (`Erdos312.erdos_312.R3.H2.R1.H2`)
-- via an unconditional Fourier/B-spline minor-arc theorem with an elementary divisor bound
-- (eliminating all dyadic blocks above `exp(70 * L / log L)`), an unconditional lower-scale
-- bound (eliminating all denominators below `(L / log L)^3`), expansion consequences
-- (`count > Λ`, `Λ`-roughness, `Λ^3 < n`, cofactor prime mass `> Λ`, divisor mass `> Λ`),
-- and a 3-way split into poly-in-log scale, intermediate squarefree, and intermediate non-squarefree.

namespace OMA.R_Erdos312_erdos_312_R3_H2_R1_H2_R1

open scoped Classical Real FourierTransform

/-- Higher-composite expander families in the poly-in-log scale
`(L / log L)^3 ≤ n < L^10`, with full expansion, roughness, cofactor, and divisor lower bounds. -/
def H1 : Prop :=
  ∃ Λ : ℝ, 1 < Λ ∧ ∀ (N : ℕ) (C : Multiset ℕ),
    let m := fun X : Multiset ℕ => (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
    let w := fun P : ℕ → Prop => ∑ d ∈ (Finset.Icc 1 N).filter P, (d : ℝ)⁻¹
    let q := fun X : Multiset ℕ =>
      w (fun d => d ∈ X) + w (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X) +
      w (fun d => ∃ n ∈ X, d ∣ n)
    let L := 1 + (harmonic N : ℝ)
    (∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N) →
    (∀ n ∈ C, ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) →
    (∀ n ∈ C, (L / Real.log L) ^ 3 ≤ (n : ℝ) ∧ (n : ℝ) < L ^ 10) →
    (∀ n ∈ C, Λ < (C.count n : ℝ) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → Λ < (p : ℝ) ∧ C.count n < p) →
    (∀ d ∈ Finset.Icc 1 N, (∃ p : ℕ, Nat.Prime p ∧ d * p ∈ C) →
      Λ < ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ d * p ∈ C),
        (C.count (d * p) : ℝ) * (p : ℝ)⁻¹) →
    (∀ d ∈ Finset.Icc 1 N, (∃ n ∈ C, d ∣ n) →
      Λ < ∑ k ∈ (Finset.Icc 1 N).filter (fun k => d * k ∈ C),
        (C.count (d * k) : ℝ) * (k : ℝ)⁻¹) →
    (∀ B ≤ C, m C * (q C - q B) ≤ 6 * L * (m C - m B)) →
    6 * Λ * L < m C →
    ∃ S ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < m S ∧ m S ≤ 1

/-- Higher-composite squarefree expander families in the intermediate scale
`L^10 ≤ n < 2 * exp(70 * L / log L)`, with full expansion and roughness bounds. -/
def H2 : Prop :=
  ∃ Λ : ℝ, 1 < Λ ∧ ∀ (N : ℕ) (C : Multiset ℕ),
    let m := fun X : Multiset ℕ => (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
    let w := fun P : ℕ → Prop => ∑ d ∈ (Finset.Icc 1 N).filter P, (d : ℝ)⁻¹
    let q := fun X : Multiset ℕ =>
      w (fun d => d ∈ X) + w (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X) +
      w (fun d => ∃ n ∈ X, d ∣ n)
    let L := 1 + (harmonic N : ℝ)
    (∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N) →
    (∀ n ∈ C, ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) →
    (∀ n ∈ C, L ^ 10 ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Real.exp (70 * L / Real.log L)) →
    (∀ n ∈ C, Squarefree n) →
    (∀ n ∈ C, Λ < (C.count n : ℝ) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → Λ < (p : ℝ) ∧ C.count n < p) →
    (∀ d ∈ Finset.Icc 1 N, (∃ p : ℕ, Nat.Prime p ∧ d * p ∈ C) →
      Λ < ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ d * p ∈ C),
        (C.count (d * p) : ℝ) * (p : ℝ)⁻¹) →
    (∀ d ∈ Finset.Icc 1 N, (∃ n ∈ C, d ∣ n) →
      Λ < ∑ k ∈ (Finset.Icc 1 N).filter (fun k => d * k ∈ C),
        (C.count (d * k) : ℝ) * (k : ℝ)⁻¹) →
    (∀ B ≤ C, m C * (q C - q B) ≤ 6 * L * (m C - m B)) →
    6 * Λ * L < m C →
    ∃ S ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < m S ∧ m S ≤ 1

/-- Higher-composite non-squarefree expander families in the intermediate scale
`L^10 ≤ n < 2 * exp(70 * L / log L)`, with full expansion and roughness bounds. -/
def H3 : Prop :=
  ∃ Λ : ℝ, 1 < Λ ∧ ∀ (N : ℕ) (C : Multiset ℕ),
    let m := fun X : Multiset ℕ => (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
    let w := fun P : ℕ → Prop => ∑ d ∈ (Finset.Icc 1 N).filter P, (d : ℝ)⁻¹
    let q := fun X : Multiset ℕ =>
      w (fun d => d ∈ X) + w (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X) +
      w (fun d => ∃ n ∈ X, d ∣ n)
    let L := 1 + (harmonic N : ℝ)
    (∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N) →
    (∀ n ∈ C, ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) →
    (∀ n ∈ C, L ^ 10 ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Real.exp (70 * L / Real.log L)) →
    (∀ n ∈ C, ¬ Squarefree n) →
    (∀ n ∈ C, Λ < (C.count n : ℝ) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → Λ < (p : ℝ) ∧ C.count n < p) →
    (∀ d ∈ Finset.Icc 1 N, (∃ p : ℕ, Nat.Prime p ∧ d * p ∈ C) →
      Λ < ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ d * p ∈ C),
        (C.count (d * p) : ℝ) * (p : ℝ)⁻¹) →
    (∀ d ∈ Finset.Icc 1 N, (∃ n ∈ C, d ∣ n) →
      Λ < ∑ k ∈ (Finset.Icc 1 N).filter (fun k => d * k ∈ C),
        (C.count (d * k) : ℝ) * (k : ℝ)⁻¹) →
    (∀ B ≤ C, m C * (q C - q B) ≤ 6 * L * (m C - m B)) →
    6 * Λ * L < m C →
    ∃ S ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < m S ∧ m S ≤ 1

section Helpers

/- Part 1: Basic mass, expansion extraction, and structural consequences -/

private noncomputable def mass (X : Multiset ℕ) : ℝ :=
  (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum

private noncomputable def budget (N : ℕ) : ℝ := 1 + (harmonic N : ℝ)

private noncomputable def weight (N : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 N).filter P, (d : ℝ)⁻¹

private noncomputable def cost (N : ℕ) (X : Multiset ℕ) : ℝ :=
  weight N (fun d => d ∈ X) + weight N (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X) +
  weight N (fun d => ∃ n ∈ X, d ∣ n)

private def semi (n : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r

private lemma mass_zero : mass 0 = 0 := by simp [mass]

private lemma mass_cons (n : ℕ) (X : Multiset ℕ) : mass (n ::ₘ X) = (n : ℝ)⁻¹ + mass X := by
  simp [mass]

private lemma mass_add (X Y : Multiset ℕ) : mass (X + Y) = mass X + mass Y := by
  simp [mass]

private lemma mass_nonneg (X : Multiset ℕ) : 0 ≤ mass X := by
  unfold mass
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp ha
  positivity

private lemma mass_mono {X Y : Multiset ℕ} (h : X ≤ Y) : mass X ≤ mass Y := by
  obtain ⟨Z, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mass_add]
  exact le_add_of_nonneg_right (mass_nonneg Z)

private lemma mass_eq_sum_count (X : Multiset ℕ) :
    mass X = ∑ n ∈ X.toFinset, (X.count n : ℝ) * (n : ℝ)⁻¹ := by
  classical
  induction X using Multiset.induction_on with
  | empty => simp [mass]
  | cons a X ih =>
    rw [mass_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ X.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
      have hc : (a ::ₘ X).count a = X.count a + 1 := by simp
      have hrest : ∑ x ∈ X.toFinset.erase a, ((a ::ₘ X).count x : ℝ) * (x : ℝ)⁻¹ =
          ∑ x ∈ X.toFinset.erase a, (X.count x : ℝ) * (x : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        simp [Multiset.count_cons_of_ne hne]
      rw [hc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hrest]
      ring
    · rw [Finset.sum_insert ha]
      have hc0 : X.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
      have hrest : ∑ x ∈ X.toFinset, ((a ::ₘ X).count x : ℝ) * (x : ℝ)⁻¹ =
          ∑ x ∈ X.toFinset, (X.count x : ℝ) * (x : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        simp [Multiset.count_cons_of_ne hne]
      have hc : (a ::ₘ X).count a = 1 := by simp [hc0]
      rw [hc, Nat.cast_one, one_mul, hrest]

private lemma harmonic_sum (N : ℕ) :
    (harmonic N : ℝ) = ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private lemma budget_ge (N : ℕ) : 1 ≤ budget N := by
  rw [budget, harmonic_sum]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma log_add_one_le_budget (N : ℕ) : Real.log ((N : ℝ) + 1) ≤ budget N := by
  have h1 : Real.log ((N : ℝ) + 1) ≤ (harmonic N : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using log_add_one_le_harmonic N
  exact h1.trans (le_add_of_nonneg_left zero_le_one)

private lemma weight_mono {N : ℕ} {P Q : ℕ → Prop} (h : ∀ d, P d → Q d) :
    weight N P ≤ weight N Q :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨h1, h d h2⟩)
    (fun _ _ _ => by positivity)

private lemma weight_bounds (N : ℕ) (P : ℕ → Prop) :
    0 ≤ weight N P ∧ weight N P ≤ budget N := by
  rw [budget, harmonic_sum]
  refine ⟨Finset.sum_nonneg fun _ _ => by positivity,
    le_trans ?_ (le_add_of_nonneg_left zero_le_one)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)

private lemma cost_bounds (N : ℕ) (X : Multiset ℕ) :
    0 ≤ cost N X ∧ cost N X ≤ 3 * budget N := by
  obtain ⟨h₁, h₁'⟩ := weight_bounds N (fun d => d ∈ X)
  obtain ⟨h₂, h₂'⟩ := weight_bounds N (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X)
  obtain ⟨h₃, h₃'⟩ := weight_bounds N (fun d => ∃ n ∈ X, d ∣ n)
  unfold cost
  constructor <;> linarith

private lemma extract (N : ℕ) (X : Multiset ℕ) (hx : 0 < mass X) :
    ∃ C ≤ X, mass X ≤ 2 * mass C ∧
      ∀ B ≤ C, mass C * (cost N C - cost N B) ≤ 6 * budget N * (mass C - mass B) := by
  let score := fun Y => 6 * budget N * mass Y - mass X * cost N Y
  let F := X.powerset.toFinset
  have memF : ∀ Y, Y ∈ F ↔ Y ≤ X := fun Y => by
    simp only [F, Multiset.mem_toFinset, Multiset.mem_powerset]
  obtain ⟨C, hc, hmax⟩ := Finset.exists_max_image F score ⟨X, (memF X).mpr le_rfl⟩
  have hcx := (memF C).mp hc
  have hl : 0 < budget N := zero_lt_one.trans_le (budget_ge N)
  refine ⟨C, hcx, ?_, ?_⟩
  · have h := hmax X ((memF X).mpr le_rfl)
    unfold score at h
    refine le_of_mul_le_mul_left ?_ (show 0 < 3 * budget N by positivity)
    calc 3 * budget N * mass X
        = 6 * budget N * mass X - mass X * (3 * budget N) := by ring
      _ ≤ 6 * budget N * mass X - mass X * cost N X :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (cost_bounds N X).2 hx.le) _
      _ ≤ 6 * budget N * mass C - mass X * cost N C := h
      _ ≤ 6 * budget N * mass C := sub_le_self _ (mul_nonneg hx.le (cost_bounds N C).1)
      _ = 3 * budget N * (2 * mass C) := by ring
  · intro B hb
    have h := hmax B ((memF B).mpr (hb.trans hcx))
    unfold score at h
    by_cases hu : 0 ≤ cost N C - cost N B
    · refine (mul_le_mul_of_nonneg_right (mass_mono hcx) hu).trans ?_
      rw [mul_sub, mul_sub]
      linarith only [h]
    · exact (mul_nonpos_of_nonneg_of_nonpos (mass_nonneg C) (lt_of_not_ge hu).le).trans
        (mul_nonneg (by positivity) (sub_nonneg.mpr (mass_mono hb)))

private lemma minFac_cube_le_of_not_semi {n : ℕ} (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n)
    (hns : ¬ semi n) : n.minFac ^ 3 ≤ n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : n.minFac ∣ n := Nat.minFac_dvd n
  obtain ⟨m, hm⟩ := hd
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 0 ∨ m = 1 := by omega
    rcases hm1 with rfl | rfl
    · omega
    · rw [mul_one] at hm; exact hnp (hm ▸ hp)
  have hm_np : ¬ Nat.Prime m := fun hmp => hns ⟨n.minFac, m, hp, hmp, hm⟩
  have hqm : m.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 0 ∨ k = 1 := by omega
    rcases hk1 with rfl | rfl
    · omega
    · rw [mul_one] at hk; exact hm_np (hk ▸ hqm)
  have hpm : n.minFac ≤ m.minFac :=
    Nat.minFac_le_of_dvd hqm.two_le (dvd_trans (Nat.minFac_dvd m) (by rw [hm]; exact dvd_mul_left m n.minFac))
  have hpk : n.minFac ≤ k := by
    have hk_min : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hd1 : k.minFac ∣ n := by
      rw [hm, hk]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.minFac_dvd k) m.minFac) n.minFac
    exact (Nat.minFac_le_of_dvd hk_min.two_le hd1).trans (Nat.minFac_le (by omega))
  calc n.minFac ^ 3 = n.minFac * (n.minFac * n.minFac) := by ring
    _ ≤ n.minFac * (m.minFac * k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hpm hpk)
    _ = n := by rw [← hk, ← hm]

private lemma mass_sub_eq {C B : Multiset ℕ} (hB : B ≤ C) :
    mass C - mass B = mass (C - B) := by
  have heq : B + (C - B) = C := add_tsub_cancel_of_le hB
  conv_lhs => rw [← heq, mass_add]
  ring

private lemma weight_diff_singleton {N d : ℕ} {P Q : ℕ → Prop}
    (hsub : ∀ x, Q x → P x) (hd : d ∈ Finset.Icc 1 N) (hP : P d) (hQ : ¬ Q d) :
    (d : ℝ)⁻¹ ≤ weight N P - weight N Q := by
  have hPQ : (Finset.Icc 1 N).filter Q ⊆ (Finset.Icc 1 N).filter P := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h1, hsub x h2⟩
  have hmem : d ∈ (Finset.Icc 1 N).filter P \ (Finset.Icc 1 N).filter Q := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_filter.mpr ⟨hd, hP⟩, fun h => hQ (Finset.mem_filter.mp h).2⟩
  have hdiff : weight N P - weight N Q =
      ∑ x ∈ (Finset.Icc 1 N).filter P \ (Finset.Icc 1 N).filter Q, (x : ℝ)⁻¹ := by
    unfold weight
    linarith [Finset.sum_sdiff (f := fun x : ℕ => (x : ℝ)⁻¹) hPQ]
  rw [hdiff]
  exact Finset.single_le_sum (f := fun x : ℕ => (x : ℝ)⁻¹) (fun _ _ => by positivity) hmem

private lemma expansion_consequences {N : ℕ} {C : Multiset ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hmem : ∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N)
    (hcnt : ∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p)
    (hexp : ∀ B ≤ C, mass C * (cost N C - cost N B) ≤ 6 * budget N * (mass C - mass B))
    (hm : 6 * Λ * budget N < mass C) :
    (∀ n ∈ C, Λ < (C.count n : ℝ) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → Λ < (p : ℝ) ∧ C.count n < p) ∧
    (∀ d ∈ Finset.Icc 1 N, (∃ p : ℕ, Nat.Prime p ∧ d * p ∈ C) →
      Λ < ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ d * p ∈ C),
        (C.count (d * p) : ℝ) * (p : ℝ)⁻¹) ∧
    (∀ d ∈ Finset.Icc 1 N, (∃ n ∈ C, d ∣ n) →
      Λ < ∑ k ∈ (Finset.Icc 1 N).filter (fun k => d * k ∈ C),
        (C.count (d * k) : ℝ) * (k : ℝ)⁻¹) := by
  have hL : 0 < budget N := zero_lt_one.trans_le (budget_ge N)
  have hkey : ∀ B ≤ C, cost N C - cost N B > 0 → Λ * (cost N C - cost N B) < mass C - mass B := by
    intro B hB hpos
    have h1 := hexp B hB
    have h2 : 6 * Λ * budget N * (cost N C - cost N B) < mass C * (cost N C - cost N B) :=
      mul_lt_mul_of_pos_right hm hpos
    have h3 : 6 * budget N * (Λ * (cost N C - cost N B)) < 6 * budget N * (mass C - mass B) := by
      linarith
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hnm := hmem n hn
    let B : Multiset ℕ := C.filter (fun x => x ≠ n)
    have hBC : B ≤ C := Multiset.filter_le _ _
    have hq1 : (n : ℝ)⁻¹ ≤ weight N (fun d => d ∈ C) - weight N (fun d => d ∈ B) :=
      weight_diff_singleton (fun _ h => Multiset.mem_of_le hBC h)
        (Finset.mem_Icc.mpr ⟨by omega, hnm.2.2⟩) hn
        (fun h => (Multiset.mem_filter.mp h).2 rfl)
    have hq2 : 0 ≤ weight N (fun d => ∃ p, Nat.Prime p ∧ d * p ∈ C) -
        weight N (fun d => ∃ p, Nat.Prime p ∧ d * p ∈ B) :=
      sub_nonneg.mpr (weight_mono fun _ ⟨p, hp, hd⟩ => ⟨p, hp, Multiset.mem_of_le hBC hd⟩)
    have hq3 : 0 ≤ weight N (fun d => ∃ x ∈ C, d ∣ x) -
        weight N (fun d => ∃ x ∈ B, d ∣ x) :=
      sub_nonneg.mpr (weight_mono fun _ ⟨x, hx, hd⟩ => ⟨x, Multiset.mem_of_le hBC hx, hd⟩)
    have hqd : (n : ℝ)⁻¹ ≤ cost N C - cost N B := by unfold cost; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hlt := hkey B hBC (lt_of_lt_of_le hn_pos hqd)
    have hsub : C - B = Multiset.replicate (C.count n) n := by
      ext x
      rw [Multiset.count_sub, Multiset.count_filter, Multiset.count_replicate]
      by_cases hx : x = n
      · subst hx; simp
      · simp [hx, show n ≠ x from Ne.symm hx]
    have hmd : mass C - mass B = (C.count n : ℝ) * (n : ℝ)⁻¹ := by
      rw [mass_sub_eq hBC, hsub]
      simp [mass]
    have hcnt_gt : Λ < (C.count n : ℝ) := by
      have h1 : Λ * (n : ℝ)⁻¹ < (C.count n : ℝ) * (n : ℝ)⁻¹ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqd hΛ.le) (hmd ▸ hlt)
      exact lt_of_mul_lt_mul_right h1 hn_pos.le
    refine ⟨hcnt_gt, fun p hp hpd => ⟨?_, hcnt n hn p hp hpd⟩⟩
    exact hcnt_gt.trans (by exact_mod_cast hcnt n hn p hp hpd)
  · intro d hd ⟨p₀, hp₀, hdp₀⟩
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    let B : Multiset ℕ := C.filter (fun x => ¬ ∃ p, Nat.Prime p ∧ x = d * p)
    have hBC : B ≤ C := Multiset.filter_le _ _
    have hq1 : 0 ≤ weight N (fun x => x ∈ C) - weight N (fun x => x ∈ B) :=
      sub_nonneg.mpr (weight_mono fun _ h => Multiset.mem_of_le hBC h)
    have hq2 : (d : ℝ)⁻¹ ≤ weight N (fun x => ∃ p, Nat.Prime p ∧ x * p ∈ C) -
        weight N (fun x => ∃ p, Nat.Prime p ∧ x * p ∈ B) :=
      weight_diff_singleton (fun _ ⟨p, hp, h⟩ => ⟨p, hp, Multiset.mem_of_le hBC h⟩) hd
        ⟨p₀, hp₀, hdp₀⟩
        (fun ⟨p, hp, h⟩ => (Multiset.mem_filter.mp h).2 ⟨p, hp, rfl⟩)
    have hq3 : 0 ≤ weight N (fun x => ∃ n ∈ C, x ∣ n) -
        weight N (fun x => ∃ n ∈ B, x ∣ n) :=
      sub_nonneg.mpr (weight_mono fun _ ⟨n, hn, h⟩ => ⟨n, Multiset.mem_of_le hBC hn, h⟩)
    have hqd : (d : ℝ)⁻¹ ≤ cost N C - cost N B := by unfold cost; linarith
    have hd_inv : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hd_pos)
    have hlt := hkey B hBC (lt_of_lt_of_le hd_inv hqd)
    have hdiff_eq : mass C - mass B =
        (d : ℝ)⁻¹ * ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ d * p ∈ C),
          (C.count (d * p) : ℝ) * (p : ℝ)⁻¹ := by
      rw [mass_sub_eq hBC, mass_eq_sum_count]
      have hsub_cnt : ∀ x, (C - B).count x =
          if ∃ p, Nat.Prime p ∧ x = d * p then C.count x else 0 := by
        intro x
        rw [Multiset.count_sub, Multiset.count_filter]
        split_ifs <;> omega
      let S_n := (C - B).toFinset
      let S_p := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ d * p ∈ C)
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n hn => n / d) ?_ ?_ ?_ ?_
      · intro n hn
        have hn_mem : n ∈ C - B := Multiset.mem_toFinset.mp hn
        have hpos_c : 0 < (C - B).count n := Multiset.count_pos.mpr hn_mem
        rw [hsub_cnt] at hpos_c
        split_ifs at hpos_c with h
        · obtain ⟨p, hp, rfl⟩ := h
          have hdp_mem : d * p ∈ C := Multiset.count_pos.mp hpos_c
          have hp_le : p ≤ N := (Nat.le_mul_of_pos_left p hd_pos).trans (hmem _ hdp_mem).2.2
          rw [Nat.mul_div_cancel_left p hd_pos]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega, hp_le⟩, hp, hdp_mem⟩
        · omega
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 : ∃ p, Nat.Prime p ∧ n₁ = d * p := by
          have hp := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hn₁)
          rw [hsub_cnt] at hp; split_ifs at hp with h <;> [exact h; omega]
        have h2 : ∃ p, Nat.Prime p ∧ n₂ = d * p := by
          have hp := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hn₂)
          rw [hsub_cnt] at hp; split_ifs at hp with h <;> [exact h; omega]
        obtain ⟨p₁, _, rfl⟩ := h1
        obtain ⟨p₂, _, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos] at heq
        rw [heq]
      · intro p hp
        obtain ⟨_, hpr, hdp⟩ := Finset.mem_filter.mp hp
        refine ⟨d * p, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ?_),
          Nat.mul_div_cancel_left p hd_pos⟩
        rw [hsub_cnt, if_pos ⟨p, hpr, rfl⟩]
        exact Multiset.count_pos.mpr hdp
      · intro n hn
        have h1 : ∃ p, Nat.Prime p ∧ n = d * p := by
          have hp := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hn)
          rw [hsub_cnt] at hp; split_ifs at hp with h <;> [exact h; omega]
        obtain ⟨p, hp, rfl⟩ := h1
        rw [Nat.mul_div_cancel_left p hd_pos, hsub_cnt, if_pos ⟨p, hp, rfl⟩, Nat.cast_mul, mul_inv_rev]
        ring
    have h1 : (d : ℝ)⁻¹ * Λ < (d : ℝ)⁻¹ *
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ d * p ∈ C),
          (C.count (d * p) : ℝ) * (p : ℝ)⁻¹ := by
      rw [← hdiff_eq, mul_comm (d : ℝ)⁻¹ Λ]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqd hΛ.le) hlt
    exact lt_of_mul_lt_mul_left h1 hd_inv.le
  · intro d hd ⟨n₀, hn₀, hdvd₀⟩
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    let B : Multiset ℕ := C.filter (fun x => ¬ d ∣ x)
    have hBC : B ≤ C := Multiset.filter_le _ _
    have hq1 : 0 ≤ weight N (fun x => x ∈ C) - weight N (fun x => x ∈ B) :=
      sub_nonneg.mpr (weight_mono fun _ h => Multiset.mem_of_le hBC h)
    have hq2 : 0 ≤ weight N (fun x => ∃ p, Nat.Prime p ∧ x * p ∈ C) -
        weight N (fun x => ∃ p, Nat.Prime p ∧ x * p ∈ B) :=
      sub_nonneg.mpr (weight_mono fun _ ⟨p, hp, h⟩ => ⟨p, hp, Multiset.mem_of_le hBC h⟩)
    have hq3 : (d : ℝ)⁻¹ ≤ weight N (fun x => ∃ n ∈ C, x ∣ n) -
        weight N (fun x => ∃ n ∈ B, x ∣ n) :=
      weight_diff_singleton (fun _ ⟨n, hn, h⟩ => ⟨n, Multiset.mem_of_le hBC hn, h⟩) hd
        ⟨n₀, hn₀, hdvd₀⟩
        (fun ⟨n, hn, h⟩ => (Multiset.mem_filter.mp hn).2 h)
    have hqd : (d : ℝ)⁻¹ ≤ cost N C - cost N B := by unfold cost; linarith
    have hd_inv : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hd_pos)
    have hlt := hkey B hBC (lt_of_lt_of_le hd_inv hqd)
    have hdiff_eq : mass C - mass B =
        (d : ℝ)⁻¹ * ∑ k ∈ (Finset.Icc 1 N).filter (fun k => d * k ∈ C),
          (C.count (d * k) : ℝ) * (k : ℝ)⁻¹ := by
      rw [mass_sub_eq hBC, mass_eq_sum_count]
      have hsub_cnt : ∀ x, (C - B).count x = if d ∣ x then C.count x else 0 := by
        intro x; rw [Multiset.count_sub, Multiset.count_filter]; split_ifs <;> omega
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
      · intro n hn
        have hpos_c : 0 < (C - B).count n := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hn)
        rw [hsub_cnt] at hpos_c
        split_ifs at hpos_c with h
        · obtain ⟨k, rfl⟩ := h
          have hdk : d * k ∈ C := Multiset.count_pos.mp hpos_c
          have hk_pos : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            have := (hmem (d * k) hdk).1
            rw [hk0, mul_zero] at this
            omega
          have hk_le : k ≤ N := (Nat.le_mul_of_pos_left k hd_pos).trans (hmem _ hdk).2.2
          rw [Nat.mul_div_cancel_left k hd_pos]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hdk⟩
        · omega
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 : d ∣ n₁ := by
          have hp := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hn₁)
          rw [hsub_cnt] at hp; split_ifs at hp with h <;> [exact h; omega]
        have h2 : d ∣ n₂ := by
          have hp := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hn₂)
          rw [hsub_cnt] at hp; split_ifs at hp with h <;> [exact h; omega]
        obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos] at heq
        rw [heq]
      · intro k hk
        obtain ⟨_, hdk⟩ := Finset.mem_filter.mp hk
        refine ⟨d * k, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ?_),
          Nat.mul_div_cancel_left k hd_pos⟩
        rw [hsub_cnt, if_pos ⟨k, rfl⟩]
        exact Multiset.count_pos.mpr hdk
      · intro n hn
        have h1 : d ∣ n := by
          have hp := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hn)
          rw [hsub_cnt] at hp; split_ifs at hp with h <;> [exact h; omega]
        obtain ⟨k, rfl⟩ := h1
        rw [Nat.mul_div_cancel_left k hd_pos, hsub_cnt, if_pos ⟨k, rfl⟩, Nat.cast_mul, mul_inv_rev]
        ring
    have h1 : (d : ℝ)⁻¹ * Λ < (d : ℝ)⁻¹ *
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k => d * k ∈ C),
          (C.count (d * k) : ℝ) * (k : ℝ)⁻¹ := by
      rw [← hdiff_eq, mul_comm (d : ℝ)⁻¹ Λ]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqd hΛ.le) hlt
    exact lt_of_mul_lt_mul_left h1 hd_inv.le

/- Part 2: Lower-scale cutoff `(L / log L)^3` -/

private lemma lower_scale_mass_le {N : ℕ} {C : Multiset ℕ}
    (hmem : ∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N)
    (hns : ∀ n ∈ C, ¬ semi n)
    (hcnt : ∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p)
    (hL_ge : Real.exp 5 ≤ budget N) :
    mass (C.filter (fun n => (n : ℝ) < (budget N / Real.log (budget N)) ^ 3)) ≤ 4 * budget N := by
  let L := budget N
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 5) hL_ge
  have hlogL_ge : 5 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 5) hL_ge
    rwa [Real.log_exp] at this
  have hlogL_pos : 0 < Real.log L := by linarith
  let M : ℝ := (L / Real.log L) ^ 3
  let K : ℕ := ⌊M⌋₊
  let Cf : Multiset ℕ := C.filter (fun n => (n : ℝ) < M)
  have hM_ge1 : 1 ≤ M := by
    have h1 : 1 ≤ L / Real.log L := by
      rw [le_div_iff₀ hlogL_pos]
      have := Real.log_le_sub_one_of_pos hL_pos
      linarith
    exact one_le_pow₀ h1
  have hstep1 : mass Cf ≤ (L / Real.log L) * (harmonic K : ℝ) := by
    rw [mass_eq_sum_count, harmonic_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity))
    · have hnCf : n ∈ Cf := Multiset.mem_toFinset.mp hn
      obtain ⟨hnC, hnlt⟩ := Multiset.mem_filter.mp hnCf
      have hnm := hmem n hnC
      have hpc : n.minFac ^ 3 ≤ n := minFac_cube_le_of_not_semi hnm.1 hnm.2.1 (hns n hnC)
      have hc_le : Cf.count n ≤ n.minFac := by
        have h1 : Cf.count n ≤ C.count n := Multiset.count_le_of_le n (Multiset.filter_le _ _)
        have h2 : C.count n < n.minFac :=
          hcnt n hnC n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
        omega
      have hc_cube : (Cf.count n : ℝ) ^ 3 ≤ M := by
        have h1 : (Cf.count n : ℝ) ^ 3 ≤ (n : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_left hc_le 3).trans hpc
        exact h1.trans hnlt.le
      have hc_real : (Cf.count n : ℝ) ≤ L / Real.log L := by
        by_contra hgt
        have hlt : L / Real.log L < (Cf.count n : ℝ) := lt_of_not_ge hgt
        have : M < (Cf.count n : ℝ) ^ 3 :=
          pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        linarith
      exact mul_le_mul_of_nonneg_right hc_real (by positivity)
    · have hnCf : n ∈ Cf := Multiset.mem_toFinset.mp hn
      obtain ⟨hnC, hnlt⟩ := Multiset.mem_filter.mp hnCf
      exact Finset.mem_Icc.mpr ⟨by have := (hmem n hnC).1; omega, Nat.le_floor hnlt.le⟩
  have hharm : (harmonic K : ℝ) ≤ 1 + 3 * Real.log L := by
    have h1 := harmonic_floor_le_one_add_log M hM_ge1
    have hlogM : Real.log M ≤ 3 * Real.log L := by
      dsimp only [M]
      rw [Real.log_pow, Nat.cast_ofNat]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
      exact div_le_self hL_pos.le (by linarith)
    linarith
  calc mass Cf ≤ (L / Real.log L) * (1 + 3 * Real.log L) :=
      hstep1.trans (mul_le_mul_of_nonneg_left hharm (by positivity))
    _ = L / Real.log L + 3 * L := by field_simp
    _ ≤ L + 3 * L := by
      linarith [div_le_self hL_pos.le (by linarith : (1 : ℝ) ≤ Real.log L)]
    _ = 4 * L := by ring

/- Part 3: Elementary divisor bound `log (d m) ≤ 5 * log B / log (log B)` -/

private lemma card_divisors_log_le {m : ℕ} {B : ℝ} (hm : 1 ≤ m) (hmB : (m : ℝ) ≤ B)
    (hlogB_pos : 0 < Real.log B) (hB : 5 ≤ Real.log (Real.log B)) :
    Real.log (m.divisors.card : ℝ) ≤ 5 * Real.log B / Real.log (Real.log B) := by
  have hm0 : m ≠ 0 := by omega
  have hlogB_ge : Real.exp 5 ≤ Real.log B := by
    have := Real.exp_le_exp.mpr hB
    rwa [Real.exp_log hlogB_pos] at this
  let u : ℝ := Real.log (Real.log B)
  have hu5 : 5 ≤ u := hB
  have hu_pos : 0 < u := by linarith
  let x : ℝ := Real.log B / u ^ 2
  have hx_ge1 : 1 ≤ x := by
    have h1 : u ^ 2 ≤ Real.log B := by
      have h2 := Real.sum_le_exp_of_nonneg hu_pos.le 5
      have h3 : Real.exp u = Real.log B := Real.exp_log hlogB_pos
      rw [h3] at h2
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      have h4 : u ^ 2 ≤ u ^ 4 / 24 := by
        have hsq5 : (25 : ℝ) ≤ u ^ 2 := by nlinarith
        nlinarith [sq_nonneg u]
      have h5 : 0 ≤ u ^ 3 / 6 := by positivity
      linarith
    exact (one_le_div (by positivity)).mpr h1
  have hprod_eq : (m.divisors.card : ℝ) = ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
    have := Nat.card_divisors hm0
    exact_mod_cast this
  rw [hprod_eq, Real.log_prod (fun p _ => by positivity)]
  let S_lo : Finset ℕ := m.primeFactors.filter (fun p => (p : ℝ) ≤ x)
  let S_hi : Finset ℕ := m.primeFactors.filter (fun p => x < (p : ℝ))
  have hsplit : ∑ p ∈ m.primeFactors, Real.log ((m.factorization p + 1 : ℕ) : ℝ) =
      ∑ p ∈ S_lo, Real.log ((m.factorization p + 1 : ℕ) : ℝ) +
      ∑ p ∈ S_hi, Real.log ((m.factorization p + 1 : ℕ) : ℝ) := by
    have := Finset.sum_filter_add_sum_filter_not m.primeFactors (fun p => (p : ℝ) ≤ x)
      (fun p => Real.log ((m.factorization p + 1 : ℕ) : ℝ))
    rw [← this]
    congr 1; congr 1; ext p; simp [S_hi, not_le]
  rw [hsplit]
  have hlo : ∑ p ∈ S_lo, Real.log ((m.factorization p + 1 : ℕ) : ℝ) ≤ 2 * Real.log B / u := by
    have hcard : (S_lo.card : ℝ) ≤ x := by
      have hsub : S_lo ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp => by
        obtain ⟨hpm, hpx⟩ := Finset.mem_filter.mp hp
        have hpp := Nat.prime_of_mem_primeFactors hpm
        exact Finset.mem_Icc.mpr ⟨by have := hpp.two_le; omega, Nat.le_floor hpx⟩
      have hc : S_lo.card ≤ ⌊x⌋₊ := by
        simpa using Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
    have hterm : ∀ p ∈ S_lo, Real.log ((m.factorization p + 1 : ℕ) : ℝ) ≤ Real.log (2 * Real.log B) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hpow : (2 : ℝ) ^ (m.factorization p) ≤ B := by
        calc (2 : ℝ) ^ (m.factorization p) ≤ (p : ℝ) ^ (m.factorization p) :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpp.two_le) _
          _ ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
          _ ≤ B := hmB
      have hval : (m.factorization p : ℝ) * Real.log 2 ≤ Real.log B := by
        have := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at this
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hv_le : (m.factorization p + 1 : ℝ) ≤ 2 * Real.log B := by
        have h1log : 6 ≤ Real.log B := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 2
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        nlinarith
      exact Real.log_le_log (by positivity) (by push_cast; exact hv_le)
    have hlog2B : Real.log (2 * Real.log B) ≤ 2 * u := by
      rw [Real.log_mul (by norm_num) hlogB_pos.ne']
      have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    calc ∑ p ∈ S_lo, Real.log ((m.factorization p + 1 : ℕ) : ℝ)
        ≤ ∑ _p ∈ S_lo, Real.log (2 * Real.log B) := Finset.sum_le_sum hterm
      _ = (S_lo.card : ℝ) * Real.log (2 * Real.log B) := by simp
      _ ≤ x * (2 * u) := mul_le_mul hcard hlog2B (Real.log_nonneg (by
          have := Real.add_one_le_exp 5; linarith)) (by positivity)
      _ = 2 * Real.log B / u := by dsimp only [x]; field_simp
  have hhi : ∑ p ∈ S_hi, Real.log ((m.factorization p + 1 : ℕ) : ℝ) ≤ 3 * Real.log B / u := by
    have hlogx : u / 3 ≤ Real.log x := by
      dsimp only [x]
      rw [Real.log_div hlogB_pos.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
      have hderiv : ∀ t : ℝ, 5 ≤ t → 2 * Real.log t ≤ (2 / 3 : ℝ) * t := by
        intro t ht
        have hf : MonotoneOn (fun y : ℝ => (2 / 3 : ℝ) * y - 2 * Real.log y) (Set.Ici 5) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 5)
          · exact (continuousOn_const.mul continuousOn_id).sub
              (continuousOn_const.mul (Real.continuousOn_log.mono fun y hy => by
                have hy5 : (5 : ℝ) ≤ y := Set.mem_Ici.mp hy; exact ne_of_gt (by linarith)))
          · exact ((differentiableOn_const _).mul differentiableOn_id).sub
              ((differentiableOn_const _).mul (Real.differentiableOn_log.mono fun y hy => by
                have hy5 : (5 : ℝ) ≤ y := le_of_lt (Set.mem_Ioi.mp (by rwa [interior_Ici] at hy))
                exact ne_of_gt (by linarith)))
          · intro y hy
            have hy5 : (5 : ℝ) ≤ y := le_of_lt (Set.mem_Ioi.mp (by rwa [interior_Ici] at hy))
            have hy0 : y ≠ 0 := by linarith
            have hd : HasDerivAt (fun z : ℝ => (2 / 3 : ℝ) * z - 2 * Real.log z)
                ((2 / 3 : ℝ) - 2 * y⁻¹) y := by
              have h1 : HasDerivAt (fun z : ℝ => (2 / 3 : ℝ) * z) (2 / 3 : ℝ) y := by
                simpa using (hasDerivAt_id y).const_mul (2 / 3 : ℝ)
              exact h1.sub ((Real.hasDerivAt_log hy0).const_mul 2)
            rw [hd.deriv]
            have : y⁻¹ ≤ 1 / 5 := by
              rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
            linarith
        have h5 : 0 ≤ (2 / 3 : ℝ) * 5 - 2 * Real.log 5 := by
          have hlog5 : Real.log 5 ≤ 5 / 3 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
            have h2 := Real.log_two_lt_d9
            have : Real.log 5 = Real.log (5 / 4) + 2 * Real.log 2 := by
              rw [show (5 : ℝ) = (5 / 4) * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                Real.log_pow]; ring
            linarith
          linarith
        have := hf (Set.mem_Ici.mpr le_rfl) ht ht
        linarith
      linarith [hderiv u hu5]
    have hlogx_pos : 0 < Real.log x := by linarith
    have hsum_e : (∑ p ∈ S_hi, (m.factorization p : ℝ)) * Real.log x ≤ Real.log B := by
      rw [Finset.sum_mul]
      calc ∑ p ∈ S_hi, (m.factorization p : ℝ) * Real.log x
          ≤ ∑ p ∈ S_hi, (m.factorization p : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (Finset.mem_filter.mp hp).2.le) (by positivity)
        _ ≤ ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun p hp _ => mul_nonneg (by positivity)
                (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le.trans' (by norm_num))))
        _ = Real.log (∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p)) := by
            rw [Real.log_prod (fun p hp => pow_ne_zero _
              (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
            simp [Real.log_pow]
        _ = Real.log (m : ℝ) := by
            congr 1
            have := Nat.prod_factorization_pow_eq_self hm0
            exact_mod_cast this
        _ ≤ Real.log B := Real.log_le_log (by exact_mod_cast hm) hmB
    have hterm : ∀ p ∈ S_hi, Real.log ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (m.factorization p : ℝ) * Real.log 2 := by
      intro p _
      have hnat : m.factorization p + 1 ≤ 2 ^ (m.factorization p) := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
      have := Real.log_le_log (by positivity) (show ((m.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m.factorization p) by exact_mod_cast hnat)
      rwa [Real.log_pow] at this
    calc ∑ p ∈ S_hi, Real.log ((m.factorization p + 1 : ℕ) : ℝ)
        ≤ ∑ p ∈ S_hi, (m.factorization p : ℝ) * Real.log 2 := Finset.sum_le_sum hterm
      _ = (∑ p ∈ S_hi, (m.factorization p : ℝ)) * Real.log 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.log B / Real.log x) * Real.log 2 :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hlogx_pos).mpr hsum_e) (Real.log_nonneg (by norm_num))
      _ ≤ (Real.log B / (u / 3)) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_left hlogB_pos.le (by positivity) hlogx)
            (by have := Real.log_two_lt_d9; linarith) (Real.log_nonneg (by norm_num)) (by positivity)
      _ = 3 * Real.log B / u := by ring
  rw [show 5 * Real.log B / Real.log (Real.log B) = 2 * Real.log B / u + 3 * Real.log B / u by
    dsimp only [u]; ring]
  linarith [hlo, hhi]

/- Part 4: Elementary calculus & B-spline Fourier inversion -/

private noncomputable def sinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

private lemma sinc_zero : sinc 0 = 1 := by simp [sinc]

private lemma continuous_sinc : Continuous sinc := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, sinc_zero, Metric.tendsto_nhds]
    intro ε hε
    have h1 : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope_zero, Real.cos_zero, Metric.tendsto_nhds] at h1
    have h2 := h1 ε hε
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with t ht
    by_cases ht0 : t = 0
    · simpa [ht0, sinc] using hε
    · simpa [ht0, sinc, smul_eq_mul, div_eq_inv_mul] using ht ht0
  · have hopen : {y : ℝ | y ≠ 0} ∈ nhds x := isOpen_ne.mem_nhds hx
    refine ((Real.continuous_sin.continuousAt.div continuous_id.continuousAt hx)).congr ?_
    filter_upwards [hopen] with y hy
    simp [sinc, hy]

private lemma abs_sinc_le_one (x : ℝ) : |sinc x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [sinc, hx]
  · rw [sinc, if_neg hx, abs_div, div_le_one (abs_pos.mpr hx)]
    exact Real.abs_sin_le_abs

private lemma abs_sinc_le_inv (x : ℝ) (hx : x ≠ 0) : |sinc x| ≤ |x|⁻¹ := by
  rw [sinc, if_neg hx, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one x)

private lemma sin_sub_le_cube {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ 3 / 6 := by
  constructor
  · have := Real.sin_le hu; linarith
  · have hmono : MonotoneOn (fun t : ℝ => t ^ 3 / 6 - (t - Real.sin t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have hd : HasDerivAt (fun z : ℝ => z ^ 3 / 6 - (z - Real.sin z)) (t ^ 2 / 2 - 1 + Real.cos t) t := by
          have h1 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (t ^ 2 / 2) t := by
            have h0 := (hasDerivAt_pow 3 t).div_const 6
            have he : ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 := by push_cast; ring
            exact he ▸ h0
          have h2 : HasDerivAt (fun z : ℝ => z - Real.sin z) (1 - Real.cos t) t :=
            (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
          have h3 := h1.sub h2
          have he : t ^ 2 / 2 - (1 - Real.cos t) = t ^ 2 / 2 - 1 + Real.cos t := by ring
          exact he ▸ h3
        rw [hd.deriv]
        have := Real.one_sub_sq_div_two_le_cos (x := t)
        linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simp at this
    linarith

private lemma sinc_ge_one_sub_sq {x : ℝ} : 1 - x ^ 2 / 6 ≤ sinc x := by
  by_cases hx : x = 0
  · simp [sinc, hx]
  · rw [sinc, if_neg hx]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hp : 0 < -x := by linarith
      have h1 := (sin_sub_le_cube hp.le).2
      rw [Real.sin_neg] at h1
      have h2 : Real.sin x / x = Real.sin (-x) / (-x) := by
        rw [Real.sin_neg]; ring
      rw [h2, le_div_iff₀ hp]
      have hcube : (-x) ^ 3 = x ^ 2 * (-x) := by ring
      rw [hcube] at h1
      rw [Real.sin_neg]
      linarith
    · have h1 := (sin_sub_le_cube hpos.le).2
      rw [le_div_iff₀ hpos]
      linarith

private lemma cos_sub_quad_abs {u : ℝ} :
    |Real.cos u - (1 - u ^ 2 / 2)| ≤ |u| ^ 3 / 6 := by
  have heven : ∀ t : ℝ, 0 ≤ t → |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 3 / 6 := by
    intro t ht
    rw [abs_le]
    constructor
    · have := Real.one_sub_sq_div_two_le_cos (x := t)
      have : 0 ≤ t ^ 3 / 6 := by positivity
      linarith
    · have hmono : MonotoneOn (fun z : ℝ => z ^ 3 / 6 - (Real.cos z - (1 - z ^ 2 / 2))) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · fun_prop
        · fun_prop
        · intro z hz
          have hz0 : 0 ≤ z := le_of_lt (Set.mem_Ioi.mp (by rwa [interior_Ici] at hz))
          have hd : HasDerivAt (fun w : ℝ => w ^ 3 / 6 - (Real.cos w - (1 - w ^ 2 / 2)))
              (z ^ 2 / 2 + Real.sin z - z) z := by
            have h1 : HasDerivAt (fun w : ℝ => w ^ 3 / 6) (z ^ 2 / 2) z := by
              have h0 := (hasDerivAt_pow 3 z).div_const 6
              have he : ((3 : ℕ) : ℝ) * z ^ (3 - 1) / 6 = z ^ 2 / 2 := by push_cast; ring
              exact he ▸ h0
            have h2 : HasDerivAt (fun w : ℝ => Real.cos w - (1 - w ^ 2 / 2)) (-Real.sin z + z) z := by
              have h3 : HasDerivAt (fun w : ℝ => 1 - w ^ 2 / 2) (-z) z := by
                have h0 := (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2)
                have he : 0 - ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 = -z := by push_cast; ring
                exact he ▸ h0
              have h4 := (Real.hasDerivAt_cos z).sub h3
              have he : -Real.sin z - -z = -Real.sin z + z := by ring
              exact he ▸ h4
            have h5 := h1.sub h2
            have he : z ^ 2 / 2 - (-Real.sin z + z) = z ^ 2 / 2 + Real.sin z - z := by ring
            exact he ▸ h5
          rw [hd.deriv]
          have := (sin_sub_le_cube hz0).2
          by_cases h1 : z ≤ 1
          · have : z ^ 3 ≤ z ^ 2 := by nlinarith
            nlinarith [sq_nonneg z]
          · have hsin : -1 ≤ Real.sin z := Real.neg_one_le_sin z
            nlinarith [sq_nonneg (z - 1)]
      have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      simp at this
      linarith
  rcases le_or_gt 0 u with hu | hu
  · simpa [abs_of_nonneg hu] using heven u hu
  · have h1 := heven (-u) (by linarith)
    rw [Real.cos_neg, show (-u) ^ 2 = u ^ 2 by ring] at h1
    simpa [abs_of_neg hu] using h1

private lemma exp_neg_sub_linear {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · have hmono : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - (Real.exp (-t) - (1 - t))) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t _
        have hd : HasDerivAt (fun z : ℝ => z ^ 2 / 2 - (Real.exp (-z) - (1 - z)))
            (t + Real.exp (-t) - 1) t := by
          have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t := by
            have h0 := (hasDerivAt_pow 2 t).div_const 2
            have he : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by push_cast; ring
            simpa only [he] using h0
          have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
            have h0 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
            have he : Real.exp (-t) * (-1) = -Real.exp (-t) := by ring
            exact he ▸ h0
          have h3 : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
            have h0 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
            have he : (0 : ℝ) - 1 = -1 := by ring
            exact he ▸ h0
          have h4 := h1.sub (h2.sub h3)
          have he : t - (-Real.exp (-t) - -1) = t + Real.exp (-t) - 1 := by ring
          exact he ▸ h4
        rw [hd.deriv]
        linarith [Real.add_one_le_exp (-t)]
    have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp at this
    linarith

private lemma two_mul_le_sin_pi {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (π * u) := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hmem1 : (π / 2 : ℝ) ∈ Set.Icc 0 π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcomb := hc.2 hmem0 hmem1 (show 0 ≤ 1 - 2 * u by linarith) (show 0 ≤ 2 * u by linarith)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_two, mul_one] at hcomb
  rwa [show 2 * u * (π / 2) = π * u by ring] at hcomb

private noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

private lemma distInt_bounds (x : ℝ) : 0 ≤ distInt x ∧ distInt x ≤ 1 / 2 :=
  ⟨abs_nonneg _, abs_sub_round x⟩

private lemma two_mul_distInt_le_abs_sin (x : ℝ) :
    2 * distInt x ≤ |Real.sin (π * x)| := by
  let k : ℤ := round x
  have hshift : |Real.sin (π * x)| = |Real.sin (π * (x - k))| := by
    have : π * x = π * (x - k) + k * π := by ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hshift, distInt]
  have hle : |x - (k : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have h0 : 0 ≤ |x - (k : ℝ)| := abs_nonneg _
  have h1 := two_mul_le_sin_pi h0 hle
  have hsin_abs : Real.sin (π * |x - (k : ℝ)|) = |Real.sin (π * (x - k))| := by
    rcases le_or_gt 0 (x - (k : ℝ)) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, abs_of_nonneg h]))]
    · rw [abs_of_neg h, show π * -(x - (k : ℝ)) = -(π * (x - (k : ℝ))) by ring, Real.sin_neg]
      have hnn : 0 ≤ Real.sin (-(π * (x - (k : ℝ)))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg h])
      rw [Real.sin_neg] at hnn
      rw [abs_of_nonpos (by linarith)]
  linarith

private lemma elem_norm_le {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ≤
      Real.exp (-8 * p * (1 - p) * distInt x ^ 2) := by
  have hsq : ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ^ 2 =
      1 - 4 * p * (1 - p) * Real.sin (π * x) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)).re =
        1 - p + p * Real.cos (2 * π * x) := by
      have hc : (Complex.exp (2 * π * x * Complex.I)).re = Real.cos (2 * π * x) := by
        simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_re (2 * π * x)
      simp [hc]
    have him : ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)).im =
        p * Real.sin (2 * π * x) := by
      have hs : (Complex.exp (2 * π * x * Complex.I)).im = Real.sin (2 * π * x) := by
        simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_im (2 * π * x)
      simp [hs]
    rw [hre, him]
    have hsc : Real.sin (2 * π * x) ^ 2 + Real.cos (2 * π * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hhalf : 1 - Real.cos (2 * π * x) = 2 * Real.sin (π * x) ^ 2 := by
      have h2 := Real.cos_two_mul' (π * x)
      rw [show (2 : ℝ) * (π * x) = 2 * π * x by ring] at h2
      have hsc2 := Real.sin_sq_add_cos_sq (π * x)
      linarith
    have hcos_eq : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by linarith
    have hsin2 : Real.sin (2 * π * x) ^ 2 = 4 * Real.sin (π * x) ^ 2 * (1 - Real.sin (π * x) ^ 2) := by
      have hsc2 := Real.sin_sq_add_cos_sq (π * x)
      nlinarith
    rw [hcos_eq, ← sq, ← sq]
    calc (1 - p + p * (1 - 2 * Real.sin (π * x) ^ 2)) ^ 2 + (p * Real.sin (2 * π * x)) ^ 2
        = (1 - 2 * p * Real.sin (π * x) ^ 2) ^ 2 + p ^ 2 * Real.sin (2 * π * x) ^ 2 := by ring
      _ = (1 - 2 * p * Real.sin (π * x) ^ 2) ^ 2 +
            p ^ 2 * (4 * Real.sin (π * x) ^ 2 * (1 - Real.sin (π * x) ^ 2)) := by rw [hsin2]
      _ = 1 - 4 * p * (1 - p) * Real.sin (π * x) ^ 2 := by ring
  have hsin_sq : 4 * distInt x ^ 2 ≤ Real.sin (π * x) ^ 2 := by
    have := two_mul_distInt_le_abs_sin x
    have h2 : (2 * distInt x) ^ 2 ≤ |Real.sin (π * x)| ^ 2 :=
      pow_le_pow_left₀ (by have := (distInt_bounds x).1; positivity) this 2
    rw [sq_abs, mul_pow] at h2
    norm_num at h2
    exact h2
  have hle_exp : ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ^ 2 ≤
      (Real.exp (-8 * p * (1 - p) * distInt x ^ 2)) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    have h1 : 1 - 4 * p * (1 - p) * Real.sin (π * x) ^ 2 ≤
        1 - 16 * p * (1 - p) * distInt x ^ 2 := by
      have : 0 ≤ 4 * p * (1 - p) := by nlinarith
      nlinarith
    have h2 : 1 - 16 * p * (1 - p) * distInt x ^ 2 ≤
        Real.exp (-(16 * p * (1 - p) * distInt x ^ 2)) := by
      linarith [Real.add_one_le_exp (-(16 * p * (1 - p) * distInt x ^ 2))]
    refine h1.trans (h2.trans_eq ?_)
    congr 1; push_cast; ring
  nlinarith [norm_nonneg ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)),
    Real.exp_pos (-8 * p * (1 - p) * distInt x ^ 2)]

private lemma elem_norm_le_one {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ≤ 1 := by
  refine (elem_norm_le hp0 hp1).trans ?_
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  nlinarith [sq_nonneg (distInt x)]

private lemma cexp_quad_err {u : ℝ} (_hu : |u| ≤ 1) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)‖ ≤
      |u| ^ 3 / 3 := by
  have hre : (Complex.exp ((u : ℂ) * Complex.I) -
      (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)).re = Real.cos u - (1 - u ^ 2 / 2) := by
    have : (Complex.exp ((u : ℂ) * Complex.I)).re = Real.cos u := Complex.exp_ofReal_mul_I_re u
    simp [this, sq]
  have him : (Complex.exp ((u : ℂ) * Complex.I) -
      (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)).im = Real.sin u - u := by
    have : (Complex.exp ((u : ℂ) * Complex.I)).im = Real.sin u := Complex.exp_ofReal_mul_I_im u
    simp [this, sq]
  have h1 : |Real.cos u - (1 - u ^ 2 / 2)| ≤ |u| ^ 3 / 6 := cos_sub_quad_abs
  have h2 : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
    rcases le_or_gt 0 u with h | h
    · obtain ⟨a, b⟩ := sin_sub_le_cube h
      rw [abs_of_nonneg h, abs_le]; constructor <;> linarith
    · obtain ⟨a, b⟩ := sin_sub_le_cube (show 0 ≤ -u by linarith)
      rw [Real.sin_neg] at a b
      rw [abs_of_neg h, abs_le]; constructor <;> linarith
  calc ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)‖
      ≤ |(Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)).re| +
        |(Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.cos u - (1 - u ^ 2 / 2)| + |Real.sin u - u| := by rw [hre, him]
    _ ≤ |u| ^ 3 / 6 + |u| ^ 3 / 6 := add_le_add h1 h2
    _ = |u| ^ 3 / 3 := by ring

private lemma elem_taylor_bound {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ 1) :
    ‖Complex.exp (-(p : ℂ) * θ * Complex.I) *
        ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      (Real.exp (-p * (1 - p) * θ ^ 2 / 2) : ℂ)‖ ≤ p * |θ| ^ 3 := by
  have hrew : Complex.exp (-(p : ℂ) * θ * Complex.I) *
        ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (1 - (p : ℂ)) * Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) +
      (p : ℂ) * Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_add, mul_left_comm (Complex.exp _) (p : ℂ), ← Complex.exp_add]
    have h1 : -(p : ℂ) * θ * Complex.I = ((-p * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    have h2 : ((-p * θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = (((1 - p) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2]; ring
  rw [hrew]
  let q1 : ℂ := 1 + (((-p * θ : ℝ) : ℂ) * Complex.I) - (((-p * θ : ℝ) : ℂ) ^ 2 / 2)
  let q2 : ℂ := 1 + ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - ((((1 - p) * θ : ℝ) : ℂ) ^ 2 / 2)
  have hmid : (1 - (p : ℂ)) * q1 + (p : ℂ) * q2 = ((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ) := by
    dsimp only [q1, q2]; push_cast; ring
  have he1 : ‖Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) - q1‖ ≤ |-p * θ| ^ 3 / 3 :=
    cexp_quad_err (by rw [abs_mul, abs_neg, abs_of_nonneg hp0]; nlinarith [abs_nonneg θ])
  have he2 : ‖Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - q2‖ ≤ |(1 - p) * θ| ^ 3 / 3 :=
    cexp_quad_err (by rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg θ])
  have hA : ‖(1 - (p : ℂ)) * (Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) - q1) +
      (p : ℂ) * (Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - q2)‖ ≤
      p * |θ| ^ 3 / 3 := by
    have hsum := norm_add_le
      ((1 - (p : ℂ)) * (Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) - q1))
      ((p : ℂ) * (Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - q2))
    rw [norm_mul, norm_mul, show ‖(1 : ℂ) - p‖ = 1 - p by
        rw [show (1 : ℂ) - p = ((1 - p : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)],
      show ‖(p : ℂ)‖ = p by rw [Complex.norm_real, Real.norm_of_nonneg hp0]] at hsum
    have ha1 : |-p * θ| ^ 3 = p ^ 3 * |θ| ^ 3 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hp0, mul_pow]
    have ha2 : |(1 - p) * θ| ^ 3 = (1 - p) ^ 3 * |θ| ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by linarith), mul_pow]
    have hbound : (1 - p) * (p ^ 3 * |θ| ^ 3 / 3) + p * ((1 - p) ^ 3 * |θ| ^ 3 / 3) ≤ p * |θ| ^ 3 / 3 := by
      have h1 : (1 - p) * p ^ 2 + (1 - p) ^ 3 ≤ 1 := by
        have h0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
        have h2 : p ^ 2 + (1 - p) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h3 : 0 ≤ p * |θ| ^ 3 / 3 := by positivity
      have heq : (1 - p) * (p ^ 3 * |θ| ^ 3 / 3) + p * ((1 - p) ^ 3 * |θ| ^ 3 / 3) =
          ((1 - p) * p ^ 2 + (1 - p) ^ 3) * (p * |θ| ^ 3 / 3) := by ring
      rw [heq]; exact mul_le_of_le_one_left h3 h1
    exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left (ha1 ▸ he1) (by linarith))
      (mul_le_mul_of_nonneg_left (ha2 ▸ he2) hp0)).trans hbound)
  have hB : ‖((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ) -
      (Real.exp (-p * (1 - p) * θ ^ 2 / 2) : ℂ)‖ ≤ p * |θ| ^ 3 / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hx : 0 ≤ p * (1 - p) * θ ^ 2 / 2 := by positivity
    obtain ⟨hb1, hb2⟩ := exp_neg_sub_linear hx
    rw [show -p * (1 - p) * θ ^ 2 / 2 = -(p * (1 - p) * θ ^ 2 / 2) by ring, abs_sub_comm, abs_of_nonneg hb1]
    have h1 : (p * (1 - p) * θ ^ 2 / 2) ^ 2 / 2 = p ^ 2 * (1 - p) ^ 2 * θ ^ 4 / 8 := by ring
    rw [h1] at hb2
    have hθ4 : θ ^ 4 ≤ |θ| ^ 3 := by
      rw [show θ ^ 4 = |θ| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      calc |θ| ^ 4 = |θ| * |θ| ^ 3 := by ring
        _ ≤ 1 * |θ| ^ 3 := mul_le_mul_of_nonneg_right hθ (pow_nonneg (abs_nonneg θ) 3)
        _ = |θ| ^ 3 := one_mul _
    have hp_sq : p ^ 2 * (1 - p) ^ 2 ≤ p := by
      have h1 : p * (1 - p) ^ 2 ≤ 1 := by
        have h2 : (1 - p) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      calc p ^ 2 * (1 - p) ^ 2 = p * (p * (1 - p) ^ 2) := by ring
        _ ≤ p * 1 := mul_le_mul_of_nonneg_left h1 hp0
        _ = p := mul_one p
    have h1 : p ^ 2 * (1 - p) ^ 2 * θ ^ 4 ≤ p * |θ| ^ 3 :=
      mul_le_mul hp_sq hθ4 (by positivity) hp0
    exact hb2.trans (by linarith [show 0 ≤ p * |θ| ^ 3 by positivity])
  have hdecomp : (1 - (p : ℂ)) * Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) +
        (p : ℂ) * Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) -
        (Real.exp (-p * (1 - p) * θ ^ 2 / 2) : ℂ) =
      ((1 - (p : ℂ)) * (Complex.exp (((-p * θ : ℝ) : ℂ) * Complex.I) - q1) +
        (p : ℂ) * (Complex.exp ((((1 - p) * θ : ℝ) : ℂ) * Complex.I) - q2)) +
      (((1 - p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ) -
        (Real.exp (-p * (1 - p) * θ ^ 2 / 2) : ℂ)) := by
    rw [← hmid]; ring
  rw [hdecomp]
  exact (norm_add_le _ _).trans (by linarith [mul_nonneg hp0 (pow_nonneg (abs_nonneg θ) 3)])

/- Iterated box-kernel `bump a k` (support `[-k*a, k*a]`, Fourier transform `sinc(2πat)^k`). -/

private noncomputable def boxPdf (a : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ a then (2 * a)⁻¹ else 0

private noncomputable def bump (a : ℝ) : ℕ → ℝ → ℝ
  | 0, x => boxPdf a x
  | k + 1, x => ∫ y in Set.Icc (-a) a, (2 * a)⁻¹ * bump a k (x - y)

private lemma boxPdf_nonneg {a : ℝ} (_ha : 0 < a) (x : ℝ) : 0 ≤ boxPdf a x := by
  unfold boxPdf; split_ifs <;> positivity

private lemma boxPdf_zero_of_gt {a x : ℝ} (h : a < |x|) : boxPdf a x = 0 := by
  unfold boxPdf; rw [if_neg (not_le.mpr h)]

private lemma boxPdf_le {a : ℝ} (_ha : 0 < a) (x : ℝ) : boxPdf a x ≤ (2 * a)⁻¹ := by
  unfold boxPdf; split_ifs <;> [exact le_rfl; positivity]

private lemma boxPdf_integrable {a : ℝ} (_ha : 0 < a) : MeasureTheory.Integrable (boxPdf a) := by
  have heq : boxPdf a = (Set.Icc (-a) a).indicator (fun _ => (2 * a)⁻¹) := by
    ext x; unfold boxPdf Set.indicator
    simp [abs_le]
  rw [heq]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

private lemma boxPdf_integral {a : ℝ} (ha : 0 < a) : ∫ x : ℝ, boxPdf a x = 1 := by
  have heq : boxPdf a = (Set.Icc (-a) a).indicator (fun _ => (2 * a)⁻¹) := by
    ext x; unfold boxPdf Set.indicator; simp [abs_le]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  field_simp; ring

private lemma bump_nonneg {a : ℝ} (ha : 0 < a) : ∀ k x, 0 ≤ bump a k x
  | 0, x => boxPdf_nonneg ha x
  | k + 1, x => MeasureTheory.setIntegral_nonneg measurableSet_Icc
      (fun y _ => mul_nonneg (by positivity) (bump_nonneg ha k (x - y)))

private lemma bump_zero_of_gt {a : ℝ} : ∀ k {x : ℝ}, ((k + 1 : ℕ) : ℝ) * a < |x| → bump a k x = 0
  | 0, _, h => boxPdf_zero_of_gt (by simpa using h)
  | k + 1, x, h => by
    unfold bump
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hy_abs : |y| ≤ a := abs_le.mpr hy
    have hgt : ((k + 1 : ℕ) : ℝ) * a < |x - y| := by
      have := abs_sub_abs_le_abs_sub x y
      push_cast at h ⊢
      linarith
    simp [bump_zero_of_gt k hgt]

private lemma bump_stronglyMeasurable {a : ℝ} :
    ∀ k, MeasureTheory.StronglyMeasurable (bump a k)
  | 0 => by
    have heq : bump a 0 = (Set.Icc (-a) a).indicator (fun _ => (2 * a)⁻¹) := by
      ext x; change boxPdf a x = _; unfold boxPdf Set.indicator; simp [abs_le]
    rw [heq]
    exact (measurable_const.indicator measurableSet_Icc).stronglyMeasurable
  | k + 1 => by
    have hbm : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ => (2 * a)⁻¹ * bump a k (p.1 - p.2)) :=
      ((bump_stronglyMeasurable k).comp_measurable (measurable_fst.sub measurable_snd)).const_mul _
    exact hbm.integral_prod_right

private lemma bump_le {a : ℝ} (ha : 0 < a) : ∀ k x, bump a k x ≤ (2 * a)⁻¹
  | 0, x => boxPdf_le ha x
  | k + 1, x => by
    unfold bump
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (2 * a)⁻¹ * (2 * a)⁻¹) (Set.Icc (-a) a) :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hint : MeasureTheory.IntegrableOn (fun y => (2 * a)⁻¹ * bump a k (x - y)) (Set.Icc (-a) a) := by
      refine hconst.mono' ?_ ?_
      · exact (((bump_stronglyMeasurable k).comp_measurable (measurable_const.sub measurable_id)).const_mul _).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (bump_nonneg ha k _))]
        exact mul_le_mul_of_nonneg_left (bump_le ha k _) (by positivity)
    calc ∫ y in Set.Icc (-a) a, (2 * a)⁻¹ * bump a k (x - y)
        ≤ ∫ _y in Set.Icc (-a) a, (2 * a)⁻¹ * (2 * a)⁻¹ :=
          MeasureTheory.setIntegral_mono_on hint hconst measurableSet_Icc
            (fun y _ => mul_le_mul_of_nonneg_left (bump_le ha k _) (by positivity))
      _ = (2 * a)⁻¹ := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          field_simp; ring

private lemma bump_integrable {a : ℝ} (ha : 0 < a) (k : ℕ) :
    MeasureTheory.Integrable (bump a k) := by
  let R : ℝ := ((k + 1 : ℕ) : ℝ) * a
  have hdom : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator (fun _ => (2 * a)⁻¹)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  refine hdom.mono' (bump_stronglyMeasurable k).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (bump_nonneg ha k x)]
  by_cases hx : |x| ≤ R
  · rw [Set.indicator_of_mem (show x ∈ Set.Icc (-R) R from abs_le.mp hx)]; exact bump_le ha k x
  · rw [Set.indicator_of_notMem (show x ∉ Set.Icc (-R) R from fun h => hx (abs_le.mpr h)),
      bump_zero_of_gt k (lt_of_not_ge hx)]

private lemma bump_continuous_of_succ {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Continuous (bump a (k + 1)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  change ContinuousAt (fun x => ∫ y in Set.Icc (-a) a, (2 * a)⁻¹ * bump a k (x - y)) x₀
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => (2 * a)⁻¹ * (2 * a)⁻¹) ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact (((bump_stronglyMeasurable k).comp_measurable (measurable_const.sub measurable_id)).const_mul _).aestronglyMeasurable
  · filter_upwards with x
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (bump_nonneg ha k _))]
    exact mul_le_mul_of_nonneg_left (bump_le ha k _) (by positivity)
  · exact MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · cases k with
    | zero =>
      -- Only two discontinuity points y = x₀ ± a have measure zero!
      have hne : ∀ᵐ y : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc (-a) a)),
          y ≠ x₀ - a ∧ y ≠ x₀ + a := by
        refine MeasureTheory.ae_restrict_of_ae ?_
        have h1 : ∀ᵐ y : ℝ, y ≠ x₀ - a := by simp [MeasureTheory.ae_iff]
        have h2 : ∀ᵐ y : ℝ, y ≠ x₀ + a := by simp [MeasureTheory.ae_iff]
        exact h1.and h2
      filter_upwards [hne] with y ⟨h1, h2⟩
      have habs_ne : |x₀ - y| ≠ a := by
        intro heq
        rcases eq_or_eq_neg_of_abs_eq heq with h | h <;> [exact h1 (by linarith); exact h2 (by linarith)]
      have hcont : ContinuousAt (fun x => boxPdf a (x - y)) x₀ := by
        rcases lt_or_gt_of_ne habs_ne with hlt | hgt
        · have hnhd : {x : ℝ | |x - y| < a} ∈ nhds x₀ :=
            (isOpen_lt (by fun_prop) continuous_const).mem_nhds hlt
          refine (continuousAt_const (y := (2 * a)⁻¹)).congr ?_
          filter_upwards [hnhd] with x hx
          simp [boxPdf, hx.le]
        · have hnhd : {x : ℝ | a < |x - y|} ∈ nhds x₀ :=
            (isOpen_lt continuous_const (by fun_prop)).mem_nhds hgt
          refine (continuousAt_const (y := 0)).congr ?_
          filter_upwards [hnhd] with x hx
          simp [boxPdf, not_le.mpr hx]
      exact (continuous_const.continuousAt.mul hcont)
    | succ k' =>
      filter_upwards with y
      exact (continuous_const.mul ((bump_continuous_of_succ ha k').comp (continuous_id.sub continuous_const))).continuousAt

private lemma fourier_boxPdf {a : ℝ} (ha : 0 < a) (t : ℝ) :
    𝓕 (fun x : ℝ => (boxPdf a x : ℂ)) t = (sinc (2 * π * a * t) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) • (boxPdf a x : ℂ)) =
      (Set.Icc (-a) a).indicator (fun x => ((2 * a)⁻¹ : ℂ) * Complex.exp (↑(-2 * π * t) * Complex.I * (x : ℂ))) := by
    ext x; unfold boxPdf Set.indicator
    by_cases hx : |x| ≤ a
    · simp only [if_pos hx, abs_le.mp hx, Set.mem_Icc, and_self, smul_eq_mul]
      push_cast; ring_nf
    · simp only [if_neg hx, show ¬ x ∈ Set.Icc (-a) a from fun h => hx (abs_le.mpr h),
        if_false, Complex.ofReal_zero, smul_zero]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_const_mul]
  by_cases ht : t = 0
  · subst ht
    simp [sinc]
    have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp [ha_c]; norm_num
  · have hc_ne : ((↑(-2 * π * t) * Complex.I : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, ht, Complex.I_ne_zero]
    have hftc := integral_exp_mul_complex (a := -a) (b := a) hc_ne
    rw [hftc]
    have h2piat : 2 * π * a * t ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ha.ne') ht
    rw [sinc, if_neg h2piat]
    have he1 : Complex.exp (↑(-2 * π * t) * Complex.I * (a : ℂ)) =
        Complex.exp (-(((2 * π * a * t : ℝ) : ℂ) * Complex.I)) := by
      congr 1; push_cast; ring
    have he2 : Complex.exp (↑(-2 * π * t) * Complex.I * ((-a : ℝ) : ℂ)) =
        Complex.exp (((2 * π * a * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [he1, he2]
    have hdiff : Complex.exp (-(((2 * π * a * t : ℝ) : ℂ) * Complex.I)) -
        Complex.exp (((2 * π * a * t : ℝ) : ℂ) * Complex.I) =
        -2 * Complex.I * ((Real.sin (2 * π * a * t) : ℝ) : ℂ) := by
      rw [show -(((2 * π * a * t : ℝ) : ℂ) * Complex.I) = (((-(2 * π * a * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hdiff]
    have hdenom : (2 : ℂ) * a * (↑(-2 * π * t) * Complex.I) =
        -2 * Complex.I * ((2 * π * a * t : ℝ) : ℂ) := by push_cast; ring
    rw [mul_div_assoc', show (2 * (a : ℂ))⁻¹ * (-2 * Complex.I * (Real.sin (2 * π * a * t) : ℂ)) =
        (-2 * Complex.I * (Real.sin (2 * π * a * t) : ℂ)) / (2 * (a : ℂ)) by ring,
      div_div, hdenom]
    push_cast
    field_simp [show (2 : ℂ) * π * a * t ≠ 0 by exact_mod_cast h2piat, Complex.I_ne_zero]

private lemma fourier_bump {a : ℝ} (ha : 0 < a) :
    ∀ k t, 𝓕 (fun x : ℝ => (bump a k x : ℂ)) t = (sinc (2 * π * a * t) : ℂ) ^ (k + 1)
  | 0, t => by change 𝓕 (fun x : ℝ => (boxPdf a x : ℂ)) t = _; simpa using fourier_boxPdf ha t
  | k + 1, t => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have heq : (fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) • (bump a (k + 1) x : ℂ)) =
        fun x => ∫ y in Set.Icc (-a) a,
          Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ) := by
      ext x; unfold bump
      have hof : (((∫ y in Set.Icc (-a) a, (2 * a)⁻¹ * bump a k (x - y)) : ℝ) : ℂ) =
          ∫ y in Set.Icc (-a) a, (((2 * a)⁻¹ * bump a k (x - y) : ℝ) : ℂ) :=
        (integral_ofReal (f := fun y => (2 * a)⁻¹ * bump a k (x - y))
          (μ := MeasureTheory.volume.restrict (Set.Icc (-a) a))).symm
      rw [smul_eq_mul, hof, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      cases k <;> (dsimp only [bump]; push_cast; ring)
    rw [heq]
    have hswap : ∫ x : ℝ, (∫ y in Set.Icc (-a) a,
          Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ)) =
        ∫ y in Set.Icc (-a) a, (∫ x : ℝ,
          Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ)) := by
      refine MeasureTheory.integral_integral_swap ?_
      have hint_b := bump_integrable ha k
      have hbm : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ => (2 * a)⁻¹ * bump a k (p.1 - p.2)) :=
        ((bump_stronglyMeasurable k).comp_measurable (measurable_fst.sub measurable_snd)).const_mul _
      have hprod_int : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => ((2 * a)⁻¹ : ℝ) * bump a k (p.1 - p.2))
          (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Icc (-a) a))) := by
        rw [MeasureTheory.integrable_prod_iff' hbm.aestronglyMeasurable]
        refine ⟨?_, ?_⟩
        · filter_upwards with y
          exact (hint_b.comp_sub_right y).const_mul _
        · have heq_n : (fun y : ℝ => ∫ x : ℝ, ‖(2 * a)⁻¹ * bump a k (x - y)‖) =
              fun _ => (2 * a)⁻¹ * ∫ x : ℝ, bump a k x := by
            ext y
            have hpt : (fun x : ℝ => ‖(2 * a)⁻¹ * bump a k (x - y)‖) =
                fun x => (2 * a)⁻¹ * bump a k (x - y) := by
              ext x; exact Real.norm_of_nonneg (mul_nonneg (by positivity) (bump_nonneg ha k _))
            rw [hpt, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self]
          rw [heq_n]
          exact MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      refine hprod_int.mono' ?_ ?_
      · have hm1 : MeasureTheory.StronglyMeasurable
            (fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * p.1 * t) * Complex.I) * ((2 * a)⁻¹ : ℂ)) :=
          (by fun_prop : Continuous fun p : ℝ × ℝ =>
            Complex.exp (↑(-2 * π * p.1 * t) * Complex.I) * ((2 * a)⁻¹ : ℂ)).stronglyMeasurable
        have hm2 : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ => (bump a k (p.1 - p.2) : ℂ)) :=
          Complex.continuous_ofReal.comp_stronglyMeasurable
            ((bump_stronglyMeasurable k).comp_measurable (measurable_fst.sub measurable_snd))
        exact (hm1.mul hm2).aestronglyMeasurable
      · filter_upwards with p
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          show ‖((2 * a : ℂ)⁻¹)‖ = (2 * a)⁻¹ by
            rw [show (2 * a : ℂ)⁻¹ = (((2 * a)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)],
          Complex.norm_real, Real.norm_of_nonneg (bump_nonneg ha k _)]
    rw [hswap]
    have hinner : ∀ y : ℝ, (∫ x : ℝ,
          Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ)) =
        Complex.exp (↑(-2 * π * y * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) *
          𝓕 (fun x : ℝ => (bump a k x : ℂ)) t := by
      intro y
      have hshift := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
        (fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) * ((2 * a)⁻¹ : ℂ) * (bump a k (x - y) : ℂ)) y
      rw [← hshift, Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [add_sub_cancel_right, smul_eq_mul,
        show (↑(-2 * π * (x + y) * t) * Complex.I : ℂ) =
          (↑(-2 * π * y * t) * Complex.I : ℂ) + (↑(-2 * π * x * t) * Complex.I : ℂ) by push_cast; ring,
        Complex.exp_add]
      ring
    simp_rw [hinner, MeasureTheory.integral_mul_const, fourier_bump ha k t]
    have hbox : (∫ y in Set.Icc (-a) a, Complex.exp (↑(-2 * π * y * t) * Complex.I)) * ((2 * a)⁻¹ : ℂ) =
        𝓕 (fun x : ℝ => (boxPdf a x : ℂ)) t := by
      rw [← MeasureTheory.integral_mul_const, Real.fourier_real_eq_integral_exp_smul]
      have heq' : (fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) • (boxPdf a x : ℂ)) =
          (Set.Icc (-a) a).indicator (fun y => Complex.exp (↑(-2 * π * y * t) * Complex.I) * ((2 * a)⁻¹ : ℂ)) := by
        ext x; unfold boxPdf Set.indicator
        by_cases hx : |x| ≤ a
        · simp [if_pos hx, abs_le.mp hx, smul_eq_mul]
        · simp [if_neg hx, show ¬ x ∈ Set.Icc (-a) a from fun h => hx (abs_le.mpr h)]
      rw [heq', MeasureTheory.integral_indicator measurableSet_Icc]
    rw [hbox, fourier_boxPdf ha t]; ring

private lemma sinc_pow_integrable {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) :
    MeasureTheory.Integrable (fun t : ℝ => (sinc (2 * π * a * t) : ℂ) ^ k) := by
  let c : ℝ := 2 * π * a
  have hc : 0 < c := by positivity
  let bound : ℝ → ℝ := fun t => if |c * t| ≤ 1 then 1 else |c * t|⁻¹ ^ 2
  have hb_int : MeasureTheory.Integrable bound := by
    have h1 : MeasureTheory.Integrable ((Set.Icc (-c⁻¹) c⁻¹).indicator (fun _ => (1 : ℝ))) :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    have h2 : MeasureTheory.Integrable ((Set.Ioi c⁻¹).indicator (fun t : ℝ => (c * t)⁻¹ ^ 2)) := by
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
      have := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := c⁻¹) (by norm_num) (by positivity)
      have hsc : MeasureTheory.IntegrableOn (fun t : ℝ => c⁻¹ ^ 2 * t ^ (-2 : ℝ)) (Set.Ioi c⁻¹) :=
        this.const_mul (c⁻¹ ^ 2)
      refine hsc.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have ht0 : 0 < t := lt_trans (by positivity) ht
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
      ring
    have h3 : MeasureTheory.Integrable ((Set.Iio (-c⁻¹)).indicator (fun t : ℝ => (c * t)⁻¹ ^ 2)) := by
      have hcomp := h2.comp_neg
      refine hcomp.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      by_cases ht : t < -c⁻¹
      · rw [if_pos (by linarith), if_pos ht]; ring
      · rw [if_neg (by linarith), if_neg ht]
    refine ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [bound]
    by_cases ht : |c * t| ≤ 1
    · rw [if_pos ht]
      have hle : |t| ≤ c⁻¹ := by
        rw [abs_mul, abs_of_pos hc, mul_comm] at ht
        rw [← one_div, le_div_iff₀ hc]
        exact ht
      have hmem : t ∈ Set.Icc (-c⁻¹) c⁻¹ := abs_le.mp hle
      have hno1 : t ∉ Set.Ioi c⁻¹ := by simp; linarith [hmem.2]
      have hno2 : t ∉ Set.Iio (-c⁻¹) := by simp; linarith [hmem.1]
      simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hno1, Set.indicator_of_notMem hno2]
    · rw [if_neg ht]
      have hgt : c⁻¹ < |t| := by
        rw [abs_mul, abs_of_pos hc, not_le] at ht
        rw [show c⁻¹ = 1 / c by ring, div_lt_iff₀ hc]
        linarith
      have hno0 : t ∉ Set.Icc (-c⁻¹) c⁻¹ := fun h => by linarith [abs_le.mpr h]
      rcases lt_or_gt_of_ne (show t ≠ 0 by intro h; simp [h] at hgt; linarith [inv_pos.mpr hc]) with hn | hp
      · have hmem : t ∈ Set.Iio (-c⁻¹) := by rw [abs_of_neg hn] at hgt; simp; linarith
        have hno1 : t ∉ Set.Ioi c⁻¹ := by simp; linarith [inv_pos.mpr hc]
        simp [Set.indicator_of_notMem hno0, Set.indicator_of_notMem hno1, Set.indicator_of_mem hmem,
          abs_of_pos hc, abs_of_neg hn]
      · have hmem : t ∈ Set.Ioi c⁻¹ := by rw [abs_of_pos hp] at hgt; exact hgt
        have hno2 : t ∉ Set.Iio (-c⁻¹) := by simp; linarith [inv_pos.mpr hc]
        simp [Set.indicator_of_notMem hno0, Set.indicator_of_mem hmem, Set.indicator_of_notMem hno2,
          abs_of_pos hc, abs_of_pos hp]
  refine hb_int.mono'
    ((Complex.continuous_ofReal.comp (continuous_sinc.comp (continuous_const.mul continuous_id))).pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  dsimp only [bound]
  by_cases ht : |c * t| ≤ 1
  · rw [if_pos ht]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
  · rw [if_neg ht]
    have hne : c * t ≠ 0 := fun h => ht (by simp [h])
    have hinv_le1 : |c * t|⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (abs_pos.mpr hne)]; linarith
    calc |sinc (c * t)| ^ k ≤ |c * t|⁻¹ ^ k :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_inv _ hne) k
      _ ≤ |c * t|⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hinv_le1 hk

private lemma bump_eq_integral_sinc {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    bump a (2 * s - 1) u =
      ∫ t : ℝ, Real.cos (2 * π * t * u) * sinc (2 * π * a * t) ^ (2 * s) := by
  have hk_eq : 2 * s - 1 + 1 = 2 * s := by omega
  have hcont : Continuous (fun x : ℝ => (bump a (2 * s - 1) x : ℂ)) := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * s - 1 = k + 1 := ⟨2 * s - 2, by omega⟩
    rw [hk]
    exact Complex.continuous_ofReal.comp (bump_continuous_of_succ ha k)
  have hint : MeasureTheory.Integrable (fun x : ℝ => (bump a (2 * s - 1) x : ℂ)) :=
    (bump_integrable ha (2 * s - 1)).ofReal
  have hf_eq : 𝓕 (fun x : ℝ => (bump a (2 * s - 1) x : ℂ)) =
      fun t : ℝ => (sinc (2 * π * a * t) : ℂ) ^ (2 * s) := by
    ext t; rw [fourier_bump ha (2 * s - 1) t, hk_eq]
  have hf_int : MeasureTheory.Integrable (𝓕 (fun x : ℝ => (bump a (2 * s - 1) x : ℂ))) := by
    rw [hf_eq]; exact sinc_pow_integrable ha (by omega)
  have hinv := congrFun (hcont.fourierInv_fourier_eq hint hf_int) u
  rw [hf_eq, Real.fourierInv_eq'] at hinv
  have hre := congrArg Complex.re hinv
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  have hint_v : MeasureTheory.Integrable (fun t : ℝ =>
      Complex.exp (↑(2 * π * inner ℝ t u) * Complex.I) • (sinc (2 * π * a * t) : ℂ) ^ (2 * s)) := by
    refine (sinc_pow_integrable ha (by omega : 2 ≤ 2 * s)).norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact ((by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (↑(2 * π * inner ℝ t u) * Complex.I)).mul
        ((Complex.continuous_ofReal.comp (continuous_sinc.comp (continuous_const.mul continuous_id))).pow (2 * s))).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre_int := Complex.reCLM.integral_comp_comm hint_v
  change Complex.reCLM (∫ v : ℝ, Complex.exp (↑(2 * π * inner ℝ v u) * Complex.I) •
      (sinc (2 * π * a * v) : ℂ) ^ (2 * s)) = _
  rw [← hre_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Complex.reCLM_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, ← Complex.ofReal_pow]
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [show 2 * π * (u * t) = 2 * π * t * u by ring]

private lemma sinc_pow_tail_le {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) :
    let T := 4 / (2 * π * a)
    ∫ t in {t : ℝ | T < |t|}, sinc (2 * π * a * t) ^ (2 * s) ≤
      (1 / (π * a)) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
  let c : ℝ := 2 * π * a
  have hc : 0 < c := by positivity
  let T : ℝ := 4 / c
  have hT_pos : 0 < T := by positivity
  have hpos_int : ∫ t in Set.Ioi T, (c * t)⁻¹ ^ (2 * s) =
      (1 / c) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
    have h1 := integral_Ioi_rpow_of_lt (a := -((2 * s : ℕ) : ℝ)) (c := T)
      (by have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          push_cast; linarith) hT_pos
    have heq_f : ∀ t ∈ Set.Ioi T, (c * t)⁻¹ ^ (2 * s) = c⁻¹ ^ (2 * s) * t ^ (-((2 * s : ℕ) : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := hT_pos.trans ht
      rw [show (c * t)⁻¹ ^ (2 * s) = c⁻¹ ^ (2 * s) * (t ^ (2 * s))⁻¹ by
          rw [mul_inv_rev, mul_pow, mul_comm, show t⁻¹ ^ (2 * s) = (t ^ (2 * s))⁻¹ from inv_pow t (2 * s)],
        Real.rpow_neg ht0.le, Real.rpow_natCast]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_f,
      MeasureTheory.integral_const_mul, h1]
    have hsub : -((2 * s : ℕ) : ℝ) + 1 = -((2 * s - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * s)]; ring
    rw [hsub, Real.rpow_neg hT_pos.le, Real.rpow_natCast]
    have hT_pow : (T ^ (2 * s - 1))⁻¹ = c ^ (2 * s - 1) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
      dsimp only [T]; rw [div_pow, inv_div, div_eq_mul_inv]
    rw [hT_pow]
    have hc_pow : c⁻¹ ^ (2 * s) * c ^ (2 * s - 1) = c⁻¹ := by
      have : 2 * s = 2 * s - 1 + 1 := by omega
      nth_rw 1 [this]
      rw [pow_succ, inv_pow, mul_assoc, mul_comm c⁻¹ _, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
    calc c⁻¹ ^ (2 * s) * (-(c ^ (2 * s - 1) * ((4 : ℝ) ^ (2 * s - 1))⁻¹) / -((2 * s - 1 : ℕ) : ℝ))
        = (c⁻¹ ^ (2 * s) * c ^ (2 * s - 1)) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
          ring
      _ = (1 / c) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
          rw [hc_pow, one_div]
  have hsinc_int : MeasureTheory.Integrable (fun t : ℝ => sinc (c * t) ^ (2 * s)) := by
    have := (sinc_pow_integrable ha (by omega : 2 ≤ 2 * s)).re
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have hset_eq : {t : ℝ | T < |t|} = Set.Ioi T ∪ Set.Iio (-T) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith); exact Or.inl h; exact Or.inr (by linarith)]
  have hdisj : Disjoint (Set.Ioi T) (Set.Iio (-T)) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp at h1 h2; linarith
  have hsplit : ∫ t in {t : ℝ | T < |t|}, sinc (c * t) ^ (2 * s) =
      (∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s)) + (∫ t in Set.Iio (-T), sinc (c * t) ^ (2 * s)) := by
    rw [hset_eq]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Iio hsinc_int.integrableOn hsinc_int.integrableOn
  have hsym : ∫ t in Set.Iio (-T), sinc (c * t) ^ (2 * s) =
      ∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s) := by
    have hcomp := MeasureTheory.integral_neg_eq_self
      (μ := MeasureTheory.volume) (fun t => (Set.Ioi T).indicator (fun t => sinc (c * t) ^ (2 * s)) t)
    have h1 : (fun t : ℝ => (Set.Ioi T).indicator (fun t => sinc (c * t) ^ (2 * s)) (-t)) =
        (Set.Iio (-T)).indicator (fun t => sinc (c * t) ^ (2 * s)) := by
      ext t; simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      by_cases ht : t < -T
      · rw [if_pos (by linarith), if_pos ht]
        have : sinc (c * -t) = sinc (c * t) := by
          by_cases hz : c * t = 0
          · simp [hz]
          · simp [sinc, hz, Real.sin_neg]
        rw [this]
      · rw [if_neg (by linarith), if_neg ht]
    rw [h1, MeasureTheory.integral_indicator measurableSet_Iio,
      MeasureTheory.integral_indicator measurableSet_Ioi] at hcomp
    exact hcomp
  have hle_pos : ∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s) ≤
      (1 / c) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
    rw [← hpos_int]
    refine MeasureTheory.setIntegral_mono_on hsinc_int.integrableOn ?_ measurableSet_Ioi fun t ht => ?_
    · have h1 := integrableOn_Ioi_rpow_of_lt (a := -((2 * s : ℕ) : ℝ)) (c := T)
        (by
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          push_cast; linarith) hT_pos
      have hsc : MeasureTheory.IntegrableOn (fun t : ℝ => c⁻¹ ^ (2 * s) * t ^ (-((2 * s : ℕ) : ℝ))) (Set.Ioi T) :=
        h1.const_mul (c⁻¹ ^ (2 * s))
      refine hsc.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have ht0 : 0 < t := hT_pos.trans ht
      rw [show (c * t)⁻¹ ^ (2 * s) = c⁻¹ ^ (2 * s) * (t ^ (2 * s))⁻¹ by
          rw [mul_inv_rev, mul_pow, mul_comm, show t⁻¹ ^ (2 * s) = (t ^ (2 * s))⁻¹ from inv_pow t (2 * s)],
        Real.rpow_neg ht0.le, Real.rpow_natCast]
    · have ht0 : 0 < t := hT_pos.trans ht
      have hct : 0 < c * t := mul_pos hc ht0
      have := abs_sinc_le_inv (c * t) hct.ne'
      rw [abs_of_pos hct] at this
      calc sinc (c * t) ^ (2 * s) = |sinc (c * t)| ^ (2 * s) := by
            rw [show 2 * s = 2 * s from rfl, pow_mul, pow_mul, sq_abs]
        _ ≤ (c * t)⁻¹ ^ (2 * s) := pow_le_pow_left₀ (abs_nonneg _) this (2 * s)
  dsimp only
  rw [hsplit, hsym]
  have hinv_le : ((2 * s - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by exact_mod_cast (by omega : 0 < 2 * s - 1))]
    exact_mod_cast (by omega : 1 ≤ 2 * s - 1)
  have h2c : 2 * (1 / c) = 1 / (π * a) := by dsimp only [c]; ring
  calc (∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s)) + (∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s))
      = 2 * ∫ t in Set.Ioi T, sinc (c * t) ^ (2 * s) := (two_mul _).symm
    _ ≤ 2 * ((1 / c) * ((2 * s - 1 : ℕ) : ℝ)⁻¹ * ((4 : ℝ) ^ (2 * s - 1))⁻¹) := by linarith only [hle_pos]
    _ ≤ 2 * ((1 / c) * 1 * ((4 : ℝ) ^ (2 * s - 1))⁻¹) := by
        gcongr
    _ = (1 / (π * a)) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by rw [← h2c]; ring

/- Part 5: Bernoulli subset-sum characteristic function & Fourier minor-arc theorem -/

private noncomputable def bernSum (p : ℝ) (f : ℝ → ℝ) : List ℕ → ℝ
  | [] => f 0
  | n :: l => (1 - p) * bernSum p f l + p * bernSum p (fun u => f (u + (n : ℝ)⁻¹)) l

private lemma bernSum_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (l : List ℕ) (f : ℝ → ℝ), (∀ u, 0 ≤ f u) → 0 ≤ bernSum p f l
  | [], f, hf => hf 0
  | n :: l, f, hf =>
    add_nonneg (mul_nonneg (by linarith) (bernSum_nonneg hp0 hp1 l f hf))
      (mul_nonneg hp0 (bernSum_nonneg hp0 hp1 l (fun u => f (u + (n : ℝ)⁻¹)) (fun u => hf _)))

private lemma bernSum_exists_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (l : List ℕ) (f : ℝ → ℝ), 0 < bernSum p f l →
      ∃ S : Multiset ℕ, S ≤ (l : Multiset ℕ) ∧ 0 < f (mass S)
  | [], f, hpos => ⟨0, le_rfl, by simpa [mass, bernSum] using hpos⟩
  | n :: l, f, hpos => by
    unfold bernSum at hpos
    by_cases h1 : 0 < bernSum p f l
    · obtain ⟨S, hSl, hSf⟩ := bernSum_exists_pos hp0 hp1 l f h1
      exact ⟨S, hSl.trans (Multiset.le_cons_self _ _), hSf⟩
    · have h2 : 0 < bernSum p (fun u => f (u + (n : ℝ)⁻¹)) l := by
        by_contra hle; push Not at h1 hle
        nlinarith
      obtain ⟨S, hSl, hSf⟩ := bernSum_exists_pos hp0 hp1 l (fun u => f (u + (n : ℝ)⁻¹)) h2
      refine ⟨n ::ₘ S, Multiset.cons_le_cons n hSl, ?_⟩
      rwa [mass_cons, add_comm]

private lemma bernSum_cos_integral (p : ℝ) (c : ℝ) (g : ℝ → ℝ) (hg : MeasureTheory.Integrable g) :
    ∀ (l : List ℕ) (shift : ℝ),
      bernSum p (fun u => ∫ t : ℝ, Real.cos (2 * π * t * (u + shift - c)) * g t) l =
      ∫ t : ℝ, (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) *
        ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re * g t := by
  intro l
  induction l with
  | nil =>
    intro shift
    simp only [bernSum, zero_add, List.map_nil, List.prod_nil, mul_one,
      Complex.exp_ofReal_mul_I_re]
  | cons n l ih =>
    intro shift
    unfold bernSum
    rw [ih shift]
    have ih2 := ih (shift + (n : ℝ)⁻¹)
    have hcongr : bernSum p (fun u => ∫ t : ℝ, Real.cos (2 * π * t * (u + (n : ℝ)⁻¹ + shift - c)) * g t) l =
        bernSum p (fun u => ∫ t : ℝ, Real.cos (2 * π * t * (u + (shift + (n : ℝ)⁻¹) - c)) * g t) l := by
      congr 1; ext u; congr 1; ext t; congr 2; ring
    rw [hcongr, ih2]
    let P_l : ℝ → ℂ := fun t =>
      (l.map fun k : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).prod
    have hPl_cont : Continuous P_l := by
      have haux : ∀ l' : List ℕ, Continuous fun t : ℝ =>
          (l'.map fun k : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).prod := by
        intro l'
        induction l' with
        | nil => simpa using continuous_const
        | cons k l'' ihl =>
          simp only [List.map_cons, List.prod_cons]
          exact (by fun_prop : Continuous fun t : ℝ =>
            (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).mul ihl
      exact haux l
    have hPl_bdd : ∀ (l' : List ℕ) (t : ℝ),
        ‖(l'.map fun k : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).prod‖ ≤
          (1 + |p| * 2) ^ l'.length := by
      intro l' t
      induction l' with
      | nil => simp
      | cons k l'' ihl' =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
        refine mul_le_mul ?_ ihl' (norm_nonneg _) (by positivity)
        calc ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)‖
            ≤ ‖(1 - (p : ℂ))‖ + ‖(p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)‖ := norm_add_le _ _
          _ ≤ (1 + |p|) + |p| * 1 := by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
              have : ‖(1 : ℂ) - p‖ ≤ 1 + |p| := by
                calc ‖(1 : ℂ) - p‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ)‖ := norm_sub_le _ _
                  _ = 1 + |p| := by simp [Complex.norm_real]
              linarith
          _ = 1 + |p| * 2 := by ring
    have hint1 : MeasureTheory.Integrable (fun t : ℝ =>
        (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t).re * g t) := by
      refine (hg.norm.const_mul ((1 + |p| * 2) ^ l.length)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact (Complex.continuous_re.comp ((by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I)).mul hPl_cont)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖(Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t).re‖
            ≤ ‖Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t‖ := Complex.abs_re_le_norm _
          _ = ‖P_l t‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          _ ≤ (1 + |p| * 2) ^ l.length := hPl_bdd l t
    have hint2 : MeasureTheory.Integrable (fun t : ℝ =>
        (Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t).re * g t) := by
      refine (hg.norm.const_mul ((1 + |p| * 2) ^ l.length)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact (Complex.continuous_re.comp ((by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I)).mul hPl_cont)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖(Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t).re‖
            ≤ ‖Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t‖ := Complex.abs_re_le_norm _
          _ = ‖P_l t‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          _ ≤ (1 + |p| * 2) ^ l.length := hPl_bdd l t
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint1.const_mul _) (hint2.const_mul _)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hfact : Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) *
        ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)) * P_l t =
        (1 - (p : ℂ)) * (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t) +
        (p : ℂ) * (Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t) := by
      have he : Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) *
          Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) =
          Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (p : ℂ) * P_l t * he
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    have hrew_pl : (List.map (fun n : ℕ => 1 - (p : ℂ) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)) l).prod = P_l t := rfl
    rw [hrew_pl, hfact, Complex.add_re]
    have hre1 : ((1 - (p : ℂ)) * (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t)).re =
        (1 - p) * (Complex.exp (↑(2 * π * t * (shift - c)) * Complex.I) * P_l t).re := by
      rw [show (1 : ℂ) - p = ((1 - p : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre2 : ((p : ℂ) * (Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t)).re =
        p * (Complex.exp (↑(2 * π * t * (shift + (n : ℝ)⁻¹ - c)) * Complex.I) * P_l t).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre1, hre2]; ring

private lemma minor_arc_sum_ge {N : ℕ} {X : Multiset ℕ} {M T t : ℝ}
    (_hN_log : Real.exp 5 ≤ Real.log ((N : ℝ) + 1))
    (hM_lo : Real.exp (70 * Real.log ((N : ℝ) + 1) / Real.log (Real.log ((N : ℝ) + 1))) ≤ M)
    (hlogN_ge : 148 ≤ Real.log ((N : ℝ) + 1))
    (hllN_ge : 5 ≤ Real.log (Real.log ((N : ℝ) + 1)))
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hM_ge_logN : 10000 * Real.log ((N : ℝ) + 1) ≤ M)
    (hT_le_sq : 2 * T ≤ ((N : ℝ) + 1) ^ 2)
    (hM4_le_T : M / 4 ≤ T)
    (hX_rng : ∀ n ∈ X, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M)
    (hX_cnt : ∀ n ∈ X, (X.count n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3))
    (hX_mass : 2 ≤ mass X)
    (ht_lo : M / 4 < |t|) (ht_hi : |t| ≤ T) :
    4 * mass X * Real.log ((N : ℝ) + 1) ≤
      (X.toList.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum := by
  let logN : ℝ := Real.log ((N : ℝ) + 1)
  let l : List ℕ := X.toList
  have hl_coe : (l : Multiset ℕ) = X := Multiset.coe_toList X
  have hlogN_pos : 0 < logN := by linarith only [hlogN_ge]
  have hllN_pos : 0 < Real.log logN := by linarith only [hllN_ge]
  have hM_pos : 0 < M := by linarith only [hM_ge_big]
  have hT_pos : 0 < T := by linarith only [hM_pos, hM4_le_T]
  by_contra hlt
  push Not at hlt
  let bad : Multiset ℕ := X.filter fun n => distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹
  let good : Multiset ℕ := X.filter fun n => ¬ distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹
  have hsum_split : mass bad + mass good = mass X := by
    rw [← mass_add]; unfold bad good; rw [Multiset.filter_add_not]
  have hgood_le : mass good ≤ mass X / 2 := by
    have h1 : ∀ l' : List ℕ,
        8 * logN * mass (Multiset.ofList (l'.filter fun n : ℕ => ¬ distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹)) ≤
          (l'.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum := by
      intro l'
      induction l' with
      | nil => simp [mass]
      | cons n l'' ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h : ¬ distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹
        · rw [if_pos (decide_eq_true h)]
          have hge : 8 * logN * (n : ℝ)⁻¹ ≤ distInt (t * (n : ℝ)⁻¹) ^ 2 := le_of_not_gt h
          have hmc : mass (Multiset.ofList (n :: l''.filter fun k : ℕ =>
              decide (¬ distInt (t * (k : ℝ)⁻¹) ^ 2 < 8 * logN * (k : ℝ)⁻¹))) =
              (n : ℝ)⁻¹ + mass (Multiset.ofList (l''.filter fun k : ℕ =>
                decide (¬ distInt (t * (k : ℝ)⁻¹) ^ 2 < 8 * logN * (k : ℝ)⁻¹))) := by
            change mass (n ::ₘ Multiset.ofList _) = _; exact mass_cons n _
          rw [hmc]; linarith only [ih, hge]
        · rw [if_neg (by simpa using h)]
          linarith only [ih, sq_nonneg (distInt (t * (n : ℝ)⁻¹))]
    have h2 := h1 l
    have hfilt : Multiset.ofList (l.filter fun n : ℕ => ¬ distInt (t * (n : ℝ)⁻¹) ^ 2 < 8 * logN * (n : ℝ)⁻¹) = good := by
      change Multiset.ofList (l.filter _) = X.filter _
      rw [← Multiset.filter_coe, hl_coe]
    rw [hfilt] at h2
    nlinarith only [h2, hlt, hlogN_pos]
  have hbad_ge1 : 1 ≤ mass bad := by linarith only [hgood_le, hsum_split, hX_mass]
  let t₀ : ℤ := round |t|
  let R : ℕ := ⌊3 * Real.sqrt (2 * M * logN) + 1⌋₊
  have hR_le : (R : ℝ) ≤ 3 * Real.sqrt (2 * M * logN) + 1 := Nat.floor_le (by positivity)
  have hR_lt_M8 : (R : ℝ) + 1 < M / 4 := by
    have hsq : (3 * Real.sqrt (2 * M * logN)) ^ 2 < (M / 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hM_ge_logN, hM_ge_big, hlogN_pos]
    have h1 : 3 * Real.sqrt (2 * M * logN) < M / 8 := by
      nlinarith only [hsq, Real.sqrt_nonneg (2 * M * logN), hM_pos]
    linarith only [hR_le, h1, hM_ge_big]
  have hval_bounds : ∀ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      1 ≤ (t₀ - r).toNat ∧ (t₀ - r).toNat ≤ ⌊2 * T⌋₊ := by
    intro r hr
    have hr_b := Finset.mem_Icc.mp hr
    have hr_r : -(R : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (R : ℝ) :=
      ⟨by exact_mod_cast hr_b.1, by exact_mod_cast hr_b.2⟩
    have ht0_ge : |t| - 1 / 2 ≤ (t₀ : ℝ) := by
      linarith only [(abs_le.mp (abs_sub_round |t|)).2]
    have ht0_le : (t₀ : ℝ) ≤ |t| + 1 / 2 := by
      linarith only [(abs_le.mp (abs_sub_round |t|)).1]
    have hgt0_r : (0 : ℝ) < (t₀ - r : ℝ) := by
      linarith only [ht0_ge, hr_r.2, ht_lo, hR_lt_M8]
    have hgt0_z : (0 : ℤ) < t₀ - r := by exact_mod_cast hgt0_r
    have hval_le : (t₀ - r : ℝ) ≤ 2 * T := by
      linarith only [ht0_le, hr_r.1, ht_hi, hR_lt_M8, hM4_le_T]
    have htoNat : ((t₀ - r).toNat : ℝ) = (t₀ - r : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hgt0_z.le
    exact ⟨by omega, Nat.le_floor (htoNat ▸ hval_le)⟩
  have hbad_dvd : ∀ n ∈ bad, ∃ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      1 ≤ (t₀ - r).toNat ∧ (t₀ - r).toNat ≤ ⌊2 * T⌋₊ ∧ n ∣ (t₀ - r).toNat := by
    intro n hn
    obtain ⟨hnX, hdist_sq⟩ := Multiset.mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := hX_rng n hnX
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hn1
    have hdist_eq : distInt (|t| * (n : ℝ)⁻¹) = distInt (t * (n : ℝ)⁻¹) := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul]
        unfold distInt
        rw [abs_sub_round_eq_min, abs_sub_round_eq_min]
        by_cases hz : Int.fract (t * (n : ℝ)⁻¹) = 0
        · rw [Int.fract_neg_eq_zero.mpr hz, hz]
        · rw [Int.fract_neg hz, min_comm]; congr 1; ring
    have hdist_lt : distInt (|t| * (n : ℝ)⁻¹) ≤ 3 * Real.sqrt (logN * (n : ℝ)⁻¹) := by
      rw [hdist_eq]
      have h1 : distInt (t * (n : ℝ)⁻¹) ^ 2 ≤ (3 * Real.sqrt (logN * (n : ℝ)⁻¹)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith only [hdist_sq, mul_nonneg hlogN_pos.le (inv_nonneg.mpr hn_pos.le)]
      nlinarith only [h1, (distInt_bounds (t * (n : ℝ)⁻¹)).1, Real.sqrt_nonneg (logN * (n : ℝ)⁻¹)]
    let k : ℤ := round (|t| * (n : ℝ)⁻¹)
    let r : ℤ := t₀ - k * (n : ℤ)
    have hr_abs : |(r : ℝ)| ≤ (R : ℝ) := by
      have h1 : |(|t| - (k : ℝ) * (n : ℝ))| = (n : ℝ) * distInt (|t| * (n : ℝ)⁻¹) := by
        rw [distInt, ← abs_of_pos hn_pos, ← abs_mul]
        congr 1
        rw [abs_of_pos hn_pos]
        change |t| - (k : ℝ) * (n : ℝ) = (n : ℝ) * (|t| * (n : ℝ)⁻¹ - (k : ℝ))
        field_simp [hn_pos.ne']
      have h2 : |(|t| - (k : ℝ) * (n : ℝ))| ≤ 3 * Real.sqrt (2 * M * logN) := by
        rw [h1]
        calc (n : ℝ) * distInt (|t| * (n : ℝ)⁻¹)
            ≤ (n : ℝ) * (3 * Real.sqrt (logN * (n : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hdist_lt hn_pos.le
          _ = 3 * (Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (logN * (n : ℝ)⁻¹)) := by
              rw [Real.sqrt_sq hn_pos.le]; ring
          _ = 3 * Real.sqrt ((n : ℝ) ^ 2 * (logN * (n : ℝ)⁻¹)) := by
              rw [← Real.sqrt_mul (by positivity)]
          _ = 3 * Real.sqrt ((n : ℝ) * logN) := by
              congr 2; field_simp [hn_pos.ne']
          _ ≤ 3 * Real.sqrt (2 * M * logN) :=
              mul_le_mul_of_nonneg_left
                (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn2.le hlogN_pos.le)) (by norm_num)
      have h3 : |((t₀ : ℝ) - |t|)| ≤ 1 / 2 := by
        rw [abs_sub_comm]; exact abs_sub_round |t|
      have h4 : |(r : ℝ)| ≤ 3 * Real.sqrt (2 * M * logN) + 1 / 2 := by
        have heq : (r : ℝ) = ((t₀ : ℝ) - |t|) + (|t| - (k : ℝ) * (n : ℝ)) := by
          dsimp only [r]; push_cast; ring
        rw [heq]; exact (abs_add_le _ _).trans (by linarith only [h2, h3])
      have hnat_eq : (r.natAbs : ℝ) = |(r : ℝ)| := by
        have hz : ((r.natAbs : ℕ) : ℤ) = |r| := Int.natCast_natAbs r
        rw [← Int.cast_abs (R := ℝ), ← hz, Int.cast_natCast]
      have hr_nat : r.natAbs ≤ R := Nat.le_floor (by linarith only [hnat_eq, h4])
      rw [← hnat_eq]; exact_mod_cast hr_nat
    have hr_mem : r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      rw [Finset.mem_Icc]
      have hr := abs_le.mp hr_abs
      exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
    obtain ⟨hb1, hb2⟩ := hval_bounds r hr_mem
    refine ⟨r, hr_mem, hb1, hb2, ?_⟩
    have hdvd_z : (n : ℤ) ∣ (t₀ - r) := ⟨k, by dsimp only [r]; ring⟩
    have hnn : 0 ≤ t₀ - r := by omega
    have : (n : ℤ) ∣ ((t₀ - r).toNat : ℤ) := by rwa [Int.toNat_of_nonneg hnn]
    exact_mod_cast this
  let B : ℝ := ((N : ℝ) + 1) ^ 2
  have hlogB_eq : Real.log B = 2 * logN := by
    dsimp only [B, logN]; rw [Real.log_pow, Nat.cast_ofNat]
  have hllB_ge : 5 ≤ Real.log (Real.log B) := by
    rw [hlogB_eq, Real.log_mul (by norm_num) hlogN_pos.ne']
    linarith only [hllN_ge, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  let D_max : ℝ := Real.exp (10 * logN / Real.log logN)
  have hdiv_le : ∀ m : ℕ, 1 ≤ m → m ≤ ⌊2 * T⌋₊ → (m.divisors.card : ℝ) ≤ D_max := by
    intro m hm1 hm2
    have hmB : (m : ℝ) ≤ B := (Nat.cast_le.mpr hm2).trans ((Nat.floor_le (by positivity)).trans hT_le_sq)
    have h1 := card_divisors_log_le hm1 hmB (by rw [hlogB_eq]; linarith only [hlogN_pos]) hllB_ge
    have h2 : 5 * Real.log B / Real.log (Real.log B) ≤ 10 * logN / Real.log logN := by
      rw [hlogB_eq]
      have hll_le : Real.log logN ≤ Real.log (2 * logN) :=
        Real.log_le_log hlogN_pos (by linarith only [hlogN_pos])
      calc 5 * (2 * logN) / Real.log (2 * logN) = 10 * logN / Real.log (2 * logN) := by ring
        _ ≤ 10 * logN / Real.log logN := div_le_div_of_nonneg_left (by positivity) hllN_pos hll_le
    have h3 := Real.exp_le_exp.mpr (h1.trans h2)
    rwa [Real.exp_log (by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)] at h3
  have hbad_le : mass bad ≤
      ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) * D_max * ((2 * M) ^ ((1 : ℝ) / 3) * M⁻¹) := by
    rw [mass_eq_sum_count]
    let U : Finset ℕ := (Finset.Icc (-(R : ℤ)) (R : ℤ)).biUnion fun r => (t₀ - r).toNat.divisors
    have hsub : bad.toFinset ⊆ U := fun n hn => by
      obtain ⟨r, hr, hpos, _, hdvd⟩ := hbad_dvd n (Multiset.mem_toFinset.mp hn)
      exact Finset.mem_biUnion.mpr ⟨r, hr, Nat.mem_divisors.mpr ⟨hdvd, by omega⟩⟩
    have hterm : ∀ n ∈ bad.toFinset, (bad.count n : ℝ) * (n : ℝ)⁻¹ ≤ (2 * M) ^ ((1 : ℝ) / 3) * M⁻¹ := by
      intro n hn
      have hnX : n ∈ X := Multiset.mem_of_le (Multiset.filter_le _ _) (Multiset.mem_toFinset.mp hn)
      obtain ⟨hn1, hn2⟩ := hX_rng n hnX
      have hcnt_le : (bad.count n : ℝ) ≤ (2 * M) ^ ((1 : ℝ) / 3) := by
        have h1 : (bad.count n : ℝ) ≤ (X.count n : ℝ) := by
          exact_mod_cast Multiset.count_le_of_le n (Multiset.filter_le _ _)
        exact h1.trans ((hX_cnt n hnX).trans (Real.rpow_le_rpow (by positivity) hn2.le (by norm_num)))
      exact mul_le_mul hcnt_le (inv_anti₀ hM_pos hn1) (by positivity) (by positivity)
    calc ∑ n ∈ bad.toFinset, (bad.count n : ℝ) * (n : ℝ)⁻¹
        ≤ ∑ _n ∈ bad.toFinset, (2 * M) ^ ((1 : ℝ) / 3) * M⁻¹ := Finset.sum_le_sum hterm
      _ = (bad.toFinset.card : ℝ) * ((2 * M) ^ ((1 : ℝ) / 3) * M⁻¹) := by simp
      _ ≤ (U.card : ℝ) * ((2 * M) ^ ((1 : ℝ) / 3) * M⁻¹) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ ≤ ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) * D_max * ((2 * M) ^ ((1 : ℝ) / 3) * M⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (U.card : ℝ)
              ≤ ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ((t₀ - r).toNat.divisors.card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ _r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), D_max :=
                Finset.sum_le_sum fun r hr => by
                  obtain ⟨hb1, hb2⟩ := hval_bounds r hr
                  exact hdiv_le _ hb1 hb2
            _ = ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) * D_max := by simp
  have hcard_R : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) ≤ 10 * Real.sqrt (M * logN) := by
    have hc : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
      rw [Int.card_Icc]; omega
    rw [hc]; push_cast
    have hsq : (2 * (3 * Real.sqrt (2 * M * logN) + 1) + 1) ≤ 10 * Real.sqrt (M * logN) := by
      have hsqrt2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hsmul : Real.sqrt (2 * M * logN) = Real.sqrt 2 * Real.sqrt (M * logN) := by
        rw [show 2 * M * logN = 2 * (M * logN) by ring, Real.sqrt_mul (by norm_num)]
      have hbig : 3 ≤ Real.sqrt (M * logN) := by
        have h9 : (9 : ℝ) ≤ M * logN := by nlinarith only [hM_ge_big, hlogN_ge]
        nlinarith only [h9, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ M * logN), Real.sqrt_nonneg (M * logN)]
      nlinarith only [hsqrt2, hsmul, hbig]
    linarith only [hsq, hR_le]
  have hbad_lt1 : mass bad < 1 := by
    have h2_cube : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hprod : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) * D_max *
          ((2 * M) ^ ((1 : ℝ) / 3) * M⁻¹) ≤
        Real.exp (Real.log 20 + (1 / 2 : ℝ) * Real.log logN +
          10 * logN / Real.log logN - (1 / 6 : ℝ) * Real.log M) := by
      have h1 : (2 * M) ^ ((1 : ℝ) / 3) * M⁻¹ ≤ 2 * M ^ (-(2 / 3 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hM_pos.le, mul_assoc]
        have hpow : M ^ ((1 : ℝ) / 3) * M⁻¹ = M ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hM_pos]; norm_num
        rw [hpow]
        exact mul_le_mul_of_nonneg_right h2_cube (Real.rpow_nonneg hM_pos.le _)
      have h2 : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) * D_max * ((2 * M) ^ ((1 : ℝ) / 3) * M⁻¹) ≤
          20 * Real.sqrt (M * logN) * D_max * M ^ (-(2 / 3 : ℝ)) := by
        calc _ ≤ (10 * Real.sqrt (M * logN)) * D_max * (2 * M ^ (-(2 / 3 : ℝ))) := by gcongr
          _ = _ := by ring
      refine h2.trans_eq ?_
      rw [Real.sqrt_mul hM_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        show (20 : ℝ) = Real.exp (Real.log 20) from (Real.exp_log (by norm_num)).symm,
        show logN ^ ((1 : ℝ) / 2) = Real.exp ((1 / 2 : ℝ) * Real.log logN) by
          rw [Real.rpow_def_of_pos hlogN_pos]; ring_nf,
        show M ^ ((1 : ℝ) / 2) = Real.exp ((1 / 2 : ℝ) * Real.log M) by
          rw [Real.rpow_def_of_pos hM_pos]; ring_nf,
        show M ^ (-(2 / 3 : ℝ)) = Real.exp (-(2 / 3 : ℝ) * Real.log M) by
          rw [Real.rpow_def_of_pos hM_pos]; ring_nf]
      dsimp only [D_max]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; rw [Real.log_exp]; ring
    have hneg : Real.log 20 + (1 / 2 : ℝ) * Real.log logN +
        10 * logN / Real.log logN - (1 / 6 : ℝ) * Real.log M < 0 := by
      have hlogM : 70 * logN / Real.log logN ≤ Real.log M := by
        have := Real.log_le_log (Real.exp_pos _) hM_lo; rwa [Real.log_exp] at this
      have hlog20 : Real.log 20 < 4 := by
        have h20 : (20 : ℝ) < Real.exp 4 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
          simp [Finset.sum_range_succ, Nat.factorial] at this
          norm_num at this; linarith only [this]
        have := Real.log_lt_log (by norm_num) h20; rwa [Real.log_exp] at this
      have hfrac : 20 ≤ logN / Real.log logN := by
        rw [le_div_iff₀ hllN_pos]
        let u := Real.log logN
        have hu5 : 5 ≤ u := hllN_ge
        have htay := Real.sum_le_exp_of_nonneg hllN_pos.le 7
        rw [Real.exp_log hlogN_pos] at htay
        simp [Finset.sum_range_succ, Nat.factorial] at htay
        have hu2 : 5 * u ≤ u ^ 2 := by nlinarith only [hu5]
        have hu3 : 25 * u ≤ u ^ 3 := by nlinarith only [hu5, hu2]
        have hu4 : 125 * u ≤ u ^ 4 := by nlinarith only [hu5, hu3]
        have hu5p : 625 * u ≤ u ^ 5 := by nlinarith only [hu5, hu4]
        have hu6 : 3125 * u ≤ u ^ 6 := by nlinarith only [hu5, hu5p]
        linarith only [htay, hu5, hu2, hu3, hu4, hu5p, hu6]
      have hll_le : (1 / 2 : ℝ) * Real.log logN ≤ logN / Real.log logN := by
        rw [le_div_iff₀ hllN_pos]
        have := Real.sum_le_exp_of_nonneg hllN_pos.le 3
        rw [Real.exp_log hlogN_pos] at this
        simp [Finset.sum_range_succ, Nat.factorial] at this
        nlinarith only [this, hllN_pos, sq_nonneg (Real.log logN)]
      simp only [mul_div_assoc] at hlogM ⊢
      linarith only [hlogM, hlog20, hfrac, hll_le]
    exact hbad_le.trans_lt (hprod.trans_lt (Real.exp_lt_one_iff.mpr hneg))
  linarith only [hbad_ge1, hbad_lt1]

private lemma psi_gauss_err {X : Multiset ℕ} {M c p τ t : ℝ}
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hX_rng : ∀ n ∈ X, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M)
    (hX_mass : 2 ≤ mass X)
    (hc_lt1 : c < 1)
    (hp_def : p = c / mass X)
    (hp_pos : 0 < p) (hp_le1 : p ≤ 1)
    (hτ6 : τ ≤ 6 * Real.sqrt M)
    (ht : |t| ≤ τ) :
    let l := X.toList
    let V := (l.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum
    let σ2 := p * (1 - p) * V
    ‖Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod) -
      (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ)‖ ≤ 200000 / Real.sqrt M := by
  let l : List ℕ := X.toList
  have hl_coe : (l : Multiset ℕ) = X := Multiset.coe_toList X
  have hsum_inv : (l.map fun n : ℕ => (n : ℝ)⁻¹).sum = mass X := by
    change ((l : Multiset ℕ).map fun n : ℕ => (n : ℝ)⁻¹).sum = mass X
    rw [hl_coe]; rfl
  let V : ℝ := (l.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum
  let σ2 : ℝ := p * (1 - p) * V
  let ψ : ℝ → ℂ := fun u =>
    Complex.exp (↑(2 * π * u * (-c)) * Complex.I) *
      ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * u * (n : ℝ)⁻¹) * Complex.I)).prod)
  have hM_pos : 0 < M := by linarith only [hM_ge_big]
  have hsqM : (10 : ℝ) ^ 10 ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM_ge_big
    rw [show (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  change ‖ψ t - (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ)‖ ≤ 200000 / Real.sqrt M
  have ht_fac : ψ t = (l.map fun n : ℕ =>
      Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
        ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I))).prod := by
    have hprod : ∀ l' : List ℕ,
        Complex.exp (↑(-2 * π * t * p * (l'.map fun n : ℕ => (n : ℝ)⁻¹).sum) * Complex.I) *
          (l'.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod =
        (l'.map fun n : ℕ =>
          Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
            ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I))).prod := by
      intro l'
      induction l' with
      | nil => simp
      | cons n l'' ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons]
        have he : Complex.exp (↑(-2 * π * t * p * ((n : ℝ)⁻¹ + (l''.map fun k : ℕ => (k : ℝ)⁻¹).sum)) * Complex.I) =
            Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
            Complex.exp (↑(-2 * π * t * p * (l''.map fun k : ℕ => (k : ℝ)⁻¹).sum) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he, ← ih]
        set E1 := Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)
        set E2 := Complex.exp (↑(-2 * π * t * p * (l''.map fun k : ℕ => (k : ℝ)⁻¹).sum) * Complex.I)
        set F1 := (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)
        set P2 := (l''.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod
        ring
    have hcp : -2 * π * t * p * (l.map fun n : ℕ => (n : ℝ)⁻¹).sum = 2 * π * t * (-c) := by
      rw [hsum_inv]; rw [hp_def]; field_simp [show mass X ≠ 0 by linarith only [hX_mass]]
    dsimp only [ψ]; rw [← hprod l, hcp]
  have hg_fac : (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ) =
      (l.map fun n : ℕ => (Real.exp (-p * (1 - p) * (2 * π * t * (n : ℝ)⁻¹) ^ 2 / 2) : ℂ)).prod := by
    have haux : ∀ l' : List ℕ,
        (l'.map fun n : ℕ => (Real.exp (-p * (1 - p) * (2 * π * t * (n : ℝ)⁻¹) ^ 2 / 2) : ℂ)).prod =
        (Real.exp (-2 * π ^ 2 * p * (1 - p) * t ^ 2 * (l'.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum) : ℂ) := by
      intro l'
      induction l' with
      | nil => simp
      | cons n l'' ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
    rw [haux l]; dsimp only [σ2, V]; congr 2; ring
  have htele : ∀ (l' : List ℕ) (f g : ℕ → ℂ),
      (∀ n ∈ l', ‖f n‖ ≤ 1) → (∀ n ∈ l', ‖g n‖ ≤ 1) →
      ‖(l'.map f).prod - (l'.map g).prod‖ ≤ (l'.map fun n => ‖f n - g n‖).sum := by
    have hprod_le1 : ∀ (l' : List ℕ) (f : ℕ → ℂ), (∀ x ∈ l', ‖f x‖ ≤ 1) → ‖(l'.map f).prod‖ ≤ 1 := by
      intro l' f hf
      induction l' with
      | nil => simp
      | cons k l'' ih' =>
        simp only [List.map_cons, List.prod_cons, norm_mul]
        exact mul_le_one₀ (hf k (by simp)) (norm_nonneg _) (ih' fun x hx => hf x (by simp [hx]))
    intro l' f g hf hg
    induction l' with
    | nil => simp
    | cons n l'' ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have heq : f n * (l''.map f).prod - g n * (l''.map g).prod =
          (f n - g n) * (l''.map f).prod + g n * ((l''.map f).prod - (l''.map g).prod) := by ring
      rw [heq]
      have hpf : ‖(l''.map f).prod‖ ≤ 1 := hprod_le1 l'' f (fun x hx => hf x (by simp [hx]))
      calc ‖(f n - g n) * (l''.map f).prod + g n * ((l''.map f).prod - (l''.map g).prod)‖
          ≤ ‖(f n - g n) * (l''.map f).prod‖ + ‖g n * ((l''.map f).prod - (l''.map g).prod)‖ := norm_add_le _ _
        _ = ‖f n - g n‖ * ‖(l''.map f).prod‖ + ‖g n‖ * ‖(l''.map f).prod - (l''.map g).prod‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖f n - g n‖ * 1 + 1 * (l''.map fun k => ‖f k - g k‖).sum :=
            add_le_add (mul_le_mul_of_nonneg_left hpf (norm_nonneg _))
              (mul_le_mul (hg n (by simp)) (ih (fun x hx => hf x (by simp [hx]))
                (fun x hx => hg x (by simp [hx]))) (norm_nonneg _) zero_le_one)
        _ = ‖f n - g n‖ + (l''.map fun k => ‖f k - g k‖).sum := by ring
  rw [ht_fac, hg_fac]
  refine (htele l _ _ ?_ ?_).trans ?_
  · intro n _
    rw [norm_mul, show -(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I =
        ↑(-p * (2 * π * t * (n : ℝ)⁻¹)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul,
      show (↑(2 * π * t * (n : ℝ)⁻¹) : ℂ) * Complex.I =
        2 * ↑π * ↑(t * (n : ℝ)⁻¹) * Complex.I by push_cast; ring]
    exact elem_norm_le_one (x := t * (n : ℝ)⁻¹) hp_pos.le hp_le1
  · intro n _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp_pos.le (sub_nonneg.mpr hp_le1)
    have hsnn := sq_nonneg (2 * π * t * (n : ℝ)⁻¹)
    nlinarith only [mul_nonneg hp1p hsnn]
  · have hsum_err : (l.map fun n : ℕ =>
        ‖Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
            ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)) -
          (Real.exp (-p * (1 - p) * (2 * π * t * (n : ℝ)⁻¹) ^ 2 / 2) : ℂ)‖).sum ≤
        (l.map fun n : ℕ => p * (2 * π * |t|) ^ 3 * (n : ℝ)⁻¹ ^ 3).sum := by
      have haux : ∀ l' : List ℕ, (∀ n ∈ l', M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M) →
          (l'.map fun n : ℕ =>
            ‖Complex.exp (-(p : ℂ) * ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I) *
                ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)) -
              (Real.exp (-p * (1 - p) * (2 * π * t * (n : ℝ)⁻¹) ^ 2 / 2) : ℂ)‖).sum ≤
            (l'.map fun n : ℕ => p * (2 * π * |t|) ^ 3 * (n : ℝ)⁻¹ ^ 3).sum := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons n l'' ih =>
          simp only [List.map_cons, List.sum_cons]
          refine add_le_add ?_ (ih (fun x hx => hl' x (by simp [hx])))
          have hn1 := (hl' n (by simp)).1
          have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hn1
          have hθ : |2 * π * t * (n : ℝ)⁻¹| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos (inv_pos.mpr hn_pos)]
            have hpi : π < 4 := Real.pi_lt_four
            have ht_inv : |t| * (n : ℝ)⁻¹ ≤ 6 / Real.sqrt M := by
              calc |t| * (n : ℝ)⁻¹ ≤ (6 * Real.sqrt M) * M⁻¹ :=
                    mul_le_mul (ht.trans hτ6) (inv_anti₀ hM_pos hn1) (by positivity) (by positivity)
                _ = (6 * Real.sqrt M) / (Real.sqrt M * Real.sqrt M) := by
                    rw [div_eq_mul_inv, Real.mul_self_sqrt hM_pos.le]
                _ = 6 / Real.sqrt M := by
                    field_simp [show Real.sqrt M ≠ 0 by positivity]
            rw [mul_assoc]
            calc 2 * π * (|t| * (n : ℝ)⁻¹) ≤ 2 * 4 * (6 / Real.sqrt M) := by gcongr
              _ = 48 / Real.sqrt M := by ring
              _ ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith only [hsqM]
          have := elem_taylor_bound hp_pos.le hp_le1 hθ
          refine this.trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
            abs_of_pos (inv_pos.mpr hn_pos), mul_pow]
          ring
      exact haux l (fun n hn => hX_rng n (by rwa [← hl_coe, Multiset.mem_coe]))
    have hsum_3 : (l.map fun n : ℕ => p * (2 * π * |t|) ^ 3 * (n : ℝ)⁻¹ ^ 3).sum ≤
        p * (2 * π * |t|) ^ 3 * (mass X / M ^ 2) := by
      have haux : ∀ l' : List ℕ, (∀ n ∈ l', M ≤ (n : ℝ)) →
          (l'.map fun n : ℕ => p * (2 * π * |t|) ^ 3 * (n : ℝ)⁻¹ ^ 3).sum ≤
            p * (2 * π * |t|) ^ 3 * ((l'.map fun n : ℕ => (n : ℝ)⁻¹).sum / M ^ 2) := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons n l'' ih =>
          simp only [List.map_cons, List.sum_cons, add_div, mul_add]
          refine add_le_add ?_ (ih (fun x hx => hl' x (by simp [hx])))
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show (n : ℝ)⁻¹ ^ 3 = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ^ 2 by ring, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by
            rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hM_pos (hl' n (by simp))) 2)
            (by positivity)
      have := haux l (fun n hn => (hX_rng n (by rwa [← hl_coe, Multiset.mem_coe])).1)
      rwa [hsum_inv] at this
    have hfinal : p * (2 * π * |t|) ^ 3 * (mass X / M ^ 2) ≤ 200000 / Real.sqrt M := by
      have hpm : p * mass X = c := by rw [hp_def]; field_simp [show mass X ≠ 0 by linarith only [hX_mass]]
      have h1 : 2 * π * |t| ≤ 48 * Real.sqrt M := by
        have hpi : π < 4 := Real.pi_lt_four
        nlinarith only [hpi, ht, hτ6, abs_nonneg t]
      calc p * (2 * π * |t|) ^ 3 * (mass X / M ^ 2)
          = c * (2 * π * |t|) ^ 3 / M ^ 2 := by rw [← hpm]; ring
        _ ≤ 1 * (48 * Real.sqrt M) ^ 3 / M ^ 2 := by
            gcongr
        _ = 110592 * (Real.sqrt M ^ 2 * Real.sqrt M) / M ^ 2 := by ring
        _ = 110592 / Real.sqrt M := by
            rw [Real.sq_sqrt hM_pos.le,
              show M ^ 2 = M * (Real.sqrt M * Real.sqrt M) by rw [Real.mul_self_sqrt hM_pos.le]; ring]
            field_simp [hM_pos.ne', show Real.sqrt M ≠ 0 by positivity]
        _ ≤ 200000 / Real.sqrt M := by gcongr; norm_num
    linarith only [hsum_err, hsum_3, hfinal]

private lemma region1_lower_bound {N s : ℕ} {a M σ σ2 τ : ℝ} {ψ : ℝ → ℂ}
    (hs_ge4 : 4 ≤ s)
    (_ha_pos : 0 < a)
    (ha_def : a = ((N : ℝ) + 1)⁻¹ / (4 * (s : ℝ)))
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hN_ge_M : M ≤ (N : ℝ))
    (hσ_pos : 0 < σ)
    (hσ_sq : σ ^ 2 = σ2)
    (hτ_def : τ = 2 / σ)
    (hτ6 : τ ≤ 6 * Real.sqrt M)
    (hψ_gauss : ∀ t : ℝ, |t| ≤ τ →
      ‖ψ t - (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ)‖ ≤ 200000 / Real.sqrt M)
    (hψg_int : MeasureTheory.Integrable (fun t : ℝ => (ψ t).re * sinc (2 * π * a * t) ^ (2 * s))) :
    (1 / (16 * σ)) - (1 / (100 * σ)) ≤ ∫ t in Set.Icc (-τ) τ, (ψ t).re * sinc (2 * π * a * t) ^ (2 * s) := by
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  have hM_pos : 0 < M := by linarith only [hM_ge_big]
  have hσ2_pos : 0 < σ2 := by rw [← hσ_sq]; positivity
  have hτ_pos : 0 < τ := by rw [hτ_def]; positivity
  have hsqM : (10 : ℝ) ^ 10 ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM_ge_big
    rw [show (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hsinc_lo : ∀ t ∈ Set.Icc (-τ) τ, (1 / 2 : ℝ) ≤ g t := by
    intro t ht
    have habs : |t| ≤ τ := abs_le.mpr ht
    have harg_s : (s : ℝ) * (2 * π * a * t) ^ 2 ≤ 1 := by
      have hτ_le : τ ≤ 6 * Real.sqrt M := hτ6
      have ha_eq : 2 * π * a = π / (2 * (s : ℝ) * ((N : ℝ) + 1)) := by
        rw [ha_def]; field_simp; ring
      have hpi : π < 4 := Real.pi_lt_four
      have h1 : |2 * π * a * t| ≤ 12 / ((s : ℝ) * Real.sqrt M) := by
        rw [ha_eq, abs_mul, abs_of_pos (by positivity)]
        calc π / (2 * (s : ℝ) * ((N : ℝ) + 1)) * |t|
            ≤ 4 / (2 * (s : ℝ) * M) * (6 * Real.sqrt M) := by
              refine mul_le_mul ?_ (habs.trans hτ_le) (abs_nonneg _) (by positivity)
              gcongr; linarith only [hN_ge_M]
          _ = 24 * Real.sqrt M / (2 * (s : ℝ) * (Real.sqrt M * Real.sqrt M)) := by
              rw [Real.mul_self_sqrt hM_pos.le]; ring
          _ = 12 / ((s : ℝ) * Real.sqrt M) := by
              field_simp [show Real.sqrt M ≠ 0 by positivity, show (s : ℝ) ≠ 0 by positivity]; ring
      rw [← sq_abs]
      calc (s : ℝ) * |2 * π * a * t| ^ 2
          ≤ (s : ℝ) * (12 / ((s : ℝ) * Real.sqrt M)) ^ 2 := by gcongr
        _ = 144 / ((s : ℝ) * M) := by
            rw [div_pow, mul_pow, Real.sq_sqrt hM_pos.le]
            field_simp [show (s : ℝ) ≠ 0 by positivity, hM_pos.ne']; ring
        _ ≤ 1 := by
            have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
            rw [div_le_one (by positivity)]; nlinarith only [hs1, hM_ge_big]
    have h1 : 1 - (2 * π * a * t) ^ 2 / 6 ≤ sinc (2 * π * a * t) := sinc_ge_one_sub_sq
    have hnn : 0 ≤ 1 - (2 * π * a * t) ^ 2 / 6 := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      nlinarith only [harg_s, hs1, sq_nonneg (2 * π * a * t)]
    have hbern : 1 - (2 * s : ℕ) * ((2 * π * a * t) ^ 2 / 6) ≤
        (1 - (2 * π * a * t) ^ 2 / 6) ^ (2 * s) := by
      have hstep := one_add_mul_le_pow (a := -((2 * π * a * t) ^ 2 / 6)) (by linarith only [hnn]) (2 * s)
      rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hstep
    dsimp only [g]
    calc (1 / 2 : ℝ) ≤ 1 - (2 * s : ℕ) * ((2 * π * a * t) ^ 2 / 6) := by push_cast; linarith only [harg_s]
      _ ≤ (1 - (2 * π * a * t) ^ 2 / 6) ^ (2 * s) := hbern
      _ ≤ sinc (2 * π * a * t) ^ (2 * s) := pow_le_pow_left₀ hnn h1 (2 * s)
  have hlow : ∀ t ∈ Set.Icc (-τ) τ,
      Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t - 200000 / Real.sqrt M ≤ (ψ t).re * g t := by
    intro t ht
    have hdiff : |(ψ t).re - Real.exp (-2 * π ^ 2 * σ2 * t ^ 2)| ≤ 200000 / Real.sqrt M := by
      have := hψ_gauss t (abs_le.mpr ht)
      have hre := Complex.abs_re_le_norm (ψ t - (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at hre
      exact hre.trans this
    have hg1 : g t ≤ 1 := by
      dsimp only [g]; rw [show sinc (2 * π * a * t) ^ (2 * s) = |sinc (2 * π * a * t)| ^ (2 * s) by
        rw [pow_mul, pow_mul, sq_abs]]
      exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
    by_cases hpos : 0 ≤ Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) - (ψ t).re
    · linarith only [mul_le_mul (show Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) - (ψ t).re ≤ 200000 / Real.sqrt M by
        linarith only [(abs_le.mp hdiff).1]) hg1 (hg_nn t) (by positivity)]
    · have hnp : (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) - (ψ t).re) * g t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hpos]) (hg_nn t)
      have hnn_e : 0 ≤ 200000 / Real.sqrt M := by positivity
      linarith only [hnp, hnn_e]
  have hcore_sub : Set.Icc (-(1 / (2 * π * σ))) (1 / (2 * π * σ)) ⊆ Set.Icc (-τ) τ := fun t ht => by
    have hsub_τ : 1 / (2 * π * σ) ≤ τ := by
      rw [hτ_def]; rw [div_le_div_iff₀ (by positivity) hσ_pos]
      nlinarith only [Real.pi_gt_three, hσ_pos]
    exact ⟨by linarith only [ht.1, hsub_τ], by linarith only [ht.2, hsub_τ]⟩
  have hg_core : 1 / (16 * σ) ≤ ∫ t in Set.Icc (-τ) τ, Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t := by
    have hint_eg : MeasureTheory.IntegrableOn (fun t => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t) (Set.Icc (-τ) τ) :=
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2)).mul
        ((continuous_sinc.comp (continuous_const.mul continuous_id)).pow (2 * s))).integrableOn_Icc
    have h1 : ∫ t in Set.Icc (-(1 / (2 * π * σ))) (1 / (2 * π * σ)), Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t ≤
        ∫ t in Set.Icc (-τ) τ, Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t :=
      MeasureTheory.setIntegral_mono_set hint_eg
        (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hg_nn t))
        (Filter.Eventually.of_forall hcore_sub)
    have h2 : ∫ _t in Set.Icc (-(1 / (2 * π * σ))) (1 / (2 * π * σ)), (1 / 4 : ℝ) ≤
        ∫ t in Set.Icc (-(1 / (2 * π * σ))) (1 / (2 * π * σ)), Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t := by
      refine MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hint_eg.mono_set hcore_sub) measurableSet_Icc fun t ht => ?_
      have hgt := hsinc_lo t (hcore_sub ht)
      have hsqt : t ^ 2 ≤ (1 / (2 * π * σ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) := by
        have : -(1 / 2 : ℝ) ≤ -2 * π ^ 2 * σ2 * t ^ 2 := by
          have heq : 2 * π ^ 2 * σ2 * (1 / (2 * π * σ)) ^ 2 = 1 / 2 := by
            rw [← hσ_sq]; field_simp [Real.pi_ne_zero, hσ_pos.ne']
          nlinarith only [hsqt, heq, mul_nonneg (sq_nonneg π) hσ2_pos.le]
        linarith only [this, Real.add_one_le_exp (-2 * π ^ 2 * σ2 * t ^ 2)]
      nlinarith only [hgt, hexp]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [show 0 < 1 / (2 * π * σ) by positivity])] at h2
    have hval : 1 / (16 * σ) ≤ (1 / (2 * π * σ) - -(1 / (2 * π * σ))) * (1 / 4) := by
      have hpi : π < 4 := Real.pi_lt_four
      rw [show (1 / (2 * π * σ) - -(1 / (2 * π * σ))) * (1 / 4) = 1 / (4 * π * σ) by field_simp; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hpi, hσ_pos])
    linarith only [h1, h2, hval]
  have hint_eg : MeasureTheory.IntegrableOn (fun t => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t) (Set.Icc (-τ) τ) :=
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2)).mul
      ((continuous_sinc.comp (continuous_const.mul continuous_id)).pow (2 * s))).integrableOn_Icc
  have hint_c : MeasureTheory.IntegrableOn (fun _t : ℝ => 200000 / Real.sqrt M) (Set.Icc (-τ) τ) :=
    MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_low : MeasureTheory.IntegrableOn
      (fun t => Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) * g t - 200000 / Real.sqrt M) (Set.Icc (-τ) τ) :=
    hint_eg.sub hint_c
  have hstep := MeasureTheory.setIntegral_mono_on hint_low hψg_int.integrableOn measurableSet_Icc hlow
  rw [MeasureTheory.integral_sub hint_eg hint_c,
    MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hτ_pos])] at hstep
  have herr : (τ - -τ) * (200000 / Real.sqrt M) ≤ 1 / (100 * σ) := by
    rw [hτ_def, show (2 / σ - -(2 / σ)) * (200000 / Real.sqrt M) = (800000 / Real.sqrt M) / σ by ring,
      show 1 / (100 * σ) = (1 / 100 : ℝ) / σ by ring]
    exact div_le_div_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; linarith only [hsqM]) hσ_pos.le
  linarith only [hstep, hg_core, herr]

private lemma region2_upper_bound {s : ℕ} {a M p c σ σ2 τ : ℝ} {X : Multiset ℕ}
    (hM_pos : 0 < M)
    (hX_rng : ∀ n ∈ X, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M)
    (hσ_pos : 0 < σ)
    (hσ_sq : σ ^ 2 = σ2)
    (hσ2_def : σ2 = p * (1 - p) * (X.toList.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum)
    (hτ_def : τ = 2 / σ)
    (hψ_norm_le : ∀ t : ℝ,
      ‖Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
          ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)‖ ≤
        Real.exp (-8 * p * (1 - p) * (X.toList.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum))
    (hψg_int : MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
      sinc (2 * π * a * t) ^ (2 * s))) :
    ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4},
      |(Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
        sinc (2 * π * a * t) ^ (2 * s)| ≤ 1 / (100 * σ) := by
  let l : List ℕ := X.toList
  have hl_coe : (l : Multiset ℕ) = X := Multiset.coe_toList X
  let V : ℝ := (l.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
      ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)
  have hτ_pos : 0 < τ := by rw [hτ_def]; positivity
  have hpt : ∀ t ∈ {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, |(ψ t).re * g t| ≤ Real.exp (-16 * σ * |t|) := by
    intro t ⟨ht1, ht2⟩
    have hdist_eq : (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum = t ^ 2 * V := by
      have haux : ∀ l' : List ℕ, (∀ n ∈ l', M ≤ (n : ℝ)) →
          (l'.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum =
            t ^ 2 * (l'.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons n l'' ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          have hn1 := hl' n (by simp)
          have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hn1
          have habs_le : |t * (n : ℝ)⁻¹| ≤ 1 / 4 := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
            have h1 := mul_le_mul ht2 (inv_anti₀ hM_pos hn1) (by positivity) (by positivity)
            have h2 : M / 4 * M⁻¹ = 1 / 4 := by field_simp
            linarith only [h1, h2]
          have hround0 : round (t * (n : ℝ)⁻¹) = 0 := by
            rw [round_eq_zero_iff]
            have h := abs_le.mp habs_le; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
          have hd : distInt (t * (n : ℝ)⁻¹) ^ 2 = t ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
            rw [distInt, hround0, Int.cast_zero, sub_zero, sq_abs, mul_pow]
          rw [hd, ih (fun x hx => hl' x (by simp [hx]))]
      exact haux l (fun n hn => (hX_rng n (by rwa [← hl_coe, Multiset.mem_coe])).1)
    have hg1 : g t ≤ 1 := by
      dsimp only [g]; rw [show sinc (2 * π * a * t) ^ (2 * s) = |sinc (2 * π * a * t)| ^ (2 * s) by
        rw [pow_mul, pow_mul, sq_abs]]
      exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
    have hψ_bd : ‖ψ t‖ ≤ Real.exp (-16 * σ * |t|) := by
      refine (hψ_norm_le t).trans (Real.exp_le_exp.mpr ?_)
      rw [hdist_eq]
      have hσt : 2 ≤ σ * |t| := by rw [hτ_def] at ht1; rw [div_lt_iff₀ hσ_pos] at ht1; linarith
      have heq_s : -8 * p * (1 - p) * (t ^ 2 * V) = -8 * (σ * |t|) ^ 2 := by
        rw [hσ2_def] at hσ_sq; rw [mul_pow, hσ_sq, sq_abs]; ring
      rw [heq_s]; nlinarith only [hσt]
    rw [abs_mul, abs_of_nonneg (hg_nn t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg1).trans ((Complex.abs_re_le_norm _).trans hψ_bd)
  have hexp_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-16 * σ * t)) (Set.Ioi τ) :=
    integrableOn_exp_mul_Ioi (a := -16 * σ) (by linarith only [hσ_pos]) τ
  have hexp_val : ∫ t in Set.Ioi τ, Real.exp (-16 * σ * t) = Real.exp (-32) / (16 * σ) := by
    rw [integral_exp_mul_Ioi (a := -16 * σ) (by linarith only [hσ_pos]) τ]
    have harg : -16 * σ * τ = -32 := by rw [hτ_def]; field_simp [hσ_pos.ne']; ring
    rw [harg]; ring
  have hset_sub : {t : ℝ | τ < |t| ∧ |t| ≤ M / 4} ⊆ Set.Ioi τ ∪ Set.Iio (-τ) := fun t ht => by
    rcases lt_abs.mp ht.1 with h | h
    · exact Or.inl h
    · exact Or.inr (by change t < -τ; linarith only [h])
  have hdisj : Disjoint (Set.Ioi τ) (Set.Iio (-τ)) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp at h1 h2; linarith only [h1, h2, hτ_pos]
  have hexp_abs_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-16 * σ * |t|)) (Set.Ioi τ ∪ Set.Iio (-τ)) := by
    refine MeasureTheory.IntegrableOn.union ?_ ?_
    · exact MeasureTheory.IntegrableOn.congr_fun hexp_int
        (fun t ht => by simp [abs_of_pos (hτ_pos.trans ht)]) measurableSet_Ioi
    · have hneg : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-16 * σ * |t|)) (Set.Iio (-τ)) := by
        have hind := ((MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hexp_int).comp_neg
        refine (MeasureTheory.integrable_indicator_iff measurableSet_Iio).mp (hind.congr (Filter.Eventually.of_forall fun t => ?_))
        simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
        by_cases ht : t < -τ
        · rw [if_pos (by linarith), if_pos ht, abs_of_neg (by linarith)]
        · rw [if_neg (by linarith), if_neg ht]
      exact hneg
  have hIio_eq : ∫ t in Set.Iio (-τ), Real.exp (-16 * σ * |t|) = ∫ t in Set.Ioi τ, Real.exp (-16 * σ * t) := by
    have hcomp := MeasureTheory.integral_neg_eq_self
      (μ := MeasureTheory.volume) (fun t => (Set.Ioi τ).indicator (fun t => Real.exp (-16 * σ * t)) t)
    have h1 : (fun t : ℝ => (Set.Ioi τ).indicator (fun t => Real.exp (-16 * σ * t)) (-t)) =
        (Set.Iio (-τ)).indicator (fun t => Real.exp (-16 * σ * |t|)) := by
      ext t; simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      by_cases ht : t < -τ
      · rw [if_pos (by linarith), if_pos ht, abs_of_neg (by linarith)]
      · rw [if_neg (by linarith), if_neg ht]
    rw [h1, MeasureTheory.integral_indicator measurableSet_Iio,
      MeasureTheory.integral_indicator measurableSet_Ioi] at hcomp
    exact hcomp
  have hstep1 : ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, |(ψ t).re * g t| ≤
      ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, Real.exp (-16 * σ * |t|) :=
    MeasureTheory.setIntegral_mono_on hψg_int.norm.integrableOn (hexp_abs_int.mono_set hset_sub)
      (isOpen_lt continuous_const continuous_abs |>.measurableSet.inter
        (isClosed_le continuous_abs continuous_const |>.measurableSet)) hpt
  have hstep2 : ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, Real.exp (-16 * σ * |t|) ≤
      ∫ t in Set.Ioi τ ∪ Set.Iio (-τ), Real.exp (-16 * σ * |t|) :=
    MeasureTheory.setIntegral_mono_set hexp_abs_int
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hset_sub)
  rw [MeasureTheory.setIntegral_union hdisj measurableSet_Iio
      (hexp_abs_int.mono_set Set.subset_union_left)
      (hexp_abs_int.mono_set Set.subset_union_right),
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => by rw [abs_of_pos (hτ_pos.trans ht)]),
    hIio_eq, hexp_val] at hstep2
  have hexp32 : Real.exp (-32) ≤ 1 / 100 := by
    have h1 : (100 : ℝ) ≤ Real.exp 32 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 32) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      norm_num at this; linarith only [this]
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
  calc ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, |(ψ t).re * g t|
      ≤ 2 * (Real.exp (-32) / (16 * σ)) := by linarith only [hstep1, hstep2]
    _ = Real.exp (-32) / (8 * σ) := by ring
    _ ≤ (1 / 100) / (8 * σ) := div_le_div_of_nonneg_right hexp32 (by positivity)
    _ ≤ 1 / (100 * σ) := by
        rw [show (1 / 100 : ℝ) / (8 * σ) = 1 / (800 * σ) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hσ_pos])

private lemma dyadic_scale_bounds {N : ℕ} {M : ℝ}
    (hN_log : Real.exp 5 ≤ Real.log ((N : ℝ) + 1))
    (hM_lo : Real.exp (70 * Real.log ((N : ℝ) + 1) / Real.log (Real.log ((N : ℝ) + 1))) ≤ M) :
    148 ≤ Real.log ((N : ℝ) + 1) ∧
    5 ≤ Real.log (Real.log ((N : ℝ) + 1)) ∧
    (10 : ℝ) ^ 20 ≤ M ∧
    10000 * Real.log ((N : ℝ) + 1) ≤ M := by
  let logN : ℝ := Real.log ((N : ℝ) + 1)
  have h148 : (148 : ℝ) ≤ Real.exp 5 := by
    calc (148 : ℝ) ≤ (2.71828 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hlogN_ge : 148 ≤ logN := h148.trans hN_log
  have hllN_ge : 5 ≤ Real.log logN := by
    have := Real.log_le_log (Real.exp_pos 5) hN_log
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < logN := by linarith
  have hllN_pos : 0 < Real.log logN := by linarith
  have hM_ge_big : (10 : ℝ) ^ 20 ≤ M := by
    have hexp : 200 ≤ 70 * logN / Real.log logN := by
      rw [le_div_iff₀ hllN_pos]
      have hratio : 3 * Real.log logN ≤ logN := by
        have := Real.log_le_sub_one_of_pos (show 0 < logN / 5 by linarith)
        rw [Real.log_div hlogN_pos.ne' (by norm_num)] at this
        have h5 : Real.log 5 < 5 / 3 := by
          have h125 : (5 : ℝ) ^ 3 < Real.exp 5 := by linarith
          have hlog125 := Real.log_lt_log (by norm_num) h125
          rw [Real.log_pow, Real.log_exp] at hlog125
          norm_num at hlog125; linarith
        linarith
      linarith
    have h1 : Real.exp 200 ≤ M := (Real.exp_le_exp.mpr hexp).trans hM_lo
    have h2 : (10 : ℝ) ^ 20 ≤ Real.exp 200 := by
      have h3 : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      calc (10 : ℝ) ^ 20 ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by norm_num) h3 20
        _ = Real.exp 200 := by rw [← Real.exp_nat_mul]; norm_num
    exact h2.trans h1
  have hM_ge_logN : 10000 * logN ≤ M := by
    have h1 : Real.log (10000 * logN) ≤ 70 * logN / Real.log logN := by
      rw [le_div_iff₀ hllN_pos, Real.log_mul (by norm_num) hlogN_pos.ne']
      have h10k : Real.log 10000 ≤ 10 := by
        have : (10000 : ℝ) ≤ Real.exp 10 := by
          have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (10000 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
            _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he1 10
            _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      have hsq : Real.log logN ^ 2 ≤ logN := by
        have := Real.sum_le_exp_of_nonneg hllN_pos.le 4
        rw [Real.exp_log hlogN_pos] at this
        simp [Finset.sum_range_succ, Nat.factorial] at this
        nlinarith [sq_nonneg (Real.log logN)]
      nlinarith
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at this
    exact this.trans hM_lo
  exact ⟨hlogN_ge, hllN_ge, hM_ge_big, hM_ge_logN⟩

private lemma region3_upper_bound {N s : ℕ} {a M p c σ T : ℝ} {X : Multiset ℕ}
    (hM_ge_big : (10 : ℝ) ^ 20 ≤ M)
    (hN_ge_M : M ≤ (N : ℝ))
    (hX_mass : 2 ≤ mass X)
    (hc_lo : (1 / 2 : ℝ) ≤ c)
    (hp_pos : 0 < p)
    (hp_le_half : p ≤ 1 / 2)
    (hp_def : p = c / mass X)
    (hT_pos : 0 < T)
    (hT_le_sq : 2 * T ≤ ((N : ℝ) + 1) ^ 2)
    (hσ_pos : 0 < σ)
    (hinv_σ : 1 ≤ 1 / σ)
    (hminor : ∀ t : ℝ, M / 4 < |t| → |t| ≤ T →
      4 * mass X * Real.log ((N : ℝ) + 1) ≤ (X.toList.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum)
    (hψ_norm_le : ∀ t : ℝ,
      ‖Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
          ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)‖ ≤
        Real.exp (-8 * p * (1 - p) * (X.toList.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum))
    (hψg_int : MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
      sinc (2 * π * a * t) ^ (2 * s))) :
    ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T},
      |(Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
        sinc (2 * π * a * t) ^ (2 * s)| ≤ 1 / (100 * σ) := by
  let logN : ℝ := Real.log ((N : ℝ) + 1)
  let l : List ℕ := X.toList
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
      ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)
  have hpt : ∀ t ∈ {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t| ≤ ((N : ℝ) + 1) ^ (-8 : ℝ) := by
    intro t ⟨ht1, ht2⟩
    have hm := hminor t ht1 ht2
    have hp1p : (4 * mass X)⁻¹ ≤ p * (1 - p) := by
      have : p / 2 ≤ p * (1 - p) := by nlinarith only [hp_pos, hp_le_half]
      have h2 : p / 2 = c / (2 * mass X) := by rw [hp_def]; ring
      rw [h2] at this
      calc (4 * mass X)⁻¹ = (1 / 2 : ℝ) / (2 * mass X) := by field_simp; ring
        _ ≤ c / (2 * mass X) := div_le_div_of_nonneg_right hc_lo (by positivity)
        _ ≤ p * (1 - p) := this
    have hψ_bd : ‖ψ t‖ ≤ ((N : ℝ) + 1) ^ (-8 : ℝ) := by
      refine (hψ_norm_le t).trans ?_
      rw [show ((N : ℝ) + 1) ^ (-8 : ℝ) = Real.exp (-8 * logN) by
        rw [Real.rpow_def_of_pos (by positivity)]; dsimp only [logN]; ring_nf]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 8 * (4 * mass X)⁻¹ * (4 * mass X * logN) ≤
          8 * p * (1 - p) * (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum :=
        mul_le_mul (by linarith only [hp1p]) hm
          (mul_nonneg (by linarith only [hX_mass]) (Real.log_nonneg (by linarith only [hM_ge_big, hN_ge_M])))
          (by nlinarith only [hp_pos, hp_le_half])
      have h2 : 8 * (4 * mass X)⁻¹ * (4 * mass X * logN) = 8 * logN := by
        field_simp [show mass X ≠ 0 by linarith only [hX_mass]]
      linarith only [h1, h2]
    have hg1 : g t ≤ 1 := by
      dsimp only [g]; rw [show sinc (2 * π * a * t) ^ (2 * s) = |sinc (2 * π * a * t)| ^ (2 * s) by
        rw [pow_mul, pow_mul, sq_abs]]
      exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
    rw [abs_mul, abs_of_nonneg (hg_nn t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg1).trans ((Complex.abs_re_le_norm _).trans hψ_bd)
  have hsub : {t : ℝ | M / 4 < |t| ∧ |t| ≤ T} ⊆ Set.Icc (-T) T := fun t ht => abs_le.mp ht.2
  have hmeas_bd : ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t| ≤
      2 * T * ((N : ℝ) + 1) ^ (-8 : ℝ) := by
    have hconst_int : MeasureTheory.IntegrableOn (fun _t : ℝ => ((N : ℝ) + 1) ^ (-8 : ℝ)) (Set.Icc (-T) T) :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h1 : ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t| ≤
        ∫ _t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, ((N : ℝ) + 1) ^ (-8 : ℝ) :=
      MeasureTheory.setIntegral_mono_on hψg_int.norm.integrableOn (hconst_int.mono_set hsub)
        ((isOpen_lt continuous_const continuous_abs).measurableSet.inter
          (isClosed_le continuous_abs continuous_const).measurableSet) hpt
    have h2 : ∫ _t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, ((N : ℝ) + 1) ^ (-8 : ℝ) ≤
        ∫ _t in Set.Icc (-T) T, ((N : ℝ) + 1) ^ (-8 : ℝ) :=
      MeasureTheory.setIntegral_mono_set hconst_int
        (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hsub)
    have h2val : ∫ _t in Set.Icc (-T) T, ((N : ℝ) + 1) ^ (-8 : ℝ) =
        2 * T * ((N : ℝ) + 1) ^ (-8 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hT_pos])]
      ring
    linarith only [h1, h2, h2val]
  have htiny : 2 * T * ((N : ℝ) + 1) ^ (-8 : ℝ) ≤ 1 / 100 := by
    have h1 : 2 * T * ((N : ℝ) + 1) ^ (-8 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1) ^ (-8 : ℝ) :=
      mul_le_mul_of_nonneg_right hT_le_sq (by positivity)
    have h2 : ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1) ^ (-8 : ℝ) = (((N : ℝ) + 1) ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast ((N : ℝ) + 1) 2, ← Real.rpow_add (by positivity),
        Nat.cast_ofNat, show (2 : ℝ) + -8 = -((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [h2] at h1
    have hN100 : (100 : ℝ) ≤ ((N : ℝ) + 1) ^ 6 := by
      have h100 : (100 : ℝ) ≤ (N : ℝ) + 1 := by linarith only [hN_ge_M, hM_ge_big]
      exact h100.trans (le_self_pow₀ (by linarith only [h100]) (by norm_num))
    rw [one_div]
    exact h1.trans (inv_anti₀ (by norm_num) hN100)
  calc ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t|
      ≤ 1 / 100 := hmeas_bd.trans htiny
    _ ≤ (1 / 100) * (1 / σ) := by nlinarith only [hinv_σ]
    _ = 1 / (100 * σ) := by ring

private lemma region4_upper_bound {N s : ℕ} {a p c σ T : ℝ} {X : Multiset ℕ}
    (hs_ge4 : 4 ≤ s)
    (hs_def : s = ⌈Real.log ((N : ℝ) + 1)⌉₊ + 4)
    (hlogN_pos : 0 < Real.log ((N : ℝ) + 1))
    (ha_pos : 0 < a)
    (ha_def : a = ((N : ℝ) + 1)⁻¹ / (4 * (s : ℝ)))
    (hT_def : T = 4 / (2 * π * a))
    (_hσ_pos : 0 < σ)
    (hinv_σ : 1 ≤ 1 / σ)
    (hψ_norm_le1 : ∀ t : ℝ,
      ‖Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
          ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)‖ ≤ 1)
    (hg_int : MeasureTheory.Integrable (fun t : ℝ => sinc (2 * π * a * t) ^ (2 * s)))
    (hψg_int : MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
      sinc (2 * π * a * t) ^ (2 * s))) :
    ∫ t in {t : ℝ | T < |t|},
      |(Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re *
        sinc (2 * π * a * t) ^ (2 * s)| ≤ 1 / (100 * σ) := by
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
      ((X.toList.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)
  have h1 : ∫ t in {t : ℝ | T < |t|}, |(ψ t).re * g t| ≤ ∫ t in {t : ℝ | T < |t|}, g t := by
    refine MeasureTheory.setIntegral_mono_on hψg_int.norm.integrableOn hg_int.integrableOn
      (isOpen_lt continuous_const continuous_abs).measurableSet fun t _ => ?_
    rw [abs_mul, abs_of_nonneg (hg_nn t)]
    exact mul_le_of_le_one_left (hg_nn t) ((Complex.abs_re_le_norm _).trans (hψ_norm_le1 t))
  have h2 : ∫ t in {t : ℝ | T < |t|}, g t ≤ (1 / (π * a)) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ := by
    rw [hT_def]; exact sinc_pow_tail_le ha_pos (by omega : 1 ≤ s)
  have hbd : (1 / (π * a)) * ((4 : ℝ) ^ (2 * s - 1))⁻¹ ≤ 1 / 100 := by
    have ha_eq : 1 / (π * a) = 4 * (s : ℝ) * ((N : ℝ) + 1) / π := by
      rw [ha_def]; field_simp [Real.pi_ne_zero]
    rw [ha_eq]
    have h1 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * s - 8) := by
      rw [← Real.exp_log (show 0 < (N : ℝ) + 1 by positivity), ← Real.rpow_natCast (2 : ℝ),
        Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have hs_e : Real.log ((N : ℝ) + 1) ≤ (s : ℝ) - 4 := by
        have hcl := Nat.le_ceil (Real.log ((N : ℝ) + 1))
        rw [hs_def]; push_cast; linarith only [hcl]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      push_cast [Nat.cast_sub (by omega : 8 ≤ 2 * s)]
      nlinarith only [hs_e, hlog2, hlogN_pos]
    have h2 : (4 : ℝ) ^ (2 * s - 1) = (2 : ℝ) ^ (2 * s - 8) * (2 : ℝ) ^ (2 * s - 8) * 16384 := by
      rw [show 2 * s - 1 = (2 * s - 8) + 7 by omega,
        pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; norm_num
    have h3 : (s : ℝ) * 400 ≤ (2 : ℝ) ^ (2 * s - 8) * 16384 := by
      have hlt : (s : ℝ) - 4 ≤ (2 : ℝ) ^ (2 * s - 8) := by
        exact_mod_cast ((Nat.lt_two_pow_self (n := s - 4)).le.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega : s - 4 ≤ 2 * s - 8)))
      have hpos2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s - 8) := one_le_pow₀ (by norm_num)
      nlinarith only [hlt, hpos2]
    have hprod : 400 * (s : ℝ) * ((N : ℝ) + 1) ≤ π * (4 : ℝ) ^ (2 * s - 1) := by
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      rw [h2]
      have hm := mul_le_mul h1 h3 (by positivity) (by positivity)
      have hW : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * s - 8) * (2 : ℝ) ^ (2 * s - 8) * 16384 := by positivity
      have hprod_le : 400 * (s : ℝ) * ((N : ℝ) + 1) ≤
          (2 : ℝ) ^ (2 * s - 8) * (2 : ℝ) ^ (2 * s - 8) * 16384 := by
        linarith only [hm]
      nlinarith only [hprod_le, hpi, hW]
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hprod]
  calc ∫ t in {t : ℝ | T < |t|}, |(ψ t).re * g t|
      ≤ 1 / 100 := (h1.trans h2).trans hbd
    _ ≤ (1 / 100) * (1 / σ) := by nlinarith only [hinv_σ]
    _ = 1 / (100 * σ) := by ring

private lemma fourier_integral_pos {f : ℝ → ℝ} {τ M4 T σ : ℝ}
    (hτ_le_M4 : τ ≤ M4)
    (hM4_le_T : M4 ≤ T)
    (hσ_pos : 0 < σ)
    (hf_int : MeasureTheory.Integrable f)
    (hR1 : 1 / (16 * σ) - 1 / (100 * σ) ≤ ∫ t in Set.Icc (-τ) τ, f t)
    (hR2 : ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M4}, |f t| ≤ 1 / (100 * σ))
    (hR3 : ∫ t in {t : ℝ | M4 < |t| ∧ |t| ≤ T}, |f t| ≤ 1 / (100 * σ))
    (hR4 : ∫ t in {t : ℝ | T < |t|}, |f t| ≤ 1 / (100 * σ)) :
    0 < ∫ t : ℝ, f t := by
  let A1 : Set ℝ := Set.Icc (-τ) τ
  let A2 : Set ℝ := {t : ℝ | τ < |t| ∧ |t| ≤ M4}
  let A3 : Set ℝ := {t : ℝ | M4 < |t| ∧ |t| ≤ T}
  let A4 : Set ℝ := {t : ℝ | T < |t|}
  have hm2 : MeasurableSet A2 := (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hm3 : MeasurableSet A3 := (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hm4 : MeasurableSet A4 := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hcov : Set.univ = ((A1 ∪ A2) ∪ A3) ∪ A4 := by
    ext t; simp only [Set.mem_univ, Set.mem_union, A1, A2, A3, A4, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
    by_cases h1 : |t| ≤ τ
    · exact Or.inl (Or.inl (Or.inl (abs_le.mp h1)))
    · by_cases h2 : |t| ≤ M4
      · exact Or.inl (Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩))
      · by_cases h3 : |t| ≤ T
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h2, h3⟩)
        · exact Or.inr (lt_of_not_ge h3)
  have hd12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun t h1 h2 => by
    linarith only [abs_le.mpr h1, h2.1]
  have hd123 : Disjoint (A1 ∪ A2) A3 := Set.disjoint_left.mpr fun t h1 h3 => by
    rcases h1 with h | h
    · linarith only [abs_le.mpr h, hτ_le_M4, h3.1]
    · linarith only [h.2, h3.1]
  have hd1234 : Disjoint ((A1 ∪ A2) ∪ A3) A4 := Set.disjoint_left.mpr fun t h1 h4 => by
    change T < |t| at h4
    rcases h1 with (h | h) | h
    · linarith only [abs_le.mpr (show -τ ≤ t ∧ t ≤ τ from h), hτ_le_M4, hM4_le_T, h4]
    · linarith only [(show τ < |t| ∧ |t| ≤ M4 from h).2, hM4_le_T, h4]
    · linarith only [(show M4 < |t| ∧ |t| ≤ T from h).2, h4]
  have htotal : ∫ t : ℝ, f t =
      (((∫ t in A1, f t) + (∫ t in A2, f t)) + (∫ t in A3, f t)) + (∫ t in A4, f t) := by
    rw [← MeasureTheory.setIntegral_univ, hcov,
      MeasureTheory.setIntegral_union hd1234 hm4 hf_int.integrableOn hf_int.integrableOn,
      MeasureTheory.setIntegral_union hd123 hm3 hf_int.integrableOn hf_int.integrableOn,
      MeasureTheory.setIntegral_union hd12 hm2 hf_int.integrableOn hf_int.integrableOn]
  have h1 : 1 / (16 * σ) - 1 / (100 * σ) ≤ ∫ t in A1, f t := hR1
  have hneg2 : -(1 / (100 * σ)) ≤ ∫ t in A2, f t :=
    (abs_le.mp ((MeasureTheory.abs_integral_le_integral_abs).trans hR2)).1
  have hneg3 : -(1 / (100 * σ)) ≤ ∫ t in A3, f t :=
    (abs_le.mp ((MeasureTheory.abs_integral_le_integral_abs).trans hR3)).1
  have hneg4 : -(1 / (100 * σ)) ≤ ∫ t in A4, f t :=
    (abs_le.mp ((MeasureTheory.abs_integral_le_integral_abs).trans hR4)).1
  have hnet : 0 < 1 / (16 * σ) - 4 / (100 * σ) := by
    have hpos : 0 < 1 / σ := by positivity
    have heq : 1 / (16 * σ) - 4 / (100 * σ) = (1 / 16 - 4 / 100) * (1 / σ) := by ring
    rw [heq]; positivity
  have hsum4 : 1 / (16 * σ) - 4 / (100 * σ) =
      (1 / (16 * σ) - 1 / (100 * σ)) - 1 / (100 * σ) - 1 / (100 * σ) - 1 / (100 * σ) := by ring
  linarith only [htotal, h1, hneg2, hneg3, hneg4, hnet, hsum4]

private lemma fourier_dyadic_solves {N : ℕ} {X : Multiset ℕ} {M : ℝ}
    (hN_log : Real.exp 5 ≤ Real.log ((N : ℝ) + 1))
    (hM_lo : Real.exp (70 * Real.log ((N : ℝ) + 1) / Real.log (Real.log ((N : ℝ) + 1))) ≤ M)
    (hX_rng : ∀ n ∈ X, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M)
    (hX_leN : ∀ n ∈ X, n ≤ N)
    (hX_cnt : ∀ n ∈ X, (X.count n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3))
    (hX_mass : 2 ≤ mass X) :
    ∃ S ≤ X, 1 - ((N : ℝ) + 1)⁻¹ < mass S ∧ mass S ≤ 1 := by
  let δ : ℝ := ((N : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  let logN : ℝ := Real.log ((N : ℝ) + 1)
  obtain ⟨hlogN_ge, hllN_ge, hM_ge_big, hM_ge_logN⟩ := dyadic_scale_bounds hN_log hM_lo
  have hlogN_pos : 0 < logN := by linarith only [hlogN_ge]
  have hM_pos : 0 < M := by linarith
  have hN_ge_M : M ≤ (N : ℝ) := by
    have hm_pos : 0 < mass X := by linarith
    obtain ⟨n, hn⟩ : ∃ n, n ∈ X := by
      by_contra! hall; have : X = 0 := Multiset.eq_zero_of_forall_notMem hall
      simp [this, mass] at hm_pos
    exact (hX_rng n hn).1.trans (by exact_mod_cast hX_leN n hn)
  -- Setup B-spline parameters: s = ⌈logN⌉₊ + 4, a = δ / (4 * s), c = 1 - δ / 2, p = c / mass X.
  let s : ℕ := ⌈logN⌉₊ + 4
  have hs_ge4 : 4 ≤ s := by dsimp only [s]; omega
  have hs_le : (s : ℝ) ≤ logN + 5 := by
    dsimp only [s]; push_cast
    linarith [Nat.ceil_lt_add_one hlogN_pos.le]
  let a : ℝ := δ / (4 * (s : ℝ))
  have ha_pos : 0 < a := by positivity
  let c : ℝ := 1 - δ / 2
  have hc_lo : (1 / 2 : ℝ) ≤ c := by
    dsimp only [c, δ]
    have : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  let p : ℝ := c / mass X
  have hp_pos : 0 < p := by positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ (by linarith)]; linarith
  have hp_le1 : p ≤ 1 := by linarith
  let T : ℝ := 4 / (2 * π * a)
  have hT_pos : 0 < T := by positivity
  have hT_eq : T = 8 * (s : ℝ) * ((N : ℝ) + 1) / π := by
    dsimp only [T, a, δ]
    field_simp [Real.pi_ne_zero]
    ring
  have hT_le_sq : 2 * T ≤ ((N : ℝ) + 1) ^ 2 := by
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have h1 : 2 * T ≤ 6 * (logN + 5) * ((N : ℝ) + 1) := by
      rw [hT_eq]
      have h1 : 16 * (s : ℝ) * ((N : ℝ) + 1) / π ≤ 6 * (s : ℝ) * ((N : ℝ) + 1) := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith only [hpi, mul_nonneg (Nat.cast_nonneg s) (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)]
      rw [show 2 * (8 * (s : ℝ) * ((N : ℝ) + 1) / π) = 16 * (s : ℝ) * ((N : ℝ) + 1) / π by ring]
      nlinarith only [h1, mul_nonneg (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity) (sub_nonneg.mpr hs_le)]
    have h2 : 6 * (logN + 5) ≤ (N : ℝ) + 1 := by
      have h3 : Real.exp logN = (N : ℝ) + 1 := Real.exp_log (by positivity)
      rw [← h3]
      have h4 := Real.sum_le_exp_of_nonneg hlogN_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h4
      nlinarith
    nlinarith
  -- Variance σ^2 = p * (1 - p) * ∑_{n ∈ X} n⁻².
  let l : List ℕ := X.toList
  have hl_coe : (l : Multiset ℕ) = X := Multiset.coe_toList X
  have hsum_inv : (l.map fun n : ℕ => (n : ℝ)⁻¹).sum = mass X := by
    change ((l : Multiset ℕ).map fun n : ℕ => (n : ℝ)⁻¹).sum = mass X
    rw [hl_coe]; rfl
  let V : ℝ := (l.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum
  have hV_bounds : mass X / (2 * M) ≤ V ∧ V ≤ mass X / M := by
    have haux : ∀ l' : List ℕ, (∀ n ∈ l', M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M) →
        (l'.map fun n : ℕ => (n : ℝ)⁻¹).sum / (2 * M) ≤ (l'.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum ∧
        (l'.map fun n : ℕ => (n : ℝ)⁻¹ ^ 2).sum ≤ (l'.map fun n : ℕ => (n : ℝ)⁻¹).sum / M := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons n l'' ih =>
        obtain ⟨hn1, hn2⟩ := hl' n (by simp)
        obtain ⟨i1, i2⟩ := ih (fun k hk => hl' k (by simp [hk]))
        simp only [List.map_cons, List.sum_cons, add_div]
        have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hn1
        have hlo : (n : ℝ)⁻¹ / (2 * M) ≤ (n : ℝ)⁻¹ ^ 2 := by
          rw [sq, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hn_pos hn2.le) (by positivity)
        have hhi : (n : ℝ)⁻¹ ^ 2 ≤ (n : ℝ)⁻¹ / M := by
          rw [sq, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hM_pos hn1) (by positivity)
        constructor <;> linarith
    have := haux l (fun n hn => hX_rng n (by rwa [← hl_coe, Multiset.mem_coe]))
    rwa [hsum_inv] at this
  let σ2 : ℝ := p * (1 - p) * V
  have hσ2_lo : (8 * M)⁻¹ ≤ σ2 := by
    have hp1p : p / 2 ≤ p * (1 - p) := by nlinarith
    have h1 : (p / 2) * (mass X / (2 * M)) ≤ σ2 :=
      mul_le_mul hp1p hV_bounds.1 (by positivity) (by positivity)
    have h2 : (p / 2) * (mass X / (2 * M)) = c / (4 * M) := by
      dsimp only [p]; field_simp [show mass X ≠ 0 by linarith]; ring
    rw [h2] at h1
    calc (8 * M)⁻¹ = (1 / 2 : ℝ) / (4 * M) := by field_simp; ring
      _ ≤ c / (4 * M) := div_le_div_of_nonneg_right hc_lo (by positivity)
      _ ≤ σ2 := h1
  have hσ2_hi : σ2 ≤ M⁻¹ := by
    have h1 : σ2 ≤ p * (mass X / M) :=
      mul_le_mul (by nlinarith : p * (1 - p) ≤ p) hV_bounds.2 (by
        exact (by positivity : (0 : ℝ) ≤ mass X / (2 * M)).trans hV_bounds.1) hp_pos.le
    have h2 : p * (mass X / M) = c / M := by
      dsimp only [p]; field_simp [show mass X ≠ 0 by linarith]
    rw [h2] at h1
    exact h1.trans (by rw [← one_div]; exact div_le_div_of_nonneg_right hc_lt1.le hM_pos.le)
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_lo
  let σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hσ2_pos.le
  have hσ_lo : (Real.sqrt (8 * M))⁻¹ ≤ σ := by
    rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hσ2_lo
  have hσ_hi : σ ≤ (Real.sqrt M)⁻¹ := by
    rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hσ2_hi
  have hM4_le_T : M / 4 ≤ T := by
    have hpi : π < 4 := Real.pi_lt_four
    have h1 : (N : ℝ) + 1 ≤ T := by
      rw [hT_eq, le_div_iff₀ Real.pi_pos]
      have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge4
      nlinarith only [hpi, hs4, show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity]
    linarith only [h1, hN_ge_M]
  have hminor : ∀ t : ℝ, M / 4 < |t| → |t| ≤ T →
      4 * mass X * logN ≤ (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum := fun t ht1 ht2 =>
    minor_arc_sum_ge hN_log hM_lo hlogN_ge hllN_ge hM_ge_big hM_ge_logN hT_le_sq hM4_le_T
      hX_rng hX_cnt hX_mass ht1 ht2
  -- Now evaluate bernSum p (bump a (2*s - 1) (· - c)) l via Fourier inversion!
  let g : ℝ → ℝ := fun t => sinc (2 * π * a * t) ^ (2 * s)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  have hg_int : MeasureTheory.Integrable g := by
    have := (sinc_pow_integrable ha_pos (by omega : 2 ≤ 2 * s)).re
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [g]; rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have hE_eq : bernSum p (fun u => bump a (2 * s - 1) (u - c)) l =
      ∫ t : ℝ, (Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
        ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)).re * g t := by
    have hfun : (fun u : ℝ => bump a (2 * s - 1) (u - c)) =
        (fun u : ℝ => ∫ t : ℝ, Real.cos (2 * π * t * (u + 0 - c)) * g t) := by
      ext u; rw [add_zero, bump_eq_integral_sinc ha_pos (by omega) (u - c)]
    rw [hfun, bernSum_cos_integral p c g hg_int l 0, zero_sub]
  -- Define ψ(t) = exp(-2π i t c) * ∏_{n ∈ l} (1 - p + p exp(2π i t / n)).
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (↑(2 * π * t * (-c)) * Complex.I) *
      ((l.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod)
  have hψ_cont : Continuous ψ := by
    dsimp only [ψ]
    have hP : ∀ l' : List ℕ, Continuous (fun t : ℝ =>
        (l'.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod) := by
      intro l'
      induction l' with
      | nil => simpa using continuous_const
      | cons k l'' ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (by fun_prop : Continuous fun t : ℝ =>
          (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (k : ℝ)⁻¹) * Complex.I)).mul ih
    exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (↑(2 * π * t * (-c)) * Complex.I)).mul (hP l)
  have hψ_norm_le : ∀ t : ℝ, ‖ψ t‖ ≤ Real.exp (-8 * p * (1 - p) * (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum) := by
    intro t
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have haux : ∀ l' : List ℕ,
        ‖(l'.map fun n : ℕ => (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I)).prod‖ ≤
          Real.exp (-8 * p * (1 - p) * (l'.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum) := by
      intro l'
      induction l' with
      | nil => simp
      | cons n l'' ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul, mul_add, Real.exp_add]
        refine mul_le_mul ?_ ih (norm_nonneg _) (Real.exp_pos _).le
        have := elem_norm_le (x := t * (n : ℝ)⁻¹) hp_pos.le hp_le1
        rwa [show (2 : ℂ) * ↑π * ↑(t * (n : ℝ)⁻¹) * Complex.I =
            ↑(2 * π * t * (n : ℝ)⁻¹) * Complex.I by push_cast; ring] at this
    exact haux l
  have hψ_norm_le1 : ∀ t : ℝ, ‖ψ t‖ ≤ 1 := fun t =>
    (hψ_norm_le t).trans (Real.exp_le_one_iff.mpr (by
      have hnn : 0 ≤ (l.map fun n : ℕ => distInt (t * (n : ℝ)⁻¹) ^ 2).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity
      have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp_pos.le (sub_nonneg.mpr hp_le1)
      nlinarith only [hp1p, hnn]))
  have hψg_int : MeasureTheory.Integrable (fun t : ℝ => (ψ t).re * g t) := by
    refine hg_int.mono' ((Complex.continuous_re.comp hψ_cont).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hg_nn t)]
    exact mul_le_of_le_one_left (hg_nn t) ((Complex.abs_re_le_norm _).trans (hψ_norm_le1 t))
  -- Split ℝ into 4 regions: |t| ≤ 2/σ, 2/σ < |t| ≤ M/4, M/4 < |t| ≤ T, T < |t|.
  let τ : ℝ := 2 / σ
  have hτ_pos : 0 < τ := by positivity
  have hsqM : (10 : ℝ) ^ 10 ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM_ge_big
    rw [show (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hτ6 : τ ≤ 6 * Real.sqrt M := by
    dsimp only [τ]; rw [div_le_iff₀ hσ_pos]
    have h8r : Real.sqrt 8 ≤ 3 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
    have h8 : Real.sqrt (8 * M) ≤ 3 * Real.sqrt M := by
      rw [Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right h8r (Real.sqrt_nonneg M)
    have hinv : (3 * Real.sqrt M)⁻¹ ≤ (Real.sqrt (8 * M))⁻¹ := inv_anti₀ (by positivity) h8
    have h2 : 6 * Real.sqrt M * (3 * Real.sqrt M)⁻¹ = 2 := by
      field_simp [show Real.sqrt M ≠ 0 by positivity]; ring
    linarith only [h2, mul_le_mul_of_nonneg_left (hinv.trans hσ_lo) (show 0 ≤ 6 * Real.sqrt M by positivity)]
  have hτ_le_M4 : τ ≤ M / 4 := by
    have hM_eq : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM_pos.le).symm
    nlinarith only [hτ6, hsqM, hM_eq]
  have hinv_σ : 1 ≤ 1 / σ := by
    rw [le_div_iff₀ hσ_pos]
    have h1 : (Real.sqrt M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hsqM])
    linarith only [hσ_hi, h1]
  -- Region 1: |t| ≤ τ (Gaussian approximation!).
  have hψ_gauss : ∀ t : ℝ, |t| ≤ τ →
      ‖ψ t - (Real.exp (-2 * π ^ 2 * σ2 * t ^ 2) : ℂ)‖ ≤ 200000 / Real.sqrt M := fun t ht =>
    psi_gauss_err hM_ge_big hX_rng hX_mass hc_lt1 rfl hp_pos hp_le1 hτ6 ht
  have hR1 : (1 / (16 * σ)) - (1 / (100 * σ)) ≤ ∫ t in Set.Icc (-τ) τ, (ψ t).re * g t :=
    region1_lower_bound hs_ge4 ha_pos rfl hM_ge_big hN_ge_M hσ_pos hσ_sq rfl hτ6 hψ_gauss hψg_int
  -- Region 2: τ < |t| ≤ M / 4 (exponential Gaussian decay!).
  have hR2 : ∫ t in {t : ℝ | τ < |t| ∧ |t| ≤ M / 4}, |(ψ t).re * g t| ≤ 1 / (100 * σ) :=
    region2_upper_bound hM_pos hX_rng hσ_pos hσ_sq rfl rfl hψ_norm_le hψg_int
  -- Region 3: M / 4 < |t| ≤ T (minor arc via hminor!).
  have hR3 : ∫ t in {t : ℝ | M / 4 < |t| ∧ |t| ≤ T}, |(ψ t).re * g t| ≤ 1 / (100 * σ) :=
    region3_upper_bound hM_ge_big hN_ge_M hX_mass hc_lo hp_pos hp_le_half rfl
      hT_pos hT_le_sq hσ_pos hinv_σ hminor hψ_norm_le hψg_int
  -- Region 4: T < |t| (B-spline Fourier tail!).
  have hR4 : ∫ t in {t : ℝ | T < |t|}, |(ψ t).re * g t| ≤ 1 / (100 * σ) :=
    region4_upper_bound hs_ge4 rfl hlogN_pos ha_pos rfl rfl hσ_pos hinv_σ hψ_norm_le1 hg_int hψg_int
  -- Combine all 4 regions: E[bump a (2s-1) (m S - c)] > 0!
  have hE_pos : 0 < bernSum p (fun u => bump a (2 * s - 1) (u - c)) l := by
    rw [hE_eq]
    exact fourier_integral_pos hτ_le_M4 hM4_le_T hσ_pos hψg_int hR1 hR2 hR3 hR4
  obtain ⟨S, hSl, hSpos⟩ := bernSum_exists_pos hp_pos.le hp_le1 l _ hE_pos
  have hSX : S ≤ X := hSl.trans_eq hl_coe
  have hsupp : |mass S - c| ≤ ((2 * s - 1 + 1 : ℕ) : ℝ) * a := by
    by_contra hgt
    push Not at hgt
    exact hSpos.ne' (bump_zero_of_gt (2 * s - 1) hgt)
  have hrad : ((2 * s - 1 + 1 : ℕ) : ℝ) * a = δ / 2 := by
    have : 2 * s - 1 + 1 = 2 * s := by omega
    rw [this]; dsimp only [a]; push_cast
    field_simp [show (s : ℝ) ≠ 0 by positivity]; ring
  rw [hrad, abs_le] at hsupp
  refine ⟨S, hSX, ?_, ?_⟩
  · -- Wait: strictly < if bump a (2s-1) (mass S - c) > 0 since bump is continuous!
    by_contra hle; push Not at hle
    have hlim : mass S - c = -(δ / 2) := by
      dsimp only [c, δ] at hsupp hle ⊢; linarith only [hsupp.1, hle]
    have hcont : Continuous (bump a (2 * s - 1)) := by
      obtain ⟨k, hk⟩ : ∃ k, 2 * s - 1 = k + 1 := ⟨2 * s - 2, by omega⟩
      rw [hk]; exact bump_continuous_of_succ ha_pos k
    have hzero : bump a (2 * s - 1) (-(δ / 2)) = 0 := by
      have htend : Filter.Tendsto (fun n : ℕ => -(δ / 2) - ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (-(δ / 2))) := by
        simpa only [sub_zero, one_div] using
          (tendsto_const_nhds (x := -(δ / 2))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := (hcont.continuousAt (x := -(δ / 2))).tendsto.comp htend
      have hfeq : (bump a (2 * s - 1) ∘ fun n : ℕ => -(δ / 2) - ((n : ℝ) + 1)⁻¹) = fun _ => 0 := by
        ext n; apply bump_zero_of_gt
        have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [hrad, abs_of_neg (by linarith only [hδ_pos, hinv_pos])]
        linarith only [hinv_pos]
      rw [hfeq] at hcomp
      exact tendsto_nhds_unique hcomp tendsto_const_nhds
    rw [hlim, hzero] at hSpos
    linarith only [hSpos]
  · dsimp only [c] at hsupp; linarith only [hsupp.2]

private lemma upper_scale_solves {N : ℕ} {C : Multiset ℕ}
    (hN_log : Real.exp 5 ≤ Real.log ((N : ℝ) + 1))
    (hmem : ∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N)
    (hns : ∀ n ∈ C, ¬ semi n)
    (hcnt : ∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p)
    (hhi : 4 * budget N ≤ mass (C.filter (fun n =>
      2 * Real.exp (70 * budget N / Real.log (budget N)) ≤ (n : ℝ)))) :
    ∃ S ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < mass S ∧ mass S ≤ 1 := by
  let L := budget N
  let M₀ := Real.exp (70 * L / Real.log L)
  let Chi : Multiset ℕ := C.filter (fun n => 2 * M₀ ≤ (n : ℝ))
  let J := Finset.range (Nat.log 2 N + 1)
  have hL_ge : Real.exp 5 ≤ L := hN_log.trans (log_add_one_le_budget N)
  have hlogL_ge : 5 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 5) hL_ge; rwa [Real.log_exp] at this
  have hlogL_pos : 0 < Real.log L := by linarith
  have hJ_card : (J.card : ℝ) ≤ 2 * L := by
    have hcard : J.card = Nat.log 2 N + 1 := Finset.card_range _
    rw [hcard]; push_cast
    have hlog2N : (Nat.log 2 N : ℝ) ≤ Real.log ((N : ℝ) + 1) / Real.log 2 := by
      have hNpos : 1 ≤ N := by
        by_contra h0; have : N = 0 := by omega
        subst this; simp at hN_log; linarith [Real.exp_pos 5]
      have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) + 1 := by
        calc (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          _ ≤ (N : ℝ) + 1 := by linarith
      have := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at this
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr this
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogN_ge : (148 : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
      calc (148 : ℝ) ≤ (2.71828 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.log ((N : ℝ) + 1) := hN_log
    have h1 : Real.log ((N : ℝ) + 1) / Real.log 2 ≤ 1.5 * Real.log ((N : ℝ) + 1) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith [log_add_one_le_budget N]
  have hcover : mass Chi ≤ ∑ j ∈ J, mass (Chi.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) := by
    have haux : ∀ X : Multiset ℕ, (∀ n ∈ X, 2 ≤ n ∧ n ≤ N) →
        mass X ≤ ∑ j ∈ J, mass (X.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) := by
      intro X hX
      induction X using Multiset.induction_on with
      | empty => simp [mass]
      | cons n X' ih =>
        obtain ⟨hn2, hnN⟩ := hX n (by simp)
        have hih := ih (fun k hk => hX k (by simp [hk]))
        let j₀ := Nat.log 2 n
        have hj₀_mem : j₀ ∈ J := by
          rw [Finset.mem_range]
          have := Nat.log_mono_right (b := 2) hnN; omega
        have hj₀_lo : 2 ^ j₀ ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hj₀_hi : n < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        rw [mass_cons]
        have hsum_step : ∑ j ∈ J, mass (X'.filter fun k => 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)) + (n : ℝ)⁻¹ ≤
            ∑ j ∈ J, mass ((n ::ₘ X').filter fun k => 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)) := by
          rw [← Finset.add_sum_erase _ _ hj₀_mem, ← Finset.add_sum_erase (s := J) _ hj₀_mem]
          have hhead : mass ((n ::ₘ X').filter fun k => 2 ^ j₀ ≤ k ∧ k < 2 ^ (j₀ + 1)) =
              (n : ℝ)⁻¹ + mass (X'.filter fun k => 2 ^ j₀ ≤ k ∧ k < 2 ^ (j₀ + 1)) := by
            rw [Multiset.filter_cons_of_pos _ ⟨hj₀_lo, hj₀_hi⟩, mass_cons]
          have hrest : ∑ j ∈ J.erase j₀, mass (X'.filter fun k => 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)) ≤
              ∑ j ∈ J.erase j₀, mass ((n ::ₘ X').filter fun k => 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)) :=
            Finset.sum_le_sum fun j _ => mass_mono (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _))
          linarith
        linarith
    exact haux Chi fun n hn => by
      have hnC := Multiset.mem_of_le (Multiset.filter_le _ _) hn
      exact ⟨(hmem n hnC).1, (hmem n hnC).2.2⟩
  have hex : ∃ j ∈ J, 2 ≤ mass (Chi.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) := by
    by_contra! hall
    have hlt : ∑ j ∈ J, mass (Chi.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) < ∑ _j ∈ J, (2 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨j, _, hj_mass⟩ := hex
  let X := Chi.filter fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)
  have hXC : X ≤ C := (Multiset.filter_le _ _).trans (Multiset.filter_le _ _)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ ∈ X := by
    by_contra! hall
    have hX0 : X = 0 := Multiset.eq_zero_of_forall_notMem hall
    have hm0 : mass X = 0 := by rw [hX0]; simp [mass]
    change 2 ≤ mass X at hj_mass
    linarith
  have hM0_le : M₀ ≤ ((2 ^ j : ℕ) : ℝ) := by
    obtain ⟨hn₀_hi, _, hn₀_lt⟩ := Multiset.mem_filter.mp hn₀
    have h2 : 2 * M₀ ≤ (n₀ : ℝ) := (Multiset.mem_filter.mp hn₀_hi).2
    have h3 : (n₀ : ℝ) < 2 * ((2 ^ j : ℕ) : ℝ) := by
      have : n₀ < 2 * 2 ^ j := by rw [← pow_succ']; exact hn₀_lt
      exact_mod_cast this
    linarith
  have hlogN_le_L : Real.log ((N : ℝ) + 1) ≤ L := log_add_one_le_budget N
  have hM_lo : Real.exp (70 * Real.log ((N : ℝ) + 1) / Real.log (Real.log ((N : ℝ) + 1))) ≤ ((2 ^ j : ℕ) : ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans hM0_le
    have hmono : MonotoneOn (fun y : ℝ => y / Real.log y) (Set.Ici (Real.exp 1)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1))
      · exact continuousOn_id.div (Real.continuousOn_log.mono fun y hy => by
          have hy' : Real.exp 1 ≤ y := Set.mem_Ici.mp hy; exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hy'))
          (fun y hy => by
            have hy' : Real.exp 1 ≤ y := Set.mem_Ici.mp hy
            have := Real.log_le_log (Real.exp_pos 1) hy'; rw [Real.log_exp] at this; linarith)
      · exact differentiableOn_id.div (Real.differentiableOn_log.mono fun y hy => by
          have hy' : Real.exp 1 ≤ y := le_of_lt (Set.mem_Ioi.mp (by rwa [interior_Ici] at hy))
          exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hy'))
          (fun y hy => by
            have hy' : Real.exp 1 ≤ y := le_of_lt (Set.mem_Ioi.mp (by rwa [interior_Ici] at hy))
            have := Real.log_le_log (Real.exp_pos 1) hy'; rw [Real.log_exp] at this; linarith)
      · intro y hy
        have hye : Real.exp 1 ≤ y := le_of_lt (by simpa using hy)
        have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hye
        have hly : 1 ≤ Real.log y := by
          have := Real.log_le_log (Real.exp_pos 1) hye; rwa [Real.log_exp] at this
        have hd : HasDerivAt (fun z : ℝ => z / Real.log z)
            ((1 * Real.log y - y * y⁻¹) / Real.log y ^ 2) y :=
          (hasDerivAt_id y).div (Real.hasDerivAt_log hy_pos.ne') (by linarith)
        rw [hd.deriv, mul_inv_cancel₀ hy_pos.ne', one_mul]
        exact div_nonneg (by linarith) (sq_nonneg _)
    have hlogN_e : Real.exp 1 ≤ Real.log ((N : ℝ) + 1) := (Real.exp_le_exp.mpr (by norm_num)).trans hN_log
    have hL_e : Real.exp 1 ≤ L := hlogN_e.trans hlogN_le_L
    have := hmono hlogN_e hL_e hlogN_le_L
    dsimp only at this
    rw [mul_div_assoc, mul_div_assoc]
    linarith only [this]
  have hX_rng : ∀ n ∈ X, ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) < 2 * ((2 ^ j : ℕ) : ℝ) := by
    intro n hn
    obtain ⟨_, h1, h2⟩ := Multiset.mem_filter.mp hn
    refine ⟨by exact_mod_cast h1, ?_⟩
    have : n < 2 * 2 ^ j := by rw [← pow_succ']; exact h2
    exact_mod_cast this
  have hX_leN : ∀ n ∈ X, n ≤ N := fun n hn => (hmem n (Multiset.mem_of_le hXC hn)).2.2
  have hX_cnt : ∀ n ∈ X, (X.count n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    intro n hn
    have hnC := Multiset.mem_of_le hXC hn
    have hnm := hmem n hnC
    have hcube := minFac_cube_le_of_not_semi hnm.1 hnm.2.1 (hns n hnC)
    have hcl : X.count n ≤ n.minFac :=
      (Multiset.count_le_of_le n hXC).trans
        (hcnt n hnC n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)).le
    have hpow : (X.count n : ℝ) ^ 3 ≤ (n : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left hcl 3).trans hcube
    have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (X.count n : ℝ) 3, ← Real.rpow_mul (by positivity)] at this
    simpa using this
  obtain ⟨S, hSX, hlo, hhi'⟩ := fourier_dyadic_solves hN_log hM_lo hX_rng hX_leN hX_cnt hj_mass
  exact ⟨S, hSX.trans hXC, hlo, hhi'⟩

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos312_erdos_312_R3_H2_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨Λ₁, hΛ₁, u1⟩ := h1
  obtain ⟨Λ₂, hΛ₂, u2⟩ := h2
  obtain ⟨Λ₃, hΛ₃, u3⟩ := h3
  let Λ : ℝ := max (max (max Λ₁ Λ₂) Λ₃) ((10 : ℝ) ^ 30)
  have hΛ_big : (10 : ℝ) ^ 30 ≤ Λ := le_max_right _ _
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ1 : Λ₁ ≤ Λ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hΛ2 : Λ₂ ≤ Λ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hΛ3 : Λ₃ ≤ Λ := (le_max_right _ _).trans (le_max_left _ _)
  let A : ℝ := 36 * Λ + 12
  refine ⟨A, by linarith, ?_⟩
  intro N C
  dsimp only
  intro hmem hns hcnt hexp hm
  change ∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N at hmem
  change ∀ n ∈ C, ¬ semi n at hns
  change ∀ B ≤ C, mass C * (cost N C - cost N B) ≤ 6 * budget N * (mass C - mass B) at hexp
  change A * budget N < mass C at hm
  let L := budget N
  have hL_ge1 : 1 ≤ L := budget_ge N
  have hL_pos : 0 < L := by linarith
  -- Step 1: expansion gives Λ-roughness, hence every n ∈ C satisfies n > Λ^3 ≥ 10^90, so log(N+1) ≥ e^5!
  obtain ⟨hrough, _, _⟩ := expansion_consequences hΛ_pos hmem hcnt hexp
    (by dsimp only [A] at hm; nlinarith : 6 * Λ * L < mass C)
  have hN_log : Real.exp 5 ≤ Real.log ((N : ℝ) + 1) := by
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ ∈ C := by
      by_contra! hall; have : C = 0 := Multiset.eq_zero_of_forall_notMem hall
      simp [this, mass] at hm; linarith [show 0 < A * L by positivity]
    have hnm := hmem n₀ hn₀
    have hp : n₀.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_gt : Λ < (n₀.minFac : ℝ) := ((hrough n₀ hn₀).2 n₀.minFac hp (Nat.minFac_dvd n₀)).1
    have hcube : n₀.minFac ^ 3 ≤ n₀ := minFac_cube_le_of_not_semi hnm.1 hnm.2.1 (hns n₀ hn₀)
    have hN_big : (10 : ℝ) ^ 90 ≤ (N : ℝ) + 1 := by
      have h1 : Λ ^ 3 ≤ (n₀.minFac : ℝ) ^ 3 := pow_le_pow_left₀ hΛ_pos.le hmin_gt.le 3
      have h2 : (n₀.minFac : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hcube.trans hnm.2.2
      have h3 : ((10 : ℝ) ^ 30) ^ 3 ≤ Λ ^ 3 := pow_le_pow_left₀ (by positivity) hΛ_big 3
      rw [show ((10 : ℝ) ^ 30) ^ 3 = (10 : ℝ) ^ 90 by norm_num] at h3
      linarith
    have hlog90 : (150 : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
      have h1 : (10 : ℝ) ^ 90 = (10 : ℝ) ^ 90 := rfl
      have h2 := Real.log_le_log (by positivity) hN_big
      rw [Real.log_pow] at h2
      have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
        have : Real.exp 2 ≤ 10 := by
          have := Real.exp_one_lt_d9
          calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 2
            _ ≤ 10 := by norm_num
        have := Real.log_le_log (Real.exp_pos 2) this; rwa [Real.log_exp] at this
      norm_num at h2
      linarith
    have he5' : Real.exp 5 ≤ 150 := by
      have he1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 5
        _ ≤ 150 := by norm_num
    linarith
  have hL_ge : Real.exp 5 ≤ L := hN_log.trans (log_add_one_le_budget N)
  -- Step 2: Upper-scale Fourier elimination.
  let M₀ := Real.exp (70 * L / Real.log L)
  let Chi : Multiset ℕ := C.filter (fun n => 2 * M₀ ≤ (n : ℝ))
  by_cases hhi : 4 * L ≤ mass Chi
  · exact upper_scale_solves hN_log hmem hns hcnt hhi
  -- Step 3: Lower-scale elimination.
  let M_lo := (L / Real.log L) ^ 3
  let Clo : Multiset ℕ := C.filter (fun n => (n : ℝ) < M_lo)
  have hlo : mass Clo ≤ 4 * L := lower_scale_mass_le hmem hns hcnt hL_ge
  let Cmid : Multiset ℕ := C.filter (fun n => M_lo ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M₀)
  have hmid_mass : (36 * Λ + 4) * L < mass Cmid := by
    have hcov : C ≤ Cmid + Clo + Chi := by
      rw [Multiset.le_iff_count]; intro n
      simp only [Multiset.count_add, Multiset.count_filter, Clo, Chi, Cmid]
      by_cases h1 : (n : ℝ) < M_lo
      · split_ifs <;> omega
      · by_cases h2 : (n : ℝ) < 2 * M₀
        · have : M_lo ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M₀ := ⟨le_of_not_gt h1, h2⟩
          simp [if_pos this]; omega
        · have : 2 * M₀ ≤ (n : ℝ) := le_of_not_gt h2
          split_ifs <;> omega
    have hsum : mass C ≤ mass Cmid + mass Clo + mass Chi := by
      have := mass_mono hcov
      rwa [mass_add, mass_add] at this
    dsimp only [A] at hm
    linarith
  -- Step 4: 3-way split of Cmid and re-extract expansion!
  let C1 : Multiset ℕ := Cmid.filter (fun n => (n : ℝ) < L ^ 10)
  let C2 : Multiset ℕ := Cmid.filter (fun n => L ^ 10 ≤ (n : ℝ) ∧ Squarefree n)
  let C3 : Multiset ℕ := Cmid.filter (fun n => L ^ 10 ≤ (n : ℝ) ∧ ¬ Squarefree n)
  have h3sum : mass Cmid ≤ mass C1 + mass C2 + mass C3 := by
    have hcov : Cmid ≤ C1 + C2 + C3 := by
      rw [Multiset.le_iff_count]; intro n
      simp only [Multiset.count_add, Multiset.count_filter, C1, C2, C3]
      by_cases h1 : (n : ℝ) < L ^ 10
      · have : ¬ (L ^ 10 ≤ (n : ℝ) ∧ Squarefree n) := fun h => not_le.mpr h1 h.1
        have : ¬ (L ^ 10 ≤ (n : ℝ) ∧ ¬ Squarefree n) := fun h => not_le.mpr h1 h.1
        split_ifs
        all_goals omega
      · by_cases h2 : Squarefree n
        · have : L ^ 10 ≤ (n : ℝ) ∧ Squarefree n := ⟨le_of_not_gt h1, h2⟩
          split_ifs <;> omega
        · have : L ^ 10 ≤ (n : ℝ) ∧ ¬ Squarefree n := ⟨le_of_not_gt h1, h2⟩
          split_ifs <;> omega
    have := mass_mono hcov
    rwa [mass_add, mass_add] at this
  have hex_branch : 12 * Λ * L < mass C1 ∨ 12 * Λ * L < mass C2 ∨ 12 * Λ * L < mass C3 := by
    by_contra! hall; linarith
  rcases hex_branch with hm1 | hm2 | hm3
  · obtain ⟨C', hC'sub, hC'm, hC'exp⟩ := extract N C1 (by nlinarith)
    have hC'C : C' ≤ C := hC'sub.trans ((Multiset.filter_le _ _).trans (Multiset.filter_le _ _))
    have hmem' : ∀ n ∈ C', 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N := fun n hn => hmem n (Multiset.mem_of_le hC'C hn)
    have hns' : ∀ n ∈ C', ¬ semi n := fun n hn => hns n (Multiset.mem_of_le hC'C hn)
    have hcnt' : ∀ n ∈ C', ∀ p, Nat.Prime p → p ∣ n → C'.count n < p :=
      fun n hn p hp hd => (Multiset.count_le_of_le n hC'C).trans_lt (hcnt n (Multiset.mem_of_le hC'C hn) p hp hd)
    have hrng' : ∀ n ∈ C', M_lo ≤ (n : ℝ) ∧ (n : ℝ) < L ^ 10 := fun n hn => by
      have h1 := Multiset.mem_filter.mp (Multiset.mem_of_le hC'sub hn)
      exact ⟨(Multiset.mem_filter.mp h1.1).2.1, h1.2⟩
    have hmass' : 6 * Λ * L < mass C' := by linarith
    obtain ⟨h1a, h1b, h1c⟩ := expansion_consequences hΛ_pos hmem' hcnt' hC'exp hmass'
    obtain ⟨S, hS, hloS, hhiS⟩ := u1 N C' hmem' hns' hrng'
      (fun n hn => ⟨hΛ1.trans_lt (h1a n hn).1, fun p hp hd => ⟨hΛ1.trans_lt ((h1a n hn).2 p hp hd).1, ((h1a n hn).2 p hp hd).2⟩⟩)
      (fun d hd hx => hΛ1.trans_lt (h1b d hd hx))
      (fun d hd hx => hΛ1.trans_lt (h1c d hd hx))
      hC'exp (by dsimp only; change 6 * Λ₁ * L < mass C'; nlinarith)
    exact ⟨S, hS.trans hC'C, hloS, hhiS⟩
  · obtain ⟨C', hC'sub, hC'm, hC'exp⟩ := extract N C2 (by nlinarith)
    have hC'C : C' ≤ C := hC'sub.trans ((Multiset.filter_le _ _).trans (Multiset.filter_le _ _))
    have hmem' : ∀ n ∈ C', 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N := fun n hn => hmem n (Multiset.mem_of_le hC'C hn)
    have hns' : ∀ n ∈ C', ¬ semi n := fun n hn => hns n (Multiset.mem_of_le hC'C hn)
    have hcnt' : ∀ n ∈ C', ∀ p, Nat.Prime p → p ∣ n → C'.count n < p :=
      fun n hn p hp hd => (Multiset.count_le_of_le n hC'C).trans_lt (hcnt n (Multiset.mem_of_le hC'C hn) p hp hd)
    have hrng' : ∀ n ∈ C', L ^ 10 ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M₀ := fun n hn => by
      have h1 := Multiset.mem_filter.mp (Multiset.mem_of_le hC'sub hn)
      exact ⟨h1.2.1, (Multiset.mem_filter.mp h1.1).2.2⟩
    have hsqf' : ∀ n ∈ C', Squarefree n := fun n hn => (Multiset.mem_filter.mp (Multiset.mem_of_le hC'sub hn)).2.2
    have hmass' : 6 * Λ * L < mass C' := by linarith
    obtain ⟨h1a, h1b, h1c⟩ := expansion_consequences hΛ_pos hmem' hcnt' hC'exp hmass'
    obtain ⟨S, hS, hloS, hhiS⟩ := u2 N C' hmem' hns' hrng' hsqf'
      (fun n hn => ⟨hΛ2.trans_lt (h1a n hn).1, fun p hp hd => ⟨hΛ2.trans_lt ((h1a n hn).2 p hp hd).1, ((h1a n hn).2 p hp hd).2⟩⟩)
      (fun d hd hx => hΛ2.trans_lt (h1b d hd hx))
      (fun d hd hx => hΛ2.trans_lt (h1c d hd hx))
      hC'exp (by dsimp only; change 6 * Λ₂ * L < mass C'; nlinarith)
    exact ⟨S, hS.trans hC'C, hloS, hhiS⟩
  · obtain ⟨C', hC'sub, hC'm, hC'exp⟩ := extract N C3 (by nlinarith)
    have hC'C : C' ≤ C := hC'sub.trans ((Multiset.filter_le _ _).trans (Multiset.filter_le _ _))
    have hmem' : ∀ n ∈ C', 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N := fun n hn => hmem n (Multiset.mem_of_le hC'C hn)
    have hns' : ∀ n ∈ C', ¬ semi n := fun n hn => hns n (Multiset.mem_of_le hC'C hn)
    have hcnt' : ∀ n ∈ C', ∀ p, Nat.Prime p → p ∣ n → C'.count n < p :=
      fun n hn p hp hd => (Multiset.count_le_of_le n hC'C).trans_lt (hcnt n (Multiset.mem_of_le hC'C hn) p hp hd)
    have hrng' : ∀ n ∈ C', L ^ 10 ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M₀ := fun n hn => by
      have h1 := Multiset.mem_filter.mp (Multiset.mem_of_le hC'sub hn)
      exact ⟨h1.2.1, (Multiset.mem_filter.mp h1.1).2.2⟩
    have hnsqf' : ∀ n ∈ C', ¬ Squarefree n := fun n hn => (Multiset.mem_filter.mp (Multiset.mem_of_le hC'sub hn)).2.2
    have hmass' : 6 * Λ * L < mass C' := by linarith
    obtain ⟨h1a, h1b, h1c⟩ := expansion_consequences hΛ_pos hmem' hcnt' hC'exp hmass'
    obtain ⟨S, hS, hloS, hhiS⟩ := u3 N C' hmem' hns' hrng' hnsqf'
      (fun n hn => ⟨hΛ3.trans_lt (h1a n hn).1, fun p hp hd => ⟨hΛ3.trans_lt ((h1a n hn).2 p hp hd).1, ((h1a n hn).2 p hp hd).2⟩⟩)
      (fun d hd hx => hΛ3.trans_lt (h1b d hd hx))
      (fun d hd hx => hΛ3.trans_lt (h1c d hd hx))
      hC'exp (by dsimp only; change 6 * Λ₃ * L < mass C'; nlinarith)
    exact ⟨S, hS.trans hC'C, hloS, hhiS⟩

end OMA.R_Erdos312_erdos_312_R3_H2_R1_H2_R1
