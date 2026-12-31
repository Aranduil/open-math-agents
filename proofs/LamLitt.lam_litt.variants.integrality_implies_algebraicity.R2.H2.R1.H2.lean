import OMAReductions.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R2_H2_R1
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-
Arithmetic integration for the Lam–Litt step R2.H2.R1.H2.
Author of the finite coefficient ring argument and Lean 4.33.1 adaptation:
Liuning Peng with OpenAI Codex.

The abelian integral proof, Eisenstein bounds and valuation ring lemmas
are adapted from constantterm/gln, commit
9924a353b78b2920c20fdf585ae0e302d6206451, under Apache-2.0.
The original module names are listed inline. Changes include flattening
dependencies, porting API calls and specializing the denominator growth
criterion to a geometric bound. No priority claim on the underlying theory.

For any primitive with coefficients in a finitely generated ring, choose N
as the product of the generator denominators. Away from N all coefficients
are integral. At primes dividing N, the extra denominator when integrating
the algebraic derivative is absorbed by a power of N. This meets the
arithmetic hypothesis in the abelian integral criterion.
-/

noncomputable section

-- PCurvature.AbelianIntegrals.PolydiscNormBounds
noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal Finset
variable {K σ ι : Type} [Field K] [NumberField K]

def NormLe (r : ℝ≥0) (f : MvPowerSeries σ K) (B : ℝ) : Prop :=
  ∀ s : Finset (σ →₀ ℕ), ∑ α ∈ s, house (coeff α f) * (r : ℝ) ^ α.degree ≤ B

namespace NormLe
variable {r : ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ}

theorem term_nonneg (r : ℝ≥0) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : 0 ≤ house (coeff α f) * (r : ℝ) ^ α.degree :=
  mul_nonneg (house_nonneg _) (by positivity)

theorem nonneg (h : NormLe r f B) : 0 ≤ B := by simpa using h ∅

theorem mono (h : NormLe r f A) (hB : A ≤ B) : NormLe r f B := fun s => (h s).trans hB

theorem term_le (h : NormLe r f B) (α : σ →₀ ℕ) : house (coeff α f) * (r : ℝ) ^ α.degree ≤ B := by simpa using h {α}

theorem house_le (h : NormLe r f B) (hr : 0 < r) (α : σ →₀ ℕ) : house (coeff α f) ≤ B * (r : ℝ)⁻¹ ^ α.degree := by
  rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
  exact h.term_le α

protected theorem monomial (β : σ →₀ ℕ) (c : K) : NormLe r (monomial β c) (house c * (r : ℝ) ^ β.degree) := fun s => by
  classical
  refine (sum_le_sum_of_subset_of_nonneg (subset_insert β s) fun _ _ _ => term_nonneg ..).trans ?_
  rw [sum_eq_single_of_mem β (mem_insert_self ..) fun α _ h => by simp [coeff_monomial_ne h, house], coeff_monomial_same]

theorem const (c : K) : NormLe r (C c : MvPowerSeries σ K) (house c) := by simpa using NormLe.monomial (r := r) (0 : σ →₀ ℕ) c

theorem one : NormLe r (1 : MvPowerSeries σ K) 1 := by simpa [house] using const (r := r) (σ := σ) (1 : K)

theorem add (hf : NormLe r f A) (hg : NormLe r g B) : NormLe r (f + g) (A + B) := fun s => by
  refine le_trans ?_ (add_le_add (hf s) (hg s))
  simp only [← sum_add_distrib, ← add_mul, map_add]
  gcongr
  exact house_add_le ..

theorem mul (hf : NormLe r f A) (hg : NormLe r g B) : NormLe r (f * g) (A * B) := fun s => by
  classical
  let t := s.biUnion fun α => antidiagonal α
  refine le_trans ?_ (mul_le_mul (hf (t.image Prod.fst)) (hg (t.image Prod.snd)) (sum_nonneg fun _ _ => term_nonneg ..) hf.nonneg)
  rw [sum_mul_sum, ← sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg subset_product fun _ _ _ => mul_nonneg (term_nonneg ..) (term_nonneg ..))
  rw [sum_biUnion fun α _ β _ h => disjoint_left.2 fun p h1 h2 => h ((mem_antidiagonal.1 h1).symm.trans (mem_antidiagonal.1 h2))]
  refine sum_le_sum fun α _ => ?_
  grw [coeff_mul, house_sum_le_sum_house, sum_mul]
  refine sum_le_sum fun p hp => ?_
  grw [house_mul_le, ← mem_antidiagonal.1 hp, map_add]
  exact le_of_eq (by ring)

theorem smul (hf : NormLe r f B) {c : K} (hc : house c ≤ A) : NormLe r (c • f) (A * B) := by
  rw [smul_eq_C_mul]
  exact ((const c).mono hc).mul hf

theorem pow (hf : NormLe r f B) : ∀ n : ℕ, NormLe r (f ^ n) (B ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

protected theorem sum {f : ι → MvPowerSeries σ K} (h : ∀ i, NormLe r (f i) B) (s : Finset ι) : NormLe r (∑ i ∈ s, f i) (#s * B) := by
  induction s using Finset.cons_induction with
  | empty => simp [NormLe, house]
  | cons i s hi ih => simpa [add_mul, add_comm] using (h i).add ih

protected theorem prod {f : ι → MvPowerSeries σ K} (h : ∀ i, NormLe r (f i) B) (s : Finset ι) : NormLe r (∏ i ∈ s, f i) (B ^ #s) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one
  | cons i s hi ih => simpa [pow_succ'] using (h i).mul ih

end NormLe
end PCurvatureTheory.Abel
end

-- PCurvature.AbelianIntegrals.ConvergentConjugates
noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal
variable {K σ : Type} [Field K] [NumberField K]

theorem summable_iff_normLe {r : ℝ≥0} {f : MvPowerSeries σ K} :
    (Summable fun α => house (coeff α f) * (r : ℝ) ^ α.degree) ↔ ∃ B, NormLe r f B :=
  ⟨fun h => ⟨_, fun s => h.sum_le_tsum s fun _ _ => NormLe.term_nonneg ..⟩, fun ⟨_, h⟩ => summable_of_sum_le (NormLe.term_nonneg r f) h⟩

def conv (r : ℝ≥0) : Subalgebra K (MvPowerSeries σ K) where
  carrier := {f | Summable fun α => house (coeff α f) * (r : ℝ) ^ α.degree}
  mul_mem' := by
    simp only [summable_iff_normLe]
    exact fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.mul hg⟩
  add_mem' := by
    simp only [summable_iff_normLe]
    exact fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.add hg⟩
  algebraMap_mem' c := summable_iff_normLe.2 ⟨_, .const c⟩

def mero (r : ℝ≥0) : Subalgebra K (MvPowerSeries σ K) where
  carrier := {f | ∃ d ∈ conv (K := K) (σ := σ) r, d ≠ 0 ∧ d * f ∈ conv r}
  mul_mem' := by
    rintro f g ⟨d, hd, d0, hf⟩ ⟨e, he, e0, hg⟩
    exact ⟨d * e, mul_mem hd he, mul_ne_zero d0 e0, by rw [mul_mul_mul_comm]; exact mul_mem hf hg⟩
  add_mem' := by
    rintro f g ⟨d, hd, d0, hf⟩ ⟨e, he, e0, hg⟩
    exact ⟨d * e, mul_mem hd he, mul_ne_zero d0 e0, by convert add_mem (mul_mem he hf) (mul_mem hd hg) using 1; ring⟩
  algebraMap_mem' c := ⟨1, one_mem _, one_ne_zero, by simp⟩

variable {r : ℝ≥0} {f d : MvPowerSeries σ K}

theorem mem_conv_iff_normLe : f ∈ conv r ↔ ∃ B, NormLe r f B := summable_iff_normLe

theorem conv_le_mero : conv (K := K) (σ := σ) r ≤ mero r := fun f h => ⟨1, one_mem _, one_ne_zero, by rwa [one_mul]⟩

theorem conv_anti {s : ℝ≥0} (h : s ≤ r) : conv (K := K) (σ := σ) r ≤ conv s := fun f hf =>
  Summable.of_nonneg_of_le (NormLe.term_nonneg s f) (fun α => mul_le_mul_of_nonneg_left (by gcongr) (house_nonneg _)) hf

theorem X_mem_conv (i : σ) : X i ∈ conv (K := K) r := mem_conv_iff_normLe.2 ⟨_, .monomial _ 1⟩

theorem mem_mero_of_mul (hd : d ∈ mero r) (h0 : d ≠ 0) (h : d * f ∈ mero r) : f ∈ mero r := by
  obtain ⟨a, ha, a0, hd⟩ := hd
  obtain ⟨b, hb, b0, h⟩ := h
  exact ⟨b * (a * d), mul_mem hb hd, mul_ne_zero b0 (mul_ne_zero a0 h0), by convert mul_mem ha h using 1; ring⟩

theorem exists_house_le (h : f ∈ conv r) : ∃ C, ∀ α, house (coeff α f) * (r : ℝ) ^ α.degree ≤ C :=
  (mem_conv_iff_normLe.1 h).imp fun _ h => h.term_le

open Finset in
theorem sum_half_pow_degree_le [Fintype σ] (s : Finset (σ →₀ ℕ)) : ∑ α ∈ s, (1 / 2 : ℝ) ^ α.degree ≤ 2 ^ Fintype.card σ := by
  classical
  calc _ = ∑ α ∈ s.image (⇑), ∏ i, (1 / 2 : ℝ) ^ α i := by
        rw [sum_image fun _ _ _ _ h => DFunLike.coe_injective h]
        simp only [prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ ∑ α ∈ Fintype.piFinset fun _ : σ => range (s.sup (·.degree) + 1), ∏ i, (1 / 2 : ℝ) ^ α i :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun α h => Fintype.mem_piFinset.2 fun i =>
        mem_range_succ_iff.2 ((Finsupp.le_degree i α).trans (le_sup h))) (by intros; positivity)
    _ ≤ _ := by grw [← prod_univ_sum _ fun _ n => (1 / 2 : ℝ) ^ n, prod_const, sum_geometric_two_le, card_univ]

theorem exists_mem_conv [Finite σ] {C : ℝ} (h : ∀ α, house (coeff α f) ≤ C ^ (α.degree + 1)) : ∃ r > 0, f ∈ conv r := by
  have := Fintype.ofFinite σ
  have hC : 0 ≤ C := by simpa using (house_nonneg _).trans (h 0)
  obtain ⟨r, hr, h2⟩ := exists_pos_mul_lt one_half_pos C
  lift r to ℝ≥0 using hr.le
  refine ⟨r, hr, mem_conv_iff_normLe.2 ⟨C * 2 ^ Fintype.card σ, fun s => ?_⟩⟩
  grw [← sum_half_pow_degree_le s, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  grw [h, ← h2]
  exact le_of_eq (by ring)

theorem exists_inv_mem_conv [Fintype σ] : ∃ r > 0, (1 - ∑ i, X i : MvPowerSeries σ K)⁻¹ ∈ conv r := by
  classical
  have e := MvPowerSeries.mul_inv_cancel (1 - ∑ i, X i : MvPowerSeries σ K) (by simp)
  generalize (1 - ∑ i, X i : MvPowerSeries σ K)⁻¹ = f at e ⊢
  rw [sub_mul, one_mul, sub_eq_iff_eq_add, Finset.sum_mul] at e
  suffices ∀ n (α : σ →₀ ℕ), α.degree < n → house (coeff α f) ≤ (1 + Fintype.card σ : ℝ) ^ n from
    exists_mem_conv fun α => this _ α (lt_add_one _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro α hα
    rw [e, map_add, map_sum, pow_succ', add_mul, one_mul, ← nsmul_eq_mul]
    grw [house_add_le, house_sum_le_sum_house]
    refine add_le_add (le_trans ?_ (one_le_pow₀ (by simp))) (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
    · rw [coeff_one]; split_ifs <;> simp [house]
    rw [X, coeff_monomial_mul, one_mul]
    split_ifs with h
    · obtain ⟨β, rfl⟩ := exists_add_of_le h
      exact ih _ (by simp at hα ⊢; omega)
    · rw [house, map_zero, norm_zero]; positivity

theorem exists_common_den {ι : Type} [Fintype ι] {v : ι → MvPowerSeries σ K} (h : ∀ i, v i ∈ mero r) :
    ∃ d ∈ conv r, d ≠ 0 ∧ ∀ i, d * v i ∈ conv r := by
  classical
  choose d hd h0 h using h
  refine ⟨∏ i, d i, prod_mem fun i _ => hd i, Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact mul_mem (prod_mem fun i _ => hd i) (h i)

end PCurvatureTheory.Abel
end

-- PCurvature.AbelianIntegrals.LowestTerms
noncomputable section
namespace PCurvatureTheory.Abel.Lowest
open MvPowerSeries Finset
variable {K σ : Type} [Field K] {f g : MvPowerSeries σ K} {α β : σ →₀ ℕ}

section
variable {o : MonomialOrder σ}

def From (o : MonomialOrder σ) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : Prop := ∀ β, coeff β f ≠ 0 → o.toSyn α ≤ o.toSyn β

theorem exists_from (o : MonomialOrder σ) (h : f ≠ 0) : ∃ α, coeff α f ≠ 0 ∧ From o f α := by
  obtain ⟨α, h⟩ := exists_minimalFor_of_wellFoundedLT (fun α => coeff α f ≠ 0) o.toSyn ((ne_zero_iff_exists_coeff_ne_zero f).1 h)
  exact ⟨α, h.1, fun β hβ => (le_total _ _).elim id (h.2 hβ)⟩

theorem From.mul (hf : From o f α) (hg : From o g β) : From o (f * g) (α + β) := fun γ h => by
  classical
  rw [coeff_mul] at h
  obtain ⟨p, hp, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← mem_antidiagonal.1 hp, map_add, map_add]
  exact add_le_add (hf _ (left_ne_zero_of_mul h)) (hg _ (right_ne_zero_of_mul h))

theorem From.coeff_mul (hf : From o f α) (hg : From o g β) : coeff (α + β) (f * g) = coeff α f * coeff β g := by
  classical
  rw [MvPowerSeries.coeff_mul, sum_eq_single_of_mem (α, β) (by simp)]
  intro p hp hne
  contrapose! hne
  have := (add_eq_add_iff_eq_and_eq (hf _ (left_ne_zero_of_mul hne)) (hg _ (right_ne_zero_of_mul hne))).1
    (by rw [← map_add, ← map_add, mem_antidiagonal.1 hp])
  exact Prod.ext (o.toSyn.injective this.1.symm) (o.toSyn.injective this.2.symm)

end

theorem exists_coeff_pow_mul [Finite σ] (hf : f ≠ 0) : ∃ γ, coeff γ f ≠ 0 ∧ ∀ (g : MvPowerSeries σ K) β, coeff β g ≠ 0 →
    ∃ α : σ →₀ ℕ, α.degree ≤ β.degree ∧ coeff α g ≠ 0 ∧ ∀ k : ℕ, coeff (k • γ + α) (f ^ k * g) = coeff γ f ^ k * coeff α g := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT σ
  obtain ⟨γ, h0, hγ⟩ := exists_from .degLex hf
  refine ⟨γ, h0, fun g β hβ => ?_⟩
  obtain ⟨α, h1, hα⟩ := exists_from (f := g) .degLex (by rintro rfl; simp at hβ)
  refine ⟨α, Finsupp.DegLex.monotone_degree (hα β hβ), h1, fun k => And.right (a := From .degLex (f ^ k * g) (k • γ + α)) ?_⟩
  induction k with
  | zero => simpa using hα
  | succ k ih =>
    simp only [succ_nsmul', pow_succ', add_assoc, mul_assoc]
    exact ⟨hγ.mul ih.1, by rw [hγ.coeff_mul ih.1, ih.2]⟩

def Near (c : K) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : Prop :=
  ∀ β : σ →₀ ℕ, β.degree ≤ α.degree → coeff β f = coeff β (monomial α (c ^ α.degree))

variable {c : K}

theorem Near.one : Near c (1 : MvPowerSeries σ K) 0 := fun β _ => by simp

theorem Near.mul (hf : Near c f α) (hg : Near c g β) : Near c (f * g) (α + β) := fun γ h => by
  classical
  rw [map_add, pow_add, ← monomial_mul_monomial, coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, map_add, map_add] at h
  by_cases h1 : p.1.degree < α.degree
  · rw [hf _ h1.le, coeff_monomial_ne (ne_of_apply_ne _ h1.ne), zero_mul, zero_mul]
  by_cases h2 : p.2.degree < β.degree
  · rw [hg _ h2.le, coeff_monomial_ne (ne_of_apply_ne _ h2.ne), mul_zero, mul_zero]
  rw [hf _ (by omega), hg _ (by omega)]

theorem Near.pow (hf : Near c f α) : ∀ n : ℕ, Near c (f ^ n) (n • α)
  | 0 => by simpa using Near.one
  | n + 1 => by simpa only [pow_succ, succ_nsmul] using (hf.pow n).mul hf

variable [Finite σ] {μ : σ → MvPowerSeries σ K} (hμ : ∀ i, 2 ≤ (μ i - c • X i).order)
include hμ

theorem hasSubst : HasSubst μ := hasSubst_of_constantCoeff_zero fun i => by
  simpa using coeff_of_lt_order (d := 0) (lt_of_lt_of_le (by simp) (hμ i))

theorem coeff_subst_of_le (h : α.degree ≤ f.order) : coeff α (subst μ f) = c ^ α.degree * coeff α f := by
  have h1 (i) : Near c (μ i) (.single i 1) := fun β hβ => by
    rw [Finsupp.degree_single] at hβ ⊢
    have := coeff_of_lt_order (d := β) (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hβ) (hμ i))
    rw [map_sub, sub_eq_zero] at this
    rw [this, X, ← map_smul, smul_eq_mul, mul_one, pow_one]
  have h2 (β : σ →₀ ℕ) : Near c (β.prod fun i n => μ i ^ n) β := by
    induction β using Finsupp.induction_linear with
    | zero => simpa using Near.one
    | add a b ha hb => rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add])]; exact ha.mul hb
    | single i n => simpa using (h1 i).pow n
  rw [coeff_subst (hasSubst hμ), finsum_eq_single _ α, h2 α α le_rfl, coeff_monomial_same, smul_eq_mul, mul_comm]
  intro β hβ
  by_cases h0 : coeff β f = 0
  · rw [h0, zero_smul]
  rw [h2 β α (by exact_mod_cast h.trans (order_le h0)), coeff_monomial_ne hβ.symm, smul_zero]

end PCurvatureTheory.Abel.Lowest
end

-- PCurvature.AbelianIntegrals.AuxiliaryFunction
noncomputable section
namespace PCurvatureTheory.Abel.Auxiliary
open MvPowerSeries NumberField NNReal
open Fintype (card)
variable {K σ ι : Type} [Field K] [Fintype ι] {r : ℝ≥0} {v : ι → MvPowerSeries σ K} {N : ℕ} {D : ℕ → ℕ}

open scoped Classical in
def aux (v : ι → MvPowerSeries σ K) (ξ : (ι → Fin N) → K) : MvPowerSeries σ K := ∑ e, ξ e • ∏ i, v i ^ (e i : ℕ)

theorem aux_ne_zero (h : AlgebraicIndependent K v) {ξ : (ι → Fin N) → K} (h0 : ξ ≠ 0) : aux v ξ ≠ 0 := fun e => by
  classical
  have := ((MvPolynomial.basisMonomials ι K).linearIndependent.map_injOn (MvPolynomial.aeval v).toLinearMap (Function.Injective.injOn h)).comp
    (fun e : ι → Fin N => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) ((Equiv.injective _).comp Fin.val_injective.comp_left)
  exact h0 (funext (Fintype.linearIndependent_iff.1 this ξ (by simpa [aux, MvPolynomial.aeval_monomial] using e)))

def Den (D : ℕ → ℕ) (f : MvPowerSeries σ K) : Prop := ∀ α, IsIntegral ℤ (D α.degree * coeff α f)

theorem den_monomial (β : σ →₀ ℕ) : Den D (monomial β (1 : K)) := fun α => by
  classical
  rw [coeff_monomial]
  split_ifs
  exacts [(isIntegral_natCast _).mul isIntegral_one, (isIntegral_natCast _).mul isIntegral_zero]

theorem den_prod (hmul : ∀ m n, D m * D n ∣ D (m + n)) (h : ∀ i, Den D (v i)) (e : ι → ℕ) : Den D (∏ i, v i ^ e i) := by
  classical
  let S : Submonoid (MvPowerSeries σ K) := ⟨⟨{f | Den D f}, fun {f g} hf hg α => by
    rw [coeff_mul, Finset.mul_sum]
    refine .sum _ fun p hp => ?_
    obtain ⟨k, hk⟩ := hmul p.1.degree p.2.degree
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add, hk]
    convert ((hf p.1).mul (hg p.2)).mul (isIntegral_natCast k) using 1 <;> try rfl
    push_cast; ring⟩, den_monomial 0⟩
  exact S.prod_mem fun i _ => S.pow_mem (h i) _

theorem den_aux (h : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i)) {ξ : (ι → Fin N) → K} (hξ : ∀ e, IsIntegral ℤ (ξ e)) : Den D (aux v ξ) := fun α => by
  simp only [aux, map_sum, Finset.mul_sum, coeff_smul, mul_left_comm _ (ξ _)]
  exact .sum _ fun e _ => (hξ e).mul (h _ α)

theorem card_le (N n : ℕ) : (N : ℝ) ^ n ≤ (2 ^ n) ^ N := by
  rw [pow_right_comm]; gcongr; exact_mod_cast N.lt_two_pow_self.le

variable [NumberField K]

variable (K) in
theorem siegel : ∃ c : ℝ, 1 ≤ c ∧ ∀ (α β : Type) [Fintype α] [Nonempty α] [Fintype β] (a : α → β → K) (A : ℝ), 2 * card α ≤ card β → 1 ≤ A →
    (∀ k l, IsIntegral ℤ (a k l)) → (∀ k l, house (a k l) ≤ A) →
    ∃ ξ : β → K, ξ ≠ 0 ∧ (∀ l, IsIntegral ℤ (ξ l)) ∧ (∀ l, house (ξ l) ≤ c * card β * A) ∧ ∀ k, ∑ l, a k l * ξ l = 0 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Nonempty α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ), a ≠ 0 → card α < card β →
      (∀ k l, house (a k l : K) ≤ A) → ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
        ∀ l, house (ξ l).1 ≤ c * (c * card β * A) ^ ((card α : ℝ) / (card β - card α)) :=
    ⟨_, fun α β _ _ _ a A ha h hA => house.exists_ne_zero_int_vec_house_le K a ha Fintype.card_pos h rfl hA rfl⟩
  obtain ⟨b, b1, hb⟩ := exists_ge_ge 1 |c|
  refine ⟨b * b, by bound, fun α β _ _ _ a A h A1 hi hA => ?_⟩
  have p0 : 0 < card α := Fintype.card_pos
  have q1 : (1 : ℝ) ≤ card β := by norm_cast; omega
  have h1 : 1 ≤ b * card β * A := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b1 q1) A1
  rw [show b * b * card β * A = b * (b * card β * A) by ring]
  obtain rfl | ha := eq_or_ne a 0
  · have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
    exact ⟨1, one_ne_zero, fun _ => isIntegral_one, fun _ => by simpa [house] using one_le_mul_of_one_le_of_one_le b1 h1, by simp⟩
  obtain ⟨ξ, h0, e, hξ⟩ := hc α β (fun k l => ⟨a k l, hi k l⟩) A (fun e => ha (funext₂ fun k l => congr(($e k l).1))) (by omega) hA
  refine ⟨fun l => ξ l, by simpa [funext_iff] using h0, fun l => (ξ l).2, fun l => (hξ l).trans ((le_abs_self _).trans ?_), fun k => ?_⟩
  · have : (2 : ℝ) * card α ≤ card β := by exact_mod_cast h
    have : (0 : ℝ) < card β - card α := by linarith
    grw [abs_mul, Real.abs_rpow_le_abs_rpow, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (zero_le_one.trans A1), hb, hb]
    gcongr b * ?_
    exact Real.rpow_le_self_of_one_le h1 ((div_le_one this).2 (by linarith))
  · have := congr(algebraMap (𝓞 K) K ($e k))
    simp only [Matrix.mulVec, dotProduct, map_sum] at this
    exact this

theorem exists_normLe_prod {d : MvPowerSeries σ K} (hd : d ∈ conv r) (h : ∀ i, d * v i ∈ conv r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N (e : ι → Fin N), NormLe r (d ^ (N * card ι) * ∏ i, v i ^ (e i : ℕ)) (B ^ N) := by
  have ev {f : MvPowerSeries σ K} (hf : f ∈ conv r) : ∀ᶠ B in .atTop, NormLe r f B :=
    Filter.eventually_atTop.2 ((mem_conv_iff_normLe.1 hf).imp fun _ h _ => h.mono)
  obtain ⟨B, B1, hd, h⟩ := ((Filter.eventually_ge_atTop 1).and ((ev hd).and (Filter.eventually_all.2 fun i => ev (h i)))).exists
  refine ⟨B ^ card ι, one_le_pow₀ B1, fun N e => ?_⟩
  have key (i : ι) : NormLe r (d ^ N * v i ^ (e i : ℕ)) (B ^ N) := by
    simpa only [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (e i).2.le] using (hd.pow (N - e i)).mul ((h i).pow (e i))
  simpa [Finset.prod_mul_distrib, pow_mul, pow_right_comm B N] using NormLe.prod key .univ

variable [Fintype σ]

theorem exists_aux (hr : 0 < r) (hc : ∀ i, v i ∈ conv r) {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n) (hv : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N W, 0 < W → N ≤ W → 2 * W ^ card σ ≤ N ^ card ι →
      ∃ ξ : (ι → Fin N) → K, ξ ≠ 0 ∧ (∀ e, IsIntegral ℤ (ξ e)) ∧ (∀ e, house (ξ e) ≤ A ^ W) ∧ W ≤ (aux v ξ).order := by
  classical
  obtain ⟨c, c1, hs⟩ := siegel K
  obtain ⟨B, B1, hB⟩ := exists_normLe_prod (v := v) (one_mem (conv r)) (by simpa)
  obtain ⟨R, R1, hR⟩ := exists_ge_ge 1 (C * (r : ℝ)⁻¹)
  simp only [one_pow, one_mul] at hB
  have one {a b : ℝ} : 1 ≤ a → 1 ≤ b → 1 ≤ a * b := one_le_mul_of_one_le_of_one_le
  have h2 : (1 : ℝ) ≤ 2 ^ card ι := one_le_pow₀ one_le_two
  refine ⟨c * 2 ^ card ι * (B * R), one (one c1 h2) (one B1 R1), fun N W W0 hN hW => ?_⟩
  let E := {α : σ →₀ ℕ // α.degree < W}
  have inj : Function.Injective fun (α : E) i => (⟨α.1 i, (Finsupp.le_degree ..).trans_lt α.2⟩ : Fin W) :=
    fun α β e => Subtype.ext (Finsupp.ext fun i => congr(($e i).1))
  have := Fintype.ofInjective _ inj
  have : Nonempty E := ⟨0, W0⟩
  obtain ⟨ξ, h0, hi, hξ, e⟩ := hs E (ι → Fin N) (fun α e => D α.1.degree * coeff α.1 (∏ i, v i ^ (e i : ℕ))) ((B * R) ^ W)
    (by grw [Fintype.card_le_of_injective _ inj]; simpa) (one_le_pow₀ (one B1 R1)) (fun α e => hv _ _) fun ⟨α, hα⟩ e => by
      calc _ ≤ B ^ N * (C * (r : ℝ)⁻¹) ^ α.degree := by
            grw [house_nat_mul, (hB N e).house_le hr, (hD _).2]; exact le_of_eq (by push_cast; ring)
        _ ≤ _ := by grw [hR, mul_pow]; gcongr
  refine ⟨ξ, h0, hi, fun e => (hξ e).trans ?_, nat_le_order fun α hα => ?_⟩
  · grw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_le, mul_pow (c * _), mul_pow c]
    gcongr
    exact le_self_pow₀ c1 W0.ne'
  · simpa [aux, mul_assoc, ← Finset.mul_sum, (hD _).1.ne', mul_comm (ξ _)] using e ⟨α, hα⟩

theorem exists_upper (hr : 0 < r) {c : K} (c0 : c ≠ 0) {μ : σ → MvPowerSeries σ K} (hμ : ∀ i, 2 ≤ (μ i - c • X i).order)
    (h : ∀ i, subst μ (v i) ∈ mero r) : ∃ E : ℝ, 0 ≤ E ∧ ∀ N (ξ : (ι → Fin N) → K) (H : ℝ), 0 ≤ H → (∀ e, house (ξ e) ≤ H) → aux v ξ ≠ 0 →
      ∃ α, coeff α (aux v ξ) ≠ 0 ∧ house (c ^ α.degree * coeff α (aux v ξ)) ≤ E ^ N * H * (r : ℝ)⁻¹ ^ α.degree := by
  classical
  obtain ⟨d, hd, d0, h⟩ := exists_common_den h
  obtain ⟨B, B1, hB⟩ := exists_normLe_prod hd h
  obtain ⟨γ, γ0, hγ⟩ := Lowest.exists_coeff_pow_mul d0
  have := house_nonneg (coeff γ d)⁻¹
  refine ⟨(house (coeff γ d)⁻¹ * (r : ℝ)⁻¹ ^ γ.degree) ^ card ι * 2 ^ card ι * B, by positivity, fun N ξ H H0 hξ h0 => ?_⟩
  obtain ⟨β, β0, hβ⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.1 h0)
  obtain ⟨α, hα, α0, e⟩ := hγ (subst μ (aux v ξ)) β (by simp [Lowest.coeff_subst_of_le hμ hβ.le, c0, β0])
  rw [Lowest.coeff_subst_of_le hμ (hβ ▸ Nat.cast_le.2 hα)] at α0 e
  refine ⟨α, right_ne_zero_of_mul α0, ?_⟩
  have hn : NormLe r (d ^ (N * card ι) * subst μ (aux v ξ)) (N ^ card ι * (H * B ^ N)) := by
    have := NormLe.sum (fun e => (hB N e).smul (hξ e)) .univ
    simp only [← substAlgHom_apply (Lowest.hasSubst hμ), aux, map_sum, map_smul, map_prod, map_pow] at this ⊢
    simpa [Finset.mul_sum] using this
  rw [← inv_mul_cancel_left₀ (pow_ne_zero (N * card ι) γ0) (c ^ _ * _), ← e, ← inv_pow]
  grw [house_mul_le, house_pow_le, hn.house_le hr, card_le, map_add, map_nsmul, smul_eq_mul]
  · exact le_of_eq (by ring)
  · exact house_nonneg _

theorem not_algebraicIndependent (hι : card ι = card σ + 1) (hr : 0 < r) (hc : ∀ i, v i ∈ conv r) {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n)
    (hv : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i))
    (h : ∀ m : ℕ, 0 < m → ∃ μ : σ → MvPowerSeries σ K, (∀ i, 2 ≤ (μ i + m • X i).order) ∧ ∀ i, subst μ (v i) ∈ mero r) :
    ¬AlgebraicIndependent K v := fun ind => by
  obtain ⟨A, A1, hA⟩ := exists_aux hr hc hD hv
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (C * A * (r : ℝ)⁻¹))
  have m0 : 0 < m := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hm)
  obtain ⟨μ, hμ, h⟩ := h m m0
  obtain ⟨E, E0, hE⟩ := exists_upper hr (c := -(m : K)) (by simp [m0.ne']) (by simpa only [neg_smul, sub_neg_eq_add, Nat.cast_smul_eq_nsmul]) h
  obtain ⟨t, t2, ht⟩ := ((Filter.eventually_ge_atTop 2).and
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (E ^ 2))).exists
  obtain ⟨ξ, h0, hi, hξ, hW⟩ := hA (2 * t ^ card σ) (t * t ^ card σ) (by positivity) (by gcongr) (by
    rw [hι, ← pow_succ', mul_pow, pow_right_comm]; gcongr; exact le_self_pow₀ one_le_two (by simp))
  obtain ⟨α, α0, hα⟩ := hE _ ξ _ (by positivity) hξ (aux_ne_zero ind h0)
  replace hW : t * t ^ card σ ≤ α.degree := Nat.cast_le.1 (hW.trans (order_le α0))
  have low := one_le_house_of_isIntegral (den_aux hv hi α) (by simp [(hD _).1.ne', α0])
  generalize α.degree = w, coeff α (aux v ξ) = x at *
  have e : house ((-m) ^ w * x) = m ^ w * house x := by
    rw [← Nat.cast_pow, ← house_nat_mul, neg_pow]
    obtain e | e := neg_one_pow_eq_or K w <;> simp [e, house]
  refine (pow_lt_pow_left₀ ht (by positivity) (n := t ^ card σ) (by positivity)).not_ge
    (le_of_mul_le_mul_right (a := (m : ℝ) ^ w) ?_ (by positivity))
  rw [← pow_mul, ← pow_mul]
  calc _ ≤ 2 ^ w * m ^ w * house (D w * x) := by grw [← low, mul_one, pow_le_pow_right₀ one_le_two hW]
    _ = 2 ^ w * D w * house ((-m) ^ w * x) := by rw [e, house_nat_mul]; ring
    _ ≤ _ := by grw [hα, (hD w).2, pow_le_pow_right₀ A1 hW, ← hm]; exact le_of_eq (by push_cast; ring)

end PCurvatureTheory.Abel.Auxiliary
end

-- PCurvature.AbelianIntegrals.CoefficientSeries
noncomputable section
namespace PCurvatureTheory.Abel.Slice
open MvPowerSeries Finset
variable {K σ : Type} [Field K] {i : σ} {γ : σ →₀ ℕ} {f : MvPowerSeries σ K}

def slice (i : σ) (γ : σ →₀ ℕ) : MvPowerSeries σ K →+ PowerSeries K :=
  .mk' (fun f => .mk fun n => coeff (γ + .single i n) f) fun f g => by ext; simp

@[simp] theorem coeff_slice (n : ℕ) : (slice i γ f).coeff n = coeff (γ + .single i n) f := by simp [slice]

theorem slice_mul (hγ : γ i = 0) (h : ∀ α, coeff α f ≠ 0 → α.erase i ≤ γ → γ ≤ α.erase i) (g : MvPowerSeries σ K) :
    slice i γ (f * g) = slice i γ f * slice i 0 g := by
  classical
  ext n
  rw [coeff_slice, coeff_mul, PowerSeries.coeff_mul]
  refine (sum_of_injOn (fun p : ℕ × ℕ => (γ + .single i p.1, .single i p.2)) (fun p _ q _ e => ?_) (fun p hp => ?_)
    (fun p hp hn => ?_) (by simp)).symm
  · simpa [(Finsupp.single_injective i).eq_iff, Prod.ext_iff] using e
  · simp [← mem_antidiagonal.1 hp, add_assoc]
  contrapose! hn
  have e (j) : p.1 j + p.2 j = γ j + if i = j then n else 0 := by
    simpa [Finsupp.single_apply] using congr($(mem_antidiagonal.1 hp) j)
  have := h _ (left_ne_zero_of_mul hn)
  simp only [Finsupp.le_def, Finsupp.erase_apply] at this
  replace := this fun j => by have := e j; grind
  refine ⟨(p.1 i, p.2 i), by simpa [hγ] using e i, ?_⟩
  ext j <;> have := this j <;> have := e j <;> simp only [Finsupp.add_apply, Finsupp.single_apply] <;> grind

theorem slice_pow (f : MvPowerSeries σ K) : ∀ n : ℕ, slice i 0 (f ^ n) = slice i 0 f ^ n
  | 0 => by classical ext; simp [coeff_one]
  | n + 1 => by rw [pow_succ, slice_mul rfl (by simp), slice_pow f n, pow_succ]

theorem exists_polynomial (i : σ) (γ : σ →₀ ℕ) (p : MvPolynomial σ K) : ∃ q : Polynomial K, q = slice i γ (p : MvPowerSeries σ K) := by
  refine ⟨PowerSeries.trunc (p.degreeOf i + 1) (slice i γ (p : MvPowerSeries σ K)), PowerSeries.ext fun n => ?_⟩
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left_iff, eq_comm, not_imp_comm, coeff_slice]
  intro h
  have := MvPolynomial.monomial_le_degreeOf i (f := p) (MvPolynomial.mem_support_iff.2 h)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

end PCurvatureTheory.Abel.Slice
end

-- PCurvature.AbelianIntegrals.ChudnovskyCriterion
noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal
variable {K σ : Type} [Field K] [NumberField K] [Fintype σ] {U : MvPowerSeries σ K}

theorem isAlgebraic_of_expanding [Nonempty σ] {r : ℝ≥0} (hr : 0 < r) (hc : U ∈ conv r) {D : ℕ → ℕ} {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n)
    (hmul : ∀ m n, D m * D n ∣ D (m + n)) (hU : ∀ α, IsIntegral ℤ (D α.degree * coeff α U))
    (h : ∀ m : ℕ, 0 < m → ∃ μ : σ → MvPowerSeries σ K, (∀ i, 2 ≤ (μ i + m • X i).order) ∧ (∀ i, μ i ∈ mero r) ∧ subst μ U ∈ mero r) :
    IsAlgebraic (MvPolynomial σ K) U := by
  by_contra ht
  refine Auxiliary.not_algebraicIndependent (v := fun i : Option σ => i.elim U X) Fintype.card_option hr (Option.rec hc X_mem_conv) hD
    (Auxiliary.den_prod hmul (Option.rec hU fun _ => Auxiliary.den_monomial _)) (fun m hm => ?_) ?_
  · obtain ⟨μ, h1, h2, h3⟩ := h m hm
    have := Lowest.hasSubst (μ := μ) (c := -(m : K)) (by simpa only [neg_smul, sub_neg_eq_add, Nat.cast_smul_eq_nsmul])
    exact ⟨μ, h1, Option.rec h3 fun i => by simpa [subst_X this] using h2 i⟩
  have : (MvPolynomial.aeval (R := K) fun i : Option σ => i.elim U X).toRingHom =
      ((Polynomial.aeval (R := MvPolynomial σ K) U).toRingHom.comp (MvPolynomial.optionEquivLeft K σ).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (Option.rec ?_ fun i => ?_) <;> simp [algebraMap_apply', MvPowerSeries.algebraMap_apply]
  change Function.Injective (MvPolynomial.aeval (R := K) fun i : Option σ => i.elim U X).toRingHom
  rw [this]
  exact (transcendental_iff_injective.1 ht).comp (MvPolynomial.optionEquivLeft K σ).injective

theorem isAlgebraic_axis (h : IsAlgebraic (MvPolynomial σ K) U) (i : σ) :
    IsAlgebraic (Polynomial K) (PowerSeries.mk fun n => coeff (Finsupp.single i n) U) := by
  obtain ⟨P, P0, hP⟩ := h
  obtain ⟨⟨k, α⟩, h0, hα⟩ := exists_minimalFor_of_wellFoundedLT (fun p : ℕ × (σ →₀ ℕ) => coeff p.2 (P.coeff p.1 : MvPowerSeries σ K) ≠ 0)
    (·.2.erase i) (let ⟨α, h⟩ := MvPolynomial.ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 P0); ⟨(_, α), h⟩)
  choose q hq using fun k => Slice.exists_polynomial i (α.erase i) (P.coeff k)
  refine ⟨∑ k ∈ P.support, .monomial k (q k), fun e => h0 ?_, ?_⟩
  · have : P.coeff k ≠ 0 := fun e => by simp [e] at h0
    have : q k = 0 := by simpa [Polynomial.coeff_monomial, this] using congr(($e).coeff k)
    simpa [this, Finsupp.erase_add_single] using congrArg (PowerSeries.coeff (α i)) (hq k).symm
  · rw [show (PowerSeries.mk fun n => coeff (Finsupp.single i n) U) = Slice.slice i 0 U by ext; simp,
      ← (Slice.slice i (α.erase i)).map_zero, ← hP, Polynomial.aeval_def U, Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [algebraMap_apply', Algebra.algebraMap_self, map_id, RingHom.id_apply,
      Slice.slice_mul (γ := α.erase i) (f := (P.coeff k : MvPowerSeries σ K)) (by simp) fun β h => hα (j := (k, β)) h, Slice.slice_pow]
    simp [PowerSeries.algebraMap_apply', hq]

end PCurvatureTheory.Abel
end

-- PCurvature.AbelianIntegrals.Logarithm
noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries
variable {σ L K : Type} [Field L] [CharZero L] [Field K] [CharZero K] {f g l l' : MvPowerSeries σ L}

def Exp (l : MvPowerSeries σ L) : MvPowerSeries σ L := (PowerSeries.exp L).subst l

def Log (f : MvPowerSeries σ L) : MvPowerSeries σ L := (PowerSeries.log L).subst (f - 1)

theorem hasSubst_sub_one (h : constantCoeff f = 1) : PowerSeries.HasSubst (f - 1) := .of_constantCoeff_zero (by simp [h])

theorem subst_one (h : PowerSeries.HasSubst l) : (1 : PowerSeries L).subst l = 1 := by
  rw [← PowerSeries.coe_substAlgHom h, map_one]

theorem constantCoeff_Exp (h : constantCoeff l = 0) : constantCoeff (Exp l) = 1 := by
  rw [Exp, PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero h),
    finsum_eq_single _ 0 (fun d hd => by rw [map_pow, h, zero_pow hd, smul_zero])]
  simp [PowerSeries.coeff_exp]

theorem constantCoeff_Log (h : constantCoeff f = 1) : constantCoeff (Log f) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (by simp [h]) _ PowerSeries.constantCoeff_log

theorem pderiv_subst (h : constantCoeff l = 0) (i : σ) (p : PowerSeries L) :
    pderiv _ i (p.subst l) = (PowerSeries.derivative L p).subst l * pderiv _ i l := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  have key (n : ℕ) : ∀ p : PowerSeries L, l ^ n ∣ pderiv _ i (p.subst l) - (PowerSeries.derivative L p).subst l * pderiv _ i l := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro p
      obtain ⟨q, c, rfl⟩ : ∃ q c, p = PowerSeries.X * q + PowerSeries.C c := ⟨_, _, p.eq_X_mul_shift_add_const⟩
      obtain ⟨z, hz⟩ := ih q
      refine ⟨z, ?_⟩
      simp only [map_add, Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, mul_one, add_zero,
        PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_X hs, PowerSeries.subst_C, pderiv_C]
      linear_combination l * hz
  rw [← sub_eq_zero]
  ext α
  obtain ⟨z, hz⟩ := key (α.degree + 1) p
  rw [hz]
  refine coeff_of_lt_order (lt_of_lt_of_le ?_ (le_self_add.trans le_order_mul))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) (le_order_pow_of_constantCoeff_eq_zero _ h)

theorem deriv_log_identity (L : Type) [Field L] [CharZero L] :
    PowerSeries.derivative L (PowerSeries.log L) * (1 + PowerSeries.X) = 1 := by
  rw [PowerSeries.deriv_log,mul_add,mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
        PowerSeries.coeff_one]
    simp [pow_succ]

theorem mul_pderiv_Log (h : constantCoeff f = 1) (i : σ) :
    f * pderiv L i (Log f) = pderiv L i f := by
  have hs := hasSubst_sub_one h
  have hi := congrArg (PowerSeries.subst (f-1)) (deriv_log_identity L)
  rw [PowerSeries.subst_mul hs,PowerSeries.subst_add hs,subst_one hs,
      PowerSeries.subst_X hs, show (1 : MvPowerSeries σ L) + (f-1) = f by ring] at hi
  rw [Log, pderiv_subst (by simp [h]), ← mul_assoc,mul_comm f,hi,one_mul,map_sub,Derivation.map_one_eq_zero,sub_zero]

theorem pderiv_Exp (h : constantCoeff l = 0) (i : σ) :
    pderiv L i (Exp l) = Exp l * pderiv L i l := by
  rw [Exp,pderiv_subst h,PowerSeries.derivative_exp]

theorem Exp_Log (h : constantCoeff f = 1) : Exp (Log f) = f := by
  have hf : f * f⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by simp [h])
  have hc : constantCoeff f⁻¹ = 1 := by
    have e := congrArg constantCoeff hf
    simpa only [map_mul, h, one_mul, map_one] using e
  have ee : Exp (Log f) * f⁻¹ = 1 := by
    refine pderiv.ext (fun i => ?_) ?_
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_inv',
          pderiv_Exp (constantCoeff_Log h), ← mul_pderiv_Log h, Derivation.map_one_eq_zero]
      linear_combination -Exp (Log f) * f⁻¹ * pderiv L i (Log f) * hf
    · rw [map_mul, hc, constantCoeff_Exp (constantCoeff_Log h), one_mul, map_one]
  have hn : f⁻¹ ≠ 0 := fun e => by simp [e] at hf
  exact mul_right_cancel₀ hn (ee.trans hf.symm)

theorem Log_Exp (h : constantCoeff l = 0) : Log (Exp l) = l := by
  have hc := constantCoeff_Exp h
  have hn : Exp l ≠ 0 := fun e => by simp [e] at hc
  refine pderiv.ext (fun i => mul_left_cancel₀ hn ?_) ((constantCoeff_Log hc).trans h.symm)
  rw [mul_pderiv_Log hc, pderiv_Exp h]

theorem ne_zero_of_one (h : constantCoeff f = 1) : f ≠ 0 := by rintro rfl; simp at h

theorem Log_mul (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) : Log (f * g) = Log f + Log g := by
  have h : constantCoeff (f * g) = 1 := by simp [hf, hg]
  refine pderiv.ext (fun i => mul_left_cancel₀ (ne_zero_of_one h) ?_) (by simp [constantCoeff_Log, hf, hg])
  rw [mul_pderiv_Log h, Derivation.leibniz, map_add, ← mul_pderiv_Log hf, ← mul_pderiv_Log hg]
  simp only [smul_eq_mul]; ring

theorem Log_one : Log (1 : MvPowerSeries σ L) = 0 := by simpa using Log_mul (σ := σ) (L := L) (f := 1) (g := 1) (by simp) (by simp)

theorem Log_pow (hf : constantCoeff f = 1) (n : ℕ) : Log (f ^ n) = n • Log f := by
  induction n with
  | zero => simp [Log_one]
  | succ n ih => rw [pow_succ, Log_mul (by simp [hf]) hf, ih, succ_nsmul]

theorem Exp_add (h : constantCoeff l = 0) (h' : constantCoeff l' = 0) : Exp (l + l') = Exp l * Exp l' := by
  rw [← Exp_Log (f := Exp l * Exp l') (by simp [constantCoeff_Exp, h, h']), Log_mul (constantCoeff_Exp h) (constantCoeff_Exp h'), Log_Exp h, Log_Exp h']

theorem Exp_mul_Exp_neg (h : constantCoeff l = 0) : Exp l * Exp (-l) = 1 := by
  rw [← Exp_add h (by simp [h]), add_neg_cancel, ← Log_one, Exp_Log (by simp)]

theorem map_Log (φ : L →+* K) (h : constantCoeff f = 1) : map φ (Log f) = Log (map φ f) := by
  simp [Log, PowerSeries.map_subst (hasSubst_sub_one h)]

theorem subst_Log {μ : σ → MvPowerSeries σ L} (hμ : HasSubst μ) (h : constantCoeff f = 1) : subst μ (Log f) = Log (subst μ f) := by
  rw [Log, Log, PowerSeries.subst_def, subst_comp_subst_apply (hasSubst_sub_one h).const hμ, ← coe_substAlgHom hμ, map_sub, map_one]
  rfl

theorem subst_vanish (φ : L →+ K) (h : constantCoeff l = 0) (p : PowerSeries L) (h0 : PowerSeries.coeff 0 p = 0)
    (hp : ∀ d > 0, ∃ q : ℚ, PowerSeries.coeff d p = q) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α (l ^ d)) = 0) : φ (coeff α (p.subst l)) = 0 := by
  rw [PowerSeries.coeff_subst (.of_constantCoeff_zero h)]
  refine finsum_induction (φ · = 0) (by simp) (by simp +contextual) fun d => ?_
  obtain rfl | hd := d.eq_zero_or_pos
  · rw [h0]; simp
  obtain ⟨q, hq⟩ := hp d hd
  rw [hq, map_ratCast_smul φ L K, hl d hd, smul_zero]

theorem Log_vanish (φ : L →+ K) (h : constantCoeff f = 1) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α ((f - 1) ^ d)) = 0) : φ (coeff α (Log f)) = 0 :=
  subst_vanish φ (by simp [h]) _ (by simp) (fun d hd => ⟨(-1) ^ (d + 1) / d, by simp [hd.ne']⟩) α hl

theorem Exp_vanish (φ : L →+ K) (h : constantCoeff l = 0) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α (l ^ d)) = 0) : φ (coeff α (Exp l - 1)) = 0 := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  rw [Exp, ← subst_one hs, ← PowerSeries.subst_sub hs]
  exact subst_vanish φ h _ (by simp) (fun d hd => ⟨1 / d.factorial, by simp [hd.ne']⟩) α hl

end PCurvatureTheory.Abel
end

-- PCurvature.AbelianIntegrals.LaurentCoefficients
noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries Set
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] {f g : MvPowerSeries σ K⸨X⸩} {s t u : Set ℤ}

instance instCharZeroLaurentSeries [CharZero K] : CharZero K⸨X⸩ := (HahnSeries.C (Γ := ℤ) (R := K)).charZero_iff HahnSeries.C_injective |>.1 ‹_›

def up : MvPowerSeries σ K →+* MvPowerSeries σ K⸨X⸩ := map HahnSeries.C

def co (k : ℤ) : MvPowerSeries σ K⸨X⸩ →+ MvPowerSeries σ K where
  toFun f α := (coeff α f).coeff k
  map_zero' := rfl
  map_add' _ _ := rfl

def xp (j : ℤ) : MvPowerSeries σ K⸨X⸩ := C (HahnSeries.single j 1)

theorem coeff_co (k α) : coeff α (co k f) = (coeff α f).coeff k := rfl

theorem constantCoeff_co (k) : constantCoeff (co k f) = (constantCoeff f).coeff k := rfl

theorem coeff_up (r : MvPowerSeries σ K) (α) : coeff α (up r) = HahnSeries.single 0 (coeff α r) := rfl

theorem constantCoeff_up (r : MvPowerSeries σ K) : constantCoeff (up r) = HahnSeries.single 0 (constantCoeff r) := rfl

theorem co_ext (h : ∀ k, co k f = co k g) : f = g := by
  ext α k
  rw [← coeff_co, h, coeff_co]

theorem co_up_mul (k) (r : MvPowerSeries σ K) : co k (up r * f) = r * co k f := by
  classical
  ext α
  simp [coeff_co, coeff_mul, coeff_up]

theorem co_C (k) (h : K⸨X⸩) : co (σ := σ) k (C h) = C (h.coeff k) := by
  classical
  ext α
  simp only [coeff_co, coeff_C]; split_ifs <;> simp

theorem coeff_xPow (k j) : co (σ := σ) (K := K) k (xp j) = if k = j then 1 else 0 := by
  rw [xp, co_C, HahnSeries.coeff_single]; split_ifs <;> simp

theorem co_one (k) : co (σ := σ) (K := K) k 1 = if k = 0 then 1 else 0 := by simpa [xp] using coeff_xPow (σ := σ) (K := K) k 0

def Supp (s : Set ℤ) (f : MvPowerSeries σ K⸨X⸩) : Prop := ∀ k ∉ s, co k f = 0

theorem Supp.mono (h : Supp s f) (hs : ∀ k ∈ s, k ∈ t := by grind) : Supp t f := fun k hk => h k (mt (hs k) hk)

theorem Supp.add (hf : Supp s f) (hg : Supp s g) : Supp s (f + g) := fun k hk => by simp [hf k hk, hg k hk]

theorem Supp.neg (hf : Supp s f) : Supp s (-f) := fun k hk => by simp [hf k hk]

theorem Supp.sub (hf : Supp s f) (hg : Supp s g) : Supp s (f - g) := fun k hk => by simp [hf k hk, hg k hk]

theorem supp_one (h : 0 ∈ s := by grind) : Supp s (1 : MvPowerSeries σ K⸨X⸩) := fun k hk => by rw [co_one, if_neg]; rintro rfl; exact hk h

theorem supp_sum {ι} [Fintype ι] (c : ι → MvPowerSeries σ K) {b : ι → K⸨X⸩} (h : ∀ j, ∀ k ∉ s, (b j).coeff k = 0) :
    Supp s (∑ j, up (c j) * C (b j)) := fun k hk => by simp [co_up_mul, co_C, h _ k hk]

theorem supp_C (h : K⸨X⸩) : Supp (σ := σ) (Ici h.order) (C h) := fun k hk => by
  simp [co_C, HahnSeries.coeff_eq_zero_of_lt_order (show k < h.order by simpa using hk)]

theorem Supp.mul (hf : Supp s f) (hg : Supp t g) (h : ∀ a ∈ s, ∀ b ∈ t, a + b ∈ u := by grind) : Supp u (f * g) := fun k hk => by
  classical
  ext α
  rw [coeff_co, coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_contra h0
  obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset h0
  refine hk (h a (by_contra fun n => ha ?_) b (by_contra fun n => hb ?_))
  · rw [← coeff_co, hf a n, map_zero]
  · rw [← coeff_co, hg b n, map_zero]

theorem Supp.pow (hf : Supp s f) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) {d : ℕ} (hd : 0 < d) : Supp s (f ^ d) := by
  induction d, hd using Nat.le_induction with
  | base => simpa
  | succ d _ ih => rw [pow_succ]; exact ih.mul hf h

theorem exists_part (n : ℤ) (f : MvPowerSeries σ K⸨X⸩) : ∃ g, ∀ k, co k g = if n ≤ k then co k f else 0 := by
  refine ⟨fun α => HahnSeries.ofSuppBddBelow (fun k => if n ≤ k then (coeff α f).coeff k else 0) ⟨n, fun k hk => ?_⟩, fun k => ?_⟩
  · by_contra h; exact hk (if_neg h)
  · ext α; rw [apply_ite (coeff α)]; rfl

def ev : (MvPowerSeries σ K)[X] →+* MvPowerSeries σ K⸨X⸩ := Polynomial.eval₂RingHom up (xp (-1))

theorem ev_monomial (n : ℕ) (r : MvPowerSeries σ K) : ev (Polynomial.monomial n r) = up r * xp (-n) := by
  simp [ev, xp, ← map_pow]

theorem co_ev (P : (MvPowerSeries σ K)[X]) (k : ℤ) : co k (ev P) = if k ≤ 0 then P.coeff k.natAbs else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]; split_ifs <;> simp
  | monomial n r => rw [ev_monomial, co_up_mul, coeff_xPow, Polynomial.coeff_monomial]; split_ifs <;> first | omega | simp

theorem ev_injective : Function.Injective (ev (σ := σ) (K := K)) := fun P Q h => Polynomial.ext fun n => by
  simpa [co_ev] using congrArg (co (-n)) h

theorem supp_ev {P : (MvPowerSeries σ K)[X]} {n : ℕ} (h : P.natDegree ≤ n) : Supp (Icc (-n : ℤ) 0) (ev P) := fun k hk => by
  rw [co_ev]
  split_ifs
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by grind)
  · rfl

theorem Supp.exists_ev {n : ℤ} (h : Supp (Ici n) f) (h' : Supp (Iic 0) f) : ∃ P, ev P = f := by
  refine ⟨∑ i ∈ Finset.range (n.natAbs + 1), Polynomial.monomial i (co (-i) f), co_ext fun k => ?_⟩
  rw [co_ev]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs
  · congr 2; omega
  · exact (h k (by grind)).symm
  · exact (h' k (by grind)).symm

variable [CharZero K]

theorem Supp.log (hf : Supp s (f - 1)) (h1 : constantCoeff f = 1) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s := by grind) : Supp s (Log f) := fun k hk =>
  MvPowerSeries.ext fun α => Log_vanish (HahnSeries.coeff.addMonoidHom k) h1 α fun d hd => congrArg (coeff α) (hf.pow h hd k hk)

theorem Supp.exp (hf : Supp s f) (h0 : constantCoeff f = 0) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s := by grind) : Supp s (Exp f - 1) := fun k hk =>
  MvPowerSeries.ext fun α => Exp_vanish (HahnSeries.coeff.addMonoidHom k) h0 α fun d hd => congrArg (coeff α) (hf.pow h hd k hk)

theorem Supp.of_mul (hf : Supp (Iic 0) f) (h1 : constantCoeff f = 1) (h : Supp (Iic 0) (f * g)) : Supp (Iic 0) g := by
  have e := Exp_mul_Exp_neg (constantCoeff_Log h1)
  rw [Exp_Log h1] at e
  have := (((hf.sub supp_one).log h1).neg.exp (by simp [constantCoeff_Log h1])).add supp_one
  convert (this.mul h : Supp (Iic 0) _) using 1
  linear_combination -g * e

theorem Supp.exists_factor {n : ℕ} (h : Supp (Ici (-n : ℤ)) f) (h1 : constantCoeff f = 1) :
    ∃ g w, f = g * w ∧ constantCoeff g = 1 ∧ constantCoeff w = 1 ∧ Supp (Ico (-n : ℤ) 0) (g - 1) ∧ Supp (Ici 0) w := by
  obtain ⟨l, hl⟩ := exists_part 0 (Log f)
  have f0 := constantCoeff_Log h1
  have l0 : constantCoeff l = 0 := by
    ext k; rw [← constantCoeff_co, hl]; split_ifs <;> simp [constantCoeff_co, f0]
  have m0 : constantCoeff (Log f - l) = 0 := by simp [f0, l0]
  have sl : Supp (Ici 0) l := fun k hk => by rw [hl, if_neg (by grind)]
  have sm : Supp (Iio 0) (Log f - l) := fun k hk => by rw [map_sub, hl, if_pos (by grind), sub_self]
  refine ⟨Exp (Log f - l), Exp l, by rw [← Exp_add m0 l0, sub_add_cancel, Exp_Log h1], constantCoeff_Exp m0, constantCoeff_Exp l0, fun k hk => ?_,
    by simpa using (sl.exp l0).add supp_one⟩
  by_cases h0 : k < 0
  · have e : Supp (Ici 0) (Exp (-l)) := by simpa using (sl.neg.exp (by simp [l0])).add supp_one
    rw [sub_eq_add_neg (Log f), Exp_add f0 (by simp [l0]), Exp_Log h1]
    exact (h.mul e : Supp (Ici (-n : ℤ)) _).sub supp_one k (by grind)
  · exact (sm.exp m0) k h0

end PCurvatureTheory.Abel
end

-- PCurvature.AbelianIntegrals.CoordinateRing.PolarPartsSimultaneousApproximation
section
namespace PCurvatureTheory.Abel.Ring
open scoped LaurentSeries PowerSeries Polynomial
open HahnSeries

variable {K : Type} [Field K] {f g : K⸨X⸩}

theorem coeff_mul_eq_zero {n : ℤ} (h : ∀ i j, i + j = n → f.coeff i = 0 ∨ g.coeff j = 0) : (f * g).coeff n = 0 := by
  by_contra hn
  obtain ⟨i, hi, j, hj, e⟩ := support_mul_subset (x := f) (y := g) hn
  exact (h i j e).elim hi hj

variable (K) in
def pol : Subring K⸨X⸩ where
  carrier := {f | ∀ n, 0 < n → f.coeff n = 0}
  mul_mem' hf hg n hn := coeff_mul_eq_zero fun i j e => Or.imp (hf i) (hg j) (by omega)
  one_mem' n hn := by simp [hn.ne']
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' _ _ := rfl
  neg_mem' hf n hn := by simp [hf n hn]

variable (K) in
def reg : Subring K⸨X⸩ where
  carrier := {f | ∀ n, n < 0 → f.coeff n = 0}
  mul_mem' hf hg n hn := coeff_mul_eq_zero fun i j e => Or.imp (hf i) (hg j) (by omega)
  one_mem' n hn := by simp [hn.ne]
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' _ _ := rfl
  neg_mem' hf n hn := by simp [hf n hn]

variable (K) in
noncomputable def rat : Subfield K⸨X⸩ := Subfield.closure (pol K)

theorem mem_rat (h : f ∈ pol K) : f ∈ rat K := Subfield.subset_closure h

theorem single_mem_pol {n : ℤ} (h : n ≤ 0) (c : K) : single n c ∈ pol K := fun _ _ => coeff_single_of_ne (by omega)

theorem X_mem_rat : single 1 1 ∈ rat K := by
  simpa using inv_mem (mem_rat (single_mem_pol (n := -1) (by simp) (1 : K)))

theorem coe_mem_reg (w : K⟦X⟧) : (w : K⸨X⸩) ∈ reg K := fun n hn => by simp [PowerSeries.coeff_coe, hn]

theorem mem_reg : f ∈ reg K ↔ 0 ≤ f.order := by
  refine ⟨fun h => not_lt.1 fun hn => ?_, fun h n hn => coeff_eq_zero_of_lt_order (hn.trans_le h)⟩
  simp [coeff_order_eq_zero.1 (h _ hn)] at hn

theorem mul_notMem_reg (hf : f ∈ pol K) (h0 : f ≠ 0) (hg : g ∉ reg K) : f * g ∉ reg K := by
  have : ¬ 0 < f.order := fun h => h0 (coeff_order_eq_zero.1 (hf _ h))
  rw [mem_reg, order_mul h0 fun h : g = 0 => hg (h ▸ zero_mem _)]
  rw [mem_reg] at hg
  omega

theorem exists_den {s : Set (rat K)} (hs : s.Finite) : ∃ D ∈ pol K, D ≠ 0 ∧ ∀ r ∈ s, D * r ∈ pol K := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | @insert r s _ _ ih =>
    obtain ⟨D, hD, h0, h⟩ := ih
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 r.2
    rw [Subring.closure_eq] at hy hz
    by_cases z0 : z = 0
    · exact ⟨D, hD, h0, Set.forall_mem_insert.2 ⟨by simp [← e, z0], h⟩⟩
    refine ⟨z * D, mul_mem hz hD, mul_ne_zero z0 h0, Set.forall_mem_insert.2 ⟨?_, fun r hr => ?_⟩⟩
    · convert mul_mem hD hy using 1
      rw [← e]; field_simp
    · rw [mul_assoc]; exact mul_mem hz (h r hr)

theorem isAlgebraic_rat {w : K⟦X⟧} (h : IsAlgebraic K[X] w) : IsAlgebraic (rat K) (w : K⸨X⸩) := by
  have e (p : K[X]) : algebraMap K[X] K⟦X⟧ p = p := by simp [PowerSeries.algebraMap_apply']
  have hp (p : K[X]) : (ofPowerSeries ℤ K).comp (algebraMap K[X] K⟦X⟧) p ∈ rat K := by
    induction p using Polynomial.induction_on with
    | C c => simpa [e] using mem_rat (single_mem_pol le_rfl c)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h (by simpa [e] using X_mem_rat)
  refine h.ringHom_of_comp_eq (RingHom.codRestrict _ (rat K) hp) (ofPowerSeries ℤ K) (fun p q h => ?_) rfl
  simpa [e] using ofPowerSeries_injective (congrArg Subtype.val h)

theorem exists_approx {ι : Type} [Finite ι] (b : ι → K⸨X⸩) {s : Set K⸨X⸩} (hs : s.Finite) :
    ∃ q ∉ reg K, ∀ i, ∃ p ∈ pol K, ∀ c ∈ s, (p - q * b i) * c ∈ reg K := by
  obtain ⟨N, hN⟩ := (hs.image fun c => -c.order).bddAbove
  obtain ⟨t, a, ha, n, hn, h0⟩ := not_linearIndependent_iff.1 <| Module.Finite.not_linearIndependent_of_infinite (R := K)
    fun (n : ℕ) (z : ι × Finset.Icc 0 N) => (b z.1).coeff (z.2 - Int.negSucc n)
  set q : K⸨X⸩ := ∑ n ∈ t, single (Int.negSucc n) (a n)
  refine ⟨q, fun h => h0 ?_, fun i => ⟨truncLT 0 (q * b i), fun n hn => by simp [hn.not_gt], fun c hc n hn => ?_⟩⟩
  · simpa [q, coeff_single, hn] using h _ (Int.negSucc_lt_zero n)
  refine coeff_mul_eq_zero fun j l e => or_iff_not_imp_right.2 fun hl => ?_
  have := order_le_of_coeff_ne_zero hl
  have : -c.order ≤ N := hN ⟨c, hc, rfl⟩
  by_cases hj : j < 0
  · simp [hj]
  suffices (q * b i).coeff j = 0 by simpa [hj]
  simpa [q, Finset.sum_mul, coeff_single_mul] using congrFun ha (i, ⟨j, Finset.mem_Icc.2 (by omega)⟩)

def laurentAdjoin (w : K⟦X⟧) : Subring K⸨X⸩ where
  carrier := {f | ∃ n : ℤ, ∃ y ∈ Algebra.adjoin K {PowerSeries.X, w}, f = single n 1 * (y : K⸨X⸩)}
  mul_mem' := by
    rintro _ _ ⟨m, y, hy, rfl⟩ ⟨n, z, hz, rfl⟩
    exact ⟨m + n, y * z, mul_mem hy hz, by rw [mul_mul_mul_comm]; simp⟩
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, y, hy, rfl⟩ ⟨n, z, hz, rfl⟩
    have hX : PowerSeries.X ∈ Algebra.adjoin K {PowerSeries.X, w} := Algebra.subset_adjoin (by simp)
    refine ⟨min m n, _, add_mem (mul_mem (pow_mem hX (m - min m n).toNat) hy) (mul_mem (pow_mem hX (n - min m n).toNat) hz), ?_⟩
    simp [mul_add, ← mul_assoc]
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, y, hy, rfl⟩
    exact ⟨m, -y, neg_mem hy, by simp⟩

theorem single_mem_laurent (w : K⟦X⟧) (n : ℤ) (c : K) : single n c ∈ laurentAdjoin w := ⟨n, _, Subalgebra.algebraMap_mem _ c, by simp⟩

theorem self_mem_laurent (w : K⟦X⟧) : (w : K⸨X⸩) ∈ laurentAdjoin w := ⟨0, w, Algebra.subset_adjoin (by simp), by simp⟩

theorem mem_laurent_of_mem (w : K⟦X⟧) (h : f ∈ pol K) : f ∈ laurentAdjoin w := by
  convert sum_mem fun n (_ : n ∈ Finset.Icc f.order 0) => single_mem_laurent w n (f.coeff n)
  ext n
  rw [coeff_sum, Finset.sum_eq_single n (fun m _ hm => coeff_single_of_ne hm.symm), coeff_single_same]
  rw [coeff_single_same, Finset.mem_Icc, not_and_or, not_le, not_le]
  exact fun hn => hn.elim coeff_eq_zero_of_lt_order (h n)

end PCurvatureTheory.Abel.Ring
end

-- PCurvature.AbelianIntegrals.CoordinateRing.PisotElements
section
namespace PCurvatureTheory.Abel.Ring
open scoped LaurentSeries PowerSeries Polynomial IntermediateField
open HahnSeries Module

section
variable {k L F ι : Type} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F] [FiniteDimensional k L] [Algebra.IsSeparable k L]
  [Fintype ι] [DecidableEq ι] (b : Basis ι k L) (σ : L →ₐ[k] F)

theorem sum_trace_smul (h : L) : ∑ i, Algebra.trace k L (h * b i) • b.traceDual i = h := by
  simpa using b.traceDual.sum_repr h

theorem sum_mul_traceDual : ∑ i, b i * b.traceDual i = 1 := by
  have e (z : L) (i : ι) : b.repr z i = Algebra.trace k L (z * b.traceDual i) := by
    simpa only [Basis.traceDual_traceDual, Algebra.traceForm_apply] using b.traceDual.traceDual_repr_apply z i
  refine b.traceDual.ext_elem fun j => ?_
  simp only [Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  rw [one_mul, Algebra.trace_eq_matrix_trace b (b j), mul_comm, Finset.mul_sum, map_sum]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul, e, mul_assoc]

noncomputable def rest : L →ₗ[k] F := Algebra.linearMap k F ∘ₗ Algebra.trace k L - σ.toLinearMap

omit [FiniteDimensional k L] [Algebra.IsSeparable k L] in
theorem rest_apply (h : L) : rest σ h = algebraMap k F (Algebra.trace k L h) - σ h := rfl

theorem sum_rest_mul (h : L) : ∑ i, rest σ (h * b i) * σ (b.traceDual i) = 0 := by
  have h1 := congrArg σ (sum_trace_smul b h)
  have h2 := congrArg σ (sum_mul_traceDual b)
  simp only [map_sum, map_mul, map_one, Algebra.smul_def, σ.commutes] at h1 h2
  simp [rest_apply, sub_mul, h1, mul_assoc, ← Finset.mul_sum, h2]

theorem map_mul_eq_sum {M : Type} [AddCommGroup M] [Module k M] (φ : L →ₗ[k] M) (h g : L) :
    φ (h * g) = ∑ i, Algebra.trace k L (h * b i) • φ (b.traceDual i * g) := by
  conv_lhs => rw [← sum_trace_smul b h]
  simp [Finset.sum_mul]

theorem rest_mul (h g : L) : rest σ (h * g) = ∑ i, rest σ (h * b i) * rest σ (b.traceDual i * g) := by
  have := congrArg (σ h * ·) (sum_rest_mul b.traceDual σ g)
  simp only [Basis.traceDual_traceDual, mul_zero, Finset.mul_sum] at this
  rw [map_mul_eq_sum b, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rest_apply σ (h * b i), Algebra.smul_def, mul_comm g, map_mul σ]
  ring

end

variable {K : Type} [Field K]

section
variable {L ι : Type} [Field L] [Algebra (rat K) L] (σ : L →ₐ[rat K] K⸨X⸩)

def Good (h : L) : Prop := (Algebra.trace (rat K) L h : K⸨X⸩) ∈ pol K ∧ rest σ h ∈ reg K

theorem Good.res {h : L} (h1 : Good σ h) (h2 : Good σ ((⟨_, X_mem_rat⟩ : rat K) ^ 2 • h)) : (σ h).coeff (-1) = 0 := by
  have e := h1.2 (-1) (by simp)
  rw [rest_apply, coeff_sub, sub_eq_zero] at e
  refine e.symm.trans ?_
  have := h2.1 1 one_pos
  rw [map_smul, smul_eq_mul, Subfield.coe_mul] at this
  simpa [coeff_single_mul, Subfield.algebraMap_ofSubfield] using this

variable [FiniteDimensional (rat K) L] [Algebra.IsSeparable (rat K) L] [Fintype ι] [DecidableEq ι] (b : Basis ι (rat K) L)

theorem good_mul {h g : L} (hh : ∀ i, Good σ (h * b i)) (hg : ∀ i, Good σ (b.traceDual i * g)) : Good σ (h * g) := by
  rw [Good, rest_mul b, map_mul_eq_sum b, AddSubmonoidClass.coe_finsetSum]
  exact ⟨sum_mem fun i _ => mul_mem (hh i).1 (hg i).1, sum_mem fun i _ => mul_mem (hh i).2 (hg i).2⟩

theorem exists_good {S : Set L} (hS : S.Finite) {G : Subring K⸨X⸩} (hG : pol K ≤ G) (hb : ∀ i, σ (b i) ∈ G) :
    ∃ f, σ f ∈ G ∧ σ f ∉ reg K ∧ ∀ s ∈ S, Good σ (s * f) := by
  obtain ⟨D, hD, D0, hDS⟩ := exists_den (hS.image2 (fun s i => Algebra.trace (rat K) L (s * b i)) Set.finite_univ)
  obtain ⟨q, hq, h⟩ := exists_approx (fun i => σ (b.traceDual i))
    ((Set.finite_range fun i => σ (b i)).union (hS.image2 (fun s i => D * rest σ (s * b i)) Set.finite_univ))
  choose p hp h using h
  obtain ⟨f, hf⟩ : ∃ f, ∀ φ : L →ₗ[rat K] K⸨X⸩, ∀ s, φ (s * f) = ∑ i, D * p i * φ (s * b i) := by
    refine ⟨∑ i, (⟨D * p i, mem_rat (mul_mem hD (hp i))⟩ : rat K) • b i, fun φ s => ?_⟩
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
    rfl
  have e : σ f = ∑ i, D * p i * σ (b i) := by simpa using hf σ.toLinearMap 1
  refine ⟨f, e ▸ sum_mem fun i _ => mul_mem (hG (mul_mem hD (hp i))) (hb i), ?_, fun s hs => ⟨?_, ?_⟩⟩
  · simp only [e, mul_assoc, ← Finset.mul_sum]
    refine mul_notMem_reg hD D0 fun h1 => hq ?_
    have h2 := congrArg σ (sum_mul_traceDual b)
    simp only [map_sum, map_mul, map_one, mul_comm (σ (b _))] at h2
    simpa [sub_mul, mul_assoc, ← Finset.mul_sum, h2] using sub_mem h1 (sum_mem fun i (_ : i ∈ Finset.univ) => h i _ (.inl ⟨i, rfl⟩))
  · convert sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (hp i) (hDS _ ⟨s, hs, i, trivial, rfl⟩) using 1
    exact (hf (Algebra.linearMap _ _ ∘ₗ Algebra.trace (rat K) L) s).trans
      (Finset.sum_congr rfl fun i _ => by rw [mul_comm D, mul_assoc]; rfl)
  · convert sum_mem fun i (_ : i ∈ Finset.univ) => h i _ (.inr ⟨s, hs, i, trivial, rfl⟩) using 1
    rw [hf, ← sub_eq_zero, ← mul_zero (D * q), ← sum_rest_mul b σ s, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_res (w : L) (hw : σ w ∈ reg K) {G : Subring K⸨X⸩} (hG : pol K ≤ G) (hb : ∀ i, σ (b i) ∈ G) :
    ∃ f ∈ G, f ∉ reg K ∧ ∀ m n : ℕ, (f ^ m * (single 1 1 * f) ^ n * σ w).coeff (-1) = 0 := by
  set x : rat K := ⟨_, X_mem_rat⟩
  let S : Set L := {1, w, x ^ 2 • w} ∪ (Set.range b ∪ Set.range b.traceDual)
  have hS : S.Finite := Set.toFinite _
  obtain ⟨f, hf, h0, h⟩ := exists_good σ b ((hS.image2 (· * ·) hS).union (hS.image2 (fun a c => x • (a * c)) hS)) hG hb
  refine ⟨σ f, hf, h0, fun m n => ?_⟩
  let M : Submonoid L :=
    { carrier := {u | u = 1 ∨ ∀ a ∈ S, ∀ c ∈ S, Good σ (a * u * c)}
      one_mem' := .inl rfl
      mul_mem' := by
        rintro u v (rfl | hu) hv
        · rwa [one_mul]
        obtain rfl | hv := hv
        · rw [mul_one]; exact .inr hu
        refine .inr fun a ha c hc => ?_
        rw [← mul_assoc, mul_assoc]
        exact good_mul σ b (fun i => hu a ha _ (by simp [S])) fun i => mul_assoc _ v c ▸ hv _ (by simp [S]) c hc }
  have h1 : f ∈ M := .inr fun a ha c hc => mul_right_comm a c f ▸ h _ (.inl ⟨a, ha, c, hc, rfl⟩)
  have h2 : x • f ∈ M := .inr fun a ha c hc => by simpa [mul_right_comm a c f] using h _ (.inr ⟨a, ha, c, hc, rfl⟩)
  have key : ∀ u ∈ M, (σ (u * w)).coeff (-1) = 0 := by
    rintro u (rfl | hu)
    · simpa using hw (-1) (by simp)
    have hu := hu 1 (by simp [S])
    rw [one_mul] at hu
    exact Good.res σ (hu w (by simp [S])) (mul_smul_comm (x ^ 2) u w ▸ hu _ (by simp [S]))
  have := key _ (mul_mem (pow_mem h1 m) (pow_mem h2 n))
  rwa [map_mul, map_mul, map_pow, map_pow, map_smul] at this

end

theorem exists_pisot [CharZero K] {w : K⟦X⟧} (h : IsAlgebraic K[X] w) :
    ∃ f ∈ laurentAdjoin w, f ∉ reg K ∧ ∀ m n : ℕ, (f ^ m * (single 1 1 * f) ^ n * (w : K⸨X⸩)).coeff (-1) = 0 := by
  have hw := (isAlgebraic_rat h).isIntegral
  have : CharZero K⸨X⸩ := (RingHom.charZero_iff (C : K →+* K⸨X⸩).injective).1 ‹_›
  have := IntermediateField.adjoin.finiteDimensional hw
  refine exists_res (rat K)⟮(w : K⸨X⸩)⟯.val (IntermediateField.adjoin.powerBasis hw).basis
    (IntermediateField.AdjoinSimple.gen _ _) (coe_mem_reg w) (fun _ => mem_laurent_of_mem w) fun i => ?_
  rw [PowerBasis.basis_eq_pow, map_pow]
  exact pow_mem (self_mem_laurent w) _

end PCurvatureTheory.Abel.Ring
end

-- PCurvature.AbelianIntegrals.CoordinateRing
noncomputable section
namespace PCurvatureTheory.Abel
open scoped LaurentSeries PowerSeries Polynomial
open HahnSeries
variable {K : Type} [Field K] [CharZero K]

structure IsCurve (w : K⟦X⟧) (O : Subring K⸨X⸩) : Prop where
  const (c : K) : single 0 c ∈ O
  order_le : ∀ f ∈ O, f.order ≤ 0
  gaps : ∃ g : ℕ, ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n
  frac : ∃ f ∈ O, f ≠ 0 ∧ single 1 1 * f ∈ O
  res : ∀ f ∈ O, (f * (w : K⸨X⸩)).coeff (-1) = 0
  finite : ∃ η : K⟦X⟧, IsAlgebraic K[X] η ∧ ∀ f ∈ O, ∃ n : ℤ, ∃ y ∈ Algebra.adjoin K {PowerSeries.X, η}, f = single n 1 * (y : K⸨X⸩)

theorem exists_isCurve {w : K⟦X⟧} (h : IsAlgebraic K[X] w) : ∃ O, IsCurve w O := by
  wlog w0 : (w : K⸨X⸩) ≠ 0 generalizing w
  · obtain ⟨O, hO⟩ := this isAlgebraic_one (by simp)
    exact ⟨O, hO.const, hO.order_le, hO.gaps, hO.frac, by simp [not_not.1 w0], hO.finite⟩
  obtain ⟨f, hf, hpole, hres⟩ := Ring.exists_pisot h
  have f0 : f ≠ 0 := fun h => hpole (h ▸ zero_mem _)
  let Λ : AddSubgroup K⸨X⸩ :=
    { carrier := {g : K⸨X⸩ | ∀ m n : ℕ, (f ^ m * ((single 1 1 : K⸨X⸩) * f) ^ n * g).coeff (-1) = (0 : K)}
      zero_mem' := by simp
      add_mem' := fun ha hb m n => by simp [mul_add, ha m n, hb m n]
      neg_mem' := fun ha m n => by simp [ha m n] }
  let O : Subring K⸨X⸩ := Ring.laurentAdjoin w ⊓
    { carrier := {u | ∀ g ∈ Λ, u * g ∈ Λ}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun ha hb g hg => by simpa [add_mul] using add_mem (ha g hg) (hb g hg)
      mul_mem' := fun ha hb g hg => by simpa [mul_assoc] using ha _ (hb g hg)
      neg_mem' := fun ha g hg => by simpa using ha g hg }
  have h1 : f ∈ O := ⟨hf, fun g hg m n => by rw [← hg (m + 1) n]; congr 1; ring⟩
  have h2 : single 1 1 * f ∈ O :=
    ⟨(Ring.laurentAdjoin w).mul_mem (Ring.single_mem_laurent w 1 1) hf, fun g hg m n => by rw [← hg m (n + 1)]; congr 1; ring⟩
  have res : ∀ u ∈ O, (u * (w : K⸨X⸩)).coeff (-1) = 0 := fun u hu => by simpa using hu.2 _ hres 0 0
  obtain ⟨a, ha⟩ := Int.eq_negSucc_of_lt_zero (not_le.1 (mt Ring.mem_reg.2 hpole))
  have gaps (n : ℕ) (hn : a * a < n) : ∃ u ∈ O, u.order = -n := by
    obtain ⟨i, j, rfl⟩ : ∃ i j, n = i * (a + 1) + j * a := by
      obtain rfl | a0 := a.eq_zero_or_pos
      · exact ⟨n, 0, by simp⟩
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt n a0).le.trans ((Nat.le_div_iff_mul_le a0).2 hn.le))
      exact ⟨n % a, j, by have := Nat.div_add_mod n a; rw [hj] at this; linarith⟩
    have x0 : (single 1 1 : K⸨X⸩) ≠ 0 := by simp
    refine ⟨_, mul_mem (pow_mem h1 i) (pow_mem h2 j), ?_⟩
    rw [order_mul (pow_ne_zero _ f0) (pow_ne_zero _ (mul_ne_zero x0 f0)), order_pow, order_pow, order_mul x0 f0,
      order_single one_ne_zero, ha, Int.negSucc_eq]
    push_cast [nsmul_eq_mul]
    ring
  refine ⟨O, fun c => ⟨Ring.single_mem_laurent w 0 c, fun g hg m n => ?_⟩, fun u hu => not_lt.1 fun hpos => ?_, ⟨_, gaps⟩,
    ⟨f, h1, f0, h2⟩, res, w, h, fun u hu => hu.1⟩
  · rw [mul_left_comm, coeff_single_zero_mul, hg, mul_zero]
  have u0 : u ^ (a * a) ≠ 0 := pow_ne_zero _ fun h => by simp [h] at hpos
  have hle : (a * a : ℕ) ≤ (u ^ (a * a) * (w : K⸨X⸩)).order := by
    have := Ring.mem_reg.1 (Ring.coe_mem_reg w)
    rw [order_mul u0 w0, order_pow, nsmul_eq_mul]
    nlinarith
  obtain ⟨v, hv, e⟩ := gaps ((u ^ (a * a) * (w : K⸨X⸩)).order + 1).toNat (by omega)
  have v0 : v ≠ 0 := fun h => by rw [h, order_zero] at e; omega
  have : (v * (u ^ (a * a) * (w : K⸨X⸩))).order = -1 := by rw [order_mul v0 (mul_ne_zero u0 w0)]; omega
  refine mul_ne_zero v0 (mul_ne_zero u0 w0) (coeff_order_eq_zero.1 ?_)
  rw [this, ← mul_assoc]
  exact res _ (mul_mem hv (pow_mem hu _))

end PCurvatureTheory.Abel
end

-- PCurvature.AbelianIntegrals.PolynomialNorm
noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries Set Module
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] [CharZero K] {w : PowerSeries K} {O : Subring K⸨X⸩} (hO : IsCurve w O) {M : Subalgebra K (MvPowerSeries σ K)}

def Comb (M : Subalgebra K (MvPowerSeries σ K)) (V : Set K⸨X⸩) (f : MvPowerSeries σ K⸨X⸩) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → M) (b : ι → K⸨X⸩), (∀ j, b j ∈ V) ∧ f = ∑ j, up (c j).1 * C (b j)

theorem Comb.mul_C {V V' : Set K⸨X⸩} {f} (h : Comb M V f) {a : K⸨X⸩} (ha : ∀ v ∈ V, v * a ∈ V') : Comb M V' (f * C a) := by
  obtain ⟨ι, _, c, b, hb, rfl⟩ := h
  exact ⟨ι, ‹_›, c, (b · * a), fun j => ha _ (hb j), by simp [Finset.sum_mul, mul_assoc]⟩

theorem up_C_mul_C (a : K) (b : K⸨X⸩) : up (C a : MvPowerSeries σ K) * C b = C (a • b) := by
  rw [up, map_C, ← map_mul, HahnSeries.C_mul_eq_smul]

theorem exists_relation {ι : Type} [Fintype ι] (V : Submodule K K⸨X⸩) [FiniteDimensional K V] {v : ι → MvPowerSeries σ K⸨X⸩}
    (hv : ∀ i, Comb M V (v i)) (h : finrank K V < Fintype.card ι) : ∃ c : ι → M, c ≠ 0 ∧ ∑ i, up (c i).1 * v i = 0 := by
  let e := finBasis K V
  let T : (Fin (finrank K V) → M) →+ MvPowerSeries σ K⸨X⸩ :=
    .mk' (fun r => ∑ j, up (r j).1 * C (e j).1) (by simp [add_mul, Finset.sum_add_distrib])
  have hT (c : M) (r) : T (c • r) = up c.1 * T r := by simp [T, Finset.mul_sum, mul_assoc]
  have this (i : ι) : ∃ r, T r = v i := by
    obtain ⟨κ, _, c, b, hb, eq⟩ := hv i
    refine ⟨∑ j, c j • fun k => algebraMap K M (e.repr ⟨b j, hb j⟩ k), ?_⟩
    rw [eq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    congr 1
    have := congrArg (fun v : V => (C v.1 : MvPowerSeries σ K⸨X⸩)) (e.sum_repr ⟨b j, hb j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, ← up_C_mul_C] at this
    exact this
  choose r hr using this
  obtain ⟨c, hc, i, hi⟩ := (Fintype.not_linearIndependent_iff (R := M) (v := r)).1 fun li => h.not_ge (by simpa using li.fintype_card_le_finrank)
  exact ⟨c, fun h => hi (congrFun h i), by simpa only [map_sum, hT, hr, map_zero] using congrArg T hc⟩

def IsCurve.poles (n : ℕ) : Submodule K K⸨X⸩ where
  carrier := {f | f ∈ O ∧ ∀ k ≤ -(n : ℤ), f.coeff k = 0}
  add_mem' a b := ⟨add_mem a.1 b.1, fun k hk => by simp [a.2 k hk, b.2 k hk]⟩
  zero_mem' := by simp
  smul_mem' c f h := ⟨by simpa [HahnSeries.single_zero_mul_eq_smul] using mul_mem (hO.const c) h.1, fun k hk => by simp [h.2 k hk]⟩

namespace IsCurve

theorem mem_poles {n : ℕ} {f} (h : f ∈ O) (ho : -(n : ℤ) < f.order) : f ∈ hO.poles n :=
  ⟨h, fun _ hk => HahnSeries.coeff_eq_zero_of_lt_order (hk.trans_lt ho)⟩

theorem poles_zero : hO.poles 0 = ⊥ := eq_bot_iff.2 fun f h => by simpa using h.2 _ (hO.order_le f h.1)

theorem poles_succ (n : ℕ) : ∃ h, hO.poles (n + 1) ≤ hO.poles n ⊔ K ∙ h := by
  have key {f} (h : f ∈ hO.poles (n + 1)) (h0 : f.coeff (-n) = 0) : f ∈ hO.poles n :=
    ⟨h.1, fun k hk => hk.eq_or_lt.elim (· ▸ h0) fun _ => h.2 k (by omega)⟩
  by_cases! H : ∃ h ∈ hO.poles (n + 1), h.coeff (-n) ≠ 0
  · obtain ⟨h, hh, h0⟩ := H
    refine ⟨h, fun f hf => ?_⟩
    rw [← sub_add_cancel f ((f.coeff (-n) / h.coeff (-n)) • h)]
    exact Submodule.add_mem_sup (key (sub_mem hf (Submodule.smul_mem _ _ hh)) (by simp [h0])) (Submodule.mem_span_singleton.2 ⟨_, rfl⟩)
  · exact ⟨0, fun f hf => Submodule.mem_sup_left (key hf (H f hf))⟩

instance (n : ℕ) : FiniteDimensional K (hO.poles n) := by
  induction n with
  | zero => rw [hO.poles_zero]; infer_instance
  | succ n ih => obtain ⟨h, hh⟩ := hO.poles_succ n; exact Submodule.finiteDimensional_of_le hh

theorem finrank_poles (N n : ℕ) : finrank K (hO.poles (N + n)) ≤ finrank K (hO.poles N) + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h, hh⟩ := hO.poles_succ (N + n)
    have : finrank K (K ∙ h) ≤ 1 := by simpa using finrank_span_le_card (R := K) {h}
    exact (Submodule.finrank_mono hh).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega))

theorem exists_multiple {n : ℕ} {F} (hF : Comb M (hO.poles (n + 1)) F) (h0 : F ≠ 0) :
    ∃ (Q : (MvPowerSeries σ K)[X]) (H : _) (L : ℤ), Q ≠ 0 ∧ Q.natDegree ≤ n ∧ (∀ k, Q.coeff k ∈ M) ∧ Supp (Ici L) H ∧ ev Q = F * H := by
  obtain ⟨f, hf, f0, hx⟩ := hO.frac
  set a := (HahnSeries.single 1 1 * f) ^ n with ha
  have a0 : a ≠ 0 := by simp [a, f0]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℤ) < a.order := ⟨a.order.natAbs + 1, by omega⟩
  let e := finBasis K (hO.poles N)
  obtain ⟨c, c0, hc⟩ := exists_relation (M := M) (hO.poles (N + n))
    (v := Sum.elim (fun i : Fin (n + 1) => xp (-(i : ℕ)) * C a) fun j => F * C (e j).1) (by
      rintro (i | j)
      · refine ⟨Unit, inferInstance, 1, fun _ => HahnSeries.single (-(i : ℕ) : ℤ) 1 * a, fun _ => hO.mem_poles ?_ ?_, by simp [xp]⟩
        · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le i.is_le
          convert mul_mem (pow_mem hf i) (pow_mem hx j) using 1
          generalize (i : ℕ) = i at hj
          rw [ha, hj, pow_add, ← mul_assoc, mul_pow _ f i, ← mul_assoc]
          simp
        · rw [HahnSeries.order_mul (by simp) a0, HahnSeries.order_single one_ne_zero]; omega
      · refine hF.mul_C fun v hv => ⟨mul_mem hv.1 (e j).2.1, fun k hk => by_contra fun h => ?_⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := HahnSeries.support_mul_subset h
        have := mt (hv.2 x) hx
        have := mt ((e j).2.2 y) hy
        grind) (by have := hO.finrank_poles N n; simp; omega)
  let Q := ∑ i : Fin (n + 1), Polynomial.monomial i (c (.inl i)).1
  let H := ∑ j, up (c (.inr j)).1 * C (e j).1
  have eq : ev Q * C a + F * H = 0 := by
    simp only [← hc, Fintype.sum_sum_type, Q, H, map_sum, ev_monomial, Finset.sum_mul, Finset.mul_sum, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm F]
  have sH : Supp (Ici (-N : ℤ)) H := supp_sum _ fun j k hk => (e j).2.2 k (by grind)
  refine ⟨Q, -H * C a⁻¹, -N + a⁻¹.order, fun q0 => c0 (funext ?_), ?_, fun k => ?_, sH.neg.mul (supp_C _), ?_⟩
  · rintro (i | j)
    · simpa [Q, Polynomial.coeff_monomial, Fin.val_inj] using congrArg (·.coeff i) q0
    · have H0 : H = 0 := by simpa [q0, h0] using eq
      ext α
      refine Fintype.linearIndependent_iff.1 e.linearIndependent (fun j => coeff α (c (.inr j)).1) (Subtype.ext ?_) j
      simpa [H, coeff_up, HahnSeries.single_zero_mul_eq_smul] using congrArg (coeff α) H0
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans i.is_le
  · simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    exact sum_mem fun i _ => by split_ifs <;> simp
  · have : (C a : MvPowerSeries σ K⸨X⸩) * C a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ a0, map_one]
    linear_combination C a⁻¹ * eq - ev Q * this

theorem coeff_mem (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) {P : (MvPowerSeries σ K)[X]} {v}
    (hF : Comb M (hO.poles (P.natDegree + 1)) (ev P * v)) (h0 : v ≠ 0) (hv : Supp (Ici 0) v) (h1 : constantCoeff (ev P) = 1) (hP : P.coeff 0 = 1) (k) :
    P.coeff k ∈ M := by
  obtain ⟨Q, H, L, q0, hd, hQ, sH, eq⟩ := hO.exists_multiple hF (mul_ne_zero (ne_zero_of_one h1) h0)
  rw [mul_assoc] at eq
  obtain ⟨D, hD⟩ := (hv.mul sH : Supp (Ici L) _).exists_ev (Supp.of_mul (supp_ev le_rfl).mono h1 (eq ▸ (supp_ev hd).mono))
  obtain rfl : Q = P * D := ev_injective (by rw [eq, map_mul, hD])
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul q0) (right_ne_zero_of_mul q0)] at hd
  obtain ⟨d, rfl⟩ := Polynomial.natDegree_eq_zero.1 (show D.natDegree = 0 by omega)
  exact hM d (by simpa [hP] using hQ 0) (by rintro rfl; simp at q0) _ (by simpa only [Polynomial.coeff_mul_C, mul_comm d] using hQ k)

end IsCurve
end PCurvatureTheory.Abel
end

-- PCurvature.AbelianIntegrals.DivisorMultiplication
noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries Set Matrix
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] [CharZero K] {w : PowerSeries K} {O : Subring K⸨X⸩} {M : Subalgebra K (MvPowerSeries σ K)} {g : ℕ}
  {μ : Fin g → MvPowerSeries σ K} {f f' : MvPowerSeries σ K⸨X⸩}

def pol (μ : Fin g → MvPowerSeries σ K) : (MvPowerSeries σ K)[X] := 1 - ∑ i : Fin g, Polynomial.monomial (i + 1) (μ i)

theorem coeff_pol_zero : (pol μ).coeff 0 = 1 := by simp [pol, Polynomial.coeff_monomial]

theorem coeff_pol_succ (i : Fin g) : (pol μ).coeff (i + 1) = -μ i := by simp [pol, Polynomial.coeff_monomial, Polynomial.coeff_one, Fin.val_inj]

theorem natDegree_pol_le : (pol μ).natDegree ≤ g :=
  (Polynomial.natDegree_sub_le _ _).trans <| max_le (by simp) <|
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans i.2

theorem natDegree_pol (h : ∀ i, μ i ≠ 0) : (pol μ).natDegree = g := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero natDegree_pol_le ?_
  obtain _ | g := g
  · simp [coeff_pol_zero]
  · exact (coeff_pol_succ (Fin.last g)).trans_ne (neg_ne_zero.2 (h _))

theorem pol_ne_zero : pol μ ≠ 0 := fun h => by simpa [h] using coeff_pol_zero (μ := μ)

theorem ev_pol : ev (pol μ) = 1 - ∑ i : Fin g, up (μ i) * xp (-(i + 1 : ℕ)) := by simp only [pol, map_sub, map_one, map_sum, ev_monomial]

theorem co_ev_pol (i : Fin g) : co (-(i + 1 : ℕ)) (ev (pol μ)) = -μ i := by
  rw [co_ev, if_pos (by omega), Int.natAbs_neg, Int.natAbs_natCast, coeff_pol_succ]

theorem constantCoeff_ev_pol (h : ∀ i, constantCoeff (μ i) = 0) : constantCoeff (ev (pol μ)) = 1 := by simp [ev_pol, constantCoeff_up, h]

theorem Supp.exists_pol (h : Supp (Ico (-g : ℤ) 0) (f - 1)) (h1 : constantCoeff f = 1) :
    ∃ μ : Fin g → _, (∀ i, constantCoeff (μ i) = 0) ∧ ev (pol μ) = f := by
  refine ⟨fun i => -co (-(i + 1 : ℕ)) f, fun i => ?_, co_ext fun k => ?_⟩
  · rw [map_neg, constantCoeff_co, h1, HahnSeries.coeff_one, if_neg (by omega), neg_zero]
  by_cases hk : k ∈ Ico (-g : ℤ) 0
  · obtain ⟨i, rfl⟩ : ∃ i : Fin g, k = -(i + 1 : ℕ) := ⟨⟨k.natAbs - 1, by grind⟩, by grind⟩
    rw [co_ev_pol, neg_neg]
  · rw [sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h k hk)), co_one, co_ev]
    split_ifs with _ h0
    · simp [h0, coeff_pol_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (natDegree_pol_le.trans_lt (by grind))
    · omega
    · rfl

theorem coeff_single_mul (hf : constantCoeff f = 1) (hf' : constantCoeff f' = 1) (i : σ) :
    coeff (.single i 1) (f * f') = coeff (.single i 1) f + coeff (.single i 1) f' := by
  have (f : MvPowerSeries σ K⸨X⸩) : coeff (.single i 1) f = constantCoeff (pderiv _ i f) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
  simp [this, hf, hf', add_comm]

theorem coeff_single_pow (hf : constantCoeff f = 1) (i : σ) (m : ℕ) : coeff (.single i 1) (f ^ m) = m • coeff (.single i 1) f := by
  classical
  induction m with
  | zero => simp [coeff_one]
  | succ m ih => rw [pow_succ, coeff_single_mul (by simp [hf]) hf, ih, succ_nsmul]

theorem exists_solve (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) {N : ℕ} (A : Matrix (Fin N) (Fin N) M) (b : Fin N → M)
    (h : (A.map (constantCoeff ·.1)).det ≠ 0) : ∃ c, A *ᵥ c = b := by
  have h0 : constantCoeff A.det.1 ≠ 0 := (RingHom.map_det (constantCoeff.comp M.val.toRingHom) A).trans_ne h
  have e := MvPowerSeries.mul_inv_cancel _ h0
  have : IsUnit A.det := .of_mul_eq_one ⟨A.det.1⁻¹, hM _ A.det.2 (left_ne_zero_of_mul_eq_one e) _ (e ▸ one_mem M)⟩ (Subtype.ext e)
  exact mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 this) b

theorem IsCurve.exists_function (hO : IsCurve w O) (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) (hg : ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n)
    {N : ℕ} (hf : Supp (Icc (-N : ℤ) 0) f) (h1 : constantCoeff f = 1) (e : f * f' = 1) (hc : ∀ h ∈ O, ∀ k, co k (C h * f') ∈ M)
    (hd : ∀ i, ∀ k < (-g : ℤ), (coeff (.single i 1) f).coeff k = 0) :
    ∃ G, Supp (Ici (-g : ℤ)) G ∧ constantCoeff G = 1 ∧ Comb M (hO.poles (N + g + 1)) (f * G) ∧ ∀ i, coeff (.single i 1) (f * G) = 0 := by
  classical
  choose h hh ho using fun j : Fin N => hg (g + 1 + j) (by omega)
  have h1' : constantCoeff f' = 1 := by simpa [h1] using congrArg constantCoeff e
  let A₀ : Matrix (Fin N) (Fin N) K := .of fun k j => (h j).coeff (-(g + 1 + k : ℕ))
  have det : A₀.det ≠ 0 := by
    rw [det_of_isUpperTriangular (M := A₀) fun k j (hj : j < k) => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; omega)]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    have : h j ≠ 0 := fun h0 => by have := ho j; simp only [h0, HahnSeries.order_zero] at this; omega
    simpa only [A₀, of_apply, ← ho, ne_eq, HahnSeries.coeff_order_eq_zero]
  obtain ⟨c, eq⟩ := exists_solve hM (.of fun k j => ⟨_, hc _ (hh j) (-(g + 1 + k : ℕ))⟩) (fun k => -⟨_, hc 1 (one_mem O) (-(g + 1 + k : ℕ))⟩) (by
    convert det; ext k j; simp [constantCoeff_co, h1', A₀])
  set H := ∑ j, up (c j).1 * C (h j) with hH
  have zero (α) (hα : ∀ k : Fin N, (coeff α H).coeff (-(g + 1 + k : ℕ)) = 0) : coeff α H = 0 := by
    have := congrFun (eq_zero_of_mulVec_eq_zero det (v := fun j => coeff α (c j).1) (funext fun k => by
      rw [Pi.zero_apply, ← hα k, ← coeff_co]; simp [H, A₀, mulVec, dotProduct, co_up_mul, co_C, mul_comm (coeff α _)]))
    simp_all only [Pi.zero_apply, map_sum, coeff_mul_C, coeff_up, map_zero, zero_mul, Finset.sum_const_zero]
  have low (j) (k : ℤ) (hk : k < -N - g) : (h j).coeff k = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; omega)
  have mid (k : Fin N) : co (-(g + 1 + k : ℕ)) ((1 + H) * f') = 0 := by
    have := congrArg M.val (congrFun eq k)
    simp only [mulVec, dotProduct, map_sum, map_mul, map_neg, of_apply, Subalgebra.val_apply, map_one, mul_comm _ (c _).1] at this
    simp only [H, add_mul, Finset.sum_mul, mul_assoc, map_add, map_sum, co_up_mul, this, add_neg_cancel]
  have fG : f * ((1 + H) * f') = 1 + H := by linear_combination (1 + H) * e
  have H0 : constantCoeff H = 0 := zero 0 fun k => by
    have := congrArg constantCoeff (mid k)
    rwa [constantCoeff_co, map_mul, h1', mul_one, map_add, map_one, HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by omega), zero_add] at this
  generalize (1 + H) * f' = G at mid fG
  have G1 : constantCoeff G = 1 := by simpa [h1, H0] using congrArg constantCoeff fG
  refine ⟨G, ?_, G1, ?_, fun i => ?_⟩
  · obtain ⟨G', hG⟩ := exists_part (-g) G
    have s1 : Supp (Ici (-g : ℤ)) G' := fun k hk => by rw [hG, if_neg (by grind)]
    have s2 : Supp (Iio (-N - g : ℤ)) (G - G') := fun k hk => by
      rw [map_sub, hG]
      split_ifs
      · exact sub_self _
      · obtain ⟨j, rfl⟩ : ∃ j : Fin N, k = -(g + 1 + j : ℕ) := ⟨⟨k.natAbs - 1 - g, by grind⟩, by grind⟩
        rw [mid, sub_self]
    have s3 : Supp (Ici (-N - g : ℤ)) (f * (G - G')) := by
      rw [mul_sub, fG]; exact (Supp.add supp_one (supp_sum _ fun j k hk => low j k (by grind))).sub (hf.mul s1)
    have s4 : Supp (Iio (-N - g : ℤ)) (f * (G - G')) := hf.mul s2
    have : f * (G - G') = 0 := co_ext fun k => if hk : k < -N - g then s3 k (by grind) else s4 k hk
    rwa [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (ne_zero_of_one h1))]
  · refine ⟨Option (Fin N), inferInstance, (·.elim 1 c), (·.elim 1 h), ?_, by simp [fG, H]⟩
    rintro (_ | j)
    · exact hO.mem_poles (one_mem O) (by simp only [Option.elim_none, HahnSeries.order_one]; omega)
    · exact ⟨hh j, fun k hk => low j k (by omega)⟩
  · have : coeff (.single i 1) (f * G) = coeff (.single i 1) H := by simp [fG, coeff_one]
    refine this.trans (zero _ fun k => ?_)
    rw [← this, coeff_single_mul h1 G1, HahnSeries.coeff_add, hd i _ (by omega), ← coeff_co, mid, map_zero, add_zero]

def integral (w : PowerSeries K) (f : MvPowerSeries σ K⸨X⸩) : MvPowerSeries σ K := -co (-1) (C (w : K⸨X⸩) * Log f)

theorem IsCurve.integral_eq_zero (hO : IsCurve w O) {n} (h : Comb M (hO.poles n) f) (h1 : constantCoeff f = 1) : integral w f = 0 := by
  obtain ⟨f', rfl⟩ : ∃ f', MvPowerSeries.map O.subtype f' = f := by
    refine ⟨fun α => ⟨coeff α f, ?_⟩, rfl⟩
    obtain ⟨ι, _, c, b, hb, rfl⟩ := h
    simp only [map_sum, coeff_mul_C, coeff_up]
    exact sum_mem fun j _ => mul_mem (hO.const _) (hb j).1
  refine neg_eq_zero.2 (MvPowerSeries.ext fun α => ?_)
  rw [coeff_co, coeff_C_mul, mul_comm]
  refine Log_vanish ((HahnSeries.coeff.addMonoidHom (-1)).comp (.mulRight (w : K⸨X⸩))) h1 α fun d _ => hO.res _ ?_
  rw [← map_one (MvPowerSeries.map O.subtype), ← map_sub, ← map_pow, coeff_map]
  exact Subtype.prop _

theorem coeff_mem_of_mul {P Q : (MvPowerSeries σ K)[X]} (h0 : P.coeff 0 = 1) (hP : ∀ k, P.coeff k ∈ M) (h : ∀ k, (Q * P).coeff k ∈ M) (k) :
    Q.coeff k ∈ M := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  have := h k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * P.coeff j), Finset.sum_range_succ, Nat.sub_self, h0,
    mul_one] at this
  exact (add_mem_cancel_left (sum_mem fun i hi => mul_mem (ih i (by simpa using hi)) (hP _))).1 this

theorem IsCurve.exists_expanding (hO : IsCurve w O) {M : Subalgebra K (MvPowerSeries (Fin g) K)} (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M)
    (hX : ∀ i, X i ∈ M) (hg : ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n) {m : ℕ} (hm : 0 < m) {f' : MvPowerSeries (Fin g) K⸨X⸩}
    (e : ev (pol X) ^ m * f' = 1) (hc : ∀ h ∈ O, ∀ k, co k (C h * f') ∈ M) :
    ∃ μ : Fin g → MvPowerSeries (Fin g) K, (∀ j, constantCoeff (μ j) = 0) ∧ (∀ i j, coeff (.single i 1) (μ j + m • X j) = 0) ∧ (∀ j, μ j ∈ M) ∧
      integral w (ev (pol μ)) = -(m • integral w (ev (pol X))) := by
  have f1 : constantCoeff (ev (pol (X : Fin g → MvPowerSeries (Fin g) K))) = 1 := constantCoeff_ev_pol (by simp)
  have fm : constantCoeff (ev (pol (X : Fin g → MvPowerSeries (Fin g) K)) ^ m) = 1 := by simp [f1]
  obtain ⟨G, sG, G1, hF, d1⟩ := hO.exists_function hM hg (N := m * g) (by rw [← map_pow]; exact supp_ev (Polynomial.natDegree_pow_le_of_le m natDegree_pol_le))
    fm e hc fun i k hk => by simp [-nsmul_eq_mul, coeff_single_pow f1, ← coeff_co, supp_ev (n := g) (natDegree_pol_le (μ := (X : Fin g → MvPowerSeries (Fin g) K))) k (by grind)]
  obtain ⟨E, v, rfl, E1, v1, sE, sv⟩ := sG.exists_factor G1
  obtain ⟨μ, μ0, rfl⟩ := sE.exists_pol E1
  have first (i j) : coeff (.single i 1) (μ j + m • X j) = 0 := by
    have := congrArg (·.coeff (-(j + 1 : ℕ))) (d1 i)
    simp only [coeff_single_mul fm G1, coeff_single_mul E1 v1, coeff_single_pow f1, HahnSeries.coeff_add, HahnSeries.coeff_smul, ← coeff_co, co_ev_pol,
      sv (-(j + 1 : ℕ)) (by grind), map_neg, map_zero, HahnSeries.coeff_zero] at this
    rw [map_add, map_nsmul]
    linear_combination -this
  refine ⟨μ, μ0, first, fun j => ?_, ?_⟩
  · have deg : (pol (X : Fin g → MvPowerSeries (Fin g) K) ^ m * pol μ).natDegree = m * g + g := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ pol_ne_zero) pol_ne_zero, Polynomial.natDegree_pow,
        natDegree_pol fun i h => by simpa using congrArg (coeff (.single i 1)) h,
        natDegree_pol fun i h => by have := first i i; rw [h, zero_add, map_nsmul] at this; simp [hm.ne'] at this]
    have mem := hO.coeff_mem hM (P := pol X ^ m * pol μ) (v := v) (by rwa [deg, map_mul, map_pow, mul_assoc]) (ne_zero_of_one v1) sv (by simp [f1, E1])
      (by simp only [← Polynomial.constantCoeff_apply, map_mul, map_pow]; simp [coeff_pol_zero])
    have hP (k) : (pol X).coeff k ∈ M := by
      simp only [pol, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact sub_mem (by split_ifs <;> simp) (sum_mem fun i _ => by split_ifs <;> simp [hX])
    have key (m : ℕ) : (∀ k, (pol X ^ m * pol μ).coeff k ∈ M) → ∀ k, (pol μ).coeff k ∈ M := by
      induction m with
      | zero => simp
      | succ m ih => exact fun h => ih (coeff_mem_of_mul coeff_pol_zero hP (by rwa [mul_right_comm, ← pow_succ]))
    simpa [coeff_pol_succ] using key m mem (j + 1)
  · have := hO.integral_eq_zero hF (by rw [map_mul, fm, G1, mul_one])
    have sw : Supp (σ := Fin g) (Ici 0) (C (w : K⸨X⸩)) := fun k hk => by rw [co_C, PowerSeries.coeff_coe, if_pos (by grind), map_zero]
    have z := (sw.mul ((sv.sub supp_one).log v1) : Supp (Ici 0) _) (-1) (by simp)
    simp only [integral, Log_mul fm G1, Log_mul E1 v1, Log_pow f1, mul_add, mul_smul_comm, map_add, map_nsmul, z] at this ⊢
    linear_combination this

end PCurvatureTheory.Abel
end

-- PCurvature.AbelianIntegrals.GeneralDivisorWeights
noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries
open scoped LaurentSeries
variable {K : Type} [Field K] [CharZero K] {g : ℕ}

def wt (α : Fin g →₀ ℕ) : ℕ := ∑ i, α i * (i + 1)

theorem wt_le (α : Fin g →₀ ℕ) : wt α ≤ g * α.degree := by
  rw [Finsupp.degree_eq_sum, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ i.2

theorem wt_single (i : Fin g) (n : ℕ) : wt (.single i n) = n * (i + 1) := by simp [wt, Finsupp.single_apply]

def tw : MvPowerSeries (Fin g) K →+* MvPowerSeries (Fin g) K⸨X⸩ := (rescale fun i : Fin g => HahnSeries.single (-(i + 1 : ℕ) : ℤ) 1).comp up

theorem coeff_tw (b : MvPowerSeries (Fin g) K) (α) : coeff α (tw b) = HahnSeries.single (-wt α : ℤ) (coeff α b) := by
  have (s : Finset (Fin g)) : ∏ i ∈ s, HahnSeries.single (-(i + 1 : ℕ) : ℤ) (1 : K) ^ α i = HahnSeries.single (-(∑ i ∈ s, α i * (i + 1) : ℕ) : ℤ) 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => rw [Finset.prod_cons, ih, Finset.sum_cons, HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul]; congr 2; push_cast; ring
  rw [tw, RingHom.comp_apply, coeff_rescale, Finsupp.prod_pow, this, coeff_up, HahnSeries.single_mul_single, add_zero, one_mul, wt]

theorem coeff_co_tw (h : K⸨X⸩) (b : MvPowerSeries (Fin g) K) (k α) : coeff α (co k (C h * tw b)) = h.coeff (k + wt α) * coeff α b := by
  rw [coeff_co, coeff_C_mul, coeff_tw, HahnSeries.coeff_mul_single, sub_neg_eq_add]

theorem ev_pol_X : ev (pol X) = tw (1 - ∑ i, X i : MvPowerSeries (Fin g) K) := by
  rw [ev_pol, map_sub, map_one, map_sum]
  congr 2 with i α : 2
  rw [coeff_tw, xp, coeff_mul_C, coeff_up, coeff_X]
  split_ifs with h <;> simp [h, wt_single]

section
variable {μ : Fin g → MvPowerSeries (Fin g) K} (h : ∀ j, constantCoeff (μ j) = 0)
include h

theorem hasSubst_up : HasSubst fun j => up (μ j) := hasSubst_of_constantCoeff_zero (by simp [constantCoeff_up, h])

theorem subst_co (k) (f : MvPowerSeries (Fin g) K⸨X⸩) : subst μ (co k f) = co k (subst (fun j => up (μ j)) f) := by
  ext e
  rw [coeff_co, coeff_subst (hasSubst_of_constantCoeff_zero h), coeff_subst (hasSubst_up h)]
  refine Eq.trans (finsum_congr fun d => ?_) (map_finsum (HahnSeries.coeff.addMonoidHom k) (coeff_subst_finite (hasSubst_up h) f e)).symm
  simp only [← map_pow, ← map_finsuppProd, coeff_up, smul_eq_mul, HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_mul_single_zero, coeff_co]

theorem subst_ev_pol : subst (fun j => up (μ j)) (ev (pol (X : Fin g → MvPowerSeries (Fin g) K))) = ev (pol μ) := by
  have h2 := hasSubst_up h
  rw [ev_pol, ev_pol, ← coe_substAlgHom h2, map_sub, map_one, map_sum]
  simp only [map_mul, coe_substAlgHom, xp, subst_C, show ∀ i, up (X i : MvPowerSeries (Fin g) K) = X i from map_X _, subst_X h2, subst_mul h2]

theorem subst_integral (w : PowerSeries K) :
    subst μ (integral w (ev (pol (X : Fin g → MvPowerSeries (Fin g) K)))) = integral w (ev (pol μ)) := by
  have h2 := hasSubst_up h
  rw [integral, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h), map_neg, coe_substAlgHom, subst_co h, subst_mul h2, subst_C,
    subst_Log h2 (constantCoeff_ev_pol (by simp)), integral, subst_ev_pol h]

end

variable (K g) in
def geom : MvPowerSeries (Fin g) K := (1 - ∑ i, X i)⁻¹

theorem mul_geom : (1 - ∑ i, X i) * geom K g = 1 := MvPowerSeries.mul_inv_cancel _ (by simp)

variable (K g) in
def newton : MvPowerSeries (Fin g) K := ∑ i : Fin g, (i + 1 : ℕ) • (X i * geom K g)

theorem coeff_X_mul (i : Fin g) (f : MvPowerSeries (Fin g) K) (α) : coeff α (X i * f) = if α i = 0 then 0 else coeff (α - .single i 1) f := by
  simp [X_def, coeff_monomial_mul, Nat.one_le_iff_ne_zero]

theorem coeff_integral (u : PowerSeries K) (α : Fin g →₀ ℕ) :
    coeff α (integral (PowerSeries.derivative K u) (ev (pol X))) = PowerSeries.coeff (wt α) u * coeff α (newton K g) := by
  have f1 : constantCoeff (1 - ∑ i, X i : MvPowerSeries (Fin g) K) = 1 := by simp
  have hl : Log (tw (1 - ∑ i, X i : MvPowerSeries (Fin g) K)) = tw (Log (1 - ∑ i, X i)) := by
    simp only [tw, RingHom.comp_apply, rescale_eq_subst]
    rw [← subst_Log (.smul_X _) (by rw [constantCoeff_up, f1]; rfl), up, map_Log _ f1]
  have hd (i) : geom K g = -pderiv _ i (Log (1 - ∑ i, X i)) := mul_left_cancel₀ (ne_zero_of_one f1) <| by
    rw [mul_geom, mul_neg, mul_pderiv_Log f1]; simp [pderiv_X]
  rw [integral, ev_pol_X, hl, map_neg, coeff_co_tw]
  generalize Log (1 - ∑ i, X i : MvPowerSeries (Fin g) K) = l at hd
  have euler (i) : coeff α (X i * geom K g) = -(α i * coeff α l) := by
    rw [coeff_X_mul]
    split_ifs with h
    · simp [h]
    · rw [hd i, map_neg, coeff_pderiv, tsub_add_cancel_of_le (by simpa [Nat.one_le_iff_ne_zero])]
      simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h), mul_comm]
  have : coeff α (newton K g) = -(wt α * coeff α l) := by
    simp only [newton, map_sum, map_nsmul, euler, wt, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul]; push_cast; ring
  rw [this]
  obtain _ | n := wt α
  · simp [PowerSeries.coeff_coe]
  · rw [show (-1 + (n + 1 : ℕ) : ℤ) = n by omega, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]; push_cast; ring

theorem isIntegral_newton (α) : IsIntegral ℤ (coeff α (newton K g)) := by
  obtain ⟨b, hb⟩ := (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 - ∑ i, X i : MvPowerSeries (Fin g) ℤ)).exists_left_inv
  have h : geom K g = map (algebraMap ℤ K) b :=
    (MvPowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 (by simpa using congrArg (map (algebraMap ℤ K)) hb)
  have : newton K g = map (algebraMap ℤ K) (∑ i : Fin g, (i + 1 : ℕ) • (X i * b)) := by simp [newton, h]
  rw [this, coeff_map]
  exact isIntegral_algebraMap

theorem coeff_newton_single (n : ℕ) : coeff (.single 0 n) (newton K (g + 1)) = if n = 0 then 0 else 1 := by
  have step (n : ℕ) : coeff (.single 0 n) (geom K (g + 1)) = 1 := by
    induction n with
    | zero => simp [geom]
    | succ n ih =>
      have := congrArg (coeff (.single 0 (n + 1))) (mul_geom (K := K) (g := g + 1))
      rw [sub_mul, Finset.sum_mul] at this
      simpa [coeff_X_mul, Fin.sum_univ_succ, coeff_one, ih, sub_eq_zero] using this
  simp only [newton, map_sum, map_nsmul, coeff_X_mul, Fin.sum_univ_succ, map_add, ← Finsupp.single_tsub, step]
  simp

end PCurvatureTheory.Abel
end

-- PCurvature.EquivalentForms.Eisenstein
section
namespace PCurvatureTheory
open NumberField Finset
open scoped PowerSeries Polynomial

open Polynomial in
theorem exists_simple_root {R B : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing B] [Algebra R B]
    (hi : Function.Injective (algebraMap R B)) {y : B} (h : IsAlgebraic R y) : ∃ P : R[X], aeval y P = 0 ∧ aeval y P.derivative ≠ 0 := by
  obtain ⟨P, h0, hP⟩ := h
  induction P using (degree_lt_wf (R := R)).induction with | _ P ih
  by_cases h : aeval y P.derivative = 0
  · refine ih _ (degree_derivative_lt h0) (fun e => h0 ?_) h
    rw [eq_C_of_derivative_eq_zero e] at hP ⊢
    simpa [map_eq_zero_iff _ hi] using hP
  · exact ⟨P, hP, h⟩

open PowerSeries
variable {K : Type*} [Field K] [NumberField K] {y : K⟦X⟧}

theorem Eisenstein.exists_tail (h : IsAlgebraic K[X] y) : ∃ w : K⟦X⟧, y ∈ Algebra.adjoin K {X, w} ∧ ∃ g ∈ Algebra.adjoin K {X, w}, w = X * g := by
  have ha (f : K[X]) : algebraMap K[X] K⟦X⟧ f = f := by simp [algebraMap_apply']
  have cut {n : ℕ} {f : K[X]} (h : X ^ n ∣ (f : K⟦X⟧)) : ∃ g : K[X], (f : K⟦X⟧) = X ^ n * (g : K⟦X⟧) := by
    obtain ⟨g, rfl⟩ : Polynomial.X ^ n ∣ f := by simpa [X_pow_dvd_iff, Polynomial.X_pow_dvd_iff] using h
    exact ⟨g, by simp⟩
  obtain ⟨P, h0, h1⟩ := exists_simple_root (fun f g => by simp [ha]) h
  obtain ⟨e, c, U, hc, hU⟩ : ∃ (e : ℕ) (c : K) (U : K⟦X⟧), c ≠ 0 ∧ P.derivative.aeval y = X ^ e * (X * U + C c) :=
    ⟨_, _, _, constantCoeff_divXPowOrder_eq_zero_iff.not.2 h1, X_pow_order_mul_divXPowOrder.symm.trans (congrArg _ (eq_X_mul_shift_add_const _))⟩
  obtain ⟨z, t, rfl⟩ : ∃ (z : K⟦X⟧) (t : K[X]), y = X ^ (e + 2) * z + (t : K⟦X⟧) := ⟨_, _, eq_X_pow_mul_shift_add_trunc _ y⟩
  let B := Algebra.adjoin K {X, X * z}
  have hX : X ∈ B := Algebra.subset_adjoin (by simp)
  have hw : X * z ∈ B := Algebra.subset_adjoin (by simp)
  have hf (f : K[X]) : (f : K⟦X⟧) ∈ B := by
    rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (B.algebraMap_mem _) (pow_mem hX _)
  have hz : X ^ (e + 2) * z ∈ B := by rw [pow_succ, mul_assoc]; exact mul_mem (pow_mem hX _) hw
  have taylor (Q : K[X][X]) : ∃ k ∈ B, Q.aeval (X ^ (e + 2) * z + (t : K⟦X⟧)) =
      ((Q.eval t : K[X]) : K⟦X⟧) + ((Q.derivative.eval t : K[X]) : K⟦X⟧) * (X ^ (e + 2) * z) + k * (X ^ (e + 2) * z) ^ 2 := by
    obtain ⟨k, hk⟩ := (Q.map Polynomial.C).exists_mul_sq_add_linear_part_eq_eval_add (.C t) .X
    refine ⟨k.aeval (X ^ (e + 2) * z), ?_, ?_⟩
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (ha _ ▸ hf _) (pow_mem hz _)
    · simp only [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hk
      have := congr(Polynomial.aeval (X ^ (e + 2) * z) $hk).trans (Polynomial.aeval_comp _)
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ha] at this
      rw [add_comm, ← this]
      ring
  obtain ⟨k, hk, e0⟩ := taylor P
  obtain ⟨l, -, e1⟩ := taylor P.derivative
  obtain ⟨v, hv⟩ := @cut (e + 1) (P.derivative.eval t - .C c * .X ^ e)
    ⟨U - ((P.derivative.derivative.eval t : K[X]) : K⟦X⟧) * X * z - l * X ^ (e + 3) * z ^ 2, by push_cast; linear_combination hU - e1⟩
  push_cast at hv
  obtain ⟨p, hp⟩ := @cut (2 * e + 2) (P.eval t)
    ⟨-(C c + X * (v : K⟦X⟧)) * z - k * (X * z) ^ 2, by linear_combination h0 - e0 - X ^ (e + 2) * z * hv⟩
  refine ⟨X * z, add_mem hz (hf t), z, ?_, rfl⟩
  have : c • z = -((p : K⟦X⟧) + (v : K⟦X⟧) * (X * z) + k * (X * z) ^ 2) := by
    rw [smul_eq_C_mul]
    exact X_pow_mul_cancel (k := 2 * e + 2) (by linear_combination h0 - e0 - X ^ (e + 2) * z * hv - hp)
  have : c • z ∈ B := this ▸ neg_mem (add_mem (add_mem (hf p) (mul_mem (hf v) hw)) (mul_mem hk (pow_mem hw 2)))
  simpa [hc] using B.smul_mem this c⁻¹

theorem eisenstein (h : IsAlgebraic K[X] y) : ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ ((M : K) ^ (n + 1) * PowerSeries.coeff n y) := by
  obtain ⟨w, hy, g, hg, e⟩ := Eisenstein.exists_tail h
  have nat (n : ℕ) : IsIntegral ℤ (n : K) := natCast_mem (integralClosure ℤ K) n
  have key {f} (hf : f ∈ Algebra.adjoin K {X, w}) : ∃ D : ℕ, 0 < D ∧ ∀ M n : ℕ,
      (∀ k ≤ n, IsIntegral ℤ ((M : K) ^ k * coeff k w)) → IsIntegral ℤ (D * (M : K) ^ n * coeff n f) := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      refine ⟨1, one_pos, fun M n h => ?_⟩
      obtain rfl | rfl := hf
      · by_cases h : n = 1 <;> simp [coeff_X, h, nat, isIntegral_zero]
      · simpa using h n le_rfl
    | algebraMap c =>
      obtain ⟨D, hD, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ c)).exists_integral_multiple
      refine ⟨D.natAbs, by simpa, fun M n _ => ?_⟩
      obtain ⟨D, rfl | rfl⟩ := D.eq_nat_or_neg <;> cases n <;> first | simpa using h | simp [isIntegral_zero]
    | add f g _ _ hf hg =>
      obtain ⟨⟨D, hD, hf⟩, E, hE, hg⟩ := hf, hg
      refine ⟨D * E, by positivity, fun M n h => ?_⟩
      convert ((nat E).mul (hf M n h)).add ((nat D).mul (hg M n h)) using 1 <;> try rfl
      simp only [map_add, Nat.cast_mul]; ring
    | mul f g _ _ hf hg =>
      obtain ⟨⟨D, hD, hf⟩, E, hE, hg⟩ := hf, hg
      refine ⟨D * E, by positivity, fun M n h => ?_⟩
      rw [coeff_mul, mul_sum]
      refine .sum _ fun i hi => ?_
      obtain rfl := mem_antidiagonal.1 hi
      convert (hf M i.1 fun k hk => h k (by omega)).mul (hg M i.2 fun k hk => h k (by omega)) using 1 <;> try rfl
      push_cast; ring
  obtain ⟨⟨D, hD, hg⟩, E, hE, hy⟩ := key hg, key hy
  have hw (n : ℕ) : IsIntegral ℤ (((D * E : ℕ) : K) ^ n * coeff n w) := by
    induction n using Nat.case_strong_induction_on with
    | hz => simp [e, isIntegral_zero]
    | hi n ih =>
      convert (nat E).mul (hg _ n ih) using 1 <;> try rfl
      rw [e, coeff_succ_X_mul]; push_cast; ring
  refine ⟨D * E, by positivity, fun n => ?_⟩
  convert (nat D).mul (hy _ n fun k _ => hw k) using 1 <;> try rfl
  push_cast; ring

theorem eisenstein_house (h : IsAlgebraic K[X] y) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, house (PowerSeries.coeff n y) ≤ C ^ (n + 1) := by
  obtain ⟨w, hy, g, hg, e⟩ := Eisenstein.exists_tail h
  let N (r : NNReal) (n : ℕ) (f : K⟦X⟧) : NNReal := ∑ k ∈ range n, ‖canonicalEmbedding K (coeff k f)‖₊ * r ^ k
  have mono (j : ℕ) (c : K) {r} (hr : r ≤ 1) (n) : N r n (monomial j c) ≤ ‖canonicalEmbedding K c‖₊ :=
    (sum_le_sum_of_ne_zero (t := {j}) fun k _ => by contrapose!; simp +contextual [coeff_monomial]).trans
      (by simpa using mul_le_of_le_one_right' (pow_le_one' hr j))
  have key {f} (hf : f ∈ Algebra.adjoin K {X, w}) : ∃ D, ∀ r ≤ 1, ∀ n, N r n w ≤ 1 → N r n f ≤ D := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain rfl | rfl := hf
      exacts [⟨_, fun r hr n _ => mono 1 1 hr n⟩, ⟨1, fun _ _ _ h => h⟩]
    | algebraMap c => exact ⟨_, fun r hr n _ => by simpa using mono 0 c hr n⟩
    | add f g _ _ hf hg =>
      obtain ⟨⟨D, hf⟩, E, hg⟩ := hf, hg
      refine ⟨D + E, fun r hr n h => le_trans ?_ (add_le_add (hf r hr n h) (hg r hr n h))⟩
      simp only [N, ← sum_add_distrib, map_add, ← add_mul]
      gcongr
      exact nnnorm_add_le _ _
    | mul f g _ _ hf hg =>
      obtain ⟨⟨D, hf⟩, E, hg⟩ := hf, hg
      refine ⟨D * E, fun r hr n h => le_trans ?_ (mul_le_mul' (hf r hr n h) (hg r hr n h))⟩
      simp only [N, sum_mul_sum]
      refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum_of_subset (range_subset_range.2 (n.sub_le i)))
      rw [← sum_range_diag_flip]
      refine sum_le_sum fun k _ => ?_
      grw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, nnnorm_sum_le, sum_mul]
      refine sum_le_sum fun i hi => ?_
      grw [map_mul, nnnorm_mul_le, mul_mul_mul_comm, pow_mul_pow_sub _ (mem_range_succ_iff.1 hi)]
  obtain ⟨⟨D, hg⟩, E, hy⟩ := key hg, key hy
  obtain ⟨c, h1, hD, hE⟩ : ∃ c, 1 ≤ c ∧ D ≤ c ∧ E ≤ c := ⟨1 ⊔ D ⊔ E, by simp⟩
  have h0 : 0 < c := one_pos.trans_le h1
  have hr := inv_le_one_of_one_le₀ h1
  have hw (n : ℕ) : N c⁻¹ n w ≤ 1 := by
    induction n with
    | zero => simp [N]
    | succ n ih =>
      refine le_trans ?_ (mul_inv_le_one_of_le₀ ((hg _ hr n ih).trans hD) h0.le)
      simp [N, sum_range_succ', e, sum_mul, pow_succ, mul_assoc]
  refine ⟨c, h1, fun n => ?_⟩
  have := ((single_le_sum_of_canonicallyOrdered (self_mem_range_succ n)).trans (hy _ hr _ (hw (n + 1)))).trans hE
  rwa [inv_pow, mul_inv_le_iff₀ (by positivity), ← pow_succ'] at this

end PCurvatureTheory
end

-- PCurvature.Basic.Denominators.IntegralityByValuations
noncomputable section
namespace PCurvatureTheory.Den
open Polynomial Matrix
open scoped PowerSeries
variable {K ι κ : Type*} [Field K]

theorem int_nat (n : ℕ) : IsIntegral ℤ (n : K) := natCast_mem (integralClosure ℤ K) n

theorem int_dvd {a b : ℕ} {x : K} (h : IsIntegral ℤ (a * x)) (hd : a ∣ b) : IsIntegral ℤ (b * x) := by
  obtain ⟨c, rfl⟩ := hd
  convert (int_nat c).mul h using 1 <;> try rfl
  push_cast; ring
theorem int_iff {x : K} : IsIntegral ℤ x ↔ ∀ V : ValuationSubring K, x ∈ V := by
  constructor
  · intro h V
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := V))
    exact y.2
  · intro h
    by_contra hx
    have : IsIntegrallyClosedIn (integralClosure ℤ K).toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ K) K)
    obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℤ K).toSubring) hx
    exact hV (h V)

theorem exists_prime (V : ValuationSubring K) : ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ¬ p ∣ n → ∀ x : K, n * x ∈ V → x ∈ V := by
  suffices ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ¬ p ∣ n → (n : IsLocalRing.ResidueField V) ≠ 0 by
    obtain ⟨p, hp, h⟩ := this
    refine ⟨p, hp, fun n hn x hx => ?_⟩
    obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit (n : V)).1 (by simpa using h n hn)).exists_left_inv
    have : (u : K) * n = 1 := by simpa using congrArg V.subtype hu
    simpa [← mul_assoc, this] using mul_mem u.2 hx
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField V) (ringChar (IsLocalRing.ResidueField V)) with h | h
  · exact ⟨_, h, fun n hn => by rwa [Ne, ringChar.spec]⟩
  · exact ⟨2, Nat.prime_two, fun n hn => by rw [Ne, ringChar.spec, h]; omega⟩

end PCurvatureTheory.Den
end

-- PCurvature.AbelianIntegrals.Main
section
namespace PCurvatureTheory
open MvPowerSeries NumberField NNReal
open scoped LaurentSeries PowerSeries Polynomial
variable {K : Type} [Field K] [NumberField K]

namespace Abel

theorem mem_conv_of_weights {g : ℕ} {r ρ : ℝ≥0} (h1 : ρ ≤ 1) {b f : MvPowerSeries (Fin g) K} (hb : b ∈ conv r) {v : ℕ → K} {A : ℝ}
    (hv : ∀ n, house (v n) * (ρ : ℝ) ^ n ≤ A) (h : ∀ α, coeff α f = v (wt α) * coeff α b) : f ∈ conv (ρ ^ g * r) := by
  refine Summable.of_nonneg_of_le (fun α => mul_nonneg (house_nonneg _) (by positivity)) (fun α => ?_) (Summable.mul_left A hb)
  have := house_nonneg (v (wt α))
  have := house_nonneg (coeff α b)
  calc _ ≤ house (v (wt α)) * house (coeff α b) * ((ρ : ℝ) ^ wt α * (r : ℝ) ^ α.degree) := by
        rw [h, NNReal.coe_mul, mul_pow, NNReal.coe_pow, ← pow_mul]
        gcongr ?_ * (?_ * _)
        exacts [house_mul_le _ _, pow_le_pow_of_le_one ρ.2 h1 (wt_le α)]
    _ ≤ _ := by rw [mul_mul_mul_comm]; gcongr; exact hv _

theorem exists_house_coe_le {ρ : ℝ≥0} (h0 : 0 < ρ) {y : K⟦X⟧} (h : y ∈ conv ρ) (k : ℤ) :
    ∃ A, ∀ n : ℕ, house ((y : K⸨X⸩).coeff (k + n)) * (ρ : ℝ) ^ n ≤ A := by
  obtain ⟨A, hA⟩ := exists_house_le h
  refine ⟨max 0 (A / (ρ : ℝ) ^ k), fun n => ?_⟩
  obtain hk | hk := lt_or_ge (k + n) 0
  · simp [PowerSeries.coeff_coe, hk, house]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
  refine le_max_of_le_right ((le_div_iff₀ (by positivity)).2 ?_)
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by positivity), add_comm (n : ℤ), hj, LaurentSeries.coeff_coe_powerSeries, zpow_natCast]
  have := hA (.single () j)
  rwa [Finsupp.degree_single] at this

theorem exists_conv_of_isAlgebraic {y : K⟦X⟧} (h : IsAlgebraic K[X] y) : ∃ r > 0, y ∈ conv r := by
  obtain ⟨C, -, hC⟩ := eisenstein_house h
  refine exists_mem_conv (C := C) fun α => ?_
  rw [Finsupp.unique_single α, Finsupp.degree_single]
  exact hC _

theorem two_le_order {σ : Type} {f : MvPowerSeries σ K} (h0 : constantCoeff f = 0) (h1 : ∀ i, coeff (.single i 1) f = 0) : 2 ≤ f.order := by
  refine nat_le_order (n := 2) fun α hα => ?_
  obtain h | h : α.degree = 0 ∨ α.degree = 1 := by omega
  · rwa [(Finsupp.degree_eq_zero_iff α).1 h]
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff α).1 h
    exact h1 i

end Abel

open Abel in
theorem algebraic_of_bounded {u : K⟦X⟧} (h : ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ (((M ^ (n+1) : ℕ) : K) * PowerSeries.coeff n u)) (hd : IsAlgebraic K[X] (PowerSeries.derivative K u)) : IsAlgebraic K[X] u := by
  obtain ⟨O, hO⟩ := exists_isCurve hd
  obtain ⟨g, hg⟩ := hO.gaps
  obtain ⟨η, hη, fin⟩ := hO.finite
  obtain ⟨ρ, ρ0, ρ1, cη, cw⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ η ∈ conv ρ ∧ PowerSeries.derivative K u ∈ conv ρ := by
    obtain ⟨a, a0, ha⟩ := exists_conv_of_isAlgebraic hη
    obtain ⟨b, b0, hb⟩ := exists_conv_of_isAlgebraic hd
    exact ⟨min 1 (min a b), by positivity, by simp, conv_anti (by simp) ha, conv_anti (by simp) hb⟩
  obtain ⟨r, r0, (hr : geom K (g + 1) ∈ _)⟩ := exists_inv_mem_conv (K := K) (σ := Fin (g + 1))
  obtain ⟨M, M0, hM⟩ := h
  have hc : integral (PowerSeries.derivative K u) (ev (pol X)) ∈ conv (σ := Fin (g + 1)) (ρ ^ (g + 1) * r) := by
    obtain ⟨A, hA⟩ := exists_house_coe_le ρ0 cw (-1)
    refine mem_conv_of_weights ρ1 (b := newton K _) (sum_mem fun i _ => nsmul_mem (mul_mem (X_mem_conv i) hr) _) (v := (PowerSeries.coeff · u))
      (A := max (house (PowerSeries.coeff 0 u)) A) ?_ (coeff_integral u)
    rintro (_ | n)
    · simp
    refine le_max_of_le_right (le_trans ?_ (hA (n + 1)))
    rw [show (-1 + (n + 1 : ℕ) : ℤ) = n by omega, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative, mul_comm _ (n + 1 : K), ← Nat.cast_succ,
      house_nat_mul]
    gcongr
    exact le_mul_of_one_le_left (house_nonneg _) (by simp)
  have key := isAlgebraic_axis (i := 0) <| isAlgebraic_of_expanding (by positivity) hc (D := fun n => M ^ ((g + 2) * n))
    (C := M ^ (g + 2)) (fun n => ⟨by positivity, by rw [← pow_mul]⟩)
    (fun m n => by rw [mul_add, pow_add])
    (fun α => by
      rw [coeff_integral, ← mul_assoc]
      obtain rfl | h0 := eq_or_ne α 0
      · simp [newton, isIntegral_zero]
      have := mt (Finsupp.degree_eq_zero_iff α).1 h0
      obtain ⟨c, hc⟩ : M ^ (wt α + 1) ∣ M ^ ((g + 2) * α.degree) :=
        pow_dvd_pow _ (by have := wt_le α; rw [show g+2=g+1+1 by rfl, add_mul,one_mul]; omega)
      rw [hc, mul_comm _ c, Nat.cast_mul, mul_assoc (c : K)]
      exact ((isIntegral_natCast c).mul (hM _)).mul (isIntegral_newton α))
    fun m hm => by
      obtain ⟨μ, h0, h1, mem, eq⟩ := hO.exists_expanding (g := g + 1) (M := mero (ρ ^ (g + 1) * r)) (fun _ a b _ => mem_mero_of_mul a b)
        (fun i => conv_le_mero (X_mem_conv i)) (fun n hn => hg n (by omega)) hm (f' := tw (geom K _ ^ m))
        (by rw [ev_pol_X, ← map_pow, ← map_mul, ← mul_pow, mul_geom, one_pow, map_one]) fun f hf k => by
          obtain ⟨n, y, hy, rfl⟩ := fin f hf
          obtain ⟨A, hA⟩ := exists_house_coe_le ρ0 (Algebra.adjoin_le (S := conv ρ) (Set.pair_subset (X_mem_conv ()) cη) hy) (k - n)
          exact conv_le_mero (mem_conv_of_weights ρ1 (pow_mem hr m) hA fun α => by
            rw [coeff_co_tw, HahnSeries.coeff_single_mul, one_mul, add_sub_right_comm])
      exact ⟨μ, fun j => two_le_order (by simp [h0]) (h1 · j), mem, by rw [subst_integral h0, eq]; exact neg_mem (nsmul_mem (conv_le_mero hc) m)⟩
  convert key.add (isAlgebraic_algebraMap (Polynomial.C (PowerSeries.coeff 0 u))) using 1 <;> try rfl
  ext n
  simp only [map_add, PowerSeries.coeff_mk, coeff_integral, wt_single, coeff_newton_single]
  obtain _ | n := n <;> simp [PowerSeries.algebraMap_apply']

end PCurvatureTheory
end

open PowerSeries PCurvatureTheory PCurvatureTheory.Den
open scoped Polynomial
namespace D02Primitive

/-- Only finitely many rational primes can obstruct membership in an
arbitrary valuation ring for a fixed finitely generated coefficient ring. -/
theorem coefficient_bound {T : Subalgebra ℤ ℚ} (hfg : T.FG) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring ℚ, (∀ n : ℕ, ¬ p ∣ n → ∀ x : ℚ, n * x ∈ V → x ∈ V) →
    ∀ x ∈ T, x ∈ V := by
  classical
  obtain ⟨s,rfl⟩ := hfg
  refine ⟨∏ x ∈ s, x.den, Finset.prod_pos (fun x _ => x.den_pos), ?_⟩
  intro p hp hN V hV x hx
  induction hx using Algebra.adjoin_induction with
  | mem q hq =>
    have hd : ¬ p ∣ q.den := fun h => hN (h.trans (Finset.dvd_prod_of_mem Rat.den hq))
    apply hV _ hd
    have he : (q.den : ℚ) * q = q.num := by
      rw [mul_comm]
      exact (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm
    rw [he]
    exact intCast_mem V _
  | algebraMap z => simpa using intCast_mem V z
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

/-- Dividing by the index n in formal integration costs at most N^n
at primes in the support of N, irrespective of the other factors of n. -/
theorem cancel_index {p N n M : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hn : 0 < n)
    (V : ValuationSubring ℚ)
    (hV : ∀ k : ℕ, ¬ p ∣ k → ∀ x : ℚ, k * x ∈ V → x ∈ V)
    (x : ℚ) (hx : IsIntegral ℤ (((M^n * n : ℕ) : ℚ) * x)) :
    (((M*N)^n : ℕ) : ℚ) * x ∈ V := by
  apply hV _ (Nat.not_dvd_ordCompl hp hn.ne')
  have hdiv : ordProj[p] n ∣ N^n :=
    (pow_dvd_pow_of_dvd hpN _).trans (pow_dvd_pow N (Nat.factorization_lt p hn.ne').le)
  have hmul : M^n * n ∣ (ordCompl[p] n) * (M*N)^n := by
    rw [mul_pow, mul_left_comm (ordCompl[p] n), mul_comm (ordCompl[p] n)]
    apply mul_dvd_mul_left
    calc
      n = (ordProj[p] n) * (ordCompl[p] n) := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      _ ∣ N^n * (ordCompl[p] n) := mul_dvd_mul_right hdiv _
  rw [← mul_assoc, ← Nat.cast_mul]
  exact int_iff.mp (int_dvd hx hmul) V

/-- Integration preserves algebraicity if the primitive has coefficients
in one finitely generated subalgebra of the rationals. The constant term
may be arbitrary and the derivative may be rational. -/
theorem primitive_algebraic (s : ℚ⟦X⟧)
    (hfg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (hd : IsAlgebraic ℚ[X] (derivative ℚ s)) :
    IsAlgebraic ℚ[X] s := by
  obtain ⟨T,hT,hs⟩ := hfg
  obtain ⟨N,hN,hbound⟩ := coefficient_bound hT
  obtain ⟨M,hM,hder⟩ := PCurvatureTheory.eisenstein hd
  let c := coeff 0 s
  have hc : IsIntegral ℤ ((c.den : ℚ) * c) := by
    have e : (c.den : ℚ) * c = c.num := by
      rw [mul_comm]
      exact (eq_div_iff (Nat.cast_ne_zero.mpr c.den_nz)).mp (Rat.num_div_den c).symm
    rw [e]
    exact intCast_mem (integralClosure ℤ ℚ) _
  refine PCurvatureTheory.algebraic_of_bounded ?_ hd
  refine ⟨M*N*c.den, Nat.mul_pos (Nat.mul_pos hM hN) c.den_pos, ?_⟩
  intro k
  cases k with
  | zero =>
    apply int_dvd hc
    rw [pow_one]
    exact dvd_mul_left _ _
  | succ n =>
    have he : IsIntegral ℤ (((M^(n+1)*(n+1) : ℕ) : ℚ) * coeff (n+1) s) := by
      have h := hder n
      rw [coeff_derivative] at h
      push_cast
      rw [mul_assoc,mul_comm ((n : ℚ)+1)]
      exact h
    have ht : IsIntegral ℤ ((((M*N)^(n+1) : ℕ) : ℚ) * coeff (n+1) s) := by
      apply int_iff.mpr
      intro V
      obtain ⟨p,hp,hV⟩ := exists_prime V
      by_cases h : p ∣ N
      · exact cancel_index hp h (Nat.succ_pos n) V hV _ he
      · exact mul_mem (natCast_mem V _) (hbound p hp h V hV _ (hs _))
    exact int_dvd ht ((pow_dvd_pow _ (Nat.le_succ _)).trans (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _))

end D02Primitive

end


theorem OMA.solution : OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R2_H2_R1.H2 := by
  intro s _ hfg hd _
  exact D02Primitive.primitive_algebraic s hfg hd
