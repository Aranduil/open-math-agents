import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1_H2_R1
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Hom
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import Mathlib.Topology.MetricSpace.Ultra.Basic
/-! Apache-2.0; adapted from OpenAI openai/math (commit 0364b3e0); see AlgebraicGeometry.resolution_of_singularities.R1.
-- Credit: @laurilehtinen
-/


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.MonomialGrid ===
section

section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius Filter

variable {p n : ℕ} {D L : Type*}

public structure MonomialGrid [Field L] (p : ℕ) (D : Type*) [Field D] [Algebra D L] (r : Fin n → L) where
  
  side : Fin n → ℕ
  shape : ∀ i, side i = 0 ∨ ∃ k, side i = p ^ k
  parameter : Fin n → D
  root : ∀ i, r i ^ side i = algebraMap D L (parameter i)
  spanning : IsPSpanning p parameter
  pBasis : IsPBasis p r

namespace MonomialGrid

section

variable [Field D] [Field L] [Algebra D L] {r : Fin n → L} (g : MonomialGrid p D r)

public def monomial {M : Type*} [CommMonoid M] (r : Fin n → M) (e : Fin n → ℕ) :=
  ∏ i, r i ^ e i

lemma monomial_add {M : Type*} [CommMonoid M] (r : Fin n → M) (e f : Fin n → ℕ) :
    monomial r (e + f) = monomial r e * monomial r f := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

lemma carry (e f : Fin n → ℕ) :
    algebraMap D L (monomial g.parameter f) * monomial r e = monomial r (g.side * f + e) := by
  rw [monomial_add]
  simp [monomial, pow_mul, g.root]

public def fundamental : Set (Fin n → ℕ) :=
  {e | ∀ i, e i % g.side i = e i}

public def reduce (e : Fin n → ℕ) : g.fundamental :=
  ⟨fun i => e i % g.side i, fun _ => Nat.mod_mod ..⟩

lemma factor (e : Fin n → ℕ) :
    monomial r e = algebraMap D L (monomial g.parameter (fun i => e i / g.side i)) *
      monomial r (g.reduce e).1 := by
  rw [g.carry]
  exact congrArg (monomial r) (funext fun i => (Nat.div_add_mod _ _).symm)

public def HasVerticalBound (N : ℕ) (e : Fin n → ℕ) : Prop :=
  ∀ i, g.side i = 0 → e i ≤ N

lemma hasVerticalBound_reduce {N} {e} (h : g.HasVerticalBound N e) : g.HasVerticalBound N (g.reduce e).1 :=
  fun i hi => (Nat.mod_le ..).trans (h i hi)

lemma bounded (e : g.fundamental) {N} (h : g.HasVerticalBound N e.1) (i) :
    e.1 i < g.side i + N + 1 := by
  rcases (g.side i).eq_zero_or_pos with h0 | h0
  · have := h i h0
    omega
  · rw [← e.2 i]
    exact (Nat.mod_lt _ h0).trans (by omega)

lemma finite_hasVerticalBound (N : ℕ) : Finite {e : g.fundamental // g.HasVerticalBound N e.1} :=
  Finite.of_injective (fun e i => (⟨e.1.1 i, g.bounded _ e.2 i⟩ : Fin _))
    (fun _ _ he => Subtype.ext (Subtype.ext (funext fun i =>
      congrArg Fin.val (congrFun he i))))

private lemma comparable (k : ℕ) (i) :
    g.side i ∣ p ^ k ∨ p ^ k ∣ g.side i := by
  rcases g.shape i with h | ⟨j, h⟩
  · exact Or.inr (h ▸ dvd_zero _)
  rw [h]
  exact (le_total j k).imp (pow_dvd_pow _) (pow_dvd_pow _)

private lemma separates (k : ℕ) (e f : g.fundamental) (t : Fin n → ℕ)
    (hf : ∀ i, f.1 i < p ^ k)
    (h : ∀ i, (g.side i * t i + f.1 i) % (p ^ k) = e.1 i) :
    e = f := by
  apply Subtype.ext
  funext i
  rcases g.comparable k i with hdiv | ⟨a, ha⟩
  · rw [← e.2 i, ← h, Nat.mod_mod_of_dvd _ hdiv, Nat.mul_add_mod, f.2 i]
  · rw [← h, ha, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf i)]

private lemma coeff_monomial_mem {q : ℕ} [NeZero q] (pBasis : IsPBasis q r)
    (i : Fin n → Fin q) (M : Submodule D L) (e : Fin n → ℕ)
    (h : (∀ j, e j % q = (i j).val) → monomial r (fun j => e j / q) ∈ M) :
    pBasis.coeff (monomial r e) i ∈ M := by
  let t (j) : Fin q := ⟨e j % q, Nat.mod_lt _ (NeZero.pos q)⟩
  have factor : monomial r e = monomial r (fun j => e j / q) ^ q * pMonomial r t := by
    simp only [monomial, pMonomial_eq, t, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_mul', ← pow_add, Nat.div_add_mod]
  rw [factor, pBasis.coeff_pow_mul, pBasis.coeff_pMonomial, Pi.smul_apply]
  rcases eq_or_ne i t with rfl | hne
  · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
    exact h (fun _ => rfl)
  · rw [Pi.single_eq_of_ne hne, smul_zero]
    exact M.zero_mem

private lemma coeff_term_mem {q : ℕ} [NeZero q] [IsFrobeniusExponent L q]
    (pBasis : IsPBasis q r) (hx : IsPSpanning q g.parameter)
    (i : Fin n → Fin q) (M : Submodule D L) (c : D) (e : Fin n → ℕ)
    (h : ∀ t : Fin n → ℕ,
      (∀ j, (g.side j * t j + e j) % q = (i j).val) →
      monomial r (fun j => (g.side j * t j + e j) / q) ∈ M) :
    pBasis.coeff (c • monomial r e) i ∈ M := by
  obtain ⟨d, rfl⟩ := hx c
  rw [Algebra.smul_def, pSum_eq, map_sum, Finset.sum_mul, pBasis.coeff_sum, Finset.sum_apply]
  apply M.sum_mem
  intro t _
  rw [map_mul, map_pow, mul_assoc, pBasis.coeff_pow_mul, Pi.smul_apply, smul_eq_mul,
    ← Algebra.smul_def]
  apply M.smul_mem
  rw [pMonomial_eq, ← monomial, g.carry]
  exact coeff_monomial_mem pBasis i M _ (h _)

lemma linearIndependent [Fact p.Prime] [CharP D p] [CharP L p] :
    LinearIndependent D (fun e : g.fundamental => monomial r e.1) := by
  rw [linearIndependent_iff']
  intro s c h e he
  by_contra hne
  let k := s.sup (fun f => Finset.univ.sup f.val)
  have hk (f) (hf : f ∈ s) (j) : f.val j < p ^ k :=
    ((Finset.le_sup (f := f.val) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun f => Finset.univ.sup f.val) hf)).trans_lt
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have pBasis := g.pBasis.pow k
  let i (j) : Fin (p ^ k) := ⟨_, hk e he j⟩
  have h' := congrArg (fun v => pBasis.coeff ((c e)⁻¹ • v) i) h
  rw [Finset.smul_sum, pBasis.coeff_sum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem e he] at h'
  · rw [inv_smul_smul₀ hne, show monomial r e.val = pMonomial r i by rw [pMonomial_eq]; rfl,
      pBasis.coeff_pMonomial, Pi.single_eq_same, smul_zero, pBasis.coeff_zero, Pi.zero_apply] at h'
    exact one_ne_zero h'
  · intro f hf hne
    rw [smul_smul]
    exact g.coeff_term_mem pBasis (g.spanning.pow k) i ⊥ _ _
      (fun t h => False.elim (hne (g.separates k e f t (hk f hf) h).symm))

section

variable (R : Type*) [CommRing R] [Algebra R L] {N M : ℕ}

public def window (N : ℕ) : Submodule R L :=
  Submodule.span R (monomial r '' {e | g.HasVerticalBound N e})

lemma window_mono : Monotone (g.window R) :=
  fun _ _ h => Submodule.span_mono
    (Set.image_mono (fun _ he i hi => (he i hi).trans h))

lemma monomial_mem {e} (h : g.HasVerticalBound N e) : monomial r e ∈ g.window R N :=
  Submodule.subset_span ⟨e, h, rfl⟩

lemma one_mem (N : ℕ) : 1 ∈ g.window R N := by
  simpa [monomial] using g.monomial_mem R (e := 0) (N := N) (by intro i hi; simp)

variable {R}

lemma mul_mem {x y} (hx : x ∈ g.window R N) (hy : y ∈ g.window R M) :
    x * y ∈ g.window R (N + M) := by
  have : g.window R N * g.window R M ≤ g.window R (N + M) := by
    unfold window
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨e + f, fun i hi => add_le_add (he i hi) (hf i hi), monomial_add r e f⟩
  exact this (Submodule.mul_mem_mul hx hy)

variable (R)

public def polynomial : Subring L where
  carrier := {x | ∀ᶠ N in atTop, x ∈ g.window R N}
  zero_mem' := Eventually.of_forall fun _ => Submodule.zero_mem _
  one_mem' := Eventually.of_forall (g.one_mem R)
  add_mem' hx hy := Eventually.mono (Eventually.and hx hy)
    (fun _ h => Submodule.add_mem _ h.1 h.2)
  neg_mem' hx := Eventually.mono hx (fun _ => Submodule.neg_mem _)
  mul_mem' hx hy := by
    obtain ⟨N, hx⟩ := Eventually.exists hx
    obtain ⟨M, hy⟩ := Eventually.exists hy
    exact (eventually_ge_atTop (N + M)).mono
      (fun _ h => g.window_mono R h (g.mul_mem hx hy))

lemma mem_polynomial {x} :
    x ∈ g.polynomial R ↔ ∀ᶠ N in atTop, x ∈ g.window R N :=
  Iff.rfl

lemma algebraMap_mem_polynomial (c : R) : algebraMap R L c ∈ g.polynomial R :=
  Eventually.of_forall fun N => by
    simpa [Algebra.smul_def] using (g.window R N).smul_mem c (g.one_mem R N)

lemma variable_mem_polynomial (i) : r i ∈ g.polynomial R :=
  (eventually_ge_atTop 1).mono fun N h => by
    let e : Fin n → ℕ := Pi.single i (1 : ℕ)
    have hm : monomial r e = r i := by
      rw [monomial, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [e]
      · intro j _ hj
        simp [e, hj]
    rw [← hm]
    apply g.monomial_mem
    intro j _
    rcases eq_or_ne j i with rfl | hne
    · simpa [e] using h
    · simp [e, hne]

variable {R}

lemma polynomial_le {S : Subring L}
    (hR : ∀ c, algebraMap R L c ∈ S) (hr : ∀ i, r i ∈ S) :
    g.polynomial R ≤ S := by
  intro x hx
  obtain ⟨N, hw⟩ := ((g.mem_polynomial R).mp hx).exists
  clear hx
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, -, rfl⟩ := hx
    exact prod_mem fun i _ => pow_mem (hr i) _
  | zero => exact S.zero_mem
  | add _ _ _ _ hx hy => exact S.add_mem hx hy
  | smul _ _ _ hx =>
    rw [Algebra.smul_def]
    exact S.mul_mem (hR _) hx

lemma window_mem_polynomial {x N}
    (hx : x ∈ g.window R N) : x ∈ g.polynomial R :=
  (eventually_ge_atTop N).mono fun _ h => g.window_mono R h hx

variable (R)

lemma window_eq_span (hx : ∀ i, ∃ c : R, algebraMap R L c = algebraMap D L (g.parameter i))
    (N : ℕ) :
    g.window R N = Submodule.span R (Set.range (
      fun e : {e : g.fundamental // g.HasVerticalBound N e.1} => monomial r e.1.1)) := by
  apply le_antisymm
  · rw [window, Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    choose d hd using hx
    have hc (f) : algebraMap D L (monomial g.parameter f) = algebraMap R L (monomial d f) := by
      simp [monomial, hd]
    rw [g.factor e, hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨g.reduce e, g.hasVerticalBound_reduce he⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    exact g.monomial_mem R e.2

end

section

variable [Fact p.Prime] [CharP L p]

lemma coeff_mem_window {N : ℕ} {v} (hv : v ∈ g.window D (p * N)) (i) :
    g.pBasis.coeff v i ∈ g.window D N := by
  suffices ∀ c : D, g.pBasis.coeff (c • v) i ∈ g.window D N by
    simpa using this 1
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e, he, rfl⟩ := hv
    intro c
    apply g.coeff_term_mem g.pBasis g.spanning
    intro t _
    exact g.monomial_mem D (fun j hj => Nat.div_le_of_le_mul (by simpa [hj] using he j hj))
  | zero => simp
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add, g.pBasis.coeff_add]
    exact Submodule.add_mem _ (hx c) (hy c)
  | smul d _ _ ih =>
    intro c
    rw [smul_smul]
    exact ih _

lemma coeff_mem_polynomial {v} (hv : v ∈ g.polynomial D) (i) :
    g.pBasis.coeff v i ∈ g.polynomial D := by
  rw [g.mem_polynomial] at *
  exact hv.mono fun _ h => g.coeff_mem_window
    (g.window_mono D (Nat.le_mul_of_pos_left _ (NeZero.pos p)) h) _

open scoped Matrix in

lemma exists_cartier_denominator {b : Fin n → L} (hb : IsPBasis p b)
    (h : ∀ i, b i ∈ g.polynomial D) :
    ∃ J ∈ g.polynomial D, J ≠ 0 ∧
      ∀ᶠ N in atTop, ∀ v ∈ g.window D (p * N), ∀ i,
        J * hb.coeff v i ∈ g.window D (p * N) := by
  let T : Matrix (Fin n → Fin p) (Fin n → Fin p) L :=
    Matrix.of fun i j => g.pBasis.coeff (pMonomial b j) i
  have transition (v) : T *ᵥ hb.coeff v = g.pBasis.coeff v := by
    have h' := congrArg g.pBasis.coeff (hb.pSum_coeff v)
    rw [pSum_eq, g.pBasis.coeff_sum] at h'
    rw [← h']
    ext i
    simp only [g.pBasis.coeff_pow_mul]
    simp [T, Matrix.mulVec, dotProduct, mul_comm]
  have unit : IsUnit T.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    intro v
    exact ⟨_, (transition _).trans (g.pBasis.coeff_pSum v)⟩
  have entry (i j) : T i j ∈ g.polynomial D := by
    apply g.coeff_mem_polynomial
    rw [pMonomial_eq]
    exact prod_mem (fun k _ => pow_mem (h k) _)
  have det_mem (A : Matrix (Fin n → Fin p) (Fin n → Fin p) L)
      (hA : ∀ i j, A i j ∈ g.polynomial D) :
      A.det ∈ g.polynomial D := by
    rw [Matrix.det_apply']
    exact sum_mem fun _ _ =>
      (g.polynomial D).mul_mem (intCast_mem _ _) (prod_mem fun _ _ => hA _ _)
  have adj : ∀ᶠ N in atTop, ∀ i j, T.adjugate i j ∈ g.window D N := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (g.mem_polynomial D).mp ?_
    rw [Matrix.adjugate_apply]
    apply det_mem
    intro k t
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split
    · split
      · exact (g.polynomial D).one_mem
      · exact zero_mem _
    · exact entry k t
  refine ⟨T.det, det_mem _ entry, unit.ne_zero, ?_⟩
  filter_upwards [adj] with N hN v hv i
  have : T.det • hb.coeff v = T.adjugate *ᵥ g.pBasis.coeff v := by
    rw [← transition, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  change (T.det • hb.coeff v) i ∈ _
  rw [this]
  have hle : N + N ≤ p * N := by
    simpa only [two_mul] using Nat.mul_le_mul_right N (Fact.out : p.Prime).two_le
  apply g.window_mono D hle
  exact Submodule.sum_mem _ fun j _ => g.mul_mem (hN i j) (g.coeff_mem_window hv j)

end

private lemma span_kernel {ι κ : Type*} [Fintype ι] (R : Subring D)
    (f : κ → (ι → D) →ₗ[D] D)
    (hf : ∀ j u, (∀ i, u i ∈ R) → f j u ∈ R)
    (s : Finset κ) (x : ι → D) (hx : ∀ j ∈ s, f j x = 0) :
    x ∈ Submodule.span D {u | (∀ i, u i ∈ R) ∧ ∀ j ∈ s, f j u = 0} := by
  classical
  let sols t := {u | (∀ i, u i ∈ R) ∧ ∀ j ∈ (t : Finset κ), f j u = 0}
  change x ∈ Submodule.span D (sols s)
  induction s using Finset.induction_on with
  | empty =>
    have e : ∑ i, x i • Pi.single i (1 : D) = x := by
      ext j
      simp [Pi.single_apply]
    rw [← e]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨fun t => ?_, by simp⟩
    rw [Pi.single_apply]
    split
    · exact R.one_mem
    · exact R.zero_mem
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at hx
    have hs := ih hx.2
    by_cases hr : ∀ v ∈ sols s, f j v = 0
    · exact Submodule.span_mono (show sols s ⊆ sols (insert j s) from
        fun v hv => ⟨hv.1, (Finset.forall_mem_insert ..).mpr ⟨hr v hv, hv.2⟩⟩) hs
    push Not at hr
    obtain ⟨v, hv, hn⟩ := hr
    
    let π : (ι → D) →ₗ[D] (ι → D) :=
      f j v • LinearMap.id - (f j).smulRight v
    have hle : Submodule.span D (sols s) ≤
        (Submodule.span D (sols (insert j s))).comap π := by
      rw [Submodule.span_le]
      intro u hu
      change f j v • u - f j u • v ∈ Submodule.span D (sols (insert j s))
      refine Submodule.subset_span
        ⟨fun i => R.sub_mem (R.mul_mem (hf _ _ hv.1) (hu.1 i))
          (R.mul_mem (hf _ _ hu.1) (hv.1 i)), ?_⟩
      simp only [map_sub, map_smul, smul_eq_mul, Finset.forall_mem_insert]
      exact ⟨sub_eq_zero.mpr (mul_comm ..),
        fun k hk => by rw [hu.2 k hk, hv.2 k hk, mul_zero, mul_zero, sub_self]⟩
    have h : π x ∈ Submodule.span D (sols (insert j s)) := hle hs
    simpa [π, hx.1, Submodule.smul_mem_iff _ hn] using h

lemma mem_span_relations [Fact p.Prime] [CharP D p] [CharP L p]
    (R : Subring D) (hx : ∀ i, g.parameter i ∈ R)
    {ι : Type*} [Fintype ι] (y : ι → L)
    (hy : ∀ i, y i ∈ g.polynomial R)
    (c : ι → D) (hc : ∑ i, c i • y i = 0) :
    c ∈ Submodule.span D {z | (∀ i, z i ∈ R) ∧ ∑ i, z i • y i = 0} := by
  simp only [g.mem_polynomial] at hy
  obtain ⟨N, hN⟩ := (eventually_all.mpr hy).exists
  let J := {e : g.fundamental // g.HasVerticalBound N e.1}
  have : Finite J := g.finite_hasVerticalBound N
  let := Fintype.ofFinite J
  let v (e : J) := monomial r e.1.1
  have hv : LinearIndependent D v :=
    g.linearIndependent.comp _ Subtype.val_injective
  rw [g.window_eq_span R (fun i => ⟨⟨_, hx i⟩, rfl⟩)] at hN
  choose a ha using fun i =>
    (Submodule.mem_span_range_iff_exists_fun R (v := v)).mp (hN i)
  let f (e : J) : (ι → D) →ₗ[D] D :=
    ∑ i, (a i e : D) • LinearMap.proj i
  have hf (e : J) (u) (hu : ∀ i, u i ∈ R) : f e u ∈ R := by
    simp only [f, LinearMap.sum_apply]
    exact sum_mem fun i _ => R.mul_mem (a i e).2 (hu i)
  have kernel (z) : (∀ e ∈ Finset.univ, f e z = 0) ↔ ∑ i, z i • y i = 0 := by
    have h : ∑ i, z i • y i = ∑ e, f e z • v e := by
      simp_rw [← ha, Finset.smul_sum]
      rw [Finset.sum_comm]
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, mul_smul]
        rfl
    rw [h]
    refine ⟨fun hz => Finset.sum_eq_zero fun e he => by rw [hz e he, zero_smul], ?_⟩
    exact fun hz e _ => Fintype.linearIndependent_iff.mp hv _ hz e
  simpa only [kernel] using span_kernel R f hf Finset.univ c ((kernel c).mpr hc)

end

open OAI.Analysis.Nonarchimedean NormedSpace OAI.LinearAlgebra

variable [NormedField D] [NormedField L] [NormedAlgebra D L]

private lemma orthonormal_frame
    [IsUltrametricDist D] [IsUltrametricDist L] [SphericallyComplete D]
    (R : Subring D)
    (scale : ∀ t : ℝ, 0 < t → ∃ c ∈ R, c⁻¹ ∈ R ∧ ‖c‖ = t)
    {m : ℕ} {v : Fin m → L} (hv : LinearIndependent D v) :
    ∃ (y Y : Fin m → L) (g : Unitriangular m D),
      Y = (Unitriangular.map (algebraMap D L) g).actVec y ∧
      OrthonormalFamily D Y ∧
      Submodule.span R (Set.range v) = Submodule.span R (Set.range y) ∧
      Submodule.span D (Set.range v) = Submodule.span D (Set.range Y) := by
  obtain ⟨w, hw, hsh, -⟩ := exists_shear_nearOrthogonal
    (Nat.zero_le m) v (.isEmpty le_rfl)
    (le_refl 1) (.inr (inferInstance : SphericallyComplete D))
  have hp (i) : 0 < ‖w i‖ := by
    rw [norm_pos_iff]
    intro he
    apply hv.notMem_span i
    have := hsh (Submodule.span D (v '' {i}ᶜ)) i
      (fun j hj => Submodule.subset_span ⟨j, hj.ne, rfl⟩)
    simpa [he] using this
  choose c hc hi hn using fun i => scale _ (inv_pos.mpr (hp i))
  have hc0 (i) : c i ≠ 0 := by rw [← norm_pos_iff, hn]; exact inv_pos.mpr (hp i)
  let y (i : Fin m) := c i.rev • v i.rev
  let Y (i : Fin m) := c i.rev • w i.rev
  have recover (i) : v i = (c i)⁻¹ • y i.rev := by
    simp [y, inv_smul_smul₀ (hc0 _)]
  
  let row (i : Fin m) (j : Fin m) := if i < j then y j else 0
  have mem (i) : Y i - y i ∈ Submodule.span D (Set.range (row i)) := by
    change c i.rev • w i.rev - c i.rev • v i.rev ∈ _
    rw [← smul_sub]
    apply Submodule.smul_mem
    apply hsh
    intro j hj
    rw [recover j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j.rev, if_pos (Fin.rev_lt_rev.mp (by simpa using hj))⟩)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun D).mp (mem i)
  let g : Unitriangular m D :=
    { toMatrix := Matrix.of fun i j =>
        (if i < j then a i j else 0) + (if i = j then 1 else 0)
      diag_one := by simp
      below_diag_zero := fun h => by simp [h.not_gt, h.ne'] }
  refine ⟨y, Y, g, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [Unitriangular.actVec_apply]
    simp only [g, Unitriangular.map_apply, Matrix.of_apply, ← Algebra.smul_def, add_smul,
      Finset.sum_add_distrib]
    have h := ha i
    simp only [row, smul_ite, smul_zero] at h
    simp [ite_smul, h]
  · refine ⟨(hw.smul c).comp _ Fin.rev_involutive.injective, fun i => ?_⟩
    dsimp [Y]
    rw [norm_smul, hn]
    exact inv_mul_cancel₀ (hp _).ne'
  · apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      rw [recover]
      exact Submodule.smul_mem _ (⟨_, hi i⟩ : R)
        (Submodule.subset_span (Set.mem_range_self _))
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ (⟨_, hc i.rev⟩ : R)
        (Submodule.subset_span (Set.mem_range_self _))
  · rw [← hsh.span_eq]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      simpa [Y, inv_smul_smul₀ (hc0 _)] using
        (Submodule.span D (Set.range Y)).smul_mem (c i)⁻¹
          (Submodule.subset_span (Set.mem_range_self i.rev))
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem exists_orthonormal_frame
    [Fact p.Prime] [CharP D p] [CharP L p]
    [IsUltrametricDist D] [IsUltrametricDist L] [SphericallyComplete D]
    {r : Fin n → L} (t : MonomialGrid p D r)
    (R : Subring D) (hx : ∀ i, t.parameter i ∈ R)
    (scale : ∀ u : ℝ, 0 < u → ∃ c ∈ R, c⁻¹ ∈ R ∧ ‖c‖ = u)
    (N : ℕ) :
    ∃ (m : ℕ) (y Y : Fin m → L) (g : Unitriangular m D),
      Y = (Unitriangular.map (algebraMap D L) g).actVec y ∧
      OrthonormalFamily D Y ∧
      t.window R N = Submodule.span R (Set.range y) ∧
      t.window D N = Submodule.span D (Set.range Y) := by
  have := t.finite_hasVerticalBound N
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {e : t.fundamental // t.HasVerticalBound N e.1}
  let v := fun e : {e : t.fundamental // t.HasVerticalBound N e.1} => monomial r e.1.1
  have hi : LinearIndependent D v :=
    t.linearIndependent.comp _ Subtype.val_injective
  rw [t.window_eq_span R (fun i => ⟨⟨_, hx i⟩, rfl⟩),
    t.window_eq_span D (fun _ => ⟨_, rfl⟩),
    ← e.symm.surjective.range_comp v]
  exact ⟨m, orthonormal_frame R scale (hi.comp _ e.symm.injective)⟩

end MonomialGrid

end OAI.AlgebraicGeometry.Resolution.Arcs
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvBoundedSeries.Basic ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

public structure MvBoundedSeries (σ R : Type*) [NormedCommRing R] [IsUltrametricDist R] where
  toSeries : MvPowerSeries σ R
  bound : ∃ c, ∀ d, ‖MvPowerSeries.coeff d toSeries‖ ≤ c

namespace MvBoundedSeries

open Filter
open scoped Topology

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R]

theorem toSeries_injective : Function.Injective
    (toSeries : MvBoundedSeries σ R → MvPowerSeries σ R) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

public instance : Norm (MvBoundedSeries σ R) :=
  ⟨fun f => ⨆ d, ‖MvPowerSeries.coeff d f.toSeries‖⟩

theorem bddAbove_norm_coeff (f : MvBoundedSeries σ R) :
    BddAbove (Set.range fun d => ‖MvPowerSeries.coeff d f.toSeries‖) := by
  obtain ⟨c, hc⟩ := f.bound
  exact ⟨c, by rintro _ ⟨i, rfl⟩; exact hc i⟩

theorem norm_coeff_toSeries_le (f : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d f.toSeries‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_norm_coeff d

theorem supNorm_nonneg (f : MvBoundedSeries σ R) : 0 ≤ ‖f‖ :=
  (norm_nonneg _).trans (f.norm_coeff_toSeries_le 0)

theorem norm_le_iff_coeff_toSeries {f : MvBoundedSeries σ R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖MvPowerSeries.coeff d f.toSeries‖ ≤ c :=
  ciSup_le_iff f.bddAbove_norm_coeff

public def HasBoundedCoefficients (f : MvPowerSeries σ R) : Prop :=
  ∃ c, ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ c

omit [IsUltrametricDist R] in
theorem HasBoundedCoefficients.monomial (d : σ →₀ ℕ) (a : R) :
    HasBoundedCoefficients (MvPowerSeries.monomial d a) := by
  classical
  refine ⟨‖a‖, fun i => ?_⟩
  rw [MvPowerSeries.coeff_monomial]
  split
  · exact le_rfl
  · simp

omit [IsUltrametricDist R] in
theorem HasBoundedCoefficients.C (a : R) :
    HasBoundedCoefficients (MvPowerSeries.C (σ := σ) a) :=
  HasBoundedCoefficients.monomial ..

theorem add_bound (f g : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (f.toSeries + g.toSeries)‖ ≤ max ‖f‖ ‖g‖ :=
  (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (f.norm_coeff_toSeries_le d) (g.norm_coeff_toSeries_le d))

theorem neg_bound (f : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (-f.toSeries)‖ ≤ ‖f‖ :=
  (norm_neg _).trans_le (f.norm_coeff_toSeries_le d)

theorem mul_bound (f g : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (f.toSeries * g.toSeries)‖ ≤ ‖f‖ * ‖g‖ := by
  classical
  rw [MvPowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg)
  exact fun _ _ => (norm_mul_le ..).trans
    (mul_le_mul (f.norm_coeff_toSeries_le _) (g.norm_coeff_toSeries_le _) (norm_nonneg _) f.supNorm_nonneg)

public def subring : Subring (MvPowerSeries σ R) where
  carrier := { f | HasBoundedCoefficients f }
  zero_mem' := ⟨0, by simp⟩
  add_mem' hf hg := ⟨_, add_bound ⟨_, hf⟩ ⟨_, hg⟩⟩
  neg_mem' hf := ⟨_, neg_bound ⟨_, hf⟩⟩
  one_mem' := HasBoundedCoefficients.C ..
  mul_mem' hf hg := ⟨_, mul_bound ⟨_, hf⟩ ⟨_, hg⟩⟩

theorem mem_subring (f : MvBoundedSeries σ R) : f.toSeries ∈ subring := f.bound

public instance : Zero (MvBoundedSeries σ R) :=
  ⟨⟨_, subring.zero_mem⟩⟩

public instance : One (MvBoundedSeries σ R) :=
  ⟨⟨_, subring.one_mem⟩⟩

public instance : Add (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.add_mem x.mem_subring y.mem_subring⟩⟩

public instance : Mul (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.mul_mem x.mem_subring y.mem_subring⟩⟩

public instance : Neg (MvBoundedSeries σ R) :=
  ⟨fun x => ⟨_, subring.neg_mem x.mem_subring⟩⟩

public instance : Sub (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.sub_mem x.mem_subring y.mem_subring⟩⟩

public instance : Pow (MvBoundedSeries σ R) ℕ := ⟨fun x n =>
  ⟨_, subring.pow_mem x.mem_subring n⟩⟩

public instance : NatCast (MvBoundedSeries σ R) :=
  ⟨fun n => ⟨_, HasBoundedCoefficients.C (n : R)⟩⟩

public instance : IntCast (MvBoundedSeries σ R) :=
  ⟨fun n => ⟨_, HasBoundedCoefficients.C (n : R)⟩⟩

variable {A : Type*} [CommSemiring A] [Algebra A R]

public instance (priority := low) : SMul A (MvBoundedSeries σ R) := ⟨fun a x => ⟨a • x.toSeries, by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  exact subring.mul_mem (HasBoundedCoefficients.C ..) x.mem_subring⟩⟩

public instance : CommRing (MvBoundedSeries σ R) := fast_instance%
  Function.Injective.commRing toSeries toSeries_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => map_natCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)
    (fun _ => map_intCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)

public def toSeriesHom : MvBoundedSeries σ R →+* MvPowerSeries σ R where
  toFun := toSeries
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem toSeriesHom_apply (f : MvBoundedSeries σ R) : toSeriesHom f = f.toSeries := rfl

public def constantHom : R →+* MvBoundedSeries σ R where
  toFun a := ⟨_, HasBoundedCoefficients.C a⟩
  map_one' := toSeries_injective (map_one (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_mul' _ _ := toSeries_injective (map_mul (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)
  map_zero' := toSeries_injective (map_zero (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_add' _ _ := toSeries_injective (map_add (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)

public instance : Algebra A (MvBoundedSeries σ R) where
  algebraMap := constantHom.comp (algebraMap A R)
  commutes' _ _ := mul_comm _ _
  smul_def' a x := toSeries_injective (show
       a • x.toSeries = MvPowerSeries.C (algebraMap A R a) * x.toSeries by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply])

theorem algebraMap_apply (a : A) :
    algebraMap A (MvBoundedSeries σ R) a = constantHom (algebraMap A R a) := rfl

theorem constantHom_eq_algebraMap :
    (constantHom : R →+* MvBoundedSeries σ R) = algebraMap R (MvBoundedSeries σ R) := rfl

public instance {D : Type*} [CommSemiring D] [Algebra D R] [SMul A D] [IsScalarTower A D R] :
    IsScalarTower A D (MvBoundedSeries σ R) :=
  ⟨fun a d x => toSeries_injective (smul_assoc a d x.toSeries)⟩

public instance : Inhabited (MvBoundedSeries σ R) := ⟨0⟩

@[simp] theorem toSeries_zero : (0 : MvBoundedSeries σ R).toSeries = 0 := rfl
@[simp] theorem toSeries_one : (1 : MvBoundedSeries σ R).toSeries = 1 := rfl
@[simp] theorem toSeries_add (x y : MvBoundedSeries σ R) :
    (x + y).toSeries = x.toSeries + y.toSeries := rfl
@[simp] theorem toSeries_neg (x : MvBoundedSeries σ R) : (-x).toSeries = -x.toSeries := rfl
@[simp] theorem toSeries_sub (x y : MvBoundedSeries σ R) :
    (x - y).toSeries = x.toSeries - y.toSeries := rfl
@[simp] theorem toSeries_mul (x y : MvBoundedSeries σ R) :
    (x * y).toSeries = x.toSeries * y.toSeries := rfl
@[simp] theorem toSeries_pow (x : MvBoundedSeries σ R) (n : ℕ) :
    (x ^ n).toSeries = x.toSeries ^ n := rfl

@[simp] theorem toSeries_smul (a : A) (x : MvBoundedSeries σ R) :
    (a • x).toSeries = a • x.toSeries := rfl

@[simp] theorem toSeries_constantHom (a : R) :
    (constantHom a : MvBoundedSeries σ R).toSeries = MvPowerSeries.C a := rfl

@[simp] theorem toSeries_algebraMap (a : A) :
    (algebraMap A (MvBoundedSeries σ R) a).toSeries = MvPowerSeries.C (algebraMap A R a) := rfl

theorem neg_le (f : MvBoundedSeries σ R) : ‖-f‖ ≤ ‖f‖ :=
  norm_le_iff_coeff_toSeries.mpr (neg_bound f)

theorem isNonarchimedean_norm (f g : MvBoundedSeries σ R) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  norm_le_iff_coeff_toSeries.mpr (add_bound f g)

public def ringNorm : RingNorm (MvBoundedSeries σ R) where
  toFun := norm
  map_zero' := le_antisymm (norm_le_iff_coeff_toSeries.mpr (by simp)) (supNorm_nonneg _)
  add_le' f g := (isNonarchimedean_norm f g).trans (max_le (le_add_of_nonneg_right (supNorm_nonneg g))
    (le_add_of_nonneg_left (supNorm_nonneg f)))
  neg' f := le_antisymm (neg_le f) (by simpa only [neg_neg] using neg_le (-f))
  mul_le' f g := norm_le_iff_coeff_toSeries.mpr (mul_bound f g)
  eq_zero_of_map_eq_zero' f h := toSeries_injective (MvPowerSeries.ext fun d =>
    norm_le_zero_iff.mp ((f.norm_coeff_toSeries_le d).trans h.le))

public instance : NormedCommRing (MvBoundedSeries σ R) := fast_instance%
  { (inferInstance : CommRing (MvBoundedSeries σ R)) with
    __ := ringNorm.toNormedRing }

public instance : IsUltrametricDist (MvBoundedSeries σ R) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_norm

public def coeff (d : σ →₀ ℕ) : MvBoundedSeries σ R →L[R] R :=
  LinearMap.mkContinuous
    { toFun := fun f => MvPowerSeries.coeff d f.toSeries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f =>
      (f.norm_coeff_toSeries_le d).trans (one_mul _).ge

theorem coeff_def (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    coeff d f = MvPowerSeries.coeff d f.toSeries := rfl

theorem ext {f g : MvBoundedSeries σ R} (h : ∀ d, coeff d f = coeff d g) : f = g :=
  toSeries_injective (MvPowerSeries.ext h)

theorem norm_coeff_le (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    ‖coeff d f‖ ≤ ‖f‖ :=
  f.norm_coeff_toSeries_le d

theorem norm_eq (f : MvBoundedSeries σ R) :
    ‖f‖ = ⨆ d, ‖coeff d f‖ := rfl

theorem norm_le_iff {f : MvBoundedSeries σ R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖coeff d f‖ ≤ c :=
  norm_le_iff_coeff_toSeries

@[simp] theorem coeff_smul (a : A) (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    coeff d (a • f) = a • coeff d f := rfl

public instance {D : Type*} [SeminormedCommRing D] [Algebra D R] [IsBoundedSMul D R] :
    IsBoundedSMul D (MvBoundedSeries σ R) :=
  IsBoundedSMul.of_norm_smul_le fun a f => norm_le_iff.mpr fun d =>
    (norm_smul_le a (coeff d f)).trans
      (mul_le_mul_of_nonneg_left (norm_coeff_le ..) (norm_nonneg _))

public instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (MvBoundedSeries σ R) :=
  .mk (fun _ _ => norm_smul_le ..)

public instance [Nontrivial R] : Nontrivial (MvBoundedSeries σ R) :=
  toSeriesHom.domain_nontrivial

theorem constantHom_injective : Function.Injective (constantHom : R →+* MvBoundedSeries σ R) :=
  fun _ _ h => MvPowerSeries.C_injective (σ := σ) (congrArg toSeries h)

public instance (p : ℕ) [CharP R p] : CharP (MvBoundedSeries σ R) p := by
  constructor
  intro n
  rw [← map_natCast (constantHom : R →+* MvBoundedSeries σ R) n,
    map_eq_zero_iff _ constantHom_injective, CharP.cast_eq_zero_iff R p]

public def ofCoeff (a : (σ →₀ ℕ) → R)
    (ha : ∃ c, ∀ d, ‖a d‖ ≤ c) :
    MvBoundedSeries σ R :=
  ⟨a, ha⟩

@[simp] theorem coeff_ofCoeff (a : (σ →₀ ℕ) → R) (ha) (d : σ →₀ ℕ) :
    coeff d (ofCoeff (σ := σ) a ha) = a d := rfl

theorem coeff_mul [DecidableEq σ] (d : σ →₀ ℕ) (f g : MvBoundedSeries σ R) :
    coeff d (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeff p.1 f * coeff p.2 g :=
  MvPowerSeries.coeff_mul ..

theorem coeff_constantHom [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (constantHom a : MvBoundedSeries σ R) = if d = 0 then a else 0 :=
  MvPowerSeries.coeff_C ..

public def monomial (d : σ →₀ ℕ) : R →ₗ[R] MvBoundedSeries σ R where
  toFun a := ⟨_, HasBoundedCoefficients.monomial d a⟩
  map_add' a b := toSeries_injective (map_add (MvPowerSeries.monomial d) a b)
  map_smul' a b := toSeries_injective (map_smul (MvPowerSeries.monomial d) a b)

@[simp] theorem toSeries_monomial (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvBoundedSeries σ R).toSeries = MvPowerSeries.monomial d a := rfl

theorem coeff_monomial [DecidableEq σ] (d e : σ →₀ ℕ) (a : R) :
    coeff d (monomial e a : MvBoundedSeries σ R) = if d = e then a else 0 :=
  MvPowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (d : σ →₀ ℕ) (a : R) :
    ‖(monomial d a : MvBoundedSeries σ R)‖ = ‖a‖ := by
  classical
  let f : MvBoundedSeries σ R := monomial d a
  apply le_antisymm
  · rw [norm_le_iff]
    intro e
    rw [coeff_monomial]
    split
    · subst e; exact le_rfl
    · simp
  · simpa [f, coeff_monomial] using norm_coeff_le f d

theorem monomial_zero (a : R) : (monomial 0 a : MvBoundedSeries σ R) = constantHom a := rfl

theorem norm_constantHom (a : R) : ‖(constantHom a : MvBoundedSeries σ R)‖ = ‖a‖ := by
  rw [← monomial_zero, norm_monomial]

theorem norm_one_eq : ‖(1 : MvBoundedSeries σ R)‖ = ‖(1 : R)‖ :=
  norm_constantHom (σ := σ) 1

public instance [NormOneClass R] : NormOneClass (MvBoundedSeries σ R) :=
  ⟨norm_one_eq.trans norm_one⟩

public def X (i : σ) : MvBoundedSeries σ R :=
  monomial (Finsupp.single i 1) 1

@[simp] theorem toSeries_X (i : σ) :
    (X i : MvBoundedSeries σ R).toSeries = MvPowerSeries.X i := rfl

theorem coeff_X [DecidableEq σ] (d : σ →₀ ℕ) (i : σ) :
    coeff d (X i : MvBoundedSeries σ R) = if d = Finsupp.single i 1 then 1 else 0 :=
  coeff_monomial d _ _

theorem norm_X_eq (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ = ‖(1 : R)‖ := by simp [X]

@[simp] theorem norm_X [NormOneClass R] (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ = 1 := by simp [norm_X_eq]

public instance [CompleteSpace R] : CompleteSpace (MvBoundedSeries σ R) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have h (d) : ∃ a, Tendsto (fun n => coeff d (u n)) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete
      ((coeff d : MvBoundedSeries σ R →L[R] R).uniformContinuous.comp_cauchySeq hu)
  choose a ha using h
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ d, ‖coeff d (u n) - a d‖ ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn d => le_of_tendsto
      (tendsto_const_nhds.sub (ha d)).norm ?_⟩
    exact (eventually_ge_atTop N).mono fun m hm =>
      (norm_coeff_le (u n - u m) d).trans (by rw [← dist_eq_norm_sub]; exact (hN n hn m hm).le)
  have ah : ∃ c, ∀ d, ‖a d‖ ≤ c := by
    obtain ⟨N, hN⟩ := near 1 one_pos
    refine ⟨‖u N‖ + 1, fun d => ?_⟩
    rw [← sub_sub_cancel (coeff d (u N)) (a d)]
    exact (norm_sub_le ..).trans (add_le_add (norm_coeff_le ..) (hN N le_rfl d))
  refine ⟨ofCoeff a ah, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := near _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (norm_le_iff.mpr (hN n hn)) (half_lt_self hε)

end MvBoundedSeries

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvBoundedSeries.Map ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

open Filter
open scoped Topology

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

public instance [NormOneLeOne R] : NormOneLeOne (MvBoundedSeries σ R) := ⟨norm_one_eq.trans_le norm_one_le⟩

theorem norm_X_le [NormOneLeOne R] (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ ≤ 1 :=
  (norm_X_eq _).trans_le norm_one_le

public def C : ContractiveHom R (MvBoundedSeries σ R) :=
  ⟨constantHom, fun a => (norm_constantHom a).le⟩

theorem constantHom_eq_C : (constantHom : R →+* MvBoundedSeries σ R) = C.toRingHom := rfl

theorem algebraMap_eq_C {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    algebraMap A (MvBoundedSeries σ R) a = C (algebraMap A R a) := rfl

theorem C_mul (a : R) (f : MvBoundedSeries σ R) : C a * f = a • f :=
  (Algebra.smul_def a f).symm

@[simp] theorem norm_C (a : R) : ‖(C a : MvBoundedSeries σ R)‖ = ‖a‖ := norm_constantHom a

theorem isometry_C : Isometry (C : ContractiveHom R (MvBoundedSeries σ R)) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

theorem C_injective : Function.Injective (C : ContractiveHom R (MvBoundedSeries σ R)) := constantHom_injective

@[simp] theorem toSeries_C (a : R) :
    (C a : MvBoundedSeries σ R).toSeries = MvPowerSeries.C a := rfl

theorem coeff_C [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (C a : MvBoundedSeries σ R) = if d = 0 then a else 0 := coeff_constantHom d a

@[simp] theorem coeff_C_mul (d : σ →₀ ℕ) (a : R) (f : MvBoundedSeries σ R) :
    coeff d (C a * f) = a * coeff d f := by rw [C_mul, coeff_smul, smul_eq_mul]

@[simp] theorem coeff_mul_C (d : σ →₀ ℕ) (a : R) (f : MvBoundedSeries σ R) :
    coeff d (f * C a) = coeff d f * a := by rw [mul_comm, coeff_C_mul, mul_comm]

public def constantCoeff : ContractiveHom (MvBoundedSeries σ R) R :=
  ⟨MvPowerSeries.constantCoeff.comp toSeriesHom, fun f =>
    norm_coeff_le f 0⟩

theorem coeff_zero_eq (f : MvBoundedSeries σ R) :
    coeff 0 f = constantCoeff f := rfl

@[simp] theorem constantCoeff_toSeries (f : MvBoundedSeries σ R) :
    MvPowerSeries.constantCoeff f.toSeries = constantCoeff f := rfl

@[simp] theorem constantCoeff_C (a : R) :
    constantCoeff (C a : MvBoundedSeries σ R) = a := by
  classical
  rw [← coeff_zero_eq, coeff_C, if_pos rfl]

@[simp] theorem constantCoeff_comp_C :
    constantCoeff.comp (C : ContractiveHom R (MvBoundedSeries σ R)) =
      .id R := ContractiveHom.ext (constantCoeff_C (σ := σ))

@[simp] theorem constantCoeff_X (i : σ) :
    constantCoeff (X i : MvBoundedSeries σ R) = 0 := by
  classical
  rw [← coeff_zero_eq, coeff_X, if_neg (Ne.symm (by simp))]

@[simp] theorem constantCoeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvBoundedSeries σ R) :
    constantCoeff (a • f) = a • constantCoeff f := rfl

@[simp] theorem constantCoeff_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    constantCoeff (algebraMap A (MvBoundedSeries σ R) a) = algebraMap A R a :=
  constantCoeff_C _

public def mkHom {D : Type*} [SeminormedRing D] (f : D →+* MvPowerSeries σ R)
    (hb : ∀ a d, ‖MvPowerSeries.coeff d (f a)‖ ≤ ‖a‖)
    : ContractiveHom D (MvBoundedSeries σ R) where
  toFun a := ⟨f a, ⟨_, hb a⟩⟩
  map_zero' := toSeries_injective (map_zero f)
  map_one' := toSeries_injective (map_one f)
  map_add' a b := toSeries_injective (map_add f a b)
  map_mul' a b := toSeries_injective (map_mul f a b)
  norm_le' a := norm_le_iff.mpr (hb a)

@[simp] theorem toSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* MvPowerSeries σ R) (hb) (a) :
    (mkHom (σ := σ) f hb a).toSeries = f a := rfl

variable (φ : ContractiveHom R S)

public def map : ContractiveHom (MvBoundedSeries σ R) (MvBoundedSeries σ S) :=
  mkHom ((MvPowerSeries.map φ.toRingHom).comp toSeriesHom)
    fun f d => (φ.norm_le (coeff d f)).trans (norm_coeff_le f d)

@[simp] theorem toSeries_map (f : MvBoundedSeries σ R) :
    (map φ f).toSeries = MvPowerSeries.map φ.toRingHom f.toSeries := rfl

@[simp] theorem coeff_map (f : MvBoundedSeries σ R) (d) :
    coeff d (map φ f) = φ (coeff d f) := rfl

@[simp] theorem constantCoeff_map (f : MvBoundedSeries σ R) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

@[simp] theorem map_C (a : R) :
    map (σ := σ) φ (C a) = C (φ a) :=
  toSeries_injective (MvPowerSeries.map_C ..)

@[simp] theorem map_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    map (σ := σ) φ (algebraMap _ _ a) = C (φ (algebraMap _ _ a)) := map_C φ _

@[simp] theorem map_monomial (d) (a : R) :
    map (σ := σ) φ (monomial d a) = monomial d (φ a) :=
  toSeries_injective (MvPowerSeries.map_monomial ..)

@[simp] theorem map_X (i : σ) :
    map (σ := σ) φ (X i) = X i :=
  toSeries_injective (MvPowerSeries.map_X ..)

@[simp] theorem map_smulₛₗ (a : R) (f : MvBoundedSeries σ R) :
    map φ (a • f) = φ a • map φ f := by rw [← C_mul, map_mul, map_C, C_mul]

@[simp] theorem map_id : map (σ := σ) (ContractiveHom.id R) = .id _ := rfl

theorem map_comp (ψ : ContractiveHom S T) :
    map (σ := σ) (ψ.comp φ) = (map ψ).comp (map φ) := rfl

variable {φ}

theorem map_injective (h : Function.Injective φ) :
    Function.Injective (map (σ := σ) φ) := by
  intro f g he
  refine MvBoundedSeries.ext fun d => ?_
  apply h
  rw [← coeff_map, ← coeff_map, he]

theorem isometry_map (h : Isometry φ) :
    Isometry (map (σ := σ) φ) := by
  rw [AddMonoidHomClass.isometry_iff_norm] at h ⊢
  intro f
  simp only [norm_eq, coeff_map, h]

public def mapEquiv (φ : IsometricRingEquiv R S) : IsometricRingEquiv (MvBoundedSeries σ R) (MvBoundedSeries σ S) :=
  .ofHomInv (map φ.hom) (map φ.symm.hom)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp] theorem mapEquiv_apply (φ : IsometricRingEquiv R S) (f : MvBoundedSeries σ R) :
    mapEquiv φ f = map φ.hom f := rfl

@[simp] theorem mapEquiv_symm (φ : IsometricRingEquiv R S) :
    (mapEquiv (σ := σ) φ).symm = mapEquiv φ.symm := rfl

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.BoundedSeries.Basic ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

public abbrev BoundedSeries (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :=
  MvBoundedSeries Unit R

namespace BoundedSeries

section

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

public def toPowerSeries : BoundedSeries R →+* PowerSeries R := MvBoundedSeries.toSeriesHom

theorem toPowerSeries_injective :
    Function.Injective (toPowerSeries : BoundedSeries R →+* PowerSeries R) :=
  MvBoundedSeries.toSeries_injective

public def coeff (n : ℕ) : BoundedSeries R →L[R] R :=
  MvBoundedSeries.coeff (Finsupp.single () n)

theorem coeff_def (n : ℕ) :
    (coeff n : BoundedSeries R →L[R] R) = MvBoundedSeries.coeff (Finsupp.single () n) := rfl

@[simp] theorem coeff_toPowerSeries (f : BoundedSeries R) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = coeff n f := rfl

theorem ext {f g : BoundedSeries R} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  toPowerSeries_injective (PowerSeries.ext h)

public def ofPowerSeries (f : PowerSeries R)
    (hf : ∃ c, ∀ n, ‖PowerSeries.coeff n f‖ ≤ c) : BoundedSeries R :=
  ⟨f, by
    obtain ⟨c, hc⟩ := hf
    exact ⟨c, (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right.mp hc⟩⟩

@[simp] theorem toPowerSeries_ofPowerSeries (f : PowerSeries R) (hf) :
    toPowerSeries (ofPowerSeries f hf) = f := rfl

@[simp] theorem coeff_ofPowerSeries (f : PowerSeries R) (hf) (n : ℕ) :
    coeff n (ofPowerSeries f hf) = PowerSeries.coeff n f := rfl

public def ofCoeff (f : ℕ → R) (hf : ∃ c, ∀ n, ‖f n‖ ≤ c) : BoundedSeries R :=
  ofPowerSeries (PowerSeries.mk f) (by simpa)

@[simp] theorem coeff_ofCoeff (f : ℕ → R) (hf) (n) :
    coeff n (ofCoeff f hf) = f n := PowerSeries.coeff_mk ..

@[simp] theorem toPowerSeries_ofCoeff (f : ℕ → R) (hf) :
    toPowerSeries (ofCoeff f hf) = PowerSeries.mk f := rfl

theorem norm_coeff_le (f : BoundedSeries R) (n : ℕ) :
    ‖coeff n f‖ ≤ ‖f‖ := MvBoundedSeries.norm_coeff_le f (Finsupp.single () n)

theorem norm_le_iff {f : BoundedSeries R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ n, ‖coeff n f‖ ≤ c := by
  rw [MvBoundedSeries.norm_le_iff, ← (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right]
  rfl

theorem coeff_mul (n : ℕ) (f g : BoundedSeries R) :
    coeff n (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 f * coeff p.2 g :=
  PowerSeries.coeff_mul n _ _

@[simp] theorem coeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (n : ℕ) (a : A) (f : BoundedSeries R) :
    coeff n (a • f) = a • coeff n f := rfl

public def monomial (n : ℕ) : R →ₗ[R] BoundedSeries R :=
  MvBoundedSeries.monomial (Finsupp.single () n)

@[simp] theorem toPowerSeries_monomial (n : ℕ) (a : R) :
    toPowerSeries (monomial n a : BoundedSeries R) = PowerSeries.monomial n a := rfl

theorem coeff_monomial (m n : ℕ) (a : R) :
    coeff m (monomial n a : BoundedSeries R) = if m = n then a else 0 :=
  PowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (n : ℕ) (a : R) :
    ‖(monomial n a : BoundedSeries R)‖ = ‖a‖ := by simp [monomial]

public def X : BoundedSeries R := MvBoundedSeries.X ()

@[simp] theorem toPowerSeries_X :
    toPowerSeries (X : BoundedSeries R) = PowerSeries.X := rfl

theorem coeff_X (n : ℕ) :
    coeff n (X : BoundedSeries R) = if n = 1 then 1 else 0 :=
  PowerSeries.coeff_X n

theorem norm_X_eq : ‖(X : BoundedSeries R)‖ = ‖(1 : R)‖ := MvBoundedSeries.norm_X_eq ()

@[simp] theorem norm_X [NormOneClass R] : ‖(X : BoundedSeries R)‖ = 1 := MvBoundedSeries.norm_X ()

end

section

open Filter
open scoped Topology

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem norm_X_le [NormOneLeOne R] : ‖(X : BoundedSeries R)‖ ≤ 1 := MvBoundedSeries.norm_X_le ()

public abbrev C : ContractiveHom R (BoundedSeries R) := MvBoundedSeries.C

public abbrev constantCoeff : ContractiveHom (BoundedSeries R) R := MvBoundedSeries.constantCoeff

public abbrev map (φ : ContractiveHom R S) : ContractiveHom (BoundedSeries R) (BoundedSeries S) := MvBoundedSeries.map φ

@[simp] theorem toPowerSeries_C (a : R) :
    toPowerSeries (C a : BoundedSeries R) = PowerSeries.C a := rfl

theorem coeff_C (n : ℕ) (a : R) :
    coeff n (C a : BoundedSeries R) = if n = 0 then a else 0 := PowerSeries.coeff_C ..

@[simp] theorem coeff_C_mul (n : ℕ) (a : R) (f : BoundedSeries R) :
    coeff n (C a * f) = a * coeff n f := MvBoundedSeries.coeff_C_mul ..

@[simp] theorem coeff_mul_C (n : ℕ) (a : R) (f : BoundedSeries R) :
    coeff n (f * C a) = coeff n f * a := MvBoundedSeries.coeff_mul_C ..

theorem coeff_zero_eq (f : BoundedSeries R) :
    coeff 0 f = constantCoeff f := by
  rw [coeff_def, Finsupp.single_zero, MvBoundedSeries.coeff_zero_eq]

@[simp] theorem constantCoeff_toPowerSeries (f : BoundedSeries R) :
    PowerSeries.constantCoeff (toPowerSeries f) = constantCoeff f := rfl

@[simp] theorem constantCoeff_X :
    constantCoeff (X : BoundedSeries R) = 0 := MvBoundedSeries.constantCoeff_X ()

theorem norm_C (a : R) : ‖(C a : BoundedSeries R)‖ = ‖a‖ := MvBoundedSeries.norm_C a

theorem map_C (φ : ContractiveHom R S) (a : R) : map φ (C a) = C (φ a) :=
  MvBoundedSeries.map_C _ _

theorem constantCoeff_C (a : R) : constantCoeff (C a) = a :=
  MvBoundedSeries.constantCoeff_C _

theorem constantCoeff_map (φ : ContractiveHom R S) (f) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

variable (φ : ContractiveHom R S)

@[simp] theorem toPowerSeries_map (f : BoundedSeries R) :
    toPowerSeries (map φ f) = PowerSeries.map φ.toRingHom (toPowerSeries f) := rfl

@[simp] theorem coeff_map (f : BoundedSeries R) (n : ℕ) :
    coeff n (map φ f) = φ (coeff n f) := rfl

@[simp] theorem map_monomial (n : ℕ) (a : R) :
    map φ (monomial n a) = monomial n (φ a) :=
  MvBoundedSeries.map_monomial ..

@[simp] theorem map_X : map φ X = X := MvBoundedSeries.map_X φ ()

public def mkHom {D : Type*} [SeminormedRing D] (f : D →+* PowerSeries R)
    (hb : ∀ a n, ‖PowerSeries.coeff n (f a)‖ ≤ ‖a‖) :
    ContractiveHom D (BoundedSeries R) :=
  MvBoundedSeries.mkHom f fun a =>
    (Finsupp.uniqueEquiv (M := ℕ) ()).symm.forall_congr_right.mp (hb a)

@[simp] theorem toPowerSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* PowerSeries R) (hb) (a) :
    toPowerSeries (mkHom f hb a) = f a := rfl

end

end BoundedSeries

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvTate.Basic ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

public structure MvTate (R : Type*) [NormedCommRing R] [IsUltrametricDist R]
    {σ : Type*} (r : σ → Radius) where
  toSeries : MvPowerSeries σ R
  isRestricted : toSeries.IsRestricted (fun i => (r i : ℝ))

namespace MvTate

open Filter
open scoped Topology

variable {σ R : Type*} {r : σ → Radius} [NormedCommRing R] [IsUltrametricDist R]

theorem toSeries_injective : Function.Injective
    (toSeries : MvTate R r → MvPowerSeries σ R) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

public instance : Zero (MvTate R r) :=
  ⟨⟨0, MvPowerSeries.isRestricted_zero _⟩⟩

public instance : Add (MvTate R r) := ⟨fun x y =>
  ⟨_, MvPowerSeries.isRestricted.add _ x.isRestricted y.isRestricted⟩⟩

public instance : Neg (MvTate R r) := ⟨fun x =>
  ⟨_, MvPowerSeries.isRestricted.neg _ x.isRestricted⟩⟩

public instance : Sub (MvTate R r) := ⟨fun x y =>
  ⟨_, (MvPowerSeries.IsRestricted.subring _).sub_mem x.isRestricted y.isRestricted⟩⟩

public instance : One (MvTate R r) :=
  ⟨⟨1, MvPowerSeries.isRestricted_one _⟩⟩

public instance : NatCast (MvTate R r) :=
  ⟨fun n => ⟨_, MvPowerSeries.isRestricted_C _ (n : R)⟩⟩

public instance : IntCast (MvTate R r) :=
  ⟨fun n => ⟨_, MvPowerSeries.isRestricted_C _ (n : R)⟩⟩

public instance : Mul (MvTate R r) := ⟨fun x y =>
  ⟨_, MvPowerSeries.isRestricted.mul _ x.isRestricted y.isRestricted⟩⟩

public instance : Pow (MvTate R r) ℕ := ⟨fun x n =>
  ⟨_, (MvPowerSeries.IsRestricted.subring _).pow_mem x.isRestricted n⟩⟩

variable {A : Type*} [CommSemiring A] [Algebra A R]

public instance (priority := low) : SMul A (MvTate R r) := ⟨fun a x => ⟨a • x.toSeries, by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  exact MvPowerSeries.isRestricted.mul _ (MvPowerSeries.isRestricted_C ..) x.isRestricted⟩⟩

public instance : CommRing (MvTate R r) := fast_instance%
  Function.Injective.commRing toSeries toSeries_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => map_natCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)
    (fun _ => map_intCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)

public def toSeriesHom : MvTate R r →+* MvPowerSeries σ R where
  toFun := toSeries
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem toSeriesHom_apply (f : MvTate R r) : toSeriesHom f = f.toSeries := rfl

public def constantHom : R →+* MvTate R r where
  toFun a := ⟨_, MvPowerSeries.isRestricted_C _ a⟩
  map_one' := toSeries_injective (map_one (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_mul' _ _ := toSeries_injective (map_mul (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)
  map_zero' := toSeries_injective (map_zero (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_add' _ _ := toSeries_injective (map_add (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)

public instance : Algebra A (MvTate R r) where
  algebraMap := constantHom.comp (algebraMap A R)
  commutes' _ _ := mul_comm _ _
  smul_def' a x := toSeries_injective (show
       a • x.toSeries = MvPowerSeries.C (algebraMap A R a) * x.toSeries by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply])

theorem algebraMap_apply (a : A) :
    algebraMap A (MvTate R r) a = constantHom (algebraMap A R a) := rfl

theorem constantHom_eq_algebraMap :
    (constantHom : R →+* MvTate R r) = algebraMap R (MvTate R r) := rfl

public instance {D : Type*} [CommSemiring D] [Algebra D R] [SMul A D] [IsScalarTower A D R] :
    IsScalarTower A D (MvTate R r) :=
  ⟨fun a d x => toSeries_injective (smul_assoc a d x.toSeries)⟩

public instance : Inhabited (MvTate R r) := ⟨0⟩

@[simp] theorem toSeries_zero : (0 : MvTate R r).toSeries = 0 := rfl
@[simp] theorem toSeries_one : (1 : MvTate R r).toSeries = 1 := rfl
@[simp] theorem toSeries_add (x y : MvTate R r) : (x + y).toSeries = x.toSeries + y.toSeries := rfl
@[simp] theorem toSeries_neg (x : MvTate R r) : (-x).toSeries = -x.toSeries := rfl
@[simp] theorem toSeries_sub (x y : MvTate R r) : (x - y).toSeries = x.toSeries - y.toSeries := rfl
@[simp] theorem toSeries_mul (x y : MvTate R r) : (x * y).toSeries = x.toSeries * y.toSeries := rfl
@[simp] theorem toSeries_pow (x : MvTate R r) (n : ℕ) : (x ^ n).toSeries = x.toSeries ^ n := rfl

@[simp] theorem toSeries_smul (a : A) (x : MvTate R r) :
    (a • x).toSeries = a • x.toSeries := rfl

@[simp] theorem toSeries_constantHom (a : R) :
    (constantHom a : MvTate R r).toSeries = MvPowerSeries.C a := rfl

@[simp] theorem toSeries_algebraMap (a : A) :
    (algebraMap A (MvTate R r) a).toSeries = MvPowerSeries.C (algebraMap A R a) := rfl

public instance : Norm (MvTate R r) :=
  ⟨fun f => MvPowerSeries.gaussNorm norm (fun i => r i) f.toSeries⟩

theorem norm_eq_gaussNorm (f : MvTate R r) :
    ‖f‖ = MvPowerSeries.gaussNorm norm (fun i => r i) f.toSeries := rfl

theorem hasGaussNorm (f : MvTate R r) :
    MvPowerSeries.HasGaussNorm norm (fun i => r i) f.toSeries :=
  Tendsto.bddAbove_range_of_cofinite f.isRestricted

theorem isNonarchimedean_norm (f g : MvTate R r) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  MvPowerSeries.gaussNorm_add_le_max _ _ _ _ (fun i => (r i).2.le)
    norm_nonneg IsUltrametricDist.norm_add_le_max f.hasGaussNorm g.hasGaussNorm

theorem gaussNorm_nonneg (f : MvTate R r) : 0 ≤ ‖f‖ :=
  MvPowerSeries.gaussNorm_nonneg _ _ _ norm_nonneg

public def ringNorm : RingNorm (MvTate R r) where
  toFun := norm
  map_zero' := MvPowerSeries.gaussNorm_zero _ _ norm_zero
  add_le' f g := (isNonarchimedean_norm f g).trans (max_le (le_add_of_nonneg_right (gaussNorm_nonneg g))
    (le_add_of_nonneg_left (gaussNorm_nonneg f)))
  neg' _ := MvPowerSeries.gaussNorm_neg _ _ norm_neg _
  mul_le' f g := MvPowerSeries.gaussNorm_mul_le _ _ _ _ (fun i => (r i).2.le)
    norm_nonneg norm_mul_le IsUltrametricDist.isNonarchimedean_norm norm_zero
    f.hasGaussNorm g.hasGaussNorm
  eq_zero_of_map_eq_zero' f h := toSeries_injective
    ((MvPowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero norm_nonneg
      (fun _ => norm_eq_zero.mp) (fun i => (r i).2) f.hasGaussNorm).mp h)

public instance : NormedCommRing (MvTate R r) := fast_instance%
  { (inferInstance : CommRing (MvTate R r)) with
    __ := ringNorm.toNormedRing }

public instance : IsUltrametricDist (MvTate R r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_norm

public def weight (r : σ → Radius) (d : σ →₀ ℕ) : ℝ :=
  d.prod (fun i n => (r i : ℝ)^n)

theorem weight_pos (r : σ → Radius) (d : σ →₀ ℕ) : 0 < weight r d :=
  Finset.prod_pos fun i _ => pow_pos (r i).2 _

@[simp] theorem weight_single (i : σ) (n : ℕ) :
    weight r (Finsupp.single i n) = (r i : ℝ)^n := by simp [weight]

@[simp] theorem weight_zero : weight r 0 = 1 := by simp [weight]

theorem weight_add (d e : σ →₀ ℕ) :
    weight r (d + e) = weight r d * weight r e := by
  classical
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])

@[simp] theorem weight_one (d : σ →₀ ℕ) :
    weight 1 d = 1 := by simp [weight]

theorem norm_coeff_toSeries_mul_weight_le (f : MvTate R r) (d : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff d f.toSeries‖ * weight r d ≤ ‖f‖ :=
  MvPowerSeries.le_gaussNorm _ _ _ f.hasGaussNorm d

public def coeff (d : σ →₀ ℕ) : MvTate R r →L[R] R :=
  LinearMap.mkContinuous
    { toFun := fun f => MvPowerSeries.coeff d f.toSeries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (weight r d)⁻¹ fun f =>
      (le_inv_mul_iff₀ (weight_pos _ _)).mpr ((mul_comm ..).trans_le (norm_coeff_toSeries_mul_weight_le f d))

theorem coeff_def (f : MvTate R r) (d : σ →₀ ℕ) :
    coeff d f = MvPowerSeries.coeff d f.toSeries := rfl

theorem ext {f g : MvTate R r} (h : ∀ d, coeff d f = coeff d g) : f = g :=
  toSeries_injective (MvPowerSeries.ext h)

theorem tendsto_norm_coeff_mul_weight (f : MvTate R r) :
    Tendsto (fun d => ‖coeff d f‖ * weight r d) cofinite (𝓝 0) :=
  f.isRestricted

theorem norm_coeff_le (f : MvTate R r) (d : σ →₀ ℕ) :
    ‖coeff d f‖ * weight r d ≤ ‖f‖ :=
  f.norm_coeff_toSeries_mul_weight_le d

theorem norm_eq (f : MvTate R r) :
    ‖f‖ = ⨆ d, ‖coeff d f‖ * weight r d := rfl

theorem norm_le_iff {f : MvTate R r} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖coeff d f‖ * weight r d ≤ c :=
  ciSup_le_iff f.hasGaussNorm

theorem exists_norm_coeff_mul_weight_eq (f : MvTate R r) : ∃ d, ‖coeff d f‖ * weight r d = ‖f‖ := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  obtain ⟨c, hc, h⟩ := exists_between (norm_pos_iff.mpr hf)
  let F d := ‖coeff d f‖ * weight r d
  have hfin : {d | c ≤ F d}.Finite := by
    simpa [Filter.eventually_cofinite, F] using
      f.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds hc)
  obtain ⟨d₀, hd₀⟩ := not_forall.mp (mt norm_le_iff.mpr h.not_ge)
  obtain ⟨d, hd, hm⟩ := Set.exists_max_image _ F hfin ⟨d₀, le_of_not_ge hd₀⟩
  exact ⟨d, le_antisymm (norm_coeff_le f d) (norm_le_iff.mpr fun j =>
    (le_total c (F j)).elim (hm j) fun h => h.trans hd)⟩

theorem norm_lt_iff {f : MvTate R r} {c : ℝ} :
    ‖f‖ < c ↔ ∀ d, ‖coeff d f‖ * weight r d < c := by
  constructor
  · exact fun h d => lt_of_le_of_lt (norm_coeff_le f d) h
  · obtain ⟨d, hd⟩ := f.exists_norm_coeff_mul_weight_eq
    exact fun h => hd ▸ h d

@[simp] theorem coeff_smul (a : A) (f : MvTate R r) (d : σ →₀ ℕ) :
    coeff d (a • f) = a • coeff d f := rfl

public instance {D : Type*} [SeminormedCommRing D] [Algebra D R] [IsBoundedSMul D R] :
    IsBoundedSMul D (MvTate R r) :=
  IsBoundedSMul.of_norm_smul_le fun a f => norm_le_iff.mpr fun d =>
    calc
      _ = ‖a • coeff d f‖ * weight r d := rfl
      _ ≤ (‖a‖ * ‖coeff d f‖) * weight r d :=
        mul_le_mul_of_nonneg_right (norm_smul_le ..) (weight_pos _ _).le
      _ ≤ ‖a‖ * ‖f‖ := (mul_assoc ..).trans_le
        (mul_le_mul_of_nonneg_left (norm_coeff_le ..) (norm_nonneg _))

public instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (MvTate R r) :=
  .mk (fun _ _ => norm_smul_le ..)

public instance [Nontrivial R] : Nontrivial (MvTate R r) :=
  toSeriesHom.domain_nontrivial

theorem constantHom_injective : Function.Injective (constantHom : R →+* MvTate R r) :=
  fun _ _ h => MvPowerSeries.C_injective (σ := σ) (congrArg toSeries h)

public instance (p : ℕ) [CharP R p] : CharP (MvTate R r) p := by
  constructor
  intro n
  rw [← map_natCast (constantHom : R →+* MvTate R r) n,
    map_eq_zero_iff _ constantHom_injective, CharP.cast_eq_zero_iff R p]

public def ofCoeff (a : (σ →₀ ℕ) → R)
    (ha : Tendsto (fun d => ‖a d‖ * weight r d) cofinite (𝓝 0)) :
    MvTate R r :=
  ⟨a, ha⟩

@[simp] theorem coeff_ofCoeff (a : (σ →₀ ℕ) → R) (ha) (d : σ →₀ ℕ) :
    coeff d (ofCoeff (r := r) a ha) = a d := rfl

theorem coeff_mul [DecidableEq σ] (d : σ →₀ ℕ) (f g : MvTate R r) :
    coeff d (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeff p.1 f * coeff p.2 g :=
  MvPowerSeries.coeff_mul ..

theorem coeff_constantHom [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (constantHom a : MvTate R r) = if d = 0 then a else 0 :=
  MvPowerSeries.coeff_C ..

public def monomial (d : σ →₀ ℕ) : R →ₗ[R] MvTate R r where
  toFun a := ⟨_, MvPowerSeries.isRestricted_monomial _ d a⟩
  map_add' a b := toSeries_injective (map_add (MvPowerSeries.monomial d) a b)
  map_smul' a b := toSeries_injective (map_smul (MvPowerSeries.monomial d) a b)

@[simp] theorem toSeries_monomial (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvTate R r).toSeries = MvPowerSeries.monomial d a := rfl

theorem coeff_monomial [DecidableEq σ] (d e : σ →₀ ℕ) (a : R) :
    coeff d (monomial e a : MvTate R r) = if d = e then a else 0 :=
  MvPowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (d : σ →₀ ℕ) (a : R) :
    ‖(monomial d a : MvTate R r)‖ = ‖a‖ * weight r d := by
  classical
  let f : MvTate R r := monomial d a
  apply le_antisymm
  · rw [norm_le_iff]
    intro e
    rw [coeff_monomial]
    split
    · subst e; exact le_rfl
    · simpa using (mul_nonneg (norm_nonneg a) (weight_pos r d).le)
  · simpa [f, coeff_monomial] using norm_coeff_le f d

theorem monomial_zero (a : R) : (monomial 0 a : MvTate R r) = constantHom a := rfl

theorem norm_constantHom (a : R) : ‖(constantHom a : MvTate R r)‖ = ‖a‖ := by
  rw [← monomial_zero, norm_monomial, weight_zero, mul_one]

theorem norm_one_eq : ‖(1 : MvTate R r)‖ = ‖(1 : R)‖ :=
  norm_constantHom (r := r) 1

public instance [NormOneClass R] : NormOneClass (MvTate R r) :=
  ⟨norm_one_eq.trans norm_one⟩

public def X (i : σ) : MvTate R r :=
  monomial (Finsupp.single i 1) 1

@[simp] theorem toSeries_X (i : σ) :
    (X i : MvTate R r).toSeries = MvPowerSeries.X i := rfl

theorem coeff_X [DecidableEq σ] (d : σ →₀ ℕ) (i : σ) :
    coeff d (X i : MvTate R r) = if d = Finsupp.single i 1 then 1 else 0 :=
  coeff_monomial d _ _

theorem norm_X_eq (i : σ) :
    ‖(X i : MvTate R r)‖ = ‖(1 : R)‖ * (r i : ℝ) := by simp [X]

@[simp] theorem norm_X [NormOneClass R] (i : σ) :
    ‖(X i : MvTate R r)‖ = (r i : ℝ) := by simp [norm_X_eq]

public instance [CompleteSpace R] : CompleteSpace (MvTate R r) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have h (d) : ∃ a, Tendsto (fun n => coeff d (u n)) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete
      ((coeff d : MvTate R r →L[R] R).uniformContinuous.comp_cauchySeq hu)
  choose a ha using h
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ d, ‖coeff d (u n) - a d‖ * weight r d ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn d => le_of_tendsto
      ((tendsto_const_nhds.sub (ha d)).norm.mul tendsto_const_nhds) ?_⟩
    exact (eventually_ge_atTop N).mono fun m hm =>
      (norm_coeff_le (u n - u m) d).trans (by rw [← dist_eq_norm_sub]; exact (hN n hn m hm).le)
  have ah : Tendsto (fun d => ‖a d‖ * weight r d) cofinite (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := near _ (half_pos hε)
    filter_upwards [(u N).tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds (half_pos hε))] with d hd
    change ‖coeff d (u N)‖ * weight r d < ε / 2 at hd
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (weight_pos r d).le)]
    calc
      _ ≤ (‖coeff d (u N)‖ + ‖coeff d (u N) - a d‖) * weight r d :=
        mul_le_mul_of_nonneg_right
          (by simpa using norm_sub_le (coeff d (u N)) (coeff d (u N) - a d))
          (weight_pos r d).le
      _ < ε / 2 + ε / 2 := by rw [add_mul]; exact add_lt_add_of_lt_of_le hd (hN N le_rfl d)
      _ = ε := add_halves _
  refine ⟨ofCoeff a ah, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := near _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (norm_le_iff.mpr (hN n hn)) (half_lt_self hε)

theorem hasSum (f : MvTate R r) :
    HasSum (fun d => monomial d (coeff d f)) f := by
  classical
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hfin : {d | ¬ ‖coeff d f‖ * weight r d < ε}.Finite :=
    f.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop hfin.toFinset] with s hs
  rw [dist_comm, dist_eq_norm_sub, norm_lt_iff]
  intro d
  by_cases hd : d ∈ s
  · simpa [map_sub, map_sum, coeff_monomial, hd] using hε
  · have : ‖coeff d f‖ * weight r d < ε :=
      by_contra fun h => hd (hs (hfin.mem_toFinset.mpr h))
    simpa [map_sub, map_sum, coeff_monomial, hd] using this

section Multiplicative

variable [NormMulClass R]

theorem product_lead (f g : MvTate R r) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ d, ‖coeff d (f * g)‖ * weight r d = ‖f‖ * ‖g‖ ∧
      (d = 0 → ∀ i ≠ 0, ‖coeff i f‖ * weight r i < ‖f‖) := by
  let : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  let w (a : MvTate R r) d := ‖coeff d a‖ * weight r d
  have h (a : MvTate R r) (ha : a ≠ 0) :
      ∃ i, w a i = ‖a‖ ∧ ∀ u, w a u = ‖a‖ → toLex u ≤ toLex i := by
    have hfin : {d | ‖a‖ ≤ w a d}.Finite := by
      simpa [eventually_cofinite, w] using
        a.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds (norm_pos_iff.mpr ha))
    exact Set.exists_max_image {d | w a d = ‖a‖} toLex
      (hfin.subset fun _ h => le_of_eq (Eq.symm h)) a.exists_norm_coeff_mul_weight_eq
  obtain ⟨i, hi, hi'⟩ := h f hf
  obtain ⟨j, hj, hj'⟩ := h g hg
  have pair (u v) (h : u + v = i + j) :
      ‖coeff u f * coeff v g‖ * weight r (i + j) = w f u * w g v := by
    rw [← h, weight_add, norm_mul, mul_mul_mul_comm]
  refine ⟨i + j, ?_, ?_⟩
  · rw [MvTate.coeff_mul, IsNonarchimedean.apply_sum_eq_of_lt
      IsUltrametricDist.isNonarchimedean_norm (fun x ↦ (norm_neg x).symm)
      (k := (i, j)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
    · exact (pair i j rfl).trans (congrArg₂ _ hi hj)
    · rintro ⟨u, v⟩ huv hne
      have h : u + v = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      apply (mul_lt_mul_iff_left₀ (weight_pos r (i + j))).mp
      change ‖coeff u f * coeff v g‖ * _ < ‖coeff i f * coeff j g‖ * _
      rw [pair u v h, pair i j rfl, hi, hj]
      have huv' := mul_le_mul_of_nonneg_left (g.norm_coeff_le v)
        (show 0 ≤ w f u from mul_nonneg (norm_nonneg _) (weight_pos r u).le)
      rcases (show w f u ≤ ‖f‖ from f.norm_coeff_le u).lt_or_eq with hu|hu
      · exact lt_of_le_of_lt huv' (mul_lt_mul_of_pos_right hu (norm_pos_iff.mpr hg))
      rw [hu]
      apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr hf)
      apply lt_of_le_of_ne (g.norm_coeff_le v)
      intro hv
      have h' : toLex u + toLex v = toLex i + toLex j := congrArg toLex h
      rcases (hi' _ hu).lt_or_eq with hu' | hu'
      · exact (add_lt_add_of_lt_of_le hu' (hj' _ hv)).ne h'
      have hui := toLex.injective hu'
      subst u
      exact hne (Prod.ext rfl (add_left_cancel h))
  · intro he u hu
    obtain ⟨rfl, _⟩ := add_eq_zero_iff_of_nonneg (show 0 ≤ i from fun _ => Nat.zero_le _)
      (show 0 ≤ j from fun _ => Nat.zero_le _) |>.mp he
    exact lt_of_le_of_ne (f.norm_coeff_le u) fun h =>
      hu (toLex.injective (le_antisymm (hi' _ h)
        (Finsupp.toLex_monotone (fun _ => Nat.zero_le _))))

public instance : NormMulClass (MvTate R r) where
  norm_mul f g := by
    apply le_antisymm (norm_mul_le ..)
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    obtain ⟨d, hd, _⟩ := product_lead f g hf hg
    rw [← hd]
    exact norm_coeff_le ..

variable [Nontrivial R]

theorem coeff_lt_of_isUnit {f : MvTate R r} (hf : IsUnit f)
    {i : σ →₀ ℕ} (hi : i ≠ 0) :
    ‖coeff i f‖ * weight r i < ‖f‖ := by
  classical
  rcases hf with ⟨u, rfl⟩
  obtain ⟨d, hd, hm⟩ := product_lead (u : MvTate R r) ↑u⁻¹ u.ne_zero u⁻¹.ne_zero
  rw [← norm_mul, Units.mul_inv] at hd
  have : d = 0 := by
    by_contra h
    have hz : coeff d (1 : MvTate R r) = 0 := by
      rw [← map_one (constantHom : R →+* MvTate R r), coeff_constantHom, if_neg h]
    rw [hz, norm_zero, zero_mul] at hd
    exact (norm_ne_zero_iff.mpr one_ne_zero) hd.symm
  exact hm this i hi

end Multiplicative

public def ofMvPolynomial (r : σ → Radius) :
    MvPolynomial σ R →ₐ[R] MvTate R r where
  toFun p := ⟨p, by
    apply tendsto_nhds_of_eventually_eq
    simp only [eventually_cofinite]
    refine p.support.finite_toSet.subset ?_
    intro d hd
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro he
    apply hd
    simp [he]⟩
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' f g := toSeries_injective (MvPolynomial.coe_mul f g)
  map_one' := toSeries_injective MvPolynomial.coe_one
  commutes' a := toSeries_injective (MvPolynomial.coe_C a)

@[simp] theorem toSeries_ofMvPolynomial (p : MvPolynomial σ R) :
    (ofMvPolynomial r p).toSeries = p := rfl

@[simp] theorem coeff_ofMvPolynomial (p : MvPolynomial σ R) (d) :
    coeff d (ofMvPolynomial r p) = p.coeff d := rfl

theorem ofMvPolynomial_C_eq_constantHom (a : R) :
    ofMvPolynomial r (MvPolynomial.C a) = constantHom a :=
  toSeries_injective (MvPolynomial.coe_C a)

@[simp] theorem ofMvPolynomial_X (i : σ) :
    ofMvPolynomial (R := R) r (MvPolynomial.X i) = X i :=
  toSeries_injective (MvPolynomial.coe_X i)

@[simp] theorem ofMvPolynomial_monomial (d : σ →₀ ℕ) (a : R) :
    ofMvPolynomial r (MvPolynomial.monomial d a) = monomial d a :=
  toSeries_injective (MvPolynomial.coe_monomial d a)

theorem ofMvPolynomial_injective :
    Function.Injective (ofMvPolynomial (R := R) r) :=
  fun _ _ h => MvPolynomial.coe_injective σ R (congrArg toSeries h)

theorem denseRange_ofMvPolynomial : DenseRange (ofMvPolynomial (R := R) r) := by
  intro f
  refine mem_closure_of_tendsto f.hasSum (Eventually.of_forall fun s => ?_)
  exact ⟨∑ d ∈ s, MvPolynomial.monomial d (coeff d f), by simp⟩

theorem norm_ofMvPolynomial_le_iff {p : MvPolynomial σ R} {c : ℝ} :
    ‖ofMvPolynomial r p‖ ≤ c ↔ ∀ d, ‖p.coeff d‖ * weight r d ≤ c := norm_le_iff

end MvTate

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvTate.Map ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvTate

open Filter
open scoped Topology

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

variable {r s : σ → Radius}

public instance [NormOneLeOne R] : NormOneLeOne (MvTate R r) := ⟨norm_one_eq.trans_le norm_one_le⟩

theorem norm_X_le [NormOneLeOne R] (i : σ) :
    ‖(X i : MvTate R r)‖ ≤ r i :=
  (norm_X_eq _).trans_le <| mul_le_of_le_one_left (r i).2.le norm_one_le

public def C : ContractiveHom R (MvTate R r) :=
  ⟨constantHom, fun a => (norm_constantHom a).le⟩

theorem constantHom_eq_C : (constantHom : R →+* MvTate R r) = C.toRingHom := rfl

theorem algebraMap_eq_C {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    algebraMap A (MvTate R r) a = C (algebraMap A R a) := rfl

theorem C_mul (a : R) (f : MvTate R r) : C a * f = a • f :=
  (Algebra.smul_def a f).symm

@[simp] theorem norm_C (a : R) : ‖(C a : MvTate R r)‖ = ‖a‖ := norm_constantHom a

theorem isometry_C : Isometry (C : ContractiveHom R (MvTate R r)) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

theorem C_injective : Function.Injective (C : ContractiveHom R (MvTate R r)) := constantHom_injective

@[simp] theorem toSeries_C (a : R) :
    (C a : MvTate R r).toSeries = MvPowerSeries.C a := rfl

theorem coeff_C [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (C a : MvTate R r) = if d = 0 then a else 0 := coeff_constantHom d a

theorem ofMvPolynomial_C (a : R) :
    ofMvPolynomial r (MvPolynomial.C a) = C a := ofMvPolynomial_C_eq_constantHom a

@[simp] theorem coeff_C_mul (d : σ →₀ ℕ) (a : R) (f : MvTate R r) :
    coeff d (C a * f) = a * coeff d f := by rw [C_mul, coeff_smul, smul_eq_mul]

@[simp] theorem coeff_mul_C (d : σ →₀ ℕ) (a : R) (f : MvTate R r) :
    coeff d (f * C a) = coeff d f * a := by rw [mul_comm, coeff_C_mul, mul_comm]

theorem monomial_eq (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvTate R r) = C a * ∏ i ∈ d.support, X i ^ d i := by
  simpa only [ofMvPolynomial_monomial, map_mul, ofMvPolynomial_C, Finsupp.prod, map_prod,
    map_pow, ofMvPolynomial_X] using
      congrArg (ofMvPolynomial r) (MvPolynomial.monomial_eq (σ := σ) (s := d) (a := a))

public def constantCoeff : ContractiveHom (MvTate R r) R :=
  ⟨MvPowerSeries.constantCoeff.comp toSeriesHom, fun f =>
    show ‖coeff 0 f‖ ≤ _ by simpa using norm_coeff_le f 0⟩

theorem coeff_zero_eq (f : MvTate R r) :
    coeff 0 f = constantCoeff f := rfl

@[simp] theorem constantCoeff_toSeries (f : MvTate R r) :
    MvPowerSeries.constantCoeff f.toSeries = constantCoeff f := rfl

@[simp] theorem constantCoeff_ofMvPolynomial (p : MvPolynomial σ R) :
    constantCoeff (ofMvPolynomial r p) = MvPolynomial.constantCoeff p := rfl

@[simp] theorem constantCoeff_C (a : R) :
    constantCoeff (C a : MvTate R r) = a := by
  classical
  rw [← coeff_zero_eq, coeff_C, if_pos rfl]

@[simp] theorem constantCoeff_comp_C :
    constantCoeff.comp (C : ContractiveHom R (MvTate R r)) =
      .id R := ContractiveHom.ext (constantCoeff_C (r := r))

@[simp] theorem constantCoeff_X (i : σ) :
    constantCoeff (X i : MvTate R r) = 0 := by
  classical
  rw [← coeff_zero_eq, coeff_X, if_neg (Ne.symm (by simp))]

@[simp] theorem constantCoeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvTate R r) :
    constantCoeff (a • f) = a • constantCoeff f := rfl

@[simp] theorem constantCoeff_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    constantCoeff (algebraMap A (MvTate R r) a) = algebraMap A R a :=
  constantCoeff_C _

theorem weight_mono (d : σ →₀ ℕ) : Monotone (fun r => weight r d) :=
  fun r _ h => Finset.prod_le_prod
    (fun i _ => pow_nonneg (r i).2.le _)
    fun i _ => pow_le_pow_left₀ (r i).2.le (h i) _

public def mkHom {D : Type*} [SeminormedRing D] (f : D →+* MvPowerSeries σ R)
    (hb : ∀ a d, ‖MvPowerSeries.coeff d (f a)‖ * weight r d ≤ ‖a‖)
    (ht : ∀ a, Tendsto (fun d => ‖MvPowerSeries.coeff d (f a)‖ * weight r d)
      cofinite (𝓝 0)) : ContractiveHom D (MvTate R r) where
  toFun a := ⟨f a, ht a⟩
  map_zero' := toSeries_injective (map_zero f)
  map_one' := toSeries_injective (map_one f)
  map_add' a b := toSeries_injective (map_add f a b)
  map_mul' a b := toSeries_injective (map_mul f a b)
  norm_le' a := norm_le_iff.mpr (hb a)

@[simp] theorem toSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* MvPowerSeries σ R) (hb ht) (a) :
    (mkHom (r := r) f hb ht a).toSeries = f a := rfl

public def restrict (h : s ≤ r) : ContractiveHom (MvTate R r) (MvTate R s) :=
  mkHom toSeriesHom
    (fun f d => (mul_le_mul_of_nonneg_left (weight_mono d h) (norm_nonneg _)).trans
      (norm_coeff_le f d))
    fun f => squeeze_zero (fun d => mul_nonneg (norm_nonneg _) (weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_left (weight_mono d h) (norm_nonneg _)) f.tendsto_norm_coeff_mul_weight

section

variable (h : s ≤ r)

@[simp] theorem toSeries_restrict (f : MvTate R r) :
    (restrict h f).toSeries = f.toSeries := rfl

@[simp] theorem coeff_restrict (f : MvTate R r) (d) :
    coeff d (restrict h f) = coeff d f := rfl

@[simp] theorem constantCoeff_restrict (f : MvTate R r) :
    constantCoeff (restrict h f) = constantCoeff f := rfl

theorem restrict_injective :
    Function.Injective (restrict (R := R) h) :=
  fun _ _ e => toSeries_injective (congrArg (toSeries (r := s)) e)

@[simp] theorem restrict_C (a : R) :
    restrict h (C a) = C a := rfl

@[simp] theorem restrict_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    restrict (R := R) h (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem restrict_monomial (d) (a : R) :
    restrict h (monomial d a) = monomial d a := rfl

@[simp] theorem restrict_X (i : σ) :
    restrict (R := R) h (X i) = X i := rfl

@[simp] theorem restrict_ofMvPolynomial (p : MvPolynomial σ R) :
    restrict h (ofMvPolynomial r p) = ofMvPolynomial s p := rfl

@[simp] theorem restrict_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvTate R r) :
    restrict h (a • f) = a • restrict h f := rfl

@[simp] theorem restrict_refl :
    restrict (R := R) (le_refl r) = .id _ := rfl

@[simp] theorem restrict_comp {t} (h' : t ≤ s) :
    (restrict h').comp (restrict (R := R) h) = restrict (h'.trans h) := rfl

end

variable (φ : ContractiveHom R S)

public def map : ContractiveHom (MvTate R r) (MvTate S r) :=
  mkHom ((MvPowerSeries.map φ.toRingHom).comp toSeriesHom)
    (fun f d => (mul_le_mul_of_nonneg_right (φ.norm_le (coeff d f))
      (weight_pos _ _).le).trans (norm_coeff_le f d))
    fun f => squeeze_zero (fun d => mul_nonneg (norm_nonneg _) (weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_right (φ.norm_le (coeff d f)) (weight_pos _ _).le)
      f.tendsto_norm_coeff_mul_weight

@[simp] theorem toSeries_map (f : MvTate R r) :
    (map φ f).toSeries = MvPowerSeries.map φ.toRingHom f.toSeries := rfl

@[simp] theorem coeff_map (f : MvTate R r) (d) :
    coeff d (map φ f) = φ (coeff d f) := rfl

@[simp] theorem constantCoeff_map (f : MvTate R r) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

@[simp] theorem map_C (a : R) :
    map (r := r) φ (C a) = C (φ a) :=
  toSeries_injective (MvPowerSeries.map_C ..)

@[simp] theorem map_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    map (r := r) φ (algebraMap _ _ a) = C (φ (algebraMap _ _ a)) := map_C φ _

@[simp] theorem map_monomial (d) (a : R) :
    map (r := r) φ (monomial d a) = monomial d (φ a) :=
  toSeries_injective (MvPowerSeries.map_monomial ..)

@[simp] theorem map_X (i : σ) :
    map (r := r) φ (X i) = X i :=
  toSeries_injective (MvPowerSeries.map_X ..)

@[simp] theorem map_ofMvPolynomial (p : MvPolynomial σ R) :
    map φ (ofMvPolynomial r p) =
      ofMvPolynomial r (MvPolynomial.map φ.toRingHom p) := by apply MvTate.ext; intro d; simp [MvPolynomial.coeff_map]

@[simp] theorem map_smulₛₗ (a : R) (f : MvTate R r) :
    map φ (a • f) = φ a • map φ f := by rw [← C_mul, map_mul, map_C, C_mul]

theorem map_restrict (h : s ≤ r) (f : MvTate R r) :
    map φ (restrict h f) = restrict h (map φ f) := rfl

@[simp] theorem map_id : map (r := r) (ContractiveHom.id R) = .id _ := rfl

theorem map_comp (ψ : ContractiveHom S T) :
    map (r := r) (ψ.comp φ) = (map ψ).comp (map φ) := rfl

variable {φ}

theorem map_injective (h : Function.Injective φ) :
    Function.Injective (map (r := r) φ) := by
  intro f g he
  refine MvTate.ext fun d => ?_
  apply h
  rw [← coeff_map, ← coeff_map, he]

theorem isometry_map (h : Isometry φ) :
    Isometry (map (r := r) φ) := by
  rw [AddMonoidHomClass.isometry_iff_norm] at h ⊢
  intro f
  simp only [norm_eq, coeff_map, h]

theorem denseRange_map (h : DenseRange φ) :
    DenseRange (map (r := r) φ) := by
  intro f
  refine denseRange_ofMvPolynomial.induction_on f isClosed_closure ?_
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [ofMvPolynomial_C]
    refine h.induction_on a (isClosed_closure.preimage C.continuous) fun b => ?_
    exact subset_closure ⟨C b, map_C ..⟩
  | add p q hp hq =>
    rw [map_add]
    exact (map φ).toRingHom.range.topologicalClosure.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, ofMvPolynomial_X]
    exact (map φ).toRingHom.range.topologicalClosure.mul_mem hp
      (subset_closure ⟨X i, map_X ..⟩)

public def mapEquiv (φ : IsometricRingEquiv R S) : IsometricRingEquiv (MvTate R r) (MvTate S r) :=
  .ofHomInv (map φ.hom) (map φ.symm.hom)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp] theorem mapEquiv_apply (φ : IsometricRingEquiv R S) (f : MvTate R r) :
    mapEquiv φ f = map φ.hom f := rfl

@[simp] theorem mapEquiv_symm (φ : IsometricRingEquiv R S) :
    (mapEquiv (r := r) φ).symm = mapEquiv φ.symm := rfl

theorem weight_const (r : Radius) (d : σ →₀ ℕ) :
    weight (fun _ => r) d = (r : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

variable [Finite σ]

theorem exists_radius_lt_one {x : σ → ℝ} (h : ∀ i, x i < 1) :
    ∃ t : Radius, t < 1 ∧ ∀ i, x i ≤ t := by
  let s := insert (0:ℝ) (Set.range x)
  obtain ⟨a, ha, hm⟩ := Set.exists_max_image s id ((Set.finite_range _).insert 0)
    ⟨0, Set.mem_insert _ _⟩
  have : a < 1 := by
    rcases ha with rfl | ⟨i, rfl⟩
    · exact one_pos
    · exact h i
  obtain ⟨b, hb, hb'⟩ := exists_between this
  exact ⟨⟨b, lt_of_le_of_lt (hm _ (Set.mem_insert _ _)) hb⟩,
    hb', fun i => (hm _ (Or.inr ⟨i, rfl⟩)).trans hb.le⟩

private theorem tendsto_degree :
    Tendsto (Finsupp.degree : (σ →₀ ℕ) → ℕ) cofinite atTop :=
  tendsto_atTop.2 fun n =>
    (Finsupp.finite_of_degree_le n).subset (fun d h => show d.degree ≤ n from le_of_not_ge h)

theorem tendsto_weight (hr : ∀ i, r i < 1) :
    Tendsto (weight r) cofinite (𝓝 0) := by
  obtain ⟨t, ht, h⟩ := exists_radius_lt_one (x := fun i => r i) hr
  refine squeeze_zero (fun d => (weight_pos _ d).le)
    (fun d => weight_mono d (show r ≤ (fun _ => t) from h)) ?_
  simp only [weight_const]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one t.2.le ht).comp tendsto_degree

end OAI.Analysis.Nonarchimedean.MvTate
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvBoundedSeries.Restriction ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]

open Filter
open scoped Topology

public def ofTate : ContractiveHom (MvTate R (1 : σ → Radius)) (MvBoundedSeries σ R) :=
  mkHom MvTate.toSeriesHom fun f d => by
    change ‖MvTate.coeff d f‖ ≤ _
    simpa only [MvTate.weight_one, mul_one] using f.norm_coeff_le d

@[simp] theorem coeff_ofTate (f : MvTate R (1 : σ → Radius)) (d) :
    coeff d (ofTate f) = MvTate.coeff d f := rfl

@[simp] theorem toSeries_ofTate (f : MvTate R (1 : σ → Radius)) :
    (ofTate f).toSeries = f.toSeries := rfl

@[simp] theorem constantCoeff_ofTate (f : MvTate R (1 : σ → Radius)) :
    constantCoeff (ofTate f) = MvTate.constantCoeff f := rfl

@[simp] theorem ofTate_C (a : R) : ofTate (σ := σ) (MvTate.C a) = C a := rfl

@[simp] theorem ofTate_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    ofTate (σ := σ) (R := R) (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem ofTate_monomial (d) (a : R) :
    ofTate (σ := σ) (MvTate.monomial d a) = monomial d a := rfl

@[simp] theorem ofTate_X (i : σ) : ofTate (R := R) (MvTate.X i) = X i := rfl

@[simp] theorem norm_ofTate (f : MvTate R (1 : σ → Radius)) : ‖ofTate f‖ = ‖f‖ := by
  simp [norm_eq, MvTate.norm_eq]

theorem isometry_ofTate : Isometry (ofTate (σ := σ) (R := R)) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_ofTate

theorem map_ofTate (φ : ContractiveHom R S) (f : MvTate R (1 : σ → Radius)) :
    map φ (ofTate f) = ofTate (MvTate.map φ f) := rfl

variable [Finite σ] {r s : σ → Radius}

variable (hr : ∀ i, r i < 1)

public def restrict : ContractiveHom (MvBoundedSeries σ R) (MvTate R r) :=
  MvTate.mkHom toSeriesHom
    (fun f d => by
      have : MvTate.weight r d ≤ 1 :=
        (MvTate.weight_mono d (show r ≤ 1 from fun i => (hr i).le)).trans_eq
          (MvTate.weight_one d)
      exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (norm_coeff_le f d))
    fun f => squeeze_zero
      (fun d => mul_nonneg (norm_nonneg _) (MvTate.weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_right (norm_coeff_le f d) (MvTate.weight_pos _ d).le)
      (by simpa using (MvTate.tendsto_weight hr).const_mul ‖f‖)

@[simp] theorem coeff_restrict (f : MvBoundedSeries σ R) (d) :
    MvTate.coeff d (restrict hr f) = coeff d f := rfl

@[simp] theorem toSeries_restrict (f : MvBoundedSeries σ R) :
    (restrict hr f).toSeries = f.toSeries := rfl

@[simp] theorem constantCoeff_restrict (f : MvBoundedSeries σ R) :
    MvTate.constantCoeff (restrict hr f) = constantCoeff f := rfl

theorem restrict_injective :
    Function.Injective (restrict (R := R) hr) :=
  fun _ _ h => toSeries_injective (congrArg MvTate.toSeries h)

@[simp] theorem restrict_C (a : R) : restrict hr (C a) = MvTate.C a := rfl

@[simp] theorem restrict_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    restrict (R := R) hr (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem restrict_monomial (d) (a : R) :
    restrict hr (monomial d a) = MvTate.monomial d a := rfl

@[simp] theorem restrict_X (i : σ) : restrict (R := R) hr (X i) = MvTate.X i := rfl

@[simp] theorem restrict_ofTate (f : MvTate R 1) :
    restrict hr (ofTate f) = MvTate.restrict (fun i => (hr i).le) f := rfl

theorem restrict_map (φ : ContractiveHom R S) (f : MvBoundedSeries σ R) :
    restrict hr (map φ f) = MvTate.map φ (restrict hr f) := rfl

@[simp] theorem restrict_restrict (hs : s ≤ r) (f : MvBoundedSeries σ R) :
    MvTate.restrict hs (restrict hr f) = restrict (fun i => (hs i).trans_lt (hr i)) f := rfl

theorem tendsto_norm_restrict {ι : Type*} {l : Filter ι}
    (t : ι → Radius) (ht : ∀ i, t i < 1) (h : Tendsto (fun i => (t i : ℝ)) l (𝓝 1))
    (f : MvBoundedSeries σ R) :
    Tendsto (fun i => ‖restrict (r := fun _ => t i) (fun _ => ht i) f‖) l (𝓝 ‖f‖) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨d, hd⟩ : ∃ d, b < ‖coeff d f‖ := by
      by_contra! h
      exact hb.not_ge (norm_le_iff.mpr h)
    have m : Tendsto (fun i => ‖coeff d f‖ * MvTate.weight (fun _ => t i) d) l
        (𝓝 ‖coeff d f‖) := by
      simpa [MvTate.weight_const] using (h.pow d.degree).const_mul ‖coeff d f‖
    filter_upwards [m.eventually (lt_mem_nhds hd)] with i hi using
      lt_of_lt_of_le hi (MvTate.norm_coeff_le (restrict (r := fun _ => t i) (fun _ => ht i) f) d)
  · exact fun _ hb => Eventually.of_forall fun i => ((restrict _).norm_le f).trans_lt hb

theorem norm_le_restrict_iff {f : MvBoundedSeries σ R} {b : ℝ} :
    ‖f‖ ≤ b ↔ ∀ (t : Radius) (ht : t < 1),
      ‖restrict (r := fun _ => t) (fun _ => ht) f‖ ≤ b := by
  refine ⟨fun h t ht => ((restrict _).norm_le f).trans h, fun h => ?_⟩
  obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 from one_pos)
  exact le_of_tendsto
    (tendsto_norm_restrict (fun i => ⟨u i, (hu i).1⟩) (fun i => (hu i).2) hu' f)
    (Eventually.of_forall fun _ => h _ _)

public instance [NormMulClass R] : NormMulClass (MvBoundedSeries σ R) where
  norm_mul f g := by
    obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 from one_pos)
    have h := tendsto_norm_restrict (R := R) (σ := σ)
      (fun i => ⟨u i, (hu i).1⟩) (fun i => (hu i).2) hu'
    apply tendsto_nhds_unique (h (f * g))
    simp only [map_mul, norm_mul]
    exact (h f).mul (h g)

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.ContractiveHom.Completion ===
section

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean.ContractiveHom
open UniformSpace

public instance {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] :
    IsUltrametricDist (Completion X) where
  dist_triangle_max x y z := by
    induction x, y, z using Completion.induction_on₃ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x y z => simpa only [Completion.dist_eq] using IsUltrametricDist.dist_triangle_max x y z

public instance {R : Type*} [SeminormedRing R] [NormOneClass R] :
    NormOneClass (Completion R) where
  norm_one := by rw [← Completion.coe_one, Completion.norm_coe, norm_one]

public instance {R : Type*} [SeminormedRing R] [NormOneLeOne R] :
    NormOneLeOne (Completion R) where
  norm_one_le := by rw [← Completion.coe_one, Completion.norm_coe]; exact norm_one_le

variable {R S T : Type*} [SeminormedRing R] [SeminormedRing S] [NormedRing T]

theorem ext_of_denseRange (i : ContractiveHom R S) (hi : DenseRange i)
    {f g : ContractiveHom S T} (h : ∀ x, f (i x) = g (i x)) : f = g :=
  DFunLike.coe_injective (hi.equalizer f.continuous g.continuous (funext h))

public def toCompletion (R : Type*) [SeminormedRing R] : ContractiveHom R (Completion R) :=
  ⟨Completion.coeRingHom, fun x => (Completion.norm_coe x).le⟩

@[simp] theorem toCompletion_apply (x : R) : toCompletion R x = x := rfl

theorem isometry_toCompletion : Isometry (toCompletion R) :=
  Isometry.of_dist_eq Completion.dist_eq

theorem denseRange_toCompletion : DenseRange (toCompletion R) :=
  Completion.denseRange_coe

theorem completion_ext {f g : ContractiveHom (Completion R) T} (h : ∀ x : R, f x = g x) : f = g :=
  ext_of_denseRange (toCompletion R) denseRange_toCompletion h

variable [CompleteSpace T]

public def extension (f : ContractiveHom R T) : ContractiveHom (Completion R) T := by
  let g := Completion.extensionHom f.toRingHom f.continuous
  have hg : LipschitzWith 1 g := f.lipschitz.completion_extension
  exact ⟨g, fun x => by simpa using hg.dist_le_mul x 0⟩

@[simp] theorem extension_coe (f : ContractiveHom R T) (x : R) : f.extension x = f x :=
  Completion.extension_coe f.lipschitz.uniformContinuous x

theorem isometry_extension {f : ContractiveHom R T} (hf : Isometry f) : Isometry f.extension :=
  hf.completion_extension

public def completion (f : ContractiveHom R S) : ContractiveHom (Completion R) (Completion S) :=
  ((toCompletion S).comp f).extension

@[simp] theorem completion_coe (f : ContractiveHom R S) (x : R) : f.completion x = f x :=
  extension_coe ((toCompletion S).comp f) x

theorem isometry_completion {f : ContractiveHom R S} (hf : Isometry f) : Isometry f.completion :=
  isometry_extension (f := (toCompletion S).comp f) (isometry_toCompletion.comp hf)

theorem denseRange_completion {f : ContractiveHom R S} (hf : DenseRange f) : DenseRange f.completion := by
  apply DenseRange.of_comp (g := toCompletion R)
  have h : f.completion ∘ toCompletion R = toCompletion S ∘ f :=
    funext f.completion_coe
  rw [h]
  exact denseRange_toCompletion.comp hf (toCompletion S).continuous

public def completionEquiv (i : ContractiveHom R S) (hi : Isometry i) (hd : DenseRange i) :
    IsometricRingEquiv (Completion R) (Completion S) := by
  have hm := isometry_completion hi
  have hs : Function.Surjective i.completion := by
    intro y
    have h := denseRange_completion hd y
    rw [hm.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact h
  exact .ofBijective i.completion ⟨hm.injective, hs⟩ hm

@[simp] theorem coe_completionEquiv (i : ContractiveHom R S) (hi hd) :
    ⇑(i.completionEquiv hi hd) = i.completion := rfl

public def extendOfDense (f : ContractiveHom R T) (i : ContractiveHom R S) (hi : Isometry i) (hd : DenseRange i) : ContractiveHom S T :=
  f.extension.comp (((i.completionEquiv hi hd).symm.hom).comp (toCompletion S))

@[simp] theorem extendOfDense_apply (f : ContractiveHom R T) (i : ContractiveHom R S) (hi hd) (x : R) :
    f.extendOfDense i hi hd (i x) = f x := by
  have h : (i.completionEquiv hi hd).symm (i x) = x :=
    congrArg (i.completionEquiv hi hd).symm (i.completion_coe x).symm |>.trans
      ((i.completionEquiv hi hd).symm_apply_apply (x : Completion R))
  exact (congrArg f.extension h).trans (f.extension_coe x)

end OAI.Analysis.Nonarchimedean.ContractiveHom
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvTate.Evaluation ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvTate

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S]
  [NormedCommRing T]

variable {r : σ → Radius}

theorem coeff_mul_monomial (d e : σ →₀ ℕ) (f : MvTate R r) (a : R) :
    coeff d (f * monomial e a) = if e ≤ d then coeff (d - e) f * a else 0 := by
  rw [coeff_def, toSeries_mul, toSeries_monomial, MvPowerSeries.coeff_mul_monomial, coeff_def]

theorem norm_mul_monomial_one (e : σ →₀ ℕ) (f : MvTate R r) :
    ‖f * monomial e 1‖ = ‖f‖ * weight r e := by
  classical
  apply le_antisymm
  · rw [norm_le_iff]
    intro d
    rw [coeff_mul_monomial]
    split
    next h =>
      obtain ⟨d, rfl⟩ := exists_add_of_le h
      rw [add_comm, add_tsub_cancel_right, mul_one, weight_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_coeff_le ..) (weight_pos ..).le
    next =>
      rw [norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (weight_pos ..).le
  · obtain ⟨d, hd⟩ := f.exists_norm_coeff_mul_weight_eq
    have h := norm_coeff_le (f * monomial e 1) (d + e)
    rw [coeff_mul_monomial, if_pos le_add_self, add_tsub_cancel_right,
      mul_one, weight_add, ← mul_assoc, hd] at h
    exact h

@[simp] theorem norm_mul_X (i : σ) (f : MvTate R r) :
    ‖f * X i‖ = ‖f‖ * (r i : ℝ) := by simp [X, norm_mul_monomial_one]

theorem norm_monomial_add (d : σ →₀ ℕ) (a : R) (f : MvTate R r) (h : coeff d f = 0) :
    ‖monomial d a + f‖ = max ‖(monomial d a : MvTate R r)‖ ‖f‖ := by
  classical
  apply le_antisymm (isNonarchimedean_norm _ _)
  have hm : ‖(monomial d a : MvTate R r)‖ ≤ ‖monomial d a + f‖ := by
    rw [norm_monomial]
    have h' := norm_coeff_le (monomial d a + f) d
    rw [map_add, h, add_zero, coeff_monomial, if_pos rfl] at h'
    exact h'
  refine max_le hm ?_
  have h' := isNonarchimedean_norm (-monomial d a) (monomial d a + f)
  rw [neg_add_cancel_left, norm_neg, max_eq_right hm] at h'
  exact h'

theorem induction_polynomial (r : σ → Radius)
    {motive : MvPolynomial σ R → Prop} (p : MvPolynomial σ R)
    (C : ∀ a, motive (MvPolynomial.C a))
    (add : ∀ p q,
      ‖ofMvPolynomial r (p + q)‖ = max ‖ofMvPolynomial r p‖ ‖ofMvPolynomial r q‖ →
      motive p → motive q → motive (p + q))
    (mul_X : ∀ p i, motive p → motive (p * MvPolynomial.X i)) :
    motive p := by
  induction p using MvPolynomial.induction_on'' with
  | C a => exact C a
  | monomial_add d a p hd _ hp hm =>
    refine add _ _ ?_ hm hp
    rw [map_add, ofMvPolynomial_monomial]
    apply norm_monomial_add
    rw [coeff_ofMvPolynomial]
    exact not_not.mp (mt MvPolynomial.mem_support_iff.mpr hd)
  | mul_X p i hp => exact mul_X p i hp

theorem induction_on {motive : MvTate R r → Prop} (f : MvTate R r)
    (closed : IsClosed {f | motive f})
    (C : ∀ a, motive (C a))
    (add : ∀ f g, ‖f + g‖ = max ‖f‖ ‖g‖ → motive f → motive g → motive (f + g))
    (mul_X : ∀ f i, motive f → motive (f * X i)) : motive f := by
  refine denseRange_ofMvPolynomial.induction_on f closed fun p => ?_
  induction p using induction_polynomial (R := R) r with
  | C a => rw [ofMvPolynomial_C]; exact C a
  | add p q h hp hq => rw [map_add] at h ⊢; exact add _ _ h hp hq
  | mul_X p i hp => rw [map_mul, ofMvPolynomial_X]; exact mul_X _ _ hp

theorem hom_ext {D : Type*} [NormedRing D] {f g : ContractiveHom (MvTate R r) D}
    (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  apply ContractiveHom.ext
  intro t
  induction t using induction_on with
  | closed => exact isClosed_eq f.continuous g.continuous
  | C a => exact hC a
  | add _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul_X _ _ hx => rw [map_mul, map_mul, hx, hX]

variable [IsUltrametricDist S] (φ : ContractiveHom R S) (x : σ → S) (hx : ∀ i, ‖x i‖ ≤ (r i : ℝ))

include hx in
theorem norm_eval₂Hom_le (p : MvPolynomial σ R) :
    ‖MvPolynomial.eval₂Hom φ.toRingHom x p‖ ≤ ‖ofMvPolynomial r p‖ := by
  induction p using induction_polynomial (R := R) r with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, ofMvPolynomial_C, norm_C]
    exact φ.norm_le a
  | add p q h hp hq =>
    rw [map_add, h]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max hp hq)
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, ofMvPolynomial_X, norm_mul_X]
    exact (norm_mul_le ..).trans (mul_le_mul hp (hx i) (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace S]

include hx in
theorem exists_eval₂ :
    ∃ f : ContractiveHom (MvTate R r) S,
      ∀ p, f (ofMvPolynomial r p) = MvPolynomial.eval₂Hom φ.toRingHom x p := by
  let : SeminormedRing (MvPolynomial σ R) :=
    .induced _ _ (ofMvPolynomial r)
  let i : ContractiveHom (MvPolynomial σ R) (MvTate R r) :=
    ⟨(ofMvPolynomial r).toRingHom, fun _ => le_rfl⟩
  let f : ContractiveHom (MvPolynomial σ R) S :=
    ⟨MvPolynomial.eval₂Hom φ.toRingHom x, norm_eval₂Hom_le φ x hx⟩
  have hi : Isometry i := fun _ _ => rfl
  exact ⟨_, f.extendOfDense_apply i hi denseRange_ofMvPolynomial⟩

public def eval₂ : ContractiveHom (MvTate R r) S :=
  (exists_eval₂ φ x hx).choose

@[simp] theorem eval₂_ofMvPolynomial (p : MvPolynomial σ R) :
    eval₂ φ x hx (ofMvPolynomial r p) = MvPolynomial.eval₂Hom φ.toRingHom x p :=
  (exists_eval₂ φ x hx).choose_spec p

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a := by
  rw [← ofMvPolynomial_C, eval₂_ofMvPolynomial, MvPolynomial.eval₂Hom_C]
  rfl

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C φ x hx _

@[simp] theorem eval₂_X (i : σ) : eval₂ φ x hx (X i) = x i := by
  rw [← ofMvPolynomial_X, eval₂_ofMvPolynomial, MvPolynomial.eval₂Hom_X']

theorem eval₂_monomial (d) (a : R) :
    eval₂ φ x hx (monomial d a) = φ a * ∏ i ∈ d.support, x i ^ d i := by
  simp [monomial_eq]

theorem hasSum_eval₂ (f : MvTate R r) :
    HasSum (fun d => φ (coeff d f) * ∏ i ∈ d.support, x i ^ d i) (eval₂ φ x hx f) := by
  simpa only [Function.comp_def, eval₂_monomial] using f.hasSum.map (eval₂ φ x hx) (map_continuous _)

theorem comp_eval₂ [IsUltrametricDist T] [CompleteSpace T] (ψ : ContractiveHom S T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (fun i => ψ (x i)) (fun i => (ψ.norm_le _).trans (hx i)) := by
  apply hom_ext <;> simp

theorem eval₂_comp_restrict {s} (hrs : r ≤ s) :
    (eval₂ φ x hx).comp (restrict hrs) =
      eval₂ φ x (fun i => (hx i).trans (hrs i)) := by
  apply hom_ext <;> simp

theorem eval₂_comp_map [IsUltrametricDist T] (ψ : ContractiveHom T R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_zero (h) :
    eval₂ (r := r) φ (fun _ => 0) h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_C_X [CompleteSpace R] (h) :
    eval₂ (C : ContractiveHom R (MvTate R r)) X h = ContractiveHom.id (MvTate R r) := by
  apply hom_ext <;> simp

end OAI.Analysis.Nonarchimedean.MvTate
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvBoundedSeries.Evaluation ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem coeff_mul_X (d) (f : MvBoundedSeries σ R) (i : σ) :
    coeff d (f * X i) =
      if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) f else 0 := by
  rw [coeff_def, toSeries_mul, X, toSeries_monomial, MvPowerSeries.coeff_mul_monomial]
  simp [coeff_def]

theorem decompose [Fintype σ] (f : MvBoundedSeries σ R) :
    ∃ g : σ → MvBoundedSeries σ R, (∀ i, ‖g i‖ ≤ ‖f‖) ∧
      f = C (constantCoeff f) + ∑ i, g i * X i := by
  classical
  have h (d : σ →₀ ℕ) :
      ∃ j : Option σ, d ≠ 0 → ∃ i, j = some i ∧ Finsupp.single i 1 ≤ d := by
    by_cases hd : d = 0
    · exact ⟨none, fun h => (h hd).elim⟩
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      exact ⟨some i, fun _ => ⟨i, rfl,
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩⟩
  choose j hj using h
  let a i d := if j (d + Finsupp.single i 1) = some i then coeff (d + Finsupp.single i 1) f else 0
  have ha i d : ‖a i d‖ ≤ ‖f‖ := by
    unfold a; split
    · exact norm_coeff_le ..
    · simp
  refine ⟨fun i => ofCoeff _ ⟨_, ha i⟩, fun i => norm_le_iff.mpr (ha i), ?_⟩
  refine MvBoundedSeries.ext fun d => ?_
  rw [map_add, coeff_C, map_sum]
  split
  · subst d; simp [coeff_zero_eq]
  next hd =>
    obtain ⟨i, hi, hle⟩ := hj d hd
    rw [zero_add, Finset.sum_eq_single i, coeff_mul_X, if_pos hle, coeff_ofCoeff]
    · simp [a, tsub_add_cancel_of_le hle, hi]
    · intro k _ hk
      rw [coeff_mul_X]
      split
      next hk' =>
        rw [coeff_ofCoeff]
        simp [a, tsub_add_cancel_of_le hk', hi, Ne.symm hk]
      rfl
    · simp

variable [Finite σ]

open IsUltrametricDist

private theorem norm_step (f g : ContractiveHom (MvBoundedSeries σ R) S)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hC : ∀ a, ‖f (C a) - g (C a)‖ ≤ c * ‖a‖)
    (hX : ∀ i, ‖f (X i) - g (X i)‖ ≤ c)
    (t : Radius) (ht : ∀ i, ‖f (X i)‖ ≤ t)
    (h : ∀ s, ‖f s - g s‖ ≤ b * ‖s‖)
    (s : MvBoundedSeries σ R) :
    ‖f s - g s‖ ≤ max c (b * t) * ‖s‖ := by
  let := Fintype.ofFinite σ
  obtain ⟨a, ha, hs⟩ := s.decompose
  conv_lhs => rw [hs]
  rw [map_add, map_add, map_sum, map_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (hC _).trans (mul_le_mul (le_max_left ..) (constantCoeff.norm_le _)
      (norm_nonneg _) (le_max_of_le_left hc))
  · apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (le_max_of_le_left hc) (norm_nonneg _))
    intro i _
    rw [map_mul, map_mul, ← sub_add_sub_cancel (f (a i) * _) (g (a i) * f (X i)) _,
      ← sub_mul, ← mul_sub]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))

    · calc
        _ ≤ (b * ‖s‖) * t := mul_le_mul
          ((h _).trans (mul_le_mul_of_nonneg_left (ha _) hb)) (ht _)
          (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
        _ ≤ _ := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul ((hX i).trans (le_max_left ..)) ((g.norm_le _).trans (ha _))
        (norm_nonneg _) (le_max_of_le_left hc)

theorem norm_sub_le_of_lt (f g : ContractiveHom (MvBoundedSeries σ R) S)
    (hf : ∀ i, ‖f (X i)‖ < 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ a, ‖f (C a) - g (C a)‖ ≤ c * ‖a‖)
    (hX : ∀ i, ‖f (X i) - g (X i)‖ ≤ c)
    (s : MvBoundedSeries σ R) :
    ‖f s - g s‖ ≤ c * ‖s‖ := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hf
  have h (n : ℕ) (a) : ‖f a - g a‖ ≤ max c ((t : ℝ)^n) * ‖a‖ := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, sub_eq_add_neg]
      exact ((norm_add_le_max ..).trans (max_le (f.norm_le _) ((norm_neg _).trans_le (g.norm_le _)))).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_right ..))
    | succ n ih =>
      apply (norm_step f g hc (le_max_of_le_left hc) hC hX t ht' ih a).trans
      rw [pow_succ, max_mul_of_nonneg _ _ t.2.le, ← max_assoc,
        max_eq_left (mul_le_of_le_one_right hc ht.le)]
  have m := ((tendsto_const_nhds (x := c)).max
    (tendsto_pow_atTop_nhds_zero_of_lt_one t.2.le ht)).mul_const ‖s‖
  rw [max_eq_left hc] at m
  exact ge_of_tendsto m (Filter.Eventually.of_forall fun n => h n s)

theorem hom_ext {f g : ContractiveHom (MvBoundedSeries σ R) S}
    (hf : ∀ i, ‖f (X i)‖ < 1)
    (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  apply ContractiveHom.ext
  intro s
  have h := norm_sub_le_of_lt f g hf le_rfl (by simp [hC]) (by simp [hX]) s
  simpa [sub_eq_zero] using h

variable [CompleteSpace S] (φ : ContractiveHom R S) (x : σ → S) (hx : ∀ i, ‖x i‖ < 1)

include hx in
theorem exists_eval₂ :
    ∃ f : ContractiveHom (MvBoundedSeries σ R) S, (∀ a, f (C a) = φ a) ∧ (∀ i, f (X i) = x i) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hx
  refine ⟨(MvTate.eval₂ (r := fun _ => t) φ x ht').comp (restrict (fun _ => ht)), ?_⟩
  simp

public def eval₂ : ContractiveHom (MvBoundedSeries σ R) S := (exists_eval₂ φ x hx).choose

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  (exists_eval₂ φ x hx).choose_spec.1 a

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C ..

@[simp] theorem eval₂_X (i : σ) : eval₂ φ x hx (X i) = x i :=
  (exists_eval₂ φ x hx).choose_spec.2 i

theorem eval₂_comp_restrict {r : σ → Radius} (hr : ∀ i, r i < 1)
    (h : ∀ i, ‖x i‖ ≤ (r i : ℝ)) :
    (MvTate.eval₂ φ x h).comp (restrict hr) = eval₂ φ x (fun i => (h i).trans_lt (hr i)) := by
  apply hom_ext
  · intro i; simp; exact (h i).trans_lt (hr i)
  · simp
  · simp

theorem eval₂_comp_ofTate :
    (eval₂ φ x hx).comp ofTate = MvTate.eval₂ φ x (fun i => (hx i).le) := by
  apply MvTate.hom_ext <;> simp

@[simp] theorem eval₂_ofTate (f : MvTate R 1) :
    eval₂ φ x hx (ofTate f) = MvTate.eval₂ φ x (fun i => (hx i).le) f :=
  DFunLike.congr_fun (eval₂_comp_ofTate φ x hx) f

theorem eval₂_monomial (d) (a : R) :
    eval₂ φ x hx (monomial d a) = φ a * ∏ i ∈ d.support, x i ^ d i := by
  rw [← ofTate_monomial, eval₂_ofTate, MvTate.eval₂_monomial]

theorem hasSum_eval₂ (f : MvBoundedSeries σ R) :
    HasSum (fun d => φ (coeff d f) * ∏ i ∈ d.support, x i ^ d i) (eval₂ φ x hx f) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one hx
  rw [← eval₂_comp_restrict φ x (r := fun _ => t) (fun _ => ht) ht', ContractiveHom.comp_apply]
  simpa only [coeff_restrict] using
    MvTate.hasSum_eval₂ (r := fun _ => t) φ x ht' (restrict (fun _ => ht) f)

theorem comp_eval₂ [CompleteSpace T] (ψ : ContractiveHom S T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (fun i => ψ (x i)) (fun i => (ψ.norm_le _).trans_lt (hx i)) := by
  apply hom_ext
  · intro i; simp; exact (ψ.norm_le _).trans_lt (hx i)
  · simp
  · simp

theorem eval₂_comp_map (ψ : ContractiveHom T R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp [hx]

@[simp] theorem eval₂_zero (h) :
    eval₂ (σ := σ) φ (fun _ => 0) h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.Tate.Basic ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

public abbrev Tate (R : Type*) [NormedCommRing R] [IsUltrametricDist R] (r : Radius) :=
  MvTate R (fun _ : Unit => r)

namespace Tate

section

open Filter
open scoped Topology

private abbrev exponentEquiv : ℕ ≃ (Unit →₀ ℕ) := (Finsupp.uniqueEquiv ()).symm

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {r : Radius}

public def toPowerSeries : Tate R r →+* PowerSeries R := MvTate.toSeriesHom

theorem toPowerSeries_injective :
    Function.Injective (toPowerSeries : Tate R r →+* PowerSeries R) :=
  MvTate.toSeries_injective

public def coeff (n : ℕ) : Tate R r →L[R] R :=
  MvTate.coeff (Finsupp.single () n)

theorem coeff_def (n : ℕ) :
    (coeff n : Tate R r →L[R] R) = MvTate.coeff (Finsupp.single () n) := rfl

@[simp] theorem coeff_toPowerSeries (f : Tate R r) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = coeff n f := rfl

theorem ext {f g : Tate R r} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  toPowerSeries_injective (PowerSeries.ext h)

omit [IsUltrametricDist R] in
theorem isRestricted_iff (f : PowerSeries R) :
    MvPowerSeries.IsRestricted (fun _ : Unit => (r : ℝ)) f ↔
      Tendsto (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
  let g d := ‖MvPowerSeries.coeff d f‖ * MvTate.weight (fun _ => r) d
  have hg : g ∘ exponentEquiv =
      (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) := by
    funext n
    simp only [Function.comp_apply, g, exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single]
    rfl
  rw [← hg, ← Nat.cofinite_eq_atTop]
  change Tendsto g _ _ ↔ _
  constructor
  · exact fun h => h.comp exponentEquiv.injective.tendsto_cofinite
  · intro h; simpa [Function.comp_assoc] using h.comp exponentEquiv.symm.injective.tendsto_cofinite

public def ofPowerSeries (f : PowerSeries R)
    (hf : Tendsto (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) atTop (𝓝 0)) :
    Tate R r :=
  ⟨f, (isRestricted_iff f).mpr hf⟩

@[simp] theorem toPowerSeries_ofPowerSeries (f : PowerSeries R) (hf) :
    toPowerSeries (ofPowerSeries (r := r) f hf) = f := rfl

@[simp] theorem coeff_ofPowerSeries (f : PowerSeries R) (hf) (n : ℕ) :
    coeff n (ofPowerSeries (r := r) f hf) = PowerSeries.coeff n f := rfl

theorem tendsto_norm_coeff_mul_weight (f : Tate R r) :
    Tendsto (fun n => ‖coeff n f‖ * (r : ℝ)^n) atTop (𝓝 0) :=
  (isRestricted_iff (toPowerSeries f)).mp f.isRestricted

theorem norm_coeff_le (f : Tate R r) (n : ℕ) :
    ‖coeff n f‖ * (r : ℝ)^n ≤ ‖f‖ := by
  simpa only [coeff_def, MvTate.weight_single]
    using MvTate.norm_coeff_le f (Finsupp.single () n)

theorem norm_le_iff {f : Tate R r} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ n, ‖coeff n f‖ * (r : ℝ)^n ≤ c := by
  rw [MvTate.norm_le_iff, ← exponentEquiv.forall_congr_right]
  simp only [exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single, coeff_def]

theorem norm_lt_iff {f : Tate R r} {c : ℝ} :
    ‖f‖ < c ↔ ∀ n, ‖coeff n f‖ * (r : ℝ)^n < c := by
  rw [MvTate.norm_lt_iff, ← exponentEquiv.forall_congr_right]
  simp only [exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single, coeff_def]

theorem coeff_mul (n : ℕ) (f g : Tate R r) :
    coeff n (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 f * coeff p.2 g :=
  PowerSeries.coeff_mul n _ _

@[simp] theorem coeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (n : ℕ) (a : A) (f : Tate R r) :
    coeff n (a • f) = a • coeff n f := rfl

theorem coeff_lt_of_isUnit [NormMulClass R] [Nontrivial R] {f : Tate R r} (hf : IsUnit f)
    {n : ℕ} (hn : n ≠ 0) :
    ‖coeff n f‖ * (r : ℝ)^n < ‖f‖ := by
  have : Finsupp.single () n ≠ 0 := by simp [hn]
  simpa only [coeff_def, MvTate.weight_single] using MvTate.coeff_lt_of_isUnit hf this

public def monomial (n : ℕ) : R →ₗ[R] Tate R r :=
  MvTate.monomial (Finsupp.single () n)

@[simp] theorem toPowerSeries_monomial (n : ℕ) (a : R) :
    toPowerSeries (monomial n a : Tate R r) = PowerSeries.monomial n a := rfl

theorem coeff_monomial (m n : ℕ) (a : R) :
    coeff m (monomial n a : Tate R r) = if m = n then a else 0 :=
  PowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (n : ℕ) (a : R) :
    ‖(monomial n a : Tate R r)‖ = ‖a‖ * (r : ℝ)^n := by simp [monomial]

theorem hasSum (f : Tate R r) : HasSum (fun n => monomial n (coeff n f)) f :=
  (exponentEquiv.hasSum_iff (f := fun d => MvTate.monomial d (MvTate.coeff d f))).mpr (MvTate.hasSum f)

public def X : Tate R r := MvTate.X ()

@[simp] theorem toPowerSeries_X :
    toPowerSeries (X : Tate R r) = PowerSeries.X := rfl

theorem coeff_X (n : ℕ) :
    coeff n (X : Tate R r) = if n = 1 then 1 else 0 :=
  PowerSeries.coeff_X n

theorem norm_X_eq : ‖(X : Tate R r)‖ = ‖(1 : R)‖ * (r : ℝ) := MvTate.norm_X_eq ()

@[simp] theorem norm_X [NormOneClass R] : ‖(X : Tate R r)‖ = (r : ℝ) := MvTate.norm_X ()

public def ofPolynomial (r : Radius) :
    Polynomial R →ₐ[R] Tate R r where
  toFun p := ofPowerSeries p (by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop p.natDegree] with n hn
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hn])
  map_add' p q := toPowerSeries_injective (Polynomial.coe_add p q)
  map_zero' := toPowerSeries_injective Polynomial.coe_zero
  map_mul' p q := toPowerSeries_injective (Polynomial.coe_mul p q)
  map_one' := toPowerSeries_injective Polynomial.coe_one
  commutes' a := toPowerSeries_injective (Polynomial.coe_C a)

@[simp] theorem toPowerSeries_ofPolynomial (p : Polynomial R) :
    toPowerSeries (ofPolynomial r p) = p := rfl

@[simp] theorem coeff_ofPolynomial (p : Polynomial R) (n : ℕ) :
    coeff n (ofPolynomial r p) = p.coeff n :=
  Polynomial.coeff_coe ..

theorem ofPolynomial_injective :
    Function.Injective (ofPolynomial (R := R) r) :=
  fun _ _ h => Polynomial.coe_injective R (congrArg toPowerSeries h)

@[simp] theorem ofPolynomial_X :
    ofPolynomial r (Polynomial.X : Polynomial R) = X :=
  toPowerSeries_injective Polynomial.coe_X

theorem ofPolynomial_C_eq_constantHom (a : R) :
    ofPolynomial r (Polynomial.C a) = MvTate.constantHom a :=
  toPowerSeries_injective (Polynomial.coe_C a)

@[simp] theorem ofPolynomial_monomial (n : ℕ) (a : R) :
    ofPolynomial r (Polynomial.monomial n a) = monomial n a :=
  toPowerSeries_injective (Polynomial.coe_monomial n a)

theorem denseRange_ofPolynomial : DenseRange (ofPolynomial (R := R) r) := by
  intro f
  refine mem_closure_of_tendsto (hasSum f) (Eventually.of_forall fun s => ?_)
  exact ⟨∑ n ∈ s, Polynomial.monomial n (coeff n f), by simp⟩

public def lift {A : Type*} [CommRing A] (a : A →+* PowerSeries R)
    (h : ∀ x, Tendsto (fun n => ‖PowerSeries.coeff n (a x)‖ * (r : ℝ)^n) atTop (𝓝 0)) :
    A →+* Tate R r where
  toFun x := ofPowerSeries (a x) (h x)
  map_zero' := toPowerSeries_injective (map_zero a)
  map_add' x y := toPowerSeries_injective (map_add a x y)
  map_one' := toPowerSeries_injective (map_one a)
  map_mul' x y := toPowerSeries_injective (map_mul a x y)

@[simp] theorem toPowerSeries_lift {A : Type*} [CommRing A] (a : A →+* PowerSeries R) (h) (x) :
    toPowerSeries (lift (r := r) a h x) = a x := rfl

theorem coeff_lt_of_field {E : Type*} [NormedField E] [NormMulClass R] [Nontrivial R]
    {s : ℝ} (hs : 0 < s) (a : E →+* PowerSeries R)
    (hb : ∀ x n, ‖PowerSeries.coeff n (a x)‖ * s ^ n ≤ ‖x‖)
    (ht : ∀ x, Tendsto (fun n => ‖PowerSeries.coeff n (a x)‖ * s ^ n) atTop (𝓝 0))
    {x} (hx : x ≠ 0) {n} (hn : n ≠ 0) :
    ‖PowerSeries.coeff n (a x)‖ * s ^ n < ‖x‖ := by
  let φ := lift (r := ⟨s, hs⟩) a ht
  exact (coeff_lt_of_isUnit ((isUnit_iff_ne_zero.mpr hx).map φ) hn).trans_le
    (norm_le_iff.mpr (hb x))

end

section

open Filter
open scoped Topology

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

variable {r s : Radius}

theorem norm_X_le [NormOneLeOne R] : ‖(X : Tate R r)‖ ≤ r := MvTate.norm_X_le ()

public abbrev C : ContractiveHom R (Tate R r) := MvTate.C

public abbrev constantCoeff : ContractiveHom (Tate R r) R := MvTate.constantCoeff

public abbrev restrict (h : s ≤ r) : ContractiveHom (Tate R r) (Tate R s) :=
  MvTate.restrict fun _ => h

public abbrev map (φ : ContractiveHom R S) : ContractiveHom (Tate R r) (Tate S r) := MvTate.map φ

@[simp] theorem toPowerSeries_C (a : R) :
    toPowerSeries (C a : Tate R r) = PowerSeries.C a := rfl

theorem coeff_C (n : ℕ) (a : R) :
    coeff n (C a : Tate R r) = if n = 0 then a else 0 := PowerSeries.coeff_C ..

theorem ofPolynomial_C (a : R) :
    ofPolynomial r (Polynomial.C a) = C a := ofPolynomial_C_eq_constantHom a

theorem monomial_eq (n : ℕ) (a : R) :
    (monomial n a : Tate R r) = C a * X ^ n := by
  rw [← ofPolynomial_monomial, ← ofPolynomial_C, ← ofPolynomial_X,
    ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

@[simp] theorem coeff_C_mul (n : ℕ) (a : R) (f : Tate R r) :
    coeff n (C a * f) = a * coeff n f := MvTate.coeff_C_mul ..

@[simp] theorem coeff_mul_C (n : ℕ) (a : R) (f : Tate R r) :
    coeff n (f * C a) = coeff n f * a := MvTate.coeff_mul_C ..

theorem coeff_zero_eq (f : Tate R r) :
    coeff 0 f = constantCoeff f := by
  rw [coeff_def, Finsupp.single_zero, MvTate.coeff_zero_eq]

@[simp] theorem constantCoeff_toPowerSeries (f : Tate R r) :
    PowerSeries.constantCoeff (toPowerSeries f) = constantCoeff f := rfl

@[simp] theorem constantCoeff_X :
    constantCoeff (X : Tate R r) = 0 := MvTate.constantCoeff_X ()

variable (h : s ≤ r)

@[simp] theorem toPowerSeries_restrict (f : Tate R r) :
    toPowerSeries (restrict h f) = toPowerSeries f := rfl

@[simp] theorem coeff_restrict (n : ℕ) (f : Tate R r) :
    coeff n (restrict h f) = coeff n f := rfl

@[simp] theorem restrict_monomial (n : ℕ) (a : R) :
    restrict h (monomial n a) = monomial n a := rfl

@[simp] theorem restrict_X : restrict (R := R) h X = X := rfl

@[simp] theorem restrict_ofPolynomial (p : Polynomial R) :
    restrict h (ofPolynomial r p) = ofPolynomial s p := rfl

variable (φ : ContractiveHom R S)

@[simp] theorem toPowerSeries_map (f : Tate R r) :
    toPowerSeries (map φ f) = PowerSeries.map φ.toRingHom (toPowerSeries f) := rfl

@[simp] theorem coeff_map (f : Tate R r) (n : ℕ) :
    coeff n (map φ f) = φ (coeff n f) := rfl

@[simp] theorem map_monomial (n : ℕ) (a : R) :
    map (r := r) φ (monomial n a) = monomial n (φ a) :=
  MvTate.map_monomial ..

@[simp] theorem map_X : map (r := r) φ X = X := MvTate.map_X φ ()

@[simp] theorem map_ofPolynomial (p : Polynomial R) :
    map φ (ofPolynomial r p) = ofPolynomial r (p.map φ.toRingHom) := by
  apply Tate.ext; simp [Polynomial.coeff_map]

end

section

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S]
  [NormedCommRing T]

variable {r : Radius}

@[simp] theorem norm_mul_X (f : Tate R r) :
    ‖f * X‖ = ‖f‖ * (r : ℝ) := MvTate.norm_mul_X () f

theorem induction_on {motive : Tate R r → Prop} (f : Tate R r)
    (closed : IsClosed {f | motive f})
    (C : ∀ a, motive (C a))
    (add : ∀ f g, ‖f + g‖ = max ‖f‖ ‖g‖ → motive f → motive g → motive (f + g))
    (mul_X : ∀ f, motive f → motive (f * X)) : motive f :=
  MvTate.induction_on f closed C add (fun f _ => mul_X f)

theorem hom_ext {D : Type*} [NormedRing D] {f g : ContractiveHom (Tate R r) D}
    (hC : ∀ a, f (C a) = g (C a))
    (hX : f X = g X) : f = g :=
  MvTate.hom_ext hC (fun _ => hX)

variable [IsUltrametricDist S] [CompleteSpace S]
  (φ : ContractiveHom R S) (x : S) (hx : ‖x‖ ≤ (r : ℝ))

public def eval₂ : ContractiveHom (Tate R r) S :=
  MvTate.eval₂ φ (fun _ => x) (fun _ => hx)

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  MvTate.eval₂_C ..

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C φ x hx _

@[simp] theorem eval₂_X : eval₂ φ x hx X = x := MvTate.eval₂_X ..

theorem eval₂_monomial (n) (a : R) :
    eval₂ φ x hx (monomial n a) = φ a * x ^ n := by simp [monomial_eq]

theorem hasSum_eval₂ (f : Tate R r) :
    HasSum (fun n => φ (coeff n f) * x ^ n) (eval₂ φ x hx f) := by
  simpa only [Function.comp_def, eval₂_monomial]
    using (Tate.hasSum f).map (eval₂ φ x hx) (map_continuous _)

@[simp] theorem eval₂_ofPolynomial (p : Polynomial R) :
    eval₂ φ x hx (ofPolynomial r p) = Polynomial.eval₂ φ.toRingHom x p := by
  have h : (eval₂ φ x hx).toRingHom.comp (ofPolynomial r).toRingHom =
      Polynomial.eval₂RingHom φ.toRingHom x := by
    ext <;> simp [ofPolynomial_C]
  exact DFunLike.congr_fun h p

theorem comp_eval₂ [IsUltrametricDist T] [CompleteSpace T] (ψ : ContractiveHom S T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (ψ x) ((ψ.norm_le _).trans hx) := by
  apply hom_ext <;> simp

theorem eval₂_comp_restrict {s} (hrs : r ≤ s) :
    (eval₂ φ x hx).comp (restrict hrs) =
      eval₂ φ x (hx.trans hrs) := by
  apply hom_ext <;> simp

theorem eval₂_comp_map [IsUltrametricDist T] (ψ : ContractiveHom T R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_zero (h) :
    eval₂ (r := r) φ 0 h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_C_X [CompleteSpace R] (h) :
    eval₂ (C : ContractiveHom R (Tate R r)) X h = ContractiveHom.id (Tate R r) := by
  apply hom_ext <;> simp

end

end Tate

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.BoundedSeries.Evaluation ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

section

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]

open Filter
open scoped Topology

public abbrev ofTate : ContractiveHom (Tate R 1) (BoundedSeries R) := MvBoundedSeries.ofTate

@[simp] theorem toPowerSeries_ofTate (f : Tate R 1) :
    toPowerSeries (ofTate f) = Tate.toPowerSeries f := rfl

@[simp] theorem coeff_ofTate (f : Tate R 1) (n) :
    coeff n (ofTate f) = Tate.coeff n f := rfl

@[simp] theorem ofTate_monomial (n) (a : R) :
    ofTate (Tate.monomial n a) = monomial n a := rfl

@[simp] theorem ofTate_X :
    ofTate (R := R) Tate.X = X := rfl

variable {t : Radius} (ht : t < 1)

public abbrev restrict : ContractiveHom (BoundedSeries R) (Tate R t) := MvBoundedSeries.restrict fun _ => ht

@[simp] theorem toPowerSeries_restrict (f : BoundedSeries R) :
    Tate.toPowerSeries (restrict ht f) = toPowerSeries f := rfl

@[simp] theorem coeff_restrict (f : BoundedSeries R) (n) :
    Tate.coeff n (restrict ht f) = coeff n f := rfl

@[simp] theorem restrict_monomial (n) (a : R) :
    restrict ht (monomial n a) = Tate.monomial n a := rfl

@[simp] theorem restrict_X : restrict (R := R) ht X = Tate.X := rfl

end

section

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem hom_ext {f g : ContractiveHom (BoundedSeries R) S}
    (hf : ‖f X‖ < 1)
    (hC : ∀ a, f (C a) = g (C a))
    (hX : f X = g X) : f = g :=
  MvBoundedSeries.hom_ext (fun _ => hf) hC (fun _ => hX)

variable [CompleteSpace S] (φ : ContractiveHom R S) (x : S) (hx : ‖x‖ < 1)

public def eval₂ : ContractiveHom (BoundedSeries R) S :=
  MvBoundedSeries.eval₂ φ (fun _ => x) (fun _ => hx)

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  MvBoundedSeries.eval₂_C ..

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C ..

@[simp] theorem eval₂_X : eval₂ φ x hx X = x := MvBoundedSeries.eval₂_X ..

theorem eval₂_comp_restrict {r : Radius} (hr : r < 1) (h : ‖x‖ ≤ r) :
    (Tate.eval₂ φ x h).comp (restrict hr) = eval₂ φ x (h.trans_lt hr) :=
  MvBoundedSeries.eval₂_comp_restrict ..

theorem eval₂_comp_ofTate :
    (eval₂ φ x hx).comp ofTate = Tate.eval₂ φ x hx.le :=
  MvBoundedSeries.eval₂_comp_ofTate ..

@[simp] theorem eval₂_ofTate (f : Tate R 1) :
    eval₂ φ x hx (ofTate f) = Tate.eval₂ φ x hx.le f :=
  DFunLike.congr_fun (eval₂_comp_ofTate φ x hx) f

theorem eval₂_monomial (n : ℕ) (a : R) :
    eval₂ φ x hx (monomial n a) = φ a * x ^ n := by
  rw [← ofTate_monomial, eval₂_ofTate, Tate.eval₂_monomial]

theorem hasSum_eval₂ (f : BoundedSeries R) :
    HasSum (fun n => φ (coeff n f) * x ^ n) (eval₂ φ x hx f) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one (fun _ : Unit => hx)
  rw [← eval₂_comp_restrict φ x ht (ht' ()), ContractiveHom.comp_apply]
  simpa only [coeff_restrict] using Tate.hasSum_eval₂ φ x (ht' ()) (restrict ht f)

theorem comp_eval₂ [CompleteSpace T] (ψ : ContractiveHom S T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (ψ x) ((ψ.norm_le _).trans_lt hx) :=
  MvBoundedSeries.comp_eval₂ ..

theorem eval₂_comp_map (ψ : ContractiveHom T R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx :=
  MvBoundedSeries.eval₂_comp_map ..

@[simp] theorem eval₂_zero (h) :
    eval₂ φ 0 h = φ.comp constantCoeff :=
  MvBoundedSeries.eval₂_zero ..

end

end OAI.Analysis.Nonarchimedean.BoundedSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvTate.Reduction ===
section

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.MvTate

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

variable {r : ℝ}

public def XBall (i : σ) : UnitBall (MvTate R (1 : σ → Radius)) := ⟨X i, norm_X_le i⟩

@[simp] theorem coe_XBall (i : σ) : (XBall (R := R) i).val = X i := rfl

omit [NormOneLeOne R] in
theorem norm_coeff_le_one_disc (d : σ →₀ ℕ) (f : MvTate R 1) :
    ‖coeff d f‖ ≤ ‖f‖ := by
  simpa using f.norm_coeff_le d

public def coeffBall (d : σ →₀ ℕ) : UnitBall (MvTate R (1 : σ → Radius)) →+ UnitBall R where
  toFun f := ⟨coeff d f.val, (norm_coeff_le_one_disc _ _).trans f.norm_le⟩
  map_zero' := UnitBall.ext (map_zero (coeff d))
  map_add' _ _ := UnitBall.ext (map_add (coeff d) _ _)

public def ofMvPolynomialBall :
    MvPolynomial σ (UnitBall R) →+* UnitBall (MvTate R (1 : σ → Radius)) :=
  UnitBall.lift ((ofMvPolynomial _).toRingHom.comp (MvPolynomial.map UnitBall.coe))
    fun p => norm_le_iff.mpr fun d => by
      simpa [MvPolynomial.coeff_map] using (p.coeff d).norm_le

@[simp] theorem coe_coeffBall (d : σ →₀ ℕ) (f : UnitBall (MvTate R 1)) :
    (coeffBall d f : R) = coeff d f.val := rfl

theorem coe_ofMvPolynomialBall (p : MvPolynomial σ (UnitBall R)) :
    (ofMvPolynomialBall p).val = ofMvPolynomial 1 (MvPolynomial.map UnitBall.coe p) := rfl

@[simp] theorem ofMvPolynomialBall_C (a : UnitBall R) :
    ofMvPolynomialBall (σ := σ) (MvPolynomial.C a) = UnitBall.map C a := by
  apply UnitBall.ext
  rw [coe_ofMvPolynomialBall, MvPolynomial.map_C, ofMvPolynomial_C]
  rfl

@[simp] theorem ofMvPolynomialBall_X (i : σ) :
    ofMvPolynomialBall (R := R) (MvPolynomial.X i) = XBall i := by
  apply UnitBall.ext
  simp [coe_ofMvPolynomialBall]

@[simp] theorem coeffBall_ofMvPolynomialBall (d) (p : MvPolynomial σ (UnitBall R)) :
    coeffBall d (ofMvPolynomialBall p) = p.coeff d :=
  UnitBall.ext (MvPolynomial.coeff_map UnitBall.coe p d)

theorem denseRange_ofMvPolynomialBall :
    DenseRange (ofMvPolynomialBall (σ := σ) (R := R)) := by
  intro f
  let p d := MvPolynomial.monomial d (coeffBall d f)
  have h : HasSum (fun d => ofMvPolynomialBall (p d)) f := by
    rw [HasSum, UnitBall.isometry_coe.isUniformInducing.isInducing.tendsto_nhds_iff]
    simpa [HasSum, Function.comp_def, p, coe_ofMvPolynomialBall] using f.val.hasSum
  exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun s =>
    ⟨_, map_sum ofMvPolynomialBall p s⟩)

public def reductionPolynomial (r : ℝ) :
    MvPolynomial σ (Reduction r R) →+* Reduction r (MvTate R (1 : σ → Radius)) :=
  MvPolynomial.eval₂Hom (Reduction.map r C) fun i => Reduction.mk r (XBall i)

@[simp] theorem reductionPolynomial_C (a : Reduction r R) :
    reductionPolynomial (σ := σ) r (MvPolynomial.C a) = Reduction.map r C a :=
  MvPolynomial.eval₂Hom_C ..

@[simp] theorem reductionPolynomial_X (i : σ) :
    reductionPolynomial (R := R) r (MvPolynomial.X i) = Reduction.mk r (XBall i) :=
  MvPolynomial.eval₂Hom_X' ..

@[simp] theorem reductionPolynomial_map_mk (p : MvPolynomial σ (UnitBall R)) :
    reductionPolynomial r (MvPolynomial.map (Reduction.mk r) p) =
      Reduction.mk r (ofMvPolynomialBall p) := by
  have h : (reductionPolynomial (σ := σ) (R := R) r).comp (MvPolynomial.map (Reduction.mk r)) =
      (Reduction.mk r).comp ofMvPolynomialBall := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun h p

theorem reductionPolynomial_surjective (hr : 0 < r) :
    Function.Surjective (reductionPolynomial (σ := σ) (R := R) r) := by
  intro f
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  obtain ⟨p, hp⟩ := denseRange_ofMvPolynomialBall.exists_dist_lt f hr
  exact ⟨_, (reductionPolynomial_map_mk p).trans
    (Reduction.mk_eq_mk_of_lt (by rwa [← dist_eq_norm_sub, dist_comm]))⟩

theorem coeff_of_reductionPolynomial_eq {p : MvPolynomial σ (Reduction r R)}
    {f : UnitBall (MvTate R (1 : σ → Radius))}
    (h : reductionPolynomial r p = Reduction.mk r f) (d) :
    p.coeff d = Reduction.mk r (coeffBall d f) := by
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ Reduction.mk_surjective p
  rw [reductionPolynomial_map_mk, Reduction.mk_eq_mk'] at h
  rw [MvPolynomial.coeff_map, ← coeffBall_ofMvPolynomialBall]
  rcases h with h|rfl
  · apply Reduction.mk_eq_mk_of_lt
    rw [← map_sub]
    exact lt_of_le_of_lt (norm_coeff_le_one_disc ..) h
  · rfl

theorem reductionPolynomial_injective :
    Function.Injective (reductionPolynomial (σ := σ) (R := R) r) := by
  intro p q h
  obtain ⟨f, hf⟩ := Reduction.mk_surjective (reductionPolynomial r q)
  apply MvPolynomial.ext
  intro d
  rw [coeff_of_reductionPolynomial_eq (h.trans hf.symm), coeff_of_reductionPolynomial_eq hf.symm]

public def reductionEquiv (hr : 0 < r) :
    Reduction r (MvTate R (1 : σ → Radius)) ≃+* MvPolynomial σ (Reduction r R) :=
  (RingEquiv.ofBijective (reductionPolynomial r)
    ⟨reductionPolynomial_injective, reductionPolynomial_surjective hr⟩).symm

public abbrev residueEquiv :
    ResidueRing (MvTate R (1 : σ → Radius)) ≃+* MvPolynomial σ (ResidueRing R) := reductionEquiv one_pos

variable (hr : 0 < r)

@[simp] theorem coe_reductionEquiv_symm :
    ⇑(reductionEquiv (σ := σ) (R := R) hr).symm = reductionPolynomial r := rfl

@[simp] theorem reductionEquiv_reductionPolynomial (p : MvPolynomial σ (Reduction r R)) :
    reductionEquiv hr (reductionPolynomial r p) = p := (reductionEquiv hr).apply_symm_apply p

@[simp] theorem reductionPolynomial_reductionEquiv (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionPolynomial r (reductionEquiv hr f) = f := (reductionEquiv hr).symm_apply_apply f

@[simp] theorem coeff_reductionEquiv_mk (f : UnitBall (MvTate R (1 : σ → Radius))) (d) :
    (reductionEquiv hr (Reduction.mk r f)).coeff d = Reduction.mk r (coeffBall d f) :=
  coeff_of_reductionPolynomial_eq (reductionPolynomial_reductionEquiv ..) _

@[simp] theorem reductionEquiv_map_C (a : Reduction r R) :
    reductionEquiv (σ := σ) hr (Reduction.map r C a) = MvPolynomial.C a := by
  rw [← reductionPolynomial_C, reductionEquiv_reductionPolynomial]

@[simp] theorem reductionEquiv_mk_map_C (a : UnitBall R) :
    reductionEquiv (σ := σ) hr (Reduction.mk r (UnitBall.map C a)) =
      MvPolynomial.C (Reduction.mk r a) := by
  rw [← Reduction.map_mk, reductionEquiv_map_C]

@[simp] theorem reductionEquiv_mk_XBall (i : σ) :
    reductionEquiv (R := R) hr (Reduction.mk r (XBall i)) = MvPolynomial.X i := by
  rw [← reductionPolynomial_X, reductionEquiv_reductionPolynomial]

@[simp] theorem reductionEquiv_mk_ofMvPolynomialBall (p : MvPolynomial σ (UnitBall R)) :
    reductionEquiv hr (Reduction.mk r (ofMvPolynomialBall p)) =
      MvPolynomial.map (Reduction.mk r) p := by
  rw [← reductionPolynomial_map_mk, reductionEquiv_reductionPolynomial]

include hr in
theorem reduction_hom_ext {D : Type*} [Semiring D]
    {f g : Reduction r (MvTate R (1 : σ → Radius)) →+* D}
    (hC : ∀ a, f (Reduction.map r C a) = g (Reduction.map r C a))
    (hX : ∀ i, f (Reduction.mk r (XBall i)) = g (Reduction.mk r (XBall i))) :
    f = g := by
  have h : f.comp (reductionPolynomial r) = g.comp (reductionPolynomial r) := by
    apply MvPolynomial.ringHom_ext <;> simp [hC, hX]
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := reductionPolynomial_surjective hr x
  exact DFunLike.congr_fun h p

theorem reductionEquiv_weaken {s : ℝ} (h : r ≤ s)
    (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionEquiv (hr.trans_le h) (Reduction.weaken h f) =
      MvPolynomial.map (Reduction.weaken h) (reductionEquiv hr f) := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  ext; simp [MvPolynomial.coeff_map]

variable (φ : ContractiveHom R S)

@[simp] theorem coeffBall_map (d) (f : UnitBall (MvTate R (1 : σ → Radius))) :
    coeffBall d (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall d f) := rfl

theorem reductionEquiv_map (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionEquiv hr (Reduction.map r (map φ) f) =
      MvPolynomial.map (Reduction.map r φ) (reductionEquiv hr f) := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  ext; simp [MvPolynomial.coeff_map]

@[simp] theorem constantCoeff_reductionEquiv (f : Reduction r (MvTate R (1 : σ → Radius))) :
    MvPolynomial.constantCoeff (reductionEquiv hr f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk]
  exact coeff_reductionEquiv_mk hr f 0

variable [CompleteSpace S] (x : σ → UnitBall S)

@[simp] theorem Ball_map_eval₂_XBall (i : σ) :
    UnitBall.map (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) (XBall i) = x i :=
  UnitBall.ext (eval₂_X ..)

theorem map_eval₂_reductionPolynomial (p : MvPolynomial σ (Reduction r R)) :
    Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) (reductionPolynomial r p) =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) p := by
  have h : (Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le))).comp
      (reductionPolynomial r) =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, reductionPolynomial_C,
        ← RingHom.comp_apply, ← Reduction.map_comp, eval₂_comp_C]
    · simp
  exact DFunLike.congr_fun h p

theorem map_eval₂ (f : Reduction r (MvTate R (1 : σ → Radius))) :
    Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) f =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) (reductionEquiv hr f) := by
  rw [← map_eval₂_reductionPolynomial, reductionPolynomial_reductionEquiv]

end OAI.Analysis.Nonarchimedean.MvTate
end


-- === MODULE OAI.Analysis.Nonarchimedean.MvBoundedSeries.Reduction ===
section

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

public def XBall (i : σ) : UnitBall (MvBoundedSeries σ R) := ⟨X i, norm_X_le i⟩

@[simp] theorem coe_XBall (i : σ) : (XBall (R := R) i).val = X i := rfl

public def coeffBall (d : σ →₀ ℕ) : UnitBall (MvBoundedSeries σ R) →+ UnitBall R where
  toFun f := ⟨coeff d f.val, (norm_coeff_le _ _).trans f.norm_le⟩
  map_zero' := UnitBall.ext (map_zero (coeff d))
  map_add' _ _ := UnitBall.ext (map_add (coeff d) _ _)

@[simp] theorem coe_coeffBall (d) (f : UnitBall (MvBoundedSeries σ R)) :
    (coeffBall d f : R) = coeff d f.val := rfl

public def ofSeriesBall (p : MvPowerSeries σ (UnitBall R)) : UnitBall (MvBoundedSeries σ R) :=
  ⟨⟨MvPowerSeries.map UnitBall.coe p,
      1, fun d => (MvPowerSeries.coeff d p).norm_le⟩,
    norm_le_iff.mpr fun d => (MvPowerSeries.coeff d p).norm_le⟩

public def ofSeriesEquiv : MvPowerSeries σ (UnitBall R) ≃+* UnitBall (MvBoundedSeries σ R) where
  toFun := ofSeriesBall
  invFun f := fun d => coeffBall d f
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := UnitBall.ext (toSeries_injective (map_mul (MvPowerSeries.map UnitBall.coe) p q))
  map_add' _ _ := rfl

public def ballEquiv : UnitBall (MvBoundedSeries σ R) ≃+* MvPowerSeries σ (UnitBall R) :=
  ofSeriesEquiv.symm

@[simp] theorem coeff_ballEquiv (f : UnitBall (MvBoundedSeries σ R)) (d) :
    MvPowerSeries.coeff d (ballEquiv f) = coeffBall d f := rfl

@[simp] theorem toSeries_ballEquiv_symm (p : MvPowerSeries σ (UnitBall R)) :
    (ballEquiv.symm p).val.toSeries = MvPowerSeries.map UnitBall.coe p := rfl

@[simp] theorem coeffBall_ballEquiv_symm (p : MvPowerSeries σ (UnitBall R)) (d) :
    coeffBall d (ballEquiv.symm p) = MvPowerSeries.coeff d p := rfl

@[simp] theorem ballEquiv_map_C (a : UnitBall R) :
    ballEquiv (σ := σ) (UnitBall.map C a) = MvPowerSeries.C a := by
  apply ballEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply UnitBall.ext; apply toSeries_injective; simp

@[simp] theorem ballEquiv_XBall (i : σ) :
    ballEquiv (R := R) (XBall i) = MvPowerSeries.X i := by
  apply ballEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply UnitBall.ext; apply toSeries_injective; simp

public def reductionSeries (r : ℝ) :
    Reduction r (MvBoundedSeries σ R) →+* MvPowerSeries σ (Reduction r R) :=
  Reduction.lift r ((MvPowerSeries.map (Reduction.mk r)).comp ballEquiv.toRingHom)
    fun f hf => MvPowerSeries.ext fun d =>
      Reduction.mk_eq_zero_of_lt ((norm_coeff_le f.val d).trans_lt hf)

public abbrev residueSeries :
    ResidueRing (MvBoundedSeries σ R) →+* MvPowerSeries σ (ResidueRing R) := reductionSeries 1

variable {r s : ℝ}

theorem reductionSeries_mk (f : UnitBall (MvBoundedSeries σ R)) :
    reductionSeries r (Reduction.mk r f) = MvPowerSeries.map (Reduction.mk r) (ballEquiv f) :=
  Reduction.lift_mk ..

@[simp] theorem coeff_reductionSeries_mk (f : UnitBall (MvBoundedSeries σ R)) (d) :
    MvPowerSeries.coeff d (reductionSeries r (Reduction.mk r f)) =
      Reduction.mk r (coeffBall d f) := by
  simp [reductionSeries_mk]

theorem reductionSeries_surjective :
    Function.Surjective (reductionSeries (R := R) (σ := σ) r) := by
  intro p
  choose a ha using fun d => Reduction.mk_surjective (MvPowerSeries.coeff d p)
  let q : MvPowerSeries σ (UnitBall R) := a
  refine ⟨Reduction.mk r (ballEquiv.symm q), MvPowerSeries.ext fun d => ?_⟩
  rw [coeff_reductionSeries_mk, coeffBall_ballEquiv_symm]
  exact ha d

@[simp] theorem constantCoeff_reductionSeries (f : Reduction r (MvBoundedSeries σ R)) :
    MvPowerSeries.constantCoeff (reductionSeries r f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk]
  exact coeff_reductionSeries_mk f 0

@[simp] theorem reductionSeries_mk_map_C (a : UnitBall R) :
    reductionSeries (σ := σ) r (Reduction.mk r (UnitBall.map C a)) =
      MvPowerSeries.C (Reduction.mk r a) := by
  simp [reductionSeries_mk]

@[simp] theorem reductionSeries_map_C (a : Reduction r R) :
    reductionSeries (σ := σ) r (Reduction.map r C a) = MvPowerSeries.C a := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective a; simp

@[simp] theorem reductionSeries_mk_XBall (i : σ) :
    reductionSeries (R := R) r (Reduction.mk r (XBall i)) = MvPowerSeries.X i := by
  simp [reductionSeries_mk]

@[simp] theorem coeffBall_map (φ : ContractiveHom R S) (f : UnitBall (MvBoundedSeries σ R)) (d) :
    coeffBall d (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall d f) := rfl

theorem reductionSeries_map (φ : ContractiveHom R S) (f : Reduction r (MvBoundedSeries σ R)) :
    reductionSeries r (Reduction.map r (map φ) f) =
      MvPowerSeries.map (Reduction.map r φ) (reductionSeries r f) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

theorem reductionSeries_ofTate (hr : 0 < r) (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionSeries r (Reduction.map r ofTate f) = MvTate.reductionEquiv hr f := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f
  ext
  rw [Reduction.map_mk, coeff_reductionSeries_mk, MvPolynomial.coeff_coe,
    MvTate.coeff_reductionEquiv_mk]
  rfl

theorem reductionSeries_weaken (h : r ≤ s) (f : Reduction r (MvBoundedSeries σ R)) :
    reductionSeries s (Reduction.weaken h f) =
      MvPowerSeries.map (Reduction.weaken h) (reductionSeries r f) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

theorem ker_reductionSeries_le_ker_weaken (h : r < s) :
    RingHom.ker (reductionSeries (σ := σ) (R := R) r) ≤ RingHom.ker (Reduction.weaken h.le) := by
  intro f hf
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [RingHom.mem_ker] at hf ⊢
  rw [Reduction.weaken_mk]
  have hc d : ‖coeffBall d f‖ < r ∨ coeffBall d f = 0 := by
    rw [← Reduction.mk_eq_zero', ← coeff_reductionSeries_mk, hf, map_zero]
  by_cases hr : 0 ≤ r
  · exact Reduction.mk_eq_zero_of_lt (lt_of_le_of_lt (norm_le_iff.mpr fun d =>
      (hc d).elim le_of_lt fun hd => by change ‖coeffBall d f‖ ≤ r; simpa [hd]) h)
  have : f = 0 := UnitBall.ext (ext fun d => congrArg UnitBall.val
    ((hc d).resolve_left (fun hd => hr ((norm_nonneg _).trans hd.le))))
  simp [this]

public def ofReductionSeries (h : r < s) :
    MvPowerSeries σ (Reduction r R) →+* Reduction s (MvBoundedSeries σ R) :=
  (reductionSeries r).liftOfSurjective reductionSeries_surjective
    ⟨Reduction.weaken h.le, ker_reductionSeries_le_ker_weaken h⟩

@[simp] theorem ofReductionSeries_comp_reductionSeries (h : r < s) :
    (ofReductionSeries (σ := σ) (R := R) h).comp (reductionSeries r) = Reduction.weaken h.le :=
  RingHom.liftOfSurjective_comp ..

@[simp] theorem ofReductionSeries_reductionSeries (h : r < s) (f : Reduction r (MvBoundedSeries σ R)) :
    ofReductionSeries h (reductionSeries r f) = Reduction.weaken h.le f :=
  DFunLike.congr_fun (ofReductionSeries_comp_reductionSeries h) f

@[simp] theorem reductionSeries_ofReductionSeries (h : r < s) (p : MvPowerSeries σ (Reduction r R)) :
    reductionSeries s (ofReductionSeries h p) = MvPowerSeries.map (Reduction.weaken h.le) p := by
  obtain ⟨_, rfl⟩ := reductionSeries_surjective p
  rw [ofReductionSeries_reductionSeries, reductionSeries_weaken]

theorem ofReductionSeries_surjective (h : r < s) :
    Function.Surjective (ofReductionSeries (σ := σ) (R := R) h) := by
  intro f
  obtain ⟨g, rfl⟩ := Reduction.weaken_surjective h.le f
  exact ⟨_, ofReductionSeries_reductionSeries h g⟩

theorem ker_reductionSeries_le_ker_restrict [Finite σ] {t : σ → Radius} (ht : ∀ i, t i < 1)
    (hr : 0 < r) :
    RingHom.ker (reductionSeries (R := R) r) ≤ RingHom.ker (Reduction.map r (restrict ht)) := by
  intro f hf
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [RingHom.mem_ker] at hf ⊢
  rw [Reduction.map_mk, Reduction.mk_eq_zero hr, UnitBall.norm_eq, UnitBall.coe_map,
    MvTate.norm_lt_iff]
  intro d
  rw [coeff_restrict]
  have hw : MvTate.weight t d ≤ 1 :=
    (MvTate.weight_mono d (show t ≤ 1 from fun i => (ht i).le)).trans_eq (MvTate.weight_one _)
  apply (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt
  change ‖coeffBall d f‖ < r
  rw [← Reduction.mk_eq_zero hr, ← coeff_reductionSeries_mk, hf, map_zero]

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.Tate.Reduction ===
section

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.Tate

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

public def XBall : UnitBall (Tate R 1) := MvTate.XBall ()

@[simp] theorem coe_XBall : (XBall : UnitBall (Tate R 1)).val = X := rfl

omit [NormOneLeOne R] in
theorem norm_coeff_le_one_disc (n : ℕ) (f : Tate R 1) :
    ‖coeff n f‖ ≤ ‖f‖ := MvTate.norm_coeff_le_one_disc _ f

public def coeffBall (n : ℕ) : UnitBall (Tate R 1) →+ UnitBall R :=
  MvTate.coeffBall (Finsupp.single () n)

@[simp] theorem coe_coeffBall (n : ℕ) (f : UnitBall (Tate R 1)) :
    (coeffBall n f : R) = coeff n f.val := rfl

variable {r : ℝ}

public def reductionEquiv (hr : 0 < r) :
    Reduction r (Tate R 1) ≃+* Polynomial (Reduction r R) :=
  (MvTate.reductionEquiv hr).trans (MvPolynomial.uniqueAlgEquiv _ Unit).toRingEquiv

public abbrev residueEquiv :
    ResidueRing (Tate R 1) ≃+* Polynomial (ResidueRing R) := reductionEquiv one_pos

variable (hr : 0 < r)

@[simp] theorem coeff_reductionEquiv_mk (f : UnitBall (Tate R 1)) (n) :
    (reductionEquiv hr (Reduction.mk r f)).coeff n = Reduction.mk r (coeffBall n f) := by
  unfold reductionEquiv
  rw [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
    MvPolynomial.coeff_uniqueAlgEquiv, MvTate.coeff_reductionEquiv_mk]
  rfl

@[simp] theorem reductionEquiv_map_C (a : Reduction r R) :
    reductionEquiv hr (Reduction.map r C a) = Polynomial.C a := by
  unfold reductionEquiv
  rw [RingEquiv.trans_apply, MvTate.reductionEquiv_map_C]
  simp

@[simp] theorem reductionEquiv_mk_map_C (a : UnitBall R) :
    reductionEquiv hr (Reduction.mk r (UnitBall.map C a)) = Polynomial.C (Reduction.mk r a) := by
  rw [← Reduction.map_mk, reductionEquiv_map_C]

@[simp] theorem reductionEquiv_mk_XBall :
    reductionEquiv (R := R) hr (Reduction.mk r XBall) = Polynomial.X := by
  unfold reductionEquiv XBall
  rw [RingEquiv.trans_apply, MvTate.reductionEquiv_mk_XBall]
  simp

@[simp] theorem reductionEquiv_symm_C (a : Reduction r R) :
    (reductionEquiv hr).symm (Polynomial.C a) = Reduction.map r C a := by
  apply (reductionEquiv hr).injective; simp

@[simp] theorem reductionEquiv_symm_X :
    (reductionEquiv (R := R) hr).symm Polynomial.X = Reduction.mk r XBall := by
  apply (reductionEquiv hr).injective; simp

include hr in
theorem reduction_hom_ext {D : Type*} [Semiring D]
    {f g : Reduction r (Tate R 1) →+* D}
    (hC : ∀ a, f (Reduction.map r C a) = g (Reduction.map r C a))
    (hX : f (Reduction.mk r XBall) = g (Reduction.mk r XBall)) :
    f = g := MvTate.reduction_hom_ext hr hC fun _ => hX

theorem reductionEquiv_weaken {s : ℝ} (h : r ≤ s) (f : Reduction r (Tate R 1)) :
    reductionEquiv (hr.trans_le h) (Reduction.weaken h f) =
      (reductionEquiv hr f).map (Reduction.weaken h) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

variable (φ : ContractiveHom R S)

@[simp] theorem coeffBall_map (n) (f : UnitBall (Tate R 1)) :
    coeffBall n (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall n f) := rfl

theorem reductionEquiv_map (f : Reduction r (Tate R 1)) :
    reductionEquiv hr (Reduction.map r (map φ) f) =
      (reductionEquiv hr f).map (Reduction.map r φ) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

@[simp] theorem constantCoeff_reductionEquiv (f : Reduction r (Tate R 1)) :
    Polynomial.constantCoeff (reductionEquiv hr f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk, Polynomial.constantCoeff_apply, coeff_reductionEquiv_mk]
  congr 1
  apply UnitBall.ext
  rw [coe_coeffBall, UnitBall.coe_map, coeff_zero_eq]

variable [CompleteSpace S] (x : UnitBall S)

@[simp] theorem Ball_map_eval₂_XBall :
    UnitBall.map (eval₂ φ x x.norm_le) XBall = x := UnitBall.ext (eval₂_X ..)

theorem map_eval₂ (f : Reduction r (Tate R 1)) :
    Reduction.map r (eval₂ φ x x.norm_le) f =
      Polynomial.eval₂ (Reduction.map r φ) (Reduction.mk r x) (reductionEquiv hr f) := by
  have h : Reduction.map r (eval₂ φ x x.norm_le) =
      (Polynomial.eval₂RingHom (Reduction.map r φ) (Reduction.mk r x)).comp
        (reductionEquiv hr).toRingHom := by
    apply reduction_hom_ext hr
    · intro a
      rw [← RingHom.comp_apply, ← Reduction.map_comp, eval₂_comp_C]; simp
    · simp
  exact DFunLike.congr_fun h f

end OAI.Analysis.Nonarchimedean.Tate
end


-- === MODULE OAI.Analysis.Nonarchimedean.BoundedSeries.Reduction ===
section

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

public def XBall : UnitBall (BoundedSeries R) := MvBoundedSeries.XBall ()

@[simp] theorem coe_XBall : (XBall : UnitBall (BoundedSeries R)).val = X := rfl

public def coeffBall (n : ℕ) : UnitBall (BoundedSeries R) →+ UnitBall R :=
  MvBoundedSeries.coeffBall (Finsupp.single () n)

@[simp] theorem coe_coeffBall (n) (f : UnitBall (BoundedSeries R)) :
    (coeffBall n f : R) = coeff n f.val := rfl

public def ballEquiv : UnitBall (BoundedSeries R) ≃+* PowerSeries (UnitBall R) := MvBoundedSeries.ballEquiv

@[simp] theorem coeff_ballEquiv (f : UnitBall (BoundedSeries R)) (n) :
    PowerSeries.coeff n (ballEquiv f) = coeffBall n f := rfl

@[simp] theorem toPowerSeries_ballEquiv_symm (p : PowerSeries (UnitBall R)) :
    toPowerSeries (ballEquiv.symm p).val = PowerSeries.map UnitBall.coe p := rfl

@[simp] theorem coeffBall_ballEquiv_symm (p : PowerSeries (UnitBall R)) (n) :
    coeffBall n (ballEquiv.symm p) = PowerSeries.coeff n p := rfl

@[simp] theorem ballEquiv_map_C (a : UnitBall R) :
    ballEquiv (UnitBall.map C a) = PowerSeries.C a :=
  MvBoundedSeries.ballEquiv_map_C ..

@[simp] theorem ballEquiv_XBall :
    ballEquiv (R := R) XBall = PowerSeries.X :=
  MvBoundedSeries.ballEquiv_XBall ..

public def reductionSeries (r : ℝ) :
    Reduction r (BoundedSeries R) →+* PowerSeries (Reduction r R) := MvBoundedSeries.reductionSeries r

public abbrev residueSeries :
    ResidueRing (BoundedSeries R) →+* PowerSeries (ResidueRing R) := reductionSeries 1

variable {r s : ℝ}

theorem reductionSeries_mk (f : UnitBall (BoundedSeries R)) :
    reductionSeries r (Reduction.mk r f) = PowerSeries.map (Reduction.mk r) (ballEquiv f) :=
  MvBoundedSeries.reductionSeries_mk ..

@[simp] theorem coeff_reductionSeries_mk (f : UnitBall (BoundedSeries R)) (n) :
    PowerSeries.coeff n (reductionSeries r (Reduction.mk r f)) = Reduction.mk r (coeffBall n f) :=
  MvBoundedSeries.coeff_reductionSeries_mk ..

theorem reductionSeries_surjective :
    Function.Surjective (reductionSeries (R := R) r) := MvBoundedSeries.reductionSeries_surjective

@[simp] theorem constantCoeff_reductionSeries (f : Reduction r (BoundedSeries R)) :
    PowerSeries.constantCoeff (reductionSeries r f) = Reduction.map r constantCoeff f :=
  MvBoundedSeries.constantCoeff_reductionSeries ..

@[simp] theorem reductionSeries_mk_map_C (a : UnitBall R) :
    reductionSeries r (Reduction.mk r (UnitBall.map C a)) = PowerSeries.C (Reduction.mk r a) :=
  MvBoundedSeries.reductionSeries_mk_map_C ..

@[simp] theorem reductionSeries_map_C (a : Reduction r R) :
    reductionSeries r (Reduction.map r C a) = PowerSeries.C a :=
  MvBoundedSeries.reductionSeries_map_C ..

@[simp] theorem reductionSeries_mk_XBall :
    reductionSeries (R := R) r (Reduction.mk r XBall) = PowerSeries.X :=
  MvBoundedSeries.reductionSeries_mk_XBall ..

@[simp] theorem coeffBall_map (φ : ContractiveHom R S) (f : UnitBall (BoundedSeries R)) (n) :
    coeffBall n (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall n f) := rfl

theorem reductionSeries_map (φ : ContractiveHom R S) (f : Reduction r (BoundedSeries R)) :
    reductionSeries r (Reduction.map r (map φ) f) =
      PowerSeries.map (Reduction.map r φ) (reductionSeries r f) :=
  MvBoundedSeries.reductionSeries_map ..

theorem reductionSeries_weaken (h : r ≤ s) (f : Reduction r (BoundedSeries R)) :
    reductionSeries s (Reduction.weaken h f) =
      PowerSeries.map (Reduction.weaken h) (reductionSeries r f) :=
  MvBoundedSeries.reductionSeries_weaken ..

theorem reductionSeries_ofTate (hr : 0 < r) (f : Reduction r (Tate R 1)) :
    reductionSeries r (Reduction.map r ofTate f) = Tate.reductionEquiv hr f := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f
  ext
  rw [Reduction.map_mk, coeff_reductionSeries_mk, Polynomial.coeff_coe,
    Tate.coeff_reductionEquiv_mk]
  rfl

public def ofReductionSeries (h : r < s) :
    PowerSeries (Reduction r R) →+* Reduction s (BoundedSeries R) :=
  MvBoundedSeries.ofReductionSeries h

@[simp] theorem ofReductionSeries_reductionSeries (h : r < s) (f : Reduction r (BoundedSeries R)) :
    ofReductionSeries h (reductionSeries r f) = Reduction.weaken h.le f :=
  MvBoundedSeries.ofReductionSeries_reductionSeries ..

@[simp] theorem reductionSeries_ofReductionSeries (h : r < s) (p : PowerSeries (Reduction r R)) :
    reductionSeries s (ofReductionSeries h p) = PowerSeries.map (Reduction.weaken h.le) p :=
  MvBoundedSeries.reductionSeries_ofReductionSeries ..

theorem ofReductionSeries_surjective (h : r < s) :
    Function.Surjective (ofReductionSeries (R := R) h) :=
  MvBoundedSeries.ofReductionSeries_surjective h

end OAI.Analysis.Nonarchimedean.BoundedSeries
end


-- === MODULE OAI.RingTheory.PowerSeries.Frobenius ===
section

section

namespace OAI.RingTheory.PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]

lemma coeff_char_pow_iterate (n j : ℕ) (f : PowerSeries R) :
    coeff j (f ^ p ^ n) = if p ^ n ∣ j then (coeff (j / p ^ n) f) ^ p ^ n else 0 := by
  have hp := expChar_ne_zero R p
  have e : map (iterateFrobenius R p n) (expand (p ^ n) (pow_ne_zero n hp) f) = f ^ p ^ n :=
    MvPowerSeries.map_iterateFrobenius_expand p hp f n
  rw [← e, coeff_map, coeff_expand]
  split
  · rw [iterateFrobenius_def]
  · rw [map_zero]

lemma coeff_char_pow_iterate_mul (n j : ℕ) (f : PowerSeries R) :
    coeff (p ^ n * j) (f ^ p ^ n) = (coeff j f) ^ p ^ n := by
  rw [coeff_char_pow_iterate, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left j (pow_pos (expChar_pos R p) n)]

lemma coeff_char_pow (j : ℕ) (f : PowerSeries R) :
    coeff j (f ^ p) = if p ∣ j then (coeff (j / p) f) ^ p else 0 := by
  simpa only [pow_one] using coeff_char_pow_iterate p 1 j f

lemma coeff_char_pow_mul (j : ℕ) (f : PowerSeries R) :
    coeff (p * j) (f ^ p) = (coeff j f) ^ p := by
  simpa only [pow_one] using coeff_char_pow_iterate_mul p 1 j f

end OAI.RingTheory.PowerSeries
end


-- === MODULE OAI.RingTheory.PowerSeries.Substitution ===
section

section

noncomputable section

namespace OAI.RingTheory.PowerSeries

open _root_.PowerSeries

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

public def AdicallySeparated (x : R) : Prop := ∀ z, (∀ n : ℕ, x ^ n ∣ z) → z = 0

theorem adicallySeparated_zero : AdicallySeparated (0 : R) :=
  fun _ h => by simpa using h 1

theorem adicallySeparated_powerSeries {x : PowerSeries R} (h :
    AdicallySeparated (constantCoeff x)) : AdicallySeparated x := by
  have aux (n m : ℕ) (g : PowerSeries R) :
      constantCoeff x ^ (n - m) ∣ coeff m (x ^ n * g) := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, coeff_mul]
      apply Finset.dvd_sum
      rintro ⟨i, j⟩ hij
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      cases i with
      | zero =>
        rw [coeff_zero_eq_constantCoeff]
        apply dvd_trans (pow_dvd_pow _ (show n + 1 - m ≤ n - j + 1 by omega))
        rw [pow_succ']
        exact mul_dvd_mul_left _ (ih j)
      | succ i =>
        exact dvd_mul_of_dvd_right ((pow_dvd_pow _
          (show n + 1 - m ≤ n - j by omega)).trans (ih j)) _
  intro z hz
  ext m
  rw [map_zero]
  apply h
  intro n
  obtain ⟨g, rfl⟩ := hz (n + m)
  simpa using aux (n + m) m g

theorem adicallySeparated_of_constantCoeff {x : PowerSeries R} (h : constantCoeff x = 0) :
    AdicallySeparated x :=
  adicallySeparated_powerSeries (h.symm ▸ adicallySeparated_zero)

theorem hom_ext_of_adic_expansion {ι : Type*} (x : S) (c : ι → S)
    (hs : ∀ z, ∃ w a, z = x * w + c a)
    {f g : S →+* T} (h : AdicallySeparated (f x))
    (hc : ∀ a, f (c a) = g (c a))
    (hx : f x = g x) :
    f = g := by
  apply RingHom.ext
  intro z
  refine sub_eq_zero.mp (h _ fun n => ?_)
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    obtain ⟨w, a, rfl⟩ := hs z
    rw [map_add, map_add, map_mul, map_mul, ← hx, hc, add_sub_add_right_eq_sub, ← mul_sub,
      pow_succ']
    exact mul_dvd_mul_left _ (ih w)

theorem hom_ext_adicallySeparated {f g : PowerSeries R →+* S}
    (h : AdicallySeparated (f X)) (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  hom_ext_of_adic_expansion _ _ (fun z => ⟨_, _, eq_X_mul_shift_add_const z⟩) h hc hx

theorem hom_ext_of_constantCoeff {f g : PowerSeries R →+* PowerSeries S}
    (h : constantCoeff (f X) = 0)
    (hc : ∀ a, f (C a) = g (C a))
    (hx : f X = g X) :
    f = g :=
  hom_ext_adicallySeparated (adicallySeparated_of_constantCoeff h) hc hx

theorem hom_ext_of_constantCoeff₂ {f g : PowerSeries R →+* PowerSeries (PowerSeries S)}
    (h : constantCoeff (constantCoeff (f X)) = 0)
    (hc : ∀ a, f (C a) = g (C a))
    (hx : f X = g X) :
    f = g :=
  hom_ext_adicallySeparated (adicallySeparated_powerSeries
    (adicallySeparated_of_constantCoeff h)) hc hx

theorem hom_ext_of_X_eq_zero {f g : PowerSeries R →+* S}
    (h : f X = 0) (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  hom_ext_adicallySeparated (h.symm ▸ adicallySeparated_zero) hc hx

open WithPiTopology in
theorem exists_reparam₂ (φ : R →+* PowerSeries S) (x : PowerSeries S)
    (hx : constantCoeff x = 0) :
    ∃ f : PowerSeries R →+* PowerSeries S, (∀ a, f (C a) = φ a) ∧ f X = x := by
  let : UniformSpace R := ⊥
  let : UniformSpace S := ⊥
  let : DiscreteUniformity R := ⟨rfl⟩
  let : DiscreteUniformity S := ⟨rfl⟩
  have hx' : HasEval x := (HasSubst.of_constantCoeff_zero' hx).hasEval
  refine ⟨eval₂Hom (show Continuous φ from continuous_of_discreteTopology) hx', ?_⟩
  simp [coe_eval₂Hom]

open Classical in

public def reparam₂ (φ : R →+* PowerSeries S) (x : PowerSeries S) :
    PowerSeries R →+* PowerSeries S :=
  if h : constantCoeff x = 0 then (exists_reparam₂ φ x h).choose
  else φ.comp constantCoeff

@[simp] theorem reparam₂_C (φ : R →+* PowerSeries S) (x) (a) :
    reparam₂ φ x (C a) = φ a := by
  unfold reparam₂
  split
  next h => exact (exists_reparam₂ φ x h).choose_spec.1 a
  · simp

theorem reparam₂_X (φ : R →+* PowerSeries S) {x} (hx : constantCoeff x = 0) :
    reparam₂ φ x X = x := by
  rw [reparam₂, dif_pos hx]
  exact (exists_reparam₂ φ x hx).choose_spec.2

theorem constantCoeff_reparam₂_X (φ : R →+* PowerSeries S) (x) :
    constantCoeff (reparam₂ φ x X) = 0 := by
  by_cases h : constantCoeff x = 0
  · rw [reparam₂_X _ h, h]
  simp [reparam₂, h]

@[simp] theorem constantCoeff_reparam₂ (φ : R →+* PowerSeries S) (x) (f) :
    constantCoeff (reparam₂ φ x f) = constantCoeff (φ (constantCoeff f)) := by
  have : constantCoeff.comp (reparam₂ φ x) = (constantCoeff.comp φ).comp constantCoeff := by
    apply hom_ext_of_X_eq_zero <;> simp [constantCoeff_reparam₂_X]
  exact DFunLike.congr_fun this f

theorem coeff_reparam₂ (φ : R →+* PowerSeries S) {x} (hx : constantCoeff x = 0)
    (f) (n) :
    coeff n (reparam₂ φ x f) =
      ∑ i ∈ Finset.range (n + 1), coeff n (φ (coeff i f) * x ^ i) := by
  have h : X ^ (n + 1) ∣
      f - ∑ i ∈ Finset.range (n + 1), C (coeff i f) * X ^ i := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp [coeff_X_pow, hm]
  have d := map_dvd (reparam₂ φ x) h
  rw [map_pow, reparam₂_X _ hx] at d
  have e := X_pow_dvd_iff.mp
    ((pow_dvd_pow_of_dvd (X_dvd_iff.mpr hx) _).trans d) n (Nat.lt_succ_self n)
  simpa [reparam₂_X _ hx, sub_eq_zero] using e

public def reparam (x : PowerSeries R) : PowerSeries R →+* PowerSeries R :=
  reparam₂ C x

@[simp] theorem reparam_C (x : PowerSeries R) (a) : reparam x (C a) = C a :=
  reparam₂_C ..

theorem reparam_X {x : PowerSeries R} (hx : constantCoeff x = 0) : reparam x X = x :=
  reparam₂_X _ hx

@[simp] theorem constantCoeff_reparam (x f : PowerSeries R) :
    constantCoeff (reparam x f) = constantCoeff f := by simp [reparam]

theorem coeff_reparam {x : PowerSeries R} (hx : constantCoeff x = 0) (f) (n) :
    coeff n (reparam x f) =
      ∑ i ∈ Finset.range (n + 1), coeff i f * coeff n (x ^ i) := by
  simp [reparam, coeff_reparam₂ _ hx]

@[simp] theorem reparam_id :
    reparam (X : PowerSeries R) = RingHom.id _ := by
  apply hom_ext_of_constantCoeff <;> simp [reparam_X]

@[simp] theorem constantCoeff_map_series (φ : R →+* S) (f) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

theorem map_reparam (φ : R →+* S) {x} (hx : constantCoeff x = 0) (f) :
    map φ (reparam x f) = reparam (map φ x) (map φ f) := by
  have hmx : constantCoeff (map φ x) = 0 := by simp [hx]
  have : (map φ).comp (reparam x) = (reparam (map φ x)).comp (map φ) := by
    apply hom_ext_of_constantCoeff <;> simp [reparam_X hx, reparam_X hmx, hx]
  exact DFunLike.congr_fun this f

theorem reparam_reparam (x : PowerSeries R) {y} (hy : constantCoeff y = 0) (f) :
    reparam x (reparam y f) = reparam (reparam x y) f := by
  have h : constantCoeff (reparam x y) = 0 := by simp [hy]
  have : (reparam x).comp (reparam y) = reparam (reparam x y) := by
    apply hom_ext_of_constantCoeff <;> simp [reparam_X hy, reparam_X h, hy]
  exact DFunLike.congr_fun this f

theorem reparam_eq_subst {x : PowerSeries R} (hx : constantCoeff x = 0) (f) :
    reparam x f = subst x f := by
  let hs := HasSubst.of_constantCoeff_zero' hx
  rw [← coe_substAlgHom hs]
  have : reparam x = (substAlgHom hs).toRingHom := by
    apply hom_ext_of_constantCoeff
    · simp
    · intro a
      rw [reparam_C]
      change C a = (substAlgHom hs) (C a)
      rw [coe_substAlgHom, subst_C]
      rfl
    · rw [reparam_X hx]; exact (substAlgHom_X hs).symm
  exact DFunLike.congr_fun this f

theorem reparam_coe {x : PowerSeries R} (hx : constantCoeff x = 0) (p : Polynomial R) :
    reparam x ↑p = Polynomial.aeval x p := by
  rw [reparam_eq_subst hx]
  exact subst_coe (HasSubst.of_constantCoeff_zero' hx) p

open Classical in

public def compInverse (x : PowerSeries R) : PowerSeries R :=
  if h : IsUnit (coeff 1 x) then substInvOfIsUnit x h else 0

@[simp] theorem constantCoeff_compInverse (x : PowerSeries R) :
    constantCoeff (compInverse x) = 0 := by
  unfold compInverse; split <;> simp

section
variable {x : PowerSeries R} (hx : constantCoeff x = 0) (hu : IsUnit (coeff 1 x))
include hx hu

theorem reparam_compInverse_left : reparam x (compInverse x) = X := by
  rw [reparam_eq_subst hx, compInverse, dif_pos hu]
  exact subst_substInvOfIsUnit_left x hx hu

theorem reparam_compInverse_right : reparam (compInverse x) x = X := by
  rw [reparam_eq_subst (constantCoeff_compInverse _), compInverse, dif_pos hu]
  exact subst_substInvOfIsUnit_right x hx hu

theorem reparam_compInverse_leftInverse : Function.LeftInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ hx, reparam_compInverse_right hx hu, reparam_id, RingHom.id_apply]

theorem reparam_compInverse_rightInverse : Function.RightInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ (constantCoeff_compInverse _), reparam_compInverse_left hx hu, reparam_id, RingHom.id_apply]

theorem reparam_injective : Function.Injective (reparam x) :=
  (reparam_compInverse_leftInverse hx hu).injective

theorem eq_compInverse_of_reparam_left {y} (h : reparam x y = X) : y = compInverse x :=
  reparam_injective hx hu (h.trans (reparam_compInverse_left hx hu).symm)

theorem eq_compInverse_of_reparam_right {y} (hy : constantCoeff y = 0)
    (h : reparam y x = X) : y = compInverse x := by
  simpa [reparam_compInverse_left hx hu, reparam_X hy, h] using reparam_reparam y hx (compInverse x)

theorem map_compInverse (φ : R →+* S) : map φ (compInverse x) = compInverse (map φ x) := by
  apply eq_compInverse_of_reparam_left
  · simp [hx]
  · rw [coeff_map]; exact hu.map φ
  · rw [← map_reparam φ hx, reparam_compInverse_left hx hu, map_X]

end

open WithPiTopology in
theorem exists_translate :
    ∃ f : PowerSeries R →+* PowerSeries (PowerSeries R),
      (∀ a, f (C a) = C (C a)) ∧ f X = X + C X := by
  let : UniformSpace R := ⊥
  let : DiscreteUniformity R := ⟨rfl⟩
  have h : Continuous (C.comp C : R →+* PowerSeries (PowerSeries R)) :=
    continuous_of_discreteTopology
  refine ⟨eval₂Hom h (HasEval.add HasEval.X (HasEval.map continuous_C HasEval.X)), ?_⟩
  simp [coe_eval₂Hom]

public def translate : PowerSeries R →+* PowerSeries (PowerSeries R) :=
  exists_translate.choose

@[simp] theorem translate_C (a : R) : translate (C a) = C (C a) :=
  exists_translate.choose_spec.1 a

@[simp] theorem translate_X : translate (X : PowerSeries R) = X + C X :=
  exists_translate.choose_spec.2

@[simp] theorem constantCoeff_translate (f : PowerSeries R) :
    constantCoeff (translate f) = f := by
  have : constantCoeff.comp translate = RingHom.id (PowerSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

@[simp] theorem map_constantCoeff_translate (f : PowerSeries R) :
    map constantCoeff (translate f) = f := by
  have : (map constantCoeff).comp translate = RingHom.id (PowerSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

theorem map_translate (φ : R →+* S) (f : PowerSeries R) :
    map (map φ) (translate f) = translate (map φ f) := by
  have : (map (map φ)).comp translate = translate.comp (map φ) := by
    apply hom_ext_of_constantCoeff₂ <;> simp
  exact DFunLike.congr_fun this f

theorem coeff_coeff_translate (f : PowerSeries R) (i j : ℕ) :
    coeff j (coeff i (translate f)) = (i + j).choose i * coeff (i + j) f := by
  induction i generalizing j f with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ i ih =>
    induction j generalizing f with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, ← coeff_map, map_constantCoeff_translate]
      simp
    | succ j jh =>
      obtain ⟨g, a, rfl⟩ : ∃ g a, f = X * g + C a := ⟨_, _, eq_X_mul_shift_add_const f⟩
      rw [map_add, map_mul, translate_X, translate_C, add_mul]
      simp only [Nat.add_succ, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_C,
        Nat.succ_ne_zero, ↓reduceIte, add_zero]
      rw [ih, jh, show i + j.succ = i + 1 + j by omega, Nat.choose, Nat.cast_add, add_mul]

theorem reparam_X_pow {q : ℕ} (hq : q ≠ 0) (f : PowerSeries R) :
    reparam (X ^ q) f = expand q hq f :=
  (reparam_eq_subst (by simp [hq]) f).trans (expand_apply q hq f).symm

theorem coeff_reparam_X_pow {q : ℕ} (hq : q ≠ 0) (f : PowerSeries R) (m : ℕ) :
    coeff m (reparam (X ^ q) f) = if q ∣ m then coeff (m / q) f else 0 := by
  rw [reparam_X_pow hq, coeff_expand]

theorem reparam_X_pow_injective {q : ℕ} (hq : q ≠ 0) :
    Function.Injective (reparam (X ^ q : PowerSeries R)) := by
  intro f g h
  rw [reparam_X_pow hq, reparam_X_pow hq] at h
  exact ext fun n => by simpa using congrArg (coeff (q * n)) h

public instance (p : ℕ) [CharP R p] : CharP (PowerSeries R) p := by
  constructor
  intro n
  rw [← map_natCast (C (R := R)), map_eq_zero_iff _ C_injective, CharP.cast_eq_zero_iff R p]

variable (p : ℕ) [Fact p.Prime] [CharP R p]

theorem reparam_map_iterateFrobenius (n : ℕ) (f : PowerSeries R) :
    reparam (X ^ (p ^ n)) (map (iterateFrobenius R p n) f) = f ^ (p ^ n) := by
  have hp : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : (reparam (X ^ (p ^ n))).comp (map (iterateFrobenius R p n)) =
      iterateFrobenius (PowerSeries R) p n := by
    have hx := reparam_X (x := (X : PowerSeries R) ^ (p ^ n)) (by simp [zero_pow hp])
    apply hom_ext_of_constantCoeff <;> simp [iterateFrobenius_def, hx, zero_pow hp]
  exact DFunLike.congr_fun this f

end OAI.RingTheory.PowerSeries
end


-- === MODULE OAI.RingTheory.PowerSeries.Polynomial ===
section

section

noncomputable section

namespace OAI.RingTheory.PowerSeries

open _root_.PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

public def polynomialSubring : Subring (PowerSeries R) :=
  Polynomial.coeToPowerSeries.ringHom.range

public def IsPolynomial (f : PowerSeries R) : Prop := ∃ p : Polynomial R, (p : PowerSeries R) = f

theorem mem_polynomialSubring {f : PowerSeries R} : f ∈ polynomialSubring ↔ IsPolynomial f := .rfl

theorem isPolynomial_iff {f : PowerSeries R} :
    IsPolynomial f ↔ ∃ p : Polynomial R, (p : PowerSeries R) = f := .rfl

theorem isPolynomial_coe (p : Polynomial R) : IsPolynomial (p : PowerSeries R) := ⟨p, rfl⟩

theorem isPolynomial_C (a : R) : IsPolynomial (C a) := ⟨_, Polynomial.coe_C _⟩

theorem isPolynomial_X : IsPolynomial (X : PowerSeries R) := ⟨_, Polynomial.coe_X⟩

theorem IsPolynomial.add {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f + g) :=
  polynomialSubring.add_mem hf hg

theorem IsPolynomial.mul {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f * g) :=
  polynomialSubring.mul_mem hf hg

theorem IsPolynomial.sub {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f - g) :=
  polynomialSubring.sub_mem hf hg

theorem IsPolynomial.neg {f : PowerSeries R} (hf : IsPolynomial f) :
    IsPolynomial (-f) :=
  polynomialSubring.neg_mem hf

theorem IsPolynomial.pow {f : PowerSeries R} (hf : IsPolynomial f) (n : ℕ) :
    IsPolynomial (f ^ n) :=
  polynomialSubring.pow_mem hf n

theorem IsPolynomial.zero : IsPolynomial (0 : PowerSeries R) :=
  polynomialSubring.zero_mem

theorem IsPolynomial.one : IsPolynomial (1 : PowerSeries R) :=
  polynomialSubring.one_mem

theorem isPolynomial_iff_coeff {f : PowerSeries R} :
    IsPolynomial f ↔ ∃ n : ℕ, ∀ m ≥ n, coeff m f = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.natDegree + 1, fun _ h =>
      (Polynomial.coeff_coe ..).trans (Polynomial.coeff_eq_zero_of_natDegree_lt h)⟩
  · rintro ⟨n, h⟩
    refine ⟨trunc n f, ext fun m => ?_⟩
    rw [Polynomial.coeff_coe, coeff_trunc]
    exact ite_eq_left_iff.mpr (fun hm => (h m (le_of_not_gt hm)).symm)

theorem isPolynomial_iff_eventually {f : PowerSeries R} :
    IsPolynomial f ↔ ∀ᶠ n in Filter.atTop, coeff n f = 0 :=
  isPolynomial_iff_coeff.trans Filter.eventually_atTop.symm

theorem polynomialSubring_le {A : Subring (PowerSeries R)}
    (hC : ∀ a, C a ∈ A) (hX : X ∈ A) : polynomialSubring ≤ A := by
  intro f hf
  obtain ⟨p, rfl⟩ := mem_polynomialSubring.mp hf
  clear hf
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add]; exact A.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
    exact A.mul_mem (hC _) (A.pow_mem hX _)

theorem IsPolynomial.apply {f : PowerSeries R} (hf : IsPolynomial f)
    (φ : PowerSeries R →+* PowerSeries S) (hC : ∀ a, IsPolynomial (φ (C a)))
    (hX : IsPolynomial (φ X)) :
    IsPolynomial (φ f) :=
  polynomialSubring_le (A := polynomialSubring.comap φ) hC hX hf

theorem IsPolynomial.map {f : PowerSeries R} (hf : IsPolynomial f) (φ : R →+* S) :
    IsPolynomial (map φ f) :=
  hf.apply _ (by simpa only [map_C] using (fun a => isPolynomial_C (φ a)))
    (by rw [map_X]; exact isPolynomial_X)

theorem isPolynomial_map_iff {φ : R →+* S} (hφ : Function.Injective φ) (f) :
    IsPolynomial (map φ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, coeff_map, map_eq_zero_iff _ hφ]

theorem IsPolynomial.reparam {f x : PowerSeries R} (hf : IsPolynomial f)
    (hx : constantCoeff x = 0) (hp : IsPolynomial x) : IsPolynomial (reparam x f) :=
  hf.apply _ (by simp [isPolynomial_C]) (by rwa [reparam_X hx])

theorem IsPolynomial.translate {f : PowerSeries R} (hf : IsPolynomial f) :
    IsPolynomial (translate f) :=
  hf.apply _ (by simp [isPolynomial_C])
    (by rw [translate_X]; exact isPolynomial_X.add (isPolynomial_C _))

theorem isPolynomial_reparam_X_pow {q : ℕ} (hq : q ≠ 0) (f : PowerSeries R) :
    IsPolynomial (reparam (X ^ q) f) ↔ IsPolynomial f := by
  constructor
  · rw [isPolynomial_iff_coeff, isPolynomial_iff_coeff, reparam_X_pow hq]
    rintro ⟨n, h⟩
    refine ⟨n, fun m hm => ?_⟩
    rw [← coeff_expand_mul q hq]
    exact h _ (hm.trans (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hq)))
  · intro h
    exact h.reparam (by simp [hq]) (isPolynomial_X.pow q)

public def HasDegreeLE (f : R⟦X⟧) (d : ℕ) : Prop :=
  ∀ i : ℕ, d < i → coeff i f = 0

variable {f g : R⟦X⟧} {d e : ℕ}

theorem hasDegreeLE_coe {p : Polynomial R} : HasDegreeLE (p : R⟦X⟧) d ↔ p.natDegree ≤ d := by
  simp only [HasDegreeLE, Polynomial.coeff_coe, Polynomial.natDegree_le_iff_coeff_eq_zero]

namespace HasDegreeLE

theorem isPolynomial (h : HasDegreeLE f d) : IsPolynomial f :=
  isPolynomial_iff_coeff.mpr ⟨d + 1, h⟩

theorem exists_polynomial (h : HasDegreeLE f d) : ∃ p : Polynomial R, p.natDegree ≤ d ∧ ↑p = f := by
  obtain ⟨p, rfl⟩ := h.isPolynomial
  exact ⟨p, hasDegreeLE_coe.mp h, rfl⟩

theorem mono (h : HasDegreeLE f d) (hle : d ≤ e) : HasDegreeLE f e :=
  fun i hi => h i (lt_of_le_of_lt hle hi)

theorem zero : HasDegreeLE (0 : R⟦X⟧) d :=
  fun _ _ => map_zero _

theorem add (hf : HasDegreeLE f d) (hg : HasDegreeLE g d) : HasDegreeLE (f + g) d :=
  fun i h => by rw [map_add, hf i h, hg i h, add_zero]

theorem sub (hf : HasDegreeLE f d) (hg : HasDegreeLE g d) : HasDegreeLE (f - g) d :=
  fun i h => by rw [map_sub, hf i h, hg i h, sub_zero]

theorem sum {ι : Type*} {s : Finset ι} {v : ι → R⟦X⟧}
    (h : ∀ i ∈ s, HasDegreeLE (v i) d) : HasDegreeLE (∑ i ∈ s, v i) d :=
  fun _ hi => by rw [map_sum]; exact Finset.sum_eq_zero fun i hi' => h i hi' _ hi

theorem one : HasDegreeLE (1 : R⟦X⟧) d :=
  fun _ h => by rw [coeff_one, if_neg (by omega)]

theorem mul (hf : HasDegreeLE f d) (hg : HasDegreeLE g e) : HasDegreeLE (f * g) (d + e) := by
  obtain ⟨a, ha, rfl⟩ := hf.exists_polynomial
  obtain ⟨b, hb, rfl⟩ := hg.exists_polynomial
  rw [← Polynomial.coe_mul, hasDegreeLE_coe]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)

theorem pow (hf : HasDegreeLE f d) (n : ℕ) : HasDegreeLE (f ^ n) (d * n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact ih.mul hf

theorem map (hf : HasDegreeLE f d) (φ : R →+* S) : HasDegreeLE (map φ f) d :=
  fun i h => by rw [coeff_map, hf i h, map_zero]

theorem reparam (hf : HasDegreeLE f d) (h₀ : constantCoeff g = 0) (hg : HasDegreeLE g e) :
    HasDegreeLE (reparam g f) (d * e) := by
  intro i hi
  rw [coeff_reparam h₀]
  apply Finset.sum_eq_zero
  intro j _
  rcases le_or_gt j d with h | h
  · rw [hg.pow j i, mul_zero]
    rw [Nat.mul_comm e j]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h) hi
  · rw [hf j h, zero_mul]

theorem C (a : R) : HasDegreeLE (C a) d :=
  fun i h => by rw [coeff_C, if_neg (by omega)]

theorem X : HasDegreeLE (X : R⟦X⟧) 1 :=
  fun i h => by rw [coeff_X, if_neg (by omega)]

end HasDegreeLE

theorem IsPolynomial.exists_hasDegreeLE (hf : IsPolynomial f) : ∃ d, HasDegreeLE f d := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨_, hasDegreeLE_coe.mpr le_rfl⟩

theorem exists_hasDegreeLE {ι : Type*} [Finite ι] {v : ι → R⟦X⟧} (h : ∀ i, IsPolynomial (v i)) :
    ∃ d, ∀ i, HasDegreeLE (v i) d := by
  cases nonempty_fintype ι
  choose d hd using fun i => (h i).exists_hasDegreeLE
  exact ⟨Finset.univ.sup d, fun i => (hd i).mono (Finset.le_sup (Finset.mem_univ i))⟩

end OAI.RingTheory.PowerSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.BoundedSeries.Substitution ===
section

section

noncomputable section

open OAI.RingTheory
namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem coeff_X_pow (i j : ℕ) :
    coeff i ((X : BoundedSeries R)^j) = if i = j then 1 else 0 := by
  rw [← coeff_toPowerSeries, map_pow, toPowerSeries_X, PowerSeries.coeff_X_pow]

theorem coeff_succ_X_mul (n : ℕ) (f : BoundedSeries R) :
    coeff (n+1) (X * f) = coeff n f := by
  rw [← coeff_toPowerSeries, map_mul, toPowerSeries_X, PowerSeries.coeff_succ_X_mul]; rfl

public def tail (f : BoundedSeries R) : BoundedSeries R :=
  ofCoeff (fun n => coeff (n+1) f) ⟨_, fun _ => norm_coeff_le ..⟩

@[simp] theorem coeff_tail (f : BoundedSeries R) (n) : coeff n (tail f) = coeff (n+1) f :=
  coeff_ofCoeff ..

theorem tail_norm_le (f : BoundedSeries R) : ‖tail f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr (by simp only [coeff_tail]; exact fun _ => norm_coeff_le ..)

theorem eq_X_mul_tail_add_C (f : BoundedSeries R) :
    f = X * tail f + C (constantCoeff f) := by
  apply toPowerSeries_injective
  simpa [tail] using PowerSeries.eq_X_mul_shift_add_const (toPowerSeries f)

theorem adicallySeparated {x : BoundedSeries R} (h : PowerSeries.AdicallySeparated (constantCoeff x)) :
    PowerSeries.AdicallySeparated x := by
  intro z hz
  apply toPowerSeries_injective
  rw [map_zero]
  apply PowerSeries.adicallySeparated_powerSeries (x := toPowerSeries x) h
  exact fun n => by simpa using map_dvd toPowerSeries (hz n)

theorem adicallySeparated_of_constantCoeff {x : BoundedSeries R} (h : constantCoeff x = 0) :
    PowerSeries.AdicallySeparated x :=
  adicallySeparated (h.symm ▸ PowerSeries.adicallySeparated_zero)

theorem ringHom_ext_adicallySeparated {A : Type*} [CommRing A] {f g : BoundedSeries R →+* A}
    (h : PowerSeries.AdicallySeparated (f X))
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  PowerSeries.hom_ext_of_adic_expansion _ _ (fun z => ⟨_, _, eq_X_mul_tail_add_C z⟩) h hc hx

theorem ringHom_ext_of_constantCoeff {f g : BoundedSeries R →+* BoundedSeries S}
    (h : constantCoeff (f X) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  ringHom_ext_adicallySeparated (adicallySeparated_of_constantCoeff h) hc hx

theorem ringHom_ext_of_constantCoeff₂ {f g : BoundedSeries R →+* BoundedSeries (BoundedSeries S)}
    (h : constantCoeff (constantCoeff (f X)) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  ringHom_ext_adicallySeparated (adicallySeparated (adicallySeparated_of_constantCoeff h)) hc hx

theorem hom_ext_of_constantCoeff {f g : ContractiveHom (BoundedSeries R) (BoundedSeries S)}
    (h : constantCoeff (f X) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g := by
  have : f.toRingHom = g.toRingHom := ringHom_ext_of_constantCoeff h hc hx
  apply ContractiveHom.ext; intro x; change f.toRingHom x = g.toRingHom x; rw [this]

theorem hom_ext_of_constantCoeff₂ {f g : ContractiveHom (BoundedSeries R) (BoundedSeries (BoundedSeries S))}
    (h : constantCoeff (constantCoeff (f X)) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g := by
  have : f.toRingHom = g.toRingHom := ringHom_ext_of_constantCoeff₂ h hc hx
  apply ContractiveHom.ext; intro x; change f.toRingHom x = g.toRingHom x; rw [this]

omit [IsUltrametricDist S] in
private theorem norm_mul_pow_le {y : S} (hy : ‖y‖ ≤ 1) (a : S) (i : ℕ) :
    ‖a*y^i‖ ≤ ‖a‖ := by
  induction i with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ, ← mul_assoc]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)

open Classical in

public def reparam₂ (φ : ContractiveHom R (BoundedSeries S)) (x : BoundedSeries S) :
    ContractiveHom (BoundedSeries R) (BoundedSeries S) :=
  if hx : constantCoeff x = 0 ∧ ‖x‖ ≤ 1 then
    mkHom ((PowerSeries.reparam₂ (toPowerSeries.comp φ.toRingHom)
      (toPowerSeries x)).comp toPowerSeries) (by
      intro f n
      rw [RingHom.comp_apply, PowerSeries.coeff_reparam₂ _ (show
        PowerSeries.constantCoeff (toPowerSeries x) = 0 from hx.1)]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      intro i _
      rw [coeff_toPowerSeries, RingHom.comp_apply, ← map_pow, ← map_mul, coeff_toPowerSeries]
      exact (norm_coeff_le ..).trans ((norm_mul_pow_le hx.2 _ i).trans
        ((φ.norm_le _).trans (norm_coeff_le ..))))
  else φ.comp constantCoeff

@[simp] theorem reparam₂_C (φ : ContractiveHom R (BoundedSeries S)) (x) (a) :
    reparam₂ φ x (C a) = φ a := by
  apply toPowerSeries_injective
  unfold reparam₂
  split <;> simp

theorem toPowerSeries_reparam₂ (φ : ContractiveHom R (BoundedSeries S)) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    toPowerSeries (reparam₂ φ x f) =
      PowerSeries.reparam₂ (toPowerSeries.comp φ.toRingHom) (toPowerSeries x) (toPowerSeries f) := by
  rw [reparam₂, dif_pos ⟨hx,hx'⟩]; rfl

theorem reparam₂_X (φ : ContractiveHom R (BoundedSeries S)) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) :
    reparam₂ φ x X = x := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam₂ φ hx hx', toPowerSeries_X, PowerSeries.reparam₂_X]
  exact hx

theorem coeff_reparam₂ (φ : ContractiveHom R (BoundedSeries S)) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) (n) :
    coeff n (reparam₂ φ x f) =
      ∑ i ∈ Finset.range (n+1), coeff n (φ (coeff i f) * x^i) := by
  rw [← coeff_toPowerSeries, toPowerSeries_reparam₂ φ hx hx', PowerSeries.coeff_reparam₂]
  · simp only [RingHom.comp_apply, ← map_pow toPowerSeries, ← map_mul toPowerSeries,
      coeff_toPowerSeries]
    rfl
  · exact hx

@[simp] theorem constantCoeff_reparam₂ (φ : ContractiveHom R (BoundedSeries S)) (x) (f) :
    constantCoeff (reparam₂ φ x f) = constantCoeff (φ (constantCoeff f)) := by
  rw [← constantCoeff_toPowerSeries]
  unfold reparam₂
  split <;> simp

public def reparam (x : BoundedSeries R) : ContractiveHom (BoundedSeries R) (BoundedSeries R) :=
  reparam₂ C x

@[simp] theorem reparam_C (x : BoundedSeries R) (a) : reparam x (C a) = C a :=
  reparam₂_C ..

theorem reparam_X {x : BoundedSeries R} (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) :
    reparam x X = x :=
  reparam₂_X _ hx hx'

@[simp] theorem constantCoeff_reparam (x f : BoundedSeries R) :
    constantCoeff (reparam x f) = constantCoeff f := by simp [reparam]

theorem toPowerSeries_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    toPowerSeries (reparam x f) = PowerSeries.reparam (toPowerSeries x) (toPowerSeries f) :=
  toPowerSeries_reparam₂ C hx hx' f

theorem coeff_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) (n) :
    coeff n (reparam x f) =
      ∑ i ∈ Finset.range (n+1), coeff i f * coeff n (x^i) := by
  simp [reparam, coeff_reparam₂ _ hx hx']

@[simp] theorem reparam_id [NormOneLeOne R] :
    reparam (X : BoundedSeries R) = ContractiveHom.id _ := by
  apply hom_ext_of_constantCoeff <;> simp [reparam_X, norm_X_le]

theorem map_reparam (φ : ContractiveHom R S) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    map φ (reparam x f) = reparam (map φ x) (map φ f) := by
  have hmx : constantCoeff (map φ x) = 0 := by simp [hx]
  have : (map φ).comp (reparam x) = (reparam (map φ x)).comp (map φ) := by
    apply hom_ext_of_constantCoeff <;>
      simp [reparam_X hx hx', reparam_X hmx (((map φ).norm_le _).trans hx'), hx]
  exact DFunLike.congr_fun this f

theorem reparam_reparam (x : BoundedSeries R) {y}
    (hy : constantCoeff y = 0) (hy' : ‖y‖ ≤ 1) (f) :
    reparam x (reparam y f) = reparam (reparam x y) f := by
  have h : constantCoeff (reparam x y) = 0 := by simp [hy]
  have : (reparam x).comp (reparam y) = reparam (reparam x y) := by
    apply hom_ext_of_constantCoeff <;>
      simp [reparam_X hy hy', reparam_X h (((reparam x).norm_le _).trans hy'), hy]
  exact DFunLike.congr_fun this f

theorem toPowerSeries_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    toPowerSeries (reparam (X^q) f) = PowerSeries.expand q hq (toPowerSeries f) := by
  rw [toPowerSeries_reparam, map_pow, toPowerSeries_X, PowerSeries.reparam_X_pow hq]
  · simp [hq]
  · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hq)).trans
      (pow_le_one₀ (norm_nonneg _) norm_X_le)

theorem coeff_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) (m : ℕ) :
    coeff m (reparam (X^q) f) = if q ∣ m then coeff (m/q) f else 0 := by
  rw [← coeff_toPowerSeries, toPowerSeries_reparam_X_pow hq, PowerSeries.coeff_expand,
    coeff_toPowerSeries]

theorem norm_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    ‖reparam (X^q) f‖ = ‖f‖ := by
  refine le_antisymm ((reparam _).norm_le _) (norm_le_iff.mpr fun n => ?_)
  simpa [coeff_reparam_X_pow hq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)] using
    norm_coeff_le (reparam (X^q) f) (q*n)

public structure IsReversible (x : BoundedSeries R) : Prop where
  constantCoeff_eq : constantCoeff x = 0
  norm_le : ‖x‖ ≤ 1
  linear : ∃ y : R, ‖y‖ ≤ 1 ∧ coeff 1 x * y = 1

theorem isReversible_of_norm {K : Type*} [NormedField K] [IsUltrametricDist K] {x : BoundedSeries K}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (hu : ‖coeff 1 x‖ = 1) : IsReversible x :=
  ⟨hx, hx', (coeff 1 x)⁻¹, by simp [hu],
    mul_inv_cancel₀ (norm_pos_iff.mp (hu.symm ▸ one_pos))⟩

theorem IsReversible.isUnit {x : BoundedSeries R} (h : IsReversible x) : IsUnit (coeff 1 x) := by
  obtain ⟨y,_,hy⟩ := h.linear
  exact .of_mul_eq_one y hy

theorem IsReversible.map {x : BoundedSeries R} (h : IsReversible x) (φ : ContractiveHom R S) :
    IsReversible (map φ x) := by
  obtain ⟨y,hy,hxy⟩ := h.linear
  exact ⟨by simp [h.constantCoeff_eq], ((BoundedSeries.map φ).norm_le _).trans h.norm_le, φ y,
    (φ.norm_le _).trans hy, by simp [← map_mul, hxy]⟩

section
variable [NormOneLeOne R]

open Classical in

public def compInverse (x : BoundedSeries R) : BoundedSeries R :=
  if h : IsReversible x then
    (ballEquiv.symm (PowerSeries.compInverse (ballEquiv ⟨x,h.norm_le⟩))).val
  else 0

theorem norm_compInverse_le (x : BoundedSeries R) : ‖compInverse x‖ ≤ 1 := by
  unfold compInverse
  split
  · exact UnitBall.norm_le _
  simp

@[simp] theorem constantCoeff_compInverse (x : BoundedSeries R) :
    constantCoeff (compInverse x) = 0 := by
  rw [← constantCoeff_toPowerSeries]
  unfold compInverse
  split <;> simp

variable {x : BoundedSeries R} (h : IsReversible x)
include h

theorem toPowerSeries_compInverse : toPowerSeries (compInverse x) = PowerSeries.compInverse
    (toPowerSeries x) := by
  rw [compInverse, dif_pos h, toPowerSeries_ballEquiv_symm, PowerSeries.map_compInverse]
  · rfl
  · exact UnitBall.ext h.constantCoeff_eq
  · obtain ⟨y,hy,hxy⟩ := h.linear
    exact IsUnit.of_mul_eq_one ⟨y,hy⟩ (UnitBall.ext hxy)

theorem reparam_compInverse_left : reparam x (compInverse x) = X := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam h.constantCoeff_eq h.norm_le, toPowerSeries_compInverse h]
  exact PowerSeries.reparam_compInverse_left (x := toPowerSeries x) h.constantCoeff_eq h.isUnit

theorem reparam_compInverse_right : reparam (compInverse x) x = X := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam (constantCoeff_compInverse _) (norm_compInverse_le _),
    toPowerSeries_compInverse h]
  exact PowerSeries.reparam_compInverse_right (x := toPowerSeries x) h.constantCoeff_eq h.isUnit

theorem reparam_compInverse_leftInverse :
    Function.LeftInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ h.constantCoeff_eq h.norm_le, reparam_compInverse_right h, reparam_id]
  rfl

theorem reparam_compInverse_rightInverse :
    Function.RightInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ (constantCoeff_compInverse _) (norm_compInverse_le _),
    reparam_compInverse_left h, reparam_id]
  rfl

theorem norm_reparam (f) : ‖reparam x f‖ = ‖f‖ := by
  apply le_antisymm ((reparam _).norm_le _)
  simpa only [reparam_compInverse_leftInverse h f] using (reparam (compInverse x)).norm_le (reparam x f)

theorem map_compInverse [NormOneLeOne S] (φ : ContractiveHom R S) :
    map φ (compInverse x) = compInverse (map φ x) := by
  apply (reparam_compInverse_leftInverse (h.map φ)).injective
  rw [← map_reparam φ h.constantCoeff_eq h.norm_le, reparam_compInverse_left h,
    reparam_compInverse_left (h.map φ), map_X]

end

public def toPowerSeries₂ :
    BoundedSeries (BoundedSeries R) →+* PowerSeries (PowerSeries R) :=
  (PowerSeries.map toPowerSeries).comp toPowerSeries

@[simp] theorem coeff_toPowerSeries₂ (i) (f : BoundedSeries (BoundedSeries R)) :
    PowerSeries.coeff i (toPowerSeries₂ f) = toPowerSeries (coeff i f) := rfl

theorem toPowerSeries₂_injective :
    Function.Injective (toPowerSeries₂ (R := R)) := by
  intro x y h
  exact ext fun i => toPowerSeries_injective
    (show PowerSeries.coeff i (toPowerSeries₂ x) = _ from congrArg _ h)

@[simp] theorem toPowerSeries₂_C (a : BoundedSeries R) :
    toPowerSeries₂ (C a) = PowerSeries.C (toPowerSeries a) := by simp [toPowerSeries₂]

@[simp] theorem toPowerSeries₂_X :
    toPowerSeries₂ (R := R) X = PowerSeries.X := by simp [toPowerSeries₂]

theorem lift_translate :
    ∃ φ : ContractiveHom (BoundedSeries R) (BoundedSeries (BoundedSeries R)), ∀ f,
      toPowerSeries₂ (φ f) = PowerSeries.translate (toPowerSeries f) := by
  have (f : BoundedSeries R) :
      ∃ g, toPowerSeries₂ g = PowerSeries.translate (toPowerSeries f) ∧ ‖g‖ ≤ ‖f‖ := by
    let s i := PowerSeries.coeff i (PowerSeries.translate (toPowerSeries f))
    have hs i j : ‖PowerSeries.coeff j (s i)‖ ≤ ‖f‖ := by
      rw [PowerSeries.coeff_coeff_translate, ← nsmul_eq_mul, coeff_toPowerSeries]
      exact (IsUltrametricDist.norm_nsmul_le ..).trans (norm_coeff_le ..)
    let a i := ofPowerSeries (s i) ⟨_, hs i⟩
    have ha i : ‖a i‖ ≤ ‖f‖ := norm_le_iff.mpr (hs i)
    refine ⟨ofCoeff a ⟨_,ha⟩, PowerSeries.ext fun i => ?_, norm_le_iff.mpr fun i => ?_⟩
    · rw [coeff_toPowerSeries₂, coeff_ofCoeff]; rfl
    · rw [coeff_ofCoeff]; exact ha i
  choose g hg hn using this
  refine ⟨{ toFun := g
            norm_le' := hn
            map_one' := ?_
            map_zero' := ?_
            map_add' := fun _ _ => ?_
            map_mul' := fun _ _ => ?_ }, hg⟩
  all_goals apply toPowerSeries₂_injective; simp [hg]

public def translate : ContractiveHom (BoundedSeries R) (BoundedSeries (BoundedSeries R)) :=
  lift_translate.choose

@[simp] theorem toPowerSeries₂_translate (f : BoundedSeries R) :
    toPowerSeries₂ (translate f) = PowerSeries.translate (toPowerSeries f) :=
  lift_translate.choose_spec f

theorem coeff_coeff_translate (f : BoundedSeries R) (i j : ℕ) :
    coeff j (coeff i (translate f)) = (i+j).choose i * coeff (i+j) f := by
  rw [← coeff_toPowerSeries, ← coeff_toPowerSeries₂, toPowerSeries₂_translate,
    PowerSeries.coeff_coeff_translate, coeff_toPowerSeries]

@[simp] theorem translate_C (a : R) : translate (C a) = C (C a) := by
  apply toPowerSeries₂_injective; simp

@[simp] theorem translate_X : translate (X : BoundedSeries R) = X + C X := by
  apply toPowerSeries₂_injective; simp

@[simp] theorem constantCoeff_translate (f : BoundedSeries R) :
    constantCoeff (translate f) = f := by
  have : constantCoeff.comp translate = ContractiveHom.id (BoundedSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

@[simp] theorem map_constantCoeff_translate (f : BoundedSeries R) :
    map constantCoeff (translate f) = f := by
  have : (map constantCoeff).comp translate = ContractiveHom.id (BoundedSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

theorem map_translate (φ : ContractiveHom R S) (f : BoundedSeries R) :
    map (map φ) (translate f) = translate (map φ f) := by
  have : (map (map φ)).comp translate = translate.comp (map φ) := by
    apply hom_ext_of_constantCoeff₂ <;> simp
  exact DFunLike.congr_fun this f

@[simp] theorem norm_translate (f : BoundedSeries R) : ‖translate f‖ = ‖f‖ :=
  le_antisymm (translate.norm_le _) (by simpa using constantCoeff.norm_le (translate f))

end OAI.Analysis.Nonarchimedean.BoundedSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.ContractiveHom.Metric ===
section

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean.ContractiveHom

variable {R S T A : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [NormedRing A]

public def toNormedAddGroupHom (f : ContractiveHom R S) : NormedAddGroupHom R S :=
  .ofLipschitz f.toAddMonoidHom f.lipschitz

@[simp] theorem coe_toNormedAddGroupHom (f : ContractiveHom R S) : ⇑f.toNormedAddGroupHom = f :=
  rfl

public instance : PseudoMetricSpace (ContractiveHom R S) :=
  .induced toNormedAddGroupHom inferInstance

theorem dist_def (f g : ContractiveHom R S) :
    dist f g = ‖f.toNormedAddGroupHom - g.toNormedAddGroupHom‖ :=
  dist_eq_norm_sub f.toNormedAddGroupHom g.toNormedAddGroupHom

theorem dist_le_iff {f g : ContractiveHom R S} {d : ℝ} (hd : 0 ≤ d) :
    dist f g ≤ d ↔ ∀ x : R, ‖f x - g x‖ ≤ d * ‖x‖ := by
  rw [dist_def]
  exact ⟨NormedAddGroupHom.le_of_opNorm_le _,
    (f.toNormedAddGroupHom - g.toNormedAddGroupHom).opNorm_le_bound hd⟩

protected theorem norm_sub_le (f g : ContractiveHom R S) (x : R) :
    ‖f x - g x‖ ≤ dist f g * ‖x‖ :=
  (dist_le_iff dist_nonneg).mp le_rfl x

theorem dist_apply_le (f g : ContractiveHom R S) (x : R) :
    dist (f x) (g x) ≤ dist f g * ‖x‖ := by
  rw [dist_eq_norm_sub]; exact f.norm_sub_le g x

theorem dist_le_iff_dist_apply_le {f g : ContractiveHom R S} {d : ℝ} (hd : 0 ≤ d) :
    dist f g ≤ d ↔ ∀ x : R, dist (f x) (g x) ≤ d * ‖x‖ := by
  simp only [dist_le_iff hd, dist_eq_norm_sub]

public instance : MetricSpace (ContractiveHom R A) :=
  ⟨fun {f g} h => ext fun x => by simpa [h] using f.dist_apply_le g x⟩

theorem lipschitz_eval (x : R) : LipschitzWith ‖x‖₊ (fun f : ContractiveHom R S => f x) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [mul_comm]; exact f.dist_apply_le g x

open Filter Topology

public instance : ContinuousEval (ContractiveHom R S) R S where
  continuous_eval := by
    refine continuous_iff_continuousAt.mpr fun fx => ?_
    have h : Tendsto (fun p => p.1 fx.2) (𝓝 fx) (𝓝 (fx.1 fx.2)) :=
      ((lipschitz_eval fx.2).continuous.comp continuous_fst).tendsto fx
    have h' : Tendsto (fun p => dist fx.2 p.2) (𝓝 fx) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := fx.2)).dist (continuous_snd.tendsto fx)
    exact h.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => dist_nonneg) (fun p => p.1.dist_le ..))

public def ofTendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ContractiveHom R A}
    (g : R → A) (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) : ContractiveHom R A where
  toFun := g
  map_one' := tendsto_nhds_unique (h 1) (by simp)
  map_mul' x y := tendsto_nhds_unique (h _) (by simpa using (h x).mul (h y))
  map_zero' := tendsto_nhds_unique (h 0) (by simp)
  map_add' x y := tendsto_nhds_unique (h _) (by simpa using (h x).add (h y))
  norm_le' x := le_of_tendsto' (h x).norm fun i => (f i).norm_le x

@[simp] theorem coe_ofTendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ContractiveHom R A}
    (g : R → A) (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) : ⇑(ofTendsto g h) = g :=
  rfl

public instance [CompleteSpace A] : CompleteSpace (ContractiveHom R A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  have (x : R) : ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete ((lipschitz_eval x).uniformContinuous.comp_cauchySeq hf)
  choose g hg using this
  refine ⟨ofTendsto g hg, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf _ (half_pos he)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine (dist_le_iff_dist_apply_le (half_pos he).le).mpr fun x => ?_
  refine le_of_tendsto (tendsto_const_nhds.dist (hg x)) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (dist_le_iff_dist_apply_le (half_pos he).le).mp (hN n hn m hm).le x

public instance [IsUltrametricDist S] : IsUltrametricDist (ContractiveHom R S) where
  dist_triangle_max f g h := (dist_le_iff_dist_apply_le (by positivity)).mpr fun x =>
    (IsUltrametricDist.dist_triangle_max _ (g x) _).trans (max_le
      ((dist_le_iff_dist_apply_le (by positivity)).mp (le_max_left ..) x)
      ((dist_le_iff_dist_apply_le (by positivity)).mp (le_max_right ..) x))

theorem dist_le_one [IsUltrametricDist S] (f g : ContractiveHom R S) : dist f g ≤ 1 := by
  refine (dist_le_iff_dist_apply_le zero_le_one).mpr fun x => ?_
  rw [one_mul]
  refine (IsUltrametricDist.dist_triangle_max _ 0 _).trans ?_
  simpa using max_le (f.norm_le x) (g.norm_le x)

theorem dist_postcomp_le (h : ContractiveHom S T) (f g : ContractiveHom R S) :
    dist (h.comp f) (h.comp g) ≤ dist f g :=
  (dist_le_iff_dist_apply_le dist_nonneg).mpr fun x => (h.dist_le ..).trans (f.dist_apply_le g x)

theorem dist_precomp_le (h : ContractiveHom R S) (f g : ContractiveHom S T) :
    dist (f.comp h) (g.comp h) ≤ dist f g :=
  (dist_le_iff_dist_apply_le dist_nonneg).mpr fun x =>
    (f.dist_apply_le g (h x)).trans (mul_le_mul_of_nonneg_left (h.norm_le _) dist_nonneg)

theorem lipschitz_postcomp (h : ContractiveHom S T) :
    LipschitzWith 1 (fun f : ContractiveHom R S => h.comp f) :=
  LipschitzWith.mk_one h.dist_postcomp_le

theorem lipschitz_precomp (h : ContractiveHom R S) :
    LipschitzWith 1 (fun f : ContractiveHom S T => f.comp h) :=
  LipschitzWith.mk_one h.dist_precomp_le

theorem dist_comp_le [IsUltrametricDist T] (f g : ContractiveHom S T) (h k : ContractiveHom R S) :
    dist (f.comp h) (g.comp k) ≤ max (dist f g) (dist h k) :=
  (IsUltrametricDist.dist_triangle_max _ (g.comp h) _).trans
    (max_le_max (dist_precomp_le ..) (dist_postcomp_le ..))

theorem lipschitz_comp [IsUltrametricDist T] :
    LipschitzWith 1 (fun fg : (ContractiveHom S T) × (ContractiveHom R S) => fg.1.comp fg.2) :=
  LipschitzWith.mk_one fun _ _ => dist_comp_le ..

theorem dist_postcomp {h : ContractiveHom S T} (hi : Isometry h) (f g : ContractiveHom R S) :
    dist (h.comp f) (h.comp g) = dist f g := by
  refine (dist_postcomp_le ..).antisymm ((dist_le_iff_dist_apply_le dist_nonneg).mpr fun x => ?_)
  rw [← hi.dist_eq]
  exact (h.comp f).dist_apply_le (h.comp g) x

theorem dist_precomp {h : ContractiveHom R S} (hi : Isometry h) (hd : DenseRange h) (f g : ContractiveHom S T) :
    dist (f.comp h) (g.comp h) = dist f g := by
  refine (dist_precomp_le ..).antisymm ((dist_le_iff_dist_apply_le dist_nonneg).mpr ?_)
  intro y
  induction y using hd.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [(AddMonoidHomClass.isometry_iff_norm h).mp hi x]
    exact (f.comp h).dist_apply_le (g.comp h) x

theorem isometry_extension_operator [CompleteSpace A] :
    Isometry (fun f : ContractiveHom R A => f.extension) := by
  have e (f : ContractiveHom R A) : f.extension.comp (toCompletion R) = f := ext (by simp)
  refine Isometry.of_dist_eq fun f g => ?_
  rw [← dist_precomp isometry_toCompletion denseRange_toCompletion, e, e]

theorem isometry_completion_operator :
    Isometry (fun f : ContractiveHom R S => f.completion) :=
  isometry_extension_operator.comp (Isometry.of_dist_eq (dist_postcomp isometry_toCompletion))

end OAI.Analysis.Nonarchimedean.ContractiveHom
end


-- === MODULE OAI.Analysis.Nonarchimedean.BoundedSeries.Extension ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

open OAI.RingTheory
open Filter
open scoped Topology

public def extend [NormOneLeOne S] (φ : ContractiveHom R (BoundedSeries S)) :
    ContractiveHom (BoundedSeries R) (BoundedSeries S) :=
  reparam₂ φ X

section

variable [NormOneLeOne S] (φ ψ : ContractiveHom R (BoundedSeries S))

@[simp] theorem extend_C (a) : extend φ (C a) = φ a := reparam₂_C ..

@[simp] theorem extend_X : extend φ X = X :=
  reparam₂_X φ constantCoeff_X norm_X_le

@[simp] theorem constantCoeff_extend (f) :
    constantCoeff (extend φ f) = constantCoeff (φ (constantCoeff f)) :=
  constantCoeff_reparam₂ ..

@[simp] theorem extend_comp_C : (extend φ).comp C = φ :=
  ContractiveHom.ext (extend_C φ)

theorem extend_comp_C_of_X (F : ContractiveHom (BoundedSeries R) (BoundedSeries S)) (h : F X = X) :
    extend (F.comp C) = F := by
  apply hom_ext_of_constantCoeff <;> simp [h]

theorem coeff_extend (f) (n) :
    coeff n (extend φ f) =
      ∑ i ∈ Finset.range (n+1), coeff n (φ (coeff i f) * X^i) :=
  coeff_reparam₂ _ constantCoeff_X norm_X_le f n

theorem norm_X_pow_le (n : ℕ) : ‖(X : BoundedSeries S)^n‖ ≤ 1 := by
  cases n with
  | zero => rw [pow_zero]; exact norm_one_le
  | succ n =>
    exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) norm_X_le)

@[simp] theorem dist_extend : dist (extend φ) (extend ψ) = dist φ ψ := by
  apply le_antisymm
  · refine (ContractiveHom.dist_le_iff dist_nonneg).mpr fun f => norm_le_iff.mpr fun n => ?_
    rw [map_sub, coeff_extend, coeff_extend, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [← map_sub, ← sub_mul]
    refine (norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_X_pow_le i)).trans
      ((φ.norm_sub_le ψ _).trans (mul_le_mul_of_nonneg_left (norm_coeff_le ..) dist_nonneg))
  · simpa using ContractiveHom.dist_precomp_le C (extend φ) (extend ψ)

theorem dist_eq_comp_C {F G : ContractiveHom (BoundedSeries R) (BoundedSeries S)}
    (hf : F X = X) (hg : G X = X) :
    dist F G = dist (F.comp C) (G.comp C) := by
  rw [← dist_extend (F.comp C), extend_comp_C_of_X _ hf, extend_comp_C_of_X _ hg]

end

@[simp] theorem extend_id [NormOneLeOne R] :
    extend C = ContractiveHom.id (BoundedSeries R) := by
  apply hom_ext_of_constantCoeff <;> simp

section Inverse

variable (φ : ContractiveHom R (BoundedSeries R))

private def step (f : BoundedSeries R) : BoundedSeries R :=
  tail (f - φ (constantCoeff f))

private theorem norm_iter_step (n) (f) : ‖(step φ)^[n] f‖ ≤ ‖f‖ := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (step φ f)).trans ((tail_norm_le _).trans ?_)
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le le_rfl (by rw [norm_neg]; exact (φ.norm_le _).trans (constantCoeff.norm_le _)))

private def solve (f : BoundedSeries R) : BoundedSeries R :=
  ofCoeff (fun n => constantCoeff ((step φ)^[n] f))
    ⟨_, fun n => (constantCoeff.norm_le _).trans (norm_iter_step φ n f)⟩

private theorem coeff_solve (f) (n) :
    coeff n (solve φ f) = constantCoeff ((step φ)^[n] f) :=
  coeff_ofCoeff ..

private theorem norm_solve_le (f) : ‖solve φ f‖ ≤ ‖f‖ := by
  refine norm_le_iff.mpr fun n => ?_
  rw [coeff_solve]
  exact (constantCoeff.norm_le _).trans (norm_iter_step φ n f)

private theorem constantCoeff_solve (f) : constantCoeff (solve φ f) = constantCoeff f := by
  rw [← coeff_zero_eq, coeff_solve]; rfl

private theorem tail_solve (f) : tail (solve φ f) = solve φ (step φ f) :=
  ext (by simp [coeff_solve, Function.iterate_succ_apply])

variable [NormOneLeOne R] (h : ∀ a, constantCoeff (φ a) = a)
include h

private theorem step_extend (f) :
    step φ (extend φ f) = extend φ (tail f) := by
  rw [step, constantCoeff_extend, h]
  have : extend φ f - φ (constantCoeff f) = X * extend φ (tail f) := by
    nth_rw 1 [eq_X_mul_tail_add_C f]
    rw [map_add, map_mul, extend_C, extend_X, add_sub_cancel_right]
  rw [this]
  exact ext (by simp [coeff_succ_X_mul])

private theorem solve_extend (f) : solve φ (extend φ f) = f := by
  apply ext
  intro n
  induction n generalizing f with
  | zero => simp [coeff_zero_eq, constantCoeff_solve, h]
  | succ n ih =>
    rw [← coeff_tail, tail_solve, step_extend φ h, ih, coeff_tail]

private theorem extend_solve (f) : extend φ (solve φ f) = f := by
  apply ext
  intro n
  induction n generalizing f with
  | zero => simp [coeff_zero_eq, constantCoeff_solve, h]
  | succ n ih =>
    rw [eq_X_mul_tail_add_C (solve φ f), tail_solve, constantCoeff_solve,
      map_add, map_mul, extend_X, extend_C,
      map_add, coeff_succ_X_mul, ih, step, coeff_tail, map_sub, sub_add_cancel]

theorem bijective_extend : Function.Bijective (extend φ) :=
  ⟨Function.LeftInverse.injective (solve_extend φ h),
    Function.RightInverse.surjective (extend_solve φ h)⟩

theorem norm_extend (f) : ‖extend φ f‖ = ‖f‖ := by
  apply le_antisymm ((extend φ).norm_le _)
  simpa only [solve_extend φ h] using norm_solve_le φ (extend φ f)

theorem isometry_extend : Isometry (extend φ) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr (norm_extend φ h)

public def extendEquiv (h : ∀ a, constantCoeff (φ a) = a) : IsometricRingEquiv (BoundedSeries R) (BoundedSeries R) :=
  .ofBijective (extend φ) (bijective_extend φ h) (isometry_extend φ h)

@[simp] theorem extendEquiv_apply (f) : extendEquiv φ h f = extend φ f := rfl

@[simp] theorem extendEquiv_hom : (extendEquiv φ h).hom = extend φ := rfl

end Inverse

theorem exists_inverse_of_based [NormOneLeOne R] (F : ContractiveHom (BoundedSeries R) (BoundedSeries R))
    (h : ∀ a, constantCoeff (F (C a)) = a) (hx : F X = X) :
    ∃ G : ContractiveHom (BoundedSeries R) (BoundedSeries R), Function.LeftInverse G F ∧ Function.RightInverse G F := by
  let e := extendEquiv (F.comp C) h
  have he : e.hom = F := extend_comp_C_of_X F hx
  use e.symm.hom
  rw [← he]
  exact ⟨e.symm_apply_apply, e.apply_symm_apply⟩

end OAI.Analysis.Nonarchimedean.BoundedSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring ===
section

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

open OAI.RingTheory
open Filter
open scoped Topology

section Tate

public def ofPolynomial : Polynomial R →+* BoundedSeries R :=
  ofTate.toRingHom.comp (Tate.ofPolynomial 1).toRingHom

theorem ofPolynomial_eq (p : Polynomial R) : ofPolynomial p = ofTate (Tate.ofPolynomial _ p) := rfl

@[simp] theorem toPowerSeries_ofPolynomial (p : Polynomial R) :
    toPowerSeries (ofPolynomial p) = p := rfl

@[simp] theorem coeff_ofPolynomial (i : ℕ) (p : Polynomial R) :
    coeff i (ofPolynomial p) = p.coeff i :=
  Polynomial.coeff_coe ..

theorem constantCoeff_ofPolynomial (p : Polynomial R) :
    constantCoeff (ofPolynomial p) = p.coeff 0 := by
  rw [← coeff_zero_eq, coeff_ofPolynomial]

theorem ofPolynomial_injective : Function.Injective (ofPolynomial (R := R)) :=
  fun _ _ h => Polynomial.coe_injective R (congrArg toPowerSeries h)

@[simp] theorem ofPolynomial_C (a : R) : ofPolynomial (Polynomial.C a) = C a := by
  apply toPowerSeries_injective; simp

@[simp] theorem ofPolynomial_X : ofPolynomial Polynomial.X = (X : BoundedSeries R) := by
  apply toPowerSeries_injective; simp

@[simp] theorem ofPolynomial_monomial (i : ℕ) (a : R) :
    ofPolynomial (Polynomial.monomial i a) = monomial i a := by
  apply toPowerSeries_injective; simp

@[simp] theorem map_ofPolynomial (φ : ContractiveHom R S) (p : Polynomial R) :
    map φ (ofPolynomial p) = ofPolynomial (p.map φ.toRingHom) := ext (by simp)

theorem ofPolynomial_eq_aeval (p : Polynomial R) : ofPolynomial p = Polynomial.aeval X p := by
  have : ofPolynomial = (Polynomial.aeval (X : BoundedSeries R)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; rw [ofPolynomial_C]; simp; rfl
    · simp
  exact DFunLike.congr_fun this p

theorem hom_ofPolynomial {A : Type*} [CommRing A] (φ : BoundedSeries R →+* A) (p : Polynomial R) :
    φ (ofPolynomial p) = Polynomial.eval₂ (φ.comp C.toRingHom) (φ X) p := by
  have : φ.comp ofPolynomial = Polynomial.eval₂RingHom (φ.comp C.toRingHom) (φ X) := by
    apply Polynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun this p

theorem reparam_ofPolynomial {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (p : Polynomial R) :
    reparam x (ofPolynomial p) = Polynomial.aeval x p := by
  have : (reparam x).toRingHom.comp ofPolynomial = (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [reparam_X hx hx']
    intro; rfl
  exact DFunLike.congr_fun this p

public def polynomialSubring : Subring (BoundedSeries R) := ofPolynomial.range

public def IsPolynomial (f : BoundedSeries R) : Prop := ∃ p, ofPolynomial p = f

theorem mem_polynomialSubring {f : BoundedSeries R} : f ∈ polynomialSubring ↔ IsPolynomial f := .rfl

theorem isPolynomial_iff {f : BoundedSeries R} : IsPolynomial f ↔ ∃ p, ofPolynomial p = f := .rfl

@[simp] theorem isPolynomial_toPowerSeries {f : BoundedSeries R} :
    PowerSeries.IsPolynomial (toPowerSeries f) ↔ IsPolynomial f :=
  ⟨fun ⟨p,h⟩ => ⟨p,toPowerSeries_injective h⟩, by rintro ⟨p,rfl⟩; exact ⟨p,rfl⟩⟩

theorem isPolynomial_iff_coeff {f : BoundedSeries R} :
    IsPolynomial f ↔ ∃ n : ℕ, ∀ m ≥ n, coeff m f = 0 := by
  rw [← isPolynomial_toPowerSeries, PowerSeries.isPolynomial_iff_coeff]
  rfl

theorem isPolynomial_iff_eventually {f : BoundedSeries R} :
    IsPolynomial f ↔ ∀ᶠ n in atTop, coeff n f = 0 :=
  isPolynomial_iff_coeff.trans eventually_atTop.symm

theorem isPolynomial_ofPolynomial (p : Polynomial R) : IsPolynomial (ofPolynomial p) := ⟨p,rfl⟩
theorem isPolynomial_C (a : R) : IsPolynomial (C a) := ⟨_, ofPolynomial_C a⟩
theorem isPolynomial_X : IsPolynomial (X : BoundedSeries R) := ⟨_, ofPolynomial_X⟩

theorem IsPolynomial.add {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f + g) :=
  polynomialSubring.add_mem hf hg

theorem IsPolynomial.mul {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f * g) :=
  polynomialSubring.mul_mem hf hg

theorem IsPolynomial.sub {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f - g) :=
  polynomialSubring.sub_mem hf hg

theorem IsPolynomial.neg {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (-f) :=
  polynomialSubring.neg_mem hf

theorem IsPolynomial.pow {f : BoundedSeries R} (hf : IsPolynomial f) (n : ℕ) :
    IsPolynomial (f ^ n) :=
  polynomialSubring.pow_mem hf n

theorem IsPolynomial.zero : IsPolynomial (0 : BoundedSeries R) :=
  polynomialSubring.zero_mem

theorem IsPolynomial.one : IsPolynomial (1 : BoundedSeries R) :=
  polynomialSubring.one_mem

theorem polynomialSubring_le {A : Subring (BoundedSeries R)} (hC : ∀ a, C a ∈ A) (hX : X ∈ A) :
    polynomialSubring ≤ A := by
  intro f hf
  obtain ⟨p,rfl⟩ := mem_polynomialSubring.mp hf
  clear hf
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, ofPolynomial_C, map_pow, ofPolynomial_X]
    exact A.mul_mem (hC _) (A.pow_mem hX _)

theorem IsPolynomial.apply {f : BoundedSeries R} (hf : IsPolynomial f)
    (φ : BoundedSeries R →+* BoundedSeries S) (hC : ∀ a, IsPolynomial (φ (C a)))
    (hX : IsPolynomial (φ X)) :
    IsPolynomial (φ f) :=
  polynomialSubring_le (A := polynomialSubring.comap φ) hC hX hf

theorem IsPolynomial.map {f : BoundedSeries R} (hf : IsPolynomial f) (φ : ContractiveHom R S) :
    IsPolynomial (map φ f) := by
  obtain ⟨p,rfl⟩ := hf
  rw [map_ofPolynomial]
  exact isPolynomial_ofPolynomial _

theorem isPolynomial_map_iff {φ : ContractiveHom R S} (hφ : Function.Injective φ) (f) :
    IsPolynomial (map φ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, map_eq_zero_iff _ hφ]

theorem IsPolynomial.reparam {f x : BoundedSeries R} (hf : IsPolynomial f)
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hp : IsPolynomial x) : IsPolynomial (reparam x f) :=
  hf.apply (BoundedSeries.reparam x).toRingHom (by simp [isPolynomial_C])
    (by simpa [reparam_X hx hx'])

theorem IsPolynomial.translate {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (translate f) :=
  hf.apply BoundedSeries.translate.toRingHom (by simp [isPolynomial_C]) (by
    simp; exact isPolynomial_X.add (isPolynomial_C _))

theorem isPolynomial_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    IsPolynomial (reparam (X^q) f) ↔ IsPolynomial f := by
  rw [← isPolynomial_toPowerSeries, toPowerSeries_reparam_X_pow hq,
    ← PowerSeries.reparam_X_pow hq, PowerSeries.isPolynomial_reparam_X_pow hq, isPolynomial_toPowerSeries]

@[simp] theorem ofTate_C (a : R) : ofTate (Tate.C a) = C a := rfl

theorem norm_ofTate (f : Tate R 1) : ‖ofTate f‖ = ‖f‖ := MvBoundedSeries.norm_ofTate f

theorem isometry_ofTate : Isometry (ofTate (R := R)) := MvBoundedSeries.isometry_ofTate

public def tateSubring : Subring (BoundedSeries R) := ofTate.toRingHom.range

public def IsTate (f : BoundedSeries R) : Prop := ∃ g, ofTate g = f

theorem mem_tateSubring {f : BoundedSeries R} : f ∈ tateSubring ↔ IsTate f := .rfl

theorem isTate_iff {f : BoundedSeries R} : IsTate f ↔ ∃ g, ofTate g = f := .rfl

theorem IsPolynomial.isTate {f : BoundedSeries R} (hf : IsPolynomial f) : IsTate f := by
  obtain ⟨p,rfl⟩ := hf; exact ⟨_, (ofPolynomial_eq p).symm⟩

theorem polynomialSubring_le_tateSubring :
    polynomialSubring (R := R) ≤ tateSubring := fun _ => IsPolynomial.isTate

theorem isTate_ofTate (g : Tate R 1) : IsTate (ofTate g) := ⟨g,rfl⟩

theorem isTate_ofPolynomial (p : Polynomial R) :
    IsTate (ofPolynomial p) := (isPolynomial_ofPolynomial _).isTate
theorem isTate_C (a : R) : IsTate (C a) := (isPolynomial_C _).isTate
theorem isTate_X : IsTate (X : BoundedSeries R) := isPolynomial_X.isTate

theorem IsTate.add {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f + g) :=
  tateSubring.add_mem hf hg

theorem IsTate.mul {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f * g) :=
  tateSubring.mul_mem hf hg

theorem IsTate.sub {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f - g) :=
  tateSubring.sub_mem hf hg

theorem IsTate.neg {f : BoundedSeries R} (hf : IsTate f) :
    IsTate (-f) :=
  tateSubring.neg_mem hf

theorem IsTate.pow {f : BoundedSeries R} (hf : IsTate f) (n : ℕ) :
    IsTate (f ^ n) :=
  tateSubring.pow_mem hf n

theorem IsTate.zero : IsTate (0 : BoundedSeries R) :=
  tateSubring.zero_mem

theorem IsTate.one : IsTate (1 : BoundedSeries R) :=
  tateSubring.one_mem

theorem isTate_iff_norm {f : BoundedSeries R} :
    IsTate f ↔ Tendsto (fun n => ‖coeff n f‖) atTop (𝓝 0) := by
  constructor
  · rintro ⟨g,rfl⟩; simpa using Tate.tendsto_norm_coeff_mul_weight g
  · intro h
    exact ⟨Tate.ofPowerSeries (toPowerSeries f) (by simpa), rfl⟩

theorem isTate_iff_coeff {f : BoundedSeries R} :
    IsTate f ↔ Tendsto (fun n => coeff n f) atTop (𝓝 0) :=
  isTate_iff_norm.trans tendsto_zero_iff_norm_tendsto_zero.symm

theorem IsTate.norm_lt_iff {f : BoundedSeries R} (hf : IsTate f) {c : ℝ} :
    ‖f‖ < c ↔ ∀ n, ‖coeff n f‖ < c := by
  obtain ⟨g,rfl⟩ := hf
  rw [norm_ofTate, Tate.norm_lt_iff]
  simp

theorem IsTate.tail {f : BoundedSeries R} (hf : IsTate f) : IsTate (tail f) := by
  rw [isTate_iff_coeff] at hf ⊢
  simp only [coeff_tail]
  exact hf.comp (tendsto_add_atTop_nat 1)

theorem IsTate.approx {f : BoundedSeries R} (hf : IsTate f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist f (ofPolynomial p) < ε := by
  obtain ⟨g,rfl⟩ := hf
  obtain ⟨p,hp⟩ := Tate.denseRange_ofPolynomial.exists_dist_lt g hε
  exact ⟨p, by rw [ofPolynomial_eq, isometry_ofTate.dist_eq]; exact hp⟩

theorem isTate_iff_closure {f : BoundedSeries R} :
    IsTate f ↔ f ∈ closure (polynomialSubring (R := R) : Set (BoundedSeries R)) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨p,hp⟩ := h.approx hε
    exact ⟨_, isPolynomial_ofPolynomial _, hp⟩
  · intro h
    rw [isTate_iff_coeff, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g,hg,hfg⟩ := h _ hε
    rw [dist_eq_norm_sub] at hfg
    filter_upwards [isPolynomial_iff_eventually.mp hg] with n hn
    simpa [hn] using (norm_coeff_le _ n).trans_lt hfg

theorem tateSubring_eq_closure :
    (tateSubring (R := R) : Set (BoundedSeries R)) =
      closure (polynomialSubring (R := R) : Set (BoundedSeries R)) :=
  Set.ext (fun _ => isTate_iff_closure)

theorem isClosed_tateSubring : IsClosed (tateSubring (R := R) : Set (BoundedSeries R)) := by
  rw [tateSubring_eq_closure]; exact isClosed_closure

theorem tateSubring_le {A : Subring (BoundedSeries R)} (ha : IsClosed (A : Set (BoundedSeries R)))
    (hC : ∀ a, C a ∈ A) (hX : X ∈ A) : tateSubring ≤ A :=
  fun _ hf => closure_minimal (polynomialSubring_le hC hX) ha (isTate_iff_closure.mp hf)

theorem IsTate.apply_continuous {f : BoundedSeries R} (hf : IsTate f)
    (φ : BoundedSeries R →+* BoundedSeries S) (hc : Continuous φ)
    (hC : ∀ a, IsTate (φ (C a))) (hX : IsTate (φ X)) :
    IsTate (φ f) :=
  tateSubring_le (A := tateSubring.comap φ) (isClosed_tateSubring.preimage hc) hC hX hf

theorem IsTate.apply {f : BoundedSeries R} (hf : IsTate f)
    (φ : ContractiveHom (BoundedSeries R) (BoundedSeries S))
    (hC : ∀ a, IsTate (φ (C a))) (hX : IsTate (φ X)) :
    IsTate (φ f) :=
  hf.apply_continuous φ.toRingHom φ.continuous hC hX

theorem IsTate.map {f : BoundedSeries R} (hf : IsTate f) (φ : ContractiveHom R S) :
    IsTate (map φ f) :=
  hf.apply _ (by simp [isTate_C]) (by rw [map_X]; exact isTate_X)

theorem isTate_map_iff {φ : ContractiveHom R S} (hφ : Isometry φ) (f) :
    IsTate (map φ f) ↔ IsTate f := by
  simp [isTate_iff_norm, (AddMonoidHomClass.isometry_iff_norm _).mp hφ]

theorem IsTate.reparam {f x : BoundedSeries R} (hf : IsTate f)
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (ht : IsTate x) : IsTate (reparam x f) :=
  hf.apply _ (by simp [isTate_C]) (by rwa [reparam_X hx hx'])

theorem IsTate.translate {f : BoundedSeries R} (hf : IsTate f) : IsTate (translate f) :=
  hf.apply _ (by simp [isTate_C])
    (by rw [translate_X]; exact isTate_X.add (isTate_C _))

theorem isTate_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    IsTate (reparam (X^q) f) ↔ IsTate f := by
  constructor
  · rw [isTate_iff_coeff, isTate_iff_coeff]
    intro h
    have hm : Tendsto (fun n : ℕ => q*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hq)) tendsto_id
    simpa [Function.comp_def, coeff_reparam_X_pow hq,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)] using h.comp hm
  · intro h
    exact h.reparam (by simp [hq]) ((norm_pow_le' _ (Nat.pos_of_ne_zero hq)).trans
      (pow_le_one₀ (norm_nonneg _) norm_X_le)) (isTate_X.pow q)

theorem hom_ofTate [CompleteSpace S] (φ : ContractiveHom (BoundedSeries R) S) (hx : ‖φ X‖ ≤ 1)
    (f : Tate R 1) :
    φ (ofTate f) = Tate.eval₂ (φ.comp C) (φ X) hx f := by
  have : φ.comp ofTate = Tate.eval₂ (φ.comp C) (φ X) hx := by
    apply Tate.hom_ext <;> simp
  exact DFunLike.congr_fun this f

public def liftTateHom {A : Type*} [CommRing A] (φ : A →+* BoundedSeries R)
    (h : ∀ a, IsTate (φ a)) : A →+* Tate R 1 :=
  Tate.lift (toPowerSeries.comp φ) (fun a => by simpa using isTate_iff_norm.mp (h a))

@[simp] theorem ofTate_liftTateHom {A : Type*} [CommRing A] (φ : A →+* BoundedSeries R)
    (h : ∀ a, IsTate (φ a)) (a) :
    ofTate (liftTateHom φ h a) = φ a := rfl

public def liftTate {A : Type*} [NormedCommRing A] (φ : ContractiveHom A (BoundedSeries R))
    (h : ∀ a, IsTate (φ a)) : ContractiveHom A (Tate R 1) :=
  ⟨liftTateHom φ.toRingHom h, fun a => by
    rw [← norm_ofTate]
    exact φ.norm_le a⟩

@[simp] theorem ofTate_liftTate {A : Type*} [NormedCommRing A] (φ : ContractiveHom A (BoundedSeries R))
    (h : ∀ a, IsTate (φ a)) (a) :
    ofTate (liftTate φ h a) = φ a := rfl

end Tate

section CoefficientMaps

section

variable {q : ℕ} (φ : R →+* S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)

public def mapHolder : BoundedSeries R →+* BoundedSeries S where
  toFun f := ofPowerSeries (PowerSeries.map φ (toPowerSeries f)) ⟨‖f‖^q, fun n => by
    rw [PowerSeries.coeff_map, coeff_toPowerSeries]
    exact (hφ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_coeff_le ..) _)⟩
  map_one' := by apply toPowerSeries_injective; simp
  map_zero' := by apply toPowerSeries_injective; simp
  map_add' _ _ := by apply toPowerSeries_injective; simp
  map_mul' _ _ := by apply toPowerSeries_injective; simp

@[simp] theorem toPowerSeries_mapHolder (f) :
    toPowerSeries (mapHolder φ hφ f) = PowerSeries.map φ (toPowerSeries f) := rfl

@[simp] theorem coeff_mapHolder (i) (f) : coeff i (mapHolder φ hφ f) = φ (coeff i f) := rfl

@[simp] theorem constantCoeff_mapHolder (f) :
    constantCoeff (mapHolder φ hφ f) = φ (constantCoeff f) := rfl

@[simp] theorem mapHolder_C (a) : mapHolder φ hφ (C a) = C (φ a) := by
  apply toPowerSeries_injective; simp

@[simp] theorem mapHolder_X : mapHolder φ hφ X = X := by
  apply toPowerSeries_injective; simp

@[simp] theorem mapHolder_ofPolynomial (p : Polynomial R) :
    mapHolder φ hφ (ofPolynomial p) = ofPolynomial (p.map φ) := ext (by simp)

theorem norm_mapHolder_le (f) : ‖mapHolder φ hφ f‖ ≤ ‖f‖^q :=
  norm_le_iff.mpr (fun _ =>
    (hφ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_coeff_le ..) _))

theorem norm_mapHolder_le_one {f} (hf : ‖f‖ ≤ 1) : ‖mapHolder φ hφ f‖ ≤ 1 :=
  (norm_mapHolder_le ..).trans (pow_le_one₀ (norm_nonneg _) hf)

theorem norm_mapHolder (hq : q ≠ 0) (he : ∀ x, ‖φ x‖ = ‖x‖^q) (f) :
    ‖mapHolder φ hφ f‖ = ‖f‖^q := by
  have : ‖f‖ ≤ ‖mapHolder φ hφ f‖^((q : ℝ)⁻¹) := by
    refine norm_le_iff.mpr fun i => ?_
    rw [← Real.pow_rpow_inv_natCast (norm_nonneg (coeff i f)) hq, ← he, ← coeff_mapHolder φ hφ]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_coeff_le ..) (by positivity)
  exact le_antisymm (norm_mapHolder_le ..)
    ((pow_le_pow_left₀ (norm_nonneg _) this _).trans_eq
      (Real.rpow_inv_natCast_pow (norm_nonneg _) hq))

theorem continuous_mapHolder (hq : q ≠ 0) : Continuous (mapHolder φ hφ) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  apply squeeze_zero_norm (norm_mapHolder_le φ hφ)
  simpa [hq] using! ((continuous_id' (X := BoundedSeries R)).norm.pow q).tendsto 0

theorem IsPolynomial.mapHolder {f} (hf : IsPolynomial f) : IsPolynomial (mapHolder φ hφ f) := by
  obtain ⟨p,rfl⟩ := hf
  rw [mapHolder_ofPolynomial]
  exact isPolynomial_ofPolynomial _

theorem IsTate.mapHolder {f} (hf : IsTate f) (hq : q ≠ 0) : IsTate (mapHolder φ hφ f) :=
  hf.apply_continuous _ (continuous_mapHolder φ hφ hq) (by simp [isTate_C]) (by simp [isTate_X])

theorem isPolynomial_mapHolder_iff (he : Function.Injective φ) (f) :
    IsPolynomial (mapHolder φ hφ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, map_eq_zero_iff _ he]

theorem isTate_mapHolder_iff (hq : q ≠ 0) (he : ∀ x, ‖φ x‖ = ‖x‖^q) (f) :
    IsTate (mapHolder φ hφ f) ↔ IsTate f := by
  constructor
  · rw [isTate_iff_norm, isTate_iff_norm]
    intro h
    simp only [coeff_mapHolder, he] at h
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    filter_upwards [h _ (pow_pos hε q)] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hi ⊢
    exact lt_of_not_ge fun hh => hi.not_ge (pow_le_pow_left₀ hε.le hh q)
  · intro h
    exact h.mapHolder φ hφ hq

theorem mapHolder_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    mapHolder φ hφ (reparam x f) = reparam (mapHolder φ hφ x) (mapHolder φ hφ f) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam (x := mapHolder φ hφ x) (by simp [hx]) (norm_mapHolder_le_one _ _ hx'),
    toPowerSeries_mapHolder, toPowerSeries_reparam hx hx',
    PowerSeries.map_reparam φ (show PowerSeries.constantCoeff (toPowerSeries x) = 0 from hx)]
  rfl

theorem mapHolder_translate (f) :
    mapHolder (mapHolder φ hφ) (norm_mapHolder_le φ hφ) (translate f) =
      translate (mapHolder φ hφ f) :=
  ext fun _ => ext (by simp [coeff_coeff_translate])

end

variable (p : ℕ) [Fact p.Prime] [CharP R p]

private theorem prime_pow_ne_zero (n : ℕ) : p^n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

omit [IsUltrametricDist R] in
theorem norm_iterateFrobenius_le (n : ℕ) (x : R) :
    ‖iterateFrobenius R p n x‖ ≤ ‖x‖^(p^n) := by
  rw [iterateFrobenius_def]
  exact norm_pow_le' _ (Nat.pos_of_ne_zero (prime_pow_ne_zero p n))

public def mapFrobenius (n : ℕ) : BoundedSeries R →+* BoundedSeries R :=
  mapHolder _ (norm_iterateFrobenius_le p n)

variable (n : ℕ)

@[simp] theorem toPowerSeries_mapFrobenius (f : BoundedSeries R) :
    toPowerSeries (mapFrobenius p n f) =
      PowerSeries.map (iterateFrobenius R p n) (toPowerSeries f) := rfl

@[simp] theorem coeff_mapFrobenius (i) (f : BoundedSeries R) :
    coeff i (mapFrobenius p n f) = coeff i f ^ (p^n) :=
  iterateFrobenius_def ..

@[simp] theorem constantCoeff_mapFrobenius (f : BoundedSeries R) :
    constantCoeff (mapFrobenius p n f) = constantCoeff f ^ (p^n) :=
  iterateFrobenius_def ..

@[simp] theorem mapFrobenius_C (a : R) : mapFrobenius p n (C a) = C (a^(p^n)) := by
  rw [mapFrobenius, mapHolder_C, iterateFrobenius_def]

@[simp] theorem mapFrobenius_X : mapFrobenius p n (X : BoundedSeries R) = X := mapHolder_X ..

@[simp] theorem mapFrobenius_ofPolynomial (f : Polynomial R) :
    mapFrobenius p n (ofPolynomial f) = ofPolynomial (f.map (iterateFrobenius R p n)) :=
  mapHolder_ofPolynomial ..

theorem norm_mapFrobenius_le (f : BoundedSeries R) : ‖mapFrobenius p n f‖ ≤ ‖f‖^(p^n) :=
  norm_mapHolder_le ..

theorem norm_mapFrobenius_le_one {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) : ‖mapFrobenius p n f‖ ≤ 1 :=
  norm_mapHolder_le_one _ _ hf

theorem continuous_mapFrobenius : Continuous (mapFrobenius (R := R) p n) :=
  continuous_mapHolder _ _ (prime_pow_ne_zero p n)

theorem IsPolynomial.mapFrobenius {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (mapFrobenius p n f) := hf.mapHolder ..

theorem IsTate.mapFrobenius {f : BoundedSeries R} (hf : IsTate f) : IsTate (mapFrobenius p n f) :=
  hf.mapHolder _ _ (prime_pow_ne_zero p n)

theorem mapFrobenius_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    mapFrobenius p n (reparam x f) = reparam (mapFrobenius p n x) (mapFrobenius p n f) :=
  mapHolder_reparam _ _ hx hx' f

theorem reparam_X_pow_mapFrobenius [NormOneLeOne R] (f : BoundedSeries R) :
    reparam (X^(p^n)) (mapFrobenius p n f) = f^(p^n) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam_X_pow (prime_pow_ne_zero p n), map_pow, toPowerSeries_mapFrobenius,
    ← PowerSeries.reparam_X_pow, PowerSeries.reparam_map_iterateFrobenius]

theorem coeff_pow_prime_pow (f : BoundedSeries R) (i) :
    coeff i (f^(p^n)) =
      if p^n ∣ i then coeff (i / p^n) f ^ (p^n) else 0 := by
  rw [← coeff_toPowerSeries, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_iterate,
    coeff_toPowerSeries]

@[simp] theorem mapFrobenius_zero : mapFrobenius (R := R) p 0 = RingHom.id _ :=
  RingHom.ext fun _ => ext (by simp)

theorem mapFrobenius_add (m : ℕ) (f : BoundedSeries R) :
    mapFrobenius p (n+m) f = mapFrobenius p n (mapFrobenius p m f) :=
  ext (by simp [pow_add, pow_mul'])

theorem mapFrobenius_commutes [CharP S p] (φ : ContractiveHom R S) (f) :
    map φ (mapFrobenius p n f) = mapFrobenius p n (map φ f) :=
  ext (by simp)

variable [NormMulClass R]

omit [IsUltrametricDist R] in
private theorem norm_iterateFrobenius (x : R) :
    ‖iterateFrobenius R p n x‖ = ‖x‖^(p^n) := by
  rw [iterateFrobenius_def]
  suffices ∀ m : ℕ, ‖x^(m+1)‖ = ‖x‖^(m+1) by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (prime_pow_ne_zero p n)
    rw [hm]; exact this m
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, norm_mul, ih, pow_succ _ (m+1)]

@[simp] theorem norm_mapFrobenius (f : BoundedSeries R) : ‖mapFrobenius p n f‖ = ‖f‖^(p^n) :=
  norm_mapHolder _ _ (prime_pow_ne_zero p n) (norm_iterateFrobenius p n) f

theorem mapFrobenius_injective : Function.Injective (mapFrobenius (R := R) p n) :=
  (injective_iff_map_eq_zero _).mpr fun f hf => by
    by_contra hn
    have : ‖mapFrobenius p n f‖ ≠ 0 := (norm_mapFrobenius _ _ _).trans_ne
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    exact this (by rw [hf, norm_zero])

theorem isTate_mapFrobenius_iff (f : BoundedSeries R) : IsTate (mapFrobenius p n f) ↔ IsTate f :=
  isTate_mapHolder_iff _ _ (prime_pow_ne_zero p n) (norm_iterateFrobenius p n) f

theorem isPolynomial_mapFrobenius_iff (f : BoundedSeries R) :
    IsPolynomial (mapFrobenius p n f) ↔ IsPolynomial f := by
  apply isPolynomial_mapHolder_iff
  intro a b h
  have : C a = C b := (mapFrobenius_injective p n) (by
    rw [mapFrobenius, mapHolder_C, mapHolder_C, h])
  exact MvBoundedSeries.C_injective this

end CoefficientMaps

end OAI.Analysis.Nonarchimedean.BoundedSeries
end


-- === MODULE OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction ===
section

section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

open OAI.RingTheory
namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

section

public def reduceCoeff (f : BoundedSeries R) : PowerSeries (ResidueRing R) := residueSeries (residue f)

variable {f g : BoundedSeries R}

@[simp] theorem reduceCoeff_zero : reduceCoeff (0 : BoundedSeries R) = 0 := by simp [reduceCoeff]

@[simp] theorem reduceCoeff_one : reduceCoeff (1 : BoundedSeries R) = 1 := by simp [reduceCoeff]

@[simp] theorem reduceCoeff_neg (f : BoundedSeries R) : reduceCoeff (-f) = -reduceCoeff f := by
  simp [reduceCoeff]

theorem reduceCoeff_add (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f + g) = reduceCoeff f + reduceCoeff g := by simp [reduceCoeff, residue_add hf hg]

theorem reduceCoeff_sub (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f - g) = reduceCoeff f - reduceCoeff g := by simp [reduceCoeff, residue_sub hf hg]

theorem reduceCoeff_mul (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f * g) = reduceCoeff f * reduceCoeff g := by simp [reduceCoeff, residue_mul hf hg]

theorem reduceCoeff_pow (hf : ‖f‖ ≤ 1) (n : ℕ) : reduceCoeff (f ^ n) = reduceCoeff f ^ n := by
  simp [reduceCoeff, residue_pow hf]

theorem reduceCoeff_sum {ι : Type*} {s : Finset ι} {x : ι → BoundedSeries R}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    reduceCoeff (∑ i ∈ s, x i) = ∑ i ∈ s, reduceCoeff (x i) := by simp [reduceCoeff, residue_sum hx]

theorem coeff_reduceCoeff (hf : ‖f‖ ≤ 1) (i : ℕ) :
    PowerSeries.coeff i (reduceCoeff f) = residue (coeff i f) := by
  rw [reduceCoeff, residue_of_le hf, coeff_reductionSeries_mk,
    residue_of_le ((norm_coeff_le ..).trans hf)]
  rfl

theorem constantCoeff_reduceCoeff (hf : ‖f‖ ≤ 1) :
    PowerSeries.constantCoeff (reduceCoeff f) = residue (constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_reduceCoeff hf, coeff_zero_eq]

@[simp] theorem reduceCoeff_C (a : R) : reduceCoeff (C a) = PowerSeries.C (residue a) := by
  rw [reduceCoeff, residue_map_of_isometry C, reductionSeries_map_C]
  exact (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

@[simp] theorem reduceCoeff_X : reduceCoeff (X : BoundedSeries R) = PowerSeries.X := by
  rw [reduceCoeff, residue_of_le norm_X_le]
  exact reductionSeries_mk_XBall

theorem reduceCoeff_map (φ : ContractiveHom R S) (hf : ‖f‖ ≤ 1) :
    reduceCoeff (map φ f) = PowerSeries.map (ResidueRing.map φ) (reduceCoeff f) := by
  rw [reduceCoeff, residue_map _ hf, reductionSeries_map]; rfl

theorem reduceCoeff_mapHolder {q : ℕ} (φ : R →+* S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)
    (ψ : ResidueRing R →+* ResidueRing S) (hψ : ∀ x, ‖x‖ ≤ 1 → residue (φ x) = ψ (residue x))
    (hf : ‖f‖ ≤ 1) :
    reduceCoeff (mapHolder φ hφ f) = PowerSeries.map ψ (reduceCoeff f) := by
  ext i
  rw [coeff_reduceCoeff (norm_mapHolder_le_one _ _ hf), coeff_mapHolder, PowerSeries.coeff_map,
    coeff_reduceCoeff hf]
  exact hψ _ ((norm_coeff_le ..).trans hf)

theorem reduceCoeff_mapFrobenius (p : ℕ) [Fact p.Prime] [CharP R p] [CharP (ResidueRing R) p]
    (n : ℕ) (hf : ‖f‖ ≤ 1) :
    reduceCoeff (mapFrobenius p n f) =
      PowerSeries.map (iterateFrobenius (ResidueRing R) p n) (reduceCoeff f) := by
  apply reduceCoeff_mapHolder _ _ _ _ hf
  intro x hx
  simp [iterateFrobenius_def, residue_pow hx]

theorem reduceCoeff_of_lt (hf : ‖f‖ < 1) : reduceCoeff f = 0 := by
  rw [reduceCoeff, (residue_eq_zero hf.le).mpr hf, map_zero]

theorem reduceCoeff_of_gt (hf : 1 < ‖f‖) : reduceCoeff f = 0 := by
  rw [reduceCoeff, residue_of_gt hf, map_zero]

theorem norm_eq_of_reduceCoeff_ne_zero (hf : reduceCoeff f ≠ 0) : ‖f‖ = 1 :=
  residue_ne_zero.mp (fun h => hf (by rw [reduceCoeff, h, map_zero]))

theorem reduceCoeff_eq_zero (hf : ‖f‖ ≤ 1) :
    reduceCoeff f = 0 ↔ ∀ i, ‖coeff i f‖ < 1 := by
  rw [PowerSeries.ext_iff]
  exact forall_congr' fun i => by
    rw [map_zero, coeff_reduceCoeff hf, residue_eq_zero ((norm_coeff_le ..).trans hf)]

theorem reduceCoeff_eq_reduceCoeff (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff f = reduceCoeff g ↔ ∀ i, ‖coeff i f - coeff i g‖ < 1 := by
  rw [PowerSeries.ext_iff]
  exact forall_congr' fun i => by
    rw [coeff_reduceCoeff hf, coeff_reduceCoeff hg]
    exact residue_eq_residue ((norm_coeff_le ..).trans hf) ((norm_coeff_le ..).trans hg)

theorem reduceCoeff_eq_of_norm_sub_lt (h : ‖f - g‖ < 1) : reduceCoeff f = reduceCoeff g := by
  rcases le_or_gt ‖f‖ 1 with hf | hf
  · have hg : ‖g‖ ≤ 1 := by
      nth_rw 1 [show g = f + -(f - g) by abel]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le hf (by simpa only [norm_neg] using h.le))
    exact congrArg residueSeries ((residue_eq_residue hf hg).mpr h)
  · have hg : 1 < ‖g‖ := by
      by_contra! hn
      apply hf.not_ge
      rw [← sub_add_cancel f g]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le hn)
    rw [reduceCoeff_of_gt hf, reduceCoeff_of_gt hg]

theorem IsTate.reduceCoeff_eq_zero (ht : IsTate f) (hf : ‖f‖ ≤ 1) :
    reduceCoeff f = 0 ↔ ‖f‖ < 1 := by rw [BoundedSeries.reduceCoeff_eq_zero hf, ht.norm_lt_iff]

theorem IsTate.reduceCoeff_ne_zero (ht : IsTate f) :
    reduceCoeff f ≠ 0 ↔ ‖f‖ = 1 :=
  ⟨norm_eq_of_reduceCoeff_ne_zero, fun h hz => (ht.reduceCoeff_eq_zero h.le).mp hz |>.ne h⟩

theorem IsTate.reduceCoeff_eq_reduceCoeff (ht : IsTate f) (hu : IsTate g)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff f = reduceCoeff g ↔ ‖f - g‖ < 1 := by
  simp [BoundedSeries.reduceCoeff_eq_reduceCoeff hf hg, (ht.sub hu).norm_lt_iff]

theorem reduceCoeff_ofTate {g : Tate R 1} (hg : ‖g‖ ≤ 1) :
    reduceCoeff (ofTate g) =
      (Tate.reductionEquiv zero_lt_one (residue g) : PowerSeries (ResidueRing R)) := by
  rw [reduceCoeff, residue_map _ hg, reductionSeries_ofTate zero_lt_one]

theorem IsTate.reduceCoeff (ht : IsTate f) : PowerSeries.IsPolynomial (reduceCoeff f) := by
  rcases le_or_gt ‖f‖ 1 with hf | hf
  · obtain ⟨g,rfl⟩ := ht
    rw [norm_ofTate] at hf
    rw [reduceCoeff_ofTate hf]
    exact PowerSeries.isPolynomial_coe _
  · rw [reduceCoeff_of_gt hf]
    exact .zero

theorem IsPolynomial.reduceCoeff (ht : IsPolynomial f) : PowerSeries.IsPolynomial (reduceCoeff f) :=
  ht.isTate.reduceCoeff

theorem exists_reduceCoeff_support (g : PowerSeries (ResidueRing R)) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧
      ∀ i, PowerSeries.coeff i g = 0 → coeff i f = 0 := by
  have (i : ℕ) : ∃ x, ‖x‖ ≤ 1 ∧ residue x = PowerSeries.coeff i g ∧
      (PowerSeries.coeff i g = 0 → x = 0) := by
    by_cases h : PowerSeries.coeff i g = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨x,hx,hx'⟩ := exists_residue (PowerSeries.coeff i g)
    exact ⟨x, hx, hx', fun h' => (h h').elim⟩
  choose a ha hb hc using this
  let f := ofCoeff a ⟨_, ha⟩
  have hf : ‖f‖ ≤ 1 := norm_le_iff.mpr (by simpa [f])
  refine ⟨f,hf,PowerSeries.ext fun i => ?_, by simpa [f]⟩
  rw [coeff_reduceCoeff hf, coeff_ofCoeff, hb]

theorem exists_reduceCoeff (g : PowerSeries (ResidueRing R)) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g := by
  obtain ⟨f,hf,hg,_⟩ := exists_reduceCoeff_support g
  exact ⟨f,hf,hg⟩

theorem exists_reduceCoeff_isPolynomial {g : PowerSeries (ResidueRing R)} (hg : PowerSeries.IsPolynomial g) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ IsPolynomial f := by
  obtain ⟨f,hf,hfg,h⟩ := exists_reduceCoeff_support g
  exact ⟨f, hf, hfg, isPolynomial_iff_eventually.mpr
    ((PowerSeries.isPolynomial_iff_eventually.mp hg).mono h)⟩

end

public def reduceCoeffHom (φ : ContractiveHom R (BoundedSeries S)) :
    ResidueRing R →+* PowerSeries (ResidueRing S) :=
  residueSeries.comp (ResidueRing.map φ)

theorem reduceCoeffHom_residue (φ : ContractiveHom R (BoundedSeries S)) {a} (ha : ‖a‖ ≤ 1) :
    reduceCoeffHom φ (residue a) = reduceCoeff (φ a) := by rw [reduceCoeff, residue_map _ ha]; rfl

@[simp] theorem reduceCoeffHom_C :
    reduceCoeffHom C = (PowerSeries.C : ResidueRing R →+* _) :=
  RingHom.ext (reductionSeries_map_C)

theorem reduction_hom_ext {T : Type*} [CommRing T] {F G : ResidueRing (BoundedSeries R) →+* T}
    (h : PowerSeries.AdicallySeparated (F (residue X)))
    (hC : ∀ a, ‖a‖ ≤ 1 → F (residue (C a)) = G (residue (C a)))
    (hX : F (residue X) = G (residue X)) :
    F = G := by
  refine PowerSeries.hom_ext_of_adic_expansion _ (fun a : UnitBall R => residue (C a.val)) ?_ h
    (fun a => hC _ a.norm_le) hX
  intro z
  obtain ⟨f,hf,rfl⟩ := exists_residue z
  refine ⟨residue (tail f), ⟨_, (constantCoeff.norm_le f).trans hf⟩, ?_⟩
  have ht := (tail_norm_le f).trans hf
  rw [← residue_mul norm_X_le ht, ← residue_add]
  · exact congrArg residue (eq_X_mul_tail_add_C f)
  · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans norm_X_le)
  · exact (C.norm_le _).trans ((constantCoeff.norm_le _).trans hf)

theorem reduceCoeff_natural_aux {T : Type*} [CommRing T]
    (ψ : ResidueRing S →+* T) (F : ContractiveHom (BoundedSeries R) S)
    (G : PowerSeries (ResidueRing R) →+* T)
    (h : PowerSeries.AdicallySeparated (G PowerSeries.X))
    (hC : ∀ a, ‖a‖ ≤ 1 → ψ (residue (F (C a))) = G (PowerSeries.C (residue a)))
    (hX : ψ (residue (F X)) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    ψ (residue (F f)) = G (reduceCoeff f) := by
  have : G.comp residueSeries = ψ.comp (ResidueRing.map F) := by
    apply reduction_hom_ext
    · change PowerSeries.AdicallySeparated (G (reduceCoeff X))
      rwa [reduceCoeff_X]
    · intro a ha
      rw [RingHom.comp_apply, RingHom.comp_apply, ← residue_map F ((C.norm_le _).trans ha)]
      rw [hC a ha, ← reduceCoeff_C]
      rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, ← residue_map F norm_X_le, hX, ← reduceCoeff_X]
      rfl
  rw [residue_map _ hf]
  exact DFunLike.congr_fun this.symm _

theorem reduceCoeff_natural
    (F : ContractiveHom (BoundedSeries R) (BoundedSeries S))
    (G : PowerSeries (ResidueRing R) →+* PowerSeries (ResidueRing S))
    (h : PowerSeries.constantCoeff (G PowerSeries.X) = 0)
    (hC : ∀ a, ‖a‖ ≤ 1 → reduceCoeff (F (C a)) = G (PowerSeries.C (residue a)))
    (hX : reduceCoeff (F X) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (F f) = G (reduceCoeff f) :=
  reduceCoeff_natural_aux residueSeries F G (PowerSeries.adicallySeparated_of_constantCoeff h) hC hX hf

theorem reduceCoeff_reparam₂ (φ : ContractiveHom R (BoundedSeries S)) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (reparam₂ φ x f) =
      PowerSeries.reparam₂ (reduceCoeffHom φ) (reduceCoeff x) (reduceCoeff f) := by
  refine reduceCoeff_natural _ _ (by simp) ?_ ?_ hf
  · intro a ha; simp [reduceCoeffHom_residue φ ha]
  · rw [reparam₂_X φ hx hx', PowerSeries.reparam₂_X]
    simp [constantCoeff_reduceCoeff hx', hx]

theorem reduceCoeff_reparam {x : BoundedSeries R} (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (reparam x f) = PowerSeries.reparam (reduceCoeff x) (reduceCoeff f) := by
  rw [reparam, reduceCoeff_reparam₂ _ hx hx' hf, reduceCoeffHom_C]; rfl

theorem reduceCoeff_extend (φ : ContractiveHom R (BoundedSeries S))
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (extend φ f) =
      PowerSeries.reparam₂ (reduceCoeffHom φ) PowerSeries.X (reduceCoeff f) := by
  rw [extend, reduceCoeff_reparam₂ φ constantCoeff_X norm_X_le hf, reduceCoeff_X]

theorem IsReversible.isUnit_reduceCoeff {x : BoundedSeries R} (h : IsReversible x) :
    IsUnit (PowerSeries.coeff 1 (reduceCoeff x)) := by
  obtain ⟨y, hy, hxy⟩ := h.linear
  rw [coeff_reduceCoeff h.norm_le]
  apply IsUnit.of_mul_eq_one (residue y)
  rw [← residue_mul ((norm_coeff_le ..).trans h.norm_le) hy, hxy, residue_one]

theorem reduceCoeff_compInverse {x : BoundedSeries R} (h : IsReversible x) :
    reduceCoeff (compInverse x) = PowerSeries.compInverse (reduceCoeff x) := by
  have hx : PowerSeries.constantCoeff (reduceCoeff x) = 0 := by
    simp [constantCoeff_reduceCoeff h.norm_le, h.constantCoeff_eq]
  apply PowerSeries.eq_compInverse_of_reparam_left hx h.isUnit_reduceCoeff
  rw [← reduceCoeff_reparam h.constantCoeff_eq h.norm_le (norm_compInverse_le _),
    reparam_compInverse_left h, reduceCoeff_X]

public def residueSeries₂ :
    ResidueRing (BoundedSeries (BoundedSeries R)) →+* PowerSeries (PowerSeries (ResidueRing R)) :=
  (PowerSeries.map residueSeries).comp residueSeries

public def reduceCoeff₂ (f : BoundedSeries (BoundedSeries R)) : PowerSeries (PowerSeries (ResidueRing R)) :=
  PowerSeries.map residueSeries (reduceCoeff f)

theorem reduceCoeff₂_eq (f : BoundedSeries (BoundedSeries R)) :
    reduceCoeff₂ f = residueSeries₂ (residue f) := rfl

variable {f g : BoundedSeries (BoundedSeries R)}

@[simp] theorem reduceCoeff₂_zero : reduceCoeff₂ (0 : BoundedSeries (BoundedSeries R)) = 0 := by
  simp [reduceCoeff₂_eq]

@[simp] theorem reduceCoeff₂_one : reduceCoeff₂ (1 : BoundedSeries (BoundedSeries R)) = 1 := by
  simp [reduceCoeff₂_eq]

@[simp] theorem reduceCoeff₂_neg (f : BoundedSeries (BoundedSeries R)) :
    reduceCoeff₂ (-f) = -reduceCoeff₂ f := by simp [reduceCoeff₂_eq]

theorem reduceCoeff₂_add (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f + g) =
      reduceCoeff₂ f + reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_add hf hg]

theorem reduceCoeff₂_sub (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f - g) =
      reduceCoeff₂ f - reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_sub hf hg]

theorem reduceCoeff₂_mul (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f * g) =
      reduceCoeff₂ f * reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_mul hf hg]

theorem reduceCoeff₂_pow (hf : ‖f‖ ≤ 1) (n : ℕ) : reduceCoeff₂ (f ^ n) = reduceCoeff₂ f ^ n := by
  simp [reduceCoeff₂_eq, residue_pow hf]

theorem coeff_reduceCoeff₂ (hf : ‖f‖ ≤ 1) (i : ℕ) :
    PowerSeries.coeff i (reduceCoeff₂ f) = reduceCoeff (coeff i f) := by
  rw [reduceCoeff₂, PowerSeries.coeff_map, coeff_reduceCoeff hf]; rfl

theorem constantCoeff_reduceCoeff₂ (hf : ‖f‖ ≤ 1) :
    PowerSeries.constantCoeff (reduceCoeff₂ f) = reduceCoeff (constantCoeff f) := by
  rw [reduceCoeff₂, PowerSeries.constantCoeff_map_series, constantCoeff_reduceCoeff hf]; rfl

@[simp] theorem reduceCoeff₂_C (x : BoundedSeries R) :
    reduceCoeff₂ (C x) = PowerSeries.C (reduceCoeff x) := by simp [reduceCoeff₂]; rfl

@[simp] theorem reduceCoeff₂_X :
    reduceCoeff₂ (X : BoundedSeries (BoundedSeries R)) = PowerSeries.X := by simp [reduceCoeff₂]

theorem reduceCoeff₂_reparam {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (reparam x f) = PowerSeries.reparam (reduceCoeff₂ x) (reduceCoeff₂ f) := by
  rw [reduceCoeff₂, reduceCoeff_reparam hx hx' hf, PowerSeries.map_reparam]
  · rfl
  · simp [constantCoeff_reduceCoeff hx', hx]

theorem reduceCoeff₂_natural
    (F : ContractiveHom (BoundedSeries R) (BoundedSeries (BoundedSeries S)))
    (G : PowerSeries (ResidueRing R) →+* PowerSeries (PowerSeries (ResidueRing S)))
    (h : PowerSeries.constantCoeff (PowerSeries.constantCoeff (G PowerSeries.X)) = 0)
    (hC : ∀ a, ‖a‖ ≤ 1 → reduceCoeff₂ (F (C a)) = G (PowerSeries.C (residue a)))
    (hX : reduceCoeff₂ (F X) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (F f) = G (reduceCoeff f) :=
  reduceCoeff_natural_aux residueSeries₂ F G
    (PowerSeries.adicallySeparated_powerSeries (PowerSeries.adicallySeparated_of_constantCoeff h)) hC hX hf

theorem reduceCoeff₂_translate {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (translate f) = PowerSeries.translate (reduceCoeff f) := by
  apply reduceCoeff₂_natural _ _ (by simp) (by simp) _ hf
  simp [reduceCoeff₂_add norm_X_le ((C.norm_le _).trans norm_X_le)]

theorem reduceCoeff₂_map (φ : ContractiveHom R (BoundedSeries S)) {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (map φ f) = PowerSeries.map (reduceCoeffHom φ) (reduceCoeff f) := by
  apply reduceCoeff₂_natural _ _ (by simp) _ (by simp) hf
  intro a ha; simp [reduceCoeffHom_residue φ ha]

theorem reduceCoeff₂_map_C {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (map C f) =
      PowerSeries.map PowerSeries.C (reduceCoeff f) := by simp [reduceCoeff₂_map C hf]

theorem reduceCoeff₂_mapHolder {q : ℕ} (φ : R →+* BoundedSeries S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)
    (ψ : ResidueRing R →+* PowerSeries (ResidueRing S))
    (hψ : ∀ x, ‖x‖ ≤ 1 → reduceCoeff (φ x) = ψ (residue x))
    {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (mapHolder φ hφ f) = PowerSeries.map ψ (reduceCoeff f) :=
  PowerSeries.ext fun i => by
    rw [coeff_reduceCoeff₂ (norm_mapHolder_le_one _ _ hf), coeff_mapHolder, PowerSeries.coeff_map,
      coeff_reduceCoeff hf]
    exact hψ _ ((norm_coeff_le ..).trans hf)

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

public def HasTrivialReduction (τ : ContractiveHom E (BoundedSeries E)) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → reduceCoeff (τ x) = PowerSeries.C (residue x)

theorem HasTrivialReduction.of_dist_lt_one {τ : ContractiveHom E (BoundedSeries E)} (h : dist τ C < 1) :
    HasTrivialReduction τ := by
  intro x hx
  rw [← reduceCoeff_C]
  apply reduceCoeff_eq_of_norm_sub_lt
  exact (τ.norm_sub_le C x).trans_lt ((mul_le_of_le_one_right dist_nonneg hx).trans_lt h)

end OAI.Analysis.Nonarchimedean.BoundedSeries
end


-- === MODULE OAI.LinearAlgebra.Unitriangular.Congruence ===
section

section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean Reduction

section Congruence

variable {n : ℕ} {R S : Type*} [NormedCommRing R] [NormedCommRing S]
  {x y : Unitriangular n R}

public def CongruentOne (x : Unitriangular n R) : Prop := ∀ i j, i < j → ‖x i j‖ < 1

theorem CongruentOne.norm (h : CongruentOne x) : ‖x‖ ≤ 1 :=
  norm_le_iff_upper.mpr ⟨le_rfl, fun i j hij => by rw [one_pow]; exact (h i j hij).le⟩

theorem congruentOne_one : CongruentOne (1 : Unitriangular n R) :=
  fun _ _ hij => by rw [one_apply_ne hij.ne, norm_zero]; exact zero_lt_one

theorem CongruentOne.map (h : CongruentOne x) (f : ContractiveHom R S) : CongruentOne (map f.toRingHom x) :=
  fun i j hij => (f.norm_le _).trans_lt (h i j hij)

theorem congruentOne_map_iff (f : ContractiveHom R S) (hf : Isometry f) :
    CongruentOne (map f.toRingHom x) ↔ CongruentOne x := by
  refine ⟨fun h i j hij => ?_, fun h => h.map f⟩
  rw [← hf.norm_map_of_map_zero (map_zero f)]
  exact h _ _ hij

variable [IsUltrametricDist R] [NormOneLeOne R]

theorem norm_map_ball_le (x : Unitriangular n (UnitBall R)) : ‖map UnitBall.coe x‖ ≤ 1 :=
  norm_le_one_iff.mpr fun _ _ => UnitBall.norm_le _

public def ball (x : Unitriangular n R) (hx : ‖x‖ ≤ 1) : Unitriangular n (UnitBall R) where
  toMatrix := Matrix.of fun i j => ⟨x i j, norm_le_one_iff.mp hx i j⟩
  diag_one _ := UnitBall.ext (x.diag_one _)
  below_diag_zero h := UnitBall.ext (x.below_diag_zero h)

theorem map_ball (x : Unitriangular n R) (hx) : map UnitBall.coe (ball x hx) = x := rfl

theorem exists_ball (hx : ‖x‖ ≤ 1) :
    ∃ x', map UnitBall.coe x' = x := ⟨_, map_ball _ hx⟩

theorem congruentOne_map_ball_iff (x : Unitriangular n (UnitBall R)) :
    CongruentOne (map UnitBall.coe x) ↔ map ResidueRing.mk x = 1 := by
  refine ⟨fun h => ext_lt fun i j hij => ?_, fun h i j hij => ?_⟩
  · rw [map_apply, one_apply_ne hij.ne]
    exact ResidueRing.mk_eq_zero.mpr (h _ _ hij)
  · change ‖x i j‖ < 1
    rw [← ResidueRing.mk_eq_zero, ← map_apply, h, one_apply_ne hij.ne]

theorem CongruentOne.mul (hx : CongruentOne x) (hy : CongruentOne y) : CongruentOne (x * y) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  obtain ⟨_, rfl⟩ := exists_ball hy.norm
  rw [congruentOne_map_ball_iff] at hx hy
  rw [← map_mul, congruentOne_map_ball_iff, map_mul, hx, hy, one_mul]

theorem CongruentOne.inv (hx : CongruentOne x) : CongruentOne (x⁻¹) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  rw [congruentOne_map_ball_iff] at hx
  rw [← map_inv, congruentOne_map_ball_iff, map_inv, hx, inv_one]

theorem CongruentOne.div (hx : CongruentOne x) (hy : CongruentOne y) : CongruentOne (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem CongruentOne.conj (hx : CongruentOne x) (hy : ‖y‖ ≤ 1) : CongruentOne (y * x * y⁻¹) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  obtain ⟨_, rfl⟩ := exists_ball hy
  rw [congruentOne_map_ball_iff] at hx
  rw [← map_mul, ← map_inv, ← map_mul, congruentOne_map_ball_iff, map_mul, map_mul,
    map_inv, hx, mul_one, mul_inv_cancel]

theorem congruentOne_div_iff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    CongruentOne (x / y) ↔ ∀ i j, i < j → ‖x i j - y i j‖ < 1 := by
  obtain ⟨x, rfl⟩ := exists_ball hx
  obtain ⟨y, rfl⟩ := exists_ball hy
  rw [← map_div, congruentOne_map_ball_iff, map_div, div_eq_one]
  refine ⟨fun h i j hij => ?_, fun h => ext_lt fun i j hij => ResidueRing.mk_eq_mk.mpr (h i j hij)⟩
  change ‖x i j - y i j‖ < 1
  rw [← ResidueRing.mk_eq_mk, ← map_apply, ← map_apply, h]

end Congruence

section Reduction

variable {n : ℕ} {R S : Type*}

variable [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {g h : Unitriangular n R}

public def reduction (g : Unitriangular n R) : Unitriangular n (ResidueRing R) where
  toMatrix := g.toMatrix.map residue
  diag_one _ := by simp
  below_diag_zero h := by rw [Matrix.map_apply, g.below_diag_zero h, residue_zero]

@[simp]
theorem reduction_apply (g : Unitriangular n R) (i j) : g.reduction i j = residue (g i j) := rfl

theorem reduction_ball (x : Unitriangular n (UnitBall R)) :
    (map UnitBall.coe x).reduction = map ResidueRing.mk x :=
  ext fun i j => residue_coe (x i j)

theorem exists_reduction (x : Unitriangular n (ResidueRing R)) :
    ∃ g, ‖g‖ ≤ 1 ∧ reduction g = x := by
  obtain ⟨x, rfl⟩ := map_surjective ResidueRing.mk_surjective x
  exact ⟨_, norm_map_ball_le x, reduction_ball _⟩

@[simp]
theorem reduction_one : reduction (1 : Unitriangular n R) = 1 := by
  simpa only [map_one] using reduction_ball (1 : Unitriangular n (UnitBall R))

theorem reduction_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduction (g * h) = g.reduction * h.reduction := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨h, rfl⟩ := exists_ball hh
  rw [← map_mul, reduction_ball, reduction_ball, reduction_ball, map_mul]

theorem reduction_inv (hg : ‖g‖ ≤ 1) : reduction g⁻¹ = g.reduction⁻¹ := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  rw [← map_inv, reduction_ball, reduction_ball, map_inv]

theorem reduction_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduction (g / h) = g.reduction / h.reduction := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨h, rfl⟩ := exists_ball hh
  rw [← map_div, reduction_ball, reduction_ball, reduction_ball, map_div]

theorem reduction_map (f : ContractiveHom R S) (hg : ‖g‖ ≤ 1) :
    reduction (map f.toRingHom g) = map (ResidueRing.map f) g.reduction :=
  ext fun i j => residue_map f (norm_le_one_iff.mp hg i j)

theorem reduction_eq_one (hg : ‖g‖ ≤ 1) : g.reduction = 1 ↔ g.CongruentOne := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  rw [reduction_ball, congruentOne_map_ball_iff]

theorem reduction_eq_reduction (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    g.reduction = h.reduction ↔ CongruentOne (g / h) := by
  rw [← reduction_eq_one (div_le hg hh), reduction_div hg hh, div_eq_one]

theorem norm_actVec_le_one {v : Fin n → R} (hg : ‖g‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖g.actVec v‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨v, rfl⟩ := exists_ball_comp hv
  rw [actVec_map]
  exact norm_ball_comp _

theorem residue_actVec {v : Fin n → R} (hg : ‖g‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    residue ∘ g.actVec v = g.reduction.actVec (residue ∘ v) := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨v, rfl⟩ := exists_ball_comp hv
  rw [actVec_map, reduction_ball, residue_comp_ball, residue_comp_ball, actVec_map]

end Reduction

end OAI.LinearAlgebra.Unitriangular
end


-- === MODULE OAI.LinearAlgebra.Unitriangular.CoefficientReduction ===
section

open OAI.RingTheory

section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean Reduction

variable {n : ℕ} {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

section

public def reduceCoeff (g : Unitriangular n (BoundedSeries R)) :
    Unitriangular n (PowerSeries (ResidueRing R)) :=
  map BoundedSeries.residueSeries g.reduction

@[simp] theorem reduceCoeff_apply (g : Unitriangular n (BoundedSeries R)) (i j) :
    g.reduceCoeff i j = BoundedSeries.reduceCoeff (g i j) := rfl

@[simp] theorem reduceCoeff_one : reduceCoeff (1 : Unitriangular n (BoundedSeries R)) = 1 := by
  simp [reduceCoeff]

variable {g h : Unitriangular n (BoundedSeries R)}

theorem reduceCoeff_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff (g * h) = g.reduceCoeff * h.reduceCoeff := by
  simp [reduceCoeff, reduction_mul hg hh]

theorem reduceCoeff_inv (hg : ‖g‖ ≤ 1) : reduceCoeff g⁻¹ = g.reduceCoeff⁻¹ := by
  simp [reduceCoeff, reduction_inv hg]

theorem reduceCoeff_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff (g / h) = g.reduceCoeff / h.reduceCoeff := by
  simp [reduceCoeff, reduction_div hg hh]

theorem exists_reduceCoeff (g : Unitriangular n (PowerSeries (ResidueRing R))) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g := by
  obtain ⟨g, rfl⟩ := map_surjective BoundedSeries.reductionSeries_surjective g
  obtain ⟨f, hf, rfl⟩ := exists_reduction g
  exact ⟨f, hf, rfl⟩

theorem exists_reduceCoeff_based {g : Unitriangular n (PowerSeries (ResidueRing R))}
    (h : map PowerSeries.constantCoeff g = 1)
    (s : Subring (BoundedSeries R)) (hc : ∀ a, BoundedSeries.C a ∈ s)
    (hl : ∀ i j, ∃ x, ‖x‖ ≤ 1 ∧ BoundedSeries.reduceCoeff x = g i j ∧ x ∈ s) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ map BoundedSeries.constantCoeff.toRingHom f = 1 ∧
      ∀ i j, f i j ∈ s := by
  have aux (k : UpperIndex n) :
      ∃ x, ‖x‖ ≤ 1 ∧ BoundedSeries.reduceCoeff x = g k.val.1 k.val.2 ∧
        BoundedSeries.constantCoeff x = 0 ∧ x ∈ s := by
    obtain ⟨⟨i, j⟩, hij⟩ := k
    obtain ⟨x, hx, hxg, hxs⟩ := hl i j
    have hc₀ : residue (BoundedSeries.constantCoeff x) = 0 := by
      rw [← BoundedSeries.constantCoeff_reduceCoeff hx, hxg, ← map_apply, h, one_apply_ne hij.ne]
    have hn := (BoundedSeries.C.norm_le _).trans ((BoundedSeries.constantCoeff.norm_le _).trans hx)
    refine ⟨x - BoundedSeries.C (BoundedSeries.constantCoeff x), ?_, ?_, by simp,
      s.sub_mem hxs (hc _)⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx (by simpa only [norm_neg]))
    · rw [BoundedSeries.reduceCoeff_sub hx hn, hxg, BoundedSeries.reduceCoeff_C, hc₀,
        map_zero, sub_zero]
  choose x hx hr hb hs using aux
  refine ⟨ofUpper x, norm_le_iff_upper.mpr ⟨le_rfl, fun i j h => ?_⟩,
    ext_lt (fun i j h => ?_), ext_lt (fun i j h => ?_), fun i j => ?_⟩
  · rw [ofUpper_apply _ h, one_pow]; exact hx _
  · rw [reduceCoeff_apply, ofUpper_apply _ h, hr]
  · rw [map_apply, ofUpper_apply _ h, one_apply_ne h.ne]; exact hb _
  · rcases lt_trichotomy i j with h | rfl | h
    · rw [ofUpper_apply _ h]; exact hs _
    · rw [diag_one]; exact s.one_mem
    · rw [below_diag_zero _ h]; exact s.zero_mem

theorem exists_reduceCoeff_based_poly {g : Unitriangular n (PowerSeries (ResidueRing R))}
    (h : map PowerSeries.constantCoeff g = 1)
    (hp : ∀ i j, PowerSeries.IsPolynomial (g i j)) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ map BoundedSeries.constantCoeff.toRingHom f = 1 ∧
      ∀ i j, BoundedSeries.IsPolynomial (f i j) :=
  exists_reduceCoeff_based h BoundedSeries.polynomialSubring BoundedSeries.isPolynomial_C
    (fun i j => BoundedSeries.exists_reduceCoeff_isPolynomial (hp i j))

theorem reduceCoeff_actVec {x : Fin n → BoundedSeries R} (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    BoundedSeries.reduceCoeff ∘ g.actVec x =
      g.reduceCoeff.actVec (BoundedSeries.reduceCoeff ∘ x) := by
  change BoundedSeries.residueSeries ∘ residue ∘ _ =
    g.reduceCoeff.actVec (BoundedSeries.residueSeries ∘ residue ∘ x)
  rw [residue_actVec hg hx, ← actVec_map]; rfl

@[simp] theorem reduceCoeff_C (g : Unitriangular n R) :
    (map BoundedSeries.C.toRingHom g).reduceCoeff = map PowerSeries.C g.reduction :=
  ext fun _ _ => BoundedSeries.reduceCoeff_C _

theorem constantCoeff_reduceCoeff (hg : ‖g‖ ≤ 1) :
    map PowerSeries.constantCoeff g.reduceCoeff =
      (map BoundedSeries.constantCoeff.toRingHom g).reduction :=
  ext fun i j => BoundedSeries.constantCoeff_reduceCoeff (norm_le_one_iff.mp hg i j)

theorem reduceCoeff_map (φ : ContractiveHom R (BoundedSeries S)) {g : Unitriangular n R} (hg : ‖g‖ ≤ 1) :
    (map φ.toRingHom g).reduceCoeff = map (BoundedSeries.reduceCoeffHom φ) g.reduction :=
  ext fun i j => (BoundedSeries.reduceCoeffHom_residue φ (norm_le_one_iff.mp hg i j)).symm

theorem reduceCoeff_natural
    (φ : BoundedSeries R →+* BoundedSeries S)
    (ψ : PowerSeries (ResidueRing R) →+* PowerSeries (ResidueRing S))
    (h : ∀ x, ‖x‖ ≤ 1 → BoundedSeries.reduceCoeff (φ x) = ψ (BoundedSeries.reduceCoeff x))
    (hg : ‖g‖ ≤ 1) :
    (map φ g).reduceCoeff = map ψ g.reduceCoeff :=
  ext fun i j => h _ (norm_le_one_iff.mp hg i j)

theorem reduceCoeff_map_map (φ : ContractiveHom R S) (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.map φ).toRingHom g).reduceCoeff =
      map (PowerSeries.map (ResidueRing.map φ)) g.reduceCoeff :=
  reduceCoeff_natural _ _ (fun _ => BoundedSeries.reduceCoeff_map φ) hg

theorem reduceCoeff_reparam {x : BoundedSeries R}
    (hx : BoundedSeries.constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.reparam x).toRingHom g).reduceCoeff =
      map (PowerSeries.reparam (BoundedSeries.reduceCoeff x)) g.reduceCoeff :=
  reduceCoeff_natural _ _ (fun _ => BoundedSeries.reduceCoeff_reparam hx hx') hg

end

section

public def reduceCoeff₂ (g : Unitriangular n (BoundedSeries (BoundedSeries R))) :
    Unitriangular n (PowerSeries (PowerSeries (ResidueRing R))) :=
  map BoundedSeries.residueSeries₂ g.reduction

@[simp] theorem reduceCoeff₂_apply (g : Unitriangular n (BoundedSeries (BoundedSeries R))) (i j) :
    g.reduceCoeff₂ i j = BoundedSeries.reduceCoeff₂ (g i j) := rfl

@[simp] theorem reduceCoeff₂_one : reduceCoeff₂ (1 :
    Unitriangular n (BoundedSeries (BoundedSeries R))) = 1 := by simp [reduceCoeff₂]

variable {g h : Unitriangular n (BoundedSeries (BoundedSeries R))}

theorem reduceCoeff₂_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff₂ (g * h) = g.reduceCoeff₂ * h.reduceCoeff₂ := by
  simp [reduceCoeff₂, reduction_mul hg hh]

theorem reduceCoeff₂_inv (hg : ‖g‖ ≤ 1) : reduceCoeff₂ g⁻¹ = g.reduceCoeff₂⁻¹ := by
  simp [reduceCoeff₂, reduction_inv hg]

theorem reduceCoeff₂_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff₂ (g / h) = g.reduceCoeff₂ / h.reduceCoeff₂ := by
  simp [reduceCoeff₂, reduction_div hg hh]

@[simp] theorem reduceCoeff₂_C (g : Unitriangular n (BoundedSeries R)) :
    (map BoundedSeries.C.toRingHom g).reduceCoeff₂ = map PowerSeries.C g.reduceCoeff :=
  ext fun _ _ => BoundedSeries.reduceCoeff₂_C _

theorem reduceCoeff₂_reparam {x : BoundedSeries (BoundedSeries R)}
    (hx : BoundedSeries.constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.reparam x).toRingHom g).reduceCoeff₂ =
      map (PowerSeries.reparam (BoundedSeries.reduceCoeff₂ x)) g.reduceCoeff₂ :=
  ext fun i j => BoundedSeries.reduceCoeff₂_reparam hx hx' (norm_le_one_iff.mp hg i j)

end

variable {g : Unitriangular n (BoundedSeries R)}

theorem reduceCoeff₂_natural
    (φ : BoundedSeries R →+* BoundedSeries (BoundedSeries S))
    (ψ : PowerSeries (ResidueRing R) →+* PowerSeries (PowerSeries (ResidueRing S)))
    (h : ∀ x, ‖x‖ ≤ 1 → BoundedSeries.reduceCoeff₂ (φ x) = ψ (BoundedSeries.reduceCoeff x))
    (hg : ‖g‖ ≤ 1) :
    (map φ g).reduceCoeff₂ = map ψ g.reduceCoeff :=
  ext fun i j => h _ (norm_le_one_iff.mp hg i j)

theorem reduceCoeff₂_translate (hg : ‖g‖ ≤ 1) :
    (map BoundedSeries.translate.toRingHom g).reduceCoeff₂ =
      map PowerSeries.translate g.reduceCoeff :=
  reduceCoeff₂_natural _ _ (fun _ => BoundedSeries.reduceCoeff₂_translate) hg

theorem reduceCoeff₂_map (φ : ContractiveHom R (BoundedSeries S)) (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.map φ).toRingHom g).reduceCoeff₂ =
      map (PowerSeries.map (BoundedSeries.reduceCoeffHom φ)) g.reduceCoeff :=
  reduceCoeff₂_natural _ _ (fun _ => BoundedSeries.reduceCoeff₂_map φ) hg

end OAI.LinearAlgebra.Unitriangular
end


-- === MODULE OAI.LinearAlgebra.Unitriangular.Degree ===
section

section

open Polynomial

namespace OAI.LinearAlgebra.Unitriangular

variable {n d d' : ℕ} {R : Type*} [CommRing R] {g h : Unitriangular n R[X]}

public def WeightedDegreeLE (g : Unitriangular n R[X]) (d : ℕ) : Prop :=
  ∀ i j, (g i j).natDegree ≤ (j.val - i.val) * d

namespace WeightedDegreeLE

theorem of_entry (hg : ∀ i j, (g i j).natDegree ≤ d) :
    g.WeightedDegreeLE d := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (hg i j).trans (Nat.le_mul_of_pos_left d (by omega))
  · simp
  · simp [g.below_diag_zero hij]

theorem entry (hg : g.WeightedDegreeLE d) (i j) : (g i j).natDegree ≤ n * d :=
  (hg i j).trans (Nat.mul_le_mul_right d (by omega))

theorem mono (hg : g.WeightedDegreeLE d) (h : d ≤ d') : g.WeightedDegreeLE d' :=
  fun i j => (hg i j).trans (Nat.mul_le_mul_left _ h)

theorem one : (1 : Unitriangular n R[X]).WeightedDegreeLE d :=
  of_entry fun _ _ => by rw [one_apply]; split <;> simp

private theorem term (hg : g.WeightedDegreeLE d) (i k j)
    (hh : i ≤ k → (h k j).natDegree ≤ (j.val - k.val) * d) :
    (g i k * h k j).natDegree ≤ (j.val - i.val) * d := by
  rcases le_or_gt i k with hik | hik
  · rcases le_or_gt k j with hkj | hkj
    · rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, add_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add (hg i k) (hh hik))
    · simp [h.below_diag_zero hkj]
  · simp [g.below_diag_zero hik]

theorem mul (hg : g.WeightedDegreeLE d) (hh : h.WeightedDegreeLE d) :
    (g * h).WeightedDegreeLE d := by
  intro i j
  rw [mul_apply]
  apply natDegree_sum_le_of_forall_le
  exact fun k _ => hg.term i k j (fun _ => hh k j)

theorem inv (hg : g.WeightedDegreeLE d) : g⁻¹.WeightedDegreeLE d := by
  intro i j
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have e : g⁻¹ i j = (1 : Unitriangular n R[X]) i j -
        ∑ k ∈ Finset.univ.erase i, g i k * g⁻¹ k j := by
      rw [← mul_inv_cancel g, mul_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), diag_one, one_mul, add_sub_cancel_right]
    rw [e]
    refine (natDegree_sub_le ..).trans (max_le (one i j) ?_)
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact hg.term i k j fun hik => ih k (lt_of_le_of_ne hik (Ne.symm (Finset.mem_erase.mp hk).1))

theorem div (hg : g.WeightedDegreeLE d) (hh : h.WeightedDegreeLE d) :
    (g / h).WeightedDegreeLE d := by
  rw [div_eq_mul_inv]
  exact hg.mul hh.inv

end WeightedDegreeLE
end OAI.LinearAlgebra.Unitriangular
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction ===
section

section

noncomputable section

open OAI.Analysis.Nonarchimedean Reduction

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra

universe u

public structure FrameAction (n : ℕ) (ι : Type) where
  
  rank : ι → ℕ
  act {R : Type u} [CommRing R] (g : Unitriangular n R) (x : ι → R) : ι → R
  one_act {R : Type u} [CommRing R] (x : ι → R) : act 1 x = x
  mul_act {R : Type u} [CommRing R] (g h : Unitriangular n R) (x : ι → R) :
    act (g * h) x = act g (act h x)
  map_act {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
      (g : Unitriangular n R) (x : ι → R) :
    f ∘ act g x = act (Unitriangular.map f g) (f ∘ x)
  triangular {R : Type u} [CommRing R] (g : Unitriangular n R) (x y : ι → R) (i : ι)
    (h : ∀ j, rank j < rank i → x j = y j) :
    act g x i - x i = act g y i - y i

namespace FrameAction

section Basic

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) {R S : Type u}

section Ring

variable [CommRing R] [CommRing S]

@[simp] theorem one_act_eq (x : ι → R) : U.act 1 x = x := U.one_act x

@[simp] theorem act_inv_act (g : Unitriangular n R) (x : ι → R) :
    U.act g (U.act g⁻¹ x) = x := by
  rw [← U.mul_act, mul_inv_cancel, U.one_act]

@[simp] theorem inv_act_act (g : Unitriangular n R) (x : ι → R) :
    U.act g⁻¹ (U.act g x) = x := by
  rw [← U.mul_act, inv_mul_cancel, U.one_act]

theorem div_act_act (g h : Unitriangular n R) (x : ι → R) :
    U.act (g / h) (U.act h x) = U.act g x := by
  rw [← U.mul_act, div_mul_cancel]

theorem map_act_apply (f : R →+* S) (g : Unitriangular n R) (x : ι → R) (i : ι) :
    f (U.act g x i) = U.act (Unitriangular.map f g) (f ∘ x) i :=
  congr_fun (U.map_act f g x) i

theorem act_mem {σ : Type*} [SetLike σ R] [SubringClass σ R] (s : σ)
    {g : Unitriangular n R} {x : ι → R} (hg : ∀ i j, g i j ∈ s) (hx : ∀ i, x i ∈ s) :
    ∀ i, U.act g x i ∈ s := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_subtype s hg
  let y : ι → s := fun i => ⟨x i, hx i⟩
  rw [show x = SubringClass.subtype s ∘ y from rfl, ← U.map_act]
  exact fun i => (U.act g y i).property

open Polynomial

public def WoundStabilizer (x : ι → R) : Prop :=
  ∀ g : Unitriangular n R[X], Unitriangular.map (evalRingHom 0) g = 1 →
    U.act g (C ∘ x) = C ∘ x → g = 1

variable {U}

theorem WoundStabilizer.act {x : ι → R} (hx : U.WoundStabilizer x) (g : Unitriangular n R) :
    U.WoundStabilizer (U.act g x) := by
  intro h h0 he
  let g' := Unitriangular.map C g
  rw [U.map_act] at he
  have H : g'⁻¹ * h * g' = 1 := by
    apply hx
    · rw [map_mul, map_mul, h0, map_inv, mul_one, inv_mul_cancel]
    · rw [U.mul_act, U.mul_act, he, inv_act_act]
  simpa only [mul_inv_cancel_left, mul_assoc, mul_inv_cancel, mul_one]
    using congrArg (fun z => g' * z * g'⁻¹) H

theorem WoundStabilizer.of_map {x : ι → R} (f : R →+* S) (hf : Function.Injective f)
    (hx : U.WoundStabilizer (f ∘ x)) : U.WoundStabilizer x := by
  intro g h0 he
  let φ := mapRingHom f
  have inj : Function.Injective φ := map_injective f hf
  have hX : C ∘ f ∘ x = φ ∘ C ∘ x := by
    funext i
    exact (map_C f).symm
  apply Unitriangular.map_injective inj
  rw [map_one]
  apply hx
  · have hc : (evalRingHom 0).comp φ = f.comp (evalRingHom 0) := by
      exact RingHom.ext fun p => eval_zero_map f p
    rw [← Unitriangular.map_comp, hc, Unitriangular.map_comp, h0, map_one]
  · rw [hX, ← U.map_act, he]

end Ring

variable [Fintype ι]
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {g : Unitriangular n R} {x : ι → R}

public def WoundReduction (x : ι → R) : Prop :=
  ‖x‖ ≤ 1 ∧ U.WoundStabilizer (residue ∘ x)

theorem norm_act_le (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖U.act g x‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_ball hg
  obtain ⟨x, rfl⟩ := exists_ball_comp hx
  rw [← map_act]
  exact norm_ball_comp _

theorem residue_act (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    residue ∘ U.act g x = U.act g.reduction (residue ∘ x) := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_ball hg
  obtain ⟨x, rfl⟩ := exists_ball_comp hx
  rw [← map_act, residue_comp_ball, Unitriangular.reduction_ball, residue_comp_ball, map_act]

variable {U}

theorem WoundReduction.act (hx : U.WoundReduction x) (hg : ‖g‖ ≤ 1) :
    U.WoundReduction (U.act g x) := by
  refine ⟨U.norm_act_le hg hx.1, ?_⟩
  rw [U.residue_act hg hx.1]
  exact hx.2.act _

theorem WoundReduction.of_map (f : ContractiveHom R S) (hf : Isometry f) (hx : U.WoundReduction (f ∘ x)) :
    U.WoundReduction x := by
  have hx' : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [← hf.norm_map_of_map_zero (map_zero _)]
    exact (norm_le_pi_norm (f ∘ x) i).trans hx.1
  refine ⟨hx', WoundStabilizer.of_map (ResidueRing.map f)
    (Reduction.map_injective zero_lt_one hf) ?_⟩
  rw [← residue_comp_map f hx']
  exact hx.2

end Basic

section Degree

open Polynomial

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) [Fintype ι]

private theorem mv_bound {σ : Type u} (Q : MvPolynomial σ ℤ) :
    ∃ N : ℕ, ∀ {R : Type u} [CommRing R] {d : ℕ} (s : σ → R[X]),
      (∀ i, (s i).natDegree ≤ d) →
      (MvPolynomial.eval₂Hom (Int.castRingHom _) s Q).natDegree ≤ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C z =>
    exact ⟨0, fun _ _ => by simp⟩
  | add P Q ihP ihQ =>
    obtain ⟨M, hP⟩ := ihP
    obtain ⟨N, hQ⟩ := ihQ
    refine ⟨max M N, fun {R} _ {d} s hs => ?_⟩
    rw [map_add]
    exact (natDegree_add_le ..).trans (max_le
      ((hP s hs).trans (Nat.mul_le_mul_right d (le_max_left ..)))
      ((hQ s hs).trans (Nat.mul_le_mul_right d (le_max_right ..))))
  | mul_X P i ih =>
    obtain ⟨M, hP⟩ := ih
    refine ⟨M + 1, fun s hs => ?_⟩
    rw [map_mul, MvPolynomial.eval₂Hom_X', Nat.succ_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (hP s hs) (hs i))

private theorem exists_bound :
    ∃ N : ℕ, ∀ {R : Type u} [CommRing R] {d : ℕ} {g : Unitriangular n R[X]} {x : ι → R[X]},
      g.WeightedDegreeLE d → (∀ i, (x i).natDegree ≤ d) →
        ∀ i, (U.act g x i).natDegree ≤ N * d := by
  
  let σ := ULift.{u} (Unitriangular.UpperIndex n ⊕ ι)
  let A := MvPolynomial σ ℤ
  let G : Unitriangular n A := Unitriangular.ofUpper fun i => MvPolynomial.X ⟨.inl i⟩
  let Y : ι → A := fun i => MvPolynomial.X ⟨.inr i⟩
  choose N hN using fun i => mv_bound (U.act G Y i)
  refine ⟨(Finset.univ.sup N) * (n+1), ?_⟩
  intro R _ d g x hg hx i
  let s (i : σ) := i.down.elim (Unitriangular.upperEquiv g) x
  let f := MvPolynomial.eval₂Hom (Int.castRingHom _) s
  have eg : Unitriangular.map f G = g := Unitriangular.ext_lt fun i j h => by
    simp [G, f, Unitriangular.ofUpper_apply _ h, s]
  have ex : f ∘ Y = x := funext fun i => by simp [f, Y, s]
  rw [← eg, ← ex, ← U.map_act_apply, Nat.mul_assoc]
  refine (hN i s ?_).trans (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))
  rintro ⟨i | i⟩
  · exact (hg.entry i.1.1 i.1.2).trans (Nat.mul_le_mul_right d (Nat.le_succ n))
  · exact (hx i).trans (Nat.le_mul_of_pos_left d (Nat.succ_pos n))

public def degree : ℕ :=
  (exists_bound U).choose

theorem degree_act {R : Type u} [CommRing R] {d : ℕ} {g : Unitriangular n R[X]} {x : ι → R[X]}
    (hg : g.WeightedDegreeLE d) (hx : ∀ i, (x i).natDegree ≤ d) (i : ι) :
    (U.act g x i).natDegree ≤ U.degree * d :=
  (exists_bound U).choose_spec hg hx i

end Degree

open OAI.RingTheory

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) {R : Type u}

theorem reduceCoeff_act [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
    [Fintype ι] {g : Unitriangular n (BoundedSeries R)} {x : ι → BoundedSeries R}
    (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    BoundedSeries.reduceCoeff ∘ U.act g x =
      U.act g.reduceCoeff (BoundedSeries.reduceCoeff ∘ x) := by
  change BoundedSeries.residueSeries ∘ residue ∘ _ =
    U.act g.reduceCoeff (BoundedSeries.residueSeries ∘ residue ∘ x)
  rw [U.residue_act hg hx, U.map_act]; rfl

theorem woundStabilizer_iff_polynomial_series [CommRing R] (x : ι → R) :
    U.WoundStabilizer x ↔
    ∀ g : Unitriangular n (PowerSeries R), (∀ i j, PowerSeries.IsPolynomial (g i j)) →
      Unitriangular.map PowerSeries.constantCoeff g = 1 →
      U.act g (PowerSeries.C ∘ x) = PowerSeries.C ∘ x → g = 1 := by
  let f : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have hf : Function.Injective f := Polynomial.coe_injective _
  have hf₀ : PowerSeries.constantCoeff.comp f = Polynomial.evalRingHom 0 := by
    apply Polynomial.ringHom_ext <;> simp [f]
  have hc : PowerSeries.C ∘ x = f ∘ Polynomial.C ∘ x :=
    funext fun _ => (Polynomial.coe_C _).symm
  rw [hc]
  constructor
  · intro h g hg h₀ ha
    obtain ⟨g, rfl⟩ := Unitriangular.exists_map f hg
    rw [← Unitriangular.map_comp, hf₀] at h₀
    rw [← U.map_act] at ha
    have hg1 := h g h₀ (funext fun i => hf (congrFun ha i))
    rw [hg1, map_one]
  · intro h g h₀ ha
    apply Unitriangular.map_injective hf
    rw [map_one]
    exact h _ (fun i j => ⟨g i j, rfl⟩) (by rw [← Unitriangular.map_comp, hf₀, h₀])
      (by rw [← U.map_act, ha])

end FrameAction

end OAI.AlgebraicGeometry.Resolution.Arcs
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.Plucker ===
section

section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Plucker

open OAI.LinearAlgebra Matrix Function

universe u

variable {n d r : ℕ} {ι : Type} {R S : Type u} [CommRing R] [CommRing S]

public abbrev Word (n d : ℕ) := Fin d → Option (Fin n)

public def letter (Y : Fin n → R) : Option (Fin n) → R
  | none => 1
  | some i => Y i

public def word (Y : Fin n → R) (a : Word n d) := ∏ i, letter Y (a i)

theorem map_letter (f : R →+* S) (Y : Fin n → R) (i) :
    f (letter Y i) = letter (f ∘ Y) i := by
  cases i <;> simp [letter]

theorem map_word (f : R →+* S) (Y : Fin n → R) (a : Word n d) :
    f (word Y a) = word (f ∘ Y) a := by
  simp only [word, map_prod, map_letter]

public abbrev Coordinate (n d r : ℕ) (ι : Type) :=
  (Fin r → Word n d) ⊕ (ι × Fin n)

public def mark (w : Coordinate n d r ι → R) (Y : Fin n → R) (i : ι) : R :=
  ∑ j, w (.inr (i, j)) * Y j

theorem map_mark (f : R →+* S) (w : Coordinate n d r ι → R) (Y : Fin n → R) :
    f ∘ mark w Y = mark (f ∘ w) (f ∘ Y) := by
  funext i
  simp [mark]

public def SatisfiesEquations (w : Coordinate n d r ι → R) (Y : Fin n → R) : Prop :=
  ∀ (s : Fin r → Word n d) (j : Fin r),
    ∑ a, w (.inl (update s j a)) * word Y a = 0

theorem SatisfiesEquations.map {w : Coordinate n d r ι → R} {Y : Fin n → R}
    (h : SatisfiesEquations w Y) (f : R →+* S) :
    SatisfiesEquations (f ∘ w) (f ∘ Y) := by
  intro s j
  simpa only [map_sum, map_mul, map_word, map_zero, Function.comp_apply] using congrArg f (h s j)

public def SpansRelations {D : Type u} [NormedField D]
    (w : Coordinate n d r ι → D) (f : D →+* R) (Y : Fin n → R) : Prop :=
  ∃ s : Fin r → Word n d, ‖w (.inl s)‖ = 1 ∧
    ∀ ℓ : Word n d → D, ∑ a, f (ℓ a) * word Y a = 0 →
      ∀ a, w (.inl s) * ℓ a = ∑ j, ℓ (s j) * w (.inl (update s j a))

section tensor
variable {I : Type}

public def tensor (d : ℕ) (A : Matrix I I R) :
    Matrix (Fin d → I) (Fin d → I) R :=
  of fun s t => ∏ j, A (s j) (t j)

private theorem tensor_map (d : ℕ) (f : R →+* S) (A : Matrix I I R) :
    tensor d (A.map f) = (tensor d A).map f := by
  ext
  simp [tensor]

private theorem tensor_mul [Fintype I] (d : ℕ) (A B : Matrix I I R) :
    tensor d (A * B) = tensor d A * tensor d B := by
  ext s t
  simp only [tensor, of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem tensor_one [DecidableEq I] (d : ℕ) :
    tensor d (1 : Matrix I I R) = 1 := by
  ext s t
  rcases eq_or_ne s t with rfl | h
  · simp [tensor]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, tensor, of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

private def IsRankTriangular (A : Matrix I I R) (k : I → ℕ) : Prop :=
  (∀ i, A i i = 1) ∧ ∀ i j, A i j ≠ 0 → i ≠ j → k i < k j

private theorem IsRankTriangular.tensor {A : Matrix I I R} {k : I → ℕ}
    (h : IsRankTriangular A k) (d : ℕ) :
    IsRankTriangular (Plucker.tensor d A) (fun s => ∑ j, k (s j)) := by
  refine ⟨fun s => by simp [Plucker.tensor, h.1], ?_⟩
  intro s t hn hne
  have hlt j : s j ≠ t j → k (s j) < k (t j) :=
    h.2 _ _ (fun e => hn (Finset.prod_eq_zero (Finset.mem_univ j) e))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, hlt _ hj⟩
  rcases eq_or_ne (s i) (t i) with e | e
  · rw [e]
  · exact (hlt i e).le

private theorem IsRankTriangular.vecMul [Fintype I] {A : Matrix I I R} {k : I → ℕ}
    (h : IsRankTriangular A k) (x y : I → R) (j : I)
    (he : ∀ i, k i < k j → x i = y i) :
    (x ᵥ* A) j - x j = (y ᵥ* A) j - y j := by
  classical
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i => y i * A i j) (Finset.mem_univ j)]
  simp only [h.1, mul_one, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases eq_or_ne (A i j) 0 with e | e
  · simp [e]
  · rw [he i (h.2 i j e (Finset.mem_erase.mp hi).1)]

private theorem tensor_contract [Fintype I] (A : Matrix I I R)
    (v : (Fin d → I) → R) (x : I → R) (t : Fin d → I) (j : Fin d)
    (h : ∀ s, ∑ i, v (update s j i) * (A *ᵥ x) i = 0) :
    ∑ a, (v ᵥ* tensor d A) (update t j a) * x a = 0 := by
  let e := (Equiv.piSplitAt j (fun _ => I)).symm
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm, ← e.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun b _ => ?_
  let s := e (t j, b)
  have ins (i : I) : e (i, b) = update s j i := by
    funext k
    rcases eq_or_ne k j with rfl | h <;>
      simp [e, s, Equiv.piSplitAt_symm_apply, *]
  let c := ∏ k ∈ Finset.univ.erase j, A (s k) (t k)
  rw [← zero_mul c, ← h s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ins, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : tensor d A (update s j i) (update t j a) = A i a * c := by
    rw [tensor, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        update_self, update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  rw [hz]
  ac_rfl

end tensor

private theorem unitriangular_rankTriangular (g : Unitriangular n R) :
    IsRankTriangular g.toMatrix Fin.val := by
  refine ⟨g.diag_one, fun i j h hne => ?_⟩
  exact hne.lt_or_gt.resolve_right fun hh => h (g.below_diag_zero hh)

public def letterMatrix (g : Unitriangular n R) : Matrix (Option (Fin n)) (Option (Fin n)) R :=
  of fun
    | none, none => 1
    | some i, some j => g i j
    | _, _ => 0

private theorem letter_actVec (g : Unitriangular n R) (Y : Fin n → R) (i) :
    letter (g.actVec Y) i = ∑ j, letterMatrix g i j * letter Y j := by
  cases i <;> simp [letterMatrix, letter, Fintype.sum_option, Unitriangular.actVec_apply]

private theorem letterMatrix_mul (g h : Unitriangular n R) :
    letterMatrix (g * h) = letterMatrix g * letterMatrix h := by
  ext (_ | i) (_ | j) <;>
    simp [letterMatrix, Matrix.mul_apply, Fintype.sum_option, Unitriangular.mul_apply]

private theorem letterMatrix_one : letterMatrix (1 : Unitriangular n R) = 1 := by
  ext (_ | i) (_ | j) <;> simp [letterMatrix, Matrix.one_apply, Unitriangular.one_apply]

private theorem letterMatrix_map (f : R →+* S) (g : Unitriangular n R) :
    letterMatrix (Unitriangular.map f g) = (letterMatrix g).map f := by
  ext (_ | i) (_ | j) <;> simp [letterMatrix]

private theorem letterMatrix_triangular (g : Unitriangular n R) :
    IsRankTriangular (letterMatrix g) (fun i => i.elim 0 Fin.val) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i) <;> simp [letterMatrix]
  · rintro (_ | i) (_ | j) <;> simp [letterMatrix]
    exact (unitriangular_rankTriangular g).2 i j

public def wordMatrix (d : ℕ) (g : Unitriangular n R) : Matrix (Word n d) (Word n d) R :=
  tensor d (letterMatrix g)

theorem word_actVec (d : ℕ) (g : Unitriangular n R) (Y : Fin n → R) :
    word (g.actVec Y) = wordMatrix d g *ᵥ word Y := by
  funext a
  simp only [word, Matrix.mulVec, dotProduct, letter_actVec, Fintype.prod_sum,
    Finset.prod_mul_distrib]
  rfl

theorem wordMatrix_mul (d : ℕ) (g h : Unitriangular n R) :
    wordMatrix d (g * h) = wordMatrix d g * wordMatrix d h := by
  simp only [wordMatrix, letterMatrix_mul, tensor_mul]

theorem wordMatrix_one (d : ℕ) : wordMatrix d (1 : Unitriangular n R) = 1 := by
  rw [wordMatrix, letterMatrix_one, tensor_one]

theorem wordMatrix_map (d : ℕ) (f : R →+* S) (g : Unitriangular n R) :
    wordMatrix d (Unitriangular.map f g) = (wordMatrix d g).map f := by
  simp only [wordMatrix, letterMatrix_map, tensor_map]

public def action (n d r : ℕ) (ι : Type) : FrameAction.{u} n (Coordinate n d r ι) where
  rank
    | .inl s => ∑ j, ∑ k, (s j k).elim 0 Fin.val
    | .inr ij => ij.2.val
  act g w := Sum.elim
    ((w ∘ Sum.inl) ᵥ* tensor r (wordMatrix d g⁻¹))
    (fun ij => ((fun k => w (.inr (ij.1, k))) ᵥ* g⁻¹.toMatrix) ij.2)
  one_act w := by
    rw [inv_one, wordMatrix_one, tensor_one, Unitriangular.toMatrix_one]
    funext i
    cases i <;> simp
  mul_act g h w := by
    rw [_root_.mul_inv_rev, wordMatrix_mul, tensor_mul, Unitriangular.toMatrix_mul]
    simp only [← vecMul_vecMul]
    rfl
  map_act f g w := by
    rw [← map_inv, wordMatrix_map, tensor_map]
    funext i
    cases i <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      RingHom.map_vecMul] <;> rfl
  triangular g w w' i h := by
    rcases i with s | ⟨i, j⟩
    · exact (((letterMatrix_triangular g⁻¹).tensor d).tensor r).vecMul _ _ s (fun t => h (.inl t))
    · exact (unitriangular_rankTriangular g⁻¹).vecMul _ _ j (fun k => h (.inr (i, k)))

theorem act_inl (g : Unitriangular n R) (w : Coordinate n d r ι → R) :
    (action n d r ι).act g w ∘ Sum.inl = (w ∘ Sum.inl) ᵥ* tensor r (wordMatrix d g⁻¹) := rfl

theorem act_inr (g : Unitriangular n R) (w : Coordinate n d r ι → R) (i : ι) (j : Fin n) :
    (action n d r ι).act g w (.inr (i, j)) =
      ((fun k => w (.inr (i, k))) ᵥ* g⁻¹.toMatrix) j := rfl

theorem mark_act (g : Unitriangular n R) (w : Coordinate n d r ι → R) (Y : Fin n → R) :
    mark ((action n d r ι).act g w) (g.actVec Y) = mark w Y := by
  funext i
  change (fun j => w (.inr (i, j))) ᵥ* g⁻¹.toMatrix ⬝ᵥ (g.toMatrix *ᵥ Y) = _
  rw [dotProduct_mulVec, vecMul_vecMul, ← Unitriangular.toMatrix_mul,
    inv_mul_cancel, Unitriangular.toMatrix_one, vecMul_one]
  rfl

theorem SatisfiesEquations.act {w : Coordinate n d r ι → R} {Y : Fin n → R}
    (h : SatisfiesEquations w Y) (g : Unitriangular n R) :
    SatisfiesEquations ((action n d r ι).act g w) (g.actVec Y) := by
  intro t j
  refine tensor_contract _ _ _ _ _ fun s => ?_
  rw [← word_actVec, ← Unitriangular.actVec_mul, inv_mul_cancel, Unitriangular.actVec_one]
  exact h s j

section Minors
variable {I J : Type}

private def minors (A : Matrix (Fin r) I R) (s : Fin r → I) :=
  det (A.submatrix id s)

private theorem minors_map (A : Matrix (Fin r) I R) (f : R →+* S) (s) :
    f (minors A s) = minors (A.map f) s :=
  f.map_det _

private theorem minors_mem (coordinateRing : Subring R) (A : Matrix (Fin r) I R)
    (h : ∀ i j, A i j ∈ coordinateRing) (s) : minors A s ∈ coordinateRing := by
  rw [minors, det_apply']
  exact sum_mem fun _ _ =>
    coordinateRing.mul_mem (intCast_mem coordinateRing _) (prod_mem fun _ _ => h _ _)

private theorem minors_mul [Fintype I] (A : Matrix (Fin r) I R)
    (B : Matrix I J R) (t : Fin r → J) :
    minors (A * B) t = ∑ s, minors A s * ∏ j, B (s j) (t j) := by
  simp only [minors, det_apply', submatrix_apply, id_eq, Matrix.mul_apply,
    Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem minors_update (A : Matrix (Fin r) I R) (s) (j) (a) :
    minors A (update s j a) = (A.submatrix id s).cramer (A.col a) j := by
  rw [minors, cramer_apply]
  congr 1
  ext i k
  rcases eq_or_ne k j with rfl | h <;>
    simp [*, Matrix.col]

private theorem minors_reconstruct (A : Matrix (Fin r) I R)
    (v : Fin r → R) (s) (a) :
    minors A s * (v ᵥ* A) a = ∑ j, (v ᵥ* A) (s j) * minors A (update s j a) := by
  let T := A.submatrix id s
  simp only [minors_update]
  change T.det * (v ⬝ᵥ A.col a) = (v ᵥ* T) ⬝ᵥ T.cramer (A.col a)
  rw [← dotProduct_mulVec, mulVec_cramer, dotProduct_smul]
  rfl

private theorem minors_contract [Fintype I] (A : Matrix (Fin r) I R)
    (x : I → R) (h : A *ᵥ x = 0) (s) (j) :
    ∑ a, minors A (update s j a) * x a = 0 := by
  simp only [minors_update, cramer_eq_adjugate_mulVec]
  let T := A.submatrix id s
  change ((T.adjugate * A) *ᵥ x) j = 0
  rw [← mulVec_mulVec, h, mulVec_zero]
  rfl

private theorem exists_minor [Fintype I] [Nontrivial R]
    (A : Matrix (Fin r) I R) (B : Matrix I (Fin r) R) (h : A * B = 1) :
    ∃ s, minors A s ≠ 0 := by
  by_contra! hz
  have he : minors (A * B) id = 0 := by simp [minors_mul, hz]
  rw [h, minors, submatrix_id_id, det_one] at he
  exact one_ne_zero he

private theorem row_basis {K : Type u} [Field K] [Fintype I] (t : Set (I → K)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) I K) (B : Matrix I (Fin r) K),
      A * B = 1 ∧ (∀ i, A.row i ∈ t) ∧
        Submodule.span K t ≤ LinearMap.range A.vecMulLinear := by
  classical
  obtain ⟨b, hs, hb, hi⟩ := exists_linearIndependent K t
  have := hi.finite
  let := Fintype.ofFinite b
  let e := (Fintype.equivFin b).symm
  let A := of (fun i => (e i).val)
  have hinj : Injective (toLin' Aᵀ) :=
    mulVec_injective_iff.mpr (hi.comp e e.injective)
  obtain ⟨g, hg⟩ := (toLin' Aᵀ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨B, rfl⟩ := toLin'.surjective g
  refine ⟨_, A, Bᵀ, ?_, fun i => hs (e i).2, ?_⟩
  · apply transpose_injective
    rw [transpose_mul, transpose_transpose, transpose_one]
    apply toLin'.injective
    rw [toLin'_mul, hg, toLin'_one]
  · rw [← hb, Submodule.span_le]
    intro x hx
    obtain ⟨i, h⟩ := e.surjective ⟨x, hx⟩
    refine ⟨Pi.single i 1, ?_⟩
    change Pi.single i 1 ᵥ* A = x
    rw [single_vecMul, one_smul]
    exact congrArg Subtype.val h

end Minors

variable {D L : Type u} [NormedField D] [NormedField L]

private theorem normalizer {I : Type} [Fintype I] (coordinateRing : Subring D)
    (hscale : ∀ x : D, ∃ a ∈ coordinateRing, ‖a‖ = ‖x‖)
    (v : I → D) (hv : ∃ s, v s ≠ 0) :
    ∃ a ∈ coordinateRing, (∀ t, ‖a * v t‖ ≤ 1) ∧ ∃ s, ‖a * v s‖ = 1 := by
  obtain ⟨s₀, hs₀⟩ := hv
  obtain ⟨s, -, hs⟩ := Finset.univ.exists_max_image
    (fun t => ‖v t‖) ⟨s₀, Finset.mem_univ _⟩
  have hpos := (norm_pos_iff.mpr hs₀).trans_le (hs s₀ (Finset.mem_univ _))
  obtain ⟨a, ha, he⟩ := hscale (v s)⁻¹
  have eqn : ‖a * v s‖ = 1 := by
    rw [norm_mul, he, norm_inv, inv_mul_cancel₀ hpos.ne']
  refine ⟨a, ha, fun t => ?_, s, eqn⟩
  rw [← eqn, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hs t (Finset.mem_univ _)) (norm_nonneg _)

theorem exists_integral_coordinates [Fintype ι] (d : ℕ) (f : D →+* L)
    (coordinateRing : Subring D)
    (hscale : ∀ x : D, ∃ a ∈ coordinateRing, ‖a‖ = ‖x‖)
    (y Y : Fin n → L) (g : Unitriangular n D) (hY : Y = (Unitriangular.map f g).actVec y)
    (hon : ∀ c : Fin n → D, ‖∑ j, f (c j) * Y j‖ ≤ 1 → ∀ j, ‖c j‖ ≤ 1)
    (hrel : ∀ ℓ : Word n d → D, ∑ a, f (ℓ a) * word y a = 0 →
      ℓ ∈ Submodule.span D {l | (∀ a, l a ∈ coordinateRing) ∧ ∑ a, f (l a) * word y a = 0})
    (μ : ι → L) (hμ : ∀ i, ‖μ i‖ ≤ 1)
    (hm : ∀ i, ∃ c : Fin n → D, (∀ j, c j ∈ coordinateRing) ∧ ∑ j, f (c j) * y j = μ i) :
    ∃ (r : ℕ) (u : Coordinate n d r ι → D),
      let w := (action n d r ι).act g u
      (∀ i, u i ∈ coordinateRing) ∧ ‖w‖ ≤ 1 ∧
        mark (f ∘ w) Y = μ ∧ SatisfiesEquations (f ∘ w) Y ∧ SpansRelations w f Y := by
  
  obtain ⟨r, A, B, hAB, hA, hspan⟩ := row_basis
    {l : Word n d → D | (∀ a, l a ∈ coordinateRing) ∧ ∑ a, f (l a) * word y a = 0}
  let A' := A * wordMatrix d g⁻¹
  have hAB' : A' * (wordMatrix d g * B) = 1 := by
    dsimp only [A']
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wordMatrix d g⁻¹),
      ← wordMatrix_mul, inv_mul_cancel, wordMatrix_one, Matrix.one_mul, hAB]
  obtain ⟨z, hz, hzle, s, hs⟩ :=
    normalizer coordinateRing hscale _ (exists_minor A' _ hAB')
  choose c hc he using hm
  let u : Coordinate n d r ι → D :=
    Sum.elim (z • minors A) (fun ij => c ij.1 ij.2)
  let w := (action n d r ι).act g u
  have hw (t) : w (.inl t) = z * minors A' t := by
    change (((action _ _ _ _).act g u) ∘ Sum.inl) t = _
    rw [act_inl]
    change ((z • minors A) ᵥ* _) t = _
    rw [smul_vecMul, minors_mul]
    rfl
  have mark₁ : mark (f ∘ w) Y = μ := by
    rw [FrameAction.map_act, hY, mark_act]
    exact funext he
  unfold w at hw
  refine ⟨r, u, ?_, ?_, mark₁, ?_, ?_⟩
  · rintro (t | ⟨i, j⟩)
    · exact coordinateRing.mul_mem hz (minors_mem coordinateRing A (fun i => (hA i).1) t)
    · exact hc i j
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro (t | ⟨i, j⟩)
    · rw [hw]
      exact hzle _
    · refine hon (fun k => w (.inr (i, k))) ?_ j
      change ‖mark (f ∘ w) Y i‖ ≤ 1
      rw [mark₁]
      exact hμ i
  · 
    rw [FrameAction.map_act, hY]
    apply SatisfiesEquations.act
    intro t j
    change ∑ a, f (z * minors A (update t j a)) * word y a = 0
    simp only [map_mul, minors_map, mul_assoc, ← Finset.mul_sum]
    rw [minors_contract, mul_zero]
    exact funext fun i => (hA i).2
  · refine ⟨s, by rw [hw]; exact hs, ?_⟩
    intro ℓ hℓ a
    
    change (f ∘ ℓ) ⬝ᵥ word Y = 0 at hℓ
    rw [hY, word_actVec, wordMatrix_map, dotProduct_mulVec] at hℓ
    have hrel₀ : ∑ a, f ((ℓ ᵥ* wordMatrix d g) a) * word y a = 0 := by
      simp only [RingHom.map_vecMul]
      exact hℓ
    obtain ⟨v, hv⟩ := hspan (hrel _ hrel₀)
    change v ᵥ* A = ℓ ᵥ* wordMatrix d g at hv
    have eq : v ᵥ* A' = ℓ := by
      rw [← vecMul_vecMul, hv, vecMul_vecMul, ← wordMatrix_mul,
        mul_inv_cancel, wordMatrix_one, vecMul_one]
    rw [← eq]
    simp only [hw]
    rw [mul_assoc, minors_reconstruct, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

end OAI.AlgebraicGeometry.Resolution.Arcs.Plucker
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.CartierFrame ===
section

section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean NormedSpace Unramified Plucker

universe u

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  (s : DefectField p n Z) {ι : Type} (X : ι → Z) (D : Subfield Z)

public def CartierFrame.InSpan {m : ℕ} (y : Fin m → s.completedField D) (x : Z) : Prop :=
  ∃ c : Fin m → D, (∀ i, (c i : Z) ∈ s.coordinateRing X) ∧
    (↑(∑ i, s.inclusion D (c i) * y i) : Z) = x

public structure CartierFrame where
  
  size : ℕ
  
  degree : ℕ
  
  rank : ℕ
  degree_ge : n * p + p + 1 ≤ degree
  
  basisChange : Unitriangular size D
  original : Fin size → s.completedField D
  vectors : Fin size → s.completedField D
  
  originalData : Coordinate size degree rank (Fin s.residueRank) → D
  
  axis : Fin n → s.completedField D
  original_mem : ∀ i, (original i : Z) ∈ s.allCoordinateRing
  frame : vectors = (Unitriangular.map (s.inclusion D) basisChange).actVec original
  orthonormal : OrthonormalFamily D vectors
  pBasis : IsOrthonormalPBasis p axis
  axis_mem_span : ∀ i, axis i ∈ Submodule.span D (Set.range vectors)
  coordinate_cover : ∀ i, CartierFrame.InSpan s X D original (s.coordinates i)
  one_cover : CartierFrame.InSpan s X D original 1
  originalData_mem : ∀ i, (originalData i : Z) ∈ s.coordinateRing X
  

  encoded :
    let data := (action size degree rank (Fin s.residueRank)).act basisChange originalData
    ‖data‖ ≤ 1 ∧
      (∀ i, (↑(mark (s.inclusion D ∘ data) vectors i) : Z) = s.marker i) ∧
      SatisfiesEquations (s.inclusion D ∘ data) vectors ∧ SpansRelations data (s.inclusion D) vectors
  

  cartier (x : s.completedField D) (hx : x ∈ Submodule.span D (Set.range vectors)) (hn : ‖x‖ ≤ 1) :
    ∃ (j : s.completedField D) (l : (Fin n → Fin p) → s.completedField D),
      j ∈ Submodule.span D (Set.range vectors) ∧ ‖j‖ = 1 ∧
      (∀ i, l i ∈ Submodule.span D (Set.range vectors)) ∧ (∀ i, ‖l i‖ ≤ 1) ∧
      j ^ p * x = ∑ i, (∏ t, axis t ^ (i t).val) * l i ^ p

variable {s X D}

namespace CartierFrame

variable (P : CartierFrame s X D)

public abbrev action := Plucker.action.{u} P.size P.degree P.rank (Fin s.residueRank)

public abbrev data := P.action.act P.basisChange P.originalData

public abbrev Covers := InSpan s X D P.original

theorem norm_data : ‖P.data‖ ≤ 1 := P.encoded.1

theorem mark_vectors_eq (i) : (↑(mark (s.inclusion D ∘ P.data) P.vectors i) : Z) = s.marker i :=
  P.encoded.2.1 i

theorem equations : SatisfiesEquations (s.inclusion D ∘ P.data) P.vectors :=
  P.encoded.2.2.1

theorem spansRelations : SpansRelations P.data (s.inclusion D) P.vectors :=
  P.encoded.2.2.2

theorem vectors_mem_span (i) : P.vectors i ∈ Submodule.span D (Set.range P.vectors) :=
  Submodule.subset_span (Set.mem_range_self _)

theorem frame_inv :
    P.original = (Unitriangular.map (s.inclusion D) P.basisChange⁻¹).actVec P.vectors := by
  rw [P.frame, ← Unitriangular.actVec_mul, ← map_mul, inv_mul_cancel, map_one, Unitriangular.actVec_one]

theorem original_mem_span (i) : P.original i ∈ Submodule.span D (Set.range P.vectors) := by
  rw [P.frame_inv, Unitriangular.actVec_apply]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (P.basisChange⁻¹ i j) (P.vectors_mem_span j)

theorem one_mem_span : (1 : s.completedField D) ∈ Submodule.span D (Set.range P.vectors) := by
  obtain ⟨c, -, hc⟩ := P.one_cover
  rw [← show ∑ i, s.inclusion D (c i) * P.original i = 1 from Subtype.ext hc]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (P.original_mem_span i)

theorem inclusion_mem_span (x : D) : s.inclusion D x ∈ Submodule.span D (Set.range P.vectors) := by
  rw [← mul_one (s.inclusion D x)]
  exact Submodule.smul_mem _ x P.one_mem_span

theorem exists_integral_coordinates (x : s.completedField D)
    (hx : x ∈ Submodule.span D (Set.range P.vectors)) (hn : ‖x‖ ≤ 1) :
    ∃ c : Fin P.size → D, (∑ i, s.inclusion D (c i) * P.vectors i) = x ∧ ∀ i, ‖c i‖ ≤ 1 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hx
  exact ⟨c, rfl, fun i => le_trans (P.orthonormal.coeff_le_univ c i) hn⟩

open Reduction Filter

private abbrev coefficientRing (s : DefectField p n Z) (X : ι → Z) (D : Subfield Z) : Subring D :=
  (s.coordinateRing X).comap D.subtype

variable [Finite ι]

private lemma polynomial_eq_coordinateRing (h : s.CoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    t.polynomial (coefficientRing s X D) = s.allCoordinateRing.comap (s.completedField D).subtype := by
  apply le_antisymm
  · exact t.polynomial_le (fun c => h.powered.coordinateRing_le c.2) s.coordinates_mem_allCoordinateRing
  have hle : s.allCoordinateRing ≤ (t.polynomial (coefficientRing s X D)).map
      (s.completedField D).subtype := by
    apply Subring.closure_le.mpr
    rintro x (hx | ⟨i, rfl⟩)
    · let c : coefficientRing s X D := ⟨⟨x, h.ground_le hx⟩, s.ground_le_coordinateRing X hx⟩
      exact ⟨_, t.algebraMap_mem_polynomial _ c, rfl⟩
    · exact ⟨_, t.variable_mem_polynomial _ i, rfl⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := hle hx
  exact (show y = x from Subtype.ext he) ▸ hy

private lemma scales (h : s.CoordinateBasis X D) (u : ℝ) (hu : 0 ≤ u) :
    ∃ c ∈ coefficientRing s X D, c⁻¹ ∈ coefficientRing s X D ∧ ‖c‖ = u := by
  rcases hu.eq_or_lt with he | hp
  · exact ⟨0, zero_mem _, by rw [inv_zero]; exact zero_mem _, norm_zero.trans he⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) _ hp
  exact ⟨Subfield.inclusion h.ground_le x, s.ground_le_coordinateRing X x.2,
    s.ground_le_coordinateRing X (x⁻¹).2, hx⟩

variable [Fact p.Prime] [CharP Z p]

private lemma exists_polynomial_basis (h : s.CompleteCoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    ∃ b : Fin n → s.completedField D, IsOrthonormalPBasis p b ∧ ∀ i, b i ∈ t.polynomial D := by
  let R := (t.polynomial D).map (s.completedField D).subtype
  have hd : (Subfield.closure (R : Set Z)).topologicalClosure = s.completedField D := by
    apply le_antisymm
    · refine Subfield.topologicalClosure_minimal _ (Subfield.closure_le.mpr ?_) (s.isClosed_completedField D)
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    apply s.completedField_le
    · exact fun x hx => (Subfield.closure _).le_topologicalClosure (Subfield.subset_closure
        ⟨_, t.algebraMap_mem_polynomial D ⟨x, hx⟩, rfl⟩)
    · exact fun i => (Subfield.closure _).le_topologicalClosure (Subfield.subset_closure
        ⟨_, t.variable_mem_polynomial D i, rfl⟩)
    · exact Subfield.isClosed_topologicalClosure _
  have hr : AllRadii R := by
    refine ⟨fun u hu => ?_⟩
    have := h.radii
    obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := D) _ hu
    exact ⟨⟨_, _, t.algebraMap_mem_polynomial D c, rfl⟩, hc⟩
  obtain ⟨b, hb, hm⟩ := exists_isOrthonormalPBasis_dense hd hr ⟨_, t.pBasis⟩ h.full
  refine ⟨b, hb, fun i => ?_⟩
  obtain ⟨x, hx, he⟩ := hm i
  exact (show x = b i from Subtype.ext he) ▸ hx

private lemma exists_grid [CompleteSpace Z] (h : s.CoordinateBasis X D) :
    ∃ t : MonomialGrid p D (s.completedCoordinate D), ∀ i, t.parameter i ∈ coefficientRing s X D := by
  obtain ⟨e, a, he⟩ := h.powered
  have at_axis (i) :
      ∃ (m : ℕ) (x : D), (m = 0 ∨ ∃ k, m = p ^ k) ∧
        s.completedCoordinate D i ^ m = algebraMap D (s.completedField D) x ∧
        x ∈ coefficientRing s X D ∧ ∀ j, e j = i → (x : Z) = X j := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨p ^ a j, ⟨_, h.mem j⟩, Or.inr ⟨_, rfl⟩, Subtype.ext (he j).symm,
        s.mem_coordinateRing X j, fun k hk => congrArg X (e.injective hk.symm)⟩
    exact ⟨0, 1, Or.inl rfl, by rw [pow_zero, map_one], one_mem _,
      fun _ hj => False.elim (hi ⟨_, hj⟩)⟩
  choose m x hm hr hx he using at_axis
  refine ⟨⟨m, hm, x, hr, .of_subfamily e e.injective ?_, h.pBasis_completedField⟩, hx⟩
  have heq : x ∘ e = (fun j => ⟨_, h.mem j⟩) :=
    funext fun j => Subtype.ext (he _ j rfl)
  rw [heq]
  exact h.pBasis.spanning

private def HasCartierPresentations (s : DefectField p n Z) (D : Subfield Z)
    (V : Submodule D (s.completedField D)) : Prop :=
  ∃ b : Fin n → s.completedField D, IsOrthonormalPBasis p b ∧ (∀ i, b i ∈ V) ∧
    ∀ x ∈ V, ‖x‖ ≤ 1 →
      ∃ (j : s.completedField D) (l : (Fin n → Fin p) → s.completedField D),
        j ∈ V ∧ ‖j‖ = 1 ∧
        (∀ i, l i ∈ V) ∧ (∀ i, ‖l i‖ ≤ 1) ∧
        j ^ p * x = ∑ i, (∏ t, b t ^ (i t).val) * l i ^ p

private lemma eventually_hasCartierPresentations (h : s.CompleteCoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    ∀ᶠ N in atTop, HasCartierPresentations s D (t.window D (p * N)) := by
  obtain ⟨b, hb, hm⟩ := exists_polynomial_basis h t
  obtain ⟨J, hJ, hn, clear⟩ := t.exists_cartier_denominator hb.pBasis hm
  have := h.radii
  obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := D) _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  let j := c • J
  have hj : ‖j‖ = 1 := by
    rw [norm_smul, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  simp only [t.mem_polynomial] at hm hJ
  filter_upwards [clear, eventually_all.mpr hm, hJ] with N hclear hbN hJN
  have le := t.window_mono D (Nat.le_mul_of_pos_left N (NeZero.pos p))
  refine ⟨b, hb, fun i => le (hbN i), fun x hx hx' =>
    ⟨j, hb.pBasis.coeff (j ^ p * x), le (Submodule.smul_mem _ _ hJN), hj,
      fun i => ?_, fun i => ?_, ?_⟩⟩
  · rw [hb.pBasis.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hclear x hx i)
  · apply hb.coeff_le_one
    rwa [norm_mul, norm_pow, hj, one_pow, one_mul]
  · simpa only [pSum_eq, pMonomial_eq, mul_comm] using (hb.pBasis.pSum_coeff (j ^ p * x)).symm

theorem exists_cover_of_finite [CompleteSpace Z] (h : s.CompleteCoordinateBasis X D)
    (T : Set Z) (hfin : T.Finite) (hT : T ⊆ s.allCoordinateRing) :
    ∃ P : CartierFrame s X D, ∀ x ∈ T, P.Covers x := by
  obtain ⟨t, ht⟩ := exists_grid h.toCoordinateBasis
  let R := coefficientRing s X D
  let μ (i : Fin s.residueRank) : s.completedField D :=
    ⟨_, h.allCoordinateRing_le (s.marker_mem_allCoordinateRing i)⟩
  let lift (z : T) : s.completedField D := ⟨z.1, h.allCoordinateRing_le (hT z.2)⟩
  have := hfin.fintype
  have catch_all : ∀ᶠ N in atTop,
      (∀ i, s.completedCoordinate D i ∈ t.window R N) ∧
      (∀ i, μ i ∈ t.window R N) ∧
      (∀ z, lift z ∈ t.window R N) := by
    simp only [eventually_and, eventually_all, ← t.mem_polynomial, R,
      polynomial_eq_coordinateRing h.toCoordinateBasis]
    exact ⟨s.coordinates_mem_allCoordinateRing, s.marker_mem_allCoordinateRing, fun z => hT z.2⟩
  obtain ⟨N, hc, hr, hμ, hz⟩ := ((eventually_hasCartierPresentations h t).and catch_all).exists
  have := h.sphericallyComplete
  obtain ⟨m, y, Y, g, frame, orth, hy, hY⟩ := t.exists_orthonormal_frame R ht
    (fun _ hu => scales h.toCoordinateBasis _ hu.le) (p * N)
  rw [hY] at hc
  obtain ⟨b, hb, hbY, cartier⟩ := hc
  have ypoly (i) : y i ∈ t.polynomial R :=
    t.window_mem_polynomial (hy.symm ▸ Submodule.subset_span (Set.mem_range_self i))
  have cover (x) (hx : x ∈ t.window R N) : InSpan s X D y (x : Z) := by
    have hx' := t.window_mono _ (Nat.le_mul_of_pos_left N (NeZero.pos p)) hx
    rw [hy] at hx'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx'
    exact ⟨_, fun i => (c i).2, rfl⟩
  let d := n * p + p + 1
  obtain ⟨r, u, coordinateRing, integral, mark_eq, eqns, full⟩ :=
    Plucker.exists_integral_coordinates d (s.inclusion D) R
    (fun c => by
      obtain ⟨a, ha, -, he⟩ := scales h.toCoordinateBasis _ (norm_nonneg c)
      exact ⟨a, ha, he⟩)
    y Y g frame (fun c hc i => le_trans (orth.coeff_le_univ c i) hc)
    (t.mem_span_relations R ht (word y) (fun a => by
      apply prod_mem
      intro j _
      cases a j
      · exact one_mem _
      · exact ypoly _))
    μ s.norm_marker (fun i => by
      obtain ⟨c, hc, he⟩ := cover _ (hμ i)
      exact ⟨c, hc, Subtype.ext he⟩)
  rw [polynomial_eq_coordinateRing h.toCoordinateBasis] at ypoly
  exact ⟨
    { size := m, degree := d, rank := r, degree_ge := le_rfl
      basisChange := g, original := y, vectors := Y, originalData := u, axis := b
      original_mem := ypoly
      frame, orthonormal := orth
      pBasis := hb
      axis_mem_span := hbY
      coordinate_cover := fun i => cover _ (hr i)
      one_cover := cover 1 (t.one_mem R N)
      originalData_mem := coordinateRing
      encoded :=
        ⟨integral, fun i => congrArg Subtype.val (congrFun mark_eq i), eqns, full⟩
      cartier },
    fun x hx => cover _ (hz ⟨x, hx⟩)⟩

theorem nonempty [CompleteSpace Z] (h : s.CompleteCoordinateBasis X D) :
    Nonempty (CartierFrame s X D) := by
  obtain ⟨P, -⟩ := exists_cover_of_finite h ∅ Set.finite_empty (Set.empty_subset _)
  exact ⟨P⟩

end CartierFrame

end OAI.AlgebraicGeometry.Resolution.Arcs
end


-- === MODULE OAI.RingTheory.AdditivePolynomial ===
section

section

namespace OAI.RingTheory

open Polynomial

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {f g : R[X]} {h : S[X]}

public def IsAdditivePolynomial (p : ℕ) (f : R[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → ∃ n : ℕ, i = p ^ n

theorem IsAdditivePolynomial.zero : IsAdditivePolynomial p (0 : R[X]) := by
  simp [IsAdditivePolynomial]

theorem IsAdditivePolynomial.coeff_eq_zero (hf : IsAdditivePolynomial p f) {i : ℕ}
    (hi : ¬ ∃ n : ℕ, i = p ^ n) : f.coeff i = 0 :=
  not_ne_iff.mp (mt (hf i) hi)

theorem IsAdditivePolynomial.of_support_subset (hf : IsAdditivePolynomial p f)
    (hs : h.support ⊆ f.support) : IsAdditivePolynomial p h :=
  fun _ hi => hf _ (mem_support_iff.mp (hs (mem_support_iff.mpr hi)))

theorem IsAdditivePolynomial.map (hf : IsAdditivePolynomial p f) (φ : R →+* S) :
    IsAdditivePolynomial p (f.map φ) :=
  hf.of_support_subset (support_map_subset ..)

theorem IsAdditivePolynomial.add (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f + g) := by
  intro i hi
  by_contra h
  exact hi (by rw [coeff_add, hf.coeff_eq_zero h, hg.coeff_eq_zero h, add_zero])

theorem IsAdditivePolynomial.neg (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (-f) :=
  hf.of_support_subset (by simp)

theorem IsAdditivePolynomial.sub (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem IsAdditivePolynomial.C_mul (hf : IsAdditivePolynomial p f) (a : R) :
    IsAdditivePolynomial p (C a * f) := by
  intro i hi
  exact hf _ fun h => hi (by rw [coeff_C_mul, h, mul_zero])

theorem IsAdditivePolynomial.sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, IsAdditivePolynomial p (f i)) :
    IsAdditivePolynomial p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsAdditivePolynomial.add) .zero hf

theorem IsAdditivePolynomial.X_pow (p n : ℕ) : IsAdditivePolynomial p ((X : R[X]) ^ p ^ n) := by
  intro i hi
  rw [coeff_X_pow] at hi
  exact ⟨n, by_contra fun h => hi (if_neg h)⟩

theorem IsAdditivePolynomial.X : IsAdditivePolynomial p (X : R[X]) := by
  simpa using IsAdditivePolynomial.X_pow (R := R) p 0

theorem IsAdditivePolynomial.natDegree (hf : IsAdditivePolynomial p f) (hf0 : f ≠ 0) :
    ∃ n : ℕ, f.natDegree = p ^ n :=
  hf _ (leadingCoeff_ne_zero.mpr hf0)

theorem IsAdditivePolynomial.coeff_zero [NeZero p] (hf : IsAdditivePolynomial p f) :
    f.coeff 0 = 0 :=
  hf.coeff_eq_zero (by rintro ⟨_, h⟩; exact pow_ne_zero _ (NeZero.ne p) h.symm)

theorem IsAdditivePolynomial.eval_zero [NeZero p] (hf : IsAdditivePolynomial p f) : f.eval 0 = 0 :=
  (coeff_zero_eq_eval_zero f).symm.trans hf.coeff_zero

theorem IsAdditivePolynomial.induction {P : R[X] → Prop} (hf : IsAdditivePolynomial p f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (monomial : ∀ a (n : ℕ), P (C a * Polynomial.X ^ p ^ n)) : P f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ _ add zero fun i hi => ?_
  obtain ⟨_, rfl⟩ := hf i (mem_support_iff.mp hi)
  exact monomial ..

variable [Fact p.Prime]

section
variable [CharP R p]

theorem IsAdditivePolynomial.pow (hf : IsAdditivePolynomial p f) (n : ℕ) :
    IsAdditivePolynomial p (f ^ p ^ n) := by
  refine hf.induction (P := fun f => IsAdditivePolynomial p (f ^ p ^ n)) ?_ ?_ ?_
  · rw [zero_pow (pow_ne_zero _ (NeZero.ne p))]
    exact .zero
  · intro _ _ hi hj
    rw [add_pow_char_pow]
    exact hi.add hj
  · intro a i
    rw [mul_pow, ← pow_mul, ← pow_add, ← map_pow]
    exact (IsAdditivePolynomial.X_pow _ _).C_mul _

theorem IsAdditivePolynomial.comp (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f.comp g) := by
  refine hf.induction (P := fun f => IsAdditivePolynomial p (f.comp g)) ?_ ?_ ?_
  · rw [zero_comp]
    exact .zero
  · intro _ _ hi hj
    rw [add_comp]
    exact hi.add hj
  · intro a i
    rw [mul_comp, C_comp, X_pow_comp]
    exact (hg.pow i).C_mul _

omit [Fact p.Prime] in
theorem IsAdditivePolynomial.derivative (hf : IsAdditivePolynomial p f) :
    derivative f = C (f.coeff 1) := by
  ext i
  rw [coeff_derivative, coeff_C]
  cases i with
  | zero => simp
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero i)]
    by_cases hi : f.coeff (i + 1 + 1) = 0
    · rw [hi, zero_mul]
    obtain ⟨n, hn⟩ := hf _ hi
    rw [← Nat.cast_add_one, hn, (CharP.cast_eq_zero_iff R p _).mpr ?_, mul_zero]
    exact dvd_pow_self p (by rintro rfl; rw [pow_zero] at hn; omega)

omit [Fact p.Prime] in
theorem IsAdditivePolynomial.coeff_one_comp (hf : IsAdditivePolynomial p f) (g : R[X]) :
    (f.comp g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  have h := congrArg (fun f : R[X] => f.coeff 0) (derivative_comp f g)
  rw [mul_comm]
  simpa only [coeff_derivative, hf.derivative, C_comp, coeff_mul_C, Nat.cast_zero,
    zero_add, mul_one] using h

theorem IsAdditivePolynomial.eval_add (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x + y) = f.eval x + f.eval y := by
  refine hf.induction (P := fun f => f.eval (x + y) = f.eval x + f.eval y) ?_ ?_ ?_
  · simp
  · intro _ _ hi hj
    rw [Polynomial.eval_add, hi, hj, add_add_add_comm, Polynomial.eval_add, Polynomial.eval_add]
  · intro a i
    simp only [eval_mul, eval_C, eval_pow, eval_X, add_pow_char_pow, mul_add]

theorem IsAdditivePolynomial.eval_neg (hf : IsAdditivePolynomial p f) (x : R) :
    f.eval (-x) = -f.eval x :=
  eq_neg_of_add_eq_zero_left (by rw [← hf.eval_add, neg_add_cancel, hf.eval_zero])

theorem IsAdditivePolynomial.eval_sub (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x - y) = f.eval x - f.eval y :=
  eq_sub_of_add_eq (by rw [← hf.eval_add, sub_add_cancel])

theorem IsAdditivePolynomial.eval_sum (hf : IsAdditivePolynomial p f) {ι : Type*} (s : Finset ι) (x : ι → R) :
    f.eval (∑ i ∈ s, x i) = ∑ i ∈ s, f.eval (x i) :=
  map_sum (⟨⟨fun x => f.eval x, hf.eval_zero⟩, hf.eval_add⟩ : R →+ R) x s

end

theorem IsAdditivePolynomial.eval₂_add [CharP S p] (hf : IsAdditivePolynomial p f)
    (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x + y) = f.eval₂ φ x + f.eval₂ φ y := by
  simpa only [eval_map] using (hf.map φ).eval_add x y

theorem IsAdditivePolynomial.aeval_add [Algebra R S] [CharP S p]
    (hf : IsAdditivePolynomial p f) (x y : S) :
    aeval (x + y) f = aeval x f + aeval y f :=
  hf.eval₂_add _ x y

variable [CharP R p] [IsDomain R] [Infinite R]

theorem IsAdditivePolynomial.of_eval_add
    (h : ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x : R) : taylor x f = f + C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply, eval_comp, Polynomial.eval_add, eval_X, eval_C,
      Polynomial.eval_add, eval_C, h]
  
  have hd (i : ℕ) (hi : i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, ht, eval_C, coeff_add, coeff_C, if_neg hi, add_zero]
  intro n hn
  have hpos : n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega), coeff_C, if_neg (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))

theorem isAdditivePolynomial_iff :
    IsAdditivePolynomial p f ↔ ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y :=
  ⟨IsAdditivePolynomial.eval_add, IsAdditivePolynomial.of_eval_add⟩

theorem IsAdditivePolynomial.aeval_zero {p : ℕ} [NeZero p] {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {f : R[X]} (hf : IsAdditivePolynomial p f) :
    aeval (0 : S) f = 0 := by
  simpa [aeval_def,eval_map] using (hf.map (algebraMap R S)).eval_zero

theorem IsAdditivePolynomial.natDegree_pos {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {f : Polynomial R} (hf : IsAdditivePolynomial p f) (hne : f ≠ 0) :
    0 < f.natDegree := by
  obtain ⟨n,hn⟩ := hf.natDegree hne
  rw [hn]
  exact pow_pos (Fact.out : p.Prime).pos _

end OAI.RingTheory
end


-- === MODULE OAI.RingTheory.AdditiveSubstitution.Basic ===
section

section

noncomputable section

namespace OAI.RingTheory

open Polynomial

public structure AdditiveSubstitution (p : ℕ) (K : Type*) [Field K] where
  twist : ℕ
  cover : Polynomial K
  isAdditive : IsAdditivePolynomial p cover
  linear_ne_zero : cover.coeff 1 ≠ 0

namespace AdditiveSubstitution

theorem ext {p : ℕ} {K : Type*} [Field K] {a b : AdditiveSubstitution p K} (h1 : a.twist = b.twist) (h2 : a.cover = b.cover) : a = b := by cases a; cases b; cases h1; cases h2; rfl

variable {p : ℕ} {K L : Type*} [Field K] [Field L]

public def id (p : ℕ) (K : Type*) [Field K] : AdditiveSubstitution p K where
  twist := 0
  cover := X
  isAdditive := .X
  linear_ne_zero := by simp

@[simp] theorem twist_id : (id p K).twist = 0 := rfl
@[simp] theorem cover_id : (id p K).cover = X := rfl

variable (A B : AdditiveSubstitution p K)

theorem natDegree_cover_pos : 0 < A.cover.natDegree :=
  le_natDegree_of_ne_zero A.linear_ne_zero

public def map (φ : K →+* L) : AdditiveSubstitution p L where
  twist := A.twist
  cover := A.cover.map φ
  isAdditive := A.isAdditive.map φ
  linear_ne_zero := by rw [coeff_map]; exact (map_ne_zero φ).mpr A.linear_ne_zero

@[simp] theorem twist_map (φ : K →+* L) : (A.map φ).twist = A.twist := rfl
@[simp] theorem cover_map (φ : K →+* L) : (A.map φ).cover = A.cover.map φ := rfl

variable [Fact p.Prime]

theorem q_ne_zero : p ^ A.twist ≠ 0 :=
  _root_.pow_ne_zero _ (NeZero.ne p)

theorem q_pos : 0 < p ^ A.twist :=
  Nat.pos_of_ne_zero A.q_ne_zero

section
variable [CharP K p]

public def trans : AdditiveSubstitution p K where
  twist := A.twist + B.twist
  cover := (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover
  isAdditive := (A.isAdditive.map _).comp B.isAdditive
  linear_ne_zero := by
    rw [(A.isAdditive.map _).coeff_one_comp, coeff_map]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr A.linear_ne_zero) B.linear_ne_zero

@[simp] theorem twist_trans : (A.trans B).twist = A.twist + B.twist := rfl

theorem cover_trans :
    (A.trans B).cover = (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover := rfl

theorem natDegree_cover_trans :
    (A.trans B).cover.natDegree = A.cover.natDegree * B.cover.natDegree := by
  rw [cover_trans, natDegree_comp, natDegree_map_eq_of_injective (RingHom.injective _)]

@[simp] theorem trans_id : A.trans (id p K) = A := by
  apply AdditiveSubstitution.ext
  · simp
  · simp [cover_trans]

@[simp] theorem id_trans : (id p K).trans A = A := by
  apply AdditiveSubstitution.ext
  · simp
  · simp [cover_trans]

theorem trans_assoc (C : AdditiveSubstitution p K) : (A.trans B).trans C = A.trans (B.trans C) := by
  apply AdditiveSubstitution.ext
  · simp [add_assoc]
  · rw [cover_trans, cover_trans, cover_trans, cover_trans, map_comp, comp_assoc, twist_trans,
      add_comm B.twist, iterateFrobenius_add, Polynomial.map_map]

end

variable {R : Type*} [CommRing R] [CharP R p]

theorem mem_of_eval₂_pow_mem (S : Subring R) (C : K →+* R)
    (hcoeff : ∀ i, C (A.cover.coeff i) ∈ S)
    (hinv : C ((A.cover.coeff 1)⁻¹) ∈ S)
    {x : R} (he : A.cover.eval₂ C x ∈ S)
    (n : ℕ) (hx : x ^ p ^ n ∈ S) : x ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    apply ih
    suffices (C (A.cover.coeff 1) * x) ^ p ^ n ∈ S by
      have h := S.mul_mem (S.pow_mem hinv (p ^ n)) this
      rwa [← mul_pow, ← mul_assoc, ← map_mul, inv_mul_cancel₀ A.linear_ne_zero,
          map_one, one_mul] at h
    have h := S.pow_mem he (p ^ n)
    rw [eval₂_eq_sum, Polynomial.sum_def, sum_pow_char_pow,
      ← Finset.add_sum_erase _ _ (mem_support_iff.mpr A.linear_ne_zero), pow_one] at h
    have sub {a b : R} (hab : a + b ∈ S) (hb : b ∈ S) : a ∈ S := by
      simpa using S.sub_mem hab hb
    apply sub h
    apply S.sum_mem
    intro i hi
    rw [mul_pow]
    apply S.mul_mem (S.pow_mem (hcoeff i) _)
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨j, rfl⟩ := A.isAdditive _ (mem_support_iff.mp hi)
    cases j with
    | zero => exact (hne (pow_zero p)).elim
    | succ j =>
      rw [← pow_mul, ← pow_add, show j + 1 + n = n + 1 + j by omega, pow_add, pow_mul]
      exact S.pow_mem hx _

theorem exists_project_mem (C : K →+* R) (X Y : R) (α : R →+* R) (π : R →+ R)
    (αX : α X = A.cover.eval₂ C X) (αY : α Y = X ^ p ^ A.twist)
    (projection : ∀ x y, π (α x * y) = x * π y)
    (B : Subring K) (hB : ∀ i, A.cover.coeff i ∈ B) (hlinear : (A.cover.coeff 1)⁻¹ ∈ B)
    (T : Subring R) (hC : ∀ a ∈ B, π (C a) ∈ T) (hX : X ∈ T) (hY : Y ∈ T) :
    ∃ S : Subring R, X ∈ S ∧ (∀ a ∈ B, C a ∈ S) ∧ ∀ z ∈ S, π z ∈ T := by
  let P (z : R) := ∀ a ∈ B, π (C a * z) ∈ T
  let S : Subring R := {
    carrier := {x | ∀ z, P z → P (x * z)}
    zero_mem' := by intro _ _ _ _; simp
    one_mem' := by intro z _; rwa [one_mul]
    add_mem' := by
      intro x y hx hy z hz a ha
      rw [add_mul, mul_add, map_add]
      exact T.add_mem (hx z hz a ha) (hy z hz a ha)
    neg_mem' := by
      intro x hx z hz a ha
      rw [neg_mul, mul_neg, map_neg]
      exact T.neg_mem (hx z hz a ha)
    mul_mem' := by
      intro x y hx hy z hz
      rw [mul_assoc]
      exact hx _ (hy z hz)
  }
  have con (a) (ha : a ∈ B) : C a ∈ S := by
    intro z hz b hb
    rw [← mul_assoc, ← map_mul]
    exact hz _ (B.mul_mem hb ha)
  have act (x) (hx : x ∈ T) : α x ∈ S := by
    intro z hz a ha
    rw [mul_left_comm, projection]
    exact T.mul_mem hx (hz a ha)
  refine ⟨S, A.mem_of_eval₂_pow_mem S C (fun i => con _ (hB i)) (con _ hlinear)
    (αX ▸ act X hX) A.twist (αY ▸ act Y hY), con, fun z hz => ?_⟩
  have h1 : P 1 := by intro a ha; rw [mul_one]; exact hC a ha
  simpa using hz 1 h1 1 B.one_mem

end AdditiveSubstitution

end OAI.RingTheory
end


-- === MODULE OAI.RingTheory.AdditiveSubstitution.FormalSeries ===
section

section

noncomputable section

namespace OAI.RingTheory
namespace AdditiveSubstitution

open _root_.PowerSeries OAI.RingTheory.PowerSeries

variable {p : ℕ} {K L : Type*} [Field K] [Field L]

private theorem exists_scalar_projection (φ : K →+* L) :
    ∃ P : L →+ K, P 1 = 1 ∧ ∀ x y, P (φ x * y) = x * P y := by
  let := φ.toAlgebra
  obtain ⟨P, hP⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  exact ⟨P.toAddMonoidHom, hP, fun x y => P.map_smul x y⟩

public def coeffProjection (P : L →+ K) : L⟦X⟧ →+ K⟦X⟧ where
  toFun f := PowerSeries.mk fun n => P (coeff n f)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

theorem coeff_coeffProjection (P : L →+ K) (f : L⟦X⟧) (n : ℕ) :
    coeff n (coeffProjection P f) = P (coeff n f) :=
  coeff_mk n (fun i => P (coeff i f))

theorem coeffProjection_C (P : L →+ K) (a : L) : coeffProjection P (C a) = C (P a) := by
  ext n
  rw [coeff_coeffProjection, coeff_C, coeff_C]
  split <;> simp

theorem coeffProjection_map_mul {P : L →+ K} {φ : K →+* L}
    (h : ∀ x y, P (φ x * y) = x * P y) (f : K⟦X⟧) (g : L⟦X⟧) :
    coeffProjection P (PowerSeries.map φ f * g) = f * coeffProjection P g := by
  ext
  simp only [coeff_coeffProjection, coeff_mul, map_sum, coeff_map, h]

private theorem coeffProjection_reparam {P : L →+ K} {φ : K →+* L}
    (h : ∀ x y, P (φ x * y) = x * P y)
    (f : L⟦X⟧) {x : K⟦X⟧} (hx : constantCoeff x = 0) :
    coeffProjection P (reparam (PowerSeries.map φ x) f) = reparam x (coeffProjection P f) := by
  ext n
  rw [coeff_coeffProjection, coeff_reparam (by simp [hx]), map_sum, coeff_reparam hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_coeffProjection, mul_comm (coeff i f), ← map_pow, coeff_map, h, mul_comm]

variable (A B : AdditiveSubstitution p K)

theorem isUnit_linear : IsUnit (coeff 1 (A.cover : K⟦X⟧)) := by
  rw [Polynomial.coeff_coe, isUnit_iff_ne_zero]
  exact A.linear_ne_zero

theorem constantCoeff_cover [NeZero p] : constantCoeff (A.cover : K⟦X⟧) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, A.isAdditive.coeff_zero]

public def coordinate : K⟦X⟧ := reparam (X ^ p ^ A.twist) (compInverse A.cover)

@[simp] theorem constantCoeff_coordinate : constantCoeff A.coordinate = 0 := by
  simp [coordinate]

variable [Fact p.Prime] [CharP K p]

public def twistedMap : K⟦X⟧ →+* K⟦X⟧ :=
  (reparam A.cover).comp (PowerSeries.map (iterateFrobenius K p A.twist))

theorem twistedMap_apply (f : K⟦X⟧) :
    A.twistedMap f = reparam A.cover (PowerSeries.map (iterateFrobenius K p A.twist) f) := rfl

theorem twistedMap_injective : Function.Injective A.twistedMap :=
  (reparam_injective A.constantCoeff_cover A.isUnit_linear).comp
    (PowerSeries.map_injective _ (RingHom.injective _))

@[simp] theorem twistedMap_C (a : K) : A.twistedMap (C a) = C (a ^ p ^ A.twist) := by
  rw [twistedMap_apply, PowerSeries.map_C, reparam_C, iterateFrobenius_def]

@[simp] theorem twistedMap_X : A.twistedMap X = A.cover := by
  rw [twistedMap_apply, PowerSeries.map_X, reparam_X A.constantCoeff_cover]

@[simp] theorem constantCoeff_twistedMap (f : K⟦X⟧) :
    constantCoeff (A.twistedMap f) = constantCoeff f ^ p ^ A.twist := by
  simp [twistedMap_apply, iterateFrobenius_def]

theorem map_frob_coordinate : PowerSeries.map (iterateFrobenius K p A.twist) A.coordinate =
    (compInverse (A.cover : K⟦X⟧)) ^ p ^ A.twist := by
  rw [coordinate, map_reparam _ (by simp [zero_pow A.q_ne_zero]), map_pow,
      PowerSeries.map_X, reparam_map_iterateFrobenius]

@[simp] theorem twistedMap_coordinate : A.twistedMap A.coordinate = X ^ p ^ A.twist := by
  rw [twistedMap_apply, map_frob_coordinate, map_pow,
    reparam_compInverse_left A.constantCoeff_cover A.isUnit_linear]

@[simp] theorem twistedMap_reparam_coordinate (f : K⟦X⟧) :
    A.twistedMap (reparam A.coordinate f) = f ^ p ^ A.twist := by
  rw [twistedMap_apply, map_reparam _ A.constantCoeff_coordinate, reparam_reparam _ (by simp),
      ← twistedMap_apply, twistedMap_coordinate, reparam_map_iterateFrobenius]

theorem reparam_coordinate_injective : Function.Injective (reparam A.coordinate) := by
  intro f g h
  have hq := congrArg A.twistedMap h
  rw [twistedMap_reparam_coordinate, twistedMap_reparam_coordinate] at hq
  rw [← reparam_map_iterateFrobenius, ← reparam_map_iterateFrobenius _ _ g] at hq
  exact PowerSeries.map_injective _ (RingHom.injective _) (reparam_X_pow_injective A.q_ne_zero hq)

theorem reparam_coordinate_cover : reparam A.coordinate A.cover = X ^ p ^ A.twist := by
  apply A.twistedMap_injective
  rw [twistedMap_reparam_coordinate, map_pow, twistedMap_X]

theorem eval₂_coordinate_cover : A.cover.eval₂ C A.coordinate = X ^ p ^ A.twist :=
  (reparam_coe A.constantCoeff_coordinate A.cover).symm.trans A.reparam_coordinate_cover

@[simp] theorem twistedMap_id (f : K⟦X⟧) : (id p K).twistedMap f = f := by
  simp [twistedMap_apply]

@[simp] theorem coordinate_id : (id p K).coordinate = X := by
  simpa only [twistedMap_id, twist_id, pow_zero, pow_one] using (id p K).twistedMap_coordinate

theorem twistedMap_coe (f : Polynomial K) :
    A.twistedMap f = ((f.map (iterateFrobenius K p A.twist)).comp A.cover : K⟦X⟧) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, Polynomial.add_comp]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.mul_comp, Polynomial.pow_comp, iterateFrobenius_def]

theorem twistedMap_trans (f : K⟦X⟧) :
    (A.trans B).twistedMap f = B.twistedMap (A.twistedMap f) := by
  suffices (A.trans B).twistedMap = B.twistedMap.comp A.twistedMap from DFunLike.congr_fun this f
  apply hom_ext_of_constantCoeff
  · rw [twistedMap_X, constantCoeff_cover]
  · intro a; rw [twistedMap_C, RingHom.comp_apply, twistedMap_C, twistedMap_C, twist_trans, pow_add, pow_mul]
  · simp [twistedMap_coe, cover_trans]

theorem coordinate_trans : (A.trans B).coordinate = reparam A.coordinate B.coordinate := by
  apply (A.trans B).twistedMap_injective
  rw [twistedMap_coordinate, twistedMap_trans, twistedMap_reparam_coordinate, map_pow, twistedMap_coordinate,
      twist_trans, add_comm, pow_add, pow_mul]

theorem map_twistedMap [CharP L p] (φ : K →+* L) (f : K⟦X⟧) :
    PowerSeries.map φ (A.twistedMap f) = (A.map φ).twistedMap (PowerSeries.map φ f) := by
  suffices (PowerSeries.map φ).comp A.twistedMap = (A.map φ).twistedMap.comp (PowerSeries.map φ)
    from DFunLike.congr_fun this f
  apply hom_ext_of_constantCoeff
  · rw [RingHom.comp_apply, constantCoeff_map_series, twistedMap_X, constantCoeff_cover, map_zero]
  · simp
  · rw [RingHom.comp_apply, RingHom.comp_apply, twistedMap_X, PowerSeries.map_X, twistedMap_X, cover_map]
    ext
    rw [coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

theorem map_coordinate [CharP L p] (φ : K →+* L) :
    PowerSeries.map φ A.coordinate = (A.map φ).coordinate := by
  apply (A.map φ).twistedMap_injective
  rw [twistedMap_coordinate, ← map_twistedMap, twistedMap_coordinate, map_pow, PowerSeries.map_X, twist_map]

public def polynomialSubring : Subring K⟦X⟧ :=
  PowerSeries.polynomialSubring.comap A.twistedMap

theorem mem_polynomialSubring_iff (f : K⟦X⟧) :
    f ∈ A.polynomialSubring ↔ IsPolynomial (A.twistedMap f) := .rfl

theorem C_mem_polynomialSubring (a : K) : C a ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_C]
  exact isPolynomial_C _

theorem X_mem_polynomialSubring : X ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_X]
  exact isPolynomial_coe _

theorem coordinate_mem_polynomialSubring : A.coordinate ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_coordinate]
  exact isPolynomial_X.pow _

theorem mem_polynomialSubring {f : K⟦X⟧} (hf : IsPolynomial f) : f ∈ A.polynomialSubring :=
  PowerSeries.polynomialSubring_le A.C_mem_polynomialSubring A.X_mem_polynomialSubring hf

@[simp] theorem polynomialSubring_id : (id p K).polynomialSubring = PowerSeries.polynomialSubring := by
  ext f
  rw [mem_polynomialSubring_iff, twistedMap_id]; rfl

theorem polynomialSubring_le_trans : A.polynomialSubring ≤ (A.trans B).polynomialSubring := by
  intro f hf
  rw [mem_polynomialSubring_iff, twistedMap_trans, ← mem_polynomialSubring_iff]
  exact B.mem_polynomialSubring ((A.mem_polynomialSubring_iff _).mp hf)

theorem reparam_coordinate_mem_trans_iff (f : K⟦X⟧) :
    reparam A.coordinate f ∈ (A.trans B).polynomialSubring ↔ f ∈ B.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_trans, twistedMap_reparam_coordinate, map_pow,
    ← reparam_map_iterateFrobenius, isPolynomial_reparam_X_pow A.q_ne_zero,
    isPolynomial_map_iff (RingHom.injective _), mem_polynomialSubring_iff]

theorem reparam_coordinate_mem_polynomialSubring_iff (f : K⟦X⟧) :
    reparam A.coordinate f ∈ A.polynomialSubring ↔ IsPolynomial f := by
  simpa only [trans_id, polynomialSubring_id, PowerSeries.mem_polynomialSubring] using
    A.reparam_coordinate_mem_trans_iff (id p K) f

theorem map_mem_polynomialSubring_iff [CharP L p] (φ : K →+* L) (f : K⟦X⟧) :
    PowerSeries.map φ f ∈ (A.map φ).polynomialSubring ↔ f ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, mem_polynomialSubring_iff, ← map_twistedMap,
    isPolynomial_map_iff (RingHom.injective _)]

public def projection (P : K →+ K) : K⟦X⟧ →+ K⟦X⟧ :=
  (coeffProjection P).comp (reparam (compInverse A.cover)).toAddMonoidHom

variable {P : K →+ K}

section
omit [Fact p.Prime] [CharP K p]

theorem projection_apply (f : K⟦X⟧) :
    A.projection P f = coeffProjection P (reparam (compInverse A.cover) f) :=
  rfl

theorem projection_C (a : K) : A.projection P (C a) = C (P a) := by
  rw [projection_apply, reparam_C, coeffProjection_C]

theorem constantCoeff_projection (f : K⟦X⟧) :
    constantCoeff (A.projection P f) = P (constantCoeff f) := by
  simp only [projection_apply, ← coeff_zero_eq_constantCoeff, coeff_coeffProjection]
  rw [coeff_zero_eq_constantCoeff, constantCoeff_reparam]

theorem projection_one (hP : P 1 = 1) : A.projection P 1 = 1 := by
  simpa [hP] using A.projection_C (P := P) 1

end

section

variable (hP : ∀ x y, P (iterateFrobenius K p A.twist x * y) = x * P y)
include hP

theorem projection_twistedMap_mul (f g : K⟦X⟧) :
    A.projection P (A.twistedMap f * g) = f * A.projection P g := by
  rw [projection_apply, projection_apply, map_mul, twistedMap_apply,
      reparam_compInverse_leftInverse A.constantCoeff_cover A.isUnit_linear, coeffProjection_map_mul hP]

theorem projection_twistedMap (hP1 : P 1 = 1) (f : K⟦X⟧) : A.projection P (A.twistedMap f) = f := by
  simpa only [projection_one A hP1, mul_one] using A.projection_twistedMap_mul hP f 1

theorem projection_reparam (f : K⟦X⟧) :
    A.projection P (reparam (X ^ p ^ A.twist) f) = reparam A.coordinate (coeffProjection P f) := by
  rw [projection_apply, reparam_reparam _ (by simp [zero_pow A.q_ne_zero]), map_pow,
      reparam_X (constantCoeff_compInverse _), ← map_frob_coordinate,
        coeffProjection_reparam hP _ A.constantCoeff_coordinate]

private theorem projection_mem_of_polynomialSubring {S : Subring K⟦X⟧}
    (hC : ∀ a, C a ∈ S) (hX : X ∈ S) (hY : A.coordinate ∈ S)
    {f : K⟦X⟧} (hf : IsPolynomial f) : A.projection P f ∈ S := by
  have hα : A.twistedMap X = A.cover.eval₂ C X := by
    rw [A.twistedMap_X]
    change _ = Polynomial.aeval X A.cover
    rw [← reparam_coe constantCoeff_X, reparam_id, RingHom.id_apply]
  obtain ⟨T, tx, tc, ht⟩ := A.exists_project_mem C X A.coordinate A.twistedMap (A.projection P)
    hα A.twistedMap_coordinate (A.projection_twistedMap_mul hP) ⊤ (fun _ => trivial) (by trivial) S
    (fun _ _ => by rw [projection_C]; exact hC _) hX hY
  exact ht _ (PowerSeries.polynomialSubring_le (fun _ => tc _ (by trivial)) tx hf)

end

theorem polynomialSubring_le {S : Subring K⟦X⟧} (hC : ∀ a, C a ∈ S) (hX : X ∈ S)
    (hY : A.coordinate ∈ S) : A.polynomialSubring ≤ S := by
  obtain ⟨P, h1, h⟩ := exists_scalar_projection (iterateFrobenius K p A.twist)
  intro f hf
  rw [← A.projection_twistedMap h h1 f]
  exact A.projection_mem_of_polynomialSubring h hC hX hY ((A.mem_polynomialSubring_iff _).mp hf)

theorem exists_projection : ∃ π : K⟦X⟧ →+ K⟦X⟧,
    π 1 = 1 ∧
    (∀ f g, π (A.twistedMap f * g) = f * π g) ∧
    (∀ f, IsPolynomial f → π f ∈ A.polynomialSubring) ∧
    (∀ f, π (reparam (X ^ p ^ A.twist) f) ∈ (reparam A.coordinate).range) ∧
    (∀ f, constantCoeff f = 0 → constantCoeff (π f) = 0) := by
  obtain ⟨P, h1, h⟩ := exists_scalar_projection (iterateFrobenius K p A.twist)
  exact ⟨A.projection P, A.projection_one h1, A.projection_twistedMap_mul h,
    fun _ => A.projection_mem_of_polynomialSubring h A.C_mem_polynomialSubring
      A.X_mem_polynomialSubring A.coordinate_mem_polynomialSubring,
    fun f => ⟨_, (A.projection_reparam h f).symm⟩,
    fun f hf => by rw [constantCoeff_projection, hf, map_zero]⟩

end AdditiveSubstitution

end OAI.RingTheory
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.Decimation ===
section

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open _root_.PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

universe u

section

variable {n : ℕ} {R : Type*} [CommRing R]

public def PolynomialTranslationRatio (v : Unitriangular n R⟦X⟧) : Prop :=
  ∀ i j, IsPolynomial (((Unitriangular.map (PowerSeries.map C) v)⁻¹ * Unitriangular.map OAI.RingTheory.PowerSeries.translate v) i j)

public def FormalAdditiveHom (v : Unitriangular n R⟦X⟧) : Prop :=
  Unitriangular.map OAI.RingTheory.PowerSeries.translate v = Unitriangular.map (PowerSeries.map C) v * Unitriangular.map C v

theorem FormalAdditiveHom.polynomialTranslationRatio {v : Unitriangular n R⟦X⟧}
    (h : FormalAdditiveHom v) : PolynomialTranslationRatio v := by
  intro i j
  rw [show Unitriangular.map OAI.RingTheory.PowerSeries.translate v = _ from h, inv_mul_cancel_left, Unitriangular.map_apply]
  exact isPolynomial_C _

end

public def jetCount (p n : ℕ) (k : Type*) [Field k] (m : ℕ) : ℕ :=
  m * (n * (n * (p ^ m) ^ (pRank p k).toNat))

public def degreeBound (p : ℕ) {n : ℕ} {ι : Type} [Fintype ι]
    (U : FrameAction.{u} n ι) (k : Type u) [Field k] (d : ℕ) : ℕ :=
  p ^ jetCount p n k (U.degree * (d + 1))

theorem degreeBound_eq (p : ℕ) {n : ℕ} {ι : Type} [Fintype ι]
    (U : FrameAction.{u} n ι) (k : Type u) [Field k] (d : ℕ) :
    degreeBound p U k d = p ^ jetCount p n k (U.degree * (d + 1)) := by
  unfold degreeBound
  rfl

open Filter

variable {k : Type*} [Field k] {n : ℕ} {v : Unitriangular n k⟦X⟧}

public def CoeffIdentity (v : Unitriangular n k⟦X⟧) (a b : ℕ) : Prop :=
  ∀ i j, (a + b).choose a * coeff (a + b) (v i j) =
    ∑ r, coeff a (v i r) * coeff b (v r j)

theorem formalAdditiveHom_iff_coeffIdentity : FormalAdditiveHom v ↔ ∀ a b, CoeffIdentity v a b := by
  simp only [FormalAdditiveHom, Unitriangular.ext_iff, Unitriangular.mul_apply,
    Unitriangular.map_apply,
    PowerSeries.ext_iff, coeff_coeff_translate, map_sum, coeff_mul_C,
    coeff_map, coeff_C_mul, CoeffIdentity]
  exact ⟨fun h a b i j => h i j a b, fun h i j a b => h a b i j⟩

theorem formalAdditiveHom_constantCoeff (h : FormalAdditiveHom v) :
    Unitriangular.map constantCoeff v = 1 := by
  apply mul_right_cancel (b := Unitriangular.map constantCoeff v)
  refine Unitriangular.ext fun i j => ?_
  simpa [Unitriangular.mul_apply, coeff_zero_eq_constantCoeff] using
    (formalAdditiveHom_iff_coeffIdentity.mp h 0 0 i j).symm

public def SplitsAt (v : Unitriangular n k⟦X⟧) (q : ℕ) : Prop :=
  ∀ a b, CoeffIdentity v (q * a) b

theorem formalAdditiveHom_splitsAt (h : FormalAdditiveHom v) (q : ℕ) : SplitsAt v q :=
  fun _ => formalAdditiveHom_iff_coeffIdentity.mp h _

private def translationRatio (v : Unitriangular n k⟦X⟧) : Unitriangular n k⟦X⟧⟦X⟧ :=
  (Unitriangular.map (PowerSeries.map C) v)⁻¹ * Unitriangular.map OAI.RingTheory.PowerSeries.translate v

private theorem translationRatio_coeff_zero (h : Unitriangular.map constantCoeff v = 1) (i j) :
    coeff 0 (translationRatio v i j) = v i j := by
  have h₁ : Unitriangular.map constantCoeff (Unitriangular.map (PowerSeries.map C) v) = 1 := by
    have hc : Unitriangular.map constantCoeff (Unitriangular.map (PowerSeries.map C) v) =
        Unitriangular.map C (Unitriangular.map constantCoeff v) := rfl
    rw [hc, h, map_one]
  rw [coeff_zero_eq_constantCoeff, ← Unitriangular.map_apply, translationRatio,
    map_mul, map_inv, h₁, inv_one, one_mul]
  simp

private theorem coeff_translationRatio (v : Unitriangular n k⟦X⟧) (a b : ℕ) (i j) :
    (a + b).choose a * coeff (a + b) (v i j) =
      ∑ r, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal a,
        coeff z.1 (v i r) * coeff b (coeff z.2 (translationRatio v r j)) := by
  have h : Unitriangular.map OAI.RingTheory.PowerSeries.translate v = Unitriangular.map (PowerSeries.map C) v * translationRatio v :=
    by simp [translationRatio]
  rw [← coeff_coeff_translate, ← Unitriangular.map_apply, h, Unitriangular.mul_apply]
  simp only [Unitriangular.map_apply, map_sum, coeff_mul a, coeff_map, coeff_C_mul]

private theorem degree_translationRatio (h : PolynomialTranslationRatio v) :
    ∃ d, ∀ i j, HasDegreeLE (translationRatio v i j) d := by
  obtain ⟨d, hd⟩ := exists_hasDegreeLE
    (v := fun ij : Fin n × Fin n => translationRatio v ij.1 ij.2) (fun _ => h ..)
  exact ⟨d, fun i j => hd (i, j)⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p]

private theorem lucas (e a b : ℕ) :
    ((p ^ e * a + b).choose (p ^ e * a) : k) = ((a + b / p ^ e).choose a : k) := by
  have hp : 0 < p := NeZero.pos p
  rw [CharP.natCast_eq_natCast k p]
  induction e generalizing b with
  | zero => simp [Nat.ModEq.refl]
  | succ e ih =>
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [pow_succ', mul_assoc, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_add_div hp, Nat.mul_div_cancel_left _ hp, ← Nat.div_div_eq_div_mul]
    exact ih _

private theorem lucas_one {e a b : ℕ} (ha : p ^ e ∣ a) (hb : b < p ^ e) :
    ((a + b).choose a : k) = 1 := by
  obtain ⟨a, rfl⟩ := ha
  simp [lucas, Nat.div_eq_of_lt hb]

public def CoefficientGap (f : k⟦X⟧) (q N : ℕ) : Prop :=
  ∀ m s, 0 < s → s ≤ N → q ∣ m + s → coeff m f = 0

theorem eventually_coefficientGap (h : PolynomialTranslationRatio v) (N : ℕ) :
    ∀ᶠ t in atTop, ∀ i j, CoefficientGap (v i j) (p ^ t) N := by
  obtain ⟨d, hd⟩ := degree_translationRatio h
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  induction j using WellFoundedLT.induction generalizing N with
  | ind j ih =>
    let e := N
    have he : N < p ^ e := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    have ih' : ∀ᶠ t in atTop, ∀ r < j, CoefficientGap (v i r) (p ^ t) (p ^ e + d) :=
      eventually_all.mpr fun r => eventually_all.mpr fun hr => ih r hr _
    filter_upwards [eventually_ge_atTop e, ih'] with t ht hr
    intro m s hs hs' hm
    
    let a := m + s - p ^ e
    let b := p ^ e - s
    have hu := (pow_dvd_pow p ht).trans hm
    have hu' := Nat.le_of_dvd (by omega) hu
    rw [show m = a + b by omega, ← one_mul (coeff _ _), ← lucas_one p (a := a)
      (b := b) (Nat.dvd_sub hu dvd_rfl) (by omega), coeff_translationRatio]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun z hz => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
    rcases lt_trichotomy r j with hj | rfl | hj
    · rcases le_or_gt z.2 d with h' | h'
      · have hdiv : p ^ t ∣ z.1 + (p ^ e + z.2) :=
          (show z.1 + (p ^ e + z.2) = m + s by omega).symm ▸ hm
        rw [hr r hj _ _ (by omega) (by omega) hdiv, zero_mul]
      · rw [hd r j z.2 h', map_zero, mul_zero]
    · rw [Unitriangular.diag_one, coeff_one]; split <;> simp [coeff_one, show b ≠ 0 by omega]
    · simp [(translationRatio v).below_diag_zero hj]

theorem eventually_splitsAt (h : PolynomialTranslationRatio v)
    (hv : Unitriangular.map constantCoeff v = 1) :
    ∀ᶠ t in atTop, SplitsAt v (p ^ t) := by
  obtain ⟨d, hd⟩ := degree_translationRatio h
  filter_upwards [eventually_coefficientGap p h d] with t ht
  intro a b i j
  rw [coeff_translationRatio]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single_of_mem (p ^ t * a, 0) (by simp)]
  · simp only [translationRatio_coeff_zero hv]
  · intro z hz hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
    rcases le_or_gt z.2 d with h' | h'
    · have hpos : 0 < z.2 := by
        by_contra! hle
        exact hne (Prod.ext (by simp; omega) (by simp; omega))
      rw [ht i r z.1 z.2 hpos h' (by rw [hz]; exact dvd_mul_right ..), zero_mul]
    · rw [hd r j z.2 h', map_zero, mul_zero]

public def tail (v : Unitriangular n k⟦X⟧) (t : ℕ) : Unitriangular n k⟦X⟧ where
  toMatrix := Matrix.of fun i j => mk fun a => coeff (p ^ t * a) (v i j)
  diag_one i := by
    ext
    simp [coeff_one, NeZero.ne p]
  below_diag_zero h := by ext; simp [v.below_diag_zero h]

variable {p} {t : ℕ}

omit [CharP k p] in
theorem coeff_tail (v : Unitriangular n k⟦X⟧) (i j a) :
    coeff a (tail p v t i j) = coeff (p ^ t * a) (v i j) := by
  simp [tail]

theorem SplitsAt.formal_tail (h : SplitsAt v (p ^ t)) :
    FormalAdditiveHom (tail p v t) := by
  rw [formalAdditiveHom_iff_coeffIdentity]
  intro a b i j
  simp only [coeff_tail, ← h a _ i j, mul_add, lucas, Nat.mul_div_cancel_left _ (NeZero.pos _)]

private theorem coeff_block (f g : k⟦X⟧) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    coeff m (reparam (X ^ q) f * (trunc q g : k⟦X⟧)) =
      coeff (m / q) f * coeff (m % q) g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (q * (m / q), m % q)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.div_add_mod _ _))]
  · rw [reparam_X_pow hq.ne', coeff_expand_mul,
      Polynomial.coeff_coe, coeff_trunc, if_pos (Nat.mod_lt _ hq)]
  · rintro ⟨r, s⟩ h hne
    replace h : r + s = m := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    rw [coeff_reparam_X_pow hq.ne', Polynomial.coeff_coe, coeff_trunc]
    dsimp only
    split
    next hr =>
      split
      next hs =>
        have : m % q = s := by
          rw [← h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hr,
            zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]
        exfalso
        apply hne
        have := Nat.div_add_mod m q
        rw [Prod.mk.injEq]; omega
      · rw [mul_zero]
    · rw [zero_mul]

theorem SplitsAt.split (h : SplitsAt v (p ^ t)) :
    ∃ H : Unitriangular n k⟦X⟧, (∀ i j, HasDegreeLE (H i j) (p ^ t)) ∧
      v = Unitriangular.map (reparam (X ^ (p ^ t))) (tail p v t) * H := by
  have hq := NeZero.pos (p ^ t)
  let H : Unitriangular n k⟦X⟧ :=
    { toMatrix := Matrix.of fun i j => ↑(trunc (p ^ t) (v i j))
      diag_one i := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
        simp [hd]
      below_diag_zero h := by simp [v.below_diag_zero h] }
  refine ⟨H, fun i j d hd => ?_, ?_⟩
  · simp only [H, Matrix.of_apply, Polynomial.coeff_coe, coeff_trunc, if_neg hd.not_gt]
  · refine Unitriangular.ext fun i j => PowerSeries.ext fun m => ?_
    simp only [Unitriangular.mul_apply, Unitriangular.map_apply, map_sum, H, Matrix.of_apply,
      coeff_block _ _ hq,
      coeff_tail]
    rw [← h _ _ i j, lucas_one p (dvd_mul_right _ _) (Nat.mod_lt _ hq),
      one_mul, Nat.div_add_mod]

variable {R : Type*} [CommRing R] {w z : Unitriangular n k⟦X⟧}

private theorem reparam_comp_f (f g : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a)) :
    (reparam₂ g (f X)).comp (PowerSeries.map C) = f := by
  symm
  apply hom_ext_of_constantCoeff hf <;> simp [reparam₂_X _ hf, hc]

private theorem reparam_comp_g (g : k⟦X⟧ →+* R⟦X⟧) (x : R⟦X⟧) :
    (reparam₂ g x).comp C = g :=
  RingHom.ext fun _ => reparam₂_C ..

theorem formal_eval (hv : FormalAdditiveHom v) (f g h : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a))
    (hh : AdicallySeparated (h X)) (hhc : ∀ a, h (C a) = g (C a)) (hx : h X = f X + g X) :
    Unitriangular.map h v = Unitriangular.map f v * Unitriangular.map g v := by
  have eh : h = (reparam₂ g (f X)).comp translate :=
    hom_ext_adicallySeparated hh (by simp [hhc]) (by simp [hx, reparam₂_X _ hf])
  unfold FormalAdditiveHom at hv
  rw [eh, Unitriangular.map_comp, hv, map_mul, ← Unitriangular.map_comp, ← Unitriangular.map_comp,
    reparam_comp_f f g hf hc, reparam_comp_g]

private theorem formal_subst (hv : FormalAdditiveHom v) (f : k⟦X⟧ →+* k⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = C a)
    (ha : OAI.RingTheory.PowerSeries.translate (f X) = PowerSeries.map C (f X) + C (f X)) :
    FormalAdditiveHom (Unitriangular.map f v) := by
  unfold FormalAdditiveHom
  rw [← Unitriangular.map_comp, ← Unitriangular.map_comp, ← Unitriangular.map_comp]
  refine formal_eval hv _ _ _ ?_ ?_ (adicallySeparated_powerSeries
    (adicallySeparated_of_constantCoeff ?_)) ?_ ha
  all_goals simp [hf, hc]

theorem formal_expand (hv : FormalAdditiveHom v) (t : ℕ) :
    FormalAdditiveHom (Unitriangular.map (reparam (X ^ p ^ t)) v) := by
  have hx : constantCoeff ((X : k⟦X⟧) ^ p ^ t) = 0 := by simp [NeZero.ne p]
  apply formal_subst hv
  · simp
  · exact reparam_C _
  · simp [reparam_X hx, add_pow_char_pow]

theorem rescale_C (r a : k) : rescale r (C a) = C a := by
  ext n
  rw [coeff_rescale, coeff_C]
  split <;> simp_all

theorem constantCoeff_rescale (r : k) (f : k⟦X⟧) :
    constantCoeff (rescale r f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]

theorem formal_rescale (hv : FormalAdditiveHom v) (r : k) :
    FormalAdditiveHom (Unitriangular.map (rescale r) v) := by
  apply formal_subst hv
  · rw [constantCoeff_rescale, constantCoeff_X]
  · exact rescale_C _
  · simp [rescale_X, mul_add]

public def CommuteInVariables (v w : Unitriangular n k⟦X⟧) : Prop :=
  Commute (Unitriangular.map (PowerSeries.map C) v) (Unitriangular.map C w)

private theorem commuteInVariables_iff : CommuteInVariables v w ↔ ∀ i j a b,
    ∑ r, coeff a (v i r) * coeff b (w r j) =
      ∑ r, coeff b (w i r) * coeff a (v r j) := by
  simp only [CommuteInVariables, Commute, SemiconjBy, Unitriangular.ext_iff,
    Unitriangular.mul_apply, Unitriangular.map_apply,
    PowerSeries.ext_iff, map_sum, coeff_mul_C, coeff_map, coeff_C_mul]

theorem formalAdditiveHom_commute (hv : FormalAdditiveHom v) : CommuteInVariables v v := by
  rw [commuteInVariables_iff]
  intro i j a b
  rw [← formalAdditiveHom_iff_coeffIdentity.mp hv a b i j,
    ← formalAdditiveHom_iff_coeffIdentity.mp hv b a i j, add_comm b a,
    Nat.choose_symm_add]

theorem CommuteInVariables.symm (h : CommuteInVariables v w) : CommuteInVariables w v :=
  commuteInVariables_iff.mpr fun i j a b => (commuteInVariables_iff.mp h i j b a).symm

omit [CharP k p] in
theorem CommuteInVariables.tail_right (h : CommuteInVariables v w) (t : ℕ) :
    CommuteInVariables v (tail p w t) := by
  rw [commuteInVariables_iff]
  intros
  simp only [coeff_tail]
  exact commuteInVariables_iff.mp h ..

theorem CommuteInVariables.mul_right (hw : CommuteInVariables v w) (hz : CommuteInVariables v z) :
    CommuteInVariables v (w * z) := by
  rw [CommuteInVariables, map_mul]
  exact Commute.mul_right hw hz

theorem formal_mul (hv : FormalAdditiveHom v) (hw : FormalAdditiveHom w)
    (h : CommuteInVariables w v) :
    FormalAdditiveHom (v * w) := by
  unfold FormalAdditiveHom at *
  rw [map_mul, hv, hw, map_mul, map_mul, mul_assoc, mul_assoc]
  rw [Commute.left_comm h]

theorem CommuteInVariables.eval (h : CommuteInVariables v w) (f g : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a)) :
    Commute (Unitriangular.map f v) (Unitriangular.map g w) := by
  have H := Commute.map h (Unitriangular.map (reparam₂ g (f X)))
  rwa [← Unitriangular.map_comp, ← Unitriangular.map_comp, reparam_comp_f f g hf hc,
    reparam_comp_g] at H

theorem CommuteInVariables.rescale_right (h : CommuteInVariables v w) (r : k) :
    CommuteInVariables v (Unitriangular.map (rescale r) w) := by
  rw [CommuteInVariables, ← Unitriangular.map_comp]
  exact h.eval _ _ (by simp) (by simp [rescale_C])

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.JetCancellation ===
section

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open _root_.PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

variable {n : ℕ} {k : Type*} [Field k] {v : Unitriangular n k⟦X⟧}

public def WeightedDegreeLE (v : Unitriangular n k⟦X⟧) (d : ℕ) : Prop :=
  ∀ i j, HasDegreeLE (v i j) ((j.val - i.val) * d)

variable {d : ℕ}

private theorem weightedDegreeLE_coe (h : Unitriangular n (Polynomial k)) :
    WeightedDegreeLE (Unitriangular.map Polynomial.coeToPowerSeries.ringHom h) d ↔ h.WeightedDegreeLE d :=
  forall_congr' fun _ => forall_congr' fun _ => hasDegreeLE_coe

theorem WeightedDegreeLE.lift (hv : WeightedDegreeLE v d) :
    ∃ h : Unitriangular n (Polynomial k),
      h.WeightedDegreeLE d ∧ Unitriangular.map Polynomial.coeToPowerSeries.ringHom h = v := by
  obtain ⟨h, rfl⟩ := Unitriangular.exists_map (Polynomial.coeToPowerSeries.ringHom (R := k))
    (g := v) (fun i j => (hv i j).isPolynomial)
  exact ⟨_, (weightedDegreeLE_coe h).mp hv, rfl⟩

theorem WeightedDegreeLE.mul {w : Unitriangular n k⟦X⟧} (hv : WeightedDegreeLE v d)
    (hw : WeightedDegreeLE w d) :
    WeightedDegreeLE (v * w) d := by
  obtain ⟨_, hv', rfl⟩ := hv.lift
  obtain ⟨_, hw', rfl⟩ := hw.lift
  rw [← map_mul, weightedDegreeLE_coe]
  exact hv'.mul hw'

theorem weightedDegreeLE_of_entry (hv : ∀ i j, HasDegreeLE (v i j) d) :
    WeightedDegreeLE v d := by
  obtain ⟨_, rfl⟩ := Unitriangular.exists_map (Polynomial.coeToPowerSeries.ringHom (R := k))
    (g := v) (fun i j => (hv i j).isPolynomial)
  rw [weightedDegreeLE_coe]
  exact Unitriangular.WeightedDegreeLE.of_entry fun i j => hasDegreeLE_coe.mp (hv i j)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

private def JetFactor (p : ℕ) [Fact p.Prime] [CharP k p] (v : Unitriangular n k⟦X⟧)
    (a : ℕ) (e : Unitriangular n k⟦X⟧) : Prop :=
  FormalAdditiveHom e ∧ (∀ z, CommuteInVariables z v → CommuteInVariables z e) ∧
    ∃ (A : AdditiveSubstitution p k) (H : Unitriangular n k⟦X⟧), A.twist = a ∧
      A.cover.natDegree ≤ p ^ a ∧
      WeightedDegreeLE H (p ^ a) ∧
      Unitriangular.map A.twistedMap v = Unitriangular.map (iterateFrobenius _ p a) e * H

variable (p) in
private theorem initial (hv : FormalAdditiveHom v) (a : ℕ) : ∃ e, JetFactor p v a e := by
  have cut := formalAdditiveHom_splitsAt hv (p ^ a)
  obtain ⟨H, hH, hsplit⟩ := cut.split
  let A := {AdditiveSubstitution.id p k with twist := a}
  let φ := map (iterateFrobenius k p a)
  refine ⟨tail p v a, cut.formal_tail, fun z h => h.tail_right _,
    A, Unitriangular.map φ H, rfl, ?_, weightedDegreeLE_of_entry (fun i j =>
      (hH i j).map (iterateFrobenius k p a)), ?_⟩
  · simpa [A] using (show 1 ≤ p ^ a from NeZero.pos (p ^ a))
  · have ea : A.twistedMap = φ := by ext : 1; simp [AdditiveSubstitution.twistedMap_apply, A, φ]
    have hx : constantCoeff ((X : k⟦X⟧) ^ p ^ a) = 0 := by simp [NeZero.ne p]
    have ec : φ.comp (reparam (X ^ p ^ a)) = iterateFrobenius _ p a := by
      ext : 1
      rw [RingHom.comp_apply, map_reparam _ hx, map_pow, map_X, reparam_map_iterateFrobenius]
      rfl
    rw [ea]
    conv_lhs => rw [hsplit]
    rw [map_mul, ← Unitriangular.map_comp, ec]

private theorem deg_rescale {f : k⟦X⟧} (h : HasDegreeLE f d) (r : k) :
    HasDegreeLE (rescale r f) d :=
  fun i hi => by rw [coeff_rescale, h i hi, mul_zero]

private theorem merge_substitution (A B : AdditiveSubstitution p k)
    (h : B.twist < A.twist) (hA : A.cover.natDegree ≤ p ^ A.twist)
    (hB : B.cover.natDegree ≤ p ^ B.twist)
    (r : k) :
    ∃ D : AdditiveSubstitution p k, D.twist = A.twist ∧ D.cover.natDegree ≤ p ^ A.twist ∧
      (D.cover : k⟦X⟧) = A.cover + rescale r (B.cover : k⟦X⟧) ^ p ^ (A.twist - B.twist) := by
  let t := A.twist - B.twist
  obtain ⟨P, hP, eP⟩ := (deg_rescale (hasDegreeLE_coe.mpr hB) r).exists_polynomial
  have ha : IsAdditivePolynomial p P := fun i hi => B.isAdditive i fun hz =>
    hi (by rw [← Polynomial.coeff_coe, eP, coeff_rescale, Polynomial.coeff_coe, hz, mul_zero])
  refine ⟨⟨A.twist, A.cover + P ^ p ^ t, A.isAdditive.add (ha.pow _), ?_⟩, rfl, ?_, ?_⟩
  · have hnd : ¬ p ^ t ∣ 1 := by
      have : 1 < p ^ t := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
      exact fun hd => this.not_ge (Nat.le_of_dvd Nat.one_pos hd)
    rw [Polynomial.coeff_add, ← Polynomial.coeff_coe (φ := P ^ p ^ t),
      Polynomial.coe_pow, coeff_char_pow_iterate, if_neg hnd, add_zero]
    exact A.linear_ne_zero
  · refine (Polynomial.natDegree_add_le ..).trans (max_le hA ?_)
    rw [Polynomial.natDegree_pow]
    refine (Nat.mul_le_mul_left _ hP).trans ?_
    rw [← pow_add, show t + B.twist = A.twist by omega]
  · simp [eP, t]

private theorem merge (hv : FormalAdditiveHom v)
    {a b : ℕ} (h : b < a) {e f : Unitriangular n k⟦X⟧}
    (ha : JetFactor p v a e) (hb : JetFactor p v b f) (r : k) :
    JetFactor p v a (Unitriangular.map (rescale r) f * e) := by
  obtain ⟨he, hce, A, H, rfl, hA, hH, h₁⟩ := ha
  obtain ⟨hf, hcf, B, K, rfl, hB, hK, h₂⟩ := hb
  obtain ⟨D, hDn, hDd, hDc⟩ := merge_substitution A B h hA hB r
  let t := A.twist - B.twist
  have eQ : p ^ B.twist * p ^ t = p ^ A.twist := by rw [← pow_add, show B.twist + t =
      A.twist by omega]
  let τ := (iterateFrobenius k⟦X⟧ p t).comp (rescale r)
  have cross (z) (hz : CommuteInVariables z v) :
      CommuteInVariables z (Unitriangular.map (rescale r) f) :=
    (hcf z hz).rescale_right r
  refine ⟨formal_mul (formal_rescale hf r) he (cross e (hce v (formalAdditiveHom_commute hv)).symm),
    fun z hz => (cross z hz).mul_right (hce z hz), D, H * Unitriangular.map τ K, hDn, hDd,
    hH.mul ?_, ?_⟩
  · intro i j
    rw [← eQ, ← mul_assoc]
    exact (deg_rescale (hK i j) r).pow _
  · 
    have hτc (x : k) : (τ.comp B.twistedMap) (C x) = C (x ^ p ^ A.twist) := by
      simp [τ, rescale_C, iterateFrobenius_def, ← eQ, pow_mul]
    have hAx : constantCoeff (A.twistedMap X) = 0 := by rw [A.twistedMap_X, A.constantCoeff_cover]
    have hD := formal_eval hv A.twistedMap (τ.comp B.twistedMap) D.twistedMap hAx
      (fun x => by rw [A.twistedMap_C, hτc])
      (adicallySeparated_of_constantCoeff (by rw [D.twistedMap_X, D.constantCoeff_cover]))
      (fun x => by rw [D.twistedMap_C, hDn, hτc])
      (by rw [D.twistedMap_X, A.twistedMap_X, RingHom.comp_apply, B.twistedMap_X]; exact hDc)
    
    have comm := (cross v (formalAdditiveHom_commute hv)).eval A.twistedMap
      (iterateFrobenius k⟦X⟧ p A.twist) hAx (fun x => by simp [iterateFrobenius_def])
    have hτ : τ.comp (iterateFrobenius k⟦X⟧ p B.twist) =
        (iterateFrobenius k⟦X⟧ p A.twist).comp (rescale r) := by
      ext : 1
      simp [τ, iterateFrobenius_def, ← eQ, pow_mul]
    rw [hD, Unitriangular.map_comp, h₂, map_mul, ← Unitriangular.map_comp, hτ,
      Unitriangular.map_comp,
      comm.left_comm, h₁, mul_assoc, map_mul, mul_assoc]

private theorem pivot {I E : Type*} [Finite I]
    (rank : I → ℕ) (v : E → I → k) (P : ℕ → E → Prop)
    (initialForm : ∀ a, ∃ e, P a e)
    (step : ∀ {a b}, b < a → ∀ {e f}, P a e → P b f → ∀ r : k,
      ∃ g, P a g ∧ ∀ i, (∀ j, rank j < rank i → v e j = 0) →
        v g i = r * v f i + v e i) :
    ∃ a ≤ Nat.card I, ∃ e, P a e ∧ ∀ i, v e i = 0 := by
  
  let : LinearOrder I :=
    LinearOrder.lift' (fun i => toLex (rank i, Finite.equivFin I i)) (by
      intro i j h
      exact (Finite.equivFin I).injective (congrArg Prod.snd (toLex.injective h)))
  have prior {i j} (h : rank i < rank j) : i < j := Prod.Lex.left _ _ h
  by_contra! bad
  let N := Fin (Nat.card I + 1)
  have first (a : N) (e) (h : P a e) :
      ∃ i, v e i ≠ 0 ∧ ∀ j < i, v e j = 0 := by
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | v e i ≠ 0}
      (bad a (Nat.le_of_lt_succ a.isLt) e h)
    exact ⟨i, hi, fun j hj => not_ne_iff.mp (fun h' => hmin j h' hj)⟩
  
  let S (a : N) : Set I := {i | ∃ e, P a e ∧ ∀ j < i, v e j = 0}
  have nonempty (a : N) : (S a).Nonempty := by
    obtain ⟨e, he⟩ := initialForm a
    obtain ⟨i, _, hi⟩ := first a e he
    exact ⟨i, e, he, hi⟩
  choose i hi max using fun a => wellFounded_gt.has_min (S a) (nonempty a)
  have stuck (a : N) (e) (h : P a e) (he : ∀ j < i a, v e j = 0) :
      v e (i a) ≠ 0 := by
    obtain ⟨j, hj, hj'⟩ := first a e h
    rcases lt_trichotomy j (i a) with hl | rfl | hl
    · exact (hj (he j hl)).elim
    · exact hj
    · exact (max a j ⟨e, h, hj'⟩ hl).elim
  have ne {a b : N} (hlt : b < a) : i b ≠ i a := by
    intro eq
    obtain ⟨e, he, he'⟩ := hi a
    obtain ⟨f, hf, hf'⟩ := hi b
    obtain ⟨g, hg, h⟩ := step hlt he hf (-v e (i a) / v f (i a))
    have nz := stuck b f hf hf'
    rw [eq] at nz hf'
    apply stuck a g hg
    · intro j hj
      rw [h, he' j hj, hf' j hj, mul_zero, add_zero]
      exact fun _ h' => he' _ ((prior h').trans hj)
    · rw [h, div_mul_cancel₀ _ nz, neg_add_cancel]
      exact fun _ h' => he' _ (prior h')
  have inj : Function.Injective i := fun _ _ h =>
    le_antisymm (le_of_not_gt (fun h' => ne h' h.symm))
      (le_of_not_gt (fun h' => ne h' h))
  have := Nat.card_le_card_of_injective i inj
  simp [N] at this

private def VanishesThrough (v : Unitriangular n k⟦X⟧) (d : ℕ) : Prop :=
  ∀ a, 0 < a → a < d → ∀ i j, coeff a (v i j) = 0

private theorem VanishesThrough.coeff_mul {w : Unitriangular n k⟦X⟧}
    (h : VanishesThrough v d) (hd : 0 < d)
    (hv : FormalAdditiveHom v) (hw : FormalAdditiveHom w) (i j) :
    coeff d ((w * v) i j) = coeff d (w i j) + coeff d (v i j) := by
  have term (r) : coeff d (w i r * v r j) =
      coeff d (w i r) * Unitriangular.map constantCoeff v r j +
      Unitriangular.map constantCoeff w i r * coeff d (v r j) := by
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ (show (d, 0) ∈ _ from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)),
      Finset.sum_eq_single_of_mem (0, d) (by simp [hd.ne])]
    · simp [coeff_zero_eq_constantCoeff]
    · rintro ⟨a, b⟩ hab hne
      simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hab hne
      rw [h b (by omega) (by omega), mul_zero]
  simp [Unitriangular.mul_apply, term, formalAdditiveHom_constantCoeff hv,
    formalAdditiveHom_constantCoeff hw, Unitriangular.one_apply,
    Finset.sum_add_distrib]

private theorem vanishesThrough_of_pow (hv : FormalAdditiveHom v)
    (h : ∀ r < d, ∀ i j, coeff (p ^ r) (v i j) = 0) :
    VanishesThrough v (p ^ d) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha hlt i j
    by_contra hn
    have pow : a = p ^ multiplicity p a := by
      apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat ha
      intro b hb
      rw [Finset.mem_Icc] at hb
      have e := formalAdditiveHom_iff_coeffIdentity.mp hv b (a - b) i j
      simp only [ih b (by omega) (by omega) (by omega), zero_mul, Finset.sum_const_zero,
        show b + (a - b) = a by omega] at e
      rw [← CharP.natCast_eq_natCast k p, Nat.cast_zero]
      exact (mul_eq_zero.mp e).resolve_right hn
    have : multiplicity p a < d :=
      lt_of_not_ge (fun hle => hlt.not_ge (pow.symm ▸ pow_le_pow_right₀
        (Nat.succ_le_of_lt (NeZero.pos p)) hle))
    exact hn (pow.symm ▸ h _ this i j)

private abbrev JetIndex (p n m : ℕ) (σ : Type*) :=
  Fin m × Fin n × Fin n × (σ → Fin (p ^ m))

variable {m : ℕ} {σ : Type*} [Finite σ] {x : σ → k} (hx : IsPBasis p x)

private def jetCoordinate (v : Unitriangular n k⟦X⟧) : JetIndex p n m σ → k
  | (r, i, j, e) =>
    (hx.pow m).coeff ((coeff (p ^ r.val) (v i j)) ^ p ^ (m - r.val)) e

private theorem vanishesThrough_of_jetCoordinate (hv : FormalAdditiveHom v) (hd : d ≤ m)
    (h : ∀ s : JetIndex p n m σ, s.1.val < d → jetCoordinate hx v s = 0) :
    VanishesThrough v (p ^ d) := by
  apply vanishesThrough_of_pow hv
  intro r hr i j
  suffices (coeff (p ^ r) (v i j)) ^ p ^ (m - r) = 0 from by_contra fun hn => pow_ne_zero _ hn this
  apply (hx.pow m).coeff_injective
  rw [(hx.pow m).coeff_zero]
  exact funext fun e => h (⟨r, hr.trans_le hd⟩, i, j, e) hr

private theorem jetCoordinate_mul {w : Unitriangular n k⟦X⟧} (hv : FormalAdditiveHom v)
    (hw : FormalAdditiveHom w)
    (c : k) (s : JetIndex p n m σ)
    (h : ∀ z : JetIndex p n m σ, z.1.val < s.1.val → jetCoordinate hx v z = 0) :
    jetCoordinate hx (Unitriangular.map (rescale c) w * v) s =
      c * jetCoordinate hx w s + jetCoordinate hx v s := by
  obtain ⟨r, i, j, e⟩ := s
  have hs := vanishesThrough_of_jetCoordinate hx hv r.isLt.le h
  rw [jetCoordinate, jetCoordinate, jetCoordinate,
    hs.coeff_mul (NeZero.pos _) hv (formal_rescale hw c),
    Unitriangular.map_apply, coeff_rescale, add_pow_char_pow, (hx.pow m).coeff_add, mul_pow,
    ← pow_mul, ← pow_add, Nat.add_sub_of_le r.isLt.le, (hx.pow m).coeff_pow_mul]
  rfl

include hx in

theorem exists_jet_factorization (hv : FormalAdditiveHom v) (m : ℕ) :
    ∃ (A : AdditiveSubstitution p k) (e H : Unitriangular n k⟦X⟧),
      A.twist ≤ jetCount p n k m ∧ A.cover.natDegree ≤ p ^ A.twist ∧ FormalAdditiveHom e ∧
      (∀ i j, i < j → X ^ (m + 1) ∣ e i j) ∧ WeightedDegreeLE H (p ^ A.twist) ∧
      Unitriangular.map A.twistedMap v =
        Unitriangular.map (iterateFrobenius _ p A.twist) e * H := by
  obtain ⟨a, ha, e, hc, he⟩ := pivot (fun s : JetIndex p n m σ => s.1.val)
    (jetCoordinate hx) (JetFactor p v) (initial p hv)
    (fun hlt _ _ he hf c => ⟨_, merge hv hlt he hf c, jetCoordinate_mul hx he.1 hf.1 c⟩)
  obtain ⟨he', _, A, H, rfl, hd, hH, eq⟩ := hc
  refine ⟨A, e, H, ?_, hd, he', ?_, hH, eq⟩
  · simpa [JetIndex, jetCount, hx.pRank_eq, Nat.card_fun] using ha
  · intro i j hij
    rw [X_pow_dvd_iff]
    intro b hb
    rcases b.eq_zero_or_pos with rfl | hpos
    · rw [coeff_zero_eq_constantCoeff, ← Unitriangular.map_apply,
        formalAdditiveHom_constantCoeff he',
        Unitriangular.one_apply_ne hij.ne]
    · have hm : m < p ^ m := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
      exact vanishesThrough_of_jetCoordinate hx he' le_rfl (fun s _ => he s) b hpos (by omega) i j

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
end


-- === MODULE OAI.LinearAlgebra.Unitriangular.Superdiagonal ===
section

section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean

variable {R R' 𝒮 𝒮' : Type*} {n d : ℕ}

section Ring
variable [CommRing R] [CommRing R'] [SetLike 𝒮 R] [SetLike 𝒮' R']

public def EntriesIn (s : 𝒮) (g : Unitriangular n R) : Prop := ∀ i j, g i j ∈ s

public def EntriesThrough (s : 𝒮) (d : ℕ) (g : Unitriangular n R) : Prop :=
  ∀ i j, j.val - i.val < d → g i j ∈ s

variable {s : 𝒮} {s' : 𝒮'} {g h : Unitriangular n R}

theorem EntriesIn.entriesThrough (hg : g.EntriesIn s) (d : ℕ) : g.EntriesThrough s d :=
  fun _ _ _ => hg _ _

theorem EntriesThrough.entriesIn (hg : g.EntriesThrough s n) : g.EntriesIn s :=
  fun i j => hg i j (by omega)

theorem EntriesThrough.mono (hg : g.EntriesThrough s d) {d' : ℕ} (hd : d' ≤ d) :
    g.EntriesThrough s d' :=
  fun _ _ hij => hg _ _ (hij.trans_le hd)

theorem EntriesIn.map (hg : g.EntriesIn s) (φ : R →+* R') (hφ : Set.MapsTo φ s s') :
    (map φ g).EntriesIn s' :=
  fun _ _ => hφ (hg _ _)

theorem mul_apply_between (g h : Unitriangular n R) {i j} (hij : i < j) :
    (g * h) i j = g i j + h i j + ∑ k ∈ Finset.Ioo i j, g i k * h k j := by
  rw [add_assoc, mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ _⟩),
    diag_one, diag_one, mul_one, one_mul]
  congr 2
  refine Eq.symm (Finset.sum_subset ?_ ?_)
  · intro k hk
    obtain ⟨ha, hb⟩ := Finset.mem_Ioo.mp hk
    simp [ha.ne', hb.ne]
  intro k hk hk'
  simp only [Finset.mem_erase, Finset.mem_Ioo] at hk hk'
  rcases lt_or_gt_of_ne hk.1 with ha | ha
  · rw [g.below_diag_zero ha, zero_mul]
  rw [h.below_diag_zero (by omega : j < k), mul_zero]

variable [SubringClass 𝒮 R]

theorem entriesIn_one : (1 : Unitriangular n R).EntriesIn s := by
  intro i j
  rw [one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

theorem EntriesThrough.mul_sub (hg : g.EntriesThrough s d) (hh : h.EntriesThrough s d)
    {i j : Fin n} (hd : j.val - i.val ≤ d) :
    (g * h) i j - g i j - h i j ∈ s := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [mul_apply_between _ _ hij, sub_sub, add_sub_cancel_left]
    apply sum_mem
    intro k hk
    obtain ⟨ha, hb⟩ := Finset.mem_Ioo.mp hk
    exact mul_mem (hg _ _ (by omega)) (hh _ _ (by omega))
  · simp [neg_mem (one_mem s)]
  · rw [below_diag_zero _ hij, below_diag_zero _ hij, below_diag_zero _ hij, sub_self, sub_self]
    exact zero_mem _

theorem EntriesThrough.mul (hg : g.EntriesThrough s d) (hh : h.EntriesThrough s d) :
    (g * h).EntriesThrough s d := by
  intro i j hd
  simpa only [sub_add_cancel] using
    add_mem (add_mem (hg.mul_sub hh hd.le) (hh i j hd)) (hg i j hd)

theorem EntriesThrough.inv (hg : g.EntriesThrough s d) : g⁻¹.EntriesThrough s d := by
  induction d with
  | zero => exact fun _ _ hd => (Nat.not_lt_zero _ hd).elim
  | succ d ih =>
    intro i j hd
    have hg' := hg.mono (Nat.le_succ d)
    have hm := hg'.mul_sub (ih hg') (Nat.lt_succ_iff.mp hd)
    rw [mul_inv_cancel] at hm
    simpa only [sub_sub_cancel] using sub_mem (sub_mem (entriesIn_one i j) (hg i j hd)) hm

theorem EntriesIn.mul (hg : g.EntriesIn s) (hh : h.EntriesIn s) : (g * h).EntriesIn s :=
  ((hg.entriesThrough n).mul (hh.entriesThrough n)).entriesIn

theorem EntriesIn.inv (hg : g.EntriesIn s) : g⁻¹.EntriesIn s :=
  (hg.entriesThrough n).inv.entriesIn

theorem EntriesIn.div (hg : g.EntriesIn s) (hh : h.EntriesIn s) : (g / h).EntriesIn s :=
  div_eq_mul_inv g h ▸ hg.mul hh.inv

end Ring

section Norm

variable [NormedCommRing R] [NormedCommRing R'] {g h : Unitriangular n R}

public def IntegralThrough (d : ℕ) (g : Unitriangular n R) : Prop :=
  ∀ i j, j.val - i.val < d → ‖g i j‖ ≤ 1

theorem IntegralThrough.map (hg : g.IntegralThrough d) (φ : R →+* R')
    (hφ : ∀ x, ‖x‖ ≤ 1 → ‖φ x‖ ≤ 1) : (map φ g).IntegralThrough d :=
  fun _ _ hd => hφ _ (hg _ _ hd)

variable [NormOneLeOne R]

theorem integralThrough_of_norm_le_one (hg : ‖g‖ ≤ 1) (d : ℕ) : g.IntegralThrough d :=
  fun _ _ _ => norm_le_one_iff.mp hg _ _

theorem IntegralThrough.norm_le_one (hg : g.IntegralThrough n) : ‖g‖ ≤ 1 :=
  norm_le_one_iff.mpr (fun i j => hg i j (by omega))

variable [IsUltrametricDist R]

theorem IntegralThrough.entriesThrough (hg : g.IntegralThrough d) :
    g.EntriesThrough (UnitBall.subring R) d := hg

theorem IntegralThrough.norm_mul_sub (hg : g.IntegralThrough d) (hh : h.IntegralThrough d)
    {i j : Fin n} (hd : j.val - i.val = d) :
    ‖(g * h) i j - g i j - h i j‖ ≤ 1 :=
  hg.entriesThrough.mul_sub hh.entriesThrough hd.le

theorem IntegralThrough.mul (hg : g.IntegralThrough d)
    (hh : h.IntegralThrough d) : (g * h).IntegralThrough d :=
  hg.entriesThrough.mul hh.entriesThrough

theorem IntegralThrough.inv (hg : g.IntegralThrough d) : g⁻¹.IntegralThrough d :=
  hg.entriesThrough.inv

theorem exists_integral_ratio_of_entries {α : Type*} (s : α → Subring R) (a₀ : α)
    (g : Unitriangular n R)
    (step : ∀ (a : α) (h : Unitriangular n R), h.EntriesIn (s a) →
      ∀ i j : Fin n, i < j → (g / h).IntegralThrough (j.val - i.val) →
        ∃ a', s a ≤ s a' ∧ ∃ x ∈ s a', ‖(g / h) i j - x‖ ≤ 1) :
    ∃ a h, EntriesIn (s a) h ∧ ‖g / h‖ ≤ 1 := by
  classical
  suffices aux : ∀ d, ∃ a h, EntriesIn (s a) h ∧ (g / h).IntegralThrough d by
    obtain ⟨a, h, hh, hl⟩ := aux n
    exact ⟨a, h, hh, hl.norm_le_one⟩
  intro d
  induction d with
  | zero => exact ⟨a₀, 1, entriesIn_one, fun i j hij => by omega⟩
  | succ d ih =>
    obtain ⟨a, h, hh, hl⟩ := ih
    
    have gather (c : Finset (UpperIndex n)) : ∃ b, h.EntriesIn (s b) ∧
        ∀ ij ∈ c, ∃ x ∈ s b,
          (ij.val.2.val - ij.val.1.val ≤ d →
            ‖(g / h) ij.val.1 ij.val.2 - x‖ ≤ 1) := by
      induction c using Finset.induction_on with
      | empty => exact ⟨a, hh, by simp⟩
      | @insert ij c _ ih =>
        obtain ⟨b, hb, hc⟩ := ih
        rcases ij with ⟨⟨i, j⟩, hij⟩
        obtain ⟨b', hb', hx⟩ : ∃ b', s b ≤ s b' ∧ ∃ x ∈ s b',
            (j.val - i.val ≤ d → ‖(g / h) i j - x‖ ≤ 1) := by
          by_cases hd : j.val - i.val ≤ d
          · obtain ⟨b', hb', x, hx, hnx⟩ := step b h hb i j hij
              (fun _ _ hlt => hl _ _ (hlt.trans_le hd))
            exact ⟨b', hb', x, hx, fun _ => hnx⟩
          · exact ⟨b, le_rfl, 0, zero_mem _, fun hd' => (hd hd').elim⟩
        refine ⟨b', fun _ _ => hb' (hb _ _), fun kl hkl => ?_⟩
        rcases Finset.mem_insert.mp hkl with rfl | hkl
        · exact hx
        obtain ⟨y, hy, hny⟩ := hc kl hkl
        exact ⟨y, hb' hy, hny⟩
    obtain ⟨b, hb, all⟩ := gather Finset.univ
    choose x hx hnx using fun ij => all ij (Finset.mem_univ _)
    let u := ofUpper x
    have hu (i j : Fin n) : u i j ∈ s b ∧
        (j.val - i.val ≤ d → (g / h) i j - u i j ∈ UnitBall.subring R) := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [ofUpper_apply _ hij]
        exact ⟨hx _, hnx ⟨(i, j), hij⟩⟩
      · simp
      · simp [below_diag_zero _ hij]
    have hul : u.EntriesThrough (UnitBall.subring R) d := by
      intro i j hd
      simpa only [sub_sub_cancel] using sub_mem (hl.entriesThrough i j hd) ((hu i j).2 hd.le)
    refine ⟨b, u * h, EntriesIn.mul (fun i j => (hu i j).1) hb, ?_⟩
    rw [show g / (u * h) = g / h / u by simp [div_eq_mul_inv, mul_assoc]]
    have hl' : (g / h / u).EntriesThrough (UnitBall.subring R) d := hl.entriesThrough.mul hul.inv
    intro i j hd
    have hd' : j.val - i.val ≤ d := Nat.lt_succ_iff.mp hd
    have hm := hl'.mul_sub hul hd'
    rw [div_mul_cancel, sub_right_comm] at hm
    have := sub_mem ((hu i j).2 hd') hm
    rw [sub_sub_cancel] at this
    exact this

end Norm

end OAI.LinearAlgebra.Unitriangular
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Arcs.PolynomialFactors ===
section

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open _root_.PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

universe u

section Stabilizer

variable {p n : ℕ} [Fact p.Prime]

section
variable {R : Type*} [CommRing R]

theorem isPolynomial_of_frobenius [CharP R p] [IsDomain R] {a : ℕ} {f : R⟦X⟧}
    (h : IsPolynomial (f ^ p ^ a)) : IsPolynomial f := by
  rwa [← reparam_map_iterateFrobenius, isPolynomial_reparam_X_pow (NeZero.ne _),
    isPolynomial_map_iff (iterateFrobenius_inj R p a)] at h

theorem eq_zero_of_dvd_of_degree_lt {d e : ℕ} {f : R⟦X⟧} (hlt : d < e) (h : HasDegreeLE f d)
    (hd : X ^ e ∣ f) : f = 0 := by
  ext i
  rw [map_zero]
  rcases lt_or_ge i e with hi | hi
  · exact X_pow_dvd_iff.mp hd i hi
  · exact h _ (hlt.trans_le hi)

end

variable {k : Type u} [Field k] [CharP k p] {A : AdditiveSubstitution p k}
    {v f : Unitriangular n k⟦X⟧}

private theorem delta_mul (hv : PolynomialTranslationRatio v) (hf : ∀ i j, IsPolynomial (f i j)) :
    PolynomialTranslationRatio (v * f) := by
  unfold PolynomialTranslationRatio
  rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ (Unitriangular.map OAI.RingTheory.PowerSeries.translate v)]
  refine Unitriangular.EntriesIn.mul (s := polynomialSubring)
    (Unitriangular.EntriesIn.inv ?_) (Unitriangular.EntriesIn.mul hv ?_)
  · exact fun i j => (hf i j).map C
  · exact fun i j => (hf i j).translate

private theorem delta_of_frob (a : ℕ)
    (h : PolynomialTranslationRatio (Unitriangular.map (iterateFrobenius _ p a) v)) :
      PolynomialTranslationRatio v := by
  intro i j
  apply isPolynomial_of_frobenius (p := p) (a := a)
  rw [← iterateFrobenius_def, ← Unitriangular.map_apply, map_mul, map_inv,
    ← Unitriangular.map_comp, ← Unitriangular.map_comp,
    ← RingHom.iterateFrobenius_comm, ← RingHom.iterateFrobenius_comm]
  exact h i j

variable (p) in

theorem exists_formal_factor_after_frobenius (h : PolynomialTranslationRatio v) (a : ℕ) :
    ∃ f : Unitriangular n k⟦X⟧, FormalAdditiveHom f ∧
      ∀ i j, IsPolynomial ((v⁻¹ * Unitriangular.map (reparam (X ^ p ^ a)) f) i j) := by
  let c := Unitriangular.map C (Unitriangular.map constantCoeff v)⁻¹
  have hc : ∀ i j, IsPolynomial (c i j) := fun _ _ => isPolynomial_C _
  have hb : Unitriangular.map constantCoeff (v * c) = 1 := by
    rw [map_mul]
    have : Unitriangular.map constantCoeff c = (Unitriangular.map constantCoeff v)⁻¹ := by
      refine Unitriangular.ext fun i j => ?_; simp only [c, Unitriangular.map_apply, constantCoeff_C]
    rw [this, mul_inv_cancel]
  obtain ⟨t, hcut, ht⟩ := ((eventually_splitsAt p (delta_mul h hc) hb).and
    (Filter.eventually_ge_atTop a)).exists
  obtain ⟨H, hH, he⟩ := hcut.split
  refine ⟨_, formal_expand (p := p) hcut.formal_tail (t - a), ?_⟩
  have eq : (reparam (X ^ p ^ a)).comp (reparam (X ^ p ^ (t - a))) =
      reparam ((X : k⟦X⟧) ^ p ^ t) := by
    ext : 1
    rw [RingHom.comp_apply, reparam_reparam _ (by simp [NeZero.ne p]), map_pow,
      reparam_X (by simp [NeZero.ne p]), ← pow_mul, ← pow_add, Nat.add_sub_of_le ht]
  rw [← Unitriangular.map_comp, eq, eq_mul_inv_of_mul_eq he.symm,
    ← mul_assoc, inv_mul_cancel_left]
  exact Unitriangular.EntriesIn.mul (s := polynomialSubring) hc
    (Unitriangular.EntriesIn.inv (fun i j => (hH i j).isPolynomial))

variable (p) in
include p in
theorem exists_formal_factor (h : PolynomialTranslationRatio v) :
    ∃ f : Unitriangular n k⟦X⟧, FormalAdditiveHom f ∧ ∀ i j, IsPolynomial ((v⁻¹ * f) i j) := by
  simpa using exists_formal_factor_after_frobenius p h 0

private def StabilizerRelation (v f : Unitriangular n k⟦X⟧) (A : AdditiveSubstitution p k) : Prop :=
  ∀ i j, (v⁻¹ * Unitriangular.map (reparam A.coordinate) f) i j ∈ A.polynomialSubring

private theorem StabilizerRelation.trans {e : Unitriangular n k⟦X⟧} {B : AdditiveSubstitution p k}
    (hf : StabilizerRelation v f A) (he : StabilizerRelation f e B) :
    StabilizerRelation v e (A.trans B) := by
  have eq : v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e =
      (v⁻¹ * Unitriangular.map (reparam A.coordinate) f) *
        Unitriangular.map (reparam A.coordinate)
          (f⁻¹ * Unitriangular.map (reparam B.coordinate) e) := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left, A.coordinate_trans]
    congr 1
    apply Unitriangular.ext; intro i j
    simp [reparam_reparam _ B.constantCoeff_coordinate]
  rw [StabilizerRelation, eq]
  exact Unitriangular.EntriesIn.mul (fun i j => A.polynomialSubring_le_trans B (hf i j))
    (fun i j => (A.reparam_coordinate_mem_trans_iff B _).mpr (he i j))

private theorem twistedMap_coordinate (A : AdditiveSubstitution p k) (f : Unitriangular n k⟦X⟧) :
    Unitriangular.map A.twistedMap (Unitriangular.map (reparam A.coordinate) f) =
      Unitriangular.map (iterateFrobenius _ p A.twist) f :=
  Unitriangular.ext (fun i j => A.twistedMap_reparam_coordinate (f i j))

private theorem StabilizerRelation.delta (hl : StabilizerRelation v f A)
    (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    PolynomialTranslationRatio f := by
  apply delta_of_frob (p := p) A.twist
  rw [← twistedMap_coordinate, ← mul_inv_cancel_left v (Unitriangular.map (reparam A.coordinate) f),
    map_mul]
  exact delta_mul h (fun i j => (A.mem_polynomialSubring_iff _).mp (hl i j))

private theorem exists_link (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    ∃ g, StabilizerRelation v g A := by
  obtain ⟨f, _, hf⟩ := exists_formal_factor_after_frobenius p h A.twist
  let G := Unitriangular.map (reparam (X ^ p ^ A.twist)) f
  
  obtain ⟨π, h1, hmul, hpoly, hrange, _⟩ := A.exists_projection
  let J : Unitriangular n k⟦X⟧ :=
    { toMatrix := G.toMatrix.map π
      diag_one i := by simp [h1]
      below_diag_zero h := by simp [G.below_diag_zero h] }
  obtain ⟨g, hg⟩ := Unitriangular.exists_map (reparam A.coordinate) (g := J)
    (fun i j => hrange (f i j))
  refine ⟨g, ?_⟩
  rw [StabilizerRelation, hg]
  intro i j
  have := hpoly _ (hf i j)
  rw [← map_inv, Unitriangular.mul_apply, map_sum] at this
  rw [Unitriangular.mul_apply]
  simp only [Unitriangular.map_apply, hmul] at this
  exact this

private theorem descent (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    ∃ f, FormalAdditiveHom f ∧ StabilizerRelation v f A := by
  obtain ⟨g, hg⟩ := exists_link h
  obtain ⟨f, hf, hgf⟩ := exists_formal_factor p (hg.delta h)
  refine ⟨f, hf, ?_⟩
  rw [← A.trans_id]
  exact hg.trans (by simpa [StabilizerRelation, mem_polynomialSubring] using hgf)

variable {ι σ : Type} [Fintype ι] [Finite σ]
  {U : FrameAction.{u} n ι} {w : ι → k} {x : σ → k}

theorem degree_twistedMap {d : ℕ} {z : k⟦X⟧}
    (hz : HasDegreeLE z d) (hA : A.cover.natDegree ≤ p ^ A.twist) :
    HasDegreeLE (A.twistedMap z) (d * p ^ A.twist) :=
  (hz.map _).reparam A.constantCoeff_cover (hasDegreeLE_coe.mpr hA)

private theorem deg_act (U : FrameAction.{u} n ι) {H : Unitriangular n k⟦X⟧}
    {d e : ℕ} (hle : e ≤ d) (hH : WeightedDegreeLE H e) {z : ι → k⟦X⟧}
    (hz : ∀ i, HasDegreeLE (z i) d) (i : ι) :
    HasDegreeLE (U.act H z i) (U.degree * d) := by
  let φ := Polynomial.coeToPowerSeries.ringHom (R := k)
  obtain ⟨H, hdeg, rfl⟩ := hH.lift
  choose y hy hy' using fun i => (hz i).exists_polynomial
  rw [show z = φ ∘ y from (funext hy').symm, ← U.map_act_apply]
  exact hasDegreeLE_coe.mpr (U.degree_act (hdeg.mono hle) hy i)

omit [Fintype ι] in
private theorem StabilizerRelation.act (hl : StabilizerRelation v f A)
    (hv : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∀ i, IsPolynomial (U.act f⁻¹ (C ∘ w) i) := by
  intro i
  rw [← A.reparam_coordinate_mem_polynomialSubring_iff, U.map_act_apply, map_inv]
  have hr : reparam A.coordinate ∘ C ∘ w = C ∘ w := funext fun _ => reparam_C ..
  have := U.act_mem A.polynomialSubring (Unitriangular.EntriesIn.inv hl) hv i
  rwa [mul_inv_rev, inv_inv, U.mul_act, U.act_inv_act, ← hr] at this

omit [Fintype ι] in
private theorem dvd_act {e : Unitriangular n k⟦X⟧} {X₀ : k⟦X⟧}
    (hd : ∀ i j, i < j → X₀ ∣ e i j)
    (U : FrameAction.{u} n ι) (z : ι → k⟦X⟧) (i : ι) :
    X₀ ∣ U.act e⁻¹ z i - z i := by
  let φ := Ideal.Quotient.mk (Ideal.span {X₀})
  have he : Unitriangular.map φ e = 1 := by
    apply Unitriangular.ext_lt
    intro i j hij
    rw [Unitriangular.map_apply, Unitriangular.one_apply_ne hij.ne]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hd i j hij))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    U.map_act_apply, map_inv, he, inv_one, U.one_act, Function.comp_apply, sub_self]

omit [Fintype ι] in
private def HasStabilizerFactor (U : FrameAction.{u} n ι) (w : ι → k) (v : Unitriangular n k⟦X⟧)
    (A : AdditiveSubstitution p k) : Prop :=
  ∃ e : Unitriangular n k⟦X⟧, Unitriangular.map constantCoeff e = 1 ∧
    U.act e (C ∘ w) = C ∘ w ∧ StabilizerRelation v e A

variable (p n k) in

public def BoundsJetTwist (b : ℕ → ℕ) : Prop :=
  ∀ {v : Unitriangular n k⟦X⟧}, FormalAdditiveHom v → ∀ m : ℕ,
    ∃ (A : AdditiveSubstitution p k) (e H : Unitriangular n k⟦X⟧),
      A.twist ≤ b m ∧ A.cover.natDegree ≤ p ^ A.twist ∧ FormalAdditiveHom e ∧
      (∀ i j, i < j → X ^ (m + 1) ∣ e i j) ∧ WeightedDegreeLE H (p ^ A.twist) ∧
      Unitriangular.map A.twistedMap v =
        Unitriangular.map (iterateFrobenius _ p A.twist) e * H

private theorem decimate_formal {b : ℕ → ℕ}
    (hb : BoundsJetTwist p n k b) (hv : FormalAdditiveHom v)
    {d : ℕ} (hw : ∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) :
    ∃ (B : AdditiveSubstitution p k), HasStabilizerFactor U w v B ∧
      B.cover.natDegree ≤ p ^ b (U.degree * (d + 1)) := by
  let m := U.degree * (d + 1)
  obtain ⟨B, e, H, hBn, hB, he, hord, hH, heq⟩ := hb hv m
  refine ⟨B, ⟨e, formalAdditiveHom_constantCoeff he, ?_, ?_⟩, ?_⟩
  · 
    
    suffices hz : U.act e⁻¹ (C ∘ w) = C ∘ w from by
      conv_lhs => rw [← hz]
      rw [U.act_inv_act]
    funext i
    let F := iterateFrobenius k⟦X⟧ p B.twist
    have c : F ∘ C ∘ w = B.twistedMap ∘ C ∘ w := by
      funext j; simp [F, iterateFrobenius_def]
    have h₁ : HasDegreeLE (F (U.act e⁻¹ (C ∘ w) i)) (m * p ^ B.twist) := by
      have inv : Unitriangular.map F e⁻¹ = H * Unitriangular.map B.twistedMap v⁻¹ := by
        rw [map_inv, map_inv, heq, mul_inv_rev, mul_inv_cancel_left]
      rw [U.map_act_apply, inv, c, U.mul_act, ← U.map_act,
        show m * p ^ B.twist = _ from mul_assoc U.degree (d + 1) _]
      exact deg_act U (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hH
        (fun j => degree_twistedMap ((hw j).mono (Nat.le_succ _)) hB) i
    apply iterateFrobenius_inj k⟦X⟧ p B.twist
    rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) B.q_pos)
      (h₁.sub ?_) ?_
    · rw [Function.comp_apply, iterateFrobenius_def, ← map_pow]
      exact HasDegreeLE.C _
    · rw [← map_sub, iterateFrobenius_def, pow_mul]
      exact pow_dvd_pow_of_dvd (dvd_act hord U (C ∘ w) i) _
  · intro i j
    rw [B.mem_polynomialSubring_iff, ← Unitriangular.map_apply, map_mul, twistedMap_coordinate, map_inv, heq,
      mul_inv_rev, inv_mul_cancel_right]
    exact Unitriangular.EntriesIn.inv (s := polynomialSubring) (fun i j => (hH i j).isPolynomial) i j
  · exact hB.trans (Nat.pow_le_pow_right (NeZero.pos p) hBn)

theorem BoundsJetTwist.exists_stabilizer_factor {b : ℕ → ℕ}
    (hb : BoundsJetTwist p n k b) (hΔ :
    PolynomialTranslationRatio (Unitriangular.map A.twistedMap v))
    (hw : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∃ (B : AdditiveSubstitution p k) (e : Unitriangular n k⟦X⟧),
      Unitriangular.map constantCoeff e = 1 ∧
      U.act e (C ∘ w) = C ∘ w ∧
      (∀ i j, (v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e) i j ∈ (A.trans B).polynomialSubring) ∧
      ∀ d, A = AdditiveSubstitution.id p k → FormalAdditiveHom v →
        (∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) →
        B.cover.natDegree ≤ p ^ b (U.degree * (d + 1)) := by
  let S := {B | HasStabilizerFactor U w v (A.trans B)}
  have h : S.Nonempty := by
    obtain ⟨f, hf, hl⟩ := descent hΔ
    obtain ⟨d, hd⟩ := exists_hasDegreeLE (hl.act hw)
    obtain ⟨B, ⟨e, he, hs, hl'⟩, _⟩ := decimate_formal hb hf hd
    exact ⟨B, e, he, hs, hl.trans hl'⟩
  obtain ⟨B, ⟨e, he, hs, hl⟩, hm⟩ :=
    (measure (fun B : AdditiveSubstitution p k => B.cover.natDegree)).wf.has_min S h
  refine ⟨B, e, he, hs, hl, fun d hA hv hd => ?_⟩
  obtain ⟨B', hs', hb⟩ := decimate_formal hb hv hd
  refine le_trans (le_of_not_gt (hm B' ?_)) hb
  change HasStabilizerFactor ..; rwa [hA, AdditiveSubstitution.id_trans]

theorem exists_stabilizer_factor (hx : IsPBasis p x) (hΔ :
    PolynomialTranslationRatio (Unitriangular.map A.twistedMap v))
    (hw : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∃ (B : AdditiveSubstitution p k) (e : Unitriangular n k⟦X⟧),
      Unitriangular.map constantCoeff e = 1 ∧
      U.act e (C ∘ w) = C ∘ w ∧
      (∀ i j, (v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e) i j ∈ (A.trans B).polynomialSubring) ∧
      ∀ d, A = AdditiveSubstitution.id p k → FormalAdditiveHom v →
        (∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) →
        B.cover.natDegree ≤ degreeBound p U k d := by
  have hb : BoundsJetTwist p n k (jetCount p n k) :=
    fun hv m => exists_jet_factorization hx hv m
  simpa only [degreeBound_eq] using hb.exists_stabilizer_factor hΔ hw

end Stabilizer

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {R : Type*} [CommRing R] {z : k⟦X⟧}

private theorem add_entry (x y : Unitriangular 2 R) :
    (x * y) 0 1 = x 0 1 + y 0 1 := by
  simp [Unitriangular.mul_apply, Fin.sum_univ_two, add_comm]

private theorem sub_entry (x y : Unitriangular 2 R) :
    (x⁻¹ * y) 0 1 = y 0 1 - x 0 1 := by
  rw [eq_sub_iff_add_eq', ← add_entry, mul_inv_cancel_left]

private theorem exists_matrix (hz : IsPolynomial (OAI.RingTheory.PowerSeries.translate z - PowerSeries.map C z)) :
    ∃ v : Unitriangular 2 k⟦X⟧, PolynomialTranslationRatio v ∧ v 0 1 = z := by
  let v : Unitriangular 2 k⟦X⟧ := Unitriangular.ofUpper fun _ => z
  have he : v 0 1 = z := Unitriangular.ofUpper_apply _ zero_lt_one
  refine ⟨v, ?_, he⟩
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [show i = 0 by omega, show j = 1 by omega, sub_entry,
      Unitriangular.map_apply, Unitriangular.map_apply, he]
    exact hz
  · rw [Unitriangular.diag_one]; exact .one
  · rw [Unitriangular.below_diag_zero _ h]; exact .zero

private theorem isPolynomial_of_coefficientGap {q d : ℕ} {P : k⟦X⟧} (hP : HasDegreeLE P d) (hne : P ≠ 0)
    (hlt : d < q) (hz : CoefficientGap z q d) (h : HasDegreeLE (P * z) (q - 1)) :
      IsPolynomial z := by
  let H : k⟦X⟧ := trunc q z
  have hH : HasDegreeLE H (q - d - 1) := by
    intro i hi
    unfold H
    rw [Polynomial.coeff_coe, coeff_trunc]
    split
    · exact hz _ (q - i) (by omega) (by omega) (by rw [show i + (q - i)=q by omega])
    · rfl
  have he : z = H := by
    apply mul_left_cancel₀ hne
    rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt (show q - 1 < q by omega)
      (h.sub ((hP.mul hH).mono (by omega))) ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right (X_pow_dvd_iff.mpr fun i hi => ?_) _
    simp [H, coeff_trunc, hi]
  exact he.symm ▸ hH.isPolynomial

theorem isPolynomial_of_mul_pow (hz : IsPolynomial (OAI.RingTheory.PowerSeries.translate z - PowerSeries.map C z))
    {P : k⟦X⟧} (hP : IsPolynomial P) (hne : P ≠ 0) {n : ℕ} (h : IsPolynomial (P * z ^ p ^ n)) :
    IsPolynomial z := by
  have hz' : IsPolynomial (OAI.RingTheory.PowerSeries.translate (z ^ p ^ n) - PowerSeries.map C (z ^ p ^ n)) := by
    rw [map_pow, map_pow, ← sub_pow_char_pow]
    exact hz.pow _
  obtain ⟨v, hv, he⟩ := exists_matrix hz'
  obtain ⟨d, hd⟩ := hP.exists_hasDegreeLE
  obtain ⟨d', hd'⟩ := h.exists_hasDegreeLE
  obtain ⟨t, ht, hge⟩ := ((eventually_coefficientGap p hv d).and
    (Filter.eventually_ge_atTop (max d d'))).exists
  have : t < p ^ t := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hgap := ht 0 1
  rw [he] at hgap
  exact isPolynomial_of_frobenius (isPolynomial_of_coefficientGap hd hne (by omega) hgap (hd'.mono (by omega)))

private def additiveOperator (p : ℕ) (s : Finset ℕ) (P : ℕ → k⟦X⟧) (f : k⟦X⟧) : k⟦X⟧ :=
  ∑ j ∈ s, P j * f ^ p ^ j

variable {s : Finset ℕ} {P : ℕ → k⟦X⟧}

private theorem additiveOperator_sub (f g : k⟦X⟧) :
    additiveOperator p s P (f - g) = additiveOperator p s P f - additiveOperator p s P g := by
  simp [additiveOperator, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

omit [CharP k p] in
private theorem zero_of_additiveOperator {d n : ℕ} (hlt : d < n)
    (hP : ∀ j ∈ s, HasDegreeLE (P j) d) (hne : ∃ j ∈ s, P j ≠ 0)
    (hz : X ^ n ∣ z) (h : HasDegreeLE (additiveOperator p s P z) d) : z = 0 := by
  
  have he := eq_zero_of_dvd_of_degree_lt hlt h (Finset.dvd_sum (fun j _ =>
    dvd_mul_of_dvd_right (hz.trans (dvd_pow_self z (NeZero.ne (p ^ j)))) _))
  by_contra hzn
  
  obtain ⟨i, ⟨hi, hi'⟩, hm⟩ := wellFounded_lt.has_min {j | j ∈ s ∧ P j ≠ 0} hne
  suffices z ∣ P i from hi' (eq_zero_of_dvd_of_degree_lt hlt (hP i hi) (hz.trans this))
  apply (mul_dvd_mul_iff_right (pow_ne_zero (p ^ i) hzn)).mp
  rw [additiveOperator, ← Finset.add_sum_erase _ _ hi] at he
  rw [eq_neg_of_add_eq_zero_left he, dvd_neg, ← pow_succ']
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
  by_cases h0 : P j = 0
  · rw [h0, zero_mul]; exact dvd_zero _
  · have hlt : i < j := lt_of_le_of_ne (le_of_not_gt (hm j ⟨hj, h0⟩)) hji.symm
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (pow_lt_pow_right₀
      (Fact.out : p.Prime).one_lt hlt)) _

private theorem exists_substitution_formal {b : ℕ → ℕ}
    (hb : BoundsJetTwist p 2 k b)
    {v : Unitriangular 2 k⟦X⟧} (hv : FormalAdditiveHom v)
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (additiveOperator p s P (v 0 1))) : ∃ A : AdditiveSubstitution p k,
      v 0 1 ∈ A.polynomialSubring := by
  obtain ⟨d, hd⟩ := exists_hasDegreeLE (v := fun j : s => P j) (fun j => hP j j.prop)
  obtain ⟨d', hd'⟩ := h.exists_hasDegreeLE
  let m := max d' (d + s.sup (p ^ ·))
  obtain ⟨A, e, H, _, hA, _, he, hH, heq⟩ := hb hv m
  have hH' : HasDegreeLE (H 0 1) (p ^ A.twist) := by simpa using hH 0 1
  
  let Q := A.twistedMap ∘ P
  have hQ (j) (hj : j ∈ s) : HasDegreeLE (Q j) (d * p ^ A.twist) :=
    degree_twistedMap (hd ⟨_, hj⟩) hA
  have hz : X ^ ((m + 1) * p ^ A.twist) ∣ A.twistedMap (v 0 1) - H 0 1 := by
    rw [pow_mul, ← Unitriangular.map_apply, heq, add_entry, add_sub_cancel_right]
    exact pow_dvd_pow_of_dvd (he 0 1 zero_lt_one) _
  have hdeg : HasDegreeLE (additiveOperator p s Q (A.twistedMap (v 0 1) - H 0 1))
      (m * p ^ A.twist) := by
    rw [additiveOperator_sub]
    refine HasDegreeLE.sub ?_ ?_
    · simpa [additiveOperator, Q] using
        degree_twistedMap (hd'.mono (le_max_left d' (d + s.sup (p ^ ·)))) hA
    · refine HasDegreeLE.sum fun j hj => ((hQ j hj).mul (hH'.pow _)).mono ?_
      rw [mul_comm (p ^ A.twist), ← add_mul]
      exact Nat.mul_le_mul_right _ ((Nat.add_le_add_left (Finset.le_sup hj) _).trans
        (le_max_right ..))
  refine ⟨A, ?_⟩
  have hzero : A.twistedMap (v 0 1) - H 0 1 = 0 := by
    refine zero_of_additiveOperator (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) A.q_pos)
      (fun j hj => (hQ j hj).mono (Nat.mul_le_mul_right _ (by omega))) ?_ hz hdeg
    obtain ⟨j, hj, hj'⟩ := hne
    exact ⟨j, hj, (map_ne_zero_iff _ A.twistedMap_injective).mpr hj'⟩
  rw [A.mem_polynomialSubring_iff, sub_eq_zero.mp hzero]
  exact hH'.isPolynomial

theorem BoundsJetTwist.exists_substitution_of_additive_relation {b : ℕ → ℕ}
    (hb : BoundsJetTwist p 2 k b)
    (hz : IsPolynomial (OAI.RingTheory.PowerSeries.translate z - PowerSeries.map C z))
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (∑ j ∈ s, P j * z ^ p ^ j)) :
    ∃ A : AdditiveSubstitution p k, z ∈ A.polynomialSubring := by
  change IsPolynomial (additiveOperator p s P z) at h
  obtain ⟨v, hv, he⟩ := exists_matrix hz
  obtain ⟨f, hf, hvf⟩ := exists_formal_factor p hv
  have hd : IsPolynomial (f 0 1 - z) := by rw [← he, ← sub_entry]; exact hvf ..
  have hd' : IsPolynomial (additiveOperator p s P (f 0 1 - z)) :=
    polynomialSubring.sum_mem (fun j hj => (hP j hj).mul (hd.pow _))
  rw [additiveOperator_sub] at hd'
  obtain ⟨A, hA⟩ := exists_substitution_formal hb hf hP hne
    (by simpa only [sub_add_cancel] using hd'.add h)
  exact ⟨A, by simpa only [sub_sub_cancel] using A.polynomialSubring.sub_mem hA (A.mem_polynomialSubring hd)⟩

theorem exists_substitution_of_additive_relation {σ : Type} [Finite σ] {x : σ → k} (hx : IsPBasis p x)
    (hz : IsPolynomial (OAI.RingTheory.PowerSeries.translate z - PowerSeries.map C z))
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (∑ j ∈ s, P j * z ^ p ^ j)) :
    ∃ A : AdditiveSubstitution p k, z ∈ A.polynomialSubring := by
  have hb : BoundsJetTwist p 2 k (jetCount p 2 k) :=
    fun hv m => exists_jet_factorization hx hv m
  exact hb.exists_substitution_of_additive_relation hz hP hne h

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
end


-- === MODULE OAI.Analysis.Nonarchimedean.Ultraproduct.AlgebraicClosure ===
section

section

open Filter
open scoped NNReal Topology

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

section Roots

open Polynomial

variable {ι : Type*} {U : Ultrafilter ι} {K : ι → Type*}
  [∀ i, NormedField (K i)] [∀ i, IsAlgClosed (K i)]

theorem exists_root_boundedSubring {q : Polynomial (boundedSubring U K)}
    (hq : q.Monic) (hd : 0 < q.natDegree) : ∃ x, q.IsRoot x := by
  let g (i : ι) : boundedSubring U K →+* K i :=
    (Pi.evalRingHom K i).comp (boundedSubring U K).subtype
  have hex (i : ι) : ∃ x, (q.map (g i)).IsRoot x :=
    IsAlgClosed.exists_root _ (ne_of_gt (natDegree_pos_iff_degree_pos.mp
      (by rw [hq.natDegree_map]; exact hd)))
  choose x hx using hex
  choose C hC using fun n ↦ (q.coeff n).property
  let B : ℕ → ℝ≥0 := fun n => (C n).toNNReal
  have hb : x ∈ boundedSubring U K := by
    refine ⟨((Finset.range q.natDegree).sup B + 1 : ℝ≥0),
      ((eventually_all_finset (Finset.range q.natDegree)).mpr (fun n _ ↦ hC n)).mono ?_⟩
    intro i hi
    rw [← coe_nnnorm]
    apply NNReal.coe_le_coe.mpr
    refine ((hx i).norm_lt_cauchyBound (hq.map _).ne_zero).le.trans ?_
    rw [cauchyBound, hq.natDegree_map, (hq.map _).leadingCoeff, nnnorm_one, div_one]
    refine add_le_add_left (Finset.sup_mono_fun ?_) _
    intro j hj
    rw [coeff_map]
    exact NNReal.coe_le_coe.mp ((hi j hj).trans (Real.le_coe_toNNReal _))
  refine ⟨⟨x, hb⟩, ?_⟩
  rw [IsRoot.def]
  ext i
  change g i (q.eval _) = 0
  rw [← eval_map_apply]
  exact hx i

theorem isAlgClosed : IsAlgClosed (Ultraproduct U K) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hl : p ∈ lifts (mk (U := U) (R := K)) :=
    p.lifts_iff_coeff_lifts.mpr fun _ ↦ mk_surjective _
  obtain ⟨q, rfl, hd, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  obtain ⟨x, hx⟩ := exists_root_boundedSubring hq (by rw [hd]; exact hirr.natDegree_pos)
  exact ⟨_, hx.map⟩

end Roots

private lemma exists_norm_between (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
    {r s : ℝ} (hr₀ : 0 ≤ r) (hrs : r < s) : ∃ x : K, r < ‖x‖ ∧ ‖x‖ < s := by
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  have ht := hr₀.trans_lt hrt
  obtain ⟨c, hc⟩ : ∃ c : K, 1 < ‖c‖ := NontriviallyNormedField.non_trivial
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ ((one_lt_div ht).mpr hts)
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; exact hc.not_ge hn.le)
  rw [div_pow, lt_div_iff₀ (pow_pos ht n)] at hn
  obtain ⟨m, hm₁, hm₂⟩ := exists_mem_Ico_zpow (pow_pos ht n) hc
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m + 1)) hn₀
  refine ⟨x, hrt.trans (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) ?_),
    lt_of_pow_lt_pow_left₀ n (ht.trans hts).le ?_⟩
  · rw [← norm_pow, hx, norm_zpow]
    exact hm₂
  · rw [← norm_pow, hx, norm_zpow, zpow_add₀ (zero_lt_one.trans hc).ne', zpow_one, mul_comm]
    exact (mul_le_mul_of_nonneg_left hm₁ (norm_nonneg _)).trans_lt hn

theorem allRadii_of_isAlgClosed
    {U : Ultrafilter ℕ} {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hU : (U : Filter ℕ) ≤ atTop) : AllRadii (Ultraproduct U (fun _ => K)) := by
  constructor
  intro r hr
  obtain ⟨s, -, hrs, hs⟩ := exists_seq_strictAnti_tendsto r
  choose x h₁ h₂ using fun n ↦ exists_norm_between K hr.le (hrs n)
  have ht : Tendsto (fun i ↦ ‖x i‖) (U : Filter ℕ) (𝓝 r) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun i ↦ (h₁ i).le) (fun i ↦ (h₂ i).le)).mono_left hU
  exact Ultraproduct.exists_norm_eq x ht

end OAI.Analysis.Nonarchimedean.Ultraproduct
end


-- === MODULE OAI.Analysis.Nonarchimedean.FieldExtensions ===
section

section

open Filter
open scoped NNReal

namespace OAI.Analysis.Nonarchimedean

universe u

theorem exists_normedField_of_valuation {R : Type u} [CommRing R] (v : Valuation R ℝ≥0) :
    ∃ (F : Type u) (_ : NormedField F) (_ : IsUltrametricDist F) (f : R →+* F),
      (∀ x, ‖f x‖ = v x) ∧ ∀ z : F, ∃ a b : R, z = f a / f b := by
  let Q := R ⧸ v.supp
  let w := v.onQuot le_rfl
  have h : nonZeroDivisors Q ≤ w.supp.primeCompl := by
    intro x hx
    change x ∉ w.supp
    rw [v.supp_quot_supp]
    exact nonZeroDivisors.ne_zero hx
  let F := FractionRing Q
  let t := w.extendToLocalization h F
  let A : AbsoluteValue F ℝ := {
    toFun x := t x
    map_mul' _ _ := by rw [map_mul]; rfl
    nonneg' _ := NNReal.coe_nonneg _
    eq_zero' _ := NNReal.coe_eq_zero.trans t.zero_iff
    add_le' x y := by
      exact_mod_cast (t.map_add x y).trans (max_le (by simp) (by simp)) }
  let := A.toNormedField
  refine ⟨F, inferInstance, ?_, (algebraMap Q F).comp (Ideal.Quotient.mk _), ?_, ?_⟩
  · exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_nnnorm t.map_add
  · intro x
    change (t (algebraMap Q F (Ideal.Quotient.mk _ x)) : ℝ) = _
    rw [w.extendToLocalization_apply_map_apply]
    rfl
  · intro z
    obtain ⟨⟨a⟩, ⟨b⟩, -, hz⟩ := IsFractionRing.div_surjective Q z
    exact ⟨a, b, hz.symm⟩

open UniformSpace

theorem exists_sphericallyComplete_isAlgClosed (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] :
    ∃ (F : Type u) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : NormedAlgebra K F), SphericallyComplete F ∧ IsAlgClosed F ∧ AllRadii F := by
  obtain ⟨c, hc⟩ : ∃ c : K, 1 < ‖c‖ := NontriviallyNormedField.non_trivial
  let L := Completion K
  have hc' : 1 < ‖algebraMap K L c‖ := by rw [norm_algebraMap']; exact hc
  let : NontriviallyNormedField L :=
    { (inferInstance : NormedField L) with non_trivial := ⟨_, hc'⟩ }
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  let M := AlgebraicClosure L
  let := spectralNorm.nontriviallyNormedField L M
  let := spectralNorm.normedAlgebra L M
  have : IsUltrametricDist M := IsUltrametricDist.of_normedAlgebra L
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let F := Ultraproduct U (fun _ => M)
  let g : ContractiveHom K F := (Ultraproduct.diagonal U M).comp
    ((ContractiveHom.algebraMap L M).comp (ContractiveHom.algebraMap K L))
  let : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with non_trivial := ⟨g c, by rwa [g.norm_map]⟩ }
  exact ⟨F, inferInstance, inferInstance, g.toNormedAlgebra,
    Ultraproduct.sphericallyComplete_of_tendsto _ (tendsto_id'.mpr hU),
    Ultraproduct.isAlgClosed, Ultraproduct.allRadii_of_isAlgClosed hU⟩

end OAI.Analysis.Nonarchimedean
end


-- === MODULE OAI.Analysis.Nonarchimedean.BoundedSeries.FractionField ===
section

open OAI.RingTheory OAI.RingTheory.Frobenius

section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

universe u

public def ApproximateAdditiveRelation {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (z : BoundedSeries K) : Prop :=
  ∃ (s : Finset ℕ) (P : ℕ → BoundedSeries K), (∀ j ∈ s, ‖P j‖ ≤ 1 ∧ (P j).IsPolynomial) ∧
    (∃ j ∈ s, ‖P j‖ = 1) ∧ ‖∑ j ∈ s, P j * z ^ (p ^ j)‖ ≤ 1

section

variable {ι K : Type*} [Finite ι]
  [NormedField K] [IsUltrametricDist K]
  {p : ℕ} {b : ι → K}

private lemma coeff_pSum_C
    (d : (Option ι → Fin p) → K) (n : ℕ) :
    coeff n (pSum p (Option.elim' X (fun i => C (b i))) (fun e => C (d e)))
      = if h : n < p then
          pSum p b (fun e => d (Option.elim' (⟨n, h⟩ : Fin p) e))
        else 0 := by
  rw [pSum_option_elim', map_sum]
  have term (i : Fin p) :
      coeff n (pSum p (fun j => C (b j)) (fun e => C (d (Option.elim' i e))) * X ^ i.val)
        = if n = i.val then pSum p b (fun e => d (Option.elim' i e)) else 0 := by
    rw [← map_pSum C p b (fun e => d (Option.elim' i e))]
    exact PowerSeries.coeff_C_mul_X_pow ..
  split
  next hn =>
    rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin p)]
    · rw [term, if_pos rfl]
    · intro i _ hi
      rw [term, if_neg (fun h => hi (Fin.ext h.symm))]
    · simp
  next hn =>
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [term, if_neg]
    exact (i.isLt.trans_le (le_of_not_gt hn)).ne'

variable [IsFrobeniusExponent (BoundedSeries K) p]

private lemma tail_pSum (x : ι → BoundedSeries K) (c : (ι → Fin p) → BoundedSeries K) :
    pSum p x c =
      X ^ p * pSum p x (fun e => tail (c e)) +
      pSum p x (fun e => C (coeff 0 (c e))) := by
  rw [← pSum_smul, ← pSum_add]
  congr 1
  funext e
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_zero_eq, ← eq_X_mul_tail_add_C]

private lemma coeff_X_pow_mul (f : BoundedSeries K) (n d : ℕ) :
    coeff d (X ^ n * f) = if n ≤ d then coeff (d - n) f else 0 :=
  PowerSeries.coeff_X_pow_mul' ..

lemma coeff_pSum
    (c : (Option ι → Fin p) → BoundedSeries K) (n : ℕ) (i : Fin p) :
    coeff (p * n + i.val) (pSum p (Option.elim' X (fun j => C (b j))) c)
      = pSum p b (fun e => coeff n (c (Option.elim' i e))) := by
  induction n generalizing c with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, tail_pSum, map_add,
      coeff_X_pow_mul, if_neg (not_le.mpr i.isLt), zero_add,
      coeff_pSum_C (fun e => coeff 0 (c e)), dif_pos i.isLt]
  | succ n ih =>
    have h : p ≤ p * (n + 1) + i.val := by rw [Nat.mul_succ]; omega
    rw [tail_pSum, map_add, coeff_X_pow_mul, if_pos h,
      coeff_pSum_C (fun e => coeff 0 (c e)), dif_neg (not_lt.mpr h), add_zero,
      show p * (n + 1) + i.val - p = p * n + i.val by rw [Nat.mul_succ]; omega, ih]
    simp only [coeff_tail]

omit [IsFrobeniusExponent (BoundedSeries K) p] in
private lemma pow_norm_le {f : BoundedSeries K} {r : ℝ}
    (h : ∀ n, ‖coeff n f‖ ^ p ≤ r) : ‖f‖ ^ p ≤ r := by
  have hsup : IsLUB (Set.range fun n => ‖coeff n f‖) ‖f‖ :=
    isLUB_iff_le_iff.mpr fun b => norm_le_iff.trans (by
      constructor
      · rintro h _ ⟨n, rfl⟩
        exact h n
      · exact fun h n => h ⟨n, rfl⟩)
  have hc : IsClosed {x : ℝ | x ^ p ≤ r} :=
    isClosed_le (continuous_id.pow p) continuous_const
  exact closure_minimal (by rintro _ ⟨n, rfl⟩; exact h n)
    hc (hsup.mem_closure (Set.range_nonempty _))

lemma norm_pow_le_norm_pSum (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1)
    (c : (Option ι → Fin p) → BoundedSeries K) (e : Option ι → Fin p) :
    ‖c e‖ ^ p ≤ ‖pSum p (Option.elim' X (fun i => C (b i))) c‖ := by
  apply pow_norm_le
  intro n
  refine le_trans ?_ (norm_coeff_le _ (p * n + (e none).val))
  rw [coeff_pSum]
  simpa only [Option.elim'_none_some] using
    le_norm_pSum hu hb (fun f => coeff n (c (Option.elim' (e none) f))) (e ∘ some)

lemma isPBasis_adjoin_X [NeZero p] (hx : IsPBasis p b)
    (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1) :
    IsPBasis p (Option.elim' X (fun i => C (b i))) := by
  refine ⟨(isPIndependent_iff _ _).mpr ?_, ?_⟩
  · intro c hc
    funext e
    change c e = 0
    by_contra h
    have hi := norm_pow_le_norm_pSum hb hu c e
    rw [hc, norm_zero] at hi
    exact (pow_pos (norm_pos_iff.mpr h) p).not_ge hi
  intro z
  let g (e : Option ι → Fin p) (n : ℕ) :=
    hx.coeff (coeff (p * n + (e none).val) z) (e ∘ some)
  have h (e : Option ι → Fin p) : ∃ r, ∀ n, ‖g e n‖ ≤ r := by
    refine ⟨max 1 ‖z‖, fun n => ?_⟩
    rcases le_total ‖g e n‖ 1 with h | h
    · exact le_max_of_le_left h
    have h' := le_norm_pSum hu hb (hx.coeff (coeff (p * n + (e none).val) z)) (e ∘ some)
    rw [hx.pSum_coeff] at h'
    exact le_max_of_le_right
      ((le_self_pow₀ h (NeZero.ne p)).trans (h'.trans (norm_coeff_le ..)))
  refine ⟨fun e => ofCoeff (g e) (h e), BoundedSeries.ext fun d => ?_⟩
  obtain ⟨n, i, rfl⟩ : ∃ (n : ℕ) (i : Fin p), d = p * n + i.val :=
    ⟨_, ⟨_, Nat.mod_lt d (NeZero.pos _)⟩, (Nat.div_add_mod ..).symm⟩
  simp only [coeff_pSum, coeff_ofCoeff]
  exact hx.pSum_coeff (coeff (p * n + i.val) z)

private lemma norm_le_mul_X_pow (f : BoundedSeries K) (k : ℕ) :
    ‖f‖ ≤ ‖X ^ k * f‖ := by simp [norm_mul, norm_pow]

lemma norm_pow_le_norm_pSum_of_constantCoeff (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1)
    (x : ι → BoundedSeries K) (hx : ∀ i, constantCoeff (x i) = b i) (hx' : ∀ i, ‖x i‖ ≤ 1)
    (c : (ι → Fin p) → BoundedSeries K) (e : ι → Fin p) :
    ‖c e‖ ^ p ≤ ‖pSum p x c‖ := by
  have hzero (c : (ι → Fin p) → BoundedSeries K) (e : ι → Fin p) :
      ‖coeff 0 (c e)‖ ^ p ≤ ‖pSum p x c‖ := by
    rw [coeff_zero_eq]
    refine le_trans ?_ (constantCoeff.norm_le (pSum p x c))
    rw [map_pSum, funext hx]
    exact le_norm_pSum hu hb (fun e => constantCoeff (c e)) e
  apply pow_norm_le
  intro n
  induction n generalizing c with
  | zero => exact hzero c e
  | succ n ih =>
    rw [← coeff_tail]
    refine ((ih (fun e => tail (c e))).trans (norm_le_mul_X_pow _ p)).trans ?_
    rw [eq_sub_iff_add_eq.mpr (tail_pSum x c).symm]
    refine Ultrametric.sub le_rfl ?_
    let := Fintype.ofFinite (ι → Fin p)
    rw [pSum_eq]
    apply Ultrametric.sum (norm_nonneg _)
    intro e' _
    rw [← map_pow, ← mul_one ‖pSum p x c‖]
    apply Ultrametric.mul
    · exact (C.norm_le _).trans ((norm_pow _ _).trans_le (hzero c e'))
    · exact (norm_pMonomial_le (r := 1) norm_one.le hx' e').trans_eq (pMonomial_one _)

end

section

variable {ι : Type*} [Finite ι]

section

variable {R F : Type*} [CommRing R] [Field F] (f : R →+* F)

private lemma clear_one {x : F} (hx : ∃ a b, x = f a / f b) :
    ∃ a b, f b ≠ 0 ∧ f a = f b * x := by
  obtain ⟨a, b, rfl⟩ := hx
  by_cases hb : f b = 0
  · exact ⟨0, 1, by simp [hb]⟩
  · exact ⟨a, b, hb, (mul_div_cancel₀ _ hb).symm⟩

private lemma exists_common_denominator (c : ι → F) (hc : ∀ i, ∃ a b, c i = f a / f b) :
    ∃ (b : R) (d : ι → R), f b ≠ 0 ∧ ∀ i, f (d i) = f b * c i := by
  let := Fintype.ofFinite ι
  choose a b hb ha using fun i => clear_one f (hc i)
  let t := ∏ i, b i
  have hd (i : ι) : ∃ d, f d = f t * c i := by
    obtain ⟨s, hs⟩ : b i ∣ t := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [mul_comm] at hs
    exact ⟨s * a i, by rw [hs, map_mul, map_mul, mul_assoc, ha]⟩
  choose d hd using hd
  refine ⟨t, d, ?_, hd⟩
  unfold t
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i

end

variable {p : ℕ}

section

variable {R F : Type*} [NormedCommRing R] [NormedField F]
  {x : ι → R} (f : R →+* F)
  (hdiv : ∀ z : F, ∃ a b, z = f a / f b)
include hdiv

private lemma spanning_frac [NeZero p] (hs : IsPSpanning p x) :
    IsPSpanning p (fun i => f (x i)) := by
  intro z
  obtain ⟨a, b, hb, ha⟩ := clear_one f (hdiv z)
  obtain ⟨c, hc⟩ := hs (b ^ (p - 1) * a)
  refine ⟨(f b)⁻¹ • (fun e => f (c e)), ?_⟩
  rw [pSum_smul, ← map_pSum, hc, map_mul, map_pow, ha, ← mul_assoc _ (f b),
    ← pow_succ, Nat.sub_add_cancel (NeZero.pos p), inv_pow, inv_mul_cancel_left₀]
  exact pow_ne_zero p hb

private lemma bound_frac (hf : ∀ a, ‖f a‖ = ‖a‖) (hu : ∀ i, ‖x i‖ = 1)
    (hb : ∀ c e, ‖c e‖ ^ p ≤ ‖pSum p x c‖) :
    PMonomialBound p (fun i => f (x i)) 1 := by
  intro c e
  have hunit : (fun i => ‖f (x i)‖) = 1 := funext fun i => (hf _).trans (hu i)
  rw [one_mul, norm_mul, norm_pow, norm_pMonomial, hunit, pMonomial_one, mul_one]
  obtain ⟨b, d, hb0, hd⟩ := exists_common_denominator f c (fun i => hdiv _)
  have h := hb d e
  rw [← hf, hd, norm_mul, mul_pow, ← hf (pSum ..), map_pSum] at h
  rw [show (fun e => f (d e)) = f b • c from funext hd,
    pSum_smul, norm_mul, norm_pow] at h
  exact le_of_mul_le_mul_left h (pow_pos (norm_pos_iff.mpr hb0) p)

end

open UniformSpace
open scoped NNReal

private lemma exists_dense_isometric_embedding (F : Type u) [NormedField F] [IsUltrametricDist F] :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M) (_ : CompleteSpace M)
      (g : F →+* M), (∀ a, ‖g a‖ = ‖a‖) ∧ DenseRange g :=
  ⟨Completion F, inferInstance, inferInstance, inferInstance,
    Completion.coeRingHom, Completion.norm_coe, Completion.denseRange_coe⟩

theorem exists_complete_extension_with_pBasis
    [Fact p.Prime] {K : Type u} [NormedField K] [IsUltrametricDist K] [CharP K p]
    {b : ι → K} (hx : IsOrthonormalPBasis p b)
    (τ : ContractiveHom K (BoundedSeries K)) (hτ : ∀ x, constantCoeff (τ x) = x) :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M)
      (_ : CharP M p) (_ : CompleteSpace M) (j : ContractiveHom (BoundedSeries K) M),
      let y := fun i => j (Option.elim' X (fun i => C (b i)) i)
      (∀ f, ‖j f‖ = ‖f‖) ∧ IsOrthonormalPBasis p y ∧
        PMonomialBound p (fun i => j (τ (b i))) 1 := by
  have hb := hx.bound
  have hu := hx.unit
  
  let v : Valuation (BoundedSeries K) ℝ≥0 :=
    { nnnormHom with
      map_zero' := nnnorm_zero
      map_add_le_max' := IsUltrametricDist.isNonarchimedean_nnnorm }
  obtain ⟨F, _, _, f, hf, hdiv⟩ := exists_normedField_of_valuation v
  change ∀ x, ‖f x‖ = ‖x‖ at hf
  let x := Option.elim' X (fun i => C (b i))
  have xu (i) : ‖x i‖ = 1 := by
    cases i with
    | none => exact norm_X
    | some i => exact (C.norm_map (b i)).trans (hu i)
  have xb := bound_frac f hdiv hf xu (norm_pow_le_norm_pSum hb hu)
  have xs := spanning_frac f hdiv (isPBasis_adjoin_X hx.pBasis hb hu).spanning
  have τu (i) : ‖τ (b i)‖ = 1 := (τ.norm_map _).trans (hu i)
  have τb := bound_frac f hdiv hf (x := fun i => τ (b i)) τu
    (norm_pow_le_norm_pSum_of_constantCoeff hb hu _ (fun i => hτ (b i)) (fun i => (τu i).le))
  
  obtain ⟨M, _, _, _, g, hg, hd⟩ := exists_dense_isometric_embedding F
  have hj (x) : ‖(g.comp f) x‖ = ‖x‖ := (hg _).trans (hf x)
  let j : ContractiveHom (BoundedSeries K) M := ⟨g.comp f, fun x => (hj x).le⟩
  have : CharP M p :=
    charP_of_injective_ringHom (j.comp τ).toRingHom.injective p
  refine ⟨M, _, inferInstance, this, inferInstance, j, hj,
    ⟨?_, xb.map g hg hd, fun i => (hj _).trans (xu i)⟩, τb.map g hg hd⟩
  refine ⟨(xb.map g hg hd).independent ?_, xs.map_of_denseRange g hd⟩
  intro i
  exact norm_pos_iff.mp (zero_lt_one.trans_eq ((hj _).trans (xu i)).symm)

end

section

variable {p : ℕ} {M : Type*} [NormedField M] {H : Subfield M}

private lemma powers_dep (p : ℕ) {z : M} (hz : IsAlgebraic H z) :
    ¬ LinearIndependent H (fun i : ℕ => z ^ (p ^ i)) := by
  intro h
  obtain ⟨s, hs⟩ := hz.isIntegral.fg_adjoin_singleton
  refine @not_finite ℕ _ (h.finite_of_le_span_finite _ (s : Set M) ?_)
  rintro _ ⟨i, rfl⟩
  rw [hs]
  exact (Algebra.adjoin H ({z} : Set M)).pow_mem (Algebra.subset_adjoin rfl) _

private lemma normalized_relation (p : ℕ) {R : Type*} [CommRing R] (f : R →+* M)
    (hH : H ≤ Subfield.closure (Set.range f))
    (hrad : ∀ r : ℝ, 0 < r → ∃ a, ‖f a‖ = r)
    {z : M} (hz : IsAlgebraic H z) :
    ∃ (s : Finset ℕ) (d : ℕ → R), (∀ i ∈ s, ‖f (d i)‖ ≤ 1) ∧
      (∃ i ∈ s, ‖f (d i)‖ = 1) ∧ ∑ i ∈ s, f (d i) * z ^ (p ^ i) = 0 := by
  obtain ⟨s, c, hc, i, hi, hi'⟩ := not_linearIndependent_iff.mp (powers_dep (H := H) (z := z) p hz)
  have hd (j : ℕ) : ∃ a b, (c j : M) = f a / f b := by
    obtain ⟨_, ha, _, hb, e⟩ := Subfield.mem_closure_iff.mp (hH (c j).property)
    have le : Subring.closure (Set.range f) ≤ f.range :=
      Subring.closure_le.mpr Set.Subset.rfl
    obtain ⟨a, rfl⟩ := le ha
    obtain ⟨b, rfl⟩ := le hb
    exact ⟨_, _, e.symm⟩
  obtain ⟨b, d, hb, hd⟩ := exists_common_denominator f
    (fun j : s => (c j : M)) (fun j => hd j)
  obtain ⟨j, hj, hj'⟩ := s.exists_max_image (fun i => ‖f b * c i‖) ⟨i, hi⟩
  have hpos : 0 < ‖f b * c j‖ := lt_of_lt_of_le
    (norm_pos_iff.mpr (mul_ne_zero hb (by exact_mod_cast hi'))) (hj' i hi)
  obtain ⟨a, ha⟩ := hrad _ (inv_pos.mpr hpos)
  let d' (k : ℕ) := if hk : k ∈ s then a * d ⟨k, hk⟩ else 0
  have hd' (k) (hk : k ∈ s) : f (d' k) = f a * (f b * c k) := by
    unfold d'
    rw [dif_pos hk, map_mul, hd]
  refine ⟨s, d', ?_, ⟨j, hj, ?_⟩, ?_⟩
  · intro k hk
    rw [hd' k hk, norm_mul, ha]
    exact (inv_mul_le_one₀ hpos).mpr (hj' k hk)
  · rw [hd' j hj, norm_mul, ha, inv_mul_cancel₀ hpos.ne']
  · calc
      _ = (f a * f b) * ∑ k ∈ s, c k • z ^ (p ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hd' k hk, ← mul_assoc (f a), mul_assoc]
        rfl
      _ = 0 := by rw [hc, mul_zero]

theorem approximateAdditiveRelation_of_algebraic
    [Fact p.Prime] [IsUltrametricDist M] [CharP M p]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [AllRadii K]
    (j : ContractiveHom (BoundedSeries K) M) (hj : ∀ g, ‖j g‖ = ‖g‖)
    (hH : H ≤ Subfield.closure (Set.range (j.toRingHom.comp polynomialSubring.subtype)))
    {z : BoundedSeries K} {w : M} (hw : IsAlgebraic H w) (hz : ‖j z - w‖ ≤ 1) :
    ApproximateAdditiveRelation p z := by
  let f := j.toRingHom.comp polynomialSubring.subtype
  have hrad (r : ℝ) (hr : 0 < r) : ∃ a, ‖f a‖ = r := by
    obtain ⟨c, hc⟩ : ∃ c : K, ‖c‖ = r := AllRadii.exists_norm_eq _ hr
    exact ⟨⟨C c, isPolynomial_C _⟩, (hj _).trans ((norm_C _).trans hc)⟩
  obtain ⟨s, d, hd, ⟨i, hi, hi'⟩, h⟩ := normalized_relation p f hH hrad hw
  refine ⟨s, fun i => (d i : BoundedSeries K), fun k hk => ⟨(hj _).symm.trans_le (hd k hk), (d k).2⟩,
    ⟨i, hi, (hj _).symm.trans hi'⟩, ?_⟩
  rw [← hj, map_sum]
  simp only [map_mul, map_pow]
  change ‖∑ k ∈ s, f (d k) * j z ^ (p ^ k)‖ ≤ 1
  rw [← sub_zero (∑ k ∈ s, f (d k) * j z ^ (p ^ k)), ← h,
    ← Finset.sum_sub_distrib]
  refine Ultrametric.sum zero_le_one fun k hk => ?_
  rw [← mul_sub, ← sub_pow_char_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hd k hk)).trans
    (pow_le_one₀ (norm_nonneg _) hz)

end

end OAI.Analysis.Nonarchimedean.BoundedSeries
end


-- === MODULE OAI.RingTheory.AdditiveSubstitution.Integral ===
section

section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution

open OAI.Analysis.Nonarchimedean BoundedSeries

public structure Integral (p : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]
    extends AdditiveSubstitution p K where
  integral : ‖ofPolynomial cover‖ ≤ 1
  linear_unit : ‖cover.coeff 1‖ = 1
  leading_unit : ‖cover.leadingCoeff‖ = 1

theorem Integral.ext {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K] {a b : Integral p K} (h1 : a.twist = b.twist) (h2 : a.cover = b.cover) : a = b := by cases a; cases b; congr; exact AdditiveSubstitution.ext h1 h2

namespace Integral

variable {p : ℕ} {K L : Type*}
    [NormedField K] [IsUltrametricDist K]
    [NormedField L] [IsUltrametricDist L]
    (A B : Integral p K)

theorem norm_coeff_le_one (i : ℕ) : ‖A.cover.coeff i‖ ≤ 1 :=
  coeff_ofPolynomial i A.cover ▸ (norm_coeff_le ..).trans A.integral

section Roots

open Polynomial

theorem norm_root [NeZero p] {x : K} (hx : A.cover.eval x = 0) (hx0 : x ≠ 0) :
    ‖x‖ = 1 := by
  have hp := norm_pos_iff.mpr hx0
  have absurd (i : ℕ) (h : ‖A.cover.coeff i‖ = 1)
      (hl : ∀ j, A.cover.coeff j ≠ 0 → j ≠ i → ‖x‖ ^ j < ‖x‖ ^ i) : False := by
    have hi : A.cover.coeff i ≠ 0 := norm_pos_iff.mp (h ▸ zero_lt_one)
    rw [eval_eq_sum, Polynomial.sum_def,
      ← Finset.add_sum_erase _ _ (mem_support_iff.mpr hi)] at hx
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hx)
    rw [norm_mul, h, norm_pow, one_mul, norm_neg] at hnorm
    apply hnorm.not_gt
    refine Ultrametric.sum_lt (pow_pos hp _) fun j hj => ?_
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (A.norm_coeff_le_one j)).trans_lt
      (hl _ (mem_support_iff.mp hj) hne)
  rcases lt_trichotomy ‖x‖ 1 with h | h | h
  · refine (absurd 1 A.linear_unit fun j hj hne => pow_lt_pow_right_of_lt_one₀ hp h
      (lt_of_le_of_ne ?_ hne.symm)).elim
    exact Nat.pos_of_ne_zero (by rintro rfl; exact hj A.isAdditive.coeff_zero)
  · exact h
  · exact (absurd _ A.leading_unit fun j hj hne => pow_lt_pow_right₀ h
      ((le_natDegree_of_ne_zero hj).lt_of_ne hne)).elim

theorem norm_root_le [NeZero p] {x : K} (hx : A.cover.eval x = 0) : ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  exact (norm_root A hx h).le

theorem separable [CharP K p] : A.cover.Separable :=
  ⟨0, Polynomial.C (A.cover.coeff 1)⁻¹, by
    rw [A.isAdditive.derivative, zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ A.linear_ne_zero, C_1]⟩

variable [Fact p.Prime] [CharP K p]

theorem root_gap {x y : K} (hx : A.cover.eval x = 0) (hy : A.cover.eval y = 0)
    (hne : x ≠ y) : ‖x - y‖ = 1 :=
  norm_root A (by rw [A.isAdditive.eval_sub, hx, hy, sub_zero]) (sub_ne_zero.mpr hne)

end Roots

public def id (p : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K] : Integral p K where
  toAdditiveSubstitution := AdditiveSubstitution.id p K
  integral := by simpa only [AdditiveSubstitution.cover_id, ofPolynomial_X] using (norm_X_le (R := K))
  linear_unit := by simp
  leading_unit := by simp

theorem toAdditiveSubstitution_id : (id p K).toAdditiveSubstitution = AdditiveSubstitution.id p K := rfl
@[simp] theorem twist_id : (id p K).twist = 0 := rfl
@[simp] theorem cover_id : (id p K).cover = Polynomial.X := rfl

public def map (φ : ContractiveHom K L) : Integral p L where
  toAdditiveSubstitution := A.toAdditiveSubstitution.map φ.toRingHom
  integral := by
    rw [AdditiveSubstitution.cover_map, ← map_ofPolynomial]
    exact ((BoundedSeries.map φ).norm_le _).trans A.integral
  linear_unit := by
    rw [AdditiveSubstitution.cover_map, Polynomial.coeff_map]
    exact (φ.norm_map _).trans A.linear_unit
  leading_unit := by
    rw [AdditiveSubstitution.cover_map, Polynomial.leadingCoeff_map_of_injective (RingHom.injective _)]
    exact (φ.norm_map _).trans A.leading_unit

theorem toAdditiveSubstitution_map (φ : ContractiveHom K L) :
    (A.map φ).toAdditiveSubstitution = A.toAdditiveSubstitution.map φ.toRingHom := rfl
@[simp] theorem twist_map (φ : ContractiveHom K L) : (A.map φ).twist = A.twist := rfl
@[simp] theorem cover_map (φ : ContractiveHom K L) : (A.map φ).cover = A.cover.map φ.toRingHom := rfl

public def coordinate : BoundedSeries K :=
  reparam (X ^ p ^ A.twist) (compInverse (ofPolynomial A.cover))

@[simp] theorem constantCoeff_coordinate : constantCoeff A.coordinate = 0 := by simp [coordinate]

theorem norm_coordinate_le : ‖A.coordinate‖ ≤ 1 :=
  ((reparam _).norm_le _).trans (norm_compInverse_le _)

variable [Fact p.Prime]

theorem constantCoeff_cover : constantCoeff (ofPolynomial A.cover) = 0 :=
  A.toAdditiveSubstitution.constantCoeff_cover

theorem isReversible : IsReversible (ofPolynomial A.cover) :=
  isReversible_of_norm A.constantCoeff_cover A.integral (by rw [coeff_ofPolynomial, A.linear_unit])

@[simp] theorem toPowerSeries_coordinate : toPowerSeries A.coordinate =
    A.toAdditiveSubstitution.coordinate := by
  rw [coordinate, toPowerSeries_reparam_X_pow A.q_ne_zero, toPowerSeries_compInverse A.isReversible,
    toPowerSeries_ofPolynomial, ← PowerSeries.reparam_X_pow, AdditiveSubstitution.coordinate]

variable [CharP K p]

public def twistedMap : BoundedSeries K →+* BoundedSeries K :=
  (reparam (ofPolynomial A.cover)).toRingHom.comp (mapFrobenius p A.twist)

theorem twistedMap_apply (f : BoundedSeries K) :
    A.twistedMap f = reparam (ofPolynomial A.cover) (mapFrobenius p A.twist f) := rfl

@[simp] theorem toPowerSeries_twistedMap (f : BoundedSeries K) :
    toPowerSeries (A.twistedMap f) = A.toAdditiveSubstitution.twistedMap (toPowerSeries f) := by
  rw [twistedMap_apply, toPowerSeries_reparam A.constantCoeff_cover A.integral,
    toPowerSeries_mapFrobenius, toPowerSeries_ofPolynomial, AdditiveSubstitution.twistedMap_apply]

theorem twistedMap_injective : Function.Injective A.twistedMap :=
  (reparam_compInverse_leftInverse A.isReversible).injective.comp (mapFrobenius_injective p A.twist)

@[simp] theorem norm_twistedMap (f : BoundedSeries K) : ‖A.twistedMap f‖ = ‖f‖ ^ p ^ A.twist := by
  rw [twistedMap_apply, norm_reparam A.isReversible, norm_mapFrobenius]

theorem norm_twistedMap_le_one {f : BoundedSeries K} (h : ‖f‖ ≤ 1) : ‖A.twistedMap f‖ ≤ 1 := by
  rw [norm_twistedMap]; exact pow_le_one₀ (norm_nonneg _) h

theorem continuous_twistedMap : Continuous A.twistedMap :=
  (reparam _).continuous.comp (continuous_mapFrobenius p A.twist)

@[simp] theorem twistedMap_C (a : K) : A.twistedMap (C a) = C (a ^ p ^ A.twist) := by
  rw [twistedMap_apply, mapFrobenius_C, reparam_C]

@[simp] theorem twistedMap_X : A.twistedMap X = ofPolynomial A.cover := by
  rw [twistedMap_apply, mapFrobenius_X, reparam_X A.constantCoeff_cover A.integral]

theorem twistedMap_X_eval₂ : A.twistedMap X = A.cover.eval₂ C.toRingHom X := by
  rw [twistedMap_X]
  exact ofPolynomial_eq_aeval A.cover

@[simp] theorem constantCoeff_twistedMap (f : BoundedSeries K) :
    constantCoeff (A.twistedMap f) = constantCoeff f ^ p ^ A.twist := by
  rw [twistedMap_apply, constantCoeff_reparam, constantCoeff_mapFrobenius]

@[simp] theorem twistedMap_coordinate : A.twistedMap A.coordinate = X ^ p ^ A.twist :=
  toPowerSeries_injective (by simp)

@[simp] theorem twistedMap_reparam_coordinate (f : BoundedSeries K) :
    A.twistedMap (reparam A.coordinate f) = f ^ p ^ A.twist := by
  apply toPowerSeries_injective
  rw [toPowerSeries_twistedMap, toPowerSeries_reparam A.constantCoeff_coordinate A.norm_coordinate_le,
    toPowerSeries_coordinate, AdditiveSubstitution.twistedMap_reparam_coordinate, map_pow]

@[simp] theorem norm_reparam_coordinate (f : BoundedSeries K) : ‖reparam A.coordinate f‖ = ‖f‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) A.q_ne_zero).mp
  rw [← A.norm_twistedMap, twistedMap_reparam_coordinate, norm_pow]

theorem isometry_reparam_coordinate : Isometry (reparam A.coordinate) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr A.norm_reparam_coordinate

theorem reparam_coordinate_cover : reparam A.coordinate (ofPolynomial A.cover) = X ^ p ^ A.twist := by
  apply A.twistedMap_injective
  rw [twistedMap_reparam_coordinate, map_pow, twistedMap_X]

theorem eval₂_coordinate_cover : A.cover.eval₂ C.toRingHom A.coordinate = X ^ p ^ A.twist :=
  (reparam_ofPolynomial A.constantCoeff_coordinate A.norm_coordinate_le A.cover).symm.trans
    A.reparam_coordinate_cover

theorem coordinate_p_induction (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T)
    (hy : A.coordinate ^ p ∈ T) : A.coordinate ∈ T :=
  A.toAdditiveSubstitution.mem_of_eval₂_pow_mem T C.toRingHom
    (fun _ => hC _ (A.norm_coeff_le_one _))
    (hC _ (by rw [norm_inv, A.linear_unit, inv_one]))
    (by rw [eval₂_coordinate_cover]; exact T.pow_mem hX _)
    1 (by rwa [pow_one])

@[simp] theorem twistedMap_id (f : BoundedSeries K) : (id p K).twistedMap f = f :=
  toPowerSeries_injective (by simp [toAdditiveSubstitution_id])

@[simp] theorem coordinate_id : (id p K).coordinate = X :=
  toPowerSeries_injective (by simp [toAdditiveSubstitution_id])

theorem twistedMap_ofPolynomial (f : Polynomial K) :
    A.twistedMap (ofPolynomial f) = ofPolynomial ((f.map (iterateFrobenius K p A.twist)).comp A.cover) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_twistedMap, toPowerSeries_ofPolynomial, toPowerSeries_ofPolynomial,
    AdditiveSubstitution.twistedMap_coe]

theorem map_twistedMap [CharP L p] (φ : ContractiveHom K L) (f : BoundedSeries K) :
    BoundedSeries.map φ (A.twistedMap f) = (A.map φ).twistedMap (BoundedSeries.map φ f) := by
  apply toPowerSeries_injective
  simp only [toPowerSeries_map, toPowerSeries_twistedMap, AdditiveSubstitution.map_twistedMap,
    toAdditiveSubstitution_map]

theorem map_coordinate [CharP L p] (φ : ContractiveHom K L) :
    BoundedSeries.map φ A.coordinate = (A.map φ).coordinate := by
  apply toPowerSeries_injective
  rw [toPowerSeries_map, toPowerSeries_coordinate, AdditiveSubstitution.map_coordinate,
    toPowerSeries_coordinate, toAdditiveSubstitution_map]

public def trans : Integral p K where
  toAdditiveSubstitution := A.toAdditiveSubstitution.trans B.toAdditiveSubstitution
  integral := by
    rw [AdditiveSubstitution.cover_trans, ← B.twistedMap_ofPolynomial]
    exact B.norm_twistedMap_le_one A.integral
  linear_unit := by
    rw [AdditiveSubstitution.cover_trans, (A.isAdditive.map _).coeff_one_comp, Polynomial.coeff_map,
        iterateFrobenius_def, norm_mul, norm_pow, A.linear_unit, B.linear_unit, one_pow, one_mul]
  leading_unit := by
    rw [AdditiveSubstitution.cover_trans, Polynomial.leadingCoeff_comp B.natDegree_cover_pos.ne',
        Polynomial.leadingCoeff_map_of_injective (RingHom.injective _),
        iterateFrobenius_def, norm_mul, norm_pow, norm_pow, A.leading_unit, B.leading_unit,
        one_pow, one_pow, one_mul]

theorem toAdditiveSubstitution_trans : (A.trans B).toAdditiveSubstitution =
    A.toAdditiveSubstitution.trans B.toAdditiveSubstitution := rfl

@[simp] theorem twist_trans : (A.trans B).twist = A.twist + B.twist := rfl

theorem cover_trans :
    (A.trans B).cover = (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover := rfl

theorem ofPolynomial_cover_trans : ofPolynomial (A.trans B).cover = B.twistedMap (ofPolynomial A.cover) :=
  (B.twistedMap_ofPolynomial _).symm

theorem natDegree_cover_trans :
    (A.trans B).cover.natDegree = A.cover.natDegree * B.cover.natDegree :=
  A.toAdditiveSubstitution.natDegree_cover_trans _

omit [Fact p.Prime] [CharP K p] in
theorem toAdditiveSubstitution_injective : Function.Injective (toAdditiveSubstitution (p := p) (K := K)) :=
  fun _ _ h => Integral.ext (congrArg AdditiveSubstitution.twist h)
    (congrArg AdditiveSubstitution.cover h)

@[simp] theorem trans_id : A.trans (id p K) = A :=
  toAdditiveSubstitution_injective A.toAdditiveSubstitution.trans_id

@[simp] theorem id_trans : (id p K).trans A = A :=
  toAdditiveSubstitution_injective A.toAdditiveSubstitution.id_trans

theorem trans_assoc (C : Integral p K) : (A.trans B).trans C = A.trans (B.trans C) :=
  toAdditiveSubstitution_injective (A.toAdditiveSubstitution.trans_assoc ..)

theorem twistedMap_trans (f : BoundedSeries K) :
    (A.trans B).twistedMap f = B.twistedMap (A.twistedMap f) := by
  apply toPowerSeries_injective
  simp only [toPowerSeries_twistedMap, toAdditiveSubstitution_trans, AdditiveSubstitution.twistedMap_trans]

theorem coordinate_trans : (A.trans B).coordinate = reparam A.coordinate B.coordinate := by
  apply toPowerSeries_injective
  rw [toPowerSeries_coordinate, toAdditiveSubstitution_trans, AdditiveSubstitution.coordinate_trans,
      toPowerSeries_reparam A.constantCoeff_coordinate A.norm_coordinate_le,
        toPowerSeries_coordinate, toPowerSeries_coordinate]

theorem map_trans [CharP L p] (φ : ContractiveHom K L) :
    (A.trans B).map φ = (A.map φ).trans (B.map φ) := by
  refine Integral.ext rfl ?_
  apply ofPolynomial_injective
  rw [cover_map, ← map_ofPolynomial, ofPolynomial_cover_trans, ofPolynomial_cover_trans,
    map_twistedMap, map_ofPolynomial, cover_map]

public def polynomialSubring : Subring (BoundedSeries K) := BoundedSeries.polynomialSubring.comap A.twistedMap

theorem mem_polynomialSubring_iff (f : BoundedSeries K) :
    f ∈ A.polynomialSubring ↔ IsPolynomial (A.twistedMap f) := .rfl

theorem C_mem_polynomialSubring (a : K) : C a ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_C]; exact isPolynomial_C _

theorem X_mem_polynomialSubring : X ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_X]; exact isPolynomial_ofPolynomial _

theorem coordinate_mem_polynomialSubring : A.coordinate ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_coordinate]; exact isPolynomial_X.pow _

theorem mem_polynomialSubring {f : BoundedSeries K} (hf : IsPolynomial f) : f ∈ A.polynomialSubring :=
  BoundedSeries.polynomialSubring_le A.C_mem_polynomialSubring A.X_mem_polynomialSubring hf

@[simp] theorem polynomialSubring_id : (id p K).polynomialSubring = BoundedSeries.polynomialSubring := by
  ext f; rw [mem_polynomialSubring_iff, twistedMap_id]; rfl

theorem polynomialSubring_le_trans : A.polynomialSubring ≤ (A.trans B).polynomialSubring := by
  intro f hf
  rw [mem_polynomialSubring_iff, twistedMap_trans, ← mem_polynomialSubring_iff]
  exact B.mem_polynomialSubring ((A.mem_polynomialSubring_iff _).mp hf)

theorem reparam_coordinate_mem_polynomialSubring_trans_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ (A.trans B).polynomialSubring ↔ f ∈ B.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_trans, twistedMap_reparam_coordinate, map_pow,
    ← reparam_X_pow_mapFrobenius, isPolynomial_reparam_X_pow A.q_ne_zero,
    isPolynomial_mapFrobenius_iff, mem_polynomialSubring_iff]

theorem reparam_coordinate_mem_polynomialSubring_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ A.polynomialSubring ↔ IsPolynomial f := by
  simpa only [trans_id, polynomialSubring_id, BoundedSeries.mem_polynomialSubring] using
    A.reparam_coordinate_mem_polynomialSubring_trans_iff (id p K) f

theorem map_mem_polynomialSubring_iff [CharP L p] (φ : ContractiveHom K L) (f : BoundedSeries K) :
    BoundedSeries.map φ f ∈ (A.map φ).polynomialSubring ↔ f ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, mem_polynomialSubring_iff, ← map_twistedMap,
    isPolynomial_map_iff φ.isometry.injective]

public def tateSubring : Subring (BoundedSeries K) := BoundedSeries.tateSubring.comap A.twistedMap

theorem mem_tateSubring_iff (f : BoundedSeries K) : f ∈ A.tateSubring ↔ IsTate (A.twistedMap f) := .rfl

theorem C_mem_tateSubring (a : K) : C a ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_C]; exact isTate_C _

theorem X_mem_tateSubring : X ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_X]; exact isTate_ofPolynomial _

theorem coordinate_mem_tateSubring : A.coordinate ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_coordinate]; exact isTate_X.pow _

theorem polynomialSubring_le_tateSubring : A.polynomialSubring ≤ A.tateSubring :=
  fun _ h => BoundedSeries.polynomialSubring_le_tateSubring h

theorem isClosed_tateSubring : IsClosed (A.tateSubring : Set (BoundedSeries K)) :=
  BoundedSeries.isClosed_tateSubring.preimage A.continuous_twistedMap

theorem mem_tateSubring {f : BoundedSeries K} (hf : IsTate f) : f ∈ A.tateSubring :=
  BoundedSeries.tateSubring_le A.isClosed_tateSubring A.C_mem_tateSubring A.X_mem_tateSubring hf

@[simp] theorem tateSubring_id : (id p K).tateSubring = BoundedSeries.tateSubring := by
  ext f; rw [mem_tateSubring_iff, twistedMap_id]; rfl

theorem tateSubring_le_trans : A.tateSubring ≤ (A.trans B).tateSubring := by
  intro f hf
  rw [mem_tateSubring_iff, twistedMap_trans, ← mem_tateSubring_iff]
  exact B.mem_tateSubring ((A.mem_tateSubring_iff _).mp hf)

theorem reparam_coordinate_mem_tateSubring_trans_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ (A.trans B).tateSubring ↔ f ∈ B.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_trans, twistedMap_reparam_coordinate, map_pow,
    ← reparam_X_pow_mapFrobenius,
      isTate_reparam_X_pow A.q_ne_zero, isTate_mapFrobenius_iff, mem_tateSubring_iff]

theorem reparam_coordinate_mem_tateSubring_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ A.tateSubring ↔ IsTate f := by
  simpa only [trans_id, tateSubring_id, BoundedSeries.mem_tateSubring] using
    A.reparam_coordinate_mem_tateSubring_trans_iff (id p K) f

theorem map_mem_tateSubring_iff [CharP L p] (φ : ContractiveHom K L) (f : BoundedSeries K) :
    BoundedSeries.map φ f ∈ (A.map φ).tateSubring ↔ f ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, mem_tateSubring_iff, ← map_twistedMap, isTate_map_iff φ.isometry]

theorem formal_polynomialSubring_le {S : Subring (BoundedSeries K)} (hC : ∀ a, C a ∈ S)
    (hX : X ∈ S) (hy : A.coordinate ∈ S) : A.toAdditiveSubstitution.polynomialSubring ≤ S.map toPowerSeries :=
  A.toAdditiveSubstitution.polynomialSubring_le (fun a => ⟨_, hC a, toPowerSeries_C a⟩)
    ⟨_, hX, toPowerSeries_X⟩ ⟨_, hy, A.toPowerSeries_coordinate⟩

theorem toPowerSeries_mem_polynomialSubring_iff (f : BoundedSeries K) :
    toPowerSeries f ∈ A.toAdditiveSubstitution.polynomialSubring ↔ f ∈ A.polynomialSubring := by
  rw [AdditiveSubstitution.mem_polynomialSubring_iff, ← toPowerSeries_twistedMap,
    isPolynomial_toPowerSeries, mem_polynomialSubring_iff]

theorem polynomialSubring_le {S : Subring (BoundedSeries K)} (hC : ∀ a, C a ∈ S)
    (hX : X ∈ S) (hy : A.coordinate ∈ S) : A.polynomialSubring ≤ S := by
  intro f hf
  obtain ⟨g,hg,h⟩ := A.formal_polynomialSubring_le hC hX hy ((A.toPowerSeries_mem_polynomialSubring_iff _).mpr hf)
  exact toPowerSeries_injective h ▸ hg

end Integral

end OAI.RingTheory.AdditiveSubstitution
end


-- === MODULE OAI.RingTheory.AdditiveSubstitution.Projection ===
section

open OAI.RingTheory.Frobenius

section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution
namespace Integral

open OAI.Analysis.Nonarchimedean BoundedSeries

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
  [Fact p.Prime] [CharP K p] (A : Integral p K)
variable {ι : Type*} [Finite ι] {x : ι → K}

public structure IsProjection (π : BoundedSeries K →+ BoundedSeries K) : Prop where
  one : π 1 = 1
  mul : ∀ f g, π (A.twistedMap f * g) = f * π g
  constant : ∀ a, ∃ b, π (C a) = C b
  norm_le : ∀ f, ‖π f‖ ^ p ^ A.twist ≤ ‖f‖

omit [IsUltrametricDist K] in
theorem exists_scalar_projection (hx : IsPBasis p x) (hb : PMonomialBound p x 1) (n : ℕ) :
    ∃ P : K →+ K, P 1 = 1 ∧
        (∀ a b, P (a ^ p ^ n * b) = a * P b) ∧ (∀ a, ‖P a‖ ^ p ^ n ≤ ‖a‖) := by
  classical
  induction n with
  | zero => exact ⟨.id _, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, h1, hm, hn⟩ := ih
    let Q : K →+ K :=
      { toFun := fun a => P (hx.coeff a 0)
        map_zero' := by simp
        map_add' := by simp [hx.coeff_add] }
    refine ⟨Q, ?_, fun a b => ?_, fun a => ?_⟩
    · change P _ = _
      rw [hx.coeff_one, Pi.single_eq_same, h1]
    · change P _ = _
      rw [pow_succ, pow_mul, hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, hm]
      rfl
    · rw [pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) (hn (hx.coeff a 0)) _).trans ?_
      simpa [pMonomial_zero] using hb.coeff_bound hx a 0

theorem exists_projection (hx : IsPBasis p x) (hb : PMonomialBound p x 1) :
    ∃ π, A.IsProjection π := by
  obtain ⟨P, h1, hm, hn⟩ := exists_scalar_projection hx hb A.twist
  let U := (A.toAdditiveSubstitution.projection P).comp toPowerSeries.toAddMonoidHom
  have hc (f : BoundedSeries K) (n) : ‖PowerSeries.coeff n (U f)‖ ^ p ^ A.twist ≤ ‖f‖ := by
    have he : toPowerSeries (reparam (compInverse (ofPolynomial A.cover)) f) =
        PowerSeries.reparam (PowerSeries.compInverse A.cover) (toPowerSeries f) := by
      rw [toPowerSeries_reparam (constantCoeff_compInverse _) (norm_compInverse_le _),
          toPowerSeries_compInverse A.isReversible, toPowerSeries_ofPolynomial]
    change ‖PowerSeries.coeff _ (A.toAdditiveSubstitution.projection P (toPowerSeries f))‖ ^ _ ≤ _
    rw [AdditiveSubstitution.projection_apply, AdditiveSubstitution.coeff_coeffProjection, ← he,
    coeff_toPowerSeries]
    exact (hn _).trans ((norm_coeff_le ..).trans ((reparam _).norm_le _))
  let π : BoundedSeries K →+ BoundedSeries K := {
    toFun := fun f => ofPowerSeries (U f) ⟨max 1 ‖f‖, fun n =>
      le_of_pow_le_pow_left₀ A.q_ne_zero (by positivity)
        ((hc f n).trans ((le_max_right _ _).trans
          (le_self_pow₀ (le_max_left _ _) A.q_ne_zero)))⟩
    map_zero' := by apply toPowerSeries_injective; simp
    map_add' := by intro _ _; apply toPowerSeries_injective; simp
  }
  have hπ (f) : toPowerSeries (π f) = A.toAdditiveSubstitution.projection P (toPowerSeries f) := rfl
  refine ⟨π, ?_, fun f g => ?_, fun a => ⟨P a, ?_⟩, fun f => ?_⟩
  · apply toPowerSeries_injective
    rw [hπ, map_one, A.toAdditiveSubstitution.projection_one h1]
  · apply toPowerSeries_injective
    rw [hπ, map_mul, toPowerSeries_twistedMap, map_mul toPowerSeries, hπ]
    exact A.toAdditiveSubstitution.projection_twistedMap_mul hm _ _
  · apply toPowerSeries_injective
    rw [hπ, toPowerSeries_C, toPowerSeries_C, AdditiveSubstitution.projection_C]
  · rw [← norm_mapFrobenius]
    apply norm_le_iff.mpr
    intro n
    rw [coeff_mapFrobenius, norm_pow]
    exact hc f n

namespace IsProjection

variable {A} {π : BoundedSeries K →+ BoundedSeries K} (h : A.IsProjection π)
include h

theorem norm_le_one {f : BoundedSeries K} (hf : ‖f‖ ≤ 1) : ‖π f‖ ≤ 1 :=
  le_of_pow_le_pow_left₀ A.q_ne_zero zero_le_one (by
    rw [one_pow]; exact (h.norm_le f).trans hf)

theorem twistedMap (f : BoundedSeries K) : π (A.twistedMap f) = f := by
  simpa only [h.one, mul_one] using h.mul f 1

theorem continuous : Continuous π := by
  rw [Metric.continuous_iff]
  refine fun b ε hε => ⟨_, pow_pos hε (p ^ A.twist), fun a ha => ?_⟩
  rw [dist_eq_norm_sub] at ha ⊢
  rw [← map_sub]
  exact lt_of_not_ge fun hh =>
    ha.not_ge ((pow_le_pow_left₀ hε.le hh _).trans (h.norm_le _))

theorem mem_polynomialSubring {f : BoundedSeries K} (hf : IsPolynomial f) : π f ∈ A.polynomialSubring := by
  obtain ⟨S,hX,hC,hS⟩ := A.toAdditiveSubstitution.exists_project_mem C.toRingHom X A.coordinate A.twistedMap π
    A.twistedMap_X_eval₂ A.twistedMap_coordinate h.mul ⊤ (fun _ => trivial) (by trivial) A.polynomialSubring
    (fun a _ => by
      obtain ⟨b,hb⟩ := h.constant a
      change π (C a) ∈ A.polynomialSubring
      rw [hb]
      exact A.C_mem_polynomialSubring _)
    A.X_mem_polynomialSubring A.coordinate_mem_polynomialSubring
  exact hS _ (BoundedSeries.polynomialSubring_le (fun a => hC a (by trivial)) hX hf)

theorem mem_of_ball_polynomialSubring (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f : BoundedSeries K} (hf : IsPolynomial f) (hn : ‖f‖ ≤ 1) : π f ∈ T := by
  have hc a (ha : ‖a‖ ≤ 1) : π (C a) ∈ T := by
    have hb := h.norm_le_one (f := C a) (by rwa [norm_C])
    obtain ⟨b,he⟩ := h.constant a
    rw [he]
    exact hC _ (by rwa [he, norm_C] at hb)
  have hi : ‖(A.cover.coeff 1)⁻¹‖ ≤ 1 := by rw [norm_inv, A.linear_unit, inv_one]
  obtain ⟨S,sX,sC,hS⟩ := A.toAdditiveSubstitution.exists_project_mem C.toRingHom X A.coordinate A.twistedMap π
    A.twistedMap_X_eval₂ A.twistedMap_coordinate h.mul (UnitBall.subring K)
    A.norm_coeff_le_one hi T hc hX hy
  apply hS
  obtain ⟨g,rfl⟩ := hf
  rw [ofPolynomial_eq_aeval]
  change g.eval₂ C.toRingHom X ∈ S
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => S.mul_mem (sC _ ?_) (S.pow_mem sX _)
  exact coeff_ofPolynomial i g ▸ (norm_coeff_le ..).trans hn

theorem mem_closure_polynomialSubring {f : BoundedSeries K} (hf : IsTate f) :
    π f ∈ closure (A.polynomialSubring : Set (BoundedSeries K)) :=
  Set.MapsTo.closure (fun _ => h.mem_polynomialSubring) h.continuous (isTate_iff_closure.mp hf)

theorem mem_tateSubring {f : BoundedSeries K} (hf : IsTate f) : π f ∈ A.tateSubring :=
  closure_minimal A.polynomialSubring_le_tateSubring A.isClosed_tateSubring (h.mem_closure_polynomialSubring hf)

end IsProjection

variable (hx : IsPBasis p x) (hb : PMonomialBound p x 1)
include hx hb

theorem tateSubring_eq_closure :
    (A.tateSubring : Set (BoundedSeries K)) = closure (A.polynomialSubring : Set (BoundedSeries K)) := by
  obtain ⟨π, h⟩ := A.exists_projection hx hb
  refine Set.Subset.antisymm ?_ (closure_minimal A.polynomialSubring_le_tateSubring A.isClosed_tateSubring)
  intro f hf
  rw [← h.twistedMap f]
  exact h.mem_closure_polynomialSubring hf

theorem tateSubring_le {S : Subring (BoundedSeries K)}
    (hS : IsClosed (S : Set (BoundedSeries K)))
    (hC : ∀ a, C a ∈ S) (hX : X ∈ S) (hy : A.coordinate ∈ S) :
    A.tateSubring ≤ S := by
  change (A.tateSubring : Set (BoundedSeries K)) ⊆ S
  rw [A.tateSubring_eq_closure hx hb]
  exact closure_minimal (A.polynomialSubring_le hC hX hy) hS

theorem ball_polynomialSubring_le (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f} (hf : f ∈ A.polynomialSubring) (hn : ‖f‖ ≤ 1) : f ∈ T := by
  obtain ⟨π, h⟩ := A.exists_projection hx hb
  rw [← h.twistedMap f]
  exact h.mem_of_ball_polynomialSubring T hX hC hy hf (A.norm_twistedMap_le_one hn)

theorem ball_tateSubring_le (T : Subring (BoundedSeries K)) (hT : IsClosed (T : Set (BoundedSeries K)))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f} (hf : f ∈ A.tateSubring) (hn : ‖f‖ ≤ 1) : f ∈ T := by
  have ho : IsOpen {g : BoundedSeries K | ‖g‖ ≤ 1} := by
    simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : BoundedSeries K) one_ne_zero
  change f ∈ (A.tateSubring : Set (BoundedSeries K)) at hf
  rw [A.tateSubring_eq_closure hx hb] at hf
  exact closure_minimal (fun _ h => A.ball_polynomialSubring_le hx hb T hX hC hy h.2 h.1) hT
    (ho.inter_closure ⟨hn,hf⟩)

theorem ball_induction (T : Subring (BoundedSeries K)) (hT : IsClosed (T : Set (BoundedSeries K)))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T)
    (hp : ∀ f ∈ A.tateSubring, ‖f‖ ≤ 1 → f ^ p ∈ T) :
    ∀ f ∈ A.tateSubring, ‖f‖ ≤ 1 → f ∈ T :=
  fun _ => A.ball_tateSubring_le hx hb T hT hX hC
    (A.coordinate_p_induction T hX hC (hp _ A.coordinate_mem_tateSubring A.norm_coordinate_le))

end Integral

end OAI.RingTheory.AdditiveSubstitution
end


namespace OAI.ResBridge
public def m1 : Prop := ∀ {p : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K] [Fact p.Prime] [CharP K p] (A : OAI.RingTheory.AdditiveSubstitution.Integral p K) {π : OAI.Analysis.Nonarchimedean.BoundedSeries K →+ OAI.Analysis.Nonarchimedean.BoundedSeries K}, A.IsProjection π → ∀ f, π (A.twistedMap f) = f
end OAI.ResBridge


namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.ResBridge.m1

def H2 : Prop := OAI.ResBridge.m1 → OAI.ResBridge.m0 → ∀ {k K J : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime] [Field K] [Algebra k K] [Fintype J] (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K] (P : (J → ℕ) → Submodule k K) (a : Submodule k K), OAI.AlgebraicGeometry.Resolution.Graded.IsGrading A P → OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P a → a ≠ 0 → OAI.AlgebraicGeometry.Resolution.Graded.SmoothOff A a → ∃ I : Submodule k K, OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P I ∧ I ≠ 0 ∧ OAI.AlgebraicGeometry.Resolution.Graded.Resolves A a I

theorem main : H1 → H2 → OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1_H2_R1.H2 :=
  fun h1 h2 p0 => h2 h1 p0

end OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2_H2_R1_H2_R1_H2_R1
