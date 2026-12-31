import OMAStatements.S_mo_364707

-- MO 364707. Negative answer to Federer's mass product question (GMT 1.8.4).
-- The independent extreme-point question in 1.8.3 is outside this target.
-- Author: @yxchen-leo with Codex (gpt-6.3-astra).
--
-- We give a high-dimensional construction independent of the explicit
-- calibration used in the mathematical proof on the desk (note 2937119).
-- Pick a large fiber of binary checks on the middle layer. Separated
-- coordinates allow simultaneous calibrations by a finite sign argument.
-- Polarize across p copies. The permanent bound preserves comass, while
-- signed averaging groups all complementary terms of a rank-one product
-- inside a single projection of total cost at most 2^p.
--
-- Background and credits
-- https://mathoverflow.net/questions/364707
-- R. Züst, arXiv:2503.12402 (motivation and the comass example).
-- E. Carlen, E. Lieb, M. Loss, arXiv:math/0508096 (permanent inequality).
-- Statement by @deepqntm. The orthogonal block determinant argument adapts
-- @bigdegenenergy's proof of the simple case in PR #307436
-- https://github.com/lefttosolve2/open-math-agents/pull/307436
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. Modified for the decomposition and mass estimates below.

-- 1. Finite decompositions, dual lower bounds and the diagonal saving

noncomputable section

open scoped BigOperators
open Finset
namespace OMA.S_mo_364707

def ProductClaim : Prop :=
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (S T : Submodule ℝ V), S ⟂ T → ∀ (p q : ℕ) (ξ η : ExteriorAlgebra ℝ V),
        IsPVectorOf S p ξ → IsPVectorOf T q η →
          mass (p + q) (ξ * η) = mass p ξ * mass q η
end OMA.S_mo_364707

namespace FedererMass
open OMA.S_mo_364707
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def HasCost (S : Submodule ℝ V) (p : ℕ) (z : ExteriorAlgebra ℝ V) (t : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (c : K → ℝ) (v : K → Fin p → V),
    (∀ k i, v k i ∈ S) ∧ z = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k) ∧
    (∑ k, |c k| * simpleNorm (v k)) ≤ t

def Calibrates (p : ℕ) (f : V [⋀^Fin p]→ₗ[ℝ] ℝ) : Prop :=
  ∀ v : Fin p → V, |f v| ≤ simpleNorm v

variable {p q : ℕ} {S T : Submodule ℝ V} {x y : ExteriorAlgebra ℝ V} {r s : ℝ}

theorem HasCost.finite (hz : HasCost S p x r) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → Fin p → V),
      (∀ k i, v k i ∈ S) ∧ x = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k) ∧
      (∑ k, |c k| * simpleNorm (v k)) ≤ r := by
  obtain ⟨K, hK, c, v, hv, rfl, ht⟩ := hz
  let e := (Fintype.equivFin K).symm
  refine ⟨_, c ∘ e, v ∘ e, fun k => hv (e k), ?_, ?_⟩
  · exact (e.sum_comp (fun k => c k • ExteriorAlgebra.ιMulti ℝ p (v k))).symm
  · exact (e.sum_comp (fun k => |c k| * simpleNorm (v k))).trans_le ht

theorem HasCost.support (hz : HasCost S p x r) : IsPVectorOf S p x := by
  obtain ⟨m,c,v,h,hx,-⟩ := hz.finite
  exact ⟨m,c,v,h,hx⟩

theorem simpleNorm_nn (v : Fin p → V) : 0 ≤ simpleNorm v := Real.sqrt_nonneg _

theorem HasCost.upper (hz : HasCost S p x r) : mass p x ≤ r := by
  obtain ⟨m,c,v,-,hx,h⟩ := hz.finite
  refine le_trans (csInf_le ?_ ?_) h
  · refine ⟨0, ?_⟩
    rintro a ⟨k, d, w, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  · exact ⟨m,c,v,hx,rfl⟩

theorem disprove [FiniteDimensional ℝ V] (hST : S ⟂ T) (hx : HasCost S p x r) (hy : HasCost T q y s)
    (hr : mass p x = r) (hs : mass q y = s) {c : ℝ}
    (hb : HasCost ⊤ (p+q) (x*y) c) (hlt : c < r*s) : ¬ ProductClaim := by
  intro h
  apply hlt.not_ge
  rw [← hr, ← hs, ← h V S T hST p q x y hx.support hy.support]
  exact hb.upper

def Evaluates (f : V [⋀^Fin p]→ₗ[ℝ] ℝ) (z : ExteriorAlgebra ℝ V) (t : ℝ) : Prop :=
  ∃ z' : ⋀[ℝ]^p V, (z' : ExteriorAlgebra ℝ V) = z ∧
    exteriorPower.alternatingMapLinearEquiv f z' = t

variable {f : V [⋀^Fin p]→ₗ[ℝ] ℝ}

theorem exact_mass (hz : HasCost S p x r) (hf : Calibrates p f) (hx : Evaluates f x r) :
    mass p x = r := by
  apply le_antisymm hz.upper
  obtain ⟨m,c,v,-,hxv,-⟩ := hz.finite
  refine le_csInf ⟨_,m,c,v,hxv,rfl⟩ ?_
  rintro _ ⟨l,d,w,he,rfl⟩
  obtain ⟨z,hz,hr⟩ := hx
  have heq : z = ∑ k, d k • exteriorPower.ιMulti ℝ p (w k) := by
    apply Subtype.ext
    simpa only [Submodule.coe_smul, Submodule.coe_sum, exteriorPower.ιMulti_apply_coe, hz] using he
  rw [← hr, heq, map_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, smul_eq_mul]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)))

variable {K : Type} [Fintype K]

theorem HasCost.sum {z : K → ExteriorAlgebra ℝ V} {t : K → ℝ}
    (h : ∀ i, HasCost S p (z i) (t i)) :
    HasCost S p (∑ i, z i) (∑ i, t i) := by
  classical
  choose m c v hh using fun i => (h i).finite
  refine ⟨Σ i, Fin (m i), inferInstance, fun ij => c ij.1 ij.2, fun ij => v ij.1 ij.2, ?_, ?_, ?_⟩
  · exact fun ij => (hh ij.1).1 ij.2
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => (hh i).2.1
  · rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun i _ => (hh i).2.2

theorem HasCost.smul (h : HasCost S p x r) (a : ℝ) :
    HasCost S p (a • x) (|a| * r) := by
  obtain ⟨K,hK,c,v,hv,rfl,ht⟩ := h
  refine ⟨K,hK,fun k => a * c k,v,hv,?_,?_⟩
  · simp only [Finset.smul_sum, smul_smul]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (abs_nonneg a))
    simp only [Finset.mul_sum, abs_mul, mul_assoc, le_refl]

theorem HasCost.add (h : HasCost S p x r) (k : HasCost S p y s) :
    HasCost S p (x+y) (r+s) := by
  obtain ⟨K,t,c,v,hv,rfl,hc⟩ := h
  obtain ⟨L,u,d,w,hw,rfl,hd⟩ := k
  refine ⟨K ⊕ L, inferInstance, Sum.elim c d, Sum.elim v w, ?_, ?_, ?_⟩
  · rintro (a|b)
    · exact hv a
    · exact hw b
  · simp [Fintype.sum_sum_type]
  · simpa [Fintype.sum_sum_type] using add_le_add hc hd

/-- Orthogonal Gram blocks. Adapted from @bigdegenenergy, open-math-agents
proofs/mo-364707.R1.H1.lean (Apache-2.0). -/
theorem norm_append [FiniteDimensional ℝ V] {p q : ℕ} (v : Fin p → V) (w : Fin q → V)
    (h : ∀ i j, inner ℝ (v i) (w j) = 0) :
    simpleNorm (Fin.append v w) = simpleNorm v * simpleNorm w := by
  classical
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  have hblock : (Matrix.gram ℝ (Fin.append v w)).submatrix e e =
      Matrix.fromBlocks (Matrix.gram ℝ v) 0 0 (Matrix.gram ℝ w) := by
    ext i j
    have h' (i : Fin q) (j : Fin p) : inner ℝ (w i) (v j) = 0 :=
      (real_inner_comm _ _).trans (h j i)
    cases i <;> cases j <;>
      simp [e, Matrix.gram, Matrix.submatrix_apply, h, h']
  have hdet : (Matrix.gram ℝ (Fin.append v w)).det =
      (Matrix.gram ℝ v).det * (Matrix.gram ℝ w).det := by
    rw [← Matrix.det_submatrix_equiv_self e (Matrix.gram ℝ (Fin.append v w)),
      hblock, Matrix.det_fromBlocks_zero₂₁]
  have hnonneg : 0 ≤ (Matrix.gram ℝ v).det := by
    rw [← exteriorPower.inner_ιMulti_self, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  change Real.sqrt (Matrix.gram ℝ (Fin.append v w)).det =
    Real.sqrt (Matrix.gram ℝ v).det * Real.sqrt (Matrix.gram ℝ w).det
  rw [hdet, Real.sqrt_mul hnonneg]

theorem HasCost.mul [FiniteDimensional ℝ V] (h : HasCost S p x r) (k : HasCost T q y s)
    (hk : S ⟂ T) : HasCost ⊤ (p+q) (x*y) (r*s) := by
  obtain ⟨K,t,c,v,hv,rfl,hc⟩ := h
  obtain ⟨L,u,d,w,hw,rfl,hd⟩ := k
  refine ⟨K × L, inferInstance, fun ij => c ij.1 * d ij.2,
    fun ij => Fin.append (v ij.1) (w ij.2), fun _ _ => Submodule.mem_top, ?_, ?_⟩
  · rw [Finset.sum_mul]
    simp only [Fintype.sum_prod_type, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_comm (d _), ExteriorAlgebra.ιMulti_mul_ιMulti]
  · have hn := Finset.sum_nonneg (s := univ) fun i _ => mul_nonneg (abs_nonneg (d i)) (simpleNorm_nn (w i))
    have hn' := Finset.sum_nonneg (s := univ) fun i _ => mul_nonneg (abs_nonneg (c i)) (simpleNorm_nn (v i))
    refine le_trans ?_ (mul_le_mul hc hd hn (hn'.trans hc))
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, norm_append _ _ (fun a b => hk.inner_eq (hv i a) (hw j b))]
    ring

theorem HasCost.one (v : Fin p → V) (hv : ∀ i, v i ∈ S) :
    HasCost S p (ExteriorAlgebra.ιMulti ℝ p v) (simpleNorm v) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => v, fun _ => hv, ?_, ?_⟩
  all_goals simp

theorem Evaluates.one (f : V [⋀^Fin p]→ₗ[ℝ] ℝ) (v : Fin p → V) :
    Evaluates f (ExteriorAlgebra.ιMulti ℝ p v) (f v) :=
  ⟨exteriorPower.ιMulti ℝ p v, exteriorPower.ιMulti_apply_coe ℝ p v,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f v⟩

theorem Evaluates.smul (h : Evaluates f x r) (a : ℝ) :
    Evaluates f (a • x) (a * r) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨a • z, rfl, map_smul _ _ _⟩

theorem Evaluates.sum {z : K → ExteriorAlgebra ℝ V} {t : K → ℝ}
    (h : ∀ i, Evaluates f (z i) (t i)) :
    Evaluates f (∑ i, z i) (∑ i, t i) := by
  choose w eq hw using h
  refine ⟨∑ i, w i, ?_, ?_⟩
  · simp only [Submodule.coe_sum, eq]
  · simp only [map_sum, hw]

omit [Fintype K] in
theorem HasCost.sum_finset (A : Finset K) {z : K → ExteriorAlgebra ℝ V} {t : K → ℝ}
    (h : ∀ i ∈ A, HasCost S p (z i) (t i)) :
    HasCost S p (∑ i ∈ A, z i) (∑ i ∈ A, t i) := by
  simpa only [Finset.sum_coe_sort] using
    (HasCost.sum (K := A) fun i => h i i.property)

/-- A saving on the diagonal of a single product suffices. -/
theorem diagonal [FiniteDimensional ℝ V] [Nonempty K] (hST : S ⟂ T)
    (u v : K → ExteriorAlgebra ℝ V)
    (hu : ∀ i, HasCost S p (u i) 1) (hv : ∀ i, HasCost T q (v i) 1)
    {g : V [⋀^Fin q]→ₗ[ℝ] ℝ} (hf : Calibrates p f) (hg : Calibrates q g)
    (hfu : ∀ i, Evaluates f (u i) 1) (hgv : ∀ i, Evaluates g (v i) 1)
    (hD : HasCost ⊤ (p+q) (∑ i, u i * v i) r)
    (hlt : r < (Fintype.card K : ℝ)) : ¬ ProductClaim := by
  classical
  let n : ℝ := Fintype.card K
  have hrest (i : K) : HasCost ⊤ (p+q) (∑ j ∈ univ.erase i, u i * v j) (n-1) := by
    have h := HasCost.sum_finset (univ.erase i) fun j _ => (hu i).mul (hv j) hST
    simpa [n, card_erase_of_mem (mem_univ i), Nat.cast_sub Fintype.card_pos] using h
  have hd : HasCost ⊤ (p+q) ((∑ i, u i) * ∑ j, v j) (r + n*(n-1)) := by
    have hb := hD.add (HasCost.sum hrest)
    rw [← Finset.sum_add_distrib] at hb
    have hz (i : K) := Finset.add_sum_erase univ (fun j => u i * v j) (mem_univ i)
    simp_rw [hz, ← Finset.mul_sum] at hb
    rw [Finset.sum_mul]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using hb
  refine disprove hST (HasCost.sum hu) (HasCost.sum hv)
    (exact_mass (HasCost.sum hu) hf (Evaluates.sum hfu))
    (exact_mass (HasCost.sum hv) hg (Evaluates.sum hgv)) hd ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, n]
  linarith

theorem simpleNorm_onb (b : OrthonormalBasis (Fin p) ℝ V) (v : Fin p → V) :
    simpleNorm v = |b.toBasis.det v| := by
  change Real.sqrt (Matrix.gram ℝ v).det = _
  rw [Matrix.gram_eq_conjTranspose_mul b, Matrix.det_mul, Matrix.det_conjTranspose,
    star_trivial, ← sq, Real.sqrt_sq_eq_abs, Module.Basis.det_apply]
  rfl

theorem calibrates_on_frames [FiniteDimensional ℝ V]
    (hf : ∀ v : Fin p → V, Orthonormal ℝ v → |f v| ≤ 1) : Calibrates p f := by
  intro v
  by_cases h : LinearIndependent ℝ v
  case neg => simpa only [f.map_linearDependent v h, abs_zero] using simpleNorm_nn v
  let U := Submodule.span ℝ (Set.range v)
  let w : Fin p → U := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hr : Module.finrank ℝ U = p := (finrank_span_eq_card h).trans (Fintype.card_fin _)
  let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hr)
  let g := f.compLinearMap U.subtype
  have hb : Orthonormal ℝ (fun i => ((b i : U) : V)) := by
    rw [← Matrix.gram_eq_one_iff_orthonormal]
    exact Matrix.gram_eq_one_iff_orthonormal.mpr b.orthonormal
  have hg : |g b.toBasis| ≤ 1 := by
    rw [OrthonormalBasis.coe_toBasis]
    exact hf _ hb
  change |g w| ≤ simpleNorm w
  rw [AlternatingMap.eq_smul_basis_det b.toBasis g, AlternatingMap.smul_apply, smul_eq_mul,
    abs_mul, simpleNorm_onb b]
  exact mul_le_of_le_one_left (abs_nonneg _) hg

end FedererMass
end

-- 2. The sharp permanent inequality by column smoothing

noncomputable section
namespace FedererMass
open Finset Equiv

namespace Permanent

variable {n : ℕ}

abbrev Rows (n : ℕ) := Fin n → stdSimplex ℝ (Fin n)

def term (a : Rows n) (π : Perm (Fin n)) : ℝ :=
  ∏ i, Real.sqrt (a (π i) i)

def value (a : Rows n) := ∑ π, term a π

def potential (a : Rows n) : ℝ := ∑ i, ∑ j, (a i j)^2

theorem max_min (a : Rows n) :
    ∃ m : Rows n, value a ≤ value m ∧
      ∀ b : Rows n, value m ≤ value b → potential m ≤ potential b := by
  have hc : Continuous (value (n := n)) := by
    unfold value term
    exact continuous_finsetSum _ fun π _ => continuous_finsetProd _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_apply (π i)))).sqrt
  have hp : Continuous (potential (n := n)) := by
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i))).pow 2
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨a, Set.mem_univ _⟩ hc.continuousOn
  have hk : IsCompact {z : Rows n | value x ≤ value z} := (isClosed_le continuous_const hc).isCompact
  obtain ⟨m, hm, hmin⟩ := hk.exists_isMinOn ⟨x,le_refl (value x)⟩ hp.continuousOn
  change value x ≤ value m at hm
  exact ⟨m, le_trans (hx (Set.mem_univ a)) hm, fun b hb => hmin (le_trans hm hb)⟩

theorem smooth_row (a : Rows n) (i j r : Fin n) :
    (fun k => (a r k + a r (swap i j k)) / 2) ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun k => div_nonneg (add_nonneg ((a r).property.1 _) ((a r).property.1 _))
      (by norm_num), ?_⟩
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    have h : ∑ k, a r k = 1 := (a r).property.2
    rw [Equiv.sum_comp (swap i j) (a r : Fin n → ℝ), h]
    norm_num

def smooth (a : Rows n) (i j : Fin n) : Rows n :=
  fun r => ⟨_, smooth_row a i j r⟩

theorem smooth_apply (a : Rows n) (i j r k : Fin n) :
    smooth a i j r k = (a r k + a r (swap i j k)) / 2 := rfl

theorem potential_eq (a : Rows n) (i j : Fin n) (h : potential a ≤ potential (smooth a i j))
    (r : Fin n) : a r i = a r j := by
  have e : (∑ l, ∑ k, (a l k - a l (swap i j k))^2) + 4 * potential (smooth a i j)
      = 4 * potential a := by
    unfold potential
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hh : (∑ k, ((a l k - a l (swap i j k))^2 + 4 * (smooth a i j l k)^2)) =
        ∑ k, (2 * (a l k)^2 + 2 * (a l (swap i j k))^2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smooth_apply]
      ring
    rw [hh, Finset.sum_add_distrib, Equiv.sum_comp (swap i j) (fun k => 2 * (a l k)^2), ← Finset.mul_sum]
    ring
  have hi : (a r i - a r (swap i j i))^2 ≤ ∑ l, ∑ k, (a l k - a l (swap i j k))^2 := by
    refine le_trans ?_ (single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (mem_univ r))
    exact single_le_sum (fun k _ => sq_nonneg (a r k - a r (swap i j k))) (mem_univ i)
  rw [swap_apply_left] at hi
  nlinarith [sq_nonneg (a r i - a r j)]

theorem pair_le (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a * √d + √c * √b ≤ 2 * (√((a+b)/2) * √((d+c)/2)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h : (a+b)*(d+c) - (√a * √d + √c * √b)^2 = (√a*√c - √b*√d)^2 := by
    rw [add_sq, sub_sq, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb,
      Real.sq_sqrt hc, Real.sq_sqrt hd]
    ring
  linarith [sq_nonneg (√a*√c - √b*√d)]

theorem split {i j : Fin n} (h : i ≠ j) (u : Fin n → ℝ) :
    (∏ k, u k) = (∏ k ∈ (univ.erase i).erase j, u k) * (u i * u j) := by
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨h.symm, mem_univ _⟩
  rw [mul_comm (u i), ← mul_assoc, prod_erase_mul _ _ hj, prod_erase_mul _ _ (mem_univ i)]

theorem smooth_term (a : Rows n) (i j : Fin n) (h : i ≠ j) (π : Perm (Fin n)) :
    term a π + term a (π * swap i j) ≤ 2 * term (smooth a i j) π := by
  let R := (univ.erase i).erase j
  have hfix (k : Fin n) (hk : k ∈ R) : swap i j k = k :=
    swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  have he : (∏ k ∈ R, √(a ((π * swap i j) k) k)) = ∏ k ∈ R, √(a (π k) k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Perm.mul_apply, hfix k hk]
  have he' : (∏ k ∈ R, √(smooth a i j (π k) k)) = ∏ k ∈ R, √(a (π k) k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [smooth_apply, hfix k hk, add_self_div_two]
  unfold term
  rw [split h _, split h (fun k => √(a ((π * swap i j) k) k)),
    split h (fun k => √(smooth a i j (π k) k)), he, he', ← mul_add, mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _)
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, smooth_apply]
  exact pair_le _ _ _ _ ((a (π i)).property.1 i) ((a (π i)).property.1 j)
    ((a (π j)).property.1 i) ((a (π j)).property.1 j)

theorem smooth_le (a : Rows n) (i j : Fin n) (h : i ≠ j) :
    value a ≤ value (smooth a i j) := by
  have hx := Finset.sum_le_sum (s := univ) fun π _ => smooth_term a i j h π
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hx
  have he : (∑ π, term a (π * swap i j)) = value a :=
    Equiv.sum_comp (Equiv.mulRight (swap i j)) (term a)
  rw [he] at hx
  unfold value at *
  linarith

theorem sharp (a : Rows n) :
    value a ≤ (n.factorial : ℝ) * (√(1 / (n:ℝ)))^n := by
  obtain ⟨m, h, hmin⟩ := max_min a
  have hm (r i j : Fin n) : m r i = m r j := by
    by_cases hne : i = j
    · rw [hne]
    exact potential_eq m i j (hmin _ (smooth_le m i j hne)) r
  have hu (r i : Fin n) : m r i = 1 / (n:ℝ) := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hr : (∑ j, m r j) = 1 := (m r).property.2
    rw [Finset.sum_congr rfl (fun j _ => hm r j i), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hr
    exact (eq_div_iff hn.ne').mpr ((mul_comm _ _).trans hr)
  exact h.trans_eq (by simp [value, term, hu, Fintype.card_perm])

end Permanent

open Permanent in
/-- The nonnegative sharp permanent inequality, in the transposed convention. -/
theorem permanent_le {n : ℕ} [NeZero n] (x : Fin n → Fin n → ℝ)
    (hx : ∀ i j, 0 ≤ x i j) (hs : ∀ i, ∑ j, (x i j)^2 ≤ 1) :
    (∑ π : Perm (Fin n), ∏ j, x (π j) j) ≤
      (n.factorial : ℝ) * (√(1 / (n:ℝ)))^n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let d (i : Fin n) := (1 - ∑ j, (x i j)^2) / (n:ℝ)
  have hd (i : Fin n) : 0 ≤ d i := div_nonneg (sub_nonneg.mpr (hs i)) hn.le
  have hmem (i : Fin n) : (fun j => (x i j)^2 + d i) ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => add_nonneg (sq_nonneg _) (hd i), ?_⟩
    rw [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold d
    rw [mul_div_cancel₀ _ hn.ne']
    ring
  let a : Rows n := fun i => ⟨_, hmem i⟩
  refine le_trans (Finset.sum_le_sum fun π _ => ?_) (sharp a)
  refine prod_le_prod (fun j _ => hx _ _) fun j _ => ?_
  change x (π j) j ≤ √((x (π j) j)^2 + d (π j))
  exact (Real.sqrt_sq (hx _ _)).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (hd _)))

end FedererMass
end

-- 3. Polarization and signed projections on copies

noncomputable section

namespace FedererMass
open OMA.S_mo_364707
open Finset Equiv

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℕ}

theorem hadamard [FiniteDimensional ℝ E] (v : Fin p → E) :
    simpleNorm v ≤ ∏ i, ‖v i‖ := by
  by_cases h : LinearIndependent ℝ v
  case neg =>
    have hz : (Matrix.gram ℝ v).det = 0 := not_ne_iff.mp (mt Matrix.det_gram_ne_zero_iff_linearIndependent.mp h)
    change Real.sqrt (Matrix.gram ℝ v).det ≤ _
    rw [hz,Real.sqrt_zero]
    exact Finset.prod_nonneg fun _ _ => norm_nonneg _
  let U := Submodule.span ℝ (Set.range v)
  let w : Fin p → U := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hr : Module.finrank ℝ U = Fintype.card (Fin p) := finrank_span_eq_card h
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hr w
  change simpleNorm w ≤ ∏ i, ‖w i‖
  rw [simpleNorm_onb b]
  unfold b
  rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det, Finset.abs_prod]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  exact (abs_real_inner_le_norm (b i) (w i)).trans (mul_le_of_le_one_left
    (norm_nonneg _) (b.orthonormal.1 i).le)

def rad (p : ℕ) : ℝ := √(1 / (p:ℝ))

def normC (p : ℕ) : ℝ := (p.factorial : ℝ) * (rad p)^p

variable (π : Fin p → V →ₗ[ℝ] E) (f : E [⋀^Fin p]→ₗ[ℝ] ℝ)

def polar : V [⋀^Fin p]→ₗ[ℝ] ℝ :=
  (normC p)⁻¹ • MultilinearMap.alternatization (f.toMultilinearMap.compLinearMap π)

theorem normC_pos [NeZero p] : 0 < normC p := by
  have h := Nat.pos_of_ne_zero (NeZero.ne p)
  unfold normC rad
  positivity

theorem abs_unit (u : ℤˣ) (x : ℝ) : |u • x| = |x| := by
  rcases Int.units_eq_one_or u with h|h
  all_goals simp [h]

theorem polar_bound [NeZero p] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (hπ : ∀ x, ∑ j, ‖π j x‖^2 ≤ ‖x‖^2) (hf : Calibrates p f) :
    Calibrates p (polar π f) := by
  apply calibrates_on_frames
  intro v hv
  have hn := normC_pos (p := p)
  rw [polar, AlternatingMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hn),
    inv_mul_le_iff₀ hn, mul_one, MultilinearMap.alternatization_apply]
  let x (i j : Fin p) := ‖π j (v i)‖
  have hsum (i : Fin p) : ∑ j, (x i j)^2 ≤ 1 := by
    simpa only [hv.1 i, one_pow, x] using hπ (v i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (permanent_le x (fun i j => norm_nonneg _) hsum))
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [abs_unit, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply]
  exact (hf _).trans (hadamard _)

theorem polar_apply [NeZero p] (x : Fin p → V) (y : Fin p → E) (d : Fin p → ℝ)
    (h : ∀ i j, π j (x i) = (rad p * d j) • y i) :
    polar π f x = (∏ j, d j) * f y := by
  have he (σ : Perm (Fin p)) : Perm.sign σ •
      ((f.toMultilinearMap.compLinearMap π).domDomCongr σ x) =
      ((rad p)^p * ∏ j, d j) * f y := by
    rw [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply]
    change Perm.sign σ • f (fun j => π j (x (σ j))) = _
    simp only [h]
    erw [f.map_smul_univ (fun j => rad p * d j) (y ∘ σ), smul_comm, ← f.map_congr_perm,
      smul_eq_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [polar, AlternatingMap.smul_apply, smul_eq_mul,
    ← div_eq_inv_mul, div_eq_iff (normC_pos (p := p)).ne', MultilinearMap.alternatization_apply]
  simp only [he, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, normC]
  ring

/-- Interpret an integral unit as a real number without losing its sign. -/
def sgn : ℤˣ →* ℝ := (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)

@[simp] theorem sgn_one : sgn 1 = 1 := sgn.map_one

@[simp] theorem sgn_neg_one : sgn (-1) = -1 := by
  norm_num [sgn]

@[simp] theorem abs_sgn (u : ℤˣ) : |sgn u| = 1 := by
  rcases Int.units_eq_one_or u with h|h
  all_goals simp [h]

@[simp] theorem sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rw [← map_mul, Int.units_mul_self, map_one]

theorem unit_smul {M : Type} [AddCommGroup M] [Module ℝ M] (u : ℤˣ) (v : M) : u • v = (sgn u) • v := by
  rcases Int.units_eq_one_or u with h|h
  all_goals simp [h]

section Average
variable {K M : Type} [Fintype K] [AddCommGroup M] [Module ℝ M]

def av (z : K → M) : M := (Fintype.card K : ℝ)⁻¹ • ∑ k, z k

@[simp] theorem av_const [Nonempty K] (x : M) : (av fun _ : K => x) = x := by
  simp [av, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Fintype.card_ne_zero]

theorem av_sum {J : Type} (s : Finset J) (z : K → J → M) :
    (av fun k => ∑ j ∈ s, z k j) = ∑ j ∈ s, av fun k => z k j := by
  unfold av
  rw [Finset.sum_comm, Finset.smul_sum]

theorem av_smul (c : ℝ) (z : K → M) :
    (av fun k => c • z k) = c • av z := by
  unfold av
  rw [← Finset.smul_sum, smul_comm]

theorem av_comm {J : Type} [Fintype J] (z : K → J → M) :
    (av fun k => av (z k)) = av fun j => av fun k => z k j := by
  unfold av
  rw [← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_comm, smul_comm]

theorem av_flip (f : K → M) (e : Equiv.Perm K) (h : ∀ k, f (e k) = - f k) :
    av f = 0 := by
  have he := Equiv.sum_comp e f
  simp only [h, Finset.sum_neg_distrib] at he
  have hz : (2:ℝ) • (∑ k, f k) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp he
  rw [av, (smul_eq_zero.mp hz).resolve_left (by norm_num), smul_zero]

theorem HasCost.avg [Nonempty K] {S : Submodule ℝ V} {t : ℝ}
    {z : K → ExteriorAlgebra ℝ V} (h : ∀ k, HasCost S p (z k) t) :
    HasCost S p (av z) t := by
  have H := (HasCost.sum h).smul (Fintype.card K : ℝ)⁻¹
  simpa [av, abs_of_nonneg (show 0 ≤ (Fintype.card K : ℝ)⁻¹ by positivity), Fintype.card_ne_zero] using H

theorem Evaluates.avg [Nonempty K] {t : ℝ}
    {z : K → ExteriorAlgebra ℝ E} (h : ∀ k, Evaluates f (z k) t) :
    Evaluates f (av z) t := by
  have H := (Evaluates.sum h).smul (Fintype.card K : ℝ)⁻¹
  simpa [av, Fintype.card_ne_zero] using H

theorem av_mul (z : K → ExteriorAlgebra ℝ V) (y : ExteriorAlgebra ℝ V) :
    av z * y = av fun k => z k * y := by
  rw [av, smul_mul_assoc, Finset.sum_mul, av]

theorem mul_av (x : ExteriorAlgebra ℝ V) (z : K → ExteriorAlgebra ℝ V) :
    x * av z = av fun k => x * z k := by
  rw [av, mul_smul_comm, Finset.mul_sum, av]

end Average

abbrev Signs (n : ℕ) := Fin n → ℤˣ

def twist {n : ℕ} (d : Signs n) : ℤˣ := ∏ i, d i

def spread (z : Signs p → Fin p → V) : ExteriorAlgebra ℝ V :=
  av fun d => sgn (twist d) • ExteriorAlgebra.ιMulti ℝ p (z d)

theorem norm_on_frames {w : Fin p → V} (h : Orthonormal ℝ w) :
    simpleNorm w = 1 := by
  change Real.sqrt (Matrix.gram ℝ w).det = 1
  rw [Matrix.gram_eq_one_iff_orthonormal.mpr h, Matrix.det_one, Real.sqrt_one]

theorem spread_cost {S : Submodule ℝ V} (z : Signs p → Fin p → V)
    (hz : ∀ d, Orthonormal ℝ (z d)) (hS : ∀ d i, z d i ∈ S) :
    HasCost S p (spread z) 1 := by
  apply HasCost.avg
  intro d
  simpa only [abs_sgn, one_mul, norm_on_frames (hz d)] using
    (HasCost.one (z d) (hS d)).smul (sgn (twist d))

theorem spread_value [NeZero p] (z : Signs p → Fin p → V) (v : Fin p → E)
    (hz : ∀ d i j, π j (z d i) = (rad p * sgn (d j)) • v i) :
    Evaluates (polar π f) (spread z) (f v) := by
  apply Evaluates.avg
  intro d
  have H := (Evaluates.one (polar π f) (z d)).smul (sgn (twist d))
  rw [polar_apply π f _ v (fun j => sgn (d j)) (hz d), ← mul_assoc, ← map_prod] at H
  simpa only [twist, sgn_mul_self, one_mul] using H

theorem HasCost.sign {x : ExteriorAlgebra ℝ V} {S : Submodule ℝ V} {r : ℝ}
    (h : HasCost S p x r) (a : ℤˣ) : HasCost S p (sgn a • x) r := by
  simpa only [abs_sgn, one_mul] using h.smul (sgn a)

theorem Evaluates.sign {f : V [⋀^Fin p]→ₗ[ℝ] ℝ} {x : ExteriorAlgebra ℝ V}
    {a : ℤˣ} (h : Evaluates f x (sgn a)) : Evaluates f (sgn a • x) 1 := by
  simpa only [sgn_mul_self] using h.smul (sgn a)

theorem rad_sq : rad p ^ 2 = 1 / (p:ℝ) := by
  exact Real.sq_sqrt (by positivity)

def flip (j : Fin p) : Perm (Signs p) := Equiv.mulLeft (Pi.mulSingle j (-1))

theorem flip_ne (j : Fin p) (d : Signs p) {i : Fin p} (hi : i ≠ j) : flip j d i = d i := by
  change Pi.mulSingle (M := fun _ : Fin p => ℤˣ) j (-1) i * d i = _
  rw [Pi.mulSingle_eq_of_ne hi, one_mul]

theorem flip_twist (j : Fin p) (d : Signs p) : sgn (twist (flip j d)) = -sgn (twist d) := by
  unfold twist
  rw [← prod_erase_mul univ _ (mem_univ j), ← prod_erase_mul univ d (mem_univ j)]
  have h := Finset.prod_congr (s₁ := univ.erase j) rfl (fun i hi => flip_ne j d (mem_erase.mp hi).1)
  rw [h]
  have hj : flip j d j = -1 * d j := congrArg (fun y => y * d j) (Pi.mulSingle_eq_same j (-1))
  rw [hj, map_mul, map_mul, map_mul, sgn_neg_one, neg_one_mul, mul_neg]

/-- Alternating the signs of the p copies removes any expression using fewer
than p slots, even inside a longer blade whose other factors are fixed. -/
theorem short_vanish [NeZero p] {n : ℕ} (I : Finset (Fin n)) (hlt : I.card < p)
    (b : Fin n → Fin p → V) (w : Fin n → V) :
    (av fun d : Signs p =>
      sgn (twist d) • ExteriorAlgebra.ιMulti ℝ n
        (I.piecewise (fun i => ∑ j, sgn (d j) • b i j) w)) = 0 := by
  let g (d : Signs p) (i : Fin n) (j : Fin p) :=
    if i ∈ I then sgn (d j) • b i j else if j = 0 then w i else 0
  have hg (d : Signs p) : I.piecewise (fun i => ∑ j, sgn (d j) • b i j) w =
      fun i => ∑ j, g d i j := by
    funext i
    by_cases hi : i ∈ I
    all_goals simp [g, piecewise, hi]
  let F := (ExteriorAlgebra.ιMulti ℝ n (M := V)).toMultilinearMap
  have he (d : Signs p) : ExteriorAlgebra.ιMulti ℝ n
        (I.piecewise (fun i => ∑ j, sgn (d j) • b i j) w) =
      ∑ r : Fin n → Fin p, F fun i => g d i (r i) := by
    rw [hg]
    exact F.map_sum (g d)
  simp only [he, Finset.smul_sum]
  rw [av_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hcard : (I.image r).card < (univ : Finset (Fin p)).card :=
    (Finset.card_image_le.trans_lt hlt).trans_eq (by simp)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine av_flip _ (flip j) fun d => ?_
  have hh : (fun i => g (flip j d) i (r i)) = fun i => g d i (r i) := by
    funext i
    by_cases hi : i ∈ I
    · have hh : r i ≠ j := fun h => hj (Finset.mem_image.mpr ⟨i,hi,h⟩)
      simp only [g, flip_ne j d hh]
    · simp only [g, if_neg hi]
  rw [flip_twist, hh, neg_smul]

end FedererMass
end

-- 4. Complementary wedges, degree projection and parity checks

noncomputable section
namespace FedererMass
open OMA.S_mo_364707
open Finset Equiv Set.powersetCard

variable {p n : ℕ} {V : Type}

abbrev Index (p : ℕ) := Fin (p+p)
abbrev Layer (p : ℕ) := Set.powersetCard (Index p) p

def opposite : Layer p ≃ Layer p := Set.powersetCard.compl (Fintype.card_fin (p+p)).symm

abbrev enumI (I : Layer p) : Fin p ↪o Index p := Set.powersetCard.ofFinEmbEquiv.symm I

theorem enumI_mem (I : Layer p) (i : Fin p) : enumI I i ∈ I.val :=
  (mem_range_ofFinEmbEquiv_symm_iff_mem I _).mp (Set.mem_range_self i)

theorem bij (I : Layer p) :
    Function.Bijective (Fin.append (enumI I) (enumI (opposite I))) := by
  refine Finite.surjective_iff_bijective.mp ?_
  intro i
  by_cases hi : i ∈ I.val
  · obtain ⟨j, hj⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem I i).mpr hi
    exact ⟨Fin.castAdd p j, (Fin.append_left _ _ j).trans hj⟩
  · obtain ⟨j,hj⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem (opposite I) i).mpr (Finset.mem_compl.mpr hi)
    exact ⟨Fin.natAdd p j, (Fin.append_right _ _ j).trans hj⟩

def shuffle (I : Layer p) : Perm (Index p) := Equiv.ofBijective _ (bij I)

def orient (I : Layer p) := Perm.sign (shuffle I)

theorem ordered (I : Layer p) (u v : Index p → V) :
    (I.val.piecewise u v) ∘ shuffle I =
    Fin.append (u ∘ enumI I) (v ∘ enumI (opposite I)) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change I.val.piecewise u v (Fin.append (enumI I) (enumI (opposite I)) (Fin.castAdd p j)) = _
    rw [Fin.append_left, Finset.piecewise_eq_of_mem _ _ _ (enumI_mem I j), Fin.append_left]
    rfl
  · intro j
    have hj : enumI (opposite I) j ∉ I.val := Finset.mem_compl.mp (enumI_mem (opposite I) j)
    change I.val.piecewise u v (Fin.append (enumI I) (enumI (opposite I)) (Fin.natAdd p j)) = _
    rw [Fin.append_right, Finset.piecewise_eq_of_notMem _ _ _ hj, Fin.append_right]
    rfl

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem blade (I : Layer p) (u v : Index p → V) :
    ExteriorAlgebra.ιMulti ℝ (p+p) (I.val.piecewise u v) = sgn (orient I) •
    (ExteriorAlgebra.ιMulti ℝ p (u ∘ enumI I) *
      ExteriorAlgebra.ιMulti ℝ p (v ∘ enumI (opposite I))) := by
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, ← ordered, orient, ← unit_smul]
  exact (ExteriorAlgebra.ιMulti ℝ (p+p)).map_congr_perm _ (shuffle I)

def parity (I : Finset (Fin n)) (h : Signs n) : ℤˣ := ∏ i ∈ I, h i

theorem blade_sum (u v : Fin n → V) (h : Signs n) :
    ExteriorAlgebra.ιMulti ℝ n ((fun i => sgn (h i) • u i) + v) =
      ∑ I : Finset (Fin n), sgn (parity I h) • ExteriorAlgebra.ιMulti ℝ n (I.piecewise u v) := by
  rw [AlternatingMap.map_add_univ]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  let a (i : Fin n) := if i ∈ I then sgn (h i) else 1
  have he : I.piecewise (fun i => sgn (h i) • u i) v =
      (fun i => a i • I.piecewise u v i) := by
    funext i
    by_cases hi : i ∈ I
    all_goals simp [a, piecewise, hi]
  rw [he, AlternatingMap.map_smul_univ]
  simp [a, Finset.prod_ite_mem, parity, map_prod]

variable (b c : Index p → Fin p → V)

def column (d : Signs p) (i : Index p) := ∑ j, sgn (d j) • b i j

def slice (I : Finset (Index p)) :=
  av fun d : Signs p => av fun e : Signs p =>
    sgn (twist d) • sgn (twist e) •
      ExteriorAlgebra.ιMulti ℝ (p+p) (I.piecewise (column b d) (column c e))

def atom (I : Layer p) := spread fun d => column b d ∘ enumI I

theorem slice_eq (I : Layer p) :
    slice b c I.val = sgn (orient I) • (atom b I * atom c (opposite I)) := by
  rw [atom, atom, spread, spread, av_mul]
  simp only [slice, blade, mul_av, smul_mul_assoc, mul_smul_comm, ← av_smul,
    smul_comm _ (sgn (orient I))]

theorem col_vanish [NeZero p] (I : Finset (Index p)) (h : I.card < p) (w : Index p → V) :
    (av fun k => sgn (twist k) • ExteriorAlgebra.ιMulti ℝ (p+p)
      (I.piecewise (column b k) w)) = 0 := short_vanish I h b w

theorem slice_zero [NeZero p] (I : Finset (Index p)) (h : I.card ≠ p) :
    slice b c I = 0 := by
  unfold slice
  rcases lt_or_gt_of_ne h with h|h
  · rw [av_comm]
    simp_rw [smul_comm (sgn (twist _)) (sgn (twist _))]
    simp only [av_smul, col_vanish b I h, smul_zero, av_const]
  · have hc : Iᶜ.card < p := by
      rw [Finset.card_compl, Fintype.card_fin]
      have hp := Nat.pos_of_ne_zero (NeZero.ne p)
      omega
    have hs (d e) := (Finset.piecewise_compl I (column c e) (column b d)).symm
    simp only [hs, av_smul, col_vanish c Iᶜ hc, smul_zero, av_const]

def edge (I : Layer p) := sgn (orient I) • (atom b I * atom c (opposite I))

theorem keep_layer [NeZero p] (h : Signs (p+p)) :
    (∑ I : Finset (Index p), sgn (parity I h) • slice b c I) =
      ∑ I : Layer p, sgn (parity I.val h) • edge b c I := by
  let A := (univ : Finset (Finset (Index p))).filter fun s => s.card = p
  have hmem (x : Finset (Index p)) : x ∈ A ↔ x ∈ Set.powersetCard (Index p) p := by
    simp [A, Set.powersetCard.mem_iff]
  rw [← Finset.sum_subset (Finset.subset_univ A) (f := fun I => sgn (parity I h) • slice b c I) ?_,
    Finset.sum_subtype A hmem]
  · exact Finset.sum_congr rfl fun I _ => congrArg ((sgn (parity I.val h)) • ·) (slice_eq b c I)
  · intro I _ hI
    have hne : I.card ≠ p := mt (hmem I).mpr hI
    rw [slice_zero b c I hne, smul_zero]

def mix (h : Signs (p+p)) (d e : Signs p) : Index p → V :=
  (fun i => sgn (h i) • column b d i) + column c e

theorem sum_edges [NeZero p] (h : Signs (p+p)) :
    (∑ I : Layer p, sgn (parity I.val h) • edge b c I) =
      av fun d => av fun e => sgn (twist d) • sgn (twist e) •
        ExteriorAlgebra.ιMulti ℝ (p+p) (mix b c h d e) := by
  rw [← keep_layer]
  simp only [mix, blade_sum, Finset.smul_sum, av_sum, slice, ← av_smul,
    smul_comm _ (sgn (parity _ _))]

theorem edge_cost [NeZero p] (hm : ∀ h d e, simpleNorm (mix b c h d e) = 2^p)
    (h : Signs (p+p)) :
    HasCost ⊤ (p+p) (∑ I : Layer p, sgn (parity I.val h) • edge b c I) (2^p) := by
  rw [sum_edges]
  apply HasCost.avg
  intro d
  apply HasCost.avg
  intro e
  simpa only [hm] using
    (((HasCost.one (mix b c h d e) (fun _ => Submodule.mem_top)).sign (twist e)).sign (twist d))

theorem parity_mul (I : Finset (Fin n)) (h k : Signs n) :
    parity I (h*k) = parity I h * parity I k := by
  simp only [parity, Pi.mul_apply, prod_mul_distrib]

theorem half_sum (a d t : ℤˣ) (x : ExteriorAlgebra ℝ V) :
    (1/2 : ℝ) • (sgn a • x + sgn t • sgn (a*d) • x) =
      if d = t then sgn a • x else 0 := by
  rw [map_mul, smul_smul, ← add_smul, smul_smul]
  rcases Int.units_eq_one_or d with rfl|rfl
  all_goals rcases Int.units_eq_one_or t with rfl|rfl
  all_goals norm_num
  all_goals module

variable {L : Type}

def syndrome (A : L → Signs (p+p)) (I : Layer p) (l : L) : ℤˣ :=
  parity I.val (A l)

def part (A : L → Signs (p+p)) (t : L → ℤˣ) (r : Finset L) : Finset (Layer p) :=
  univ.filter fun I => ∀ l ∈ r, syndrome A I l = t l

def fiber [Fintype L] (A : L → Signs (p+p)) (t : L → ℤˣ) := part A t univ

@[simp] theorem mem_fiber [Fintype L] (A : L → Signs (p+p)) (t : L → ℤˣ)
    (I : Layer p) : I ∈ fiber A t ↔ syndrome A I = t := by
  simp [fiber, part, funext_iff]

theorem part_insert [DecidableEq L] (A : L → Signs (p+p)) (t : L → ℤˣ)
    (r : Finset L) (l : L) :
    part A t (insert l r) = (part A t r).filter fun I => syndrome A I l = t l := by
  ext I
  simp [part, and_comm]

theorem part_cost [NeZero p] (hm : ∀ h d e, simpleNorm (mix b c h d e) = 2^p)
    (A : L → Signs (p+p)) (t : L → ℤˣ) (r : Finset L) (h : Signs (p+p)) :
    HasCost ⊤ (p+p) (∑ I ∈ part A t r, sgn (parity I.val h) • edge b c I) (2^p) := by
  classical
  induction r using Finset.induction_on generalizing h
  case empty => simpa [part] using edge_cost b c hm h
  case insert l r _ ih =>
    have u := ((ih h).add ((ih (h * A l)).sign (t l))).smul (1/2 : ℝ)
    have hh : |(1/2:ℝ)| * (2^p + 2^p) = 2^p := by
      rw [abs_of_pos (by norm_num)]
      ring
    rw [hh, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum] at u
    rw [part_insert, Finset.sum_filter]
    simp only [parity_mul, half_sum] at u
    exact u

theorem fiber_cost [NeZero p] [Fintype L]
    (hm : ∀ h d e, simpleNorm (mix b c h d e) = 2^p)
    (A : L → Signs (p+p)) (t : L → ℤˣ) :
    HasCost ⊤ (p+p) (∑ I : fiber A t, edge b c I.val) (2^p) := by
  have H := part_cost b c hm A t univ 1
  rw [Finset.sum_coe_sort (fiber A t) (edge b c)]
  simpa [parity, fiber] using H

theorem signed_edges (I : Layer p) (a : ℤˣ) :
    (sgn a • atom b I) * (sgn (orient I * a) • atom c (opposite I)) = edge b c I := by
  rw [edge, smul_mul_assoc, mul_smul_comm, smul_smul, map_mul]
  rw [mul_left_comm, sgn_mul_self, mul_one]

theorem slice_disproof [NeZero p] [Fintype L] [FiniteDimensional ℝ V]
    (hm : ∀ h d e, simpleNorm (mix b c h d e) = 2^p)
    (A : L → Signs (p+p)) (t : L → ℤˣ)
    (a : (fiber A t) → ℤˣ) (hcard : (2:ℝ)^p < (fiber A t).card)
    {S T : Submodule ℝ V} (hST : S ⟂ T)
    (hx : ∀ I : Layer p, HasCost S p (atom b I) 1)
    (hy : ∀ I : Layer p, HasCost T p (atom c I) 1)
    {f g : V [⋀^Fin p]→ₗ[ℝ] ℝ} (hf : Calibrates p f) (hg : Calibrates p g)
    (hfu : ∀ I : fiber A t, Evaluates f (atom b I.val) (sgn (a I)))
    (hgv : ∀ I : fiber A t, Evaluates g (atom c (opposite I.val)) (sgn (orient I.val * a I))) :
    ¬ ProductClaim := by
  have hlt : (2:ℝ)^p < Fintype.card (fiber A t) := by simpa only [Fintype.card_coe] using hcard
  have : Nonempty (fiber A t) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun he => by
    rw [he, Nat.cast_zero] at hlt
    exact (not_lt_of_ge (by positivity)) hlt)
  refine diagonal hST (fun I : fiber A t => sgn (a I) • atom b I.val)
    (fun I : fiber A t => sgn (orient I.val * a I) • atom c (opposite I.val))
    (fun I => (hx _).sign _) (fun I => (hy _).sign _) hf hg
    (fun I => (hfu I).sign) (fun I => (hgv I).sign) ?_ hlt
  simp only [signed_edges]
  exact fiber_cost b c hm A t

end FedererMass
end

-- 5. The orthogonal subspaces and the exact counterexample criterion

noncomputable section
namespace FedererMass
open OMA.S_mo_364707
open Finset Equiv

variable {p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Big (p : ℕ) (E : Type) := PiLp 2 (fun _ : Bool × Fin p => E)

def view (a : Bool) (j : Fin p) : Big p E →ₗ[ℝ] E := PiLp.projₗ 2 _ (a,j)

def wing (a : Bool) : Submodule ℝ (Big p E) where
  carrier := {x | ∀ j, x (!a,j) = 0}
  zero_mem' _ := rfl
  add_mem' {x y} hx hy j := (show x (!a,j) + y (!a,j) = 0 from
    (congrArg₂ (· + ·) (hx j) (hy j)).trans (zero_add _))
  smul_mem' c _ hx j := (congrArg (c • ·) (hx j)).trans (smul_zero _)

theorem orth_wings : wing (E := E) (p := p) false ⟂ wing true := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  change ∀ j, x (true,j) = 0 at hx
  change ∀ j, y (false,j) = 0 at hy
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [hx,hy]

theorem view_bound (a : Bool) (x : Big p E) :
    ∑ j, ‖view a j x‖^2 ≤ ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  exact Finset.single_le_sum
    (f := fun t => ∑ j, ‖x (t,j)‖^2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)

variable (e : Index p → E)

def entry (a : Bool) (i : Index p) (j : Fin p) : Big p E :=
  WithLp.toLp 2 fun z : Bool × Fin p => if z = (a,j) then rad p • e i else 0

theorem view_entry (a t : Bool) (i : Index p) (j k : Fin p) :
    view t k (entry e a i j) = if (t,k) = (a,j) then rad p • e i else 0 := rfl

theorem coord (a : Bool) (d : Signs p) (i : Index p) (j : Fin p) :
    view a j (column (entry e a) d i) = (rad p * sgn (d j)) • e i := by
  simp only [column, map_sum, map_smul, view_entry, Prod.mk.injEq, true_and]
  simp [smul_ite, smul_smul, mul_comm]

theorem other (a : Bool) (d : Signs p) (i : Index p) (j : Fin p) :
    view (!a) j (column (entry e a) d i) = 0 := by
  simp only [column, map_sum, map_smul, view_entry]
  simp

theorem column_mem (a : Bool) (d : Signs p) (i : Index p) :
    column (entry e a) d i ∈ wing a :=
  other e a d i

theorem inner_view (x y : Big p E) :
    inner ℝ x y = (∑ j, inner ℝ (view true j x) (view true j y))
      + ∑ j, inner ℝ (view false j x) (view false j y) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem col_inner [NeZero p] (a : Bool) (d : Signs p) (i k : Index p) :
    inner ℝ (column (entry e a) d i) (column (entry e a) d k) = inner ℝ (e i) (e k) := by
  have he (j : Fin p) : inner ℝ (view a j (column (entry e a) d i))
      (view a j (column (entry e a) d k)) = (1 / (p : ℝ)) * inner ℝ (e i) (e k) := by
    rw [coord, coord, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, mul_pow,
      rad_sq, sq (sgn _), sgn_mul_self, mul_one]
  have hsum : (∑ j, inner ℝ (view a j (column (entry e a) d i))
      (view a j (column (entry e a) d k))) = inner ℝ (e i) (e k) := by
    simp [he, NeZero.ne p]
  rw [inner_view]
  have hz (j) := other e a d i j
  cases a
  all_goals simp only [Bool.not_true, Bool.not_false] at hz
  all_goals simp only [hz, inner_zero_left, sum_const_zero, zero_add, add_zero, hsum]

theorem col_orth [NeZero p] (he : Orthonormal ℝ e) (a : Bool) (d : Signs p) :
    Orthonormal ℝ (column (entry e a) d) := by
  rw [orthonormal_iff_ite] at he ⊢
  exact fun i k => (col_inner e a d i k).trans (he i k)

theorem mix_norm [NeZero p] (he : Orthonormal ℝ e) (h : Signs (p+p)) (d l : Signs p) :
    simpleNorm (mix (entry e false) (entry e true) h d l) = 2^p := by
  let u := column (entry e false) d
  let v := column (entry e true) l
  have huv (i j) : inner ℝ (u i) (v j) = 0 :=
    orth_wings.inner_eq (column_mem e false d i) (column_mem e true l j)
  have hu := orthonormal_iff_ite.mp (col_orth e he false d)
  have hv := orthonormal_iff_ite.mp (col_orth e he true l)
  have hm : Matrix.gram ℝ (mix (entry e false) (entry e true) h d l) =
      (2:ℝ) • (1 : Matrix (Index p) (Index p) ℝ) := by
    ext i j
    rw [Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    change inner ℝ (sgn (h i) • u i + v i) (sgn (h j) • u j + v j) = _
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, huv, real_inner_comm (u j) (v i), huv]
    unfold u v
    rw [hu,hv]
    by_cases hij : i = j
    all_goals norm_num [hij]
  change Real.sqrt (Matrix.gram ℝ _).det = _
  rw [hm, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, pow_add, ← sq]
  exact Real.sqrt_sq (by positivity)

theorem entry_cost [NeZero p] (he : Orthonormal ℝ e) (a : Bool) (I : Layer p) :
    HasCost (wing a) p (atom (entry e a) I) 1 :=
  spread_cost _ (fun d => (col_orth e he a d).comp _ (enumI I).injective)
    (fun d i => column_mem e a d (enumI I i))

theorem entry_value [NeZero p] (a : Bool) (I : Layer p) (f : E [⋀^Fin p]→ₗ[ℝ] ℝ) :
    Evaluates (polar (view a) f) (atom (entry e a) I) (f (e ∘ enumI I)) :=
  spread_value _ _ _ _ (fun d i j => coord e a d (enumI I i) j)

/-- In equal degrees, simultaneous norming on one affine binary layer and its
complement gives a counterexample once the layer has more than 2^p members. -/
theorem criterion [NeZero p] [FiniteDimensional ℝ E] {L : Type} [Fintype L]
    (he : Orthonormal ℝ e)
    (A : L → Signs (p+p)) (t : L → ℤˣ)
    (a : fiber A t → ℤˣ) (hcard : (2:ℝ)^p < (fiber A t).card)
    (f g : E [⋀^Fin p]→ₗ[ℝ] ℝ) (hf : Calibrates p f) (hg : Calibrates p g)
    (hfu : ∀ I : fiber A t, f (e ∘ enumI I.val) = sgn (a I))
    (hgv : ∀ I : fiber A t, g (e ∘ enumI (opposite I.val)) = sgn (orient I.val * a I)) :
    ¬ ProductClaim := by
  refine slice_disproof _ _ (mix_norm e he) A t a hcard orth_wings
    (entry_cost e he false) (entry_cost e he true)
    (polar_bound _ _ (view_bound false) hf)
    (polar_bound _ _ (view_bound true) hg) ?_ ?_
  · intro I
    rw [← hfu]
    exact entry_value e false _ f
  · intro I
    rw [← hgv]
    exact entry_value e true _ g

end FedererMass
end

-- 6. The generating polynomial for squared minors

noncomputable section
namespace FedererMass
open OMA.S_mo_364707
open Finset Equiv

variable {p : ℕ}

abbrev Space (p : ℕ) := EuclideanSpace ℝ (Index p)

def axis (p : ℕ) := EuclideanSpace.basisFun (Index p) ℝ

def minor (I : Layer p) : Space p [⋀^Fin p]→ₗ[ℝ] ℝ :=
  (exteriorPower.ιMultiDual ℝ p (axis p).toBasis I).compAlternatingMap
    (exteriorPower.ιMulti ℝ p)

theorem minor_matrix (I : Layer p) (v : Fin p → Space p) :
    minor I v = (Matrix.of fun i j => v i (enumI I j)).det := by
  simp only [minor, LinearMap.compAlternatingMap_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, axis, EuclideanSpace.basisFun_repr, enumI]

theorem minor_coord (I : Layer p) (v : Fin p → Space p) :
    minor I v = ((axis p).exteriorPower p).repr (exteriorPower.ιMulti ℝ p v) I := by
  rw [← OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.toBasis_exteriorPower,
    exteriorPower.basis_repr_apply]
  rfl

theorem minor_axis (I J : Layer p) :
    minor I (axis p ∘ enumI J) = if I = J then 1 else 0 := by
  rw [minor_coord, ← OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.toBasis_exteriorPower]
  have e : exteriorPower.ιMulti ℝ p (axis p ∘ enumI J) =
      (axis p).toBasis.exteriorPower p J := by
    rw [exteriorPower.basis_apply]
    simp only [exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis, enumI]
  rw [e, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

theorem binet (v w : Fin p → Space p) :
    (∑ I : Layer p, minor I v * minor I w) =
      (Matrix.of fun i j => inner ℝ (v j) (w i)).det := by
  rw [← exteriorPower.inner_ιMulti_ιMulti]
  rw [← ((axis p).exteriorPower p).repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [minor_coord, minor_coord, Real.inner_apply, mul_comm]

theorem norm_minor (v : Fin p → Space p) :
    (∑ I : Layer p, (minor I v)^2) = (Matrix.gram ℝ v).det := by
  simp_rw [sq]
  rw [binet]
  exact Matrix.det_transpose (Matrix.gram ℝ v)

theorem minor_total {v : Fin p → Space p} (h : Orthonormal ℝ v) :
    (∑ I : Layer p, (minor I v)^2) = 1 := by
  rw [norm_minor, Matrix.gram_eq_one_iff_orthonormal.mpr h, Matrix.det_one]

theorem minor_le (I : Layer p) (v : Fin p → Space p) :
    |minor I v| ≤ ∏ i, ‖v i‖ := by
  refine le_trans ?_ (hadamard v)
  change _ ≤ Real.sqrt (Matrix.gram ℝ v).det
  rw [← norm_minor, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun J _ => sq_nonneg (minor J v)) (mem_univ I))

def diff (I J : Layer p) : ℕ := (J.val \ I.val).card

def scaleCoord (I : Layer p) (z : ℝ) (i : Index p) : ℝ :=
  if i ∈ I.val then 1 else z

def rescale (I : Layer p) (z : ℝ) (v : Fin p → Space p) (i : Fin p) : Space p :=
  WithLp.toLp 2 fun a => scaleCoord I z a * v i a

theorem prod_coord (I J : Layer p) (z : ℝ) :
    (∏ j, scaleCoord I z (enumI J j)) = z^(diff I J) := by
  have H : (∏ j, scaleCoord I z (enumI J j)) = ∏ i ∈ J.val, scaleCoord I z i := by
    rw [← Finset.prod_coe_sort J.val]
    exact Fintype.prod_equiv (J.val.orderIsoOfFin J.prop).toEquiv (fun j => scaleCoord I z (enumI J j))
      (fun i => scaleCoord I z i.val) fun _ => rfl
  rw [H]
  change (∏ i ∈ J.val, I.val.piecewise (fun _ => (1:ℝ)) (fun _ => z) i) = _
  rw [Finset.prod_piecewise]
  simp [diff]

theorem minor_rescale (v : Fin p → Space p) (I J : Layer p) (z : ℝ) :
    minor J (rescale I z v) = z^(diff I J) * minor J v := by
  rw [minor_matrix, minor_matrix, ← prod_coord]
  exact Matrix.det_mul_row (fun j => scaleCoord I z (enumI J j))
    (Matrix.of fun i j => v i (enumI J j))

def pgf (v : Fin p → Space p) (I : Layer p) (z : ℝ) :=
  ∑ J : Layer p, z^(diff I J) * (minor J v)^2

theorem pgf_cross (v : Fin p → Space p) (I : Layer p) (z : ℝ) :
    pgf v I z = (Matrix.of fun i j => inner ℝ (v j) (rescale I z v i)).det := by
  rw [← binet]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [minor_rescale]
  ring

def block (v : Fin p → Space p) (I : Layer p) := Matrix.gram ℝ (rescale I 0 v)

theorem cross_entry (v : Fin p → Space p) (I : Layer p) (z : ℝ) (i j : Fin p) :
    inner ℝ (v j) (rescale I z v i) =
    block v I i j + z * (Matrix.gram ℝ v i j - block v I i j) := by
  simp only [block, Matrix.gram_apply, PiLp.inner_apply]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k ∈ I.val
  all_goals simp [rescale, scaleCoord, h]
  all_goals ring

theorem block_sum (v : Fin p → Space p) (I : Layer p) :
    block v I + block v (opposite I) = Matrix.gram ℝ v := by
  ext i j
  simp only [Matrix.add_apply, block, Matrix.gram_apply, PiLp.inner_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k ∈ I.val
  all_goals simp [rescale, scaleCoord, opposite, h]

theorem pgf_det {v : Fin p → Space p} (hv : Orthonormal ℝ v) (I : Layer p) (z : ℝ) :
    pgf v I z = (block v I + z • (1 - block v I)).det := by
  rw [pgf_cross]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply, cross_entry, Matrix.gram_eq_one_iff_orthonormal.mpr hv]
  rfl

theorem diff_eq_zero_iff {I J : Layer p} : diff I J = 0 ↔ J = I := by
  rw [diff, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Set.powersetCard.eq_iff_subset]

theorem pgf_zero (v : Fin p → Space p) (I : Layer p) :
    pgf v I 0 = (minor I v)^2 := by
  unfold pgf
  rw [Finset.sum_eq_single I]
  · simp [diff]
  · intro J _ hn
    rw [zero_pow (mt diff_eq_zero_iff.mp hn), zero_mul]
  · simp

theorem spectrum_le {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (hB : (1-A).PosSemidef) (i : Fin p) : hA.eigenvalues i ≤ 1 := by
  let x := hA.eigenvectorBasis i
  have hx : star (⇑x) ⬝ᵥ (⇑x) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq]
    simp [x]
  have h := hB.dotProduct_mulVec_nonneg (⇑x)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx] at h
  rw [hA.eigenvalues_eq]
  exact sub_nonneg.mp h

theorem det_conj (A : Matrix (Fin p) (Fin p) ℝ) (U : unitary (Matrix (Fin p) (Fin p) ℝ)) :
    (Unitary.conjStarAlgAut ℝ _ U A).det = A.det := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_comm _ A.det,
    mul_assoc, ← Matrix.det_mul]
  simp

theorem diag_growth (l : Fin p → ℝ) (z : ℝ) :
    Matrix.diagonal (fun i => l i + z*(1-l i)) =
      Matrix.diagonal l + z • (1 - Matrix.diagonal l) := by
  ext i j
  by_cases h : i = j
  all_goals simp [h]

theorem det_growth {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (z : ℝ) :
    (A + z • (1 - A)).det =
       ∏ i, (hA.eigenvalues i + z * (1 - hA.eigenvalues i)) := by
  have hs : A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal hA.eigenvalues) := hA.spectral_theorem
  rw [← Matrix.det_diagonal, ← det_conj (Matrix.diagonal _) hA.eigenvectorUnitary, diag_growth,
    map_add, map_smul, map_sub, map_one, ← hs]

theorem pgf_product {v : Fin p → Space p} (hv : Orthonormal ℝ v) (I : Layer p) :
    ∃ l : Fin p → ℝ, (∀ i, l i ∈ Set.Icc (0:ℝ) 1) ∧
    (minor I v)^2 = (∏ i, l i) ∧
    ∀ z : ℝ, pgf v I z = ∏ i, (l i + z * (1-l i)) := by
  have ha : (block v I).PosSemidef := Matrix.posSemidef_gram _ _
  have hb : (1 - block v I).PosSemidef := by
    rw [← Matrix.gram_eq_one_iff_orthonormal.mpr hv, ← block_sum v I, add_sub_cancel_left]
    exact Matrix.posSemidef_gram _ _
  have hg (z : ℝ) := (pgf_det hv I z).trans (det_growth ha.1 z)
  refine ⟨ha.1.eigenvalues, fun i => ⟨ha.eigenvalues_nonneg i, spectrum_le ha.1 hb i⟩, ?_, hg⟩
  simpa only [pgf_zero, zero_mul, add_zero] using hg 0

theorem elementary_lower {z : ℕ} (hz : 0 < z) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    a^z ≤ a * (a + (z:ℝ)⁻¹ * (1-a))^z := by
  rcases ha with ⟨ha,h1⟩
  rcases ha.eq_or_lt with ha|ha
  · subst a
    simp [zero_pow hz.ne']
  have hZ : 0 < (z : ℝ) := by exact_mod_cast hz
  let t := (z:ℝ)⁻¹ * (1-a) / a
  have hd := sub_nonneg.mpr h1
  have ht : 0 ≤ t := by unfold t; positivity
  have he : a * (1+t) = a + (z:ℝ)⁻¹ * (1-a) := by
    unfold t
    rw [mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
  have h : 1 ≤ a * (1+t)^z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ t) z) ha.le)
    unfold t
    field_simp
    linarith
  rw [← he, mul_pow, mul_left_comm]
  exact le_mul_of_one_le_right (pow_nonneg ha.le _) h

theorem elementary_upper (z : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (a + (z:ℝ) * (1-a)) * a^z ≤ 1 := by
  have hd := sub_nonneg.mpr ha.2
  have ht : -2 ≤ 1-a := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right
    ((add_le_add_left ha.2 _).trans (one_add_mul_le_pow ht z)) (pow_nonneg ha.1 z)) ?_
  rw [← mul_pow]
  have hn := mul_nonneg (add_nonneg zero_le_one hd) ha.1
  exact pow_le_one₀ hn (by nlinarith [sq_nonneg (1-a)])

theorem pgf_lower {v : Fin p → Space p} (hv : Orthonormal ℝ v)
    (I : Layer p) {z : ℕ} (hz : 0 < z) :
    ((minor I v)^2)^z ≤ (minor I v)^2 * (pgf v I (z:ℝ)⁻¹)^z := by
  obtain ⟨l,hl,hq,hf⟩ := pgf_product hv I
  rw [hq, hf, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => pow_nonneg (hl i).1 z)
    (fun i _ => elementary_lower hz (hl i))

theorem pgf_upper {v : Fin p → Space p} (hv : Orthonormal ℝ v)
    (I : Layer p) (z : ℕ) :
    pgf v I z * ((minor I v)^2)^z ≤ 1 := by
  obtain ⟨l,hl,hq,hf⟩ := pgf_product hv I
  rw [hq,hf, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_one ?_ (fun i _ => elementary_upper z (hl i))
  intro i _
  have h := (hl i).1
  have h' := sub_nonneg.mpr (hl i).2
  positivity

theorem pgf_tiny {v : Fin p → Space p} (hv : Orthonormal ℝ v)
    (I : Layer p) {d : ℝ} (hd : 0 < d) (hs : 1 - (minor I v)^2 ≤ d) :
    pgf v I d⁻¹ ≤ 2^p := by
  obtain ⟨l,hl,hq,hf⟩ := pgf_product hv I
  rw [hf]
  have hprod : (∏ _ : Fin p, (2:ℝ)) = 2^p := by simp
  rw [← hprod]
  refine Finset.prod_le_prod ?_ ?_
  · intro i _
    exact add_nonneg (hl i).1 (mul_nonneg (inv_nonneg.mpr hd.le) (sub_nonneg.mpr (hl i).2))
  intro i _
  have he : (minor I v)^2 ≤ l i := by
    rw [hq, ← Finset.prod_erase_mul univ l (mem_univ i)]
    exact mul_le_of_le_one_left (hl i).1 (Finset.prod_le_one (fun j _ => (hl j).1) (fun j _ => (hl j).2))
  have ht : d⁻¹ * (1 - l i) ≤ 1 := (inv_mul_le_iff₀ hd).mpr (by linarith)
  linarith [(hl i).2]

theorem diff_comm (I J : Layer p) : diff I J = diff J I :=
  Finset.card_sdiff_comm (J.prop.trans I.prop.symm)

theorem diff_opp (I J : Layer p) : diff (opposite I) (opposite J) = diff I J := by
  have he : (opposite J).val \ (opposite I).val = I.val \ J.val := by
    ext i
    simp [opposite, and_comm]
  rw [diff_comm I, diff, diff, he]

theorem diff_tri (I J K : Layer p) : diff I K ≤ diff I J + diff J K := by
  have h : K.val \ I.val ⊆ (J.val \ I.val) ∪ (K.val \ J.val) := by
    intro i hi
    simp only [mem_union, mem_sdiff] at hi ⊢
    by_cases h : i ∈ J.val
    · exact Or.inl ⟨h, hi.2⟩
    · exact Or.inr ⟨hi.1,h⟩
  exact (card_le_card h).trans (Finset.card_union_le _ _)

theorem pgf_nonneg (v : Fin p → Space p) (I : Layer p) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ pgf v I z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hz _) (sq_nonneg _)

theorem pgf_term (v : Fin p → Space p) (I J : Layer p) {z : ℝ} (hz : 0 ≤ z) :
    z^(diff I J) * (minor J v)^2 ≤ pgf v I z :=
  Finset.single_le_sum (f := fun K => z^(diff I K) * (minor K v)^2)
    (fun _ _ => mul_nonneg (pow_nonneg hz _) (sq_nonneg _)) (Finset.mem_univ J)

theorem minor_sq {v : Fin p → Space p} (hv : Orthonormal ℝ v) (I : Layer p) :
    (minor I v)^2 ≤ 1 := by
  rw [← minor_total hv]
  exact Finset.single_le_sum (fun J _ => sq_nonneg (minor J v)) (mem_univ I)

theorem minor_contact {v : Fin p → Space p} (hv : Orthonormal ℝ v) {I J : Layer p}
    (he : (minor I v)^2 = 1) (hne : J ≠ I) : minor J v = 0 := by
  have hs := minor_total hv
  rw [← Finset.add_sum_erase univ (fun K => (minor K v)^2) (mem_univ I),he] at hs
  have h := Finset.single_le_sum (s := univ.erase I)
    (fun K _ => sq_nonneg (minor K v)) (mem_erase.mpr ⟨hne, mem_univ J⟩)
  nlinarith

end FedererMass
end

-- 7. The near-plane estimate and the far-frame variance bound

noncomputable section
namespace FedererMass
open OMA.S_mo_364707
open Finset

def sizeR (p : ℕ) : ℝ := 2^p

structure Rates (p r z : ℕ) (L : ℝ) : Prop where
  zpos : 0 < z
  rpos : 0 < r
  big : 2 * (z : ℝ)^2 ≤ sizeR p
  gap : sizeR p ^ 4 ≤ (z:ℝ)^r
  scale : 1 ≤ L
  slack : (L^z)^z ≤ sizeR p

variable {p r z : ℕ} {L : ℝ} {K : Type}

def Far (B : K → Layer p) (z : ℕ) (L : ℝ) (v : Fin p → Space p) : Prop :=
  ∀ i, (L^z) * (minor (B i) v)^2 ≤ 1

def Spaced (B : K → Layer p) (r : ℕ) : Prop :=
  ∀ i j, i ≠ j → 2*r ≤ diff (B i) (B j)

theorem sizeR_pos (p : ℕ) : 0 < sizeR p := by unfold sizeR; positivity

theorem Rates.one (R : Rates p r z L) : 1 ≤ (z:ℝ) := by
  exact_mod_cast R.zpos

theorem Rates.two (R : Rates p r z L) : 2 ≤ sizeR p := by
  have h := R.one
  nlinarith [R.big]

theorem Spaced.inj {B : K → Layer p} (h : Spaced B r) (hr : 0 < r) :
    Function.Injective B := by
  intro i j he
  by_contra hn
  have hd := h i j hn
  rw [diff_eq_zero_iff.mpr he.symm] at hd
  omega

theorem Spaced.opp {B : K → Layer p} (h : Spaced B r) :
    Spaced (opposite ∘ B) r := by
  simpa only [Spaced, Function.comp_apply, diff_opp] using h

theorem far_coordinate {v : Fin p → Space p} (hv : Orthonormal ℝ v)
    (I : Layer p) (hz : 0 < z) (h : L^z * (minor I v)^2 ≤ 1) :
    L * (minor I v)^2 ≤ pgf v I (z:ℝ)⁻¹ := by
  have hF := pgf_nonneg v I (inv_nonneg.mpr (Nat.cast_nonneg z))
  rcases (sq_nonneg (minor I v)).eq_or_lt with he | he
  · simpa only [← he, mul_zero] using hF
  apply le_of_pow_le_pow_left₀ hz.ne' hF
  apply le_of_mul_le_mul_left _ he
  refine le_trans ?_ (pgf_lower hv I hz)
  rw [mul_pow, ← mul_assoc, mul_comm _ (L^z)]
  exact mul_le_of_le_one_left (by positivity) h

theorem distance_weight (R : Rates p r z L) {n : ℕ} (hn : r ≤ n) :
    ((z:ℝ)⁻¹)^n ≤ ((sizeR p)^2)⁻¹ := by
  have hz := R.zpos
  have h := sizeR_pos p
  rw [inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
  exact (pow_le_pow_right₀ (show 1 ≤ sizeR p by linarith [R.two]) (by decide : 2 ≤ 4)).trans
    (R.gap.trans (pow_le_pow_right₀ R.one hn))

variable [Fintype K] {B : K → Layer p} {v : Fin p → Space p}

theorem weights_le (R : Rates p r z L) (hB : Spaced B r)
    (hc : (Fintype.card K : ℝ) ≤ sizeR p ^ 2) (J : Layer p) :
    ∑ i, ((z:ℝ)⁻¹)^(diff (B i) J) ≤ 2 := by
  classical
  rcases (univ : Finset K).eq_empty_or_nonempty with he | he
  · simp [he]
  obtain ⟨i,hi,hm⟩ := exists_min_image _ (fun i => diff (B i) J) he
  rw [← add_sum_erase _ _ hi, show (2:ℝ) = 1 + 1 from by norm_num]
  refine add_le_add (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ R.one)) ?_
  refine le_trans (b := ∑ _j ∈ univ.erase i, ((sizeR p)^2)⁻¹) (sum_le_sum ?_) ?_
  · intro j hj
    apply distance_weight R
    have ht := diff_tri (B i) J (B j)
    rw [diff_comm J] at ht
    have hh := hB i j (mem_erase.mp hj).1.symm
    have hl : diff (B i) J ≤ diff (B j) J := hm j (mem_univ j)
    omega
  rw [sum_const, nsmul_eq_mul, mul_inv_le_iff₀ (by have := sizeR_pos p; positivity), one_mul]
  exact le_trans (Nat.cast_le.mpr (card_le_univ _)) hc

theorem far_variance (R : Rates p r z L) (hB : Spaced B r)
    (hc : (Fintype.card K : ℝ) ≤ sizeR p ^ 2) (hv : Orthonormal ℝ v)
    (hf : Far B z L v) :
    L * ∑ i, (minor (B i) v)^2 ≤ 2 := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ => far_coordinate hv (B i) R.zpos (hf i)) ?_
  simp only [pgf]
  rw [sum_comm]
  refine le_trans (b := ∑ J : Layer p, 2 * (minor J v)^2) (sum_le_sum ?_) ?_
  · intro J _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (weights_le R hB hc J) (sq_nonneg _)
  rw [← mul_sum, minor_total hv, mul_one]

theorem near_bound (R : Rates p r z L) (hv : Orthonormal ℝ v)
    {I : Layer p} (h : 1 < L^z * (minor I v)^2) : pgf v I z ≤ sizeR p := by
  have hF := pgf_nonneg v I (Nat.cast_nonneg z)
  refine le_trans ?_ R.slack
  refine le_trans (le_mul_of_one_le_right hF (one_le_pow₀ h.le (n := z))) ?_
  rw [mul_pow, mul_left_comm]
  exact mul_le_of_le_one_right (by have := R.scale; positivity) (pgf_upper hv I z)

theorem close_coordinate (hv : Orthonormal ℝ v)
    {I J : Layer p} {d : ℝ} (hd : 0 < d) (hs : 1 - (minor I v)^2 ≤ d)
    (hz : (z:ℝ) * d ≤ 1) (hn : 2 ≤ diff I J) :
    (z:ℝ)^diff I J * (minor J v)^2 ≤ (z*d)^2 * sizeR p := by
  have ht : (d⁻¹)^diff I J * (minor J v)^2 ≤ sizeR p :=
    (pgf_term v I J (inv_nonneg.mpr hd.le)).trans (pgf_tiny hv I hd hs)
  have he := pow_le_pow_of_le_one (show 0 ≤ (z:ℝ) * d by positivity) hz hn
  have hm := mul_le_mul he ht (by positivity) (by positivity)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ hd.ne'] at hm

theorem near_coordinate (R : Rates p r z L) (hv : Orthonormal ℝ v)
    {I J : Layer p} (h : 1 < L^z * (minor I v)^2) (hIJ : 2*r ≤ diff I J) :
    sizeR p ^ 3 * |minor J v| ≤ 1 - (minor I v)^2 := by
  have hu := sizeR_pos p
  have hn : 2 ≤ diff I J := by have := R.rpos; omega
  rcases (minor_sq hv I).eq_or_lt with he | he
  · have hj : J ≠ I := mt diff_eq_zero_iff.mpr (by omega)
    simp [minor_contact hv he hj, he]
  let d := 1 - (minor I v)^2
  have hd : 0 < d := sub_pos.mpr he
  have hm : (z:ℝ)^diff I J * (minor J v)^2 ≤ (z*d)^2 * sizeR p := by
    rcases le_total ((z:ℝ)*d) 1 with hz | hz
    · exact close_coordinate hv hd le_rfl hz hn
    refine ((pgf_term v I J (Nat.cast_nonneg z)).trans (near_bound R hv h)).trans ?_
    exact le_mul_of_one_le_left hu.le (one_le_pow₀ hz)
  have hg : sizeR p ^ 8 ≤ (z:ℝ)^diff I J := by
    rw [show 8 = 4 * 2 from rfl, pow_mul]
    refine (pow_le_pow_left₀ (by positivity) R.gap 2).trans ?_
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ R.one hIJ
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hd.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  rw [mul_pow, sq_abs, ← pow_mul, ← mul_assoc, ← pow_add]
  refine le_trans (mul_le_mul_of_nonneg_right hg (sq_nonneg _)) (hm.trans ?_)
  have hz : (z:ℝ)^2 ≤ sizeR p := by linarith [R.big]
  rw [mul_pow, mul_right_comm, sq (sizeR p)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hu.le) (sq_nonneg _)

theorem near_sum (R : Rates p r z L) (hB : Spaced B r)
    (hc : (Fintype.card K : ℝ) ≤ sizeR p ^ 2) (hv : Orthonormal ℝ v)
    (hn : ¬ Far B z L v) : ∑ i, |minor (B i) v| ≤ 1 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp hn
  let d := 1 - (minor (B i) v)^2
  have hd : 0 ≤ d := sub_nonneg.mpr (minor_sq hv _)
  have hu := sizeR_pos p
  have he : sizeR p ^ 3 * ∑ j ∈ univ.erase i, |minor (B j) v| ≤ sizeR p ^ 2 * d := by
    rw [mul_sum]
    refine le_trans (b := ∑ _j ∈ univ.erase i, d) (sum_le_sum ?_) ?_
    · intro j hj
      exact near_coordinate R hv (lt_of_not_ge hi) (hB i j (mem_erase.mp hj).1.symm)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ _)).trans hc) hd
  have hs : 2 * ∑ j ∈ univ.erase i, |minor (B j) v| ≤ d := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
    rw [← mul_assoc]
    refine le_trans ?_ he
    exact mul_le_mul_of_nonneg_right (by rw [pow_succ _ 2]; gcongr; exact R.two) (by positivity)
  rw [← add_sum_erase _ _ (mem_univ i)]
  unfold d at hs
  nlinarith [sq_nonneg (1 - |minor (B i) v|), sq_abs (minor (B i) v)]

def calibratedSum (B : K → Layer p) (a : K → ℤˣ) : Space p [⋀^Fin p]→ₗ[ℝ] ℝ :=
  ∑ i, sgn (a i) • minor (B i)

theorem calibratedSum_apply (B : K → Layer p) (a : K → ℤˣ) (v : Fin p → Space p) :
    calibratedSum B a v = ∑ i, sgn (a i) * minor (B i) v := by
  let ev : (Space p [⋀^Fin p]→ₗ[ℝ] ℝ) →+ ℝ := ⟨⟨fun f => f v, rfl⟩, fun _ _ => rfl⟩
  exact map_sum ev (fun i => sgn (a i) • minor (B i)) univ

theorem calibratedSum_axis (h : Function.Injective B) (a : K → ℤˣ) (j : K) :
    calibratedSum B a (axis p ∘ enumI (B j)) = sgn (a j) := by
  classical
  simp [calibratedSum_apply, minor_axis, h.eq_iff]

theorem calibrates_of_far (R : Rates p r z L) (hB : Spaced B r)
    (hc : (Fintype.card K : ℝ) ≤ sizeR p ^ 2) (a : K → ℤˣ)
    (hf : ∀ v, Orthonormal ℝ v → Far B z L v → |calibratedSum B a v| ≤ 1) :
    Calibrates p (calibratedSum B a) := by
  apply calibrates_on_frames
  intro w hw
  by_cases hn : Far B z L w
  · exact hf w hw hn
  rw [calibratedSum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, abs_sgn, one_mul] using near_sum R hB hc hw hn

end FedererMass
end

-- 8. A finite family of tests via grid boxes

noncomputable section
namespace FedererMass
open Finset

variable {p r z : ℕ} {L : ℝ} {K : Type}
variable {v w : Fin p → Space p}

def mesh (p : ℕ) : ℕ := ((2:ℕ)^p)^6
abbrev Grid (p : ℕ) := Fin p → Index p → Fin (2 * mesh p + 1)

theorem mesh_real (p : ℕ) : (mesh p:ℝ) = sizeR p ^ 6 := by
  simp [mesh, sizeR]

theorem sizeR_dim (p : ℕ) : (p:ℝ) ≤ sizeR p := by
  unfold sizeR
  exact_mod_cast Nat.lt_two_pow_self.le

theorem grid_card (hp : 0 < p) : Fintype.card (Grid p) ≤ 2^(16*p^3) := by
  have h : 1 ≤ mesh p := Nat.one_le_iff_ne_zero.mpr (by unfold mesh; positivity)
  have ht : 2 * mesh p + 1 ≤ 2^(8*p) := by
    refine le_trans (b := 2^2 * mesh p) (by omega) ?_
    rw [mesh, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Grid, Index, Fintype.card_fun, Fintype.card_fin]
  refine le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left ht _) _) ?_
  rw [← pow_mul, ← pow_mul, show 8*p*((p+p)*p) = 16*p^3 by ring]

theorem entry_size (hv : Orthonormal ℝ v) (i : Fin p) (j : Index p) :
    |v i j| ≤ 1 := by
  simpa only [Real.norm_eq_abs, hv.1 i] using PiLp.norm_apply_le (v i) j

theorem cell_lt (hv : Orthonormal ℝ v) (i : Fin p) (j : Index p) :
    ⌊(v i j + 1) * mesh p⌋₊ < 2 * mesh p + 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (entry_size hv i j)
  rw [Nat.floor_lt (mul_nonneg (by linarith) (Nat.cast_nonneg _))]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (mesh p)]

def cell (v : Fin p → Space p) (hv : Orthonormal ℝ v) : Grid p := fun i j =>
  ⟨⌊(v i j + 1) * mesh p⌋₊, cell_lt hv i j⟩

theorem cell_one (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : cell v hv = cell w hw) (i : Fin p) (j : Index p) :
    sizeR p ^ 6 * (v i j - w i j) ≤ 1 := by
  have he := congrArg Fin.val (congrFun (congrFun h i) j)
  change ⌊(v i j + 1) * mesh p⌋₊ = ⌊(w i j + 1) * mesh p⌋₊ at he
  have ht := Nat.lt_floor_add_one ((v i j + 1) * mesh p)
  rw [he] at ht
  have hm := Nat.floor_le (mul_nonneg (show 0 ≤ w i j + 1 by linarith [(abs_le.mp (entry_size hw i j)).1]) (Nat.cast_nonneg (mesh p)))
  rw [← mesh_real]
  linarith

theorem cell_row (hu : 2 ≤ sizeR p) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : cell v hv = cell w hw) (i : Fin p) :
    sizeR p ^ 6 * ‖v i - w i‖ ≤ sizeR p := by
  have ha := sizeR_pos p
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) ha.le
  rw [mul_pow, EuclideanSpace.norm_sq_eq, mul_sum]
  refine le_trans (b := ∑ _j : Index p, (1:ℝ)) (sum_le_sum ?_) ?_
  · intro j _
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← mul_pow]
    have hl := cell_one hw hv h.symm i j
    have hr := cell_one hv hw h i j
    nlinarith [show -1 ≤ sizeR p ^ 6 * (v i j - w i j) by linarith]
  simp only [Index, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add]
  nlinarith [sizeR_dim p]

theorem minor_update_le (I : Layer p) (x : Fin p → Space p) (hx : ∀ j, ‖x j‖ = 1)
    (i : Fin p) (y : Space p) :
    |minor I (Function.update x i y) - minor I x| ≤ ‖y - x i‖ := by
  have h := minor_le I (Function.update x i (y - x i))
  rw [(minor I).map_update_sub, Function.update_eq_self] at h
  refine h.trans ?_
  rw [prod_eq_single_of_mem i (mem_univ i) ?_, Function.update_self]
  intro j _ hj
  rw [Function.update_of_ne hj, hx]

theorem cell_piece (hu : 2 ≤ sizeR p) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : cell v hv = cell w hw) (I : Layer p) (s : Finset (Fin p)) :
    sizeR p ^ 6 * |minor I (s.piecewise v w) - minor I w| ≤ s.card * sizeR p := by
  induction s using Finset.induction_on
  · simp
  rename_i i s hi ih
  have hm (j : Fin p) : ‖s.piecewise v w j‖ = 1 := by
    by_cases hj : j ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hj, hv.1]
    rw [piecewise_eq_of_notMem _ _ _ hj, hw.1]
  have he := minor_update_le I _ hm i (v i)
  rw [piecewise_eq_of_notMem _ _ _ hi] at he
  rw [piecewise_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ (sizeR p)]
  have hn := abs_sub_le (minor I (Function.update (s.piecewise v w) i (v i))) (minor I (s.piecewise v w)) (minor I w)
  refine le_trans (mul_le_mul_of_nonneg_left hn (by positivity)) ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left he (by positivity)).trans (cell_row hu hv hw h i)) ih

theorem cell_minor (hu : 2 ≤ sizeR p) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : cell v hv = cell w hw) (I : Layer p) :
    sizeR p ^ 6 * |minor I v - minor I w| ≤ sizeR p ^ 2 := by
  have hm := cell_piece hu hv hw h I univ
  simp only [piecewise_univ, card_univ, Fintype.card_fin] at hm
  rw [sq]
  exact hm.trans (mul_le_mul_of_nonneg_right (sizeR_dim p) (sizeR_pos p).le)

variable [Fintype K] {B : K → Layer p}

theorem cell_bound (hu : 2 ≤ sizeR p) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (h : cell v hv = cell w hw) (hc : (Fintype.card K:ℝ) ≤ sizeR p ^ 2)
    (a : K → ℤˣ) : |calibratedSum B a v - calibratedSum B a w| ≤ 1/2 := by
  have hs := sizeR_pos p
  rw [calibratedSum_apply, calibratedSum_apply, ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [← mul_sub, abs_mul, abs_sgn, one_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hs 6)
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ => cell_minor hu hv hw h (B i)) ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ?_
  rw [← pow_add, show 6 = (2+2)+2 from rfl, pow_add _ (2+2) 2, mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (by nlinarith)

theorem choose_cell (R : Rates p r z L) (hB : Spaced B r)
    (hc : (Fintype.card K:ℝ) ≤ sizeR p ^ 2) (g : Grid p) :
    ∃ x : K → ℝ, L * ∑ i, (x i)^2 ≤ 2 ∧
      ∀ a : K → ℤˣ, |∑ i, sgn (a i) * x i| ≤ 1/2 →
      ∀ v : Fin p → Space p, ∀ hv : Orthonormal ℝ v, Far B z L v →
        cell v hv = g → |calibratedSum B a v| ≤ 1 := by
  by_cases he : ∃ v : Fin p → Space p, ∃ hv : Orthonormal ℝ v, Far B z L v ∧ cell v hv = g
  · obtain ⟨w,hw,hf,hg⟩ := he
    refine ⟨fun i => minor (B i) w, far_variance R hB hc hw hf, ?_⟩
    intro a ha v hv _ heq
    have hs : |calibratedSum B a w| ≤ 1/2 := by rwa [calibratedSum_apply]
    have ht : |calibratedSum B a v - calibratedSum B a w| ≤ 1/2 := cell_bound R.two hv hw (heq.trans hg.symm) hc a
    linarith [abs_sub_abs_le_abs_sub (calibratedSum B a v) (calibratedSum B a w)]
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro _ _ v hv hf hg
  exact False.elim (he ⟨v,hv,hf,hg⟩)

theorem finite_test (R : Rates p r z L) (hB : Spaced B r)
    (hc : (Fintype.card K:ℝ) ≤ sizeR p ^ 2) :
    ∃ x : Grid p → K → ℝ, (∀ g, L * ∑ i, (x g i)^2 ≤ 2) ∧
      ∀ a : K → ℤˣ, (∀ g, |∑ i, sgn (a i) * x g i| ≤ 1/2) →
        Calibrates p (calibratedSum B a) := by
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice (choose_cell R hB hc)
  refine ⟨x, fun g => (hx g).1, ?_⟩
  intro a ha
  apply calibrates_of_far R hB hc
  intro v hv hf
  exact (hx _).2 a (ha _) v hv hf rfl

end FedererMass
end

-- 9. Simultaneous calibrations by exponential moments

noncomputable section
namespace FedererMass
open Finset Real
open scoped Classical

variable {K G : Type} [Fintype K] [Fintype G]
variable {L : ℝ}

theorem int_units_two : (univ : Finset ℤˣ) = {1, -1} := by
  ext u
  simpa only [mem_univ, mem_insert, mem_singleton, true_iff] using Int.units_eq_one_or u

theorem signs_count : Fintype.card (ℤˣ) = 2 := by
  rw [← card_univ, int_units_two]
  decide

theorem one_sign (x : ℝ) :
    (∑ a : ℤˣ, exp (sgn a * x)) ≤ 2 * exp (x^2/2) := by
  rw [int_units_two, sum_pair (by decide : (1:ℤˣ) ≠ -1), sgn_one, sgn_neg_one, one_mul, neg_one_mul]
  have h := cosh_le_exp_half_sq x
  rw [cosh_eq] at h
  linarith

theorem sign_mgf (t : ℝ) (x : K → ℝ) :
    (∑ a : K → ℤˣ, exp (t * ∑ i, sgn (a i) * x i)) ≤
      (Fintype.card (K → ℤˣ):ℝ) * exp ((t^2/2) * ∑ i, (x i)^2) := by
  classical
  have he (a : K → ℤˣ) : exp (t * ∑ i, sgn (a i) * x i) = ∏ i, exp (sgn (a i) * (t * x i)) := by
    rw [mul_sum, exp_sum]
    exact prod_congr rfl fun i _ => by rw [mul_left_comm]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : K => ℤˣ) (fun i u => exp (sgn u * (t*x i)))]
  refine le_trans (prod_le_prod (fun i _ => sum_nonneg (fun j _ => (exp_pos _).le)) (fun i _ => one_sign (t*x i))) ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, signs_count, Nat.cast_pow, Nat.cast_ofNat, ← exp_sum, mul_sum]
  refine le_of_eq (congrArg (fun u => (2:ℝ)^Fintype.card K * exp u) ?_)
  exact sum_congr rfl fun i _ => by ring

theorem sign_bound {t : ℝ} (hL : 0 < L) (ht : t^2 = (L/4)^2)
    {x : K → ℝ} (hx : L * ∑ i, (x i)^2 ≤ 2) :
    (∑ a : K → ℤˣ, exp (t * ∑ i, sgn (a i) * x i)) ≤
      (Fintype.card (K → ℤˣ):ℝ) * exp (L/16) := by
  refine (sign_mgf t x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  rw [ht]
  nlinarith [mul_le_mul_of_nonneg_left hx hL.le]

def cost (L : ℝ) (x : K → ℝ) (a : K → ℤˣ) : ℝ :=
  exp ((L/4) * ∑ i, sgn (a i) * x i) + exp ((-(L/4)) * ∑ i, sgn (a i) * x i)

theorem cost_pos (x : K → ℝ) (a : K → ℤˣ) : 0 < cost L x a :=
  add_pos (exp_pos _) (exp_pos _)

theorem cost_sum (hL : 0 < L) {x : K → ℝ} (hx : L * ∑ i, (x i)^2 ≤ 2) :
    ∑ a, cost L x a ≤ 2 * ((Fintype.card (K → ℤˣ) : ℝ) * exp (L/16)) := by
  unfold cost
  rw [sum_add_distrib, two_mul]
  exact add_le_add (sign_bound hL rfl hx) (sign_bound hL (neg_sq _) hx)

theorem cost_small (hL : 0 < L) {x : K → ℝ} {a : K → ℤˣ}
    (h : cost L x a < exp (L/8)) : |∑ i, sgn (a i) * x i| ≤ 1/2 := by
  unfold cost at h
  have hu := exp_lt_exp.mp ((lt_add_of_pos_right _ (exp_pos _)).trans h)
  have hl := exp_lt_exp.mp ((lt_add_of_pos_left _ (exp_pos _)).trans h)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hL
    linarith
  apply le_of_mul_le_mul_left _ hL
  linarith

theorem joint_cost (hL : 0 < L) (hc : 4 * (Fintype.card G:ℝ) < exp (L/16))
    (x y : G → K → ℝ) (hx : ∀ g, L * ∑ i, (x g i)^2 ≤ 2)
    (hy : ∀ g, L * ∑ i, (y g i)^2 ≤ 2) :
    ∃ a : K → ℤˣ, (∑ g, (cost L (x g) a + cost L (y g) a)) < exp (L/8) := by
  let n : ℝ := Fintype.card (K → ℤˣ)
  have hn : 0 < n := by unfold n; positivity
  have h : (∑ a, ∑ g, (cost L (x g) a + cost L (y g) a)) < ∑ _a : K → ℤˣ, exp (L/8) := by
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul]
    refine lt_of_le_of_lt (b := ∑ _g : G, 4 * (n * exp (L/16))) (sum_le_sum ?_) ?_
    · intro g _
      rw [sum_add_distrib, show 4 * (n * exp (L/16)) = 2 * (n * exp (L/16)) + 2 * (n * exp (L/16)) by ring]
      exact add_le_add (cost_sum hL (hx g)) (cost_sum hL (hy g))
    rw [sum_const, card_univ, nsmul_eq_mul, show L/8 = L/16 + L/16 by ring, exp_add]
    change _ < n * _
    convert mul_lt_mul_of_pos_right hc (mul_pos hn (exp_pos (L/16))) using 1
    · rfl
    · ring
    ring
  obtain ⟨a,_,ha⟩ := exists_lt_of_sum_lt h
  exact ⟨a,ha⟩

theorem joint_signs (hL : 0 < L) (hc : 4 * (Fintype.card G:ℝ) < exp (L/16))
    (x y : G → K → ℝ) (hx : ∀ g, L * ∑ i, (x g i)^2 ≤ 2)
    (hy : ∀ g, L * ∑ i, (y g i)^2 ≤ 2) :
    ∃ a : K → ℤˣ, (∀ g, |∑ i, sgn (a i) * x g i| ≤ 1/2) ∧
      (∀ g, |∑ i, sgn (a i) * y g i| ≤ 1/2) := by
  obtain ⟨a,ha⟩ := joint_cost hL hc x y hx hy
  have ht (g : G) : cost L (x g) a + cost L (y g) a < exp (L/8) := by
    refine lt_of_le_of_lt ?_ ha
    exact single_le_sum (fun j _ => (add_pos (cost_pos (x j) a) (cost_pos (y j) a)).le) (mem_univ g)
  refine ⟨a, fun g => cost_small hL ?_, fun g => cost_small hL ?_⟩
  · exact lt_trans (lt_add_of_pos_right _ (cost_pos (y g) a)) (ht g)
  exact lt_trans (lt_add_of_pos_left _ (cost_pos (x g) a)) (ht g)

variable {p r z : ℕ}

theorem grid_exp (hp : 0 < p) (hL : 512 * (p:ℝ)^3 ≤ L) :
    4 * (Fintype.card (Grid p):ℝ) < exp (L/16) := by
  have h : 4 * (Fintype.card (Grid p):ℝ) ≤ 2^(2+16*p^3) := by
    rw [pow_add]
    rw [show (2:ℝ)^2=4 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast grid_card hp
  refine lt_of_le_of_lt (h.trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) _)) ?_
  rw [← exp_nat_mul, exp_lt_exp]
  push_cast
  have ht : (1:ℝ) ≤ p := by exact_mod_cast hp
  linarith [one_le_pow₀ ht (n:=3)]

theorem joint_calibration {B : K → Layer p} (R : Rates p r z L)
    (hp : 0 < p) (hL : 512 * (p:ℝ)^3 ≤ L)
    (hB : Spaced B r) (hc : (Fintype.card K:ℝ) ≤ sizeR p ^ 2) :
    ∃ a : K → ℤˣ, Calibrates p (calibratedSum B a) ∧
      Calibrates p (calibratedSum (opposite ∘ B) (fun i => orient (B i) * a i)) := by
  obtain ⟨x,hx,hfx⟩ := finite_test R hB hc
  obtain ⟨y,hy,hfy⟩ := finite_test R hB.opp hc
  let w (g : Grid p) (i : K) := sgn (orient (B i)) * y g i
  have hw (g : Grid p) : L * ∑ i, (w g i)^2 ≤ 2 := by
    simpa only [w, mul_pow, sq (sgn _), sgn_mul_self, one_mul] using hy g
  obtain ⟨a,ha,hb⟩ := joint_signs (lt_of_lt_of_le zero_lt_one R.scale) (grid_exp hp hL) x w hx hw
  refine ⟨a,hfx a ha,hfy _ ?_⟩
  intro g
  simp only [map_mul, mul_assoc]
  simpa only [w, mul_left_comm] using hb g

theorem layer_bound (S : Finset (Layer p)) : (Fintype.card S : ℝ) ≤ sizeR p ^ 2 := by
  have h : Fintype.card (Layer p) ≤ Fintype.card (Finset (Index p)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_finset, Fintype.card_fin, pow_add] at h
  rw [Fintype.card_coe, sizeR, sq]
  exact_mod_cast (card_le_univ S).trans h

end FedererMass
end

-- 10. A separated fiber, the numerical parameters and the disproof

noncomputable section
namespace FedererMass
open Finset Equiv OMA.S_mo_364707

variable {n k r p z : ℕ} {L : ℝ}

def Light (n b : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter (fun D => D.Nonempty ∧ D.card ≤ b)

def hit (D : Finset (Fin n)) (u : Signs n) : ℝ := 1 + sgn (parity D u)

def weight (D : Finset (Fin n)) (A : Fin k → Signs n) : ℝ :=
  ∏ j, hit D (A j)

theorem hit_nonneg (D : Finset (Fin n)) (u : Signs n) : 0 ≤ hit D u := by
  unfold hit
  linarith [(abs_le.mp (abs_sgn (parity D u)).le).1]

theorem hit_flip {D : Finset (Fin n)} {i : Fin n} (hi : i ∈ D) (u : Signs n) :
    hit D (flip i u) + hit D u = 2 := by
  unfold hit parity
  rw [← prod_erase_mul D _ hi, ← prod_erase_mul D u hi]
  have he := Finset.prod_congr (s₁ := D.erase i) rfl (fun j hj => flip_ne i u (mem_erase.mp hj).1)
  have hf : flip i u i = -1 * u i := congrArg (fun y => y * u i) (Pi.mulSingle_eq_same i (-1))
  rw [he, hf, map_mul, map_mul, map_mul, sgn_neg_one]
  ring

theorem hit_total {D : Finset (Fin n)} (h : D.Nonempty) :
    ∑ u, hit D u = (Fintype.card (Signs n):ℝ) := by
  obtain ⟨i,hi⟩ := h
  have he := sum_congr (s₁ := univ) rfl (fun u _ => hit_flip hi u)
  rw [sum_add_distrib, Equiv.sum_comp (flip i) (hit D), sum_const, card_univ, nsmul_eq_mul] at he
  linarith

theorem weight_nonneg (D : Finset (Fin n)) (A : Fin k → Signs n) : 0 ≤ weight D A :=
  prod_nonneg fun _ _ => hit_nonneg _ _

theorem weight_total {D : Finset (Fin n)} (h : D.Nonempty) (k : ℕ) :
    ∑ A : Fin k → Signs n, weight D A = (Fintype.card (Fin k → Signs n):ℝ) := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Signs n) (fun _ u => hit D u)]
  simp only [hit_total h, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

theorem avoid_masks (s : Finset (Finset (Fin n))) (h : ∀ D ∈ s, D.Nonempty)
    (hs : s.card < 2^k) :
    ∃ A : Fin k → Signs n, ∀ D ∈ s, ¬ ∀ j, parity D (A j) = 1 := by
  have hm : ∑ A : Fin k → Signs n, ∑ D ∈ s, weight D A < ∑ _A : Fin k → Signs n, (2:ℝ)^k := by
    rw [sum_comm]
    rw [sum_congr rfl (fun D hD => weight_total (h D hD) k)]
    rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hs) (by positivity)
  obtain ⟨A,_,ha⟩ := exists_lt_of_sum_lt hm
  refine ⟨A, ?_⟩
  intro D hD he
  have ht := lt_of_le_of_lt (single_le_sum (fun S _ => weight_nonneg S A) hD) ha
  simp [weight, hit, he, one_add_one_eq_two] at ht

theorem count_light (n b : ℕ) :
    ((Light n b).card:ℝ) * (1/16)^b ≤ (17/16:ℝ)^n := by
  have he := prod_one_add (f := fun _ : Fin n => (1/16:ℝ)) univ
  simp only [prod_const, card_univ, Fintype.card_fin, powerset_univ, show (1:ℝ)+1/16=17/16 by norm_num] at he
  rw [he]
  refine le_trans (b := ∑ D ∈ Light n b, (1/16:ℝ)^D.card) ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum ?_
  intro D hD
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hD).2.2

theorem light_lt (hr : 0 < r) (hp : p = 32*r) :
    (Light (p+p) (4*r)).card < 2^(24*r) := by
  have h : (17/16:ℝ)^64 < 2^24 * (1/16)^4 := by norm_num
  suffices ((Light (p+p) (4*r)).card:ℝ) < 2^(24*r) by exact_mod_cast this
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ (1/16)^(4*r) by positivity)
  refine lt_of_le_of_lt (count_light _ _) ?_
  rw [show p+p=64*r by omega, pow_mul, pow_mul 2 24 r, pow_mul _ 4 r, ← mul_pow]
  exact pow_lt_pow_left₀ h (by positivity) hr.ne'

def delta (I J : Layer p) := (I.val \ J.val) ∪ (J.val \ I.val)

theorem delta_disjoint (I J : Layer p) :
    Disjoint (I.val \ J.val) (J.val \ I.val) := by
  rw [disjoint_left]
  intro i hi hj
  exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1

theorem delta_card (I J : Layer p) :
    (delta I J).card = 2 * diff I J := by
  rw [delta, card_union_of_disjoint (delta_disjoint I J), two_mul]
  change diff J I + diff I J = _
  rw [diff_comm J I]

theorem delta_hit {I J : Layer p} {u : Signs (p+p)}
    (h : parity I.val u = parity J.val u) : parity (delta I J) u = 1 := by
  unfold parity at h ⊢
  rw [delta, prod_union (delta_disjoint I J)]
  rw [← prod_inter_mul_prod_sdiff I.val J.val u, ← prod_inter_mul_prod_sdiff J.val I.val u,
    inter_comm J.val, mul_right_inj] at h
  rw [h]
  rcases Int.units_eq_one_or (∏ i ∈ J.val \ I.val, u i) with he | he
  · rw [he, mul_one]
  rw [he, neg_mul_neg, mul_one]

theorem separated (hr : 0 < r) (hp : p = 32*r) :
    ∃ A : Fin (24*r) → Signs (p+p), ∀ t : Signs (24*r),
      Spaced (fun I : fiber A t => I.val) r := by
  obtain ⟨A,hA⟩ := avoid_masks _ (fun _ hD => (mem_filter.mp hD).2.1) (light_lt hr hp)
  refine ⟨A, ?_⟩
  intro t I J hne
  by_contra! hlt
  have hn : diff I.val J.val ≠ 0 := fun h => hne (Subtype.ext (diff_eq_zero_iff.mp h).symm)
  have hd : delta I.val J.val ∈ Light (p+p) (4*r) := by
    refine mem_filter.mpr ⟨mem_univ _, card_pos.mp ?_, ?_⟩
    · rw [delta_card]
      omega
    rw [delta_card]
    omega
  apply hA _ hd
  intro j
  apply delta_hit
  exact congrFun (((mem_fiber A t I.val).mp I.prop).trans ((mem_fiber A t J.val).mp J.prop).symm) j

theorem layer_card (p : ℕ) : Fintype.card (Layer p) = p.centralBinom := by
  rw [← Nat.card_eq_fintype_card, Layer, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.centralBinom, two_mul]

theorem layer_large (hr : 0 < r) (hp : p = 32*r) :
    Fintype.card (Signs (24*r)) * 2^p < Fintype.card (Layer p) := by
  have hs : p ≤ 2^(8*r) := by
    rw [hp]
    refine le_trans (Nat.mul_le_mul_left 32 Nat.lt_two_pow_self.le) ?_
    rw [show 32=2^5 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [layer_card, Fintype.card_fun, signs_count, Fintype.card_fin, ← pow_add]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
  refine lt_of_le_of_lt ?_ (Nat.four_pow_lt_mul_centralBinom p (by omega))
  refine le_trans (Nat.mul_le_mul_right _ hs) ?_
  rw [← pow_add, show 8*r + (24*r+p) = 2*p by omega, pow_mul]
  exact le_rfl

theorem large_code (hr : 0 < r) (hp : p = 32*r) :
    ∃ (A : Fin (24*r) → Signs (p+p)) (t : Signs (24*r)),
      (2:ℝ)^p < (fiber A t).card ∧ Spaced (fun I : fiber A t => I.val) r := by
  obtain ⟨A,hA⟩ := separated hr hp
  obtain ⟨t,ht⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (syndrome A) (layer_large hr hp)
  refine ⟨A,t,?_,hA t⟩
  have he : fiber A t = univ.filter (fun I => syndrome A I = t) := by ext; simp
  rw [he]
  exact_mod_cast ht

theorem rates_disproof (R : Rates p r z L) (hp : p = 32*r) (hL : 512 * (p:ℝ)^3 ≤ L) :
    ¬ ProductClaim := by
  have h : 0 < p := by have := R.rpos; omega
  let : NeZero p := ⟨h.ne'⟩
  obtain ⟨A,t,hc,hs⟩ := large_code R.rpos hp
  obtain ⟨a,ha,hb⟩ := joint_calibration R h hL hs (layer_bound _)
  refine criterion (axis p) (axis p).orthonormal A t a hc _ _ ha hb ?_ ?_
  · exact calibratedSum_axis (hs.inj R.rpos) a
  exact calibratedSum_axis (hs.opp.inj R.rpos) _

theorem parameters {m : ℕ} (hp : p = 2^271) (hr : r = 2^266)
    (hz : z = 2^128) (hm : m = 1024) :
    Rates p r z ((2:ℝ)^m) ∧ p = 32*r ∧ 512 * (p:ℝ)^3 ≤ (2:ℝ)^m := by
  have he : p = 32*r := by rw [hp, hr]; decide
  have hu : 2*z^2 ≤ p := by rw [hz, hp]; decide
  have hs : m*z*z ≤ p := by rw [hm, hz, hp]; decide
  have hL : 512 * p^3 ≤ 2^m := by
    rw [hp, show (512:ℕ)=2^9 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [hm]; decide)
  refine ⟨?_,he,by exact_mod_cast hL⟩
  refine ⟨by rw [hz]; positivity, by rw [hr]; positivity, ?_, ?_, one_le_pow₀ (by norm_num), ?_⟩
  · exact le_trans (by exact_mod_cast hu) (sizeR_dim p)
  · rw [sizeR, hz, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by rw [he]; omega)
  rw [sizeR, ← pow_mul, ← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by norm_num) hs

theorem product_fails : ¬ ProductClaim := by
  obtain ⟨R,hp,hL⟩ := parameters (p:=2^271) (r:=2^266) (z:=2^128) (m:=1024) rfl rfl rfl rfl
  exact rates_disproof R hp hL

end FedererMass
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364707.main) := by
  exact FedererMass.product_fails
