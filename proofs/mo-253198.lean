import OMAStatements.S_mo_253198
import Mathlib

-- Source: https://mathoverflow.net/questions/253198
-- Credit: @Andyi955
-- Normalize the constant part to a projection. The row-sum norm bounds
-- both the resolvent and its derivative, with no entrywise series.
namespace OMA.Mo253198
open Matrix
open scoped Matrix.Norms.Operator

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

private lemma char (A : M n) (t : ℝ) :
    A.charpoly.eval t = (t • (1 : M n) - A).det := by
  rw [eval_charpoly, ← Algebra.algebraMap_eq_smul_one]
  rfl

private lemma row (A : M n) (i : Fin n) : |∑ j, A i j| ≤ ‖A‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have e := Finset.le_sup (f := fun k => ∑ j, ‖A k j‖₊) (Finset.mem_univ i)
  rw [linfty_opNorm_def]
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr e)

private noncomputable def av : M n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (n:ℝ)⁻¹ * ∑ i, ∑ j, A i j
      map_add' := by intros; simp [Finset.sum_add_distrib,mul_add]
      map_smul' := by intros; simp [← Finset.mul_sum,mul_left_comm] }

private lemma bound (hn : 0 < (n:ℝ)) (A : M n) : |av A| ≤ ‖A‖ := by
  change |(n:ℝ)⁻¹ * ∑ i, ∑ j, A i j| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => row A i

private noncomputable def meanProj (n : ℕ) : M n := Matrix.of (fun _ _ => (n:ℝ)⁻¹)

private lemma rankOne (A : M n) : (1 - A * meanProj n).det = 1 - av A := by
  let U : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ => ∑ j, A i j
  let V : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ => (n:ℝ)⁻¹
  have e : A * meanProj n = U * V := by
    ext i j
    simp [U,V,meanProj,Matrix.mul_apply,Finset.sum_mul]
  rw [e,det_one_sub_mul_comm,det_unique]
  change _ = 1 - (n:ℝ)⁻¹ * ∑ i, ∑ j, A i j
  simp [U,V,Matrix.mul_apply,Finset.mul_sum]

-- On [3/5,7/5], tR = I + ER implies ‖R‖ ≤ 30/13.
private lemma solve (hn : 0 < (n:ℝ)) (E : M n) (he : ‖E‖ ≤ 1/6) :
    ∃ t : ℝ, 3/5 ≤ t ∧ av (resolvent E t) = 1 ∧
      0 < av (resolvent E t ^ 2) ∧
      (∀ i, 0 < ∑ j, resolvent E t i j) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp hn)
  let R := resolvent (R := ℝ) E
  have mem (t : ℝ) (ht : 1/6 < t) : t ∈ resolventSet ℝ E :=
    spectrum.mem_resolventSet_of_norm_lt (by rw [Real.norm_eq_abs,abs_of_pos (by linarith)];linarith)
  have eq (t : ℝ) (ht : 3/5 ≤ t) : t • R t = 1 + E * R t := by
    have h : (algebraMap ℝ (M n) t - E) * R t = 1 :=
      Ring.mul_inverse_cancel _ (mem t (by linarith))
    rwa [Algebra.algebraMap_eq_smul_one,sub_mul,smul_mul_assoc,Matrix.one_mul,sub_eq_iff_eq_add] at h
  have small (t : ℝ) (ht : 3/5 ≤ t) : ‖R t‖ ≤ 30/13 := by
    have e := norm_add_le (1 : M n) (E * R t)
    rw [← eq t ht,norm_smul,norm_one,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t)] at e
    nlinarith [norm_mul_le E (R t),norm_nonneg (R t)]
  have av1 : av (1 : M n) = 1 := by
    change (n:ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (1 : M n) i j = 1
    simp [Matrix.one_apply,hn.ne']
  have approx (t : ℝ) (ht : 3/5 ≤ t) : |t * av (R t) - 1| ≤ 5/13 := by
    have e := congrArg av (eq t ht)
    rw [map_smul,smul_eq_mul,map_add,av1] at e
    rw [e,add_sub_cancel_left]
    exact (bound hn _).trans ((norm_mul_le _ _).trans
      ((mul_le_mul he (small _ ht) (norm_nonneg _) (by norm_num)).trans (by norm_num)))
  have ct : ContinuousOn (fun t => av (R t)) (Set.Icc (3/5:ℝ) (7/5)) :=
    fun t ht => (av.continuous.continuousAt.comp
      (spectrum.hasDerivAt_resolvent_const_left (mem t (by linarith [ht.1]))).continuousAt).continuousWithinAt
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc' (by norm_num) ct
    (show (1:ℝ) ∈ Set.Icc (av (R (7/5))) (av (R (3/5))) from
      ⟨by linarith [(abs_le.mp (approx (7/5) (by norm_num))).2],
       by linarith [(abs_le.mp (approx (3/5) le_rfl)).1]⟩)
  change av (R t) = 1 at h
  refine ⟨t,ht.1,h,?_,?_⟩
  · have er : t • R t ^ 2 = R t + E * R t ^ 2 := by
      rw [sq,← smul_mul_assoc,eq t ht.1,add_mul,Matrix.one_mul,Matrix.mul_assoc]
    have e := congrArg av er
    rw [map_smul,smul_eq_mul,map_add,h] at e
    have le : |av (E * R t ^ 2)| ≤ 1/6 * (30/13)^2 := by
      apply (bound hn _).trans
      apply (norm_mul_le _ _).trans
      apply mul_le_mul he _ (norm_nonneg _) (by norm_num)
      exact (norm_pow_le _ _).trans (by gcongr; exact small t ht.1)
    change 0 < av (R t ^ 2)
    exact pos_of_mul_pos_right (by linarith [(abs_le.mp le).1] : 0 < t * av (R t ^ 2)) (by linarith [ht.1])
  · intro i
    have le : |∑ j, (E * R t) i j| ≤ 5/13 :=
      (row _ _).trans ((norm_mul_le _ _).trans
        ((mul_le_mul he (small _ ht.1) (norm_nonneg _) (by norm_num)).trans (by norm_num)))
    have e := congrArg (fun A : M n => ∑ j, A i j) (eq t ht.1)
    simp [Finset.sum_add_distrib,Matrix.one_apply,← Finset.mul_sum] at e
    change 0 < ∑ j, R t i j
    exact pos_of_mul_pos_right (by linarith [(abs_le.mp le).1] : 0 < t * ∑ j, R t i j) (by linarith [ht.1])

end OMA.Mo253198

open Matrix OMA.Mo253198
open scoped Matrix.Norms.Operator Topology

theorem OMA.solution : type_of% @OMA.S_mo_253198.main := by
  intro n hn L c hc hL
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let a := (n:ℝ) * c
  have ha : a ≠ 0 := mul_ne_zero hn'.ne' hc
  let E := a⁻¹ • L - meanProj n
  have rows (i : Fin n) : ∑ j, |E i j| ≤ 1/6 := by
    have h (j) : E i j = a⁻¹ * (L i j - c) := by
      simp only [E, meanProj, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,smul_eq_mul,a]
      field_simp
    simp_rw [h,abs_mul]
    rw [← Finset.mul_sum,abs_inv,show a = (n:ℝ) * c from rfl,abs_mul,abs_of_pos hn',inv_mul_le_iff₀ (by positivity)]
    have hi := hL i
    rw [one_div,inv_mul_le_iff₀ hn'] at hi
    linarith
  have he : ‖E‖ ≤ 1/6 := by
    rw [linfty_opNorm_def]
    change _ ≤ ((⟨1/6,by norm_num⟩ : NNReal) : ℝ)
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    change ((∑ j, ‖E i j‖₊ : NNReal) : ℝ) ≤ (1:ℝ)/6
    simpa [NNReal.coe_sum,Real.norm_eq_abs] using rows i
  have form : L = a • (E + meanProj n) := by simp [E,smul_smul,ha]
  let R := resolvent (R := ℝ) E
  have mem (x : ℝ) (hx : 1/6 < x) : x ∈ resolventSet ℝ E :=
    spectrum.mem_resolventSet_of_norm_lt (by rw [Real.norm_eq_abs,abs_of_pos (by linarith)];linarith)
  have inv (x : ℝ) (hx : 1/6 < x) : (x • (1 : M n) - E) * R x = 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Ring.mul_inverse_cancel _ (mem x hx)
  have factor (x : ℝ) (hx : 1/6 < x) :
      L.charpoly.eval (a*x) = a^n * E.charpoly.eval x * (1 - av (R x)) := by
    have mat : (a*x) • (1 : M n) - L =
        a • ((x • (1 : M n) - E) * (1 - R x * meanProj n)) := by
      rw [mul_sub, Matrix.mul_one,← Matrix.mul_assoc, inv x hx,Matrix.one_mul,
        sub_sub,form,smul_sub,smul_smul]
    rw [char,char,mat,Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,rankOne,mul_assoc]
  obtain ⟨t,ht,h,hd,hv⟩ := solve hn' E he
  have ht' : 1/6 < t := by linarith
  have root : L.charpoly.IsRoot (a*t) := by
    rw [Polynomial.IsRoot,factor _ ht',h,sub_self,mul_zero]
  refine ⟨a*t,root,?_,fun h => mul_pos (mul_pos hn' h) (by linarith),R t *ᵥ (fun _ => 1),?_,?_⟩
  · have e : E.charpoly.eval t ≠ 0 := by
      rw [char,← Algebra.algebraMap_eq_smul_one]
      exact ((isUnit_iff_isUnit_det _).mp (mem t ht')).ne_zero
    have diff : L.charpoly.derivative.eval (a*t) ≠ 0 := by
      have d : HasDerivAt (fun x => 1 - av (R x)) (av (R t ^ 2)) t := by
        have u :=
          (av.hasFDerivAt.comp_hasDerivAt t
            (spectrum.hasDerivAt_resolvent_const_left (mem t ht'))).const_sub (1:ℝ)
        refine u.congr_deriv ?_
        exact (congrArg Neg.neg (map_neg av (R t ^ 2))).trans (neg_neg _)
      have dr := ((E.charpoly.hasDerivAt t).const_mul (a^n)).fun_mul d
      have dl : HasDerivAt (fun x => L.charpoly.eval (a*x)) (L.charpoly.derivative.eval (a*t) * a) t := by
        simpa [Function.comp_def] using (L.charpoly.hasDerivAt (a*t)).comp t ((hasDerivAt_id t).const_mul a)
      have z := dl.unique (dr.congr_of_eventuallyEq (Filter.eventually_of_mem (lt_mem_nhds ht') factor))
      rw [h,sub_self,mul_zero,zero_add] at z
      exact left_ne_zero_of_mul (z.symm ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) e) hd.ne')
    have pos := (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic L).ne_zero).mpr root
    by_contra ne
    exact diff (Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity
      (show 1 < L.charpoly.rootMultiplicity (a*t) by omega))
  · intro i
    simpa [Matrix.mulVec,dotProduct] using hv i
  · let v := R t *ᵥ (fun _ => 1)
    have jv : meanProj n *ᵥ v = (fun _ => 1) := by
      ext i
      change (n:ℝ)⁻¹ * ∑ i, ∑ j, R t i j = 1 at h
      simpa [meanProj,v,Matrix.mulVec,dotProduct,← Finset.mul_sum] using h
    have ev : t • v - E *ᵥ v = (fun _ => 1) := by
      have z := congrArg (fun A : M n => A *ᵥ (fun _ => (1:ℝ))) (inv t ht')
      simpa [v,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec] using z
    change L *ᵥ v = (a*t) • v
    rw [form,Matrix.smul_mulVec,Matrix.add_mulVec,jv,← ev,add_sub_cancel,smul_smul]
