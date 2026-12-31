import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Shared.Grid.Vandermonde
section
section
noncomputable section
namespace OAT.Grid
open Finset Matrix Polynomial
open MatrixApprox
variable {ι R K:Type*} {n:ℕ}
section Vander
variable [CommSemiring R] (z:ι→ R)
public def vander (n:ℕ) (z:ι→ R):Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j:ℕ)
theorem vander_apply (i:ι) (j:Fin n):vander n z i j = z i ^ (j:ℕ):= rfl
theorem vander_mulVec_coeff {p:R[X]} (hp:p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i):= by
  ext i
  rw [eval_eq_sum_range' hp,← Fin.sum_univ_eq_sum_range]
  simp only [mulVec,dotProduct,vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _
end Vander
theorem vander_eq_rectVandermonde [CommRing R] (n:ℕ) (z:ι→ R) :
    vander n z = rectVandermonde z 1 n:= by
  ext; simp [vander_apply,rectVandermonde_apply]
theorem vander_eq_vandermonde [CommRing R] (z:Fin n→ R) :
    vander n z = vandermonde z:= rfl
section Interp
variable [Field K] [Fintype ι] {z:ι→ K}
open Classical in
public def lagrange (n:ℕ) (z:ι→ K):Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j
theorem lagrange_apply [DecidableEq ι] (j:Fin n) (i:ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j:= by
  unfold lagrange
  rw [of_apply]
  congr!
theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc:Fintype.card ι ≤ n)
    (hz:Function.Injective z) :
    vander n z * lagrange n z = 1:= by
  ext i j
  simp only [Matrix.mul_apply,lagrange_apply,Matrix.one_apply]
  have hd:(Lagrange.basis univ z j).natDegree < n:= by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j),card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)
theorem lagrange_mulVec [DecidableEq ι] (r:ι→ K) :
    lagrange n z *ᵥ r = fun j:Fin n => (Lagrange.interpolate univ z r).coeff j:= by
  ext j
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,
    mulVec,dotProduct,lagrange_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _
theorem lagrange_mulVec_eval (hz:Function.Injective z)
    {p:K[X]} (hp:p.degree < Fintype.card ι) :
    lagrange n z *ᵥ (fun i => p.eval (z i)) = fun j:Fin n => p.coeff j:= by
  classical
  simp only [lagrange_mulVec,← Lagrange.eq_interpolate hz.injOn (by rwa [card_univ])]
theorem lagrange_mul_vander_of_le [DecidableEq (Fin n)] (hc:n ≤ Fintype.card ι)
    (hz:Function.Injective z) :
    lagrange n z * vander n z = 1:= by
  ext i j
  have hd:(X ^ (j:ℕ):K[X]).degree < Fintype.card ι:= by
    rw [degree_X_pow]
    exact_mod_cast j.isLt.trans_le hc
  simpa only [mulVec,dotProduct,eval_X_pow,coeff_X_pow,Matrix.mul_apply,vander_apply,
    Matrix.one_apply,Fin.val_inj] using congrFun (lagrange_mulVec_eval (n:= n) hz hd) i
public def vanderCoord (hc:Fintype.card ι = n) (hz:Function.Injective z) :
    Coord ι (Fin n) K where
  mat:= vander n z
  inv:= lagrange n z
  mat_inv:= vander_mul_lagrange_of_le hc.le hz
  inv_mat:= lagrange_mul_vander_of_le hc.ge hz
end Interp
theorem vandermonde_inv_eq_lagrange [Field K] {z:Fin n→ K}
    (hz:Function.Injective z):(vandermonde z)⁻¹ = lagrange n z :=
  inv_eq_right_inv (vander_mul_lagrange_of_le (Fintype.card_fin n).le hz)
section Abv
variable [Field K] {v:AbsoluteValue K ℝ} {c:ℝ}
  (hsub:∀ x y,v (x - y) ≤ c * max (v x) (v y))
include hsub
private theorem c_nonneg:0 ≤ c:= by
  have:1 ≤ c:= by simpa using hsub 1 0
  exact zero_le_one.trans this
private theorem bound_divisor_mul (x y:K) {p:K[X]} {M:ℝ}
    (hp:∀ k,v (p.coeff k) ≤ M) (k:ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M:= by
  rw [Lagrange.basisDivisor,mul_assoc,sub_mul,coeff_C_mul,coeff_sub,coeff_C_mul,
    map_mul,map_inv₀,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM:= (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM,one_mul,map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k
theorem abv_basis_coeff [DecidableEq ι] (s:Finset ι) (z:ι→ K) (i:ι) (k:ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i,((v (z i - z p))⁻¹ * c * max 1 (v (z p))):= by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat,prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _
theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z:ι→ K) (j:Fin n) (i:ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i,((v (z i - z p))⁻¹ * c * max 1 (v (z p))):= by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _
open Real (exp)
theorem abv_lagrange_le_exp [Fintype ι] {z:ι→ K} {C h b:ℝ}
    (hc:c ≤ exp C)
    (hh:0 ≤ h) (hv:∀ i,v (z i) ≤ exp h)
    (hs:∀ i i',i ≠ i'→ exp (-b) ≤ v (z i - z i'))
    (j:Fin n) (i:ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1:ℝ) * (C + h + b)):= by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard:(Fintype.card ι - 1:ℝ) = (univ.erase i).card:= by
    rw [card_erase_of_mem (mem_univ i),card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),Nat.cast_one]
  rw [hcard,Real.exp_nat_mul,← prod_const]
  have c0:= c_nonneg hsub
  apply prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb:(v (z i - z p))⁻¹ ≤ exp b:= by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b,← add_assoc,Real.exp_add,Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)
end Abv
open Real (exp)
section Norm
variable [NormedField K] {z:ι→ K} {h:ℝ}
theorem small_vander (hh:0 ≤ h) (hv:∀ i,‖z i‖ ≤ exp h) :
    MatSmall (n * h) (vander n z):= by
  intro i j
  rw [vander_apply,norm_pow,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hv i) _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hh) j.isLt.le)
public structure Tame (h:ℝ) (z:ι→ K):Prop where
  nonneg:0 ≤ h
  norm_le (i:ι):‖z i‖ ≤ exp h
  sep (i i':ι):i ≠ i'→ exp (-h) ≤ ‖z i - z i'‖
theorem Tame.injective (hz:Tame h z):Function.Injective z:= by
  intro i i' he
  by_contra hne
  have:= (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this
theorem Tame.mono (hz:Tame h z) {h':ℝ} (le:h ≤ h'):Tame h' z where
  nonneg:= hz.nonneg.trans le
  norm_le i:= (hz.norm_le i).trans (Real.exp_le_exp.mpr le)
  sep i j hij:= (Real.exp_le_exp.mpr (neg_le_neg le)).trans (hz.sep i j hij)
theorem Tame.small_vander (hz:Tame h z) :
    MatSmall (n * h) (vander n z) :=
  Grid.small_vander hz.nonneg hz.norm_le
variable [Fintype ι]
theorem Tame.small_lagrange (hz:Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z):= by
  have hsub:∀ x y:K,‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖:= by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc:2 ≤ exp 1:= (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v:= NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]
theorem Tame.small_coord (hz:Tame h z) (hc:Fintype.card ι = n) :
    (vanderCoord hc hz.injective).Small (n * (2 * h + 1)):= by
  subst n
  refine ⟨fun i j => (hz.small_vander i j).trans (Real.exp_le_exp.mpr ?_),hz.small_lagrange⟩
  exact mul_le_mul_of_nonneg_left (by linarith [hz.nonneg]) (by positivity)
theorem small_vandermonde_inv {z:Fin n→ K} (hz:Tame h z) :
    MatSmall (n * (2 * h + 1)) (vandermonde z)⁻¹:= by
  rw [vandermonde_inv_eq_lagrange hz.injective]
  exact (hz.small_coord (Fintype.card_fin n)).2
end Norm
end OAT.Grid
end
end
end

-- Shared.MvPolynomial.Hasse
section
section
noncomputable section
variable {σ:Type*}
namespace Finsupp
theorem induction_add_single_one {motive:(σ →₀ ℕ)→ Prop}
    (n:σ →₀ ℕ) (zero:motive 0)
    (add_single:∀ n i,motive n→ motive (n + single i 1)):motive n:= by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add,← add_assoc]
      exact add_single _ _ hm
public def choose (n k:σ →₀ ℕ):ℕ:= k.prod fun i => (n i).choose
variable (n k:σ →₀ ℕ)
theorem choose_of_support_subset {s:Finset σ} (h:k.support ⊆ s) :
    n.choose k = ∏ i ∈ s,(n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _
theorem choose_fintype [Fintype σ]:n.choose k = ∏ i,(n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)
@[simp] theorem choose_zero_right:n.choose 0 = 1:= by simp [choose]
@[simp] theorem choose_self:n.choose n = 1:= by simp [choose,prod]
theorem choose_single (i:σ) (m:ℕ):n.choose (single i m) = (n i).choose m:= by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp
variable {n k}
theorem choose_ne_zero_iff:n.choose k ≠ 0 ↔ k ≤ n:= by
  simp only [choose,prod,Finset.prod_ne_zero_iff,mem_support_iff,Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_,fun h i _ => h i⟩
  by_cases hi:k i = 0
  · simp [hi]
  exact h i hi
@[simp] theorem choose_eq_zero_iff:n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)
theorem choose_symm (h:k ≤ n):n.choose (n - k) = n.choose k:= by
  rw [choose_of_support_subset _ _ support_tsub,choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)
theorem choose_symm_add:(n + k).choose n = (n + k).choose k:= by
  rw [← choose_symm (show k ≤ n + k from le_add_self),add_tsub_cancel_right]
theorem choose_mul {s:σ →₀ ℕ} (hs:s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s):= by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs),choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply,tsub_apply,Nat.choose_mul (hs i)]
variable (n k)
theorem choose_le_two_pow:n.choose k ≤ 2 ^ n.degree:= by
  by_cases h:k ≤ n
  · rw [degree_apply,← Finset.prod_pow_eq_pow_sum,choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]
theorem choose_add_single (i:σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)):= by
  classical
  let s:= insert i k.support
  have hi:i ∈ s:= Finset.mem_insert_self ..
  have hk:k.support ⊆ s:= Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk,← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk,← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk),← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i,((n + single i 1:σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i,(n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i,(n x).choose ((k - single i 1:σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i,(n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply,tsub_apply,single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h),add_mul,add_comm]
end Finsupp
namespace MvPolynomial
variable {R S:Type*} [CommSemiring R] [CommSemiring S]
variable (k n:σ →₀ ℕ) (p q:MvPolynomial σ R)
public def hasseSeries:MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i
@[simp] theorem hasseSeries_C (a:R) :
    hasseSeries (C a:MvPolynomial σ R) = C (C a):= aeval_C ..
@[simp] theorem hasseSeries_X (i:σ) :
    hasseSeries (X i:MvPolynomial σ R) = C (X i) + X i:= aeval_X ..
public def hasse (k:σ →₀ ℕ):MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap
@[simp] theorem coeff_hasseSeries:coeff k (hasseSeries p) = hasse k p:= rfl
@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0:= mem_support_iff
theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,hasse ij.1 p * hasse ij.2 q:= by
  rw [← coeff_hasseSeries,map_mul,coeff_mul_apply]
  rfl
theorem hasse_C [DecidableEq σ] (a:R) :
    hasse k (C a) = if k = 0 then C a else 0:= by
  simp only [← coeff_hasseSeries,hasseSeries_C,coeff_C,eq_comm]
theorem hasse_X_mul (i:σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p:= by
  classical
  rw [← coeff_hasseSeries,map_mul,hasseSeries_X,add_mul,coeff_add_apply,coeff_C_mul_apply,coeff_X_mul_apply]
  simp only [coeff_hasseSeries,Finsupp.mem_support_iff,Ne,ite_not]
theorem hasse_mul_X (i:σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p:= by
  rw [mul_comm,hasse_X_mul,mul_comm]
theorem hasse_monomial (a:R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a):= by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply,hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa),Nat.cast_zero,zero_mul,map_zero]
  | add_single n i ih =>
    rw [monomial_add_single,pow_one,hasse_mul_X,ih,ih,Finsupp.choose_add_single,
      Nat.cast_add,add_mul,map_add]
    congr 1
    · by_cases h:k ≤ n
      · rw [← tsub_add_eq_add_tsub h,monomial_add_single,pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
theorem hasse_monomial_eq_zero {k n:σ →₀ ℕ} (h:¬ k ≤ n) (a:R) :
    hasse k (monomial n a) = 0:= by simp [hasse_monomial,Finsupp.choose_eq_zero_iff.mpr h]
theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p:= by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h:k ≤ m
    · rw [hasse_monomial,coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm:m ≠ n + k:= by rintro rfl; exact h le_add_self
    rw [if_neg hm,hasse_monomial_eq_zero h,coeff_zero_apply,mul_zero]
  | add p q hp hq =>
    rw [map_add,coeff_add_apply,hp,hq,coeff_add_apply,mul_add]
@[simp] theorem constantCoeff_hasse:constantCoeff (hasse k p) = coeff k p:= by
  simp [constantCoeff_eq,coeff_hasse]
@[simp] theorem hasse_zero_apply:hasse 0 p = p:= by ext; simp [coeff_hasse]
theorem hasse_zero:hasse 0 = (LinearMap.id:MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply
theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p:= by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse,coeff_hasse,coeff_smul_apply,coeff_hasse,nsmul_eq_mul,← mul_assoc,← mul_assoc,
    ← Nat.cast_mul,← Nat.cast_mul,add_assoc,mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self,← add_assoc,add_tsub_cancel_right,add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]
theorem hasse_comm:hasse k (hasse n p) = hasse n (hasse k p):= by
  rw [hasse_hasse,hasse_hasse,add_comm k n,Finsupp.choose_symm_add]
theorem hasse_map (f:R →+* S) :
    hasse k (map f p) = map f (hasse k p):= by
  ext; simp [coeff_hasse,coeff_map_apply]
theorem hasseSeries_map (f:R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p):= by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries,hasse_map,coeff_map_apply,coeff_hasseSeries]
section Support
variable {k n p}
theorem mem_support_of_mem_support_hasse (h:n ∈ (hasse k p).support) :
    n + k ∈ p.support:= by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)
theorem exists_le_of_hasse_ne_zero (h:hasse k p ≠ 0):∃ n ∈ p.support,k ≤ n:= by
  obtain ⟨n,hn⟩:= support_nonempty.mpr h
  exact ⟨_,mem_support_of_mem_support_hasse hn,le_add_self⟩
theorem degree_le_of_hasse_ne_zero (h:hasse k p ≠ 0):k.degree ≤ p.totalDegree:= by
  obtain ⟨n,hn⟩:= support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree:= by rw [map_add]; exact le_add_self
    _ ≤ _:= le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem hasse_eq_zero_of_lt (h:p.totalDegree < k.degree):hasse k p = 0:= by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)
variable (k p)
theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree:= by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem degreeOf_hasse_le (i:σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))
theorem support_subset_support_hasseSeries:p.support ⊆ (hasseSeries p).support:= by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h,map_zero])
@[simp] theorem totalDegree_hasseSeries:(hasseSeries p).totalDegree = p.totalDegree:= by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)
end Support
section Taylor
theorem eval₂Hom_hasseSeries (f:R →+* S) (a b:σ→ S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p:= by
  have:(eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b):= by ext:2 <;> simp
  exact RingHom.congr_fun this p
theorem eval₂Hom_add_vars (f:R →+* S) (a b:σ→ S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support,eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n:= by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum,map_sum]
  simp only [eval₂Hom_monomial,coeff_hasseSeries]
theorem eval_add_vars (a b:σ→ R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support,eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b
theorem aeval_add_vars [Algebra R S] (a b:σ→ S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support,aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b
theorem bind₁_add {τ:Type*} (a b:σ→ MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support,bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b
theorem bind₁_X_add (b:σ→ MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support,hasse k p * k.prod fun i n => b i ^ n:= by
  rw [bind₁_add,bind₁_X_left]; rfl
end Taylor
section Translate
public def translate (a:σ→ R):MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i
variable (a b:σ→ R)
@[simp] theorem translate_X (i:σ):translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..
@[simp] theorem translate_C (c:R):translate a (C c) = C c:= bind₁_C_right ..
@[simp] theorem translate_zero :
    translate (0:σ→ R) = AlgHom.id R _:= by ext; simp
theorem translate_add:translate (a + b) = (translate a).comp (translate b):= by
  ext; simp [add_left_comm,add_assoc]
theorem translate_translate:translate a (translate b p) = translate (a + b) p:= by
  rw [translate_add]; rfl
theorem eval₂Hom_translate (f:R →+* S) (b:σ→ S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p:= by
  rw [translate,eval₂Hom_bind₁]
  simp
  rfl
theorem eval_translate:eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b
theorem map_translate (f:R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p):= by
  simp [translate,map_bind₁,Function.comp]
theorem translate_eq_map_eval:translate a p = map (eval a) (hasseSeries p):= by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
theorem coeff_translate:coeff k (translate a p) = eval a (hasse k p):= by
  rw [translate_eq_map_eval,coeff_map_apply,coeff_hasseSeries]
@[simp] theorem constantCoeff_translate:constantCoeff (translate a p) = eval a p:= by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate,hasse_zero_apply]
theorem hasse_translate:hasse k (translate a p) = translate a (hasse k p):= by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse,coeff_translate,coeff_translate,hasse_hasse,map_nsmul,nsmul_eq_mul]
theorem translate_eq_sum:translate a p =
    ∑ k ∈ (hasseSeries p).support,(k.prod fun i n => a i ^ n) • hasse k p:= by
  rw [translate,show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm,bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul,Finsupp.prod,map_prod,map_pow,Function.comp_apply]
    exact mul_comm ..
theorem coeff_translate_monomial (c:R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j:= by
  rw [coeff_translate,hasse_monomial,eval_monomial]
theorem support_translate_subset:(translate a p).support ⊆ (hasseSeries p).support:= by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h,map_zero])
theorem totalDegree_translate_le:(translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)
end Translate
end MvPolynomial
end
end
end

-- Shared.PolyAction.Bounds
section
section
noncomputable section
namespace OAT.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ υ I J:Type*} {R:Type*} {d:ℕ} {B:ℝ}
section Graded
variable [CommSemiring R]
lemma coeff_monoEval_graded (P:(τ →₀ ℕ)→ R→ Prop)
    (zero:∀ m,P m 0) (one:P 0 1)
    (add:∀ {m a b},P m a→ P m b→ P m (a + b))
    (mul:∀ {m n a b},P m a→ P n b→ P (m + n) (a * b))
    {f:τ→ MvPolynomial σ R}
    (hf:∀ i n,P (Finsupp.single i 1) (coeff n (f i)))
    (m:τ →₀ ℕ) (n:σ →₀ ℕ):P m (coeff n (monoEval m f)):= by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero,coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add,monoEval_single,pow_one,coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))
lemma coeff_affine_prop [Fintype σ] (P:R→ Prop) (zero:P 0)
    {M:Matrix τ σ R} {b:τ→ R} {i:τ}
    (hM:∀ j,P (M i j)) (hb:P (b i)) (n:σ →₀ ℕ) :
    P (coeff n (affine M b i)):= by
  by_cases h:coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j,rfl,-⟩|⟨rfl,-⟩
  · simpa using hM j
  · simpa using hb
lemma totalDegree_coeff_monoEval_le {f:τ→ MvPolynomial σ (MvPolynomial υ R)}
    (hf:∀ i n,(coeff n (f i)).totalDegree ≤ d)
    (m:τ →₀ ℕ) (n:σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add,add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n
lemma totalDegree_subMat_le (out:I→ τ →₀ ℕ) (inp:J→ σ →₀ ℕ)
    {f:τ→ MvPolynomial σ (MvPolynomial υ R)}
    (hf:∀ i n,(coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _
lemma totalDegree_affMat_le [Fintype σ] {k:ℕ}
    {M:Matrix τ σ (MvPolynomial υ R)} {b:τ→ MvPolynomial υ R}
    (hM:∀ i j,(M i j).totalDegree ≤ k)
    (hb:∀ i,(b i).totalDegree ≤ k)
    (m:Mon τ d) (n:Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f:= affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)
end Graded
section Seminorm
variable [CommRing R] {F:Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v:F}
lemma seminorm_coeff_monoEval_nonarch_le (h:IsNonarchimedean v) (h1:v 1 ≤ 1)
    (hB:0 ≤ B) {f:τ→ MvPolynomial σ R}
    (hf:∀ i n,v (coeff n (f i)) ≤ B)
    (m:τ →₀ ℕ) (n:σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add,pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n
lemma seminorm_affMat_nonarch_le [Fintype σ] (h:IsNonarchimedean v) (h1:v 1 ≤ 1)
    (hB:1 ≤ B) {M:Matrix τ σ R} {b:τ→ R}
    (hM:∀ i j,v (M i j) ≤ B) (hb:∀ i,v (b i) ≤ B)
    (m:Mon τ d) (n:Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)
open scoped NNReal
lemma l1_eq_sum_on (v:F) (r:σ→ ℝ≥0) [Fintype I]
    (idx:I→ σ →₀ ℕ) (hi:Function.Injective idx)
    {p:MvPolynomial σ R} (hp:∀ m ∈ p.support,m ∈ Set.range idx) :
    l1 v r p = ∑ i,v (coeff (idx i) p) * radiusWeight r (idx i):= by
  let e:I ↪ (σ →₀ ℕ):= ⟨idx,hi⟩
  have h:p.support ⊆ Finset.univ.map e:= by
    intro m hm
    obtain ⟨i,rfl⟩:= hp m hm
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [l1_apply_of_support_subset v r h,Finset.sum_map]
  rfl
lemma sum_le_l1 (v:F) (r:σ→ ℝ≥0) [Fintype I]
    {idx:I→ σ →₀ ℕ} (hi:Function.Injective idx) (p:MvPolynomial σ R) :
    ∑ i,v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p:= by
  classical
  let s:= Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]
lemma l1_affine (v:F) (r:σ→ ℝ≥0) [Fintype σ]
    (M:Matrix τ σ R) (b:τ→ R) (i:τ) :
    l1 v r (affine M b i) = (∑ j,v (M i j) * r j) + v (b i):= by
  let idx (x:Option σ):σ →₀ ℕ:= x.elim 0 (Finsupp.single · 1)
  have hi:Function.Injective idx:= by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α:= ℕ))) h)
  rw [l1_eq_sum_on v r idx hi,Fintype.sum_option,add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j,rfl,-⟩|⟨rfl,-⟩
    · exact ⟨some j,rfl⟩
    · exact ⟨none,rfl⟩
lemma seminorm_monoEval_le (h1:v 1 ≤ 1)
    {a:σ→ R} {r:σ→ ℝ≥0} (ha:∀ i,v (a i) ≤ r i)
    (m:σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m:= by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add,monoEval_single,radiusWeight_add,radiusWeight_single,pow_one,pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))
lemma seminorm_monoEval_le_pow (h1:v 1 ≤ 1) (hB:0 ≤ B)
    {a:σ→ R} (ha:∀ i,v (a i) ≤ B) (m:σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree:= by
  exact (seminorm_monoEval_le (r:= fun _ => ⟨B,hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B,hB⟩ m)
lemma sum_seminorm_subMat_le [Fintype J] (h1:v 1 ≤ 1)
    {f:τ→ MvPolynomial σ R}
    {r:σ→ ℝ≥0} {s:τ→ ℝ≥0} (hf:∀ i,l1 v r (f i) ≤ s i)
    (out:I→ τ →₀ ℕ) {inp:J→ σ →₀ ℕ} (hi:Function.Injective inp) (i:I) :
    ∑ j,v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))
lemma sum_seminorm_affMat_le [Fintype σ] (h1:v 1 ≤ 1)
    {r:σ→ ℝ≥0} {s:τ→ ℝ≥0} {M:Matrix τ σ R} {b:τ→ R}
    (h:∀ i,(∑ j,v (M i j) * r j) + v (b i) ≤ s i) (m:Mon τ d) :
    ∑ n,v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f:= affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m
lemma seminorm_affMat_le [Fintype σ] (h1:v 1 ≤ 1)
    (hB:1 ≤ B) {M:Matrix τ σ R} {b:τ→ R}
    (h:∀ i,(∑ j,v (M i j)) + v (b i) ≤ B) (m:Mon τ d) (n:Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)
end Seminorm
section Norm
variable [SeminormedCommRing R]
lemma norm_affine [Fintype σ] (M:Matrix τ σ R) (b:τ→ R) (i:τ) :
    ‖affine M b i‖ = (∑ j,‖M i j‖) + ‖b i‖:= by
  simp [norm_eq_l1,l1_affine]
lemma norm_eq_sum_on [Fintype I] (idx:I→ σ →₀ ℕ) (hi:Function.Injective idx)
    {p:MvPolynomial σ R} (hp:∀ m ∈ p.support,m ∈ Set.range idx) :
    ‖p‖ = ∑ i,‖coeff (idx i) p‖:= by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp
lemma sum_norm_coeff_le [Fintype I] {idx:I→ σ →₀ ℕ}
    (hi:Function.Injective idx) (p:MvPolynomial σ R) :
    ∑ i,‖coeff (idx i) p‖ ≤ ‖p‖:= by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p
lemma sum_norm_coeffVec_le [Finite σ] (d:ℕ) (p:MvPolynomial σ R) :
    ∑ m,‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p
lemma norm_fromCoeffs [Finite σ] (c:Mon σ d→ R) :
    ‖fromCoeffs c‖ = ∑ m,‖c m‖:= by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply,coeffVec_fromCoeffs]
lemma sum_norm_affMat_eq [Fintype σ] (M:Matrix τ σ R) (b:τ→ R) (m:Mon τ d) :
    ∑ n,‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖:= by
  rw [← norm_fromCoeffs,fromCoeffs_affMat]
lemma norm_affine_le [Fintype σ] {M:Matrix τ σ R} {b:τ→ R}
    (hM:∀ i j,‖M i j‖ ≤ B) (hb:∀ i,‖b i‖ ≤ B) (i:τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1:ℝ) * B:= by
  rw [norm_affine,add_mul,one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s:= Finset.univ) (fun j _ => hM i j)
lemma norm_affine_linear_le [Fintype σ] {M:Matrix τ σ R}
    (hM:∀ i j,‖M i j‖ ≤ B) (i:τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B:= by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s:= Finset.univ) (fun j _ => hM i j)
variable [NormOneClass R]
lemma norm_monoEval_le (hB:0 ≤ B) {a:σ→ R}
    (ha:∀ i,‖a i‖ ≤ B) (m:σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v:= SeminormedRing.toRingSeminorm R) (by simp) hB ha m
lemma norm_evalVec_le (hB:1 ≤ B) {a:σ→ R} (ha:∀ i,‖a i‖ ≤ B) (m:Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)
lemma norm_subMat_le (hB:0 ≤ B)
    {f:τ→ MvPolynomial σ R} (hf:∀ i,‖f i‖ ≤ B)
    (out:I→ τ →₀ ℕ) (inp:J→ σ →₀ ℕ) (i:I) (j:J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)
lemma sum_norm_subMat_le (hB:0 ≤ B) [Fintype J]
    {f:τ→ MvPolynomial σ R} (hf:∀ i,‖f i‖ ≤ B)
    (out:I→ τ →₀ ℕ) {inp:J→ σ →₀ ℕ} (hi:Function.Injective inp) (i:I) :
    ∑ j,‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)
variable [Fintype σ] {M:Matrix τ σ R} {b:τ→ R}
lemma sum_norm_affMat_le_of_affine (hB:1 ≤ B)
    (h:∀ i,‖affine M b i‖ ≤ B) (m:Mon τ d) :
    ∑ n,‖affMat d M b m n‖ ≤ B ^ d:= by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m
lemma sum_norm_affMat_le_of_sum (hB:1 ≤ B)
    (h:∀ i,(∑ j,‖M i j‖) + ‖b i‖ ≤ B) (m:Mon τ d) :
    ∑ n,‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m
lemma sum_norm_affMat_le (hB:1 ≤ B)
    (hM:∀ i j,‖M i j‖ ≤ B) (hb:∀ i,‖b i‖ ≤ B) (m:Mon τ d) :
    ∑ n,‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1:ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m
lemma sum_norm_affMat_linear_le [Nonempty σ] (hB:1 ≤ B)
    (hM:∀ i j,‖M i j‖ ≤ B) (m:Mon τ d) :
    ∑ n,‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m
lemma norm_affMat_le_of_sum (hB:1 ≤ B)
    (h:∀ i,(∑ j,‖M i j‖) + ‖b i‖ ≤ B) (m:Mon τ d) (n:Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)
lemma norm_affMat_le (hB:1 ≤ B)
    (hM:∀ i j,‖M i j‖ ≤ B) (hb:∀ i,‖b i‖ ≤ B) (m:Mon τ d) (n:Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1:ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)
lemma norm_affMat_linear_le [Nonempty σ] (hB:1 ≤ B)
    (hM:∀ i j,‖M i j‖ ≤ B) (m:Mon τ d) (n:Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)
end Norm
end OAT.PolyAction
namespace MvPolynomial
open scoped NNReal OAT.MvPolynomialNorm
variable {σ τ R S:Type*} {d:ℕ} {B E:ℝ}
section Seminorm
variable [CommRing R] [CommRing S] {F G:Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v:F} {w:G} {φ:R →+* S} {x y:σ→ S}
lemma eval₂Hom_sub_le_l1 {r:σ→ ℝ≥0}
    (hφ:∀ a,w (φ a) ≤ v a) (hE:0 ≤ E)
    (hx:∀ i,w (x i) ≤ r i) (hy:∀ i,w (y i) ≤ r i)
    (hxy:∀ i,w (x i - y i) ≤ r i * E)
    {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E:= by
  conv_lhs => rw [p.as_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  rw [l1_apply,Finset.sum_mul,Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd:(m.degree:ℝ) ≤ d:= by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)
  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh:w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m:= by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single,pow_one,map_mul,map_mul,eval₂Hom_X',eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i),← sub_mul,← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add,radiusWeight_single,pow_one,map_add,Finsupp.degree_single,
      Nat.cast_add,Nat.cast_one]
    ring
lemma eval₂Hom_sub_le_pow
    (hφ:∀ a,w (φ a) ≤ v a) (hB:1 ≤ B) (hE:0 ≤ E)
    (hx:∀ i,w (x i) ≤ B) (hy:∀ i,w (y i) ≤ B)
    (hxy:∀ i,w (x i - y i) ≤ E)
    {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E:= by
  have hpos:0 < B:= by positivity
  let b:ℝ≥0:= ⟨B,hpos.le⟩
  have he:0 ≤ E / B:= by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r:= fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r:= b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _:= by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one,pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ:ℝ)) * mul_div_cancel₀ E hpos.ne'
end Seminorm
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_eval₂Hom_sub_le_pow {φ:R →+* S} {x y:σ→ S}
    (hφ:∀ a,‖φ a‖ ≤ ‖a‖) (hB:1 ≤ B) (hE:0 ≤ E)
    (hx:∀ i,‖x i‖ ≤ B) (hy:∀ i,‖y i‖ ≤ B)
    (hxy:∀ i,‖x i - y i‖ ≤ E)
    {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v:= SeminormedRing.toRingSeminorm R)
    (w:= SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp
lemma norm_eval_sub_le_pow {x y:σ→ R}
    (hB:1 ≤ B) (hE:0 ≤ E)
    (hx:∀ i,‖x i‖ ≤ B) (hy:∀ i,‖y i‖ ≤ B)
    (hxy:∀ i,‖x i - y i‖ ≤ E)
    {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ:= RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp
lemma norm_bind₁_sub_le_pow {x y:σ→ MvPolynomial τ R}
    (hB:1 ≤ B) (hE:0 ≤ E)
    (hx:∀ i,‖x i‖ ≤ B) (hy:∀ i,‖y i‖ ≤ B)
    (hxy:∀ i,‖x i - y i‖ ≤ E)
    {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ:= C) (by simp) hB hE hx hy hxy hp
end MvPolynomial
namespace OAT.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ I J:Type*} {R:Type*} {d:ℕ} {B E:ℝ}
lemma affine_sub [CommRing R] [Fintype σ]
    (M N:Matrix τ σ R) (b c:τ→ R) (i:τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i:= by
  simp [affine,sub_mul,Finset.sum_sub_distrib,sub_add_sub_comm]
variable [SeminormedCommRing R] [NormOneClass R]
lemma norm_monoEval_sub_le {x y:σ→ R}
    (hB:1 ≤ B) (hE:0 ≤ E)
    (hx:∀ i,‖x i‖ ≤ B) (hy:∀ i,‖y i‖ ≤ B)
    (hxy:∀ i,‖x i - y i‖ ≤ E)
    {m:σ →₀ ℕ} (hm:m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E:= by
  have hp:(monomial m (1:R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval,eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp
lemma norm_evalVec_sub_le {x y:σ→ R}
    (hB:1 ≤ B) (hE:0 ≤ E)
    (hx:∀ i,‖x i‖ ≤ B) (hy:∀ i,‖y i‖ ≤ B)
    (hxy:∀ i,‖x i - y i‖ ≤ E)
    (m:Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le
lemma sum_norm_subMat_sub_le [Fintype J] {f g:τ→ MvPolynomial σ R}
    (hB:1 ≤ B) (hE:0 ≤ E)
    (hf:∀ i,‖f i‖ ≤ B) (hg:∀ i,‖g i‖ ≤ B)
    (hfg:∀ i,‖f i - g i‖ ≤ E)
    {out:I→ τ →₀ ℕ} {inp:J→ σ →₀ ℕ} (hi:Function.Injective inp)
    {i:I} (ho:(out i).degree ≤ d) :
    ∑ j,‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E:= by
  simp only [subMat_apply,← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)
variable [Fintype σ] {M N:Matrix τ σ R} {b c:τ→ R}
lemma sum_norm_affMat_sub_le_of_sum
    (hB:1 ≤ B) (hE:0 ≤ E)
    (hM:∀ i,(∑ j,‖M i j‖) + ‖b i‖ ≤ B)
    (hN:∀ i,(∑ j,‖N i j‖) + ‖c i‖ ≤ B)
    (h:∀ i,(∑ j,‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m:Mon τ d) :
    ∑ n,‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E:= by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub,norm_affine]
lemma norm_affMat_sub_le_of_sum
    (hB:1 ≤ B) (hE:0 ≤ E)
    (hM:∀ i,(∑ j,‖M i j‖) + ‖b i‖ ≤ B)
    (hN:∀ i,(∑ j,‖N i j‖) + ‖c i‖ ≤ B)
    (h:∀ i,(∑ j,‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m:Mon τ d) (n:Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f:= fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)
end OAT.PolyAction
namespace OAT.AGL
open PolyAction MvPolynomial
open scoped MvPolynomialNorm
variable {ι:Type*} [Fintype ι] {d:ℕ}
lemma totalDegree_symPoly_le (m n:Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d:= by
  unfold symPoly
  exact (totalDegree_affMat_le (k:= 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symPoly_le (m n:Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1:ℝ) ^ d:= by
  unfold symPoly
  exact (norm_affMat_le (B:= 1) le_rfl (by simp) (by simp) m n).trans (by simp)
lemma totalDegree_symInvPoly_le (m n:Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d:= by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k:= 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symInvPoly_le (m n:Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1:ℝ) ^ d:= by
  unfold symInvPoly
  exact (norm_affMat_le (B:= 1) le_rfl (by simp) (by simp) m n).trans (by simp)
variable {R:Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g:AGL ι R} {B:ℝ}
lemma norm_sym_le (hB:1 ≤ B) (h:∀ j,‖g.coord j‖ ≤ B)
    (m n:Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1:ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n
lemma norm_sym_inv_le (hB:1 ≤ B) (h:∀ j,‖g.coord j‖ ≤ B)
    (m n:Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1:ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n
end OAT.AGL
end
end
end

-- Shared.PolyAction.Triangular
section
section
noncomputable section
namespace OAT.PolyAction
open MvPolynomial
variable {σ τ R:Type*} [Fintype σ] [CommSemiring R] {d:ℕ}
section shift
variable [DecidableEq σ]
lemma bind₁_affine_shift (b:σ→ R):bind₁ (affine 1 b) = translate b:= by
  ext i
  simp [affine,Matrix.one_apply,add_comm]
lemma coeff_monoEval_affine_shift (b:σ→ R) (m n:σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n:R) * monoEval (m - n) b:= by
  rw [← bind₁_monomial_one,bind₁_affine_shift,coeff_translate,hasse_monomial,
    mul_one,eval_monomial]
  rfl
lemma coeff_monoEval_affine_shift_prod (b:σ→ R) (m n:σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) =
      ∏ i,(((m i).choose (n i):R) * b i ^ (m i - n i)):= by
  rw [coeff_monoEval_affine_shift,monoEval_prod,Finsupp.choose_fintype,Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  simp [Finsupp.tsub_apply]
lemma affMat_shift_apply (b:σ→ R) (m n:Mon σ d) :
    affMat d 1 b m n = (m.val.choose n.val:R) * monoEval (m.val - n.val) b :=
  coeff_monoEval_affine_shift ..
@[simp] lemma affMat_shift_diag (b:σ→ R) (m:Mon σ d) :
    affMat d 1 b m m = 1:= by
  simp [affMat_shift_apply]
lemma affMat_shift_eq_zero (b:σ→ R) {m n:Mon σ d} (h:¬ n.val ≤ m.val) :
    affMat d 1 b m n = 0:= by
  rw [affMat_shift_apply,Finsupp.choose_eq_zero_iff.mpr h,Nat.cast_zero,zero_mul]
lemma affMat_shift_of_degree_le (b:σ→ R) {m n:Mon σ d}
    (h:m.val.degree ≤ n.val.degree) :
    affMat d 1 b m n = if m = n then 1 else 0:= by
  split_ifs with hmn
  · subst n; rw [affMat_shift_diag]
  apply affMat_shift_eq_zero
  intro hn
  obtain ⟨z,hz⟩:= exists_add_of_le hn
  rw [hz,map_add] at h
  have hz0:= (Finsupp.degree_eq_zero_iff z).mp (show z.degree = 0 by omega)
  rw [hz0,add_zero] at hz
  exact hmn (Mon.ext hz)
end shift
variable [Fintype τ]
lemma affMat_of_degree_le (M:Matrix τ σ R) (b:τ→ R) {m:Mon τ d} {n:Mon σ d}
    (h:m.val.degree ≤ n.val.degree) :
    affMat d M b m n = affMat d M 0 m n:= by
  classical
  have hmul:= affMat_mul d 1 b M 0
  rw [Matrix.one_mul,Matrix.mulVec_zero,zero_add] at hmul
  rw [← hmul,Matrix.mul_apply,Finset.sum_eq_single m]
  · rw [affMat_shift_diag,one_mul]
  · intro k _ hkm
    by_cases hk:affMat d M 0 k n = 0
    · rw [hk,mul_zero]
    rw [affMat_shift_of_degree_le b (h.trans (degree_le_of_affMat hk)),if_neg (Ne.symm hkm),
      zero_mul]
  simp
end OAT.PolyAction
end
end
end

-- CurvePeriods.Bridge.Link
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Arith
public def KeyFromBridge:Prop :=
  ∀ {K:Type} [Field K] [NumberField K] {n:Type} [Fintype n] [DecidableEq n]
    {i:RootI K} {cmp:Comparison K n} {S:Marks K}
    (D:KeyData i cmp S) {H L:ℕ},0 < H→ 0 < L →
    ∀ {Y:Type} [Fintype Y],
      AdmitsBridge Y D.views (D.High H) (D.Low L)→ ¬D.Unbounded
public def KeyFromSwap:Prop :=
  ∀ {K:Type} [Field K] [NumberField K] {n:Type} [Fintype n] [DecidableEq n]
    {i:RootI K} {cmp:Comparison K n} {S:Marks K}
    (D:KeyData i cmp S) {H L:ℕ},0 < H→ 0 < L →
    ∀ {Y:Type} [Fintype Y] [DecidableEq Y],
      AdmitsSwap Y D.views (D.High H) (D.Low L)→ ¬D.Unbounded
theorem KeyFromSwap.assemblyStep (down:KeyFromBridge) (bridge:SwapToBridge) :
    KeyFromSwap:= by
  intro K _ _ n _ _ i cmp S D H L hH hL Y _ _ swap
  exact down D hH hL (bridge swap)
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Core.Growth
section
section
noncomputable section
namespace OAT.CurvePeriods
open Filter Topology Asymptotics
namespace Pace
theorem tendsto_m:Tendsto m atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide:1 < (2:ℕ))
theorem tendsto_H:Tendsto H atTop atTop :=
  (tendsto_m.atTop_pow (by decide:0 < 2)).atTop_mul_atTop₀ (tendsto_pow_atTop (by decide))
theorem tendsto_r:Tendsto r atTop atTop :=
  tendsto_pow_atTop (by decide)
theorem tendsto_R:Tendsto R atTop atTop :=
  tendsto_pow_atTop (by decide)
theorem tendsto_depth:Tendsto depth atTop atTop :=
  tendsto_pow_atTop (by decide)
theorem pow_little_m (k:ℕ) :
    (fun L:ℕ => (L:ℝ)^k) =o[atTop] fun L => (m L:ℝ):= by
  simpa only [m,Nat.cast_pow,Nat.cast_ofNat] using
    (isLittleO_pow_const_const_pow_of_one_lt (R:= ℝ) k (by norm_num:1 < (2:ℝ)))
theorem pow_le_m (k:ℕ) (c:ℝ) :
    ∀ᶠ L:ℕ in atTop,c * (L:ℝ)^k ≤ (m L:ℝ):= by
  filter_upwards [((pow_little_m k).const_mul_left c).eventuallyLE] with L h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_abs_self _).trans h
theorem pow_le_m_nat (k c:ℕ) :
    ∀ᶠ L:ℕ in atTop,c * L^k ≤ m L:= by
  filter_upwards [pow_le_m k c] with L h
  exact_mod_cast h
theorem lam_pos (L:ℕ):0 < lam L:= by
  unfold lam; positivity
theorem lam_le_one (L:ℕ):lam L ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
theorem lam_small (k:ℕ) :
    Tendsto (fun L => lam L * (m L:ℝ)^k) atTop (𝓝 0):= by
  apply squeeze_zero' (Eventually.of_forall fun L => mul_nonneg (lam_pos L).le (by positivity)) _
    ((tendsto_natCast_atTop_atTop (R:= ℝ)).comp tendsto_m).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop (k+1)] with L h
  change lam L * (m L:ℝ)^k ≤ (m L:ℝ)⁻¹
  simp only [lam,m,Nat.cast_pow,Nat.cast_ofNat]
  rw [inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity),← pow_succ,← pow_mul,sq L]
  apply pow_le_pow_right₀ (by norm_num)
  gcongr
theorem tendsto_lam:Tendsto lam atTop (𝓝 0):= by
  simpa using lam_small 0
theorem lam_poly (k:ℕ) :
    Tendsto (fun L => lam L * (L:ℝ)^k) atTop (𝓝 0):= by
  apply squeeze_zero' (Eventually.of_forall fun L => mul_nonneg (lam_pos L).le (by positivity)) _
    (lam_small 1)
  filter_upwards [pow_le_m k 1] with L h
  rw [one_mul] at h
  simpa only [pow_one] using mul_le_mul_of_nonneg_left h (lam_pos L).le
theorem R_pos {L:ℕ} (h:0 < L):0 < R L:= pow_pos h _
theorem H_pos {L:ℕ} (h:0 < L):0 < H L:= mul_pos (pow_pos (m_pos _) _) (pow_pos h _)
theorem r_pos {L:ℕ} (h:0 < L):0 < r L:= pow_pos h _
theorem bend_nonneg (L:ℕ):0 ≤ bend L:= by
  unfold bend; positivity
theorem bend_mul_H (L:ℕ):bend L * H L = (R L:ℝ):= by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst L; simp [H,R]
  · have:= H_pos h
    exact div_mul_cancel₀ _ (by positivity)
theorem bend_rule (L:ℕ) :
    bend L * (m L:ℝ)^2 = (L:ℝ)^18:= by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst L; simp [bend,R]
  · unfold bend R H
    have:= m_pos L
    push_cast
    field_simp
theorem bend_small (k:ℕ) :
    Tendsto (fun L => bend L * (L:ℝ)^k * (m L:ℝ)) atTop (𝓝 0):= by
  apply (pow_little_m (18+k)).tendsto_div_nhds_zero.congr
  intro L
  rw [pow_add,← bend_rule]
  have:= m_pos L
  field_simp
theorem tendsto_bend:Tendsto bend atTop (𝓝 0):= by
  apply squeeze_zero bend_nonneg _ (bend_small 0)
  intro L
  simp only [pow_zero,mul_one]
  exact le_mul_of_one_le_right (bend_nonneg _) (by exact_mod_cast m_pos L)
theorem K_pos (L s:ℕ):0 < K L s:= pow_pos (by decide) _
theorem K_mono (L:ℕ):Monotone (K L):= by
  intro a b h
  unfold K
  apply Nat.pow_le_pow_right (by decide)
  gcongr
theorem K_succ (L s:ℕ):K L (s+1) = K L s * 2 ^ (L * R L):= by
  rw [K,K,← pow_add,add_assoc _ (_ * _) _,add_mul,one_mul]
theorem K_lower {L:ℕ} (h:0 < L) (s:ℕ) :
    2 ^ (3 * m L * L^2) ≤ K L s ^ r L:= by
  rw [K,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (Nat.lt_div_mul_add (r_pos h)).le (by
    rw [add_mul,add_mul,one_mul]
    exact Nat.le_add_right ..)
public def Kbits (L s:ℕ):= 3 * m L * L^2 / r L + 1 + s * (L * R L)
theorem K_eq (L s:ℕ):K L s = 2 ^ Kbits L s:= rfl
theorem Kbits_upper:∀ᶠ L in atTop,∀ s ≤ depth L,
    Kbits L s * r L ≤ 4 * m L * L^2:= by
  filter_upwards [pow_le_m_nat 5 2,pow_le_m_nat 34 2,eventually_ge_atTop 1] with L h₁ h₂ h s hs
  have hb:(1 + s * (L * R L)) * r L ≤ m L:= by
    calc
      _ ≤ (1 + depth L * (L * R L)) * r L:= by gcongr
      _ = L^5 + L^34:= by unfold depth R r; ring
      _ ≤ _:= by omega
  rw [Kbits,add_assoc,add_mul]
  calc
    _ ≤ 3 * m L * L^2 + m L:= Nat.add_le_add (Nat.div_mul_le_self ..) hb
    _ ≤ 3 * m L * L^2 + m L * L^2:= Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos h _)) _
    _ = _:= by ring
variable {L:ℕ} (p:Pace L)
theorem T_le_w (i:Samples L):p.T ≤ p.w i :=
  (Nat.le_self_pow (by decide:10 ≠ 0) _).trans (p.w_lb i)
theorem T_le_D (i:Samples L):p.T ≤ p.D i :=
  (Nat.le_self_pow (by decide:10 ≠ 0) _).trans (p.D_lb i)
theorem D_le_N (i:Samples L):p.D i ≤ p.N:= by
  rw [← p.N_eq i]
  exact Nat.le_mul_of_pos_left _ (p.w_pos _)
theorem w_le_N (i:Samples L):p.w i ≤ p.N:= by
  rw [← p.N_eq i]
  exact Nat.le_mul_of_pos_right _ (p.D_pos _)
theorem D_sep {i j:Samples L} (h:i < j):p.T * p.D j ≤ p.D i:= by
  apply Nat.le_of_mul_le_mul_left _ (p.w_pos i)
  rw [p.N_eq,← p.N_eq j,← mul_assoc,mul_comm (p.w _)]
  exact Nat.mul_le_mul_right _ (p.sep h)
theorem D_antitone:Antitone p.D :=
  antitone_iff_forall_lt.mpr fun _ _ h =>
    (Nat.le_mul_of_pos_left _ p.T_pos).trans (p.D_sep h)
theorem w_monotone:Monotone p.w :=
  monotone_iff_forall_lt.mpr fun _ _ h =>
    (Nat.le_mul_of_pos_left _ p.T_pos).trans (p.sep h)
theorem D_le (i:Samples L):p.D i ≤ p.D 0:= p.D_antitone (Fin.zero_le i)
theorem wD (i:Samples L):(p.w i:ℝ) * p.D i = p.N:= by
  exact_mod_cast p.N_eq i
theorem light_mul:p.light * p.T = p.N :=
  div_mul_cancel₀ _ (by have:= p.T_pos; positivity)
theorem light_pos:0 < p.light:= div_pos (by exact_mod_cast p.N_pos) (by exact_mod_cast p.T_pos)
theorem light_le:p.light ≤ p.N :=
  p.light_mul ▸ le_mul_of_one_le_right p.light_pos.le (by exact_mod_cast p.T_pos)
theorem D_light (i:Samples L):(p.T:ℝ) * p.D i ≤ p.light:= by
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast p.T_pos:0 < (p.T:ℝ))).mp
  rw [p.light_mul]
  rw [mul_right_comm,← p.wD i]
  have h:p.T * p.T ≤ p.w i :=
    le_trans (by rw [← sq]; exact Nat.pow_le_pow_right p.T_pos (by decide)) (p.w_lb i)
  exact_mod_cast Nat.mul_le_mul_right (p.D i) h
theorem D_le_light (i:Samples L):(p.D i:ℝ) ≤ p.light :=
  le_trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.T_pos)) (p.D_light i)
theorem T_le_light:(p.T:ℝ) ≤ p.light :=
  (Nat.cast_le.mpr (p.T_le_D 0)).trans (p.D_le_light _)
theorem light_ge_one:1 ≤ p.light:= le_trans (by exact_mod_cast p.T_pos) p.T_le_light
theorem tendsto_w (i:Samples L):Tendsto (fun p => p.w i) (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_w _) (tendsto_T _)
theorem tendsto_D (i:Samples L):Tendsto (fun p => p.D i) (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_D _) (tendsto_T _)
theorem tendsto_N (L:ℕ):Tendsto N (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.D_le_N _) (tendsto_D 0)
theorem tendsto_light (L:ℕ):Tendsto light (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_light) (tendsto_natCast_atTop_atTop.comp (tendsto_T _))
theorem eventually_dvd (L:ℕ) {d:ℕ} (h:0 < d) :
    ∀ᶠ p in fast L,∀ i,d ∣ p.D i:= by
  filter_upwards [(tendsto_T L).eventually_ge_atTop d] with p hp
  exact p.div h.ne' hp
theorem little_fast {f g:Pace L→ ℝ} (hn:∀ p,0 ≤ f p)
    (h:∀ p,(p.T:ℝ) * f p ≤ g p):f =o[fast L] g:= by
  rw [isLittleO_iff_nat_mul_le]
  intro n
  filter_upwards [(tendsto_T L).eventually_ge_atTop n] with p hp
  rw [Real.norm_of_nonneg (hn p)]
  exact le_trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (hn p)) (h p))
    (le_abs_self _)
theorem D_little {i j:Samples L} (h:i < j) :
    (fun p => (p.D j:ℝ)) =o[fast L] fun p => (p.D i:ℝ) :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => by exact_mod_cast p.D_sep h)
theorem w_little {i j:Samples L} (h:i < j) :
    (fun p => (p.w i:ℝ)) =o[fast L] fun p => (p.w j:ℝ) :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => by exact_mod_cast p.sep h)
theorem D_little_light (i:Samples L) :
    (fun p => (p.D i:ℝ)) =o[fast L] light :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => p.D_light i)
theorem light_little (L:ℕ):light =o[fast L] fun p => (p.N:ℝ) :=
  little_fast (fun p => p.light_pos.le) (fun p => by rw [mul_comm,light_mul])
theorem const_little_light (L:ℕ) (c:ℝ):(fun _ => c) =o[fast L] light :=
  isLittleO_const_left.mpr (Or.inr (tendsto_atTop_mono (fun _ => le_abs_self _) (tendsto_light L)))
theorem log_N_little (L:ℕ):(fun p => Real.log p.N) =o[fast L] light:= by
  apply IsBigO.trans_isLittleO _
    ((Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_light L)).const_mul_left 2)
  apply isBigO_of_le
  intro p
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast p.N_pos))]
  apply le_trans _ (le_abs_self _)
  change Real.log p.N ≤ 2 * Real.log p.light
  rw [two_mul,← Real.log_mul p.light_pos.ne' p.light_pos.ne']
  exact Real.log_le_log (by exact_mod_cast p.N_pos) (by
    rw [← light_mul]
    exact mul_le_mul_of_nonneg_left p.T_le_light p.light_pos.le)
theorem little_light_bound {f:Pace L→ ℝ} (h:f =o[fast L] light)
    {c:ℝ} (hc:0 < c):∀ᶠ p in fast L,f p ≤ c * p.light:= by
  filter_upwards [h.bound hc] with p hp
  rw [Real.norm_of_nonneg p.light_pos.le] at hp
  exact (le_abs_self _).trans hp
theorem D_tail_little (i:Samples L) :
    (fun p => ∑ j ∈ Finset.Ioi i,(p.D j:ℝ)) =o[fast L] fun p => (p.D i:ℝ) :=
  by
    have h:(∑ j ∈ Finset.Ioi i,fun p:Pace L => (p.D j:ℝ)) =
        (fun p => ∑ j ∈ Finset.Ioi i,(p.D j:ℝ)):= by
      funext p
      exact Finset.sum_apply _ _ _
    rw [← h]
    exact IsLittleO.sum (A:= fun j (p:Pace L) => (p.D j:ℝ))
      (s:= Finset.Ioi i) (fun _ hj => D_little (Finset.mem_Ioi.mp hj))
theorem D_tail_le (L:ℕ) (c:ℝ) :
    ∀ᶠ p in fast L,∀ i,c * ∑ j ∈ Finset.Ioi i,(p.D j:ℝ) ≤ (p.D i:ℝ):= by
  rw [eventually_all]
  intro i
  filter_upwards [((D_tail_little i).const_mul_left c).eventuallyLE] with p hp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hp
  exact (le_abs_self _).trans hp
public def Sublight (f:Pace L→ ℝ):Prop :=
  ∀ ε:ℝ,0 < ε→ ∀ᶠ p in fast L,|f p| ≤ Real.exp (ε * p.light)
namespace Sublight
variable {f g:Pace L→ ℝ}
theorem bound (hf:Sublight f) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ p in fast L,f p ≤ Real.exp (ε * p.light):= by
  filter_upwards [hf ε hε] with p hp
  exact (le_abs_self _).trans hp
theorem bound_one (hf:Sublight f) :
    ∀ᶠ p in fast L,f p ≤ Real.exp p.light:= by
  simpa only [one_mul] using hf.bound zero_lt_one
theorem mono' (hf:Sublight f) (h:∀ᶠ p in fast L,|g p| ≤ f p):Sublight g:= by
  intro ε hε
  filter_upwards [hf.bound hε,h] with p hf hg
  exact hg.trans hf
theorem mono (hf:Sublight f) (hn:∀ p,0 ≤ g p) (h:∀ p,g p ≤ f p):Sublight g :=
  hf.mono' (Eventually.of_forall fun p => (abs_of_nonneg (hn p)).trans_le (h p))
theorem congr (hf:Sublight f) (h:∀ p,f p = g p):Sublight g :=
  (funext h) ▸ hf
theorem exp (h:f =o[fast L] light):Sublight (fun p => Real.exp (f p)):= by
  intro ε hε
  filter_upwards [little_light_bound h hε] with p hp
  simpa only [Real.abs_exp] using Real.exp_le_exp.mpr hp
theorem const (c:ℝ):Sublight (fun _:Pace L => c) :=
  (exp (const_little_light L |c|)).mono'
    (Eventually.of_forall fun _ => le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
theorem mul (hf:Sublight f) (hg:Sublight g):Sublight (fun p => f p * g p):= by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with p hp hq
  rw [abs_mul]
  apply le_trans (mul_le_mul hp hq (abs_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add,← add_mul,add_halves]
theorem abs_max (hf:Sublight f) (hg:Sublight g) :
    Sublight (fun p => max |f p| |g p|):= by
  intro ε hε
  filter_upwards [hf _ hε,hg _ hε] with p hp hq
  rw [abs_of_nonneg (by positivity:0 ≤ max |f p| |g p|)]
  exact max_le hp hq
theorem add (hf:Sublight f) (hg:Sublight g):Sublight (fun p => f p + g p):= by
  apply ((const 2).mul (hf.abs_max hg)).mono'
  exact Eventually.of_forall fun p => le_trans (abs_add_le ..) (by
    rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..))
theorem pow (hf:Sublight f) (k:ℕ):Sublight (fun p => f p ^ k):= by
  induction k with
  | zero => simpa only [pow_zero] using const (L:= L) 1
  | succ _ ih => simpa only [pow_succ] using ih.mul hf
theorem prod {ι:Type*} {f:Pace L→ ι→ ℝ} {s:Finset ι}
    (h:∀ i ∈ s,Sublight (fun p => f p i)):Sublight (fun p => ∏ i ∈ s,f p i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (L:= L) 1
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.prod_insert hi] using h.1.mul (ih h.2)
theorem sum {ι:Type*} {f:Pace L→ ι→ ℝ} {s:Finset ι}
    (h:∀ i ∈ s,Sublight (fun p => f p i)):Sublight (fun p => ∑ i ∈ s,f p i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (L:= L) 0
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)
theorem const_pow {n:Pace L→ ℕ} (h:(fun p => (n p:ℝ)) =o[fast L] light) (c:ℝ) :
    Sublight (fun p => c ^ n p):= by
  apply (exp (h.const_mul_left |c|)).mono'
  refine Eventually.of_forall fun p => ?_
  rw [abs_pow,mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _)) _
theorem nat_mono {n:Pace L→ ℕ} {g:Pace L→ ℕ} (h:Sublight (fun p => (n p:ℝ)))
    (b:∀ p,g p ≤ n p):Sublight (fun p => (g p:ℝ)) :=
  h.mono (fun _ => Nat.cast_nonneg _) (fun p => Nat.cast_le.mpr (b p))
end Sublight
theorem N_sublight (L:ℕ):Sublight (fun p:Pace L => (p.N:ℝ)) :=
  (Sublight.exp (log_N_little L)).congr fun p => Real.exp_log (by exact_mod_cast p.N_pos)
theorem D_sublight (i:Samples L):Sublight (fun p => (p.D i:ℝ)) :=
  (N_sublight L).nat_mono (fun p => p.D_le_N i)
end Pace
namespace Seed
open Pace
variable {L:ℕ} (p:Pace L)
public structure Rounded:Prop where
  extra_eq (i):(extra p i:ℝ) = lam L * p.D i
  growth_eq (s i):(growth p s i:ℝ) = (lam L + s * (lam L)^2) * p.D i
  slowGrowth_eq (i):(slowGrowth p i:ℝ) = (lam L)^5 * slowLen p i
theorem rounded (L:ℕ):∀ᶠ p in fast L,Rounded p:= by
  have h:0 < (2:ℕ) ^ (L^2):= by positivity
  filter_upwards [eventually_dvd L h,eventually_dvd L (pow_pos h 2),
    eventually_dvd L (pow_pos h 5)] with p h1 h2 h5
  have he (i):(extra p i:ℝ) = lam L * p.D i:= by
    rw [extra,Nat.cast_div_charZero (h1 i),lam]
    push_cast
    ring
  constructor
  · exact he
  · intro s i
    rw [growth,Nat.cast_add,he,Nat.cast_mul,Nat.cast_div_charZero (h2 i),lam]
    push_cast
    rw [inv_pow]
    ring
  · intro i
    have dv:((2 ^ (L^2))^5) ∣ slowLen p i:= dvd_mul_of_dvd_right (h5 i) _
    rw [slowGrowth,Nat.cast_div_charZero dv,lam]
    push_cast
    rw [inv_pow]
    ring
theorem Rounded.Dplus_eq {p:Pace L} (h:Rounded p) (i) :
    (Dplus p i:ℝ) = (1 + lam L) * p.D i:= by
  rw [Dplus,Nat.cast_add,h.extra_eq]
  ring
theorem extra_le (i):extra p i ≤ p.D i:= Nat.div_le_self ..
theorem Dplus_le (i):Dplus p i ≤ 2 * p.D i:= by
  rw [Dplus,two_mul]
  exact Nat.add_le_add_left (extra_le ..) _
theorem D_le_Dplus (i):p.D i ≤ Dplus p i:= Nat.le_add_right ..
theorem Dplus_pos (i):0 < Dplus p i:= (p.D_pos i).trans_le (D_le_Dplus ..)
theorem slowLen_pos (i):0 < slowLen p i:= mul_pos (pow_pos (m_pos _) _) (p.D_pos i)
theorem slowGrowth_le (i):slowGrowth p i ≤ slowLen p i:= Nat.div_le_self ..
theorem growth_mono {s t:ℕ} (h:s ≤ t) (i):growth p s i ≤ growth p t i:= by
  unfold growth; gcongr
theorem extra_le_growth (s i):extra p i ≤ growth p s i:= Nat.le_add_right ..
theorem growth_le (s i):growth p s i ≤ (1+s) * p.D i:= by
  rw [growth,add_mul,one_mul]
  exact Nat.add_le_add (extra_le ..) (Nat.mul_le_mul_left _ (Nat.div_le_self ..))
theorem eventually_growth :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,∀ s ≤ depth L,∀ i,
      growth p s i ≤ 2 * extra p i:= by
  filter_upwards [(lam_poly 8).eventually (ge_mem_nhds zero_lt_one)] with L h
  filter_upwards [rounded L] with p hp s hs i
  apply le_trans (growth_mono p hs i)
  rw [← Nat.cast_le (α:= ℝ),hp.growth_eq,Nat.cast_mul,
    hp.extra_eq,← mul_assoc (↑(2:ℕ):ℝ),depth]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (lam_pos L).le]
theorem tendsto_slowLen (i:Samples L) :
    Tendsto (fun p => slowLen p i) (fast L) atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (pow_pos (m_pos L) _)) (tendsto_D i)
theorem tendsto_extra (i:Samples L) :
    Tendsto (fun p => extra p i) (fast L) atTop :=
  Tendsto.comp (map_div_atTop_eq_nat (2 ^ (L^2)) (by positivity)).le (tendsto_D i)
theorem tendsto_slowGrowth (i:Samples L) :
    Tendsto (fun p => slowGrowth p i) (fast L) atTop :=
  Tendsto.comp (map_div_atTop_eq_nat ((2 ^ (L^2)) ^ 5) (by positivity)).le (tendsto_slowLen i)
theorem slowLen_little_light (i:Samples L) :
    (fun p => (slowLen p i:ℝ)) =o[fast L] light:= by
  simpa only [slowLen,Nat.cast_mul] using (D_little_light i).const_mul_left (↑(m L ^ 100):ℝ)
theorem slowLen_sublight (i:Samples L):Sublight (fun p => (slowLen p i:ℝ)):= by
  simp only [slowLen,Nat.cast_mul]
  exact (Sublight.const _).mul (D_sublight i)
theorem slowGrowth_sublight (i:Samples L):Sublight (fun p => (slowGrowth p i:ℝ)) :=
  (slowLen_sublight i).nat_mono (fun p => slowGrowth_le p i)
theorem extra_sublight (i:Samples L):Sublight (fun p => (extra p i:ℝ)) :=
  (D_sublight i).nat_mono (fun p => extra_le p i)
theorem Dplus_sublight (i:Samples L):Sublight (fun p => (Dplus p i:ℝ)):= by
  simp only [Dplus,Nat.cast_add]
  exact (D_sublight i).add (extra_sublight i)
theorem growth_sublight (s) (i:Samples L):Sublight (fun p => (growth p s i:ℝ)):= by
  refine Sublight.nat_mono ?_ (fun p => growth_le p s i)
  simp only [Nat.cast_mul]
  exact (Sublight.const _).mul (D_sublight i)
theorem orders_sublight {g e:Pace L→ ℕ}
    (hg:Sublight (fun p => (g p:ℝ))) (he:Sublight (fun p => (e p:ℝ))) :
    Sublight (fun p => (Fintype.card (Orders (g p) (e p)):ℝ)):= by
  refine Sublight.nat_mono ?_ (fun p => Fintype.card_le_of_embedding Orders.bound)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact (hg.add (Sublight.const 1)).mul ((hg.add he).add (Sublight.const 1))
theorem cellOps_sublight (L s:ℕ) :
    Sublight (fun p:Pace L => (Fintype.card (CellOps p s):ℝ)):= by
  simp only [CellOps,Fintype.card_prod,Fintype.card_pi,Nat.cast_mul,Nat.cast_prod]
  refine (Sublight.const _).mul ?_
  apply Sublight.prod
  exact fun i _ => orders_sublight (growth_sublight s i) (extra_sublight i)
theorem scalar_A_sublight (L s:ℕ) :
    Sublight (fun p:Pace L => (Fintype.card (scalarShape p s).A:ℝ)):= by
  simp only [scalarShape,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  apply Sublight.prod
  exact fun _ _ => Sublight.prod (fun i _ => D_sublight i)
theorem scalar_B_sublight (L s:ℕ) :
    Sublight (fun p:Pace L => (Fintype.card (scalarShape p s).B:ℝ)):= by
  simp only [scalarShape,Fintype.card_pi,Nat.cast_prod]
  exact Sublight.prod (fun _ _ => cellOps_sublight L s)
theorem scalar_C_sublight (L s:ℕ) :
    Sublight (fun p:Pace L => (Fintype.card (scalarShape p s).C:ℝ)):= by
  simp only [scalarShape,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  apply Sublight.prod
  exact fun _ _ => Sublight.prod (fun i _ => Dplus_sublight i)
theorem scalar_sublight (L s:ℕ) :
    Sublight (fun p:Pace L => (Fintype.card (scalarShape p s).Idx:ℝ)):= by
  simp only [Shape.Idx,Fintype.card_prod,Nat.cast_mul]
  exact (Sublight.const _).mul ((scalar_A_sublight L s).mul
    ((scalar_B_sublight L s).mul (scalar_C_sublight L s)))
variable (d:Type) [Fintype d]
theorem simplex_sublight {n:Pace L→ ℕ} (hn:Sublight (fun p => (n p:ℝ))) :
    Sublight (fun p => (Fintype.card (Simplex d (n p)):ℝ)):= by
  simp only [Simplex.card]
  refine Sublight.nat_mono ?_ (fun p => Nat.choose_le_pow _ _)
  simp only [Nat.cast_pow,Nat.cast_add]
  exact (hn.add (Sublight.const _)).pow _
theorem slowMono_sublight (L:ℕ) :
    Sublight (fun p:Pace L => (Fintype.card (SlowMono p d):ℝ)):= by
  simp only [SlowMono,Fintype.card_pi,Nat.cast_prod]
  exact Sublight.prod (fun i _ => simplex_sublight d (slowLen_sublight i))
theorem slowOps_sublight (L:ℕ) :
    Sublight (fun p:Pace L => (Fintype.card (SlowOps p d):ℝ)):= by
  simp only [SlowOps,Fintype.card_pi,Fintype.card_prod,Nat.cast_prod,Nat.cast_mul]
  apply Sublight.prod
  intro i _
  have h:= simplex_sublight d (slowGrowth_sublight i)
  exact h.mul h
theorem eventually_bundle_card (L:ℕ) :
    ∀ᶠ p in fast L,∀ b:Bundle,b.Small p →
      (Fintype.card (b.shape p d).Idx:ℝ) ≤ Real.exp (0.05 * p.light):= by
  have h:= ((slowMono_sublight d L).pow 2).mul (slowOps_sublight d L)
  filter_upwards [h.bound (by norm_num:(0:ℝ) < 0.01)] with p hp b hb
  simp only [Bundle.shape,Shape.Idx,Fintype.card_prod,Nat.cast_mul]
  have hw:1 ≤ (Fintype.card b.W:ℝ):= by
    exact_mod_cast Fintype.card_pos (α:= b.W)
  calc
    _ = ((Fintype.card (SlowMono p d):ℝ)^2 * Fintype.card (SlowOps p d)) *
          ((Fintype.card b.A:ℝ)^4 * (Fintype.card b.W:ℝ)^2):= by ring
    _ ≤ Real.exp (0.01 * p.light) *
          ((Fintype.card b.A:ℝ)^4 * (Fintype.card b.W:ℝ)^4):= by gcongr; decide
    _ ≤ Real.exp (0.01 * p.light) * Real.exp (p.light / 100) ^ 4:= by
      rw [← mul_pow]
      gcongr
      exact hb
    _ = _:= by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; push_cast; ring
variable {S:Type} [SeminormedCommRing S] [NormOneClass S]
theorem norm_pascal {x:S} {c:ℝ} (hc:1 ≤ c) (hx:‖x‖ ≤ c) (k i:ℕ) :
    ‖pascal x k i‖ ≤ (2*c)^i:= by
  rw [pascal,← nsmul_eq_mul,mul_pow]
  apply le_trans norm_nsmul_le
  apply mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow i k) _ (norm_nonneg _) (by positivity)
  exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg x) hx _).trans
    (pow_le_pow_right₀ hc (Nat.sub_le ..)))
theorem norm_op {x:S} {c:ℝ} (hc:1 ≤ c) (hx:‖x‖ ≤ c) (a b k i:ℕ) :
    ‖op x a b k i‖ ≤ (4*c)^i:= by
  rw [op]
  split
  · by_cases h:k-b+a ≤ i
    · rw [← nsmul_eq_mul,show 4*c = 2 * (2*c) by ring,mul_pow]
      apply le_trans norm_nsmul_le
      exact mul_le_mul
        (by exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) h))
        (norm_pascal hc hx _ _) (norm_nonneg _) (by positivity)
    rw [pascal,Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.cast_zero,zero_mul,mul_zero,norm_zero]
    positivity
  · rw [norm_zero]; positivity
omit [NormOneClass S] in
theorem norm_step {s:ℕ} {x:Vars L→ S} {c:ℝ} (hx:∀ v,‖x v‖ ≤ c)
    (z:Offset L s) (i:Samples L) :
    ‖step x z i‖ ≤ r L * (K L s * c):= by
  unfold step
  calc
    _ ≤ ∑ _l:Lane L,(K L s * c:ℝ):= by
      apply norm_sum_le_of_le
      intro l _
      rw [← zsmul_eq_mul]
      have hz:‖(z l).val‖ ≤ (K L s:ℝ):= by
        rw [Int.norm_eq_abs,abs_le]
        exact_mod_cast (show -(K L s:ℤ) ≤ (z l).val ∧ (z l).val ≤ (K L s:ℤ) from (z l).property)
      exact (norm_zsmul_le ..).trans (mul_le_mul hz (hx _) (norm_nonneg _) (by positivity))
    _ = _:= by simp [Lane]
theorem prod_norm_bound {ι:Type*} {f:ι→ S} {b:ι→ ℝ} {s:Finset ι}
    (h:∀ i ∈ s,‖f i‖ ≤ b i) :
    ‖∏ i ∈ s,f i‖ ≤ ∏ i ∈ s,b i:= by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (norm_mul_le ..).trans
      (mul_le_mul h.1 (ih h.2) (norm_nonneg _) ((norm_nonneg _).trans h.1))
public def scalarHeight (s:ℕ) (c:ℝ):ℝ :=
  ∏ _j:Cells L,∏ i,(4 * max 1 (r L * (K L s * c))) ^ p.D i
theorem scalarHeight_sublight (L s:ℕ) (c:ℝ) :
    Sublight (fun p:Pace L => scalarHeight p s c):= by
  apply Sublight.prod
  intro _ _
  exact Sublight.prod (fun i _ => Sublight.const_pow (D_little_light i) _)
theorem norm_scalarAt {x:Vars L→ S} {c:ℝ} (hx:∀ v,‖x v‖ ≤ c)
    (s:ℕ) (z:(scalarShape p s).Idx) :
    ‖scalarAt p s x z‖ ≤ scalarHeight p s c:= by
  unfold scalarAt scalarHeight
  dsimp only
  apply prod_norm_bound
  intro j _
  apply prod_norm_bound
  intro i _
  exact le_trans
    (norm_op (le_max_left 1 _) ((norm_step hx ..).trans (le_max_right ..)) _ _ _ _)
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))
      (z.2.1 j i).isLt.le)
public def slowHeight:ℝ :=
  ∏ i,∏ _j:d,(4:ℝ) ^ slowLen p i
theorem slowHeight_sublight (L:ℕ):Sublight (fun p:Pace L => slowHeight p d):= by
  apply Sublight.prod
  intro i _
  exact Sublight.prod (fun _ _ => Sublight.const_pow (slowLen_little_light i) _)
theorem norm_slow (b:SlowOps p d) (k i:SlowMono p d) :
    ‖(slow b k i:S)‖ ≤ slowHeight p d:= by
  apply prod_norm_bound
  intro a _
  apply prod_norm_bound
  intro j _
  apply le_trans (norm_op (le_refl 1) (by simp) _ _ _ _)
  rw [mul_one]
  exact pow_le_pow_right₀ (by norm_num) ((i a).le j)
theorem norm_bundle (b:Bundle) (z) :
    ‖b.tensorOver p d S z‖ ≤ slowHeight p d:= by
  unfold Bundle.tensorOver
  dsimp only
  split
  · apply norm_slow
  · rw [norm_zero]
    unfold slowHeight
    positivity
end Seed
end OAT.CurvePeriods
end
end
end

-- Shared.MvPolynomial.RootGrid
section
section
noncomputable section
namespace OAT.RootGrid
section Characters
variable {G:Type*} [Group G] [Fintype G]
lemma orthog {χ ψ:G →* ℂ} (hne:χ ≠ ψ) :
    ∑ g,(χ g)⁻¹ * ψ g = 0:= by
  obtain ⟨t,ht⟩:∃ t,χ t ≠ ψ t:= by
    by_contra! h
    exact hne (DFunLike.ext _ _ h)
  have hs:((χ t)⁻¹ * ψ t) * (∑ g,(χ g)⁻¹ * ψ g) = ∑ g,(χ g)⁻¹ * ψ g:= by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
    rw [Equiv.coe_mulLeft,map_mul,map_mul,mul_inv]
    exact mul_mul_mul_comm ..
  by_contra h
  have ht':= mul_right_cancel₀ h (hs.trans (one_mul _).symm)
  exact ht ((inv_mul_eq_one₀ ((Group.isUnit t).map χ).ne_zero).mp ht')
variable {A:Type*} [AddCommGroup A] [Module ℂ A]
lemma sum_extract {ι:Type*} {s:Finset ι} {a:ι→ A} {f:G→ A}
    {χ:ι→ G →* ℂ} {i:ι}
    (hf:∀ g,f g = ∑ j ∈ s,χ j g • a j)
    (hsep:∀ j ∈ s,χ i = χ j→ i = j)
    (hs:i ∉ s→ a i = 0) :
    ∑ g,(χ i g)⁻¹ • f g = (Fintype.card G:ℂ) • a i:= by
  simp_rw [hf,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single i]
  · have hi (g:G):(χ i g)⁻¹ * χ i g = 1 :=
      inv_mul_cancel₀ ((Group.isUnit g).map (χ i)).ne_zero
    simp_rw [hi]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  · intro j hj hne
    rw [orthog (fun he => hne (hsep j hj he).symm),zero_smul]
  · intro hi
    rw [hs hi,smul_zero]
lemma exists_norm_eval {χ:G →* ℂ} {f:G→ A} {a:A}
    (h:∑ g,(χ g)⁻¹ • f g = (Fintype.card G:ℂ) • a)
    {E:Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (L:A →ₗ[ℂ] E) :
    ∃ g,‖L a‖ ≤ ‖L (f g)‖:= by
  have hu (g:G):‖χ g‖ = 1 :=
    (χ.isOfFinOrder (isOfFinOrder_of_finite g)).norm_eq_one
  obtain ⟨g,-,hg⟩:= Finset.univ.exists_max_image (fun g => ‖L (f g)‖) Finset.univ_nonempty
  have hpos:(0:ℝ) < Fintype.card G:= Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨g,le_of_mul_le_mul_left ?_ hpos⟩
  calc
    _ = ‖L ((Fintype.card G:ℂ) • a)‖:= by simp only [map_smul,norm_smul,Complex.norm_natCast]
    _ ≤ ∑ _:G,‖L (f g)‖:= by
      rw [← h,map_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun t ht => ?_)
      rw [map_smul,norm_smul,norm_inv,hu,inv_one,one_mul]
      exact hg t ht
    _ = _:= by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
end Characters
section Roots
variable {n:ℕ} [NeZero n]
lemma of_fin_order (z:rootsOfUnity n ℂ):IsOfFinOrder (z.val:ℂ) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,NeZero.pos n,by rw [← Units.val_pow_eq_pow_val,show z.val ^ n = 1 from z.property]; rfl⟩
lemma eq_of_pow_eq {i j:ℕ} (hi:i < n) (hj:j < n)
    (h:∀ z:rootsOfUnity n ℂ,(z.val:ℂ) ^ i = (z.val:ℂ) ^ j) :
    i = j:= by
  let hp:= Complex.isPrimitiveRoot_exp n NeZero.out
  exact hp.pow_inj hi hj (h hp.toRootsOfUnity)
end Roots
end OAT.RootGrid
open OAT.RootGrid
variable {A:Type*} [CommRing A] [Algebra ℂ A]
variable {E:Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
namespace Polynomial
private def rootChar (n i:ℕ):rootsOfUnity n ℂ →* ℂ where
  toFun z:= (z.val:ℂ) ^ i
  map_one':= by simp
  map_mul':= by intros; simp [mul_pow]
lemma sum_roots_extract {n:ℕ} [NeZero n] [Fintype (rootsOfUnity n ℂ)]
    {p:Polynomial A} (hp:p.natDegree < n) {i:ℕ} (hi:i < n) :
    ∑ z:rootsOfUnity n ℂ,((z.val:ℂ) ^ i)⁻¹ • p.eval (algebraMap ℂ A z.val) =
      (Fintype.card (rootsOfUnity n ℂ):ℂ) • p.coeff i:= by
  refine sum_extract (a:= p.coeff) (χ:= rootChar n) (s:= p.support) ?_ ?_ ?_
  · intro z
    rw [eval_eq_sum,sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def,mul_comm (p.coeff j),← map_pow]
    rfl
  · intro j hj heq
    exact eq_of_pow_eq hi ((le_natDegree_of_mem_supp _ hj).trans_lt hp) (DFunLike.congr_fun heq)
  · simp
lemma exists_root_norm_ge_coeff (p:Polynomial A) (i:ℕ) (L:A →ₗ[ℂ] E) :
    ∃ z:ℂ,IsOfFinOrder z ∧ ‖L (p.coeff i)‖ ≤ ‖L (p.eval (algebraMap ℂ A z))‖:= by
  let n:= max p.natDegree i + 1
  have hp:p.natDegree < n:= Nat.lt_succ_of_le (le_max_left ..)
  have hi:i < n:= Nat.lt_succ_of_le (le_max_right ..)
  have:NeZero n:= ⟨by omega⟩
  let:= Fintype.ofFinite (rootsOfUnity n ℂ)
  obtain ⟨z,hz⟩:= exists_norm_eval (χ:= rootChar n i) (sum_roots_extract hp hi) L
  exact ⟨_,of_fin_order z,hz⟩
end Polynomial
namespace MvPolynomial
variable {σ:Type*}
private def rootChar (n:ℕ) (d:σ →₀ ℕ):(σ→ rootsOfUnity n ℂ) →* ℂ where
  toFun z:= d.prod fun i k => ((z i).val:ℂ) ^ k
  map_one':= by simp
  map_mul':= by intros; simp [mul_pow,Finsupp.prod,Finset.prod_mul_distrib]
private lemma rootChar_single [Fintype σ] [DecidableEq σ] {n:ℕ} (d:σ →₀ ℕ)
    (i:σ) (z:rootsOfUnity n ℂ) :
    rootChar n d (fun j => if j = i then z else 1) = (z.val:ℂ) ^ d i:= by
  change d.prod _ = _
  rw [Finsupp.prod_pow,Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp
lemma sum_roots_extract [Finite σ] {n:ℕ} [NeZero n] [Fintype (σ→ rootsOfUnity n ℂ)]
    {p:MvPolynomial σ A} (hp:∀ i,p.degreeOf i < n) {d:σ →₀ ℕ} (hd:∀ i,d i < n) :
    ∑ z:σ→ rootsOfUnity n ℂ,(d.prod fun i k => ((z i).val:ℂ) ^ k)⁻¹ •
      eval (fun i => algebraMap ℂ A (z i).val) p =
    (Fintype.card (σ→ rootsOfUnity n ℂ):ℂ) • coeff d p:= by
  classical
  refine sum_extract (a:= fun e => coeff e p) (χ:= rootChar n) (s:= p.support) ?_ ?_ ?_
  · intro z
    conv_lhs => rw [p.as_sum,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [eval_monomial,Algebra.smul_def,mul_comm (coeff e p)]
    simp [rootChar,Finsupp.prod]
  · intro e he heq
    let:= Fintype.ofFinite σ
    ext i
    refine eq_of_pow_eq (hd i) ((le_degreeOf_of_mem_support i he).trans_lt (hp i)) ?_
    intro z
    rw [← rootChar_single,← rootChar_single,heq]
  · exact notMem_support_iff.mp
lemma exists_root_norm_ge_coeff_of_degreeOf_lt [Finite σ] {n:ℕ} [NeZero n]
    {p:MvPolynomial σ A} (hp:∀ i,p.degreeOf i < n) {d:σ →₀ ℕ} (hd:∀ i,d i < n)
    (L:A →ₗ[ℂ] E) :
    ∃ z:σ→ rootsOfUnity n ℂ,‖L (coeff d p)‖ ≤
      ‖L (eval (fun i => algebraMap ℂ A (z i).val) p)‖:= by
  let:= Fintype.ofFinite (σ→ rootsOfUnity n ℂ)
  exact exists_norm_eval (χ:= rootChar n d) (sum_roots_extract hp hd) L
lemma exists_root_norm_ge_coeff (p:MvPolynomial σ A) (d:σ →₀ ℕ) (L:A →ₗ[ℂ] E) :
    ∃ z:σ→ ℂ,(∀ i,IsOfFinOrder (z i)) ∧
      ‖L (coeff d p)‖ ≤ ‖L (eval (fun i => algebraMap ℂ A (z i)) p)‖:= by
  classical
  by_cases hd:d ∈ p.support
  swap
  · refine ⟨fun _ => 1,fun _ => by simp,?_⟩
    simp [notMem_support_iff.mp hd]
  obtain ⟨s,q,rfl⟩:= exists_finset_rename p
  rw [support_rename_of_injective Subtype.val_injective] at hd
  obtain ⟨e,he,rfl⟩:= Finset.mem_image.mp hd
  have hq:∀ i,q.degreeOf i < q.totalDegree + 1 :=
    fun i => Nat.lt_succ_of_le (q.degreeOf_le_totalDegree i)
  obtain ⟨z,hz⟩:= exists_root_norm_ge_coeff_of_degreeOf_lt hq
    (fun i => (le_degreeOf_of_mem_support i he).trans_lt (hq i)) L
  let z' (i:σ):= if h:i ∈ s then z ⟨i,h⟩ else 1
  refine ⟨fun i => (z' i).val,fun _ => of_fin_order _,?_⟩
  have heq:coeff (Finsupp.mapDomain Subtype.val e) (rename Subtype.val q) = coeff e q :=
    coeff_rename_mapDomain _ Subtype.val_injective q e
  rwa [eval_rename,heq,
    show (fun i => algebraMap ℂ A (z' i).val) ∘ (Subtype.val:s→ σ) =
      (fun i => algebraMap ℂ A (z i).val) by funext i; simp [z']]
end MvPolynomial
end
end
end

-- CurvePeriods.Bridge.Height
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open MvPolynomial
open scoped Matrix Matrix.Norms.Operator OAT.MvPolynomialNorm Kronecker
variable {m n k l ι V:Type*} {b b':ℝ} {d d':qbar}
variable {A:Matrix m n (MvPolynomial V qbar)}
theorem C_mem_ints:C d ∈ ints V ↔ IsIntegral ℤ d :=
  C_mem_coeffsSubring
theorem ints_mul {x y:(MvPolynomial V qbar)} (h:C d * x ∈ ints V) (h':C d' * y ∈ ints V) :
    C (d * d') * (x * y) ∈ ints V:= by
  rw [map_mul,mul_mul_mul_comm]
  exact mul_mem h h'
theorem clears_one:Clears 1 A ↔ ∀ i j,A i j ∈ ints V:= by
  simp only [Clears,map_one,one_mul]
namespace Clears
theorem zero:Clears d (0:Matrix m n (MvPolynomial V qbar)):= by
  intro i j
  rw [Matrix.zero_apply,mul_zero]
  exact zero_mem _
theorem one [DecidableEq m]:Clears 1 (1:Matrix m m (MvPolynomial V qbar)):= by
  refine clears_one.mpr fun i j ↦ ?_
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
theorem mul_right (h:Clears d A) (h':IsIntegral ℤ d'):Clears (d * d') A:= by
  intro i j
  rw [map_mul,mul_right_comm]
  exact mul_mem (h i j) (C_mem_ints.mpr h')
theorem add {B:Matrix m n (MvPolynomial V qbar)} (h:Clears d A) (h':Clears d B) :
    Clears d (A + B):= by
  intro i j
  rw [Matrix.add_apply,mul_add]
  exact add_mem (h i j) (h' i j)
theorem sum {s:Finset ι} {A:ι→ Matrix m n (MvPolynomial V qbar)} (h:∀ i ∈ s,Clears d (A i)) :
    Clears d (∑ i ∈ s,A i):= by
  intro i j
  rw [Matrix.sum_apply,Finset.mul_sum]
  exact sum_mem fun t ht ↦ h t ht i j
theorem mul [Fintype n] {B:Matrix n k (MvPolynomial V qbar)} (h:Clears d A) (h':Clears d' B) :
    Clears (d * d') (A * B):= by
  intro i j
  rw [Matrix.mul_apply,Finset.mul_sum]
  exact sum_mem fun t _ ↦ ints_mul (h i t) (h' t j)
theorem kronecker {B:Matrix k l (MvPolynomial V qbar)} (h:Clears d A) (h':Clears d' B) :
    Clears (d * d') (A ⊗ₖ B) :=
  fun i j ↦ ints_mul (h i.1 j.1) (h' i.2 j.2)
theorem submatrix (h:Clears d A) (u:k→ m) (v:l→ n) :
    Clears d (A.submatrix u v) :=
  fun i j ↦ h (u i) (v j)
theorem blockDiagonal [DecidableEq ι] {A:ι→ Matrix m n (MvPolynomial V qbar)} (h:∀ i,Clears d (A i)) :
    Clears d (Matrix.blockDiagonal A):= by
  intro i j
  rw [Matrix.blockDiagonal_apply]
  split
  · exact h _ _ _
  · rw [mul_zero]; exact zero_mem _
end Clears
section
variable {R S F:Type*} [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]
theorem mapMat_kronecker (f:F) (A:Matrix m n R) (B:Matrix k l R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f :=
  Matrix.ext fun i j ↦ map_mul f (A i.1 j.1) (B i.2 j.2)
theorem mapMat_sum (f:F) (s:Finset ι) (A:ι→ Matrix m n R) :
    (∑ i ∈ s,A i).map f = ∑ i ∈ s,(A i).map f :=
  Matrix.ext fun i j ↦ by simp only [Matrix.map_apply,Matrix.sum_apply,map_sum]
end
variable [Fintype m] [Fintype n] [Fintype k] [Fintype l]
namespace House
theorem mono (h:House b A) (hle:b ≤ b'):House b' A :=
  fun σ ↦ (h σ).trans (Real.exp_le_exp.mpr hle)
theorem zero:House b (0:Matrix m n (MvPolynomial V qbar)):= by
  intro σ
  rw [Matrix.map_zero _ (map_zero _),norm_zero]
  exact (Real.exp_pos _).le
theorem one [DecidableEq m]:House 0 (1:Matrix m m (MvPolynomial V qbar)):= by
  intro σ
  rw [Matrix.map_one _ (map_zero _) (map_one _),Real.exp_zero]
  exact Matrix.opNorm_one_le
theorem mul {B:Matrix n k (MvPolynomial V qbar)} (h:House b A) (h':House b' B) :
    House (b + b') (A * B):= by
  intro σ
  rw [Matrix.map_mul,Real.exp_add]
  exact (Matrix.linfty_opNorm_mul ..).trans
    (mul_le_mul (h σ) (h' σ) (norm_nonneg _) (Real.exp_pos _).le)
theorem kronecker {B:Matrix k l (MvPolynomial V qbar)} (h:House b A) (h':House b' B) :
    House (b + b') (A ⊗ₖ B):= by
  intro σ
  rw [mapMat_kronecker,Real.exp_add]
  exact (Matrix.opNorm_kronecker_le ..).trans
    (mul_le_mul (h σ) (h' σ) (norm_nonneg _) (Real.exp_pos _).le)
theorem submatrix (h:House b A) (u:k→ m) {v:l→ n} (hv:Function.Injective v) :
    House b (A.submatrix u v) :=
  fun σ ↦ ((A.map (map σ)).opNorm_submatrix_le u hv).trans (h σ)
theorem blockDiagonal [Fintype ι] [DecidableEq ι] {A:ι→ Matrix m n (MvPolynomial V qbar)}
    (h:∀ i,House b (A i)):House b (Matrix.blockDiagonal A):= by
  intro σ
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  exact Matrix.opNorm_blockDiagonal_le (Real.exp_pos _).le fun i ↦ h i σ
theorem sum {s:Finset ι} {A:ι→ Matrix m n (MvPolynomial V qbar)} (h:∀ i ∈ s,House b (A i))
    (hle:s.card * Real.exp b ≤ Real.exp b') :
    House b' (∑ i ∈ s,A i):= by
  intro σ
  rw [mapMat_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ hle)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ h i hi σ
end House
namespace Budget
theorem mono (h:Budget b d A) (hle:b ≤ b'):Budget b' d A :=
  ⟨h.den.mono hle,h.clears,h.house.mono hle⟩
theorem height (h:Budget b d A):GateHeight b A:= ⟨d,h⟩
theorem zero (h:Den b d):Budget b d (0:Matrix m n (MvPolynomial V qbar)) :=
  ⟨h,.zero,.zero⟩
theorem one [DecidableEq m]:Budget 0 1 (1:Matrix m m (MvPolynomial V qbar)) :=
  ⟨.one,.one,.one⟩
theorem mul {B:Matrix n k (MvPolynomial V qbar)} (h:Budget b d A) (h':Budget b' d' B) :
    Budget (b + b') (d * d') (A * B) :=
  ⟨h.den.mul h'.den,h.clears.mul h'.clears,h.house.mul h'.house⟩
theorem kronecker {B:Matrix k l (MvPolynomial V qbar)} (h:Budget b d A) (h':Budget b' d' B) :
    Budget (b + b') (d * d') (A ⊗ₖ B) :=
  ⟨h.den.mul h'.den,h.clears.kronecker h'.clears,h.house.kronecker h'.house⟩
theorem submatrix (h:Budget b d A) (u:k→ m) {v:l→ n} (hv:Function.Injective v) :
    Budget b d (A.submatrix u v) :=
  ⟨h.den,h.clears.submatrix u v,h.house.submatrix u hv⟩
theorem blockDiagonal [Fintype ι] [DecidableEq ι] {A:ι→ Matrix m n (MvPolynomial V qbar)}
    (hd:Den b d) (h:∀ i,Budget b d (A i)):Budget b d (Matrix.blockDiagonal A) :=
  ⟨hd,.blockDiagonal (fun i ↦ (h i).clears),.blockDiagonal (fun i ↦ (h i).house)⟩
theorem sum {s:Finset ι} {A:ι→ Matrix m n (MvPolynomial V qbar)}
    (hd:Den b' d) (h:∀ i ∈ s,Budget b d (A i))
    (hle:s.card * Real.exp b ≤ Real.exp b') :
    Budget b' d (∑ i ∈ s,A i) :=
  ⟨hd,.sum (fun i hi ↦ (h i hi).clears),.sum (fun i hi ↦ (h i hi).house) hle⟩
end Budget
namespace GateHeight
theorem mono (h:GateHeight b A) (hle:b ≤ b'):GateHeight b' A :=
  let ⟨_,h⟩:= h; (h.mono hle).height
theorem zero:GateHeight 0 (0:Matrix m n (MvPolynomial V qbar)) :=
  (Budget.zero .one).height
theorem one [DecidableEq m]:GateHeight 0 (1:Matrix m m (MvPolynomial V qbar)) :=
  Budget.one.height
theorem mul {B:Matrix n k (MvPolynomial V qbar)} (h:GateHeight b A) (h':GateHeight b' B) :
    GateHeight (b + b') (A * B) :=
  let ⟨_,h⟩:= h; let ⟨_,h'⟩:= h'
  (h.mul h').height
theorem kronecker {B:Matrix k l (MvPolynomial V qbar)} (h:GateHeight b A) (h':GateHeight b' B) :
    GateHeight (b + b') (A ⊗ₖ B) :=
  let ⟨_,h⟩:= h; let ⟨_,h'⟩:= h'
  (h.kronecker h').height
theorem submatrix (h:GateHeight b A) (u:k→ m) {v:l→ n} (hv:Function.Injective v) :
    GateHeight b (A.submatrix u v) :=
  let ⟨_,h⟩:= h; (h.submatrix u hv).height
end GateHeight
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Bridge.Affine
section
section
noncomputable section
namespace OAT.CurvePeriods.Clock
open PolyAction MvPolynomial
open scoped Matrix
variable {I C Y:Type} {R S:Type*}
section
variable [CommSemiring R]
variable {M N:Matrix (Alphabet I C Y) (Alphabet I C Y) R}
namespace Upper
theorem grade_single_le (h:Upper M) (i:I) (c:Option C) {x y} (hxy:M x y ≠ 0) :
    grade i c (Finsupp.single y 1) ≤ grade i c (Finsupp.single x 1):= by
  classical
  cases c with
  | none => simp [totalGrade_single,h.sample_eq hxy]
  | some c =>
    by_cases hy:y = (.inl c,i)
    · subst y; rw [h.scalar_eq hxy]
    · simp [Finsupp.single_apply,hy]
theorem inFlag (h:Upper M) {x y} (hxy:M x y ≠ 0)
    {i:I} {c:C} (hx:InFlag i c x):InFlag i c y:= by
  rcases y with ⟨c' | z,j⟩
  · rwa [h.scalar_eq hxy] at hx
  · change j = i
    rw [← show x.2 = j from h.sample_eq hxy]
    rcases x with ⟨c' | z',j'⟩
    · exact hx.1
    · exact hx
theorem flag_single_le (h:Upper M) (i:I) (c:C) {x y} (hxy:M x y ≠ 0) :
    flag i c (Finsupp.single x 1) ≤ flag i c (Finsupp.single y 1):= by
  classical
  rw [flag_single,flag_single]
  split
  · rename_i hx
    rw [if_pos (h.inFlag hxy hx)]
  · exact Nat.zero_le _
variable [Fintype I] [Fintype C] [Fintype Y]
theorem grade_le_of_affine (h:Upper M) {v:Alphabet I C Y→ R} (i:I) (c:Option C)
    {d e:Mon I C Y} (he:e ∈ (monoEval d (affine M v)).support) :
    grade i c e ≤ grade i c d:= by
  refine mem_support_monoEval_affine_rel (fun a b ↦ grade i c b ≤ grade i c a)
    le_rfl ?_ (fun _ _ ↦ h.grade_single_le i c) ?_ he
  · intro _ _ _ _ h₁ h₂; rw [map_add,map_add]; exact add_le_add h₁ h₂
  · intro _ _; rw [map_zero]; exact Nat.zero_le _
theorem closedOn (h:Upper M) (k:Clock I C Y) (v:Alphabet I C Y→ R) :
    ClosedOn (Idx.val (k:= k)) (Idx.val (k:= k)) (affine M v) :=
  fun d e he ↦ ⟨⟨e,fun i c ↦ (h.grade_le_of_affine i c he).trans (d.mem i c)⟩,rfl⟩
theorem flag_le_of_linear (h:Upper M) (i:I) (c:C)
    {d e:Mon I C Y} (he:e ∈ (monoEval d (affine M 0)).support) :
    flag i c d ≤ flag i c e:= by
  refine mem_support_monoEval_affine_rel (fun a b ↦ flag i c a ≤ flag i c b)
    le_rfl ?_ (fun _ _ ↦ h.flag_single_le i c) (fun _ hn ↦ (hn rfl).elim) he
  intro _ _ _ _ h₁ h₂; rw [map_add,map_add]; exact add_le_add h₁ h₂
end Upper
variable [Fintype I] [Fintype C] [Fintype Y] (k:Clock I C Y)
theorem aff_apply (M:Matrix (Alphabet I C Y) (Alphabet I C Y) R) (v) (d e) :
    k.aff M v d e = coeff d.val (monoEval e.val (affine M v)):= rfl
theorem aff_mul (h:Upper N) (M:Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v w:Alphabet I C Y→ R) :
    k.aff M v * k.aff N w = k.aff (N * M) (N *ᵥ v + w):= by
  rw [aff,aff,aff,← Matrix.transpose_mul,
    subMat_mul_of_closed Idx.val_injective (h.closedOn k w)]
  simp_rw [bind₁_affine_affine]
theorem aff_map [CommSemiring S] (M:Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v) (f:R →+* S) :
    (k.aff M v).map f = k.aff (M.map f) (f ∘ v):= by
  rw [aff,Matrix.transpose_map,map_subMat,aff]
  simp_rw [map_affine]
theorem aff_zero_map [CommSemiring S] (M:Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (f:R →+* S) :
    (k.aff M 0).map f = k.aff (M.map f) 0:= by
  rw [aff_map,show f ∘ (0:Alphabet I C Y→ R) = 0 from funext fun _ ↦ map_zero f]
theorem aff_rise (h:Upper M) (v:Alphabet I C Y→ R):Routed RiseRel (k.aff M v) :=
  fun _ _ hne i c ↦ Nat.add_le_add_right
    (h.grade_le_of_affine i c (mem_support_iff.mpr hne)) _
theorem aff_zero_drop (h:Upper M):Routed (DropRel 0) (k.aff M 0) :=
  fun _ _ hne i c ↦ h.flag_le_of_linear i c (mem_support_iff.mpr hne)
theorem shift_mul_aff (h:Upper M) (u v:Alphabet I C Y→ R) :
    k.shift u * k.aff M v = k.aff M (M *ᵥ u + v):= by
  classical
  rw [shift_eq,aff_mul _ h,Matrix.mul_one]
theorem aff_mul_shift (M:Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v u:Alphabet I C Y→ R) :
    k.aff M v * k.shift u = k.aff M (v + u):= by
  classical
  rw [shift_eq,aff_mul _ Upper.one,Matrix.one_mul,Matrix.one_mulVec]
theorem aff_comm_shift (h:Upper M) (v) {u:Alphabet I C Y→ R}
    (hu:∀ y i,u (.inr y,i) = 0) :
    k.aff M v * k.shift u = k.shift u * k.aff M v:= by
  rw [aff_mul_shift,shift_mul_aff _ h,h.mulVec_eq hu,add_comm]
theorem shift_mul (u v:Alphabet I C Y→ R) :
    k.shift u * k.shift v = k.shift (u + v):= by
  classical
  rw [k.shift_eq u,aff_mul_shift,shift_eq]
theorem shift_map [CommSemiring S] (u:Alphabet I C Y→ R) (f:R →+* S) :
    (k.shift u).map f = k.shift (f ∘ u):= by
  classical
  rw [shift_eq,aff_map,Matrix.map_one _ (map_zero f) (map_one f),shift_eq]
theorem shift_rise (u:Alphabet I C Y→ R):Routed RiseRel (k.shift u):= by
  classical
  rw [shift_eq]
  exact aff_rise _ Upper.one _
theorem shift_apply (u:Alphabet I C Y→ R) (d e:k.Idx) :
    k.shift u d e = (e.val.choose d.val:R) * monoEval (e.val - d.val) u:= by
  classical
  rw [shift_eq,aff_apply]
  exact coeff_monoEval_affine_shift ..
theorem shift_zero_row (u:Alphabet I C Y→ R) (e:k.Idx) :
    k.shift u 0 e = monoEval e.val u:= by
  simp [shift_apply]
theorem shift_eq_zero (u:Alphabet I C Y→ R) {d e:k.Idx} (h:¬d.val ≤ e.val) :
    k.shift u d e = 0:= by
  rw [shift_apply,Finsupp.choose_eq_zero_iff.mpr h,Nat.cast_zero,zero_mul]
theorem yLift_mul (M N:I→ Matrix Y Y R) :
    k.yLift (fun i ↦ M i * N i) = k.yLift N * k.yLift M:= by
  rw [yLift,yLift,yLift,aff_mul _ (yMat_upper M),Matrix.mulVec_zero,zero_add,yMat_mul]
theorem yLift_map [CommSemiring S] (M:I→ Matrix Y Y R) (f:R →+* S) :
    (k.yLift M).map f = k.yLift (fun i ↦ (M i).map f):= by
  rw [yLift,aff_zero_map,yMat_map,yLift]
variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]
@[simp] theorem aff_one:k.aff (R:= R) 1 0 = 1:= by
  rw [aff,affine_one,subMat_X _ Idx.val_injective,Matrix.transpose_one]
theorem shift_zero:k.shift (R:= R) 0 = 1:= by
  rw [shift_eq,aff_one]
theorem yLift_one:k.yLift (R:= R) (fun _ ↦ 1) = 1:= by
  rw [yLift,yMat_one,aff_one]
end
variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R] [CommRing S]
variable {a b c:Clock I C Y} {q r:I→ ℕ}
public def center (u:Alphabet I C Y→ R) (F:Matrix b.Idx a.Idx R):Matrix b.Idx a.Idx R :=
  b.shift u * F * a.shift (-u)
theorem center_mul_shift (u:Alphabet I C Y→ R) (F:Matrix b.Idx a.Idx R) :
    center u F * a.shift u = b.shift u * F:= by
  classical
  rw [center,Matrix.mul_assoc,shift_mul,neg_add_cancel,shift_zero,Matrix.mul_one]
theorem center_one [DecidableEq I] [DecidableEq C] [DecidableEq Y]
    (u:Alphabet I C Y→ R):center u (1:Matrix a.Idx a.Idx R) = 1:= by
  rw [center,Matrix.mul_one,shift_mul,add_neg_cancel,shift_zero]
theorem center_mul (u:Alphabet I C Y→ R)
    (F:Matrix c.Idx b.Idx R) (G:Matrix b.Idx a.Idx R) :
    center u (F * G) = center u F * center u G:= by
  rw [center,center.eq_1 u G,← Matrix.mul_assoc (center u F),← Matrix.mul_assoc (center u F),
    center_mul_shift,Matrix.mul_assoc (c.shift u) F G]
@[simp] theorem zero_center (F:Matrix b.Idx a.Idx R):center 0 F = F:= by
  classical simp [center,shift_zero]
theorem center_center (u v:Alphabet I C Y→ R) (F:Matrix b.Idx a.Idx R) :
    center u (center v F) = center (u + v) F:= by
  simp only [center,neg_add_rev,← shift_mul,Matrix.mul_assoc]
theorem center_map (u:Alphabet I C Y→ R) (F:Matrix b.Idx a.Idx R) (f:R →+* S) :
    (center u F).map f = center (f ∘ u) (F.map f):= by
  have h:f ∘ (-u) = -(f ∘ u):= funext fun _ ↦ map_neg f _
  rw [center,Matrix.map_mul,Matrix.map_mul,shift_map,shift_map,h,center]
public def symbol (F:Matrix b.Idx a.Idx R):Matrix b.Idx a.Idx (MvPolynomial (Alphabet I C Y) R) :=
  center X (F.map MvPolynomial.C)
theorem eval₂_symbol (F:Matrix b.Idx a.Idx R) (f:R →+* S) (u:Alphabet I C Y→ S) :
    (symbol F).map (eval₂Hom f u) = center u (F.map f):= by
  rw [symbol,center_map]
  rw [show (eval₂Hom f u) ∘ X = u from funext (eval₂Hom_X' f u)]
  exact congrArg (center u) (Matrix.ext fun i j ↦ eval₂Hom_C f u (F i j))
theorem eval_symbol (F:Matrix b.Idx a.Idx R) (u:Alphabet I C Y→ R) :
    (symbol F).map (eval u) = center u F :=
  eval₂_symbol F (RingHom.id R) u
namespace Filtered
variable {F:Matrix b.Idx a.Idx R}
theorem drop_center (h:Filtered q F) (u:Alphabet I C Y→ R) :
    Routed (DropRel q) (center u F) :=
  h.drop u
theorem drop_here (h:Filtered q F):Routed (DropRel q) F:= by
  simpa only [zero_center] using h.drop_center 0
theorem one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    Filtered q (1:Matrix a.Idx a.Idx R) where
  rise:= .one RiseRel.refl
  drop u:= by
    change Routed _ (center u 1)
    rw [center_one]
    exact .one DropRel.refl
theorem mul {F:Matrix c.Idx b.Idx R} {G:Matrix b.Idx a.Idx R}
    (h:Filtered q F) (h':Filtered r G) :
    Filtered (q + r) (F * G) where
  rise:= h.rise.mul h'.rise (fun _ _ _ ↦ RiseRel.trans)
  drop u:= by
    change Routed _ (center u (F * G))
    rw [center_mul]
    exact (h.drop_center u).mul (h'.drop_center u) (fun _ _ _ ↦ DropRel.trans)
variable [Infinite R] [IsDomain R] in
theorem drop_symbol (h:Filtered q F):Routed (DropRel q) (symbol F):= by
  intro x y hne
  by_contra hxy
  apply hne
  apply MvPolynomial.funext
  intro u
  rw [map_zero]
  change (symbol F).map (eval u) x y = 0
  rw [eval_symbol]
  exact (h.drop_center u).eq_zero hxy
theorem map [Infinite R] [IsDomain R] (h:Filtered q F) (f:R →+* S) :
    Filtered q (F.map f) where
  rise:= h.rise.map f (map_zero f)
  drop u:= by
    change Routed _ (center u (F.map f))
    rw [← eval₂_symbol]
    exact h.drop_symbol.map _ (map_zero _)
theorem center (h:Filtered q F) (u:Alphabet I C Y→ R) :
    Filtered q (center u F) where
  rise :=
    let h₁:Routed RiseRel (b.shift u * F) :=
      (shift_rise b u).mul h.rise (fun _ _ _ ↦ RiseRel.trans)
    h₁.mul (shift_rise a _) (fun _ _ _ ↦ RiseRel.trans)
  drop v:= by
    change Routed _ (Clock.center v (Clock.center u F))
    rw [center_center]
    exact h.drop_center _
end Filtered
variable {M N:Matrix (Alphabet I C Y) (Alphabet I C Y) R}
    {v w:Alphabet I C Y→ R}
theorem center_aff (k:Clock I C Y) (hM:Upper M) (v u:Alphabet I C Y→ R) :
    center u (k.aff M v) = k.aff M (M *ᵥ u + v - u):= by
  rw [center,shift_mul_aff _ hM,aff_mul_shift,sub_eq_add_neg]
variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]
theorem inverse_vec (hMN:M * N = 1) (h:M *ᵥ w + v = 0) :
    N *ᵥ v + w = 0:= by
  have hNM:N * M = 1:= mul_eq_one_comm.mp hMN
  rw [add_comm] at h
  apply_fun (N *ᵥ ·) at h
  rwa [Matrix.mulVec_add,Matrix.mulVec_mulVec,hNM,Matrix.one_mulVec,Matrix.mulVec_zero] at h
theorem center_aff_conj (hM:Upper M) (hN:Upper N)
    (hMN:M * N = 1) (h:M *ᵥ w + v = 0)
    (u:Alphabet I C Y→ R) (F:Matrix b.Idx a.Idx R) :
    center u (b.aff M v * F * a.aff N w) =
      b.aff M 0 * center (M *ᵥ u + v) F * a.aff N 0:= by
  let t:= M *ᵥ u + v
  have left:b.shift u * b.aff M v = b.aff M 0 * b.shift t:= by
    rw [shift_mul_aff _ hM,aff_mul_shift,zero_add]
  have right:a.aff N w * a.shift (-u) = a.shift (-t) * a.aff N 0:= by
    have hu:N *ᵥ t + w = u:= by
      rw [show t = M *ᵥ u + v from rfl,Matrix.mulVec_add,Matrix.mulVec_mulVec,
        mul_eq_one_comm.mp hMN,Matrix.one_mulVec,add_assoc,inverse_vec hMN h,add_zero]
    rw [aff_mul_shift,shift_mul_aff _ hN,add_zero,Matrix.mulVec_neg]
    rw [show w + -u = -(N *ᵥ t) by rw [← hu,neg_add_rev,add_neg_cancel_left]]
  rw [center,← Matrix.mul_assoc (b.shift u),← Matrix.mul_assoc (b.shift u),left,
    Matrix.mul_assoc _ (a.aff N w),right]
  simp only [Matrix.mul_assoc,center,t]
theorem Filtered.aff_conj {F:Matrix b.Idx a.Idx R}
    (hF:Filtered q F) (hM:Upper M) (hN:Upper N)
    (hMN:M * N = 1) (h:M *ᵥ w + v = 0) :
    Filtered q (b.aff M v * F * a.aff N w) where
  rise :=
    let h₁:Routed RiseRel (b.aff M v * F) :=
      (aff_rise _ hM _).mul hF.rise (fun _ _ _ ↦ RiseRel.trans)
    h₁.mul (aff_rise _ hN _) (fun _ _ _ ↦ RiseRel.trans)
  drop u:= by
    change Routed _ (Clock.center u _)
    rw [center_aff_conj hM hN hMN h]
    rw [show q = 0 + q + 0 by simp]
    refine Routed.mul (p:= DropRel (0 + q)) ?_ (aff_zero_drop _ hN)
      (fun _ _ _ ↦ DropRel.trans)
    exact (aff_zero_drop _ hM).mul (hF.drop_center _) (fun _ _ _ ↦ DropRel.trans)
namespace Gauge
public def ofAffine (hM:Upper M) (hN:Upper N) (hMN:M * N = 1) (h:M *ᵥ w + v = 0) :
    Gauge I C Y R where
  g k:= k.aff M v
  back k:= k.aff N w
  g_back k:= by rw [aff_mul _ hN,mul_eq_one_comm.mp hMN,inverse_vec hMN h,aff_one]
  back_g k:= by rw [aff_mul _ hM,hMN,h,aff_one]
  comm_shift k:= aff_comm_shift k hM v
  conj hF:= hF.aff_conj hM hN hMN h
  back_conj hF:= hF.aff_conj hN hM (mul_eq_one_comm.mp hMN) (inverse_vec hMN h)
theorem ofAffine_g (hM:Upper M) (hN:Upper N) (hMN:M * N = 1) (h:M *ᵥ w + v = 0)
    (k:Clock I C Y) :
    (ofAffine hM hN hMN h).g k = k.aff M v:= rfl
theorem ofAffine_back (hM:Upper M) (hN:Upper N) (hMN:M * N = 1) (h:M *ᵥ w + v = 0)
    (k:Clock I C Y) :
    (ofAffine hM hN hMN h).back k = k.aff N w:= rfl
theorem back_comm_shift (G:Gauge I C Y R) (k:Clock I C Y)
    (hv:∀ y i,v (.inr y,i) = 0) :
    G.back k * k.shift v = k.shift v * G.back k:= by
  calc
    _ = G.back k * (k.shift v * G.g k) * G.back k:= by
      simp only [Matrix.mul_assoc,g_back,Matrix.mul_one]
    _ = _:= by
      rw [← G.comm_shift k hv,← Matrix.mul_assoc (G.back k),back_g,Matrix.one_mul]
end Gauge
end OAT.CurvePeriods.Clock
end
end
end

-- CurvePeriods.Bridge.Bounds
section
section
noncomputable section
namespace OAT.CurvePeriods
open PolyAction
open scoped Matrix Matrix.Norms.Operator OAT.MvPolynomialNorm
variable {I C Y:Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R V:Type*}
namespace Clock
section
variable [SeminormedCommRing R] [NormOneClass R]
variable (k:Clock I C Y) {B:ℝ}
variable {M:Matrix (Alphabet I C Y) (Alphabet I C Y) R} {v:Alphabet I C Y→ R}
theorem norm_aff_le_of_sum (hB:1 ≤ B) (h:∀ x,(∑ y,‖M x y‖) + ‖v x‖ ≤ B) :
    ‖k.aff M v‖ ≤ Fintype.card k.Idx * B ^ k.order :=
  Matrix.opNorm_le_card (by positivity) fun d e ↦
    norm_affMat_le_of_sum hB h (Idx.toMon k e) (Idx.toMon k d)
theorem norm_aff_le (hB:1 ≤ B) (hM:∀ x y,‖M x y‖ ≤ B) (hv:∀ x,‖v x‖ ≤ B) :
    ‖k.aff M v‖ ≤ Fintype.card k.Idx *
      ((Fintype.card (Alphabet I C Y) + 1:ℝ) * B) ^ k.order :=
  Matrix.opNorm_le_card (by positivity) fun d e ↦
    norm_affMat_le hB hM hv (Idx.toMon k e) (Idx.toMon k d)
theorem norm_shift_le (hB:0 ≤ B) (hv:∀ x,‖v x‖ ≤ B) :
    ‖k.shift v‖ ≤ Fintype.card k.Idx * (1 + B) ^ k.order:= by
  classical
  rw [shift_eq]
  apply norm_aff_le_of_sum _ (le_add_of_nonneg_right hB)
  intro x
  exact add_le_add ((Matrix.row_le_opNorm _ x).trans Matrix.opNorm_one_le) (hv x)
theorem norm_yMat_le (hB:1 ≤ B) {M:I→ Matrix Y Y R} (hM:∀ i,‖M i‖ ≤ B) :
    ‖yMat C M‖ ≤ B:= by
  classical
  rw [yMat_eq]
  apply Matrix.opNorm_blockDiagonal_le (by positivity)
  intro i
  apply (Matrix.opNorm_fromBlocks_le ..).trans
  rw [norm_zero,norm_zero,add_zero,zero_add]
  exact max_le (Matrix.opNorm_one_le.trans hB) (hM i)
theorem norm_yLift_le (hB:1 ≤ B) {M:I→ Matrix Y Y R} (hM:∀ i,‖M i‖ ≤ B) :
    ‖k.yLift M‖ ≤ Fintype.card k.Idx * B ^ k.order:= by
  apply norm_aff_le_of_sum _ hB
  intro x
  simpa using ((yMat C M).row_le_opNorm x).trans (norm_yMat_le hB hM)
end
section
variable [CommSemiring R] (k:Clock I C Y)
theorem yLift_graded [DecidableEq I] (P:ℕ→ R→ Prop)
    (zero:∀ n,P n 0) (one:P 0 1)
    (add:∀ {n a b},P n a→ P n b→ P n (a + b))
    (mul:∀ {m n a b},P m a→ P n b→ P (m + n) (a * b))
    (mono:∀ {m n a},P m a→ m ≤ n→ P n a)
    (i:I) {M:I→ Matrix Y Y R} (hM:∀ j x y,P (if j = i then 1 else 0) (M j x y)) (d e) :
    P (k.total i) (k.yLift M d e):= by
  classical
  refine mono ?_ (e.total_le i)
  rw [yLift,aff_apply]
  refine coeff_monoEval_graded (fun m ↦ P (totalGrade i m))
    (fun _ ↦ zero _) (by rwa [map_zero]) (fun h ↦ add h)
    (fun h h' ↦ by rw [map_add]; exact mul h h') ?_ _ _
  intro x
  refine coeff_affine_prop (P _) (zero _) ?_ (zero _)
  intro y
  rw [yMat_eq,Matrix.blockDiagonal_apply]
  split
  · rcases x with ⟨c | z,j⟩ <;> rcases y with ⟨c' | z',j'⟩
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.one_apply]
      split
      · exact mono one (Nat.zero_le _)
      · exact zero _
    · exact zero _
    · exact zero _
    · rw [totalGrade_single]; exact hM j z z'
  · exact zero _
open MvPolynomial
theorem weight_yLift [DecidableEq I] (w:(V →₀ ℕ) →+ ℕ) (i:I)
    {M:I→ Matrix Y Y (MvPolynomial V R)}
    (hM:∀ j x y,∀ n ∈ (M j x y).support,w n ≤ if j = i then 1 else 0) (d e) :
    ∀ n ∈ (k.yLift M d e).support,w n ≤ k.total i:= by
  classical
  refine yLift_graded k (fun m a ↦ ∀ n ∈ support a,w n ≤ m)
    (by simp) ?_ ?_ ?_ (fun h hle n hn ↦ (h n hn).trans hle) i hM d e
  · intro n hn
    have:n = 0:= by
      by_contra h
      exact mem_support_iff.mp hn (by simp [coeff_one,Ne.symm h])
    rw [this,map_zero]
  · intro _ _ _ ha hb n hn
    exact (Finset.mem_union.mp (support_add hn)).elim (ha n) (hb n)
  · intro _ _ _ _ ha hb n hn
    obtain ⟨p,hp,q,hq,rfl⟩:= mem_support_mul hn
    rw [map_add]
    exact add_le_add (ha p hp) (hb q hq)
variable {v:Alphabet I C Y→ MvPolynomial V R} {D:ℕ}
theorem degree_aff_le {M:Matrix (Alphabet I C Y) (Alphabet I C Y) (MvPolynomial V R)}
    (hM:∀ x y,(M x y).totalDegree ≤ D) (hv:∀ x,(v x).totalDegree ≤ D) (d e) :
    (k.aff M v d e).totalDegree ≤ k.order * D :=
  totalDegree_affMat_le hM hv (Idx.toMon k e) (Idx.toMon k d)
theorem degree_shift_le (hv:∀ x,(v x).totalDegree ≤ D) (d e) :
    (k.shift v d e).totalDegree ≤ k.order * D:= by
  classical
  rw [shift_eq]
  refine degree_aff_le k ?_ hv d e
  intro x y
  rw [Matrix.one_apply]
  split <;> simp
end
section
open Bridge MvPolynomial
variable (k:Clock I C Y) {v:Alphabet I C Y→ MvPolynomial V qbar}
theorem clears_aff {M:Matrix (Alphabet I C Y) (Alphabet I C Y) (MvPolynomial V qbar)}
    (hM:∀ x y,M x y ∈ ints V) (hv:∀ x,v x ∈ ints V) :
    Clears 1 (k.aff M v):= by
  rw [clears_one]
  intro d e
  rw [aff_apply]
  refine coeff_monoEval_graded (fun _ a ↦ a ∈ ints V)
    (fun _ ↦ zero_mem _) (one_mem _) (fun h ↦ add_mem h) (fun h ↦ mul_mem h) ?_ _ _
  exact fun x ↦ coeff_affine_prop (· ∈ ints V) (zero_mem _) (hM x) (hv x)
theorem clears_shift (hv:∀ x,v x ∈ ints V):Clears 1 (k.shift v):= by
  classical
  rw [shift_eq]
  exact clears_aff k (clears_one.mp Clears.one) hv
end
end Clock
namespace Bridge
open MvPolynomial
theorem map_int_mem (p:MvPolynomial V ℤ):map (Int.castRingHom qbar) p ∈ ints V:= by
  refine mem_ints.mpr fun e ↦ ?_
  rw [coeff_map_apply]
  exact isIntegral_intCast _
theorem Clears.of_int {m n:Type*} (A:Matrix m n (MvPolynomial V ℤ)) :
    Clears 1 (A.map (map (Int.castRingHom qbar))) :=
  clears_one.mpr fun x y ↦ map_int_mem (A x y)
end Bridge
namespace Clock
variable [CommRing R]
section
variable {S:Type*} [CommRing S] [Algebra R S] {m n p:Type*} [Fintype n]
theorem matrix_linear_mul (f:S →ₗ[R] R) (A:Matrix m n R) (B:Matrix n p S) :
    (A.map (algebraMap R S) * B).map f = A * B.map f :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,← Algebra.smul_def,map_smul,
      smul_eq_mul]
theorem matrix_mul_linear (f:S →ₗ[R] R) (A:Matrix m n S) (B:Matrix n p R) :
    (A * B.map (algebraMap R S)).map f = A.map f * B:= by
  apply Matrix.transpose_injective
  rw [← Matrix.transpose_map,Matrix.transpose_mul,← Matrix.transpose_map,
    matrix_linear_mul,Matrix.transpose_mul,Matrix.transpose_map]
theorem center_linear {a b:Clock I C Y} (f:S →ₗ[R] R)
    (u:Alphabet I C Y→ R) (F:Matrix b.Idx a.Idx S) :
    center u (F.map f) = (center (algebraMap R S ∘ u) F).map f:= by
  have h:-(algebraMap R S ∘ u) = algebraMap R S ∘ (-u) :=
    funext fun x ↦ (map_neg (algebraMap R S) (u x)).symm
  rw [center,center,h,← shift_map,← shift_map,matrix_mul_linear,matrix_linear_mul]
end
section
variable (k:Clock I C Y)
    {M:Matrix (Alphabet I C Y) (Alphabet I C Y) R}
    {v:Alphabet I C Y→ R} {z:R} {i:I}
omit [Fintype I] [Fintype C] [Fintype Y] in
theorem dvd_monoEval (h:∀ x,x.2 = i→ z ∣ v x) (c:C) (d:Mon I C Y) :
    z ^ flag i c d ∣ monoEval d v:= by
  classical
  induction d using Finsupp.induction_single_one with
  | zero => simp
  | step d x ih =>
    rw [map_add,flag_single,pow_add,monoEval_add,monoEval_single,pow_one]
    apply mul_dvd_mul ih
    split
    · rename_i hx
      rw [pow_one]
      apply h
      rcases x with ⟨c' | y,_⟩
      · exact hx.1
      · exact hx
    · rw [pow_zero]; exact one_dvd _
theorem dvd_shift (h:∀ x,x.2 = i→ z ∣ v x) (c:C) (d e:k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ k.shift v d e:= by
  by_cases hle:d.val ≤ e.val
  · have hf:= congrArg (flag i c) (tsub_add_cancel_of_le hle)
    rw [map_add] at hf
    have:flag i c e.val - flag i c d.val = flag i c (e.val - d.val):= by omega
    rw [this,shift_apply]
    exact dvd_mul_of_dvd_right (dvd_monoEval h c _) _
  · rw [shift_eq_zero _ _ hle]
    exact dvd_zero _
theorem dvd_aff (hM:Upper M) (h:∀ x,x.2 = i→ z ∣ v x) (c:C) (d e:k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ k.aff M v d e:= by
  have:k.aff M v = k.aff M 0 * k.shift v:= by rw [aff_mul_shift,zero_add]
  rw [this,Matrix.mul_apply]
  apply Finset.dvd_sum
  intro f _
  by_cases h0:k.aff M 0 d f = 0
  · rw [h0,zero_mul]; exact dvd_zero _
  have hf:flag i c f.val ≤ flag i c d.val:= aff_zero_drop k hM h0 i c
  apply dvd_mul_of_dvd_right
  exact (pow_dvd_pow z (Nat.sub_le_sub_left hf _)).trans (dvd_shift k h c f e)
variable [DecidableEq Y]
theorem dvd_center_yLift {M:I→ Matrix Y Y R} (h:∀ x y,z ∣ (M i - 1) x y)
    (u:Alphabet I C Y→ R) (c:C) (d e:k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ center u (k.yLift M) d e:= by
  classical
  rw [yLift,center_aff k (yMat_upper _),add_zero]
  refine dvd_aff k (yMat_upper _) ?_ c d e
  intro x hx
  have:yMat C M *ᵥ u - u = (yMat C M - yMat C (fun _ ↦ 1)) *ᵥ u:= by
    rw [Matrix.sub_mulVec,yMat_one,Matrix.one_mulVec]
  rw [this]
  apply Finset.dvd_sum
  intro y _
  apply dvd_mul_of_dvd_left
  beta_reduce
  rw [Matrix.sub_apply,yMat_eq,yMat_eq,Matrix.blockDiagonal_apply,Matrix.blockDiagonal_apply]
  split
  · rw [hx]
    rcases x with ⟨c' | v,j⟩ <;> rcases y with ⟨c'' | w,j'⟩
    · simp
    · simp
    · simp
    · exact h v w
  · simp
end
open PowerSeries
theorem filtered_yLift_coeff [DecidableEq Y] (k:Clock I C Y)
    {M:I→ Matrix Y Y (PowerSeries R)} {l:I→ ℕ} (hl:∀ i,0 < l i)
    (h:∀ i x y,X ^ l i ∣ (M i - 1) x y) (n:ℕ) :
    Filtered (fun i ↦ n / l i) ((k.yLift M).map (coeff n)) where
  rise:= (aff_rise k (yMat_upper M) 0).map _ (map_zero _)
  drop u:= by
    change Routed _ (center u _)
    rw [center_linear]
    intro d e hne i c
    by_contra hle
    apply hne
    rw [Matrix.map_apply]
    have hd:= dvd_center_yLift k (h i) (algebraMap R (PowerSeries R) ∘ u) c d e
    rw [← pow_mul,Nat.mul_comm,X_pow_dvd_iff] at hd
    apply hd n
    rw [← Nat.div_lt_iff_lt_mul (hl i)]
    beta_reduce at hle
    omega
end Clock
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Bridge.MaskCost
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Pace Seed Clock Asymptotics Filter
open scoped Matrix Matrix.Norms.Operator OAT.MvPolynomialNorm
variable {L:ℕ}
theorem M_le (p:Pace L):(M p:ℝ) ≤ lam L ^ 20 * p.N :=
  Nat.floor_le (mul_nonneg (pow_nonneg (lam_pos L).le _) (Nat.cast_nonneg _))
theorem M_le_N (p:Pace L):M p ≤ p.N :=
  Nat.cast_le (α:= ℝ) |>.mp ((M_le p).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (lam_pos L).le (lam_le_one L))))
theorem sublight_M (L:ℕ):Sublight (fun p:Pace L ↦ (M p:ℝ)) :=
  (N_sublight L).nat_mono M_le_N
theorem M_eq (L:ℕ):∀ᶠ p in fast L,(M p:ℝ) = lam L ^ 20 * p.N:= by
  let d:= ((2:ℕ) ^ (L ^ 2)) ^ 20
  have hd:0 < d:= by unfold d; positivity
  filter_upwards [eventually_dvd L hd] with p hp
  have dvd:d ∣ p.N:= by rw [← p.N_eq 0]; exact dvd_mul_of_dvd_right (hp 0) _
  have he:((p.N / d:ℕ):ℝ) = lam L ^ 20 * p.N:= by
    rw [Nat.cast_div_charZero dvd,lam,inv_pow,div_eq_inv_mul]
    simp [d]
  rw [M,← he,Nat.floor_natCast]
theorem tendsto_M (L:ℕ):Tendsto M (fast L) atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_N L)).const_mul_atTop (pow_pos (lam_pos L) 20))
namespace Tiles
theorem sublight_head (t:Tiles) (L:ℕ) :
    Sublight (fun p:Pace L ↦ (Fintype.card (t.Head p):ℝ)):= by
  simp only [Head,Buffer,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact (Sublight.const _).mul (sublight_M L)
theorem sublight_slot (t:Tiles) (L:ℕ) :
    Sublight (fun p:Pace L ↦ (Fintype.card (t.Slot p):ℝ)):= by
  exact ((t.sublight_head L).mul (Sublight.const (Fintype.card t.Track))).congr fun p ↦ by
    simp [Slot]
end Tiles
variable {Y:Type}
public def LightMask (k:Pace L→ StageClock L Y):Prop :=
  (fun p ↦ ((k p).order:ℝ)) =o[fast L] light
namespace LightMask
variable {k:Pace L→ StageClock L Y}
theorem of_total (h:∀ i,(fun p ↦ ((k p).total i:ℝ)) =o[fast L] light) :
    LightMask k:= by
  unfold LightMask
  simp only [order,Nat.cast_sum]
  convert IsLittleO.sum (s:= Finset.univ)
    (A:= fun i p ↦ ((k p).total i:ℝ)) (fun i _ ↦ h i) using 1 <;> try rfl
  funext p
  simp only [Finset.sum_apply]
theorem bound (h:LightMask k) (d:ℕ) :
    ∀ᶠ p in fast L,(k p).order * d ≤ p.N:= by
  filter_upwards [little_light_bound (IsLittleO.const_mul_left h (d:ℝ)) zero_lt_one] with p hp
  rw [← Nat.cast_le (α:= ℝ),Nat.cast_mul,mul_comm]
  rw [one_mul] at hp
  exact hp.trans p.light_le
theorem card [Fintype Y] (h:LightMask k) :
    Sublight (fun p ↦ (Fintype.card (k p).Idx:ℝ)):= by
  have hs:Sublight (fun p ↦ ((k p).order:ℝ)) :=
    (Sublight.exp h).mono (fun _ ↦ Nat.cast_nonneg _) fun _ ↦
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine Sublight.nat_mono ?_ (fun p ↦ Idx.card_le _)
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact (hs.add (Sublight.const 1)).pow _
end LightMask
theorem light_aMask (L:ℕ) (Y:Type):LightMask (fun p:Pace L ↦ aMask p Y):= by
  apply LightMask.of_total
  intro i
  simpa only [aMask,Nat.cast_add,Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left (m L:ℝ))
theorem light_cMask (L:ℕ) (Y:Type):LightMask (fun p:Pace L ↦ cMask p Y):= by
  apply LightMask.of_total
  intro i
  simpa only [cMask,Nat.cast_add,Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left ((3 * m L:ℕ):ℝ))
variable [Fintype Y]
theorem Tiles.sublight_gateIdx (t:Tiles) (L:ℕ) (Y:Type) [Fintype Y] :
    Sublight (fun p:Pace L ↦ (Fintype.card (t.GateIdx p Y):ℝ)) :=
  ((light_aMask L Y).card.mul (t.sublight_slot L)).congr fun p ↦ by simp [Tiles.GateIdx]
namespace LightMask
variable {k:Pace L→ StageClock L Y} {S:Type*}
section
variable [SeminormedCommRing S] [NormOneClass S]
theorem aff (h:LightMask k) (M:Matrix (Alphabet (Samples L) (Cells L) Y) (Alphabet (Samples L) (Cells L) Y) S) (v:(Alphabet (Samples L) (Cells L) Y)→ S) :
    Sublight (fun p ↦ ‖(k p).aff M v‖) :=
  (h.card.mul (Sublight.const_pow h (max 1 (‖M‖ + ‖v‖)))).mono (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_aff_le_of_sum _ (le_max_left ..) fun x ↦
      (add_le_add (M.row_le_opNorm x) (norm_le_pi_norm v x)).trans (le_max_right ..))
theorem shift (h:LightMask k) (v:(Alphabet (Samples L) (Cells L) Y)→ S) :
    Sublight (fun p ↦ ‖(k p).shift v‖):= by
  classical
  simp only [shift_eq]
  exact h.aff 1 v
theorem yLift (h:LightMask k) (M:Samples L→ Matrix Y Y S) :
    Sublight (fun p ↦ ‖(k p).yLift M‖) :=
  h.aff _ _
end
theorem degree_aff (h:LightMask k) (M:Matrix (Alphabet (Samples L) (Cells L) Y) (Alphabet (Samples L) (Cells L) Y) (Poly L)) (v:(Alphabet (Samples L) (Cells L) Y)→ Poly L) :
    ∀ᶠ p in fast L,∀ i j,((k p).aff M v i j).totalDegree ≤ p.N:= by
  obtain ⟨d,hd⟩:= Finite.exists_le fun i:(Alphabet (Samples L) (Cells L) Y) × (Alphabet (Samples L) (Cells L) Y) ↦ (M i.1 i.2).totalDegree
  obtain ⟨e,he⟩:= Finite.exists_le fun i ↦ (v i).totalDegree
  filter_upwards [h.bound (max d e)] with p hp i j
  exact (degree_aff_le _ (fun x y ↦ le_max_of_le_left (hd (x,y)))
    (fun x ↦ le_max_of_le_right (he x)) i j).trans hp
theorem degree_shift (h:LightMask k) (v:(Alphabet (Samples L) (Cells L) Y)→ Poly L) :
    ∀ᶠ p in fast L,∀ i j,((k p).shift v i j).totalDegree ≤ p.N:= by
  classical
  simp only [shift_eq]
  exact h.degree_aff 1 v
theorem gaugeBound [DecidableEq Y] {M N:Matrix (Alphabet (Samples L) (Cells L) Y) (Alphabet (Samples L) (Cells L) Y) (Poly L)} {v w:(Alphabet (Samples L) (Cells L) Y)→ Poly L}
    (h:LightMask k) (hM:Upper M) (hN:Upper N) (hMN:M * N = 1) (hv:M *ᵥ w + v = 0) :
    ∀ᶠ p in fast L,GaugeBound p (k p) (Gauge.ofAffine hM hN hMN hv):= by
  filter_upwards [(h.aff M v).bound_one,(h.aff N w).bound_one,
    h.degree_aff M v,h.degree_aff N w] with p h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩
end LightMask
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Seed.Pascal
section
section
noncomputable section
namespace OAT.CurvePeriods.Seed
open Polynomial
variable {R:Type}
section
variable [CommSemiring R] {n:ℕ}
theorem map_pascal {S:Type} [CommSemiring S] (f:R →+* S)
    (x:R) (k i:ℕ):f (pascal x k i) = pascal (f x) k i:= by
  simp [pascal]
theorem pascal_high (x:R) {k i:ℕ} (h:i < k) :
    pascal x k i = 0:= by
  simp [pascal,Nat.choose_eq_zero_of_lt h]
theorem translateMat_eq_pascal (x:R) {m n:ℕ} (k:Fin m) (i:Fin n) :
    translateMat m n x k i = pascal x k.val i.val :=
  translateMat_apply ..
theorem coeff_taylor_pow (x:R) (k i:ℕ) :
    (taylor x (X ^ i)).coeff k = pascal x k i :=
  translateMat_eq_pascal x (Fin.last k) (Fin.last i)
theorem pascal_zero (k i:ℕ) :
    pascal (0:R) k i = if k = i then 1 else 0:= by
  rw [← coeff_taylor_pow,taylor_zero,coeff_X_pow]
theorem pascal_apply (x:R) (k:ℕ) (f:R[X]) (hf:f.natDegree < n) :
    (taylor x f).coeff k =
      ∑ i:Fin n,pascal x k i.val * f.coeff i.val:= by
  simpa only [translateMat_eq_pascal,Fin.val_last] using
    coeff_taylor_eq_sum_translateMat (k+1) n x f hf (Fin.last k)
theorem pascal_add (x y:R) (k:ℕ) (i:Fin n) :
    pascal (x+y) k i.val = ∑ j:Fin n,pascal x k j.val * pascal y j.val i.val:= by
  have h:= congrArg (fun A:Matrix (Fin (k+1)) (Fin n) R => A (Fin.last k) i)
    (translateMat_mul le_rfl x y)
  simp only [Matrix.mul_apply,translateMat_eq_pascal] at h
  exact h.symm
theorem pascal_scale (c x:R) (k i:ℕ) :
    pascal x k i * c ^ i = c ^ k * pascal (c*x) k i:= by
  rcases lt_or_ge i k with h | h
  · simp [pascal_high _ h]
  have hc:c ^ i = c ^ k * c ^ (i-k):= by rw [← pow_add,Nat.add_sub_cancel' h]
  simp only [pascal,mul_pow,hc]
  ring
theorem taylor_hasse (x:R) (a:ℕ) (f:R[X]) :
    taylor x (hasseDeriv a f) = hasseDeriv a (taylor x f):= by
  ext k
  rw [taylor_coeff,← LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,
    hasseDeriv_coeff,taylor_coeff]
  rw [Nat.choose_symm_add]
  simp [nsmul_eq_mul]
public def applyOp (x:R) (a b:ℕ):R[X] →ₗ[R] R[X] where
  toFun f:= X^b * hasseDeriv a (taylor x f)
  map_add':= by intros; simp [mul_add]
  map_smul':= by intros; simp
theorem applyOp_eq (x:R) (a b:ℕ) (f:R[X]) :
    applyOp x a b f = X^b * hasseDeriv a (taylor x f) :=
  rfl
theorem coeff_applyOp_pow (x:R) (a b k i:ℕ) :
    (applyOp x a b (X^i)).coeff k = op x a b k i:= by
  rw [applyOp_eq,coeff_X_pow_mul',hasseDeriv_coeff,coeff_taylor_pow]
  rfl
theorem op_high (x:R) {a b k i:ℕ} (h:i + b < k + a) :
    op x a b k i = 0:= by
  rw [op]; split
  · rw [pascal_high _ (by omega),mul_zero]
  · rfl
theorem op_zero (a b k i:ℕ) :
    op (0:R) a b k i = if i+b = k+a then (i.choose a:R) else 0:= by
  rw [op,pascal_zero]
  by_cases h:b ≤ k
  · rw [if_pos h]
    by_cases e:k - b + a = i
    · rw [if_pos e,if_pos (by omega),mul_one,e]
    · rw [if_neg e,if_neg (by omega),mul_zero]
  · rw [if_neg h]
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    · rfl
theorem coeff_applyOp (x:R) (a b k:ℕ) (f:R[X]) (hf:f.natDegree < n) :
    (applyOp x a b f).coeff k =
      ∑ i:Fin n,op x a b k i.val * f.coeff i.val:= by
  rw [applyOp_eq,coeff_X_pow_mul',hasseDeriv_coeff,pascal_apply x _ f hf]
  by_cases h:b ≤ k
  · simp [op,h,Finset.mul_sum,mul_assoc]
  · simp [op,h]
theorem natDegree_applyOp (x:R) {a b extra:ℕ}
    (hb:b ≤ a + extra) (f:R[X]) :
    (applyOp x a b f).natDegree ≤ f.natDegree + extra:= by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_applyOp _ _ _ _ _ (Nat.lt_succ_self _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [op_high _ (by omega),zero_mul]
theorem op_flat (x:R) (a b k i:ℕ) :
    op x a b k i =
      (if b ≤ k then (i.choose (k-b):R) else 0) * pascal x a (i-(k-b)):= by
  rw [op]
  split
  · let d:= k-b
    change ((d+a).choose a:R) * pascal x (d+a) i =
      (i.choose d:R) * pascal x a (i-d)
    rw [pascal,pascal,Nat.sub_sub,← mul_assoc,← mul_assoc,
      mul_comm ((d+a).choose a:R),← Nat.cast_mul,← Nat.cast_mul]
    rw [← Nat.choose_symm_add,Nat.choose_mul (Nat.le_add_right d a),Nat.add_sub_cancel_left]
  · rw [zero_mul]
theorem pascal_add_high (x y:R) (a i:ℕ) (hi:i < n) :
    pascal (x+y) a i = ∑ e ∈ Finset.range n,
      ((a+e).choose a:R) * y^e * pascal x (a+e) i:= by
  let g j:= pascal y a j * pascal x j i
  calc
    pascal (x+y) a i = ∑ j ∈ Finset.range (a+n),g j:= by
      rw [add_comm x y,← Fin.sum_univ_eq_sum_range]
      exact pascal_add _ _ _ ⟨i,by omega⟩
    _ = ∑ e ∈ Finset.range n,g (a+e):= by
      have h:∑ j ∈ Finset.range a,g j = 0:= by
        refine Finset.sum_eq_zero fun j hj => ?_
        dsimp [g]
        rw [pascal_high _ (Finset.mem_range.mp hj),zero_mul]
      rw [Finset.sum_range_add,h,zero_add]
    _ = _:= by simp [g,pascal]
theorem op_add (x y:R) (a b k i:ℕ) (hi:i < n) :
    op (x+y) a b k i = ∑ e ∈ Finset.range n,
      ((a+e).choose a:R) * y^e * op x (a+e) b k i:= by
  rw [op_flat,pascal_add_high _ _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) hi),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [op_flat,mul_left_comm]
public def polyOfCoeffs (f:Fin n→ R):R[X] :=
  (degreeLTEquiv R n).symm f
theorem polyOfCoeffs_degree (f:Fin n→ R):(polyOfCoeffs f).degree < n :=
  mem_degreeLT.mp ((degreeLTEquiv R n).symm f).property
theorem polyOfCoeffs_coeff (f:Fin n→ R) (i:Fin n) :
    (polyOfCoeffs f).coeff i = f i :=
  congrFun ((degreeLTEquiv R n).apply_symm_apply f) i
theorem polyOfCoeffs_natDegree (f:Fin n→ R) (hn:0 < n) :
    (polyOfCoeffs f).natDegree < n:= by
  by_cases h:polyOfCoeffs f = 0
  · rwa [h,natDegree_zero]
  · exact (natDegree_lt_iff_degree_lt h).mpr (polyOfCoeffs_degree f)
end
section
variable [CommRing R]
public def shorten (K:ℕ) (w:R) (i:ℕ):R[X] :=
  taylor (-w) (polyOfCoeffs (fun j:Fin K => pascal w j.val i))
variable {K:ℕ}
theorem natDegree_shorten (hK:0 < K) (w:R) (i:ℕ) :
    (shorten K w i).natDegree < K:= by
  rw [shorten,natDegree_taylor]
  exact polyOfCoeffs_natDegree _ hK
theorem taylor_shorten (w:R) (i:ℕ) {k:ℕ} (hk:k < K) :
    (taylor w (X^i)).coeff k = (taylor w (shorten K w i)).coeff k:= by
  rw [coeff_taylor_pow,shorten,taylor_taylor,add_neg_cancel,taylor_zero]
  exact (polyOfCoeffs_coeff (fun j => pascal w j.val i) ⟨k,hk⟩).symm
theorem output_shorten (v y:R) {a j:ℕ} (b i:ℕ) (hj:j + a < K) :
    (taylor v (applyOp y a b (X^i))).coeff j =
    (taylor v (applyOp y a b (shorten K (v+y) i))).coeff j:= by
  simp only [applyOp_eq,taylor_mul,taylor_hasse,taylor_taylor,coeff_mul,
    hasseDeriv_coeff]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [taylor_shorten (v+y) i (K:= K)]
  have:= Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  omega
public def packetCode (K:ℕ) (w:R) (i:ℕ) (u:ℕ):R :=
  (shorten K w i).coeff u
theorem packet (v y:R) {D extra a b j:ℕ} (hb:b ≤ a + extra)
    (hj:j+a < K) (i:Fin D) :
    ∑ k:Fin (D+extra),pascal v j k.val * op y a b k.val i.val =
      ∑ k:Fin (K+extra),pascal v j k.val *
        ∑ u:Fin K,op y a b k.val u.val * packetCode K (v+y) i.val u.val:= by
  have hs:= natDegree_shorten (K:= K) (by omega) (v+y) i.val
  have long:(applyOp y a b (X^i.val)).natDegree < D+extra :=
    lt_of_le_of_lt (natDegree_applyOp _ hb _)
      (Nat.add_lt_add_right ((natDegree_X_pow_le _).trans_lt i.isLt) _)
  have short:(applyOp y a b (shorten K (v+y) i.val)).natDegree < K+extra :=
    lt_of_le_of_lt (natDegree_applyOp _ hb _) (Nat.add_lt_add_right hs _)
  simp_rw [packetCode,← coeff_applyOp _ _ _ _ _ hs,← coeff_applyOp_pow]
  rw [← pascal_apply _ _ _ long,← pascal_apply _ _ _ short]
  exact output_shorten v y b _ hj
end
public abbrev Monos {I:Type} (D:I→ ℕ) :=
  ∀ i,Fin (D i)
public def inds {I:Type} {D:I→ ℕ} (b:Monos D) (i:I):ℕ :=
  (b i).val
section
variable {I:Type} [Fintype I] {D:I→ ℕ} [CommSemiring R]
public def jetRow (x:I→ R) (j:I→ ℕ) (b:Monos D):R :=
  ∏ i,pascal (x i) (j i) (b i).val
theorem map_jetRow {S:Type} [CommSemiring S] (f:R →+* S)
    (x:I→ R) (j:I→ ℕ) (b:Monos D) :
    f (jetRow x j b) = jetRow (f ∘ x) j b:= by
  simp [jetRow,map_pascal]
theorem jetRow_zero (a b:Monos D) :
    jetRow (R:= R) 0 (inds a) b = if a = b then 1 else 0:= by
  simp [jetRow,inds,pascal_zero,Finset.prod_ite_zero,Fin.ext_iff,funext_iff]
variable [DecidableEq I]
theorem jetRow_add (x y:I→ R) (j:I→ ℕ) (b:Monos D) :
    jetRow (x+y) j b = ∑ a:Monos D,jetRow x j a * jetRow y (inds a) b:= by
  simp only [jetRow,Pi.add_apply,pascal_add,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum ..
public def boxJet (x:I→ R) (j:I→ ℕ) (f:Monos D→ R):R :=
  ∑ b,jetRow x j b * f b
theorem boxJet_zero (a:Monos D) (f:Monos D→ R):boxJet 0 (inds a) f = f a:= by
  simp [boxJet,jetRow_zero]
theorem boxJet_add (x y:I→ R) (j:I→ ℕ) (f:Monos D→ R) :
    boxJet (x+y) j f = boxJet x j (fun a:Monos D => boxJet y (inds a) f):= by
  simp only [boxJet,jetRow_add,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm
theorem boxJet_scale (c:R) (x:I→ R) (j:I→ ℕ) (f:Monos D→ R) :
    boxJet x j (fun b => c ^ (∑ i,inds b i) * f b) =
      c ^ (∑ i,j i) * boxJet (fun i => c * x i) j f:= by
  rw [boxJet,boxJet,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc,← mul_assoc]
  simp only [jetRow,inds,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib,pascal_scale]
end
end OAT.CurvePeriods.Seed
end
end
end

-- CurvePeriods.Bridge.Moment
section
section
noncomputable section
namespace OAT.CurvePeriods.Moment
open scoped Matrix Matrix.Norms.Operator
open Seed Grid
variable {U V S:Type*}
section
variable {R T:Type*}
open Classical in
public def send (R:Type*) [Zero R] [One R] (f:U→ V):Matrix V U R :=
  (1:Matrix V V R).submatrix id f
open Classical in
public def read (R:Type*) [Zero R] [One R] (f:U→ V):Matrix U V R :=
  (1:Matrix V V R).submatrix f id
section
variable (R) [Zero R] [One R] [DecidableEq V]
theorem send_eq (f:U→ V):send R f = (1:Matrix V V R).submatrix id f:= by
  unfold send; congr!
theorem read_eq (f:U→ V):read R f = (1:Matrix V V R).submatrix f id:= by
  unfold read; congr!
theorem send_apply (f:U→ V) (y x):send R f y x = if y = f x then 1 else 0:= by
  rw [send_eq]; exact Matrix.one_apply
theorem read_apply (f:U→ V) (x y):read R f x y = if f x = y then 1 else 0:= by
  rw [read_eq]; exact Matrix.one_apply
end
section
variable [Semiring R]
theorem send_map [Semiring T] (f:U→ V) (g:R →+* T) :
    (send R f).map g = send T f:= by
  classical
  exact Matrix.ext fun _ _ ↦ by
    rw [Matrix.map_apply,send_apply,send_apply,apply_ite g,map_one,map_zero]
theorem read_map [Semiring T] (f:U→ V) (g:R →+* T) :
    (read R f).map g = read T f:= by
  classical
  exact Matrix.ext fun _ _ ↦ by
    rw [Matrix.map_apply,read_apply,read_apply,apply_ite g,map_one,map_zero]
variable [Fintype V]
theorem mul_send (A:Matrix S V R) (f:U→ V) :
    A * send R f = A.submatrix id f:= by
  classical
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply,send_apply]
theorem read_mul (f:U→ V) (A:Matrix V S R) :
    read R f * A = A.submatrix f id:= by
  classical
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply,read_apply]
theorem read_send [DecidableEq U] {f:U→ V} (hf:Function.Injective f) :
    read R f * send R f = 1:= by
  classical
  rw [mul_send]
  exact Matrix.ext fun _ _ ↦ by simp [read_apply,Matrix.one_apply,hf.eq_iff]
end
variable (R) [Fintype U] [Fintype V] [SeminormedRing R] [NormOneClass R]
theorem norm_send {f:U→ V} (hf:Function.Injective f):‖send R f‖ ≤ 1:= by
  classical
  rw [send_eq]
  exact (Matrix.opNorm_submatrix_le _ _ hf).trans Matrix.opNorm_one_le
theorem norm_read (f:U→ V):‖read R f‖ ≤ 1:= by
  classical
  rw [read_eq]
  exact (Matrix.opNorm_submatrix_le _ _ Function.injective_id).trans Matrix.opNorm_one_le
end
variable (n:ℕ)
public def dil (ξ:ℂ):Matrix (Fin n) (Fin n) ℂ:= Matrix.diagonal fun i ↦ ξ ^ i.val
public def decoder (h:U→ ℂ) (ξ:ℂ):Matrix (Fin n) U ℂ :=
  dil n ξ * (vander n h)ᵀ
public def encoder [Fintype S] (h:S→ ℂ) (ξ:ℂ):Matrix S (Fin n) ℂ :=
  (lagrange n h)ᵀ * dil n ξ⁻¹
public def deploy [Fintype S] (start:S→ U) (h:U→ ℂ) (ξ:ℂ):Matrix U (Fin n) ℂ :=
  send ℂ start * encoder n (h ∘ start) ξ
theorem decoder_apply (h:U→ ℂ) (ξ:ℂ) (i:Fin n) (x) :
    decoder n h ξ i x = (ξ * h x) ^ i.val:= by
  rw [decoder,dil,Matrix.diagonal_mul,Matrix.transpose_apply,vander_apply,mul_pow]
theorem norm_dil {ξ:ℂ} (hξ:‖ξ‖ = 1):‖dil n ξ‖ ≤ 1:= by
  rw [dil,Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp [hξ]
theorem norm_decoder [Fintype U] (h:U→ ℂ) {ξ:ℂ} (hξ:‖ξ‖ = 1) :
    ‖decoder n h ξ‖ ≤ ‖(vander n h)ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_dil n hξ))
theorem dil_mul_inv {ξ:ℂ} (hξ:ξ ≠ 0):dil n ξ * dil n ξ⁻¹ = 1:= by
  simp only [dil,Matrix.diagonal_mul_diagonal,← mul_pow,mul_inv_cancel₀ hξ,one_pow]
  exact Matrix.diagonal_one
theorem decoder_send [Fintype V] (h:V→ ℂ) (ξ:ℂ) (f:S→ V) :
    decoder n h ξ * send ℂ f = decoder n (h ∘ f) ξ:= by
  rw [mul_send]
  exact Matrix.ext fun _ _ ↦ by simp [decoder_apply]
theorem decoder_shift {h h':S→ ℂ} {g:ℂ} (hg:∀ x,h' x = h x + g) (ξ:ℂ) :
    decoder n h' ξ = (translateMat n n (ξ * g))ᵀ * decoder n h ξ:= by
  have h0 (z:ℂ) (i):z ^ i = pascal z 0 i:= by simp [pascal]
  apply Matrix.ext
  intro i x
  rw [decoder_apply,hg,mul_add,h0,pascal_add,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_apply,translateMat_eq_pascal,decoder_apply,h0,mul_comm]
variable [Fintype S]
theorem norm_encoder (h:S→ ℂ) {ξ:ℂ} (hξ:‖ξ‖ = 1) :
    ‖encoder n h ξ‖ ≤ ‖(lagrange n h)ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_dil n (by simp [hξ])))
theorem norm_deploy [Fintype U] {start:S→ U} (hs:Function.Injective start)
    (h:U→ ℂ) {ξ:ℂ} (hξ:‖ξ‖ = 1) :
    ‖deploy n start h ξ‖ ≤ ‖(lagrange n (h ∘ start))ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_send ℂ hs)).trans (norm_encoder n _ hξ))
variable {n} {ξ:ℂ}
theorem inverse (hn:n ≤ Fintype.card S) {h:S→ ℂ} (hh:Function.Injective h)
    (hξ:ξ ≠ 0):decoder n h ξ * encoder n h ξ = 1:= by
  rw [decoder,encoder,Matrix.mul_assoc,← Matrix.mul_assoc (vander n h)ᵀ,
    ← Matrix.transpose_mul,lagrange_mul_vander_of_le hn hh,Matrix.transpose_one,
    Matrix.one_mul,dil_mul_inv n hξ]
theorem via_send [Fintype V] (hn:n ≤ Fintype.card S)
    {h:S→ ℂ} (hh:Function.Injective h)
    {h':V→ ℂ} {dest:S→ V} {g:ℂ} (hg:∀ x,h' (dest x) = h x + g)
    (hξ:ξ ≠ 0) :
    decoder n h' ξ * send ℂ dest * encoder n h ξ = (translateMat n n (ξ * g))ᵀ:= by
  rw [decoder_send,decoder_shift n (h':= h' ∘ dest) hg,Matrix.mul_assoc,inverse hn hh hξ,
    Matrix.mul_one]
theorem via_move [Fintype U] [Fintype V] (hn:n ≤ Fintype.card S)
    {start:S→ U} {h:U→ ℂ} (hh:Function.Injective (h ∘ start))
    {A:Matrix V U ℂ} {dest:S→ V} (hA:A * send ℂ start = send ℂ dest)
    {h':V→ ℂ} {g:ℂ} (hg:∀ x,h' (dest x) = h (start x) + g)
    (hξ:ξ ≠ 0) :
    decoder n h' ξ * A * deploy n start h ξ = (translateMat n n (ξ * g))ᵀ:= by
  rw [deploy,← Matrix.mul_assoc,Matrix.mul_assoc _ A,hA]
  exact via_send hn hh hg hξ
end OAT.CurvePeriods.Moment
end
end
end

-- CurvePeriods.Seed.Price
section
section
noncomputable section
namespace OAT.CurvePeriods.Shape
open OAT.Tensor hiding tmul tpi
variable {L:ℕ} {X Y X' Y':Shape} {I:Type} [Fintype I]
public def Fits (X:Shape) (s:ℝ):Prop :=
  (Fintype.card X.Idx:ℝ) ≤ Real.exp s
theorem Fits.mono {s t:ℝ} (h:Fits X s) (hst:s ≤ t):Fits X t :=
  le_trans h (Real.exp_le_exp.mpr hst)
theorem Fits.prod {s t:ℝ} (h:Fits X s) (k:Fits Y t):Fits (X.prod Y) (s + t):= by
  rw [Fits,card_prod_idx,Nat.cast_mul,Real.exp_add]
  exact mul_le_mul h k (by positivity) (by positivity)
theorem fits_pi [DecidableEq I] {D:I→ Shape} {s:I→ ℝ}
    (h:∀ i,Fits (D i) (s i)) :
    Fits (pi D) (∑ i,s i):= by
  rw [Fits,card_pi_idx,Nat.cast_prod,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => h i)
theorem fits_unit:Fits unitFmt 0:= by simp [Fits]
theorem legs_nonempty :
    Nonempty X.Idx ↔ Nonempty X.W ∧ Nonempty X.A ∧ Nonempty X.B ∧ Nonempty X.C:= by
  simp [Idx]
theorem prod_nonempty (hX:Nonempty X.Idx) (hY:Nonempty Y.Idx) :
    Nonempty (X.prod Y).Idx :=
  hX.elim fun x => hY.elim fun y => ⟨pair x y⟩
theorem gather_nonneg (X:Shape):0 ≤ X.gather :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (bits_nonneg _))
    (bits_nonneg _)) (mul_nonneg (by norm_num) (bits_nonneg _))
theorem gather_unit:gather unitFmt = 0:= by
  simp only [gather,bits_subsingleton]
  ring
theorem gather_prod (hX:Nonempty X.Idx) (hY:Nonempty Y.Idx) :
    (X.prod Y).gather = X.gather + Y.gather:= by
  obtain ⟨_,_,_,_⟩:= legs_nonempty.mp hX
  obtain ⟨_,_,_,_⟩:= legs_nonempty.mp hY
  simp only [gather,bits_prod]
  ring
theorem gather_pi [DecidableEq I] {D:I→ Shape} (h:∀ i,Nonempty (D i).Idx) :
    (pi D).gather = ∑ i,(D i).gather:= by
  have:∀ i,Nonempty (D i).W:= fun i => (legs_nonempty.mp (h i)).1
  have:∀ i,Nonempty (D i).A:= fun i => (legs_nonempty.mp (h i)).2.1
  have:∀ i,Nonempty (D i).C:= fun i => (legs_nonempty.mp (h i)).2.2.2
  simp only [gather,bits_pi,Finset.sum_add_distrib,Finset.mul_sum]
theorem idx_bits (hX:Nonempty X.Idx) :
    bits X.Idx = bits X.W + bits X.A + bits X.B + bits X.C:= by
  obtain ⟨_,_,_,_⟩:= legs_nonempty.mp hX
  simp only [Idx,bits_prod,add_assoc]
theorem gather_le_bits (hX:Nonempty X.Idx) :
    X.gather ≤ 20 * bits X.Idx:= by
  rw [gather,idx_bits hX]
  linarith only [bits_nonneg X.A,bits_nonneg X.B]
theorem exp_bits_bound (A:Type) [Fintype A] :
    (Fintype.card A:ℝ) ≤ Real.exp (bits A):= by
  apply le_trans (card_le_rpow_bits _)
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (bits_nonneg _) (by
    simpa only [show (2:ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos
      (by norm_num:(0:ℝ) < 2)))
theorem exp_le_two_rpow {s t:ℝ} (ht:0 ≤ t) (h:2 * s ≤ t) :
    Real.exp s ≤ (2:ℝ) ^ t:= by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.mpr (le_trans (by linarith) (mul_le_mul_of_nonneg_right
    (Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ) < 2)) ht))
variable {T T':X.Idx→ ℂ} {U:Y.Idx→ ℂ} {s t p q:ℝ}
theorem Local.pure_kernel {R:Type} [CommSemiring R] (f:X.Local Y R) (L:ℕ) :
    ((layout L X).prod (layout L Y)).Pure (fun z => f.kernel z.1 z.2):= by
  unfold kernel
  refine Layout.Pure.mul (Layout.Pure.mul (Layout.Pure.mul
    (Layout.At.pure (s:= siteW) ?_) (Layout.At.pure (s:= siteA L) ?_))
    (Layout.At.pure (s:= siteB) ?_)) (Layout.At.pure (s:= siteC) ?_)
  · exact fun _ _ h => congrArg₂ f.w (h.1.1 rfl) (h.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.a (h.1.2.1 rfl) (h.2.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.b (h.1.2.2.1 rfl) (h.2.2.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.c (h.1.2.2.2 rfl) (h.2.2.2.2 rfl)
theorem Res.layout_res {R:Type} [CommSemiring R] {A:X.Idx→ R} {B:Y.Idx→ R}
    (h:Res A B) (L:ℕ) :
    (layout L X).Res A (layout L Y) B:= by
  obtain ⟨f,rfl⟩:= h
  exact Layout.res_kernel A (f.pure_kernel L)
theorem Price.tp (h:Price L T p):TP (layout L X) T p:= h
theorem Price.mono (h:Price L T p) (hp:p ≤ q):Price L T q :=
  h.tp.mono hp
theorem Price.congr (h:Price L T p) (e:∀ x,T x = T' x):Price L T' p :=
  h.tp.congr e
theorem Price.res (h:Price L T p) (k:Res T U):Price L U p :=
  h.tp.res (k.layout_res L)
theorem Price.mul (h:Price L T p) (k:Price L T' q):Price L (T * T') (p + q) :=
  h.tp.mul k.tp
theorem Price.smul (h:Price L T p) (c:ℂ):Price L (c • T) p :=
  h.tp.smul c
theorem Price.prod (h:Price L T p) (k:Price L U q) :
    Price L (tmul T U) (p + q) :=
  (h.tp.tmul k.tp).pull (f:= split X Y) (fun s x y => (layout_split L X Y s x y).mp)
theorem Price.pi [DecidableEq I] {D:I→ Shape} {A:∀ i,(D i).Idx→ ℂ} {c:I→ ℝ}
    (h:∀ i,Price L (A i) (c i)) :
    Price L (tpi A) (∑ i,c i) :=
  (TP.tpi (fun i => (h i).tp)).pull (f:= splitPi D) (fun s x y => (layout_splitPi L D s x y).mp)
theorem Price.zero (L:ℕ) (X:Shape) (p:ℝ):Price L (0:X.Idx→ ℂ) p :=
  TP.zero (layout L X) p
theorem Price.const (L:ℕ) (X:Shape) (c:ℂ):Price L (fun _:X.Idx => c) 0 :=
  TP.const (layout L X) c
variable {J:Type}
open Classical in
theorem price_edge [Finite J] {a b:Plane} {f g:X.Idx→ J}
    (hf:(layout L X).At a f) (hg:(layout L X).At b g) :
    Price L (fun x => if f x = g x then 1 else 0) (dist a b * bits J) :=
  (tp_wire a b J).pull (hf.local_atom.prod hg.local_atom)
theorem atW (L:ℕ) (X:Shape) (f:X.W→ J) :
    (layout L X).At siteW (fun x => f x.1) :=
  fun _ _ h => congrArg f (h.1 rfl)
theorem atA (L:ℕ) (X:Shape) (f:X.A→ J) :
    (layout L X).At (siteA L) (fun x => f x.2.1) :=
  fun _ _ h => congrArg f (h.2.1 rfl)
theorem atB (L:ℕ) (X:Shape) (f:X.B→ J) :
    (layout L X).At siteB (fun x => f x.2.2.1) :=
  fun _ _ h => congrArg f (h.2.2.1 rfl)
theorem atC (L:ℕ) (X:Shape) (f:X.C→ J) :
    (layout L X).At siteC (fun x => f x.2.2.2) :=
  fun _ _ h => congrArg f (h.2.2.2 rfl)
section mesh
variable (L:ℕ) (WA WB AB BC:Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]
theorem price_mesh:Price L (meshTensor WA WB AB BC)
    ((19 + 1.11 * Pace.bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC):= by
  let M:= mesh WA WB AB BC
  have h₁:= price_edge (atW L M Prod.fst) (atA L M Prod.fst)
  have h₂:= price_edge (atW L M Prod.snd) (atB L M (fun x => x.2.1))
  have h₃:= price_edge (atA L M Prod.snd) (atB L M Prod.fst)
  have h₄:= price_edge (atB L M (fun x => x.2.2)) (atC L M id)
  rw [dist_WB] at h₂
  rw [dist_AB,one_mul] at h₃
  rw [dist_BC] at h₄
  have h₀:= h₁.mono (mul_le_mul_of_nonneg_right (dist_WA_le L) (bits_nonneg _))
  refine (((h₀.mul h₂).mul h₃).mul h₄).congr fun x => ?_
  classical
  simp only [Pi.mul_apply,id_eq,meshTensor,meshTensorOver,ite_mul,one_mul,zero_mul,ite_and]
theorem passive_mesh:Passive L (meshTensor WA WB AB BC)
    (2 * (bits WA + bits WB + bits AB + bits BC))
    ((19 + 1.11 * Pace.bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC) where
  card:= by
    rw [show 2 * (bits WA + bits WB + bits AB + bits BC) =
      (bits WA + bits WB) + ((bits WA + bits AB) +
        ((bits AB + (bits WB + bits BC)) + bits BC)) by ring]
    simp only [Idx,mesh,Fintype.card_prod,Nat.cast_mul,Real.exp_add]
    gcongr <;> apply exp_bits_bound
  norm x:= by
    apply le_trans _ (Real.one_le_exp (by
      have:= bits_nonneg WA; have:= bits_nonneg WB
      have:= bits_nonneg AB; have:= bits_nonneg BC
      positivity))
    unfold meshTensor meshTensorOver
    split <;> simp
  integer x:= by unfold meshTensor meshTensorOver; split <;> simp
  price:= price_mesh L WA WB AB BC
end mesh
theorem res_combine_B {R:Type} [CommSemiring R] {A:X.Idx→ R} {B:Y.Idx→ R}
    (w:Y.W→ X.W) (a:Y.A→ X.A) (b:Y.B→ X.B→ R) (c:Y.C→ X.C)
    (h:∀ y,B y = ∑ i,b y.2.2.1 i * A (w y.1,a y.2.1,i,c y.2.2.2)) :
    Res A B:= by
  classical
  let f:X.Local Y R:= .mk
    (fun i j => if i = w j then 1 else 0)
    (fun i j => if i = a j then 1 else 0)
    (fun i j => b j i)
    (fun i j => if i = c j then 1 else 0)
  refine ⟨f,funext fun y => ?_⟩
  simp [h,act,Fintype.sum_prod_type,Local.kernel,f,ite_mul,mul_ite]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
theorem res_gather (T:X.Idx→ ℂ):Res (meshTensor Unit X.W X.A X.C) T:= by
  classical
  refine res_combine_B (fun x => ((),x)) (fun x => ((),x))
    (fun b p => T (p.2.1,p.1,b,p.2.2)) id ?_
  rintro ⟨w,a,b,c⟩
  simp [meshTensor,meshTensorOver,ite_and,Fintype.sum_prod_type]
theorem price_gather (L:ℕ) (T:X.Idx→ ℂ):Price L T X.gather:= by
  have h:= (price_mesh L Unit X.W X.A X.C).res (res_gather T)
  rw [bits_subsingleton Unit,mul_zero,zero_add] at h
  exact h
namespace Passive
theorem fits (h:Passive L T s p):Fits X s:= h.card
theorem mono (h:Passive L T s p) (hst:s ≤ t) (hp:p ≤ q) :
    Passive L T t q where
  card:= h.fits.mono hst
  norm x:= (h.norm x).trans (Real.exp_le_exp.mpr hst)
  integer:= h.integer
  price:= h.price.mono hp
theorem prod (h:Passive L T s p) (k:Passive L U t q) :
    Passive L (tmul T U) (s+t) (p+q) where
  card:= h.fits.prod k.fits
  norm x:= by
    rw [tmul,norm_mul,Real.exp_add]
    exact mul_le_mul (h.norm _) (k.norm _) (norm_nonneg _) (Real.exp_pos _).le
  integer _:= mul_mem (h.integer _) (k.integer _)
  price:= h.price.prod k.price
theorem pi [DecidableEq I] {D:I→ Shape} {A:∀ i,(D i).Idx→ ℂ} {s c:I→ ℝ}
    (h:∀ i,Passive L (A i) (s i) (c i)) :
    Passive L (tpi A) (∑ i,s i) (∑ i,c i) where
  card:= fits_pi (fun i => (h i).fits)
  norm x:= by
    rw [tpi,norm_prod,Real.exp_sum]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (h i).norm _)
  integer _:= prod_mem (fun i _ => (h i).integer _)
  price:= Price.pi (fun i => (h i).price)
theorem unit (L:ℕ):Passive L one 0 0 where
  card:= fits_unit
  norm _:= by simp [one]
  integer _:= one_mem _
  price:= Price.const _ _ _
end Passive
public def Full (L:ℕ) (T:X.Idx→ ℂ):Prop :=
  IsTarget (layout L X) T X.gather
namespace Full
theorem target (h:Full L T):IsTarget (layout L X) T X.gather:= h
theorem nonempty (h:Full L T):Nonempty X.Idx:= h.target.nonempty
theorem prod (h:Full L T) (k:Full L U):Full L (tmul T U):= by
  rw [Full,gather_prod h.nonempty k.nonempty]
  exact (h.target.prod k.target).reindex (split X Y) (layout_split L X Y) (fun _ => rfl)
theorem pi [DecidableEq I] {D:I→ Shape} {A:∀ i,(D i).Idx→ ℂ}
    (h:∀ i,Full L (A i)):Full L (tpi A):= by
  rw [Full,gather_pi (fun i => (h i).nonempty)]
  exact (IsTarget.pi (fun i => (h i).target)).reindex (splitPi D)
    (layout_splitPi L D) (fun _ => rfl)
theorem unit (L:ℕ):Full L one:= by
  rw [Full,gather_unit]
  have h:= IsTarget.wire siteB siteB Unit
  rw [dist_self,zero_mul] at h
  apply h.reindex ⟨fun _ => ((),()),fun _ => ((),(),(),()),
    fun _ => Subsingleton.elim ..,fun _ => Subsingleton.elim ..⟩
  · intro _ x y
    rw [Subsingleton.elim x y]
    simp
  · intro _
    simp [wire,one]
end Full
theorem Deg.ne_zero (h:Deg T U) (hu:U ≠ 0):T ≠ 0:= by
  intro h0
  suffices U ∈ ({0}:Set (Y.Idx→ ℂ)) from hu this
  apply closure_minimal _ isClosed_singleton h
  rintro _ ⟨f,rfl⟩
  simp [h0,funext_iff,act]
theorem res_interchange {R:Type} [CommSemiring R]
    (A:X.Idx→ R) (B:Y.Idx→ R) (C:X'.Idx→ R) (D:Y'.Idx→ R) :
    Res (tmul (tmul A B) (tmul C D)) (tmul (tmul A C) (tmul B D)) :=
  res_pull
    (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
    (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
    (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
    (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
    (fun _ => mul_mul_mul_comm ..)
theorem res_pair_pi [DecidableEq I] {R:Type} [CommSemiring R] {D E:I→ Shape}
    (A:∀ i,(D i).Idx→ R) (B:∀ i,(E i).Idx→ R) :
    Res (tmul (tpi A) (tpi B)) (tpi (fun i => tmul (A i) (B i))):= by
  apply res_pull
    (fun x => (fun i => (x i).1,fun i => (x i).2))
    (fun x => (fun i => (x i).1,fun i => (x i).2))
    (fun x => (fun i => (x i).1,fun i => (x i).2))
    (fun x => (fun i => (x i).1,fun i => (x i).2))
  intro y
  rw [tpi]
  simp only [tmul,tpi,Finset.prod_mul_distrib]
  rfl
namespace Starts
theorem ne_zero (h:Starts L T s p):T ≠ 0:= by
  obtain ⟨_,cat,_,_,_,_,_,hf,_,hd⟩:= h
  rintro rfl
  exact hd.ne_zero hf.ne_zero (by funext; simp [tmul])
theorem nonempty (h:Starts L T s p):Nonempty X.Idx:= by
  by_contra! he
  exact h.ne_zero (Subsingleton.elim ..)
theorem mono (h:Starts L T s p) (hst:s ≤ t) (hpq:p ≤ q) :
    Starts L T t q:= by
  obtain ⟨K,cat,c,hc,Z,V,hf,hfull,hb,hd⟩:= h
  exact ⟨K,cat,c,hc.mono hst le_rfl,Z,V,Fits.mono hf hst,hfull,
    le_trans (sub_le_sub_left hpq _) hb,hd⟩
theorem of_deg (h:Starts L U s p) (hd:Deg T U)
    (hb:X.gather - q ≤ Y.gather - p):Starts L T s q:= by
  obtain ⟨K,cat,c,hc,Z,V,hf,hfull,hb',hd'⟩:= h
  exact ⟨K,cat,c,hc,Z,V,hf,hfull,by linarith only [hb,hb'],
    (hd.prod (deg_refl _)).trans hd'⟩
theorem of_full (h:Full L T) (hs:0 ≤ s) (hf:Fits X s) :
    Starts L T s 0 :=
  ⟨_,one,_,(Passive.unit L).mono hs le_rfl,_,T,hf,h,by simp,(res_unit T).deg⟩
theorem unit (L:ℕ):Starts L one 0 0 :=
  of_full (Full.unit L) le_rfl fits_unit
theorem prod (h:Starts L T s p) (k:Starts L U t q) :
    Starts L (tmul T U) (s+t) (p+q):= by
  have he:= gather_prod h.nonempty k.nonempty
  obtain ⟨_,cat,_,hc,_,V,hf,hv,hb,hd⟩:= h
  obtain ⟨_,cat',_,hc',_,V',hf',hv',hb',hd'⟩:= k
  refine ⟨_,tmul cat cat',_,hc.prod hc',_,tmul V V',Fits.prod hf hf',
    Full.prod hv hv',?_,(res_interchange ..).deg.trans (hd.prod hd')⟩
  rw [he,gather_prod hv.nonempty hv'.nonempty]
  linarith only [hb,hb']
theorem pi [DecidableEq I] {D:I→ Shape} {A:∀ i,(D i).Idx→ ℂ} {s p:I→ ℝ}
    (h:∀ i,Starts L (A i) (s i) (p i)) :
    Starts L (tpi A) (∑ i,s i) (∑ i,p i):= by
  have he:= gather_pi (fun i => (h i).nonempty)
  choose K cat c hk using h
  choose Z V hv using fun i => (hk i).2
  refine ⟨_,tpi cat,_,Passive.pi (fun i => (hk i).1),_,tpi V,fits_pi (fun i => (hv i).1),
    Full.pi (fun i => (hv i).2.1),?_,?_⟩
  · rw [he,gather_pi (fun i => (hv i).2.1.nonempty),
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => (hv i).2.2.1)
  · exact (res_pair_pi A cat).deg.trans (deg_pi (fun i => (hv i).2.2.2))
end Starts
theorem price_bypass (L:ℕ) {Pass AB BC:Type}
    [Fintype Pass] [Fintype AB] [Fintype BC]
    (dec:X.C→ Pass→ BC→ ℂ)
    (mid:X.B→ BC→ AB→ ℂ)
    (enc:X.A→ Pass→ AB→ ℂ)
    (h:∀ x,T x = ∑ i,∑ j,dec x.2.2.2 i j * ∑ k,mid x.2.2.1 j k * enc x.2.1 i k) :
    Price L T (bits AB + 20 * bits BC + (21 - angleBudget L) * bits Pass):= by
  have base:TP ((((layout L X).prod (Layout.wire (siteA L) siteC Pass)).prod
      (Layout.wire siteB siteC BC)).prod (Layout.wire (siteA L) siteB AB))
      (fun z => dec z.1.1.1.2.2.2 z.1.1.2.2 z.1.2.2 *
        (mid z.1.1.1.2.2.1 z.1.2.1 z.2.2 * enc z.1.1.1.2.1 z.1.1.2.1 z.2.1)) 0:= by
    refine Layout.Pure.tp (Layout.Pure.mul (Layout.At.pure (s:= siteC) ?_)
      (Layout.Pure.mul (Layout.At.pure (s:= siteB) ?_) (Layout.At.pure (s:= siteA L) ?_)))
    · exact fun _ _ e => congr (congrArg₂ dec (e.1.1.1.2.2.2 rfl) (e.1.1.2.2 rfl)) (e.1.2.2 rfl)
    · exact fun _ _ e => congr (congrArg₂ mid (e.1.1.1.2.2.1 rfl) (e.1.2.1 rfl)) (e.2.2 rfl)
    · exact fun _ _ e => congr (congrArg₂ enc (e.1.1.1.2.1 rfl) (e.1.1.2.1 rfl)) (e.2.1 rfl)
  have h':= base.trace.trace.trace
  rw [zero_add,dist_AB,one_mul,dist_BC,dist_AC] at h'
  exact h'.congr (fun x => by simp only [h,Finset.mul_sum])
section freight
variable (AB BC WC:Type) [Fintype AB] [Fintype BC] [Fintype WC]
public abbrev freightShape:Shape where
  W:= WC
  A:= AB
  B:= AB × BC
  C:= BC × WC
open Classical in
public def freight (x:(freightShape AB BC WC).Idx):ℂ :=
  if x.2.1 = x.2.2.1.1 ∧ x.2.2.1.2 = x.2.2.2.1 ∧ x.1 = x.2.2.2.2 then 1 else 0
theorem fits_freight {s:ℝ}
    (h:((Fintype.card AB:ℝ) * Fintype.card BC * Fintype.card WC)^2 ≤ Real.exp s) :
    Fits (freightShape AB BC WC) s:= by
  simp only [Fits,freightShape,Idx,Fintype.card_prod,Nat.cast_mul]
  exact le_of_eq_of_le (by ring) h
variable [Nonempty AB] [Nonempty BC] [Nonempty WC]
omit [Nonempty AB] in
theorem gather_freight :
    (freightShape AB BC WC).gather = bits AB + 20 * bits BC + 40 * bits WC:= by
  change 20 * bits WC + bits AB + 20 * bits (BC × WC) = _
  rw [bits_prod]
  ring
theorem full_freight (L:ℕ):Full L (freight AB BC WC):= by
  have h :=
    ((IsTarget.wire (siteA L) siteB AB).prod (IsTarget.wire siteB siteC BC)).prod
      (IsTarget.wire siteW siteC WC)
  rw [dist_AB,one_mul,dist_BC,dist_WC] at h
  rw [Full,gather_freight]
  let e:(freightShape AB BC WC).Idx ≃ ((AB × AB) × BC × BC) × WC × WC:= {
    toFun x:= (((x.2.1,x.2.2.1.1),x.2.2.1.2,x.2.2.2.1),x.1,x.2.2.2.2)
    invFun x:= (x.2.1,x.1.1.1,(x.1.1.2,x.1.2.1),x.1.2.2,x.2.2)
    left_inv _:= rfl
    right_inv _:= rfl
  }
  refine h.reindex e ?_ ?_
  · intro z x y
    simp only [layout_rel,Layout.rel_prod,Layout.wire,Layout.rel_atom,e,Equiv.coe_fn_mk]
    simp only [Prod.ext_iff,forall_and]
    apply iff_of_eq
    ac_rfl
  · intro x
    classical
    simp only [freight,e,Equiv.coe_fn_mk,tmul_apply,wire,ite_and,ite_mul,one_mul,
      zero_mul]
end freight
theorem width_layout (L:ℕ) (X:Shape):Width (layout L X).supp 100:= by
  apply Width.subset _ (supp_layout L X)
  refine (width_quad ..).mono ?_
  rw [dist_AB,dist_BC,dist_comm siteC siteW,dist_WC]
  have h:= dist_triangle siteW siteB (siteA L)
  rw [dist_WB,dist_comm siteB,dist_AB] at h
  linarith
theorem Price.sum {A:I→ X.Idx→ ℂ} (h:∀ i,Price L (A i) p) :
    Price L (∑ i,A i) (p + 100 * bits I) :=
  (TP.sum (width_layout _ _) h).congr (fun _ => (Finset.sum_apply ..).symm)
theorem Price.sum_apply {A:I→ X.Idx→ ℂ} (h:∀ i,Price L (A i) p) :
    Price L (fun x => ∑ i,A i x) (p + 100 * bits I) :=
  TP.sum (width_layout _ _) h
theorem Price.add (h:Price L T p) (k:Price L T' q) :
    Price L (T + T') (max p q + 100) :=
  h.tp.add k.tp (width_layout ..)
theorem Price.neg (h:Price L T p):Price L (-T) p:= h.tp.neg
theorem Price.sub (h:Price L T p) (k:Price L T' q) :
    Price L (T - T') (max p q + 100) :=
  h.tp.sub k.tp (width_layout ..)
open Filter Topology
theorem deg_face (a:X.A→ ℝ) (c:X.C→ ℝ) (cap:X.B→ ℝ)
    (keep:∀ x,T' x ≠ 0→ a x.2.1 + c x.2.2.2 = cap x.2.2.1 ∧ T x = T' x)
    (drop:∀ x,T' x = 0→ T x ≠ 0→ a x.2.1 + c x.2.2.2 < cap x.2.2.1) :
    Deg T T':= by
  let weight (x:X.Idx):= a x.2.1 + c x.2.2.2 - cap x.2.2.1
  let family (t:ℝ) (x:X.Idx):= T x * (Real.exp (t * weight x):ℂ)
  have lim:Tendsto family atTop (𝓝 T'):= by
    rw [tendsto_pi_nhds]
    intro x
    dsimp only [family]
    by_cases hx:T' x = 0
    · rw [hx]
      by_cases hz:T x = 0
      · simp [hz]
      have neg:weight x < 0:= sub_neg.mpr (drop x hx hz)
      have lim0:Tendsto (fun t => Real.exp (t * weight x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg neg)
      simpa only [Complex.ofReal_zero,mul_zero] using lim0.ofReal.const_mul (T x)
    · obtain ⟨hw,he⟩:= keep x hx
      simp [weight,hw,he]
  refine mem_closure_of_tendsto lim (Eventually.of_forall fun t => ?_)
  change Res T (family t)
  have h:= res_select (Y:= X) T id (fun _ => 1)
    id (fun i => Real.exp (t * a i)) id (fun i => Real.exp (t * -cap i))
    id (fun i => Real.exp (t * c i))
  simp only [id_eq,Prod.mk.eta,one_mul,← Complex.ofReal_mul,← Real.exp_add,← mul_add] at h
  simpa only [family,weight,sub_eq_add_neg,add_right_comm] using h
section
variable (M:Type) [Fintype M]
public abbrev catalystShape:Shape where
  W:= M
  A:= M
  B:= M
  C:= Unit
open Classical in
public def catalyst (x:(catalystShape M).Idx):ℂ :=
  if x.1 = x.2.1 ∧ x.1 = x.2.2.1 then 1 else 0
theorem price_catalyst (L:ℕ) :
    Price L (catalyst M) ((20 + 0.555 * Pace.bend L) * bits M):= by
  have h:= (tp_triple siteW (siteA L) siteB M).pull
    (((atW L (catalystShape M) id).local_atom).prod
      ((atA L (catalystShape M) id).local_atom.prod (atB L (catalystShape M) id).local_atom))
  apply h.mono
  apply mul_le_mul_of_nonneg_right _ (bits_nonneg M)
  rw [perim3,dist_AB,dist_comm siteB,dist_WB]
  linarith only [dist_WA_le L]
theorem passive_catalyst (L:ℕ) (hs:0 ≤ s) (hf:(Fintype.card M:ℝ)^3 ≤ Real.exp s) :
    Passive L (catalyst M) s ((20 + 0.555 * Pace.bend L) * bits M) where
  card:= by
    simp only [Idx,catalystShape,Fintype.card_prod,Fintype.card_unit,Nat.cast_mul,Nat.cast_one]
    exact le_of_eq_of_le (by ring) hf
  norm x:= by
    apply le_trans _ (Real.one_le_exp hs)
    unfold catalyst; split <;> simp
  integer x:= by unfold catalyst; split <;> simp
  price:= price_catalyst M L
end
end OAT.CurvePeriods.Shape
end
end
end

-- Shared.Matrix.Precise
section
section
noncomputable section
namespace Matrix
open Real (exp)
open Finset
open scoped Matrix.Norms.Operator Kronecker
variable {m n p q R S ι:Type*}
variable {c c' s t:ℝ}
public def pairWeight (c:ℝ) [SeminormedAddCommGroup R] (a b:R):ℝ :=
  max ‖a‖ ‖b‖ + exp c * ‖a - b‖
public def Precise (c s:ℝ) [SeminormedAddCommGroup R] [Fintype n]
    (A B:Matrix m n R):Prop :=
  ∀ i,∑ j,pairWeight c (A i j) (B i j) ≤ exp s
section
variable [SeminormedAddCommGroup R] (c) (a b u v:R)
theorem pairWeight_comm:pairWeight c a b = pairWeight c b a:= by
  rw [pairWeight,pairWeight,max_comm,norm_sub_rev]
@[simp] theorem pairWeight_self:pairWeight c a a = ‖a‖:= by simp [pairWeight]
theorem pairWeight_nonneg:0 ≤ pairWeight c a b:= by unfold pairWeight; positivity
theorem norm_le_pairWeight:‖a‖ ≤ pairWeight c a b :=
  le_add_of_le_of_nonneg (le_max_left ..) (by positivity)
theorem scaled_le_pairWeight:exp c * ‖a - b‖ ≤ pairWeight c a b :=
  le_add_of_nonneg_left (by positivity)
theorem pairWeight_le:pairWeight c a b ≤ ‖a‖ + (1 + exp c) * ‖a - b‖:= by
  rw [pairWeight,norm_sub_rev,add_mul,one_mul,← add_assoc]
  exact add_le_add_left (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (norm_le_norm_add_norm_sub' _ _)) _
theorem pairWeight_mono (h:c ≤ c'):pairWeight c a b ≤ pairWeight c' a b :=
  add_le_add_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (norm_nonneg _)) _
@[simp] theorem pairWeight_neg:pairWeight c (-a) (-b) = pairWeight c a b:= by
  rw [pairWeight,pairWeight,neg_sub_neg,norm_sub_rev,norm_neg,norm_neg]
theorem pairWeight_add :
    pairWeight c (a + u) (b + v) ≤ pairWeight c a b + pairWeight c u v:= by
  unfold pairWeight
  rw [add_add_add_comm,← mul_add,add_sub_add_comm]
  gcongr
  · apply max_le <;> refine (norm_add_le ..).trans ?_ <;> gcongr <;> simp
  · exact norm_add_le ..
theorem pairWeight_trans:pairWeight c a v ≤ pairWeight c a b + pairWeight c b v:= by
  unfold pairWeight
  rw [add_add_add_comm,← mul_add]
  gcongr
  · exact max_le (le_add_of_le_of_nonneg (le_max_left ..) (by positivity))
      (le_add_of_nonneg_of_le (by positivity) (le_max_right ..))
  · rw [← sub_add_sub_cancel a b v]
    exact norm_add_le ..
theorem pairWeight_sum (u:Finset ι) (a b:ι→ R) :
    pairWeight c (∑ i ∈ u,a i) (∑ i ∈ u,b i) ≤ ∑ i ∈ u,pairWeight c (a i) (b i):= by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact (pairWeight_add ..).trans (add_le_add_right ih _)
end
theorem pairWeight_mul [NonUnitalSeminormedRing R] (c:ℝ) (a b u v:R) :
    pairWeight c (a * u) (b * v) ≤ pairWeight c a b * pairWeight c u v:= by
  unfold pairWeight
  rw [add_mul,mul_add,add_assoc]
  refine add_le_add (max_le ?_ ?_) ?_
  · refine (norm_mul_le ..).trans ?_
    gcongr <;> simp
  · refine (norm_mul_le ..).trans ?_
    gcongr <;> simp
  · rw [mul_left_comm _ (exp c),mul_assoc,← mul_add,← sub_add_sub_cancel _ (a * v),
        ← mul_sub,← sub_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · gcongr; exact le_max_left ..
    · gcongr; exact le_add_of_le_of_nonneg (le_max_right ..) (by positivity)
theorem pairWeight_prod [SeminormedCommRing R] [NormOneClass R]
    (c:ℝ) (u:Finset ι) (a b:ι→ R) :
    pairWeight c (∏ i ∈ u,a i) (∏ i ∈ u,b i) ≤ ∏ i ∈ u,pairWeight c (a i) (b i):= by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    exact (pairWeight_mul ..).trans (mul_le_mul_of_nonneg_left ih (pairWeight_nonneg ..))
namespace Precise
variable [Fintype n]
section
variable [SeminormedAddCommGroup R] {A B:Matrix m n R}
theorem mono (h:Precise c s A B) (hst:s ≤ t):Precise c t A B :=
  fun i => (h i).trans (Real.exp_le_exp.mpr hst)
theorem weaken (h:Precise c s A B) (hc:c' ≤ c):Precise c' s A B :=
  fun i => (sum_le_sum fun _ _ => pairWeight_mono _ _ _ hc).trans (h i)
theorem symm (h:Precise c s A B):Precise c s B A :=
  fun i => le_trans (sum_le_sum fun _ _ => (pairWeight_comm ..).le) (h i)
theorem zero:Precise c s (0:Matrix m n R) 0:= by intro; simp [(Real.exp_pos _).le]
theorem neg (h:Precise c s A B):Precise c s (-A) (-B):= by intro i; simpa using h i
section
variable [Fintype m]
theorem refl (ha:‖A‖ ≤ exp s):Precise c s A A:= by
  intro i
  simpa using (A.row_le_opNorm i).trans ha
omit [Fintype n] in
theorem one [One R] [NormOneClass R] [DecidableEq m] :
    Precise c 0 (1:Matrix m m R) 1 :=
  refl (by rw [Real.exp_zero]; exact opNorm_one_le)
theorem left (h:Precise c s A B):‖A‖ ≤ exp s :=
  (opNorm_le_iff (Real.exp_pos _).le).mpr fun i =>
    (sum_le_sum fun _ _ => norm_le_pairWeight ..).trans (h i)
theorem right (h:Precise c s A B):‖B‖ ≤ exp s:= h.symm.left
theorem error (h:Precise c s A B):‖A - B‖ ≤ exp (s - c):= by
  refine (opNorm_le_iff (Real.exp_pos _).le).mpr fun i => ?_
  rw [Real.exp_sub,le_div_iff₀' (Real.exp_pos _),mul_sum]
  exact (sum_le_sum fun _ _ => scaled_le_pairWeight ..).trans (h i)
theorem of_norm (h:‖A‖ + (1 + exp c) * ‖A - B‖ ≤ exp s):Precise c s A B:= by
  refine fun i => (sum_le_sum fun _ _ => pairWeight_le ..).trans (le_trans ?_ h)
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (A.row_le_opNorm i)
    (mul_le_mul_of_nonneg_left ((A - B).row_le_opNorm i) (by positivity))
theorem of_error (hc:0 ≤ c) (h:‖A‖ ≤ exp s) (he:‖A - B‖ ≤ exp (s - c)) :
    Precise c (s + 2) A B:= by
  apply of_norm
  calc
    _ ≤ exp s + (1 + exp c) * exp (s - c):= by gcongr
    _ ≤ exp s * (2 + 1):= by
      rw [add_mul,one_mul,← Real.exp_add,add_sub_cancel]
      linarith [Real.exp_le_exp.mpr (sub_le_self s hc)]
    _ ≤ exp (s + 2):= by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
end
theorem add {A' B':Matrix m n R}
    (h:Precise c s A B) (h':Precise c t A' B')
    {u:ℝ} (hu:exp s + exp t ≤ exp u) :
    Precise c u (A + A') (B + B'):= by
  intro i
  refine (sum_le_sum fun _ _ => pairWeight_add ..).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (h i) (h' i)).trans hu
theorem trans {D:Matrix m n R}
    (h:Precise c s A B) (h':Precise c t B D)
    {u:ℝ} (hu:exp s + exp t ≤ exp u) :
    Precise c u A D:= by
  intro i
  refine (sum_le_sum fun j _ => pairWeight_trans _ _ (B i j) _).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (h i) (h' i)).trans hu
theorem sum {A B:ι→ Matrix m n R} {u:Finset ι} {f:ι→ ℝ}
    (h:∀ k ∈ u,Precise c (f k) (A k) (B k)) (hf:∑ k ∈ u,exp (f k) ≤ exp s) :
    Precise c s (∑ k ∈ u,A k) (∑ k ∈ u,B k):= by
  intro i
  simp only [Matrix.sum_apply]
  refine (sum_le_sum fun _ _ => pairWeight_sum ..).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun k hk => h k hk i).trans hf
theorem submatrix [Fintype q] (h:Precise c s A B)
    (u:p→ m) {v:q→ n} (hv:Function.Injective v) :
    Precise c s (A.submatrix u v) (B.submatrix u v):= by
  intro i
  let f j:= pairWeight c (A (u i) j) (B (u i) j)
  simpa only [sum_map] using! (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map ⟨v,hv⟩)) (f:= f)
    (fun _ _ _ => pairWeight_nonneg ..)).trans (h (u i))
theorem reindex [Fintype q] (h:Precise c s A B) (u:m ≃ p) (v:n ≃ q) :
    Precise c s (A.reindex u v) (B.reindex u v) :=
  h.submatrix _ v.symm.injective
theorem map_bound [SeminormedAddCommGroup S] (h:Precise c s A B)
    {F:Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f:F)
    (hf:∀ x,‖f x‖ ≤ exp t * ‖x‖) :
    Precise c (t + s) (A.map f) (B.map f):= by
  intro i
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [pairWeight,pairWeight,map_apply,map_apply,← map_sub,mul_add,
    mul_left_comm (exp t),mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact add_le_add (max_le_max (hf _) (hf _))
    (mul_le_mul_of_nonneg_left (hf _) (Real.exp_pos _).le)
theorem map [SeminormedAddCommGroup S] (h:Precise c s A B)
    {F:Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f:F)
    (hf:∀ x,‖f x‖ ≤ ‖x‖) :
    Precise c s (A.map f) (B.map f):= by
  simpa using h.map_bound (t:= 0) f (by simpa)
theorem blockDiagonal [Fintype p] [DecidableEq p] {A B:p→ Matrix m n R}
    (h:∀ k,Precise c s (A k) (B k)) :
    Precise c s (blockDiagonal A) (blockDiagonal B):= by
  rintro ⟨i,k⟩
  rw [Fintype.sum_prod_type_right,sum_eq_single_of_mem k (mem_univ _)]
  · simpa using h k i
  intro l _ hl
  simp [blockDiagonal_apply,Ne.symm hl]
omit [Fintype n] in
theorem blockDiagonal' [Fintype p] [DecidableEq p] {m n:p→ Type*}
    [∀ k,Fintype (n k)] {A B:∀ k,Matrix (m k) (n k) R}
    (h:∀ k,Precise c s (A k) (B k)) :
    Precise c s (blockDiagonal' A) (blockDiagonal' B):= by
  rintro ⟨k,i⟩
  rw [Fintype.sum_sigma,sum_eq_single_of_mem k (mem_univ _)]
  · simpa using h k i
  intro l _ hl
  simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hl)]
theorem fromRows {A' B':Matrix p n R}
    (h:Precise c s A B) (h':Precise c s A' B') :
    Precise c s (fromRows A A') (fromRows B B'):= by
  rintro (i | i)
  · exact h i
  · exact h' i
theorem fromCols [Fintype q] {A' B':Matrix m q R}
    (h:Precise c s A B) (h':Precise c t A' B')
    {u:ℝ} (hu:exp s + exp t ≤ exp u) :
    Precise c u (fromCols A A') (fromCols B B'):= by
  intro i
  rw [Fintype.sum_sum_type]
  exact (add_le_add (h i) (h' i)).trans hu
theorem entry (h:Precise c s A B) (i:m) (j:n) :
    pairWeight c (A i j) (B i j) ≤ exp s :=
  (single_le_sum (fun _ _ => pairWeight_nonneg ..) (mem_univ j)).trans (h i)
theorem of_entry (h:∀ i j,pairWeight c (A i j) (B i j) ≤ exp s)
    (ht:(Fintype.card n:ℝ) ≤ exp t) :
    Precise c (s + t) A B:= by
  intro i
  rw [add_comm,Real.exp_add]
  refine (sum_le_sum fun j _ => h i j).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right ht (Real.exp_pos s).le
theorem transpose [Fintype m] (h:Precise c s A B)
    (ht:(Fintype.card m:ℝ) ≤ exp t) :
    Precise c (s + t) Aᵀ Bᵀ :=
  of_entry (fun _ _ => h.entry ..) ht
end
section
variable [NonUnitalSeminormedRing R] {A B:Matrix m n R} [Fintype q]
theorem mul {A' B':Matrix n q R}
    (h:Precise c s A B) (h':Precise c t A' B') :
    Precise c (s + t) (A * A') (B * B'):= by
  intro i
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (Real.exp_pos _).le)
  refine (sum_le_sum fun _ _ => pairWeight_sum ..).trans ?_
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro k _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h' k) (pairWeight_nonneg ..))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => pairWeight_mul ..
theorem kronecker {A' B':Matrix p q R}
    (h:Precise c s A B) (h':Precise c t A' B') :
    Precise c (s + t) (A ⊗ₖ A') (B ⊗ₖ B'):= by
  rintro ⟨i,k⟩
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul (h i) (h' k)
    (sum_nonneg fun _ _ => pairWeight_nonneg ..) (Real.exp_pos _).le)
  rw [Fintype.sum_prod_type,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => pairWeight_mul ..
end
section
variable [SeminormedRing R] [NormOneClass R] [DecidableEq n]
theorem pow {A B:Matrix n n R} (h:Precise c s A B) (e:ℕ) :
    Precise c (e * s) (A ^ e) (B ^ e):= by
  induction e with
  | zero => simp only [Nat.cast_zero,zero_mul,pow_zero]; exact one
  | succ e ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h
theorem list_prod {l:List ι} {A B:ι→ Matrix n n R} {f:ι→ ℝ}
    (h:∀ k ∈ l,Precise c (f k) (A k) (B k)) :
    Precise c (l.map f).sum (l.map A).prod (l.map B).prod:= by
  induction l with
  | nil => simpa using (one (R:= R) (m:= n) (c:= c))
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    exact (h k List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
end
open OAT.MatrixApprox
omit [Fintype n] in
theorem piKronecker [Fintype ι] [DecidableEq ι] [SeminormedCommRing R] [NormOneClass R]
    {m n:ι→ Type*} [∀ i,Fintype (n i)]
    {A B:∀ i,Matrix (m i) (n i) R} {f:ι→ ℝ}
    (h:∀ i,Precise c (f i) (A i) (B i)) :
    Precise c (∑ i,f i) (piKronecker A) (piKronecker B):= by
  intro x
  rw [Real.exp_sum]
  refine le_trans ?_ (prod_le_prod ?_ (fun i _ => h i (x i)))
  · rw [Fintype.prod_sum]
    exact sum_le_sum fun _ _ => pairWeight_prod ..
  · exact fun _ _ => sum_nonneg fun _ _ => pairWeight_nonneg ..
end Precise
end Matrix
end
end
end

-- Shared.TuneRoot
section
namespace OAT
open Complex
theorem exists_root_near (z:ℂ) (hz:‖z‖ = 1) {ε:ℝ} (hε:0 < ε) :
    ∃ x:qbar,IsOfFinOrder x ∧ ‖(x:ℂ) - z‖ < ε:= by
  let f (x:ℝ):ℂ:= exp ((x:ℂ) * (2 * Real.pi * I))
  have hf:Continuous f:= by fun_prop
  let a:ℝ:= z.arg / (2 * Real.pi)
  have ha:f a = z:= by
    convert norm_mul_exp_arg_mul_I z using 1
    unfold f a
    rw [hz]
    push_cast
    rw [one_mul,← mul_assoc,div_mul_cancel₀]
    exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  obtain ⟨δ,hδ,hfδ⟩:= Metric.continuousAt_iff.mp (hf.continuousAt (x:= a)) ε hε
  obtain ⟨q,hq⟩:= Rat.denseRange_cast.exists_dist_lt a hδ
  rw [dist_comm] at hq
  have near:= hfδ hq
  rw [ha,dist_eq_norm] at near
  have root:f q ^ q.den = 1:= by
    unfold f
    rw [← exp_nat_mul,← mul_assoc]
    push_cast
    rw [show (q.den:ℂ) * q = q.num by exact_mod_cast q.den_mul_eq_num]
    apply exp_int_mul_two_pi_mul_I
  have ho:= isOfFinOrder_iff_pow_eq_one.mpr ⟨_,q.den_pos,root⟩
  have alg:f q ∈ qbar:= mem_algebraicClosure_iff.mpr
    ((isIntegral_root ho).tower_top.isAlgebraic)
  exact ⟨⟨_,alg⟩,isOfFinOrder_iff_pow_eq_one.mpr ⟨_,q.den_pos,Subtype.ext root⟩,near⟩
private theorem chord (z:ℂ) (n:ℕ) (hn:‖z‖ < 2 * n) :
    ∃ u v:ℂ,‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (n:ℂ) * (u + v) = z:= by
  have hn':= lt_of_le_of_lt (norm_nonneg z) hn
  let t:= Real.arccos (‖z‖ / (2 * n))
  have ht:2 * n * Real.cos t = ‖z‖:= by
    rw [Real.cos_arccos,mul_div_cancel₀ _ hn'.ne']
    · exact le_trans (neg_nonpos.mpr zero_le_one) (by positivity)
    · exact ((div_lt_one hn').mpr hn).le
  have ht':2 * n * cos t = ‖z‖:= by
    simpa using congrArg ofReal ht
  let e:= exp (z.arg * I)
  refine ⟨exp (t * I) * e,exp (((-t:ℝ):ℂ) * I) * e,
    by simp [e],by simp only [e,norm_mul,norm_exp_ofReal_mul_I,mul_one],?_⟩
  have ha:exp (t * I) + exp (((-t:ℝ):ℂ) * I) = 2 * cos t:= by
    rw [ofReal_neg,exp_mul_I,exp_mul_I,cos_neg,sin_neg]
    ring
  rw [← add_mul,ha,← mul_assoc,← mul_assoc,mul_comm (n:ℂ),ht']
  exact norm_mul_exp_arg_mul_I z
theorem tuneRoot (z:ℂ) {ε:ℝ} (hε:0 < ε) :
    ∃ a:qbar,‖(a:ℂ) - z‖ ≤ ε ∧ IsIntegral ℤ a ∧
    ∀ σ:qbar →+* ℂ,‖σ a‖ ≤ ‖z‖ + 2:= by
  let n:= ⌊‖z‖ / 2⌋₊ + 1
  have tn:‖z‖ < 2 * n:= by
    unfold n; push_cast; linarith [Nat.lt_floor_add_one (‖z‖ / 2)]
  have sn:n * 2 ≤ ‖z‖ + 2:= by
    unfold n; push_cast
    linarith [Nat.floor_le (show 0 ≤ ‖z‖ / 2 by positivity)]
  have hn:0 < (n:ℝ):= by unfold n; positivity
  obtain ⟨u,v,hu,hv,huv⟩:= chord z n tn
  have h:0 < ε / 2 / n:= by positivity
  obtain ⟨x,hx,hxu⟩:= exists_root_near u hu h
  obtain ⟨y,hy,hyv⟩:= exists_root_near v hv h
  refine ⟨n * (x + y),?_,(isIntegral_natCast n).mul
    ((isIntegral_root hx).add (isIntegral_root hy)),?_⟩
  · push_cast
    conv_lhs => rhs; rw [← huv]
    rw [← mul_sub,norm_mul,Complex.norm_natCast,add_sub_add_comm]
    rw [lt_div_iff₀' hn] at hxu hyv
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hn.le).trans
    rw [mul_add]
    linarith
  · intro σ
    have one {a} (ha:IsOfFinOrder a):‖σ a‖ = 1:= by
      apply IsOfFinOrder.norm_eq_one
      obtain ⟨k,hk,hk'⟩:= ha.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by rw [← map_pow,hk',map_one]⟩
    rw [map_mul,map_natCast,map_add,norm_mul,Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn.le) sn
    simpa [one hx,one hy,one_add_one_eq_two] using norm_add_le (σ x) (σ y)
end OAT
end

-- Shared.MvPolynomial.Sum
section
section
noncomputable section
open scoped NNReal OAT.MvPolynomialNorm
variable {σ τ:Type*}
namespace Finsupp
lemma induction_sumElim {γ:Type*} [Zero γ] {motive:(σ ⊕ τ →₀ γ)→ Prop}
    (d:σ ⊕ τ →₀ γ) (sumElim:∀ a b,motive (sumElim a b)):motive d:= by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..
@[simp]
lemma degree_sumElim (a:σ →₀ ℕ) (b:τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)
end Finsupp
namespace MvPolynomial
variable {R S:Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a:σ →₀ ℕ) (b:τ →₀ ℕ)
  (p:MvPolynomial (σ ⊕ τ) R) (q:MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p:= by
  exact AddMonoidAlgebra.coeff_domCongr (R:= R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a,b)
lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q):= by
  rw [← coeff_coeff_sumAlgEquiv,AlgEquiv.apply_symm_apply]
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q):= by
  exact AddMonoidAlgebra.coeff_domCongr (R:= R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b,a)
lemma sumAlgEquiv_monomial_sumElim (x:R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x):= by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv,coeff_monomial_apply,coeff_monomial_apply]
  have:a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h:a = i <;> simp [h]
lemma sumAlgEquiv_symm_monomial_monomial (x:R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x:= by
  rw [← sumAlgEquiv_monomial_sumElim,AlgEquiv.symm_apply_apply]
lemma sumAlgEquiv_map (f:R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p):= by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv,coeff_map_apply,coeff_map_apply,coeff_map_apply,coeff_coeff_sumAlgEquiv]
lemma eval₂Hom_sumAlgEquiv (f:R →+* S) (x:σ→ S) (y:τ→ S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p:= by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | mul_X _ i h =>
    rw [map_mul,map_mul,map_mul,h]
    cases i <;> simp
lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b,a.sumElim b ∈ p.support:= by
  simp only [mem_support_iff,← coeff_coeff_sumAlgEquiv]
  simp [Ne,MvPolynomial.ext_iff]
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support:= by
  rw [mem_support_iff,mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]
lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support:= by
  rw [mem_support_iff,mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]
lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree:= by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b,hb⟩:= (mem_support_sumAlgEquiv ..).mp ha
  have h:= degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h
lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree:= by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h:= degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega
lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)
lemma totalDegree_sumAlgEquiv_symm_le {d:ℕ}
    (h:∀ a ∈ q.support,(coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d:= by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm,Finsupp.degree_sumElim]
    intro hb
    have ha:a ∈ q.support:= by
      apply mem_support_iff.mpr
      intro hz
      simp [hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))
lemma degreeOf_sumAlgEquiv (i:σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p:= by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b,hb⟩:= (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n:= .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b,hb⟩)
lemma degreeOf_coeff_sumAlgEquiv_le (j:τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p:= by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n:= .inr j)).mp le_rfl _ hb
lemma sumAlgEquiv_rename_inl (p:MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p
lemma sumAlgEquiv_rename_inr (p:MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p):= by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add,h,g]
  | mul_X _ i h => cases i <;> simp [h]
end
section Subring
variable [CommRing R] (s:Subring R)
lemma sumAlgEquiv_mem_coeffsSubring (p:MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s:= by
  simp only [mem_coeffsSubring,coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => Finsupp.induction_sumElim (motive:= fun d => coeff d p ∈ s) d h,fun h _ _ => h _⟩
lemma sumAlgEquiv_symm_mem_coeffsSubring (q:MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s):= by
  rw [← sumAlgEquiv_mem_coeffsSubring,AlgEquiv.apply_symm_apply]
lemma commAlgEquiv_mem_coeffsSubring (q:MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s):= by
  simp only [mem_coeffsSubring,coeff_coeff_commAlgEquiv]
  exact forall_comm
end Subring
lemma sum_support_split [CommSemiring R] {M:Type*} [AddCommMonoid M]
    (p:MvPolynomial (σ ⊕ τ) R) (f:(σ ⊕ τ →₀ ℕ)→ M) :
    ∑ d ∈ p.support,f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support,f (a.sumElim b):= by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a,b⟩ _ ⟨i,j⟩ _ h
    have:(a,b) = (i,j):= Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a,b⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b,hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl
section
lemma radiusWeight_sumElim (r:σ→ ℝ≥0) (s:τ→ ℝ≥0)
    (a:σ →₀ ℕ) (b:τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b:= by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl
variable [CommRing R] {F:Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v:F) (r:σ→ ℝ≥0) (s:τ→ ℝ≥0)
  (p:MvPolynomial (σ ⊕ τ) R) (q:MvPolynomial σ (MvPolynomial τ R))
lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p:= by
  simp only [l1_apply,Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv,radiusWeight_sumElim,mul_assoc,mul_comm (radiusWeight s b)]
lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q:= by
  rw [← l1_sumAlgEquiv,AlgEquiv.apply_symm_apply]
lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q:= by
  obtain ⟨p,rfl⟩:= (sumAlgEquiv R σ τ).surjective q
  have:Sum.elim s r ∘ Sum.swap = Sum.elim r s:= by ext (_ | _) <;> rfl
  have hi:Function.Injective (Sum.swap:σ ⊕ τ→ _):= (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv,l1_sumAlgEquiv,l1_sumAlgEquiv,
    l1_rename _ _ hi,this]
end
variable [SeminormedCommRing R]
@[simp]
lemma norm_sumAlgEquiv (p:MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖:= by
  have h:= l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have:Sum.elim (1:σ→ ℝ≥0) (1:τ→ ℝ≥0) = 1:= by ext (_ | _) <;> rfl
  rw [this] at h
  exact h
@[simp]
lemma norm_sumAlgEquiv_symm (q:MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖:= by
  rw [← norm_sumAlgEquiv,AlgEquiv.apply_symm_apply]
@[simp]
lemma norm_commAlgEquiv (q:MvPolynomial σ (MvPolynomial τ R)) :
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q
end MvPolynomial
end
end
end

-- CurvePeriods.Descent.Walk
section
section
noncomputable section
namespace OAT.CurvePeriods.Descent
open Pace Filter Topology
open Real (log)
variable {L:ℕ}
public abbrev Mono (L:ℕ):= Vars L →₀ ℕ
section
variable (p:Pace L) (k:ℕ)
public def threshold:ℝ:= lam L ^ 2 * k * p.N
public def heavy (β:Mono L):Finset (Lane L) :=
  Finset.univ.filter fun l => threshold p k ≤ laneMass p.w β l
public def Light (β:Mono L):Prop :=
  (∑ l,laneMass p.w β l) ≤ (m L:ℝ)^2 * k * p.N
variable {n S:Type} [Fintype n]
public structure Walk (ν:S→ n→ ℝ) (κ:ℝ)
    (W:ℕ→ Mono L→ Prop):Prop where
  start:∃ β,W 0 β ∧ Light p k β
  step (s) (hs:s < depth L) (α:Mono L) (hα:W s α) (ha:Light p k α) :
    ∃ β,β ≤ α ∧ L^3 < (heavy p k β).card ∧
      ∀ e:n ↪ Lane L,threshold p k ≤ blockMass e p.w β →
      ∃ γ u,W (s+1) γ ∧ SameGrade e β γ ∧
        charge e p.w (ν u) γ ≤ κ/2 * blockMass e p.w β
end
section
variable {p:Pace L} {k:ℕ} {α β:Mono L}
theorem threshold_pos (p:Pace L) (hk:0 < k):0 < threshold p k:= by
  have:= p.N_pos
  have:= lam_pos L
  unfold threshold
  positivity
theorem Light.mono (h:Light p k α) (hle:β ≤ α):Light p k β :=
  (Finset.sum_le_sum fun l _ => laneMass_mono p.w hle l).trans h
theorem Light.grade {n:Type} [Fintype n] {e:n ↪ Lane L}
    (h:Light p k α) (hg:SameGrade e α β):Light p k β:= by
  refine le_of_eq_of_le ?_ h
  apply Eq.symm
  rw [sum_eq_block_add_off e,sum_eq_block_add_off e (laneMass p.w β)]
  exact congrArg₂ (· + ·) (hg.blockMass_eq p.w) (Finset.sum_congr rfl fun _ hl =>
    hg.laneMass_off p.w (by simpa [Set.mem_range] using hl))
end
namespace Walk
variable {n S:Type} [Fintype n]
private theorem tangential (y:n→ ℝ) (hy:∀ i,0 ≤ y i)
    {c M:ℝ} (hc:0 < c) (hM:2 * c ≤ M)
    (hs:∑ i,(c + y i) ≤ (Fintype.card n:ℝ) * M)
    (w:n→ ℝ) (hw:0 ≤ ∑ i,w i)
    (hbias:∑ i,w i * y i ≤ 0) (hpos:∀ i,0 < 1 + w i) :
    (∑ i,log (c + y i)) + ∑ i,log (1 + w i) ≤
      (Fintype.card n:ℝ) * log M + (∑ i,w i) / 2:= by
  have hm:0 < M:= by linarith
  rw [← Finset.sum_add_distrib]
  apply le_trans (Finset.sum_le_sum (g:= fun i =>
    log M - 1 + ((c + y i) + w i * c + w i * y i) / M) ?_)
  · rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,← le_sub_iff_add_le',div_le_iff₀ hm]
    linarith only [hs,hbias,mul_le_mul_of_nonneg_left hM hw]
  · intro i _
    have h:0 < c + y i:= add_pos_of_pos_of_nonneg hc (hy i)
    have hz:= Real.log_le_sub_one_of_pos (div_pos (mul_pos h (hpos i)) hm)
    rw [Real.log_div (mul_pos h (hpos i)).ne' hm.ne',Real.log_mul h.ne' (hpos i).ne'] at hz
    linear_combination hz
private theorem discount {ε:ℝ} (hε:0 < ε) (v:ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),0 < 1 + t * v ∧ t*v - t*ε ≤ log (1 + t*v):= by
  have hs:ContinuousAt (fun t => 1 + t * v) (0:ℝ):= by fun_prop
  have ha:= (continuousAt_const (y:= (0:ℝ))).eventually_lt hs (by simp)
  have hb:= (continuousAt_const (y:= v - ε)).eventually_lt
    ((continuousAt_const (y:= v)).div hs (by simp)) (by simpa using hε)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ha,mem_nhdsWithin_of_mem_nhds hb,
    self_mem_nhdsWithin] with t hpos hlt ht
  refine ⟨hpos,le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)⟩
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left hlt.le (le_of_lt ht)).trans_eq ?_
  rw [Pi.div_apply]
  field_simp
  ring
private def Drop (ν:S→ n→ ℝ) (κ δ:ℝ):Prop :=
  ∀ (x y:n→ ℝ) (c:ℝ),0 < c→ (∀ i,c ≤ x i)→ (∀ i,0 ≤ y i) →
    (∀ i j,log (c + x i) ≤ log (c + x j) + δ) →
    ∑ i,x i = ∑ i,y i →
    ∀ u:S,(∑ i,ν u i * y i) ≤ κ/2 * ∑ i,y i →
    (∑ i,log (c + y i)) + δ ≤ ∑ i,log (c + x i)
private theorem exists_drop [Nonempty n] [Finite S]
    {ν:S→ n→ ℝ} {κ:ℝ} (hκ:0 < κ) (hν:∀ u,κ * Fintype.card n ≤ ∑ i,ν u i) :
    ∃ δ > 0,Drop ν κ δ:= by
  have he:0 < κ / 16:= by positivity
  have disc:= eventually_all.mpr fun u => eventually_all.mpr fun i =>
    discount he (ν u i - κ/2)
  obtain ⟨t,ha,ht⟩:= (disc.and self_mem_nhdsWithin).exists
  change 0 < t at ht
  let δ:= t * (κ / 16)
  have hd:0 < δ:= mul_pos ht he
  refine ⟨δ,hd,?_⟩
  intro x y c hc hx hy hxy hs u hbias
  let w (i):= t * (ν u i - κ / 2)
  have hw:(Fintype.card n:ℝ) * (8 * δ) ≤ ∑ i,w i:= by
    simp only [w,δ,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ]
    linear_combination t * (hν u)
  have disc:∑ i,(w i - δ) ≤ ∑ i,log (1 + w i) :=
    Finset.sum_le_sum fun i _ => (ha u i).2
  have bias:∑ i,w i * y i ≤ 0:= by
    simp only [w,mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hbias)
  obtain ⟨j,hj⟩:= Finite.exists_max x
  have hMax:(∑ i,(c + y i)) ≤ (Fintype.card n:ℝ) * (c + x j):= by
    rw [Finset.sum_add_distrib,← hs,← Finset.sum_add_distrib]
    simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using
      Finset.sum_le_sum (s:= Finset.univ) (fun i _ => add_le_add_right (hj i) c)
  have h:= tangential y hy hc (by linarith only [hx j]) hMax w
    ((by positivity:(0:ℝ) ≤ Fintype.card n * (8 * δ)).trans hw) bias (fun i => (ha u i).1)
  have hLow:= Finset.sum_le_sum (s:= Finset.univ) (fun i _ => hxy j i)
  have hcδ:δ ≤ Fintype.card n * δ :=
    le_mul_of_one_le_left hd.le (by exact_mod_cast Fintype.card_pos)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at disc
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hLow
  linarith only [hd,hw,disc,h,hLow,hcδ]
private theorem pigeon {ι:Type} (f:ι→ ℝ) {s:Finset ι} {b:ℕ} {δ:ℝ}
    (hδ:0 < δ) (h:b * Fintype.card n < s.card)
    (h0:∀ i,0 ≤ f i) (hb:∀ i,f i < b * δ) :
    ∃ e:n ↪ ι,(∀ i,e i ∈ s) ∧ ∀ i j,f (e i) ≤ f (e j) + δ:= by
  let bin (i):= ⌊f i / δ⌋₊
  have hn i:= div_nonneg (h0 i) hδ.le
  have hr (i) (_:i ∈ s):bin i ∈ Finset.range b :=
    Finset.mem_range.mpr ((Nat.floor_lt (hn i)).mpr ((div_lt_iff₀ hδ).mpr (hb i)))
  rw [← Finset.card_range b] at h
  obtain ⟨k,_,hmany⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hr h
  rw [← Fintype.card_coe] at hmany
  obtain ⟨e⟩:= Function.Embedding.nonempty_of_card_le hmany.le
  have he i:= Finset.mem_filter.mp (e i).property
  refine ⟨e.trans (.subtype _),(fun i => (he i).1),fun i j => ?_⟩
  change f (e i) ≤ f (e j) + δ
  have lo:bin (e j) * δ ≤ f (e j):= (le_div_iff₀ hδ).mp (Nat.floor_le (hn _))
  have hi:f (e i) < (bin (e i) + 1) * δ:= (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  rw [(he i).2.trans (he j).2.symm] at hi
  linarith only [hi,lo]
private def part (p:Pace L) (k:ℕ) (α:Mono L) (l:Lane L):ℝ :=
  log (threshold p k + laneMass p.w α l) - log (threshold p k)
variable {p:Pace L} {k:ℕ} {α:Mono L}
private theorem part_nonneg (hk:0 < k) (l:Lane L) :
    0 ≤ part p k α l :=
  sub_nonneg.mpr <| Real.log_le_log (threshold_pos p hk)
    (le_add_of_nonneg_right (laneMass_nonneg ..))
private theorem max_range (hL:1 ≤ L) :
    log (2 * (m L:ℝ)^2) - log (lam L ^ 2) ≤ 5 * (L:ℝ)^2:= by
  simp only [m,Nat.cast_pow,Nat.cast_ofNat,lam,Real.log_mul (by positivity:(2:ℝ) ≠ 0)
    (show ((2:ℝ)^L)^2 ≠ 0 by positivity),Real.log_pow,Real.log_inv]
  have h2:log 2 ≤ 1:= by
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)]
  have hL':1 ≤ (L:ℝ):= by exact_mod_cast hL
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (L:ℝ))]
private theorem part_le (hL:1 ≤ L) (hk:0 < k) (hα:Light p k α) (l:Lane L) :
    part p k α l ≤ 5 * (L:ℝ)^2:= by
  have:= lam_pos L
  have hm:1 ≤ (m L:ℝ):= by exact_mod_cast m_pos L
  have:= p.N_pos
  have h:threshold p k ≤ (m L:ℝ)^2 * k * p.N:= by
    unfold threshold
    gcongr
    exact (lam_le_one L).trans hm
  have hi:laneMass p.w α l ≤ (m L:ℝ)^2 * k * p.N :=
    le_trans (Finset.single_le_sum (f:= laneMass p.w α)
      (fun _ _ => laneMass_nonneg ..) (Finset.mem_univ l)) hα
  have hi':threshold p k + laneMass p.w α l ≤ 2 * (m L:ℝ)^2 * (k * (p.N:ℝ)):= by
    linarith only [h,hi]
  unfold part
  refine (sub_le_sub_right (Real.log_le_log
    (add_pos_of_pos_of_nonneg (threshold_pos p hk) (laneMass_nonneg ..)) hi') _).trans ?_
  rw [threshold,mul_assoc ((lam L)^2),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity:(lam L)^2 ≠ 0) (by positivity),add_sub_add_right_eq_sub]
  exact max_range hL
private def score (p:Pace L) (k:ℕ) (α:Mono L):ℝ:= ∑ l,part p k α l
private theorem score_nonneg (hk:0 < k):0 ≤ score p k α :=
  Finset.sum_nonneg fun _ _ => part_nonneg hk _
private theorem score_max (hL:1 ≤ L) (hk:0 < k) (hα:Light p k α) :
    score p k α ≤ 5 * (L:ℝ)^7:= by
  refine (Finset.sum_le_sum fun _ _ => part_le hL hk hα _).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,r,Nat.cast_pow]
  exact le_of_eq (by ring)
private theorem score_mono (hk:0 < k) {β:Mono L} (hle:β ≤ α) :
    score p k β ≤ score p k α :=
  Finset.sum_le_sum fun _ _ => sub_le_sub_right (Real.log_le_log
    (add_pos_of_pos_of_nonneg (threshold_pos p hk) (laneMass_nonneg ..))
    (add_le_add le_rfl (laneMass_mono _ hle _))) _
variable {W:ℕ→ Mono L→ Prop} {ν:S→ n→ ℝ} {κ δ:ℝ}
private theorem score_drop (hk:0 < k) (hdrop:Drop ν κ δ)
    {e:n ↪ Lane L} {β γ:Mono L} (hgrade:SameGrade e β γ)
    (hmem:∀ i,threshold p k ≤ laneMass p.w β (e i))
    (hbin:∀ i j,part p k β (e i) ≤ part p k β (e j) + δ)
    (u:S) (hbias:charge e p.w (ν u) γ ≤ κ/2 * blockMass e p.w β) :
    score p k γ + δ ≤ score p k β:= by
  unfold score part
  rw [sum_eq_block_add_off e]
  conv_rhs => rw [sum_eq_block_add_off e]
  rw [add_right_comm]
  refine add_le_add ?_ (Finset.sum_le_sum fun l hl => ?_)
  · rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,sub_add_eq_add_sub]
    have hm:= hgrade.blockMass_eq p.w
    rw [hm] at hbias
    refine sub_le_sub_right (hdrop (fun i => laneMass p.w β (e i))
      (fun i => laneMass p.w γ (e i)) _ (threshold_pos p hk) hmem
      (fun _ => laneMass_nonneg ..) (fun i j => ?_) hm u hbias) _
    unfold part at hbin
    linarith only [hbin i j]
  · rw [hgrade.laneMass_off p.w (by simpa [Set.mem_range] using hl)]
variable [Nonempty n]
private theorem range_obstruction (hW:Walk p k ν κ W)
    (hL:1 ≤ L) (hk:0 < k)
    (hδ:0 < δ) (hdrop:Drop ν κ δ)
    (b:ℕ) (hb:b * Fintype.card n ≤ L^3) (hb':5 * (L:ℝ)^2 < b * δ) :
    depth L * δ ≤ 5 * (L:ℝ)^7:= by
  have claim (s:ℕ) (hs:s ≤ depth L) :
      ∃ α,W s α ∧ Light p k α ∧ score p k α + s * δ ≤ 5 * (L:ℝ)^7:= by
    induction s with
    | zero =>
      obtain ⟨α,hw,ha⟩:= hW.start
      exact ⟨_,hw,ha,by simpa using score_max hL hk ha⟩
    | succ s ih =>
      obtain ⟨α,hw,ha,hsc⟩:= ih (Nat.le_of_succ_le hs)
      obtain ⟨β,hle,hm,hstep⟩:= hW.step s hs α hw ha
      have hb0:= ha.mono hle
      obtain ⟨e,he,hbin⟩:= pigeon (part p k β) hδ (lt_of_le_of_lt hb hm)
        (part_nonneg hk) (fun _ => (part_le hL hk hb0 _).trans_lt hb')
      have hmem i:= (Finset.mem_filter.mp (he i)).2
      obtain ⟨i⟩:= ‹Nonempty n›
      obtain ⟨γ,u,hγ,hg,hbias⟩ :=
        hstep e ((hmem i).trans (laneMass_le_blockMass ..))
      refine ⟨_,hγ,hb0.grade hg,?_⟩
      have h:= (score_drop hk hdrop hg hmem hbin u hbias).trans (score_mono hk hle)
      push_cast
      linarith only [h,hsc]
  obtain ⟨_,_,_,h⟩:= claim _ le_rfl
  exact le_trans (le_add_of_nonneg_left (score_nonneg hk)) h
theorem obstruction [Finite S] (hκ:0 < κ) (hν:∀ u,κ * Fintype.card n ≤ ∑ i,ν u i) :
    ∀ᶠ L in atTop,∀ (p:Pace L) (k:ℕ),0 < k→ ∀ W,¬Walk p k ν κ W:= by
  obtain ⟨δ,hδ,hdrop⟩:= exists_drop hκ hν
  obtain ⟨d,hd⟩:= exists_nat_gt (5 / δ)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (d * Fintype.card n)] with
    L hL hL' p k hk W hW
  have hl:0 < (L:ℝ):= by exact_mod_cast hL
  have hd':= (div_lt_iff₀ hδ).mp hd
  have hl':5 < L * δ :=
    hd'.trans_le (mul_le_mul_of_nonneg_right (by
      exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos) hL') hδ.le)
  have range:depth L * δ ≤ 5 * (L:ℝ)^7:= by
    refine range_obstruction hW hL hk hδ hdrop (d * L^2) ?_ ?_
    · rw [mul_right_comm,pow_succ' L 2]
      exact Nat.mul_le_mul_right _ hL'
    · push_cast
      rw [mul_right_comm (d:ℝ)]
      exact mul_lt_mul_of_pos_right hd' (by positivity)
  rw [depth,Nat.cast_pow,pow_succ' _ 7,mul_right_comm] at range
  exact (mul_lt_mul_of_pos_right hl' (by positivity:0 < (L:ℝ)^7)).not_ge range
end Walk
end OAT.CurvePeriods.Descent
end
end
end

-- CurvePeriods.Descent.Signal
section
section
noncomputable section
namespace OAT.CurvePeriods.Descent
open Pace MvPolynomial Tensor.Dual
variable {L:ℕ}
public abbrev Pol (L:ℕ):= MvPolynomial (Vars L) ℂ
public def load (p:Pace L) (s:Finset (Lane L)):Mono L →+ ℝ where
  toFun α:= ∑ l ∈ s,laneMass p.w α l
  map_zero':= by simp [laneMass]
  map_add':= by simp [laneMass_add,Finset.sum_add_distrib]
public def High (w:Mono L →+ ℝ) (f:Pol L) (a:ℝ):Prop :=
  ∀ α ∈ f.support,a ≤ w α
namespace High
variable {w:Mono L →+ ℝ} {a b:ℝ} {f g:Pol L}
variable {I:Type} {s:Finset I} {F:I→ Pol L}
theorem lower (h:High w f a) (hb:b ≤ a):High w f b :=
  fun α hα => hb.trans (h α hα)
theorem bound {α:Mono L} (hα:α ∈ f.support) (h:High w f a) :
    a ≤ w α:= h _ hα
theorem zero:High w 0 a:= by simp [High]
theorem const (c:ℂ):High w (C c) 0:= by
  intro α hα
  rw [eq_zero_of_mem_support_C hα,map_zero]
theorem sum (h:∀ i ∈ s,High w (F i) a):High w (∑ i ∈ s,F i) a:= by
  intro α hα
  obtain ⟨i,hi,hm⟩:= mem_support_sum hα
  exact h i hi α hm
theorem mul (h:High w f a) (k:High w g b) :
    High w (f * g) (a + b):= by
  rintro α hα
  obtain ⟨_,h₁,_,h₂,rfl⟩:= mem_support_mul hα
  rw [map_add]
  exact add_le_add (h _ h₁) (k _ h₂)
theorem prod (h:∀ i ∈ s,High w (F i) a) :
    High w (∏ i ∈ s,F i) (s.card * a):= by
  intro α hα
  obtain ⟨_,hm,rfl⟩:= mem_support_prod hα
  rw [map_sum,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => h i hi _ (hm i hi)
theorem mul_C (h:High w f a) (c:ℂ):High w (f * C c) a :=
  (h.mul (const c)).lower (by simp)
variable {p:Pace L} {t:Finset (Lane L)}
theorem all (f:Pol L):High (load p t) f 0 :=
  fun _ _ => Finset.sum_nonneg fun _ _ => laneMass_nonneg ..
theorem mul_any (h:High (load p t) f a) (g:Pol L) :
    High (load p t) (f * g) a :=
  (h.mul (all g)).lower (by simp)
theorem any_mul (g:Pol L) (h:High (load p t) f a) :
    High (load p t) (g * f) a :=
  ((all g).mul h).lower (by simp)
end High
public abbrev Limited (p:Pace L) (f:Pol L) :=
  High (-load p Finset.univ) f (-((m L:ℝ)^2 * p.N))
public abbrev Discard (p:Pace L) (t:Finset (Lane L)) (f:Pol L) :=
  High (load p tᶜ) f (lam L * p.N)
variable {p:Pace L} {k:ℕ}
theorem light_side (p:Pace L) (k:ℕ) (α:Mono L) :
    load p (heavy p k α)ᶜ α ≤ r L * threshold p k:= by
  unfold load
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  refine le_trans (Finset.sum_le_sum (g:= fun _ => threshold p k) (fun l hl => ?_)) ?_
  · exact le_of_lt (by simpa [heavy] using hl)
  · rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold threshold; positivity)
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
variable {I P:Type} [Fintype I] {f:(Fin k→ I)→ ℤ} {j:ℕ} {α:Mono L}
public def Signal (f:(Fin k→ I)→ ℤ) (j:ℕ) (T E:I→ Pol L) (α:Mono L):Prop :=
  coeff α (splitDot f j T E) ≠ 0
theorem Signal.light {T E:I→ Pol L} (h:Signal f 0 T E α)
    (hlim:∀ i,Limited p (T i)):Light p k α:= by
  suffices hi:High (-load p Finset.univ) (splitDot f 0 T E) (-((m L:ℝ)^2 * k * p.N)) from
    neg_le_neg_iff.mp (hi _ (mem_support_iff.mpr h))
  classical
  rw [splitDot_zero]
  refine High.sum fun i _ => ?_
  rw [mul_comm,← map_intCast (C:ℂ →+* Pol L)]
  have hr:= High.prod (s:= Finset.univ) (fun l _ => hlim (i l))
  refine (hr.mul_C _).lower ?_
  rw [Finset.card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)
public abbrev Parametric (L:ℕ) (P:Type):= MvPolynomial P (Pol L)
public def Detect (f:(Fin k→ I)→ ℤ) (j:ℕ) (T E:I→ Parametric L P) (α:Mono L):Prop :=
  ∃ d,coeff α (coeff d (splitDot f j T E)) ≠ 0
variable {A E:I→ Parametric L P}
theorem Signal.detach {q:P→ Pol L}
    (h:Signal f j (eval q ∘ A) (eval q ∘ E) α) :
    ∃ β,β ≤ α ∧ Detect f j A E β:= by
  unfold Signal at h
  rw [← map_splitDot] at h
  rw [eval_eq] at h
  obtain ⟨d,_,hd⟩:= mem_support_sum (mem_support_iff.mpr h)
  obtain ⟨β,hb,_,_,rfl⟩:= mem_support_mul hd
  exact ⟨β,le_self_add,d,mem_support_iff.mp hb⟩
theorem Detect.specialize (h:Detect f j A E α) :
    ∃ q:P→ ℂ,Signal f j (eval (C ∘ q) ∘ A) (eval (C ∘ q) ∘ E) α:= by
  obtain ⟨d,h⟩:= h
  obtain ⟨q,_,hq⟩:= exists_root_norm_ge_coeff (splitDot f j A E) d (lcoeff ℂ α)
  use q
  unfold Signal
  rw [← map_splitDot]
  exact norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le hq)
variable {θ:ℝ} {B T G:I→ Pol L}
private theorem vanish_poly (h:∀ x:Vars L→ ℂ,∀ y,PairVanishes f θ (eval x ∘ B) y)
    (Y:I→ Polynomial (Pol L)) :
    PairVanishes f θ (Polynomial.C ∘ B) Y:= by
  intro s hs
  apply Polynomial.funext
  intro z
  change Polynomial.evalRingHom z _ = Polynomial.evalRingHom z _
  rw [map_zero,map_splitDot,show Polynomial.evalRingHom z ∘ (Polynomial.C ∘ B) = B
    by funext; simp]
  exact PairVanishes.of_grid (fun _ => Set.univ) (fun _ => Set.infinite_univ) (fun x _ => h x _) s hs
theorem Signal.cost {t:Finset (Lane L)} (hsig:Signal f j T G α)
    (h:∀ x:Vars L→ ℂ,∀ y,PairVanishes f θ (eval x ∘ B) y)
    (hd:∀ i,Discard p t (T i - B i)) :
    (θ * k - j) * (lam L * p.N) < load p tᶜ α:= by
  classical
  let D:= T - B
  unfold Signal at hsig
  rw [show T = B + D by dsimp [D]; abel,splitDot_translate] at hsig
  obtain ⟨s,_,hs⟩:= mem_support_sum (mem_support_iff.mpr hsig)
  have hrate:θ * k < s:= by
    by_contra! hle
    rw [vanish_poly h _ s hle] at hs
    simp at hs
  have:= lam_pos L
  have:= p.N_pos
  rw [coeff_splitDot] at hs
  refine (mul_lt_mul_of_pos_right (sub_lt_sub_right hrate (j:ℝ))
    (by positivity:0 < lam L * p.N)).trans_le ?_
  refine High.bound hs ?_
  refine High.sum fun i _ => High.any_mul _ (High.sum fun u hu =>
    High.mul_any (High.sum fun v hv => High.any_mul _ ?_) _)
  obtain ⟨_,hcu⟩:= Finset.mem_powersetCard.mp hu
  obtain ⟨hvu,hcv⟩:= Finset.mem_powersetCard.mp hv
  have hprod:= High.prod (F:= fun l => D (i l)) (s:= u \ v)
    (fun l _ => hd (i l))
  rwa [Finset.card_sdiff_of_subset hvu,Nat.cast_sub (Finset.card_le_card hvu),
    hcu,hcv] at hprod
public def Within (L k s j:ℕ):Prop :=
  (j:ℝ) ≤ s * (k / (m L:ℝ))
theorem Within.start:Within L k 0 0:= by simp [Within]
theorem Within.succ {s j':ℕ} (h:Within L k s j)
    (h':(j':ℝ) ≤ j + k / (m L:ℝ)):Within L k (s+1) j':= by
  rw [Within,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact h'.trans (add_le_add h le_rfl)
public def Slack (L:ℕ) (θ:ℝ):Prop :=
  (depth L:ℝ) / m L + lam L * r L ≤ θ
open Filter Topology in
theorem slack (hθ:0 < θ):∀ᶠ L in atTop,Slack L θ:= by
  unfold Slack depth r
  push_cast
  exact ((pow_little_m 8).tendsto_div_nhds_zero.add (lam_poly 5)).eventually
    (ge_mem_nhds (by simpa using hθ))
theorem Signal.no_trim (hsig:Signal f j T G α)
    (hslack:Slack L θ) {s:ℕ} (hs:s ≤ depth L) (hj:Within L k s j)
    (h:∀ x:Vars L→ ℂ,∀ y,PairVanishes f θ (eval x ∘ B) y)
    (hd:∀ i,Discard p (heavy p k α) (T i - B i)):False:= by
  apply (hsig.cost h hd).not_ge
  refine (light_side p k α).trans ?_
  have hrate:lam L * r L * k ≤ θ * k - j:= by
    rw [le_sub_iff_add_le,add_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg k))
    rw [add_mul]
    refine add_le_add (le_trans hj ?_) le_rfl
    rw [mul_div_left_comm,mul_comm (k:ℝ)]
    gcongr
  have:= lam_pos L
  exact le_of_eq_of_le (by unfold threshold; ring) (mul_le_mul_of_nonneg_right hrate (by positivity))
end OAT.CurvePeriods.Descent
end
end
end

-- CurvePeriods.Descent.Engine
section
section
noncomputable section
namespace OAT.CurvePeriods.Descent
open Pace MvPolynomial Tensor.Dual
open scoped OAT.MvPolynomialNorm
open Real (exp)
variable {L:ℕ} {p:Pace L} {P:Type}
public class Whole (R:Type) [CommRing R] where
  whole:Subring R
export Whole (whole)
public abbrev integers (R:Type) [CommRing R] [Whole R]:Subring R:= whole
public instance:Whole ℂ:= ⟨⊥⟩
public instance {R:Type} [CommRing R] [Whole R]:Whole (MvPolynomial P R) :=
  ⟨coeffsSubring _ whole⟩
public structure Tiny {R:Type} [SeminormedCommRing R] [Whole R]
    (x:R) (a:ℝ):Prop where
  norm:‖x‖ ≤ exp a
  int:x ∈ integers R
namespace Tiny
variable {R:Type} [SeminormedCommRing R] [Whole R]
  {x y:R} {a b c:ℝ} {Q:Type}
theorem mono (hx:Tiny x a) (h:a ≤ b):Tiny x b :=
  ⟨hx.norm.trans (Real.exp_le_exp.mpr h),hx.int⟩
theorem zero:Tiny (0:R) a :=
  ⟨by simpa using (Real.exp_pos a).le,zero_mem _⟩
theorem add (hx:Tiny x a) (hy:Tiny y b)
    (ha:a + 1 ≤ c) (hb:b + 1 ≤ c):Tiny (x + y) c:= by
  refine ⟨(norm_add_le ..).trans ?_,add_mem hx.int hy.int⟩
  have bound {d} (h:d + 1 ≤ c):exp d * 2 ≤ exp c:= by
    refine le_trans ?_ (Real.exp_le_exp.mpr h)
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1)
      (Real.exp_pos _).le
  linarith only [bound ha,bound hb,hx.norm,hy.norm]
theorem mul (hx:Tiny x a) (hy:Tiny y b):Tiny (x * y) (a + b):= by
  refine ⟨(norm_mul_le ..).trans ?_,mul_mem hx.int hy.int⟩
  rw [Real.exp_add]
  exact mul_le_mul hx.norm hy.norm (norm_nonneg _) (Real.exp_pos _).le
theorem mul_free (hx:Tiny x 0) (hy:Tiny y b):Tiny (x * y) b :=
  (hx.mul hy).mono (by simp)
theorem sum {I:Type} [Fintype I] {f:I→ R}
    (hi:(Fintype.card I:ℝ) ≤ exp a) (h:∀ i,Tiny (f i) b) :
    Tiny (∑ i,f i) (a + b):= by
  refine ⟨(norm_sum_le_of_le _ (fun i _ => (h i).norm)).trans ?_,
    sum_mem fun i _ => (h i).int⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
theorem var [NormOneClass R] (i:P):Tiny (X i:MvPolynomial P R) 0 :=
  ⟨by rw [norm_X,Real.exp_zero],X_mem_coeffsSubring _⟩
theorem const (hx:Tiny x a):Tiny (C x:MvPolynomial P R) a :=
  ⟨by rw [norm_C]; exact hx.norm,C_mem_coeffsSubring.mpr hx.int⟩
variable {f:MvPolynomial P R}
theorem relabel (hf:Tiny f a) (i:P→ Q):Tiny (rename i f) a:= by
  refine ⟨(norm_rename_le ..).trans hf.norm,?_⟩
  rw [show rename i = bind₁ (X (R:= R) ∘ i) by ext; simp]
  exact bind₁_mem_coeffsSubring (x:= X ∘ i) hf.int (fun _ => X_mem_coeffsSubring _)
theorem map_C (hf:Tiny f a) :
    Tiny (map C f:MvPolynomial P (MvPolynomial Q R)) a :=
  ⟨by rw [MvPolynomial.norm_map norm_C]; exact hf.norm,
    map_mem_coeffsSubring hf.int (fun _ => C_mem_coeffsSubring.mpr)⟩
theorem flat {f:MvPolynomial P (MvPolynomial Q R)} (hf:Tiny f a) :
    Tiny ((sumAlgEquiv R P Q).symm f) a :=
  ⟨by rw [norm_sumAlgEquiv_symm]; exact hf.norm,
    (sumAlgEquiv_symm_mem_coeffsSubring ..).mpr hf.int⟩
theorem roots {g:MvPolynomial P ℂ} (hg:Tiny g a)
    {q:P→ qbar} (hq:∀ i,IsOfFinOrder (q i)) :
    ∃ z:qbar,IsIntegral ℤ z ∧
      (∀ σ:qbar →+* ℂ,σ z = eval (σ ∘ q) g) ∧
      (∀ σ:qbar →+* ℂ,‖σ z‖ ≤ exp a):= by
  have hi:g ∈ coeffsSubring _ ⊥:= hg.int
  rw [coeffsSubring_bot] at hi
  obtain ⟨f,rfl⟩:= hi
  let z:= eval q (map (Int.castRingHom qbar) f)
  have hz (σ:qbar →+* ℂ) :
      σ z = eval (σ ∘ q) (map (Int.castRingHom ℂ) f):= by
    unfold z
    rw [map_eval,map_map,Subsingleton.elim (σ.comp _) (Int.castRingHom ℂ)]
  refine ⟨z,eval_mem (s:= integralClosure ℤ qbar) ?_ (fun _ => isIntegral_root (hq _)),
    hz,fun σ => ?_⟩
  · intro d _
    rw [coeff_map]
    exact intCast_mem _ _
  · rw [hz]
    exact (norm_eval_le (fun i => (σ.toMonoidHom.isOfFinOrder (hq i)).norm_eq_one.le) _).trans hg.norm
end Tiny
open Shape (Fits Price Full)
variable {O:Shape}
public def cap (p:Pace L):ℝ:= (L:ℝ)^20 * p.light
public def rate:ℝ:= 1 / 10^8
theorem rate_pos:0 < rate:= by unfold rate; positivity
public structure Trim (p:Pace L) (B:O.Idx→ Parametric L P):Prop where
  tiny (z):Tiny (B z) (cap p)
  cheap (q:P→ ℂ) (x:Vars L→ ℂ) :
    Price L (eval x ∘ (eval (C ∘ q) ∘ B)) (O.gather - 1)
public structure Probe (p:Pace L) (t:O.Idx→ ℂ) {k:ℕ}
    (f:(Fin k→ O.Idx)→ ℤ):Prop where
  small:Boost.SmallProbe p f
  ne:splitDot f 0 t t ≠ 0
  vanish {P:Type} {B:O.Idx→ Parametric L P} (h:Trim p B)
      (q:P→ ℂ) (x:Vars L→ ℂ) (y:O.Idx→ ℂ) :
    PairVanishes f rate (eval x ∘ (eval (C ∘ q) ∘ B)) y
private def atomSet (L:ℕ) (O:Shape) (b c:ℝ):Set (O.Idx→ ℂ) :=
  {v | ∃ t,Atom (Price L) b c t ∧ v = (algebraMap qbar ℂ) ∘ t}
theorem cap_nonneg (p:Pace L):0 ≤ cap p:= by
  have:= p.light_pos
  unfold cap
  positivity
private theorem atom_grid {c:ℝ} {g:O.Idx→ MvPolynomial P ℂ}
    (hg:∀ i,Tiny (g i) (cap p)) (h:∀ x,Price L (eval x ∘ g) c) (x:P→ ℂ) :
    eval x ∘ g ∈ zcl (atomSet L O (2 * cap p) c):= by
  refine mem_zcl_of_grid g _ (fun _ =>
    (infinite_roots qbar).image (algebraMap qbar ℂ).injective.injOn) ?_ x
  intro y hy
  choose q hq hqy using hy
  choose t hi he hb using fun i => (hg i).roots hq
  have e (σ:qbar →+* ℂ):σ ∘ t = eval (σ ∘ q) ∘ g :=
    funext fun i => he i σ
  refine ⟨t,⟨hi,fun σ i => (hb i σ).trans ?_,fun σ => ?_⟩,?_⟩
  · exact Shape.exp_le_two_rpow (by have:= cap_nonneg p; positivity) le_rfl
  · rw [e]
    exact h _
  · rw [e,show algebraMap qbar ℂ ∘ q = y from funext hqy]
private theorem flat_eval (q:P→ ℂ) (x:Vars L→ ℂ)
    (g:Parametric L P) :
    eval (Sum.elim q x) ((sumAlgEquiv ℂ P (Vars L)).symm g) =
      eval x (eval (C ∘ q) g):= by
  unfold eval
  rw [← eval₂Hom_sumAlgEquiv,AlgEquiv.apply_symm_apply]
  change eval₂Hom (eval x) q g = eval x (eval (C ∘ q) g)
  rw [map_eval,show eval x ∘ (C ∘ q) = q from funext fun _ => eval_C _,eval_map]
  rfl
set_option maxHeartbeats 500000 in
private theorem trim_zcl {B:O.Idx→ Parametric L P} (h:Trim p B)
    (q:P→ ℂ) (x:Vars L→ ℂ) :
    eval x ∘ (eval (C ∘ q) ∘ B) ∈ zcl (atomSet L O (2 * cap p) (O.gather - 1)):= by
  let g:= (sumAlgEquiv ℂ P (Vars L)).symm ∘ B
  have e (a:P→ ℂ) (b:Vars L→ ℂ) :
      eval (Sum.elim a b) ∘ g = eval b ∘ (eval (C ∘ a) ∘ B):= by
    funext i
    exact flat_eval a b (B i)
  have hc (y:P ⊕ Vars L→ ℂ):Price L (eval y ∘ g) (O.gather - 1):= by
    have hy:= e (y ∘ Sum.inl) (y ∘ Sum.inr)
    rw [Sum.elim_comp_inl_inr] at hy
    rw [hy]
    exact h.cheap (y ∘ Sum.inl) (y ∘ Sum.inr)
  rw [← e q x]
  exact atom_grid (p:= p) (O:= O) (g:= g) (fun i => (h.tiny i).flat) hc (Sum.elim q x)
private theorem all_zcl (p:Pace L) (y:O.Idx→ ℂ) :
    y ∈ zcl (atomSet L O (2 * cap p) (O.gather + 1)):= by
  rw [← show eval y ∘ X = y from funext fun _ => eval_X _]
  exact atom_grid (g:= X) (fun _ => (Tiny.var _).mono (cap_nonneg _)) (fun _ =>
    (Shape.price_gather _ _).mono (by simp)) _
theorem light_one (p:Pace L):1 ≤ p.light :=
  (show (1:ℝ) ≤ p.T by exact_mod_cast p.T_pos).trans p.T_le_light
private theorem ample (p:Pace L) (hL:2 ≤ (L:ℝ)) :
    10^6 * (2 * cap p) ≤ Boost.budget p:= by
  have:= p.light_pos
  rw [← mul_assoc,cap,Boost.budget,← mul_assoc,show 100 = 80 + 20 from rfl,pow_add]
  gcongr
  exact le_trans (by norm_num:(10:ℝ)^6 * 2 ≤ 2^80) (by gcongr)
theorem cap_le (p:Pace L) (hL:2 ≤ (L:ℝ)):cap p ≤ Boost.budget p:= by
  linarith only [ample p hL,cap_nonneg p]
private theorem two_le_exp {x:ℝ} (hx:0 ≤ x):(2:ℝ)^x ≤ exp x:= by
  nth_rw 2 [← one_mul x]
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp 1]) hx
open Filter
theorem probe [Multiplicity] (hL:2 ≤ (L:ℝ))
    {t:O.Idx→ ℂ} (ht:Full L t) (hs:Fits O (cap p)) :
    ∃ k f,Probe p t (k:= k) f:= by
  classical
  obtain ⟨y,rfl⟩:∃ y:O.Idx→ ℤ,t = (fun i => (y i:ℂ)):= by
    refine ⟨fun i => if t i = 0 then 0 else 1,funext fun i => ?_⟩
    rcases ht.target.zero_or_one i with e|e <;> simp [e]
  have:= cap_nonneg p
  have hb:100 ≤ 2 * cap p:= by
    unfold cap
    refine le_trans (by norm_num:(100:ℝ) ≤ 2 * (2^20 * 1)) ?_
    gcongr
    exact light_one p
  have big (x):= (Shape.price_gather L x).mono (by simp:O.gather ≤ O.gather + 1)
  have hc:(Nat.card O.Idx:ℝ) ≤ (2:ℝ)^(2 * cap p):= by
    rw [Nat.card_eq_fintype_card]
    exact le_trans hs (Shape.exp_le_two_rpow (by positivity) le_rfl)
  have ev:= Multiplicity.exists_sep ht.target (Shape.width_layout ..) hb hc
    zero_lt_one le_rfl le_rfl le_rfl big rate_pos.le (by norm_num [rate]) (by
      rw [show rate = (1/10000)^2 by norm_num [rate],Real.sqrt_sq (by positivity)]
      norm_num)
  obtain ⟨k,hk,f,hf,hn,hv⟩:= ((eventually_gt_atTop 0).and ev).exists
  refine ⟨k,f,⟨hk,hs.mono (cap_le p hL),fun i => (hf i).trans ?_⟩,?_,?_⟩
  · rw [mul_one,div_one]
    exact (two_le_exp (by positivity)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (ample p hL) (Nat.cast_nonneg _)))
  · change splitDot f 0 (Int.castRingHom ℂ ∘ y) (Int.castRingHom ℂ ∘ y) ≠ 0
    rw [← map_splitDot]
    exact Int.cast_ne_zero.mpr hn
  · intro P B h q x d
    apply PairVanishes.of_zcl_left (trim_zcl h q x)
    rintro _ ⟨a,ha,rfl⟩
    apply PairVanishes.of_zcl_right (all_zcl p d)
    rintro _ ⟨b,hb,rfl⟩
    exact (hv _ _ ha hb).map _
variable {n τ:Type} [Fintype n] [DecidableEq n]
public abbrev wind (e:n ↪ Lane L) (m:Matrix n n ℂ):Pol L →ₐ[ℂ] Pol L :=
  pump e (fun _ => m)
theorem unwind (e:n ↪ Lane L) {m:Matrix n n ℂ} (h:IsUnit m) (f:Pol L) :
    wind e m⁻¹ (wind e m f) = f:= by
  unfold wind
  rw [pump_pump,show (fun _:Samples L => m) * (fun _ => m⁻¹) = 1 by
    funext i; exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),pump_one]
private theorem unwind_family {I:Type} (e:n ↪ Lane L) {m:Matrix n n ℂ}
    (h:IsUnit m) (f:I→ Pol L) :
    wind e m⁻¹ ∘ (wind e m ∘ f) = f:= by
  funext i
  exact unwind e h (f i)
public structure Chart (n τ:Type) [Fintype n] [DecidableEq n] where
  views:(qbar →+* ℂ)→ τ→ Prop
  high:Matrix n n ℂ
  low:τ→ Matrix n n ℂ
  unit (t):IsUnit (low t)
public structure Maker (p:Pace L) (c:Chart n τ)
    (next:(O.Idx→ Pol L)→ Prop) (A:O.Idx→ Parametric L P):Prop where
  tiny (z):Tiny (A z) (cap p)
  deform (e:n ↪ Lane L) (q:P→ qbar) (hq:∀ a,IsOfFinOrder (q a)) :
    Boost.Deform c.views (fun t Z => next (wind e (c.low t)⁻¹ ∘ Z))
      (Boost.height p) (Boost.precision p)
      (wind e c.high ∘ (eval (fun a => C (q a:ℂ)) ∘ A))
  trim (t:Finset (Lane L)) (ht:t.card ≤ L^3) :
    ∃ B:O.Idx→ Parametric L P,Trim p B ∧
      ∀ (q:P→ ℂ) z,Discard p t (eval (C ∘ q) (A z) - eval (C ∘ q) (B z))
public def Makes (p:Pace L) (c:Chart n τ) (next:(O.Idx→ Pol L)→ Prop)
    (T:O.Idx→ Pol L):Prop :=
  ∀ G:O.Idx→ Pol L,
    ∃ (P:Type) (A E:O.Idx→ Parametric L P) (q:P→ Pol L),
      eval q ∘ A = T ∧ eval q ∘ E = G ∧ Maker p c next A ∧
      (∀ z,Tiny (E z) (cap p))
public structure Engine (p:Pace L) (c:Chart n τ)
    (pool:ℕ→ (O.Idx→ Pol L)→ Prop):Prop where
  fits:Fits O (cap p)
  launch:∃ t:O.Idx→ ℂ,Full L t ∧ t ∈ closure
    {y | ∃ T,pool 0 T ∧ (∀ z,Limited p (T z)) ∧ ∃ x,eval x ∘ T = y}
  step (s) (hs:s < depth L) (T) (hT:pool s T):Makes p c (pool (s+1)) T
public def Runs (p:Pace L) (c:Chart n τ):Prop :=
  ∃ (O:Shape) (pool:ℕ→ (O.Idx→ Pol L)→ Prop),Engine p c pool
open Arith NumberField
variable {K:Type} [Field K] [NumberField K] {i:RootI K}
  {cmp:Comparison K n} {S:Marks K}
public def chart (D:KeyData i cmp S) (h:ℕ) {l:ℕ} (hl:0 < l) :
    Chart n (InfinitePlace K × S) where
  views:= D.views
  high:= D.High h
  low:= D.Low l
  unit:= D.unit_Low hl
private theorem toSmall {A:O.Idx→ Parametric L P} (hL:2 ≤ (L:ℝ))
    (h:∀ z,Tiny (A z) (cap p)):Boost.SmallFamily p A :=
  ⟨fun z => ((h z).mono (cap_le p hL)).norm,fun z => (h z).int⟩
set_option maxHeartbeats 500000 in
theorem no_runs [Multiplicity] (D:KeyData i cmp S) (h:ℕ) {l:ℕ} (hl:0 < l) :
    ∀ᶠ L in atTop,∀ p:Pace L,
      Boost.Works D h l p→ ¬Runs p (chart D h hl):= by
  classical
  have:Nonempty n:= ⟨D.k⟩
  filter_upwards [eventually_ge_atTop 2,Walk.obstruction D.κ_pos D.mean,slack rate_pos] with
    L hL hobs hslack p hb
  have hL':2 ≤ (L:ℝ):= by exact_mod_cast hL
  rintro ⟨O,pool,he⟩
  obtain ⟨t,ht,ht'⟩:= he.launch
  obtain ⟨k,f,hf⟩:= probe hL' ht he.fits
  apply hobs p k hf.small.pos (fun s α =>
    ∃ j T G,Within L k s j ∧ pool s T ∧ Signal f j T G α)
  constructor
  · have ho:IsOpen {y:O.Idx→ ℂ | splitDot f 0 y y ≠ 0} :=
      isOpen_ne_fun (by simp only [splitDot_zero]; fun_prop) continuous_const
    obtain ⟨_,hne,T,hT,hlim,x,rfl⟩:= mem_closure_iff.mp ht' _ ho hf.ne
    obtain ⟨α,ha⟩:∃ α,Signal f 0 T T α:= by
      by_contra! hn
      apply hne
      rw [← map_splitDot,show splitDot f 0 T T = 0 from MvPolynomial.ext _ _ fun α =>
        (not_not.mp (hn α)).trans (coeff_zero_apply α).symm,map_zero]
    exact ⟨_,⟨_,_,_,Within.start,hT,ha⟩,ha.light hlim⟩
  · rintro s hs α ⟨j,T,G,hj,hT,ha⟩ hlight
    obtain ⟨P,A,E,q,rfl,rfl,hm,hE⟩:= he.step s hs _ hT G
    obtain ⟨β,hle,hβ⟩:= ha.detach
    refine ⟨_,hle,?_,?_⟩
    · by_contra! hcard
      obtain ⟨B,hB,hd⟩:= hm.trim _ hcard
      obtain ⟨q',hq⟩:= hβ.specialize
      exact hq.no_trim hslack hs.le hj (hf.vanish hB q') (hd q')
    · intro e he
      obtain ⟨u,X,E',j',γ,hpool,hγ,hj',hg,hbias⟩ :=
        hb.boost e hf.small (toSmall hL' hm.tiny) (toSmall hL' hE) _ (hm.deform e)
          he (hlight.mono hle) hβ
      refine ⟨_,_,⟨_,X,_,hj.succ hj',?_,hγ⟩,hg,hbias⟩
      exact (congrArg (pool (s+1)) (unwind_family e (D.unit_Low hl u) X)).mp hpool
private theorem pace_freq {D:KeyData i cmp S} (h:D.Unbounded) (L:ℕ) :
    ∃ᶠ p in fast L,∀ j,∃ X,D.Sample (p.w j) X:= by
  rw [fast,frequently_comap,frequently_atTop]
  intro b
  let T:= b+1
  have ht:0 < T:= Nat.succ_pos _
  have ht':T ≤ T^10:= Nat.le_self_pow (by decide) _
  obtain ⟨w,X,hX,hw,hsep⟩:= h.spaced (m L) (T^10)
  refine ⟨T,Nat.le_succ _,{
    T:= T
    w:= w
    D j:= (∏ k ∈ Finset.univ.erase j,w k) * (T.factorial * T^10)
    N:= (∏ k,w k) * (T.factorial * T^10)
    T_pos:= ht
    N_eq:= ?_
    w_lb j:= by exact_mod_cast hw j
    D_lb:= ?_
    sep:= ?_
    div:= ?_
  },rfl,fun j => ⟨_,hX j⟩⟩
  · intro j
    rw [← mul_assoc,Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  · intro j
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_left _
      (mul_pos (Finset.prod_pos fun k _ => (hX k).pos) T.factorial_pos)
  · intro j k hjk
    refine le_trans (Nat.mul_le_mul_right _ ht') ?_
    exact_mod_cast hsep _ _ hjk
  · intro d hd hdt j
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hd) hdt) _) _
theorem obstruction [Multiplicity] [Boost.Results] (D:KeyData i cmp S)
    {h l:ℕ} (hh:0 < h) (hl:0 < l)
    (heng:∀ᶠ L in atTop,∀ᶠ p in fast L,Runs p (chart D h hl)) :
    ¬D.Unbounded:= by
  intro hu
  obtain ⟨L,hn,hb,he⟩ :=
    ((no_runs D h hl).and ((Boost.Results.works D hh hl).and heng)).exists
  obtain ⟨p,hp,hb,he⟩:= ((pace_freq hu L).and_eventually (hb.and he)).exists
  exact hn p (hb hp) he
end OAT.CurvePeriods.Descent
end
end
end

-- CurvePeriods.Descent.Harness
section
section
noncomputable section
namespace OAT.CurvePeriods.Descent
open Pace MvPolynomial
open Shape hiding C
open scoped OAT.MvPolynomialNorm
open Real (exp)
variable {L:ℕ} {p:Pace L}
variable {O I J:Shape} {P:Type}
public structure Pot (L:ℕ) (r:O.Idx→ MvPolynomial P ℂ) (h c:ℝ):Prop where
  tiny (z):Tiny (r z) h
  price (q):Price L (eval q ∘ r) c
public def Cash (T:O.Idx→ Pol L) (h c:ℝ):Prop :=
  ∃ (P:Type) (r:O.Idx→ MvPolynomial P ℂ),Pot L r h c ∧
    ∃ q,eval₂Hom C q ∘ r = T
variable {h h' c c':ℝ}
theorem Pot.relabel {Q:Type} {r:O.Idx→ MvPolynomial P ℂ}
    (hr:Pot L r h c) (e:P→ Q):Pot L (rename e ∘ r) h c where
  tiny z:= (hr.tiny z).relabel e
  price q:= (hr.price (q ∘ e)).congr fun _ => (eval_rename ..).symm
private theorem tiny_kernel (e:I.Param O→ P) (i z) :
    Tiny (Local.kernel (X (R:= ℂ) ∘ e) i z) 0 :=
  (((Tiny.var _).mul_free (Tiny.var _)).mul_free (Tiny.var _)).mul_free (Tiny.var _)
theorem tiny_passive {F:I.Idx→ ℂ} (hf:Passive L F h c) (i) :
    Tiny (F i) h :=
  ⟨hf.norm i,hf.integer i⟩
namespace Cash
variable {T U:O.Idx→ Pol L}
theorem zero:Cash (0:O.Idx→ Pol L) h c :=
  ⟨Empty,0,⟨fun _ => .zero,fun _ => (Price.zero L O c).congr fun _ => (map_zero _).symm⟩,
    Empty.elim,funext fun _ => map_zero _⟩
theorem add (ht:Cash T h c) (hu:Cash U h' c')
    {d b:ℝ} (hh:h + 1 ≤ d) (hh':h' + 1 ≤ d)
    (hc:max c c' + 100 ≤ b):Cash (T + U) d b:= by
  obtain ⟨P,r,hr,q,rfl⟩:= ht
  obtain ⟨P',r',hr',q',rfl⟩:= hu
  have a:= hr.relabel (Q:= P ⊕ P') Sum.inl
  have b':= hr'.relabel (Q:= P ⊕ P') Sum.inr
  refine ⟨P ⊕ P',_,⟨fun z => (a.tiny z).add (b'.tiny z) hh hh',fun x => ?_⟩,Sum.elim q q',?_⟩
  · exact (((a.price x).add (b'.price x)).mono hc).congr fun _ => (map_add ..).symm
  · funext
    simp only [Function.comp_apply,map_add,Pi.add_apply,eval₂Hom_rename]
    rfl
theorem of_passive {F:I.Idx→ ℂ} (hf:Passive L F h c) (ht:Res (C ∘ F) T) :
    Cash T (h + h) c:= by
  obtain ⟨q,rfl⟩:= ht
  refine ⟨I.Param O,act X (C ∘ F),⟨fun z => ?_,fun x => ?_⟩,q,?_⟩
  · exact Tiny.sum hf.card fun i =>
      ((tiny_passive hf i).const.mul (tiny_kernel id i z)).mono (by simp)
  · apply hf.price.res
    refine ⟨x,funext fun _ => (map_act ..).trans ?_⟩
    simp [Function.comp_def]
  · funext z
    refine (map_act ..).trans ?_
    simp [Function.comp_def]
end Cash
variable {n τ:Type} [Fintype n] [DecidableEq n]
public structure Harness (p:Pace L) (ch:Chart n τ) (next:(O.Idx→ Pol L)→ Prop)
    (X:I.Idx→ Pol L) (F:J.Idx→ ℂ) (h c f d:ℝ):Prop where
  hpos:0 ≤ h
  room:4 * h + 1 ≤ cap p
  cost:max c (d + f) + 100 ≤ O.gather - 1
  buffer:cap p ≤ Boost.height p
  passive:Passive L F h f
  size:Fits I h
  tiny (i):Tiny (X i) h
  cut (t:Finset (Lane L)) (ht:t.card ≤ L^3) :
    ∃ Y:I.Idx→ Pol L,(∀ i,Tiny (Y i) h) ∧
      (∀ i,Discard p t (X i - Y i)) ∧ (∀ x,Price L (eval x ∘ Y) d)
  rule (e:n ↪ Lane L) :
    ∃ model:τ→ (I.Idx→ Pol L)→ Prop,
      Boost.Deform ch.views model (Boost.height p - cap p) (Boost.precision p + cap p)
        (wind e ch.high ∘ X) ∧
      ∀ t Z,model t Z →
        ∀ T,Cash T h c→ ∀ U,
          Res (tmul (wind e (ch.low t)⁻¹ ∘ Z) (C ∘ F)) U→ next (T + U)
namespace Harness
variable {ch:Chart n τ} {next:(O.Idx→ Pol L)→ Prop}
    {X:I.Idx→ Pol L} {F:J.Idx→ ℂ} {f d:ℝ}
section
variable (F) (g:(I.prod J).Param O→ P) (r:O.Idx→ MvPolynomial P ℂ)
private def weight (z:O.Idx) (i:I.Idx):MvPolynomial P ℂ :=
  ∑ j,Local.kernel (MvPolynomial.X ∘ g) (pair i j) z * C (F j)
private def dress (Y:I.Idx→ Pol L) (z:O.Idx):Parametric L P :=
  map C (r z) + ∑ i,map C (weight F g z i) * C (Y i)
private def useAt {S:Type} [CommRing S]
    (base:ℂ →+* S) (q:P→ S) (Y:I.Idx→ S) (z:O.Idx):S :=
  eval₂Hom base q (r z) + ∑ i,eval₂Hom base q (weight F g z i) * Y i
private theorem use_eq {S:Type} [CommRing S]
    (base:ℂ →+* S) (q:P→ S) (Y:I.Idx→ S) :
    useAt F g r base q Y = (eval₂Hom base q ∘ r) + act (q ∘ g) (tmul Y (base ∘ F)):= by
  funext z
  rw [useAt,Pi.add_apply,Function.comp_apply,act,sum_pair]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_kernel,eval₂Hom_C,tmul_pair,Function.comp_apply,
    show eval₂Hom base q ∘ (MvPolynomial.X ∘ g) = q ∘ g from
      funext fun _ => eval₂Hom_X' ..]
  ac_rfl
private theorem eval_dress (Y:I.Idx→ Pol L) (q) :
    eval q ∘ dress F g r Y = useAt F g r C q Y:= by
  funext
  simp only [Function.comp_apply,dress,map_add,map_sum,map_mul,eval_map,eval_C]
  rfl
private theorem use_const {S:Type} [CommRing S]
    (base:ℂ →+* S) (q:P→ ℂ) (Y:I.Idx→ S) :
    useAt F g r base (base ∘ q) Y = fun z =>
      base (eval q (r z)) + ∑ i,base (eval q (weight F g z i)) * Y i:= by
  funext
  simp only [map_eval,eval_map]
  rfl
omit [DecidableEq n] in
private theorem wind_use (e:n ↪ Lane L) (m:Matrix n n ℂ) (q:P→ ℂ)
    (Y:I.Idx→ Pol L) :
    wind e m ∘ useAt F g r C (C ∘ q) Y = useAt F g r C (C ∘ q) (wind e m ∘ Y):= by
  rw [use_const,use_const]
  funext
  simp only [wind,Function.comp_apply,map_add,map_sum,map_mul,pump_C]
private theorem eval_use (x:Vars L→ ℂ) (q:P→ ℂ)
    (Y:I.Idx→ Pol L) :
    eval x ∘ useAt F g r C (C ∘ q) Y = useAt F g r (RingHom.id ℂ) q (eval x ∘ Y):= by
  rw [use_const]
  funext
  simp only [Function.comp_apply,map_add,map_sum,map_mul,eval_C]
  rfl
end
variable (g:(I.prod J).Param O→ P) (r:O.Idx→ MvPolynomial P ℂ)
    (hs:Harness p ch next X F h c f d) (hr:Pot L r h c)
include hs
private theorem tiny_weight (z i):Tiny (weight F g z i) (h+h) :=
  Tiny.sum hs.passive.card fun j =>
    (tiny_kernel ..).mul_free (tiny_passive hs.passive j).const
include hr
private theorem tiny_dress {Y:I.Idx→ Pol L} (ht:∀ i,Tiny (Y i) h) (z) :
    Tiny (dress F g r Y z) (cap p):= by
  refine (hr.tiny z).map_C.add (Tiny.sum hs.size fun i =>
    (tiny_weight g hs z i).map_C.mul (ht i).const) ?_ ?_
  all_goals linarith only [hs.room,hs.hpos]
private theorem cheap_dress {Y:I.Idx→ Pol L} (hp:∀ x,Price L (eval x ∘ Y) d)
    (q:P→ ℂ) (x:Vars L→ ℂ) :
    Price L (eval x ∘ (eval (C ∘ q) ∘ dress F g r Y)) (O.gather - 1):= by
  rw [eval_dress,eval_use,use_eq]
  exact ((hr.price q).add (((hp x).prod hs.passive.price).res ⟨_,rfl⟩)).mono hs.cost
private theorem deform (e:n ↪ Lane L) (q:P→ qbar) (hq:∀ a,IsOfFinOrder (q a)) :
    Boost.Deform ch.views (fun t Z => next (wind e (ch.low t)⁻¹ ∘ Z))
      (Boost.height p) (Boost.precision p)
      (wind e ch.high ∘
        (eval (C ∘ (algebraMap qbar ℂ ∘ q)) ∘ dress F g r X)):= by
  rw [eval_dress,wind_use]
  obtain ⟨model,bridge,post⟩:= hs.rule e
  choose a hai hae hab using fun z i => (tiny_weight g hs z i).roots hq
  choose b hbi hbe hbb using fun z => (hr.tiny z).roots hq
  have eu (σ:qbar →+* ℂ) (Y:I.Idx→ Pol L) :
      useAt F g r C (C ∘ (σ ∘ q)) Y =
        fun z => C (σ (b z)) + ∑ i,C (σ (a z i)) * Y i:= by
    rw [use_const]
    simp only [hae,hbe]
  rw [eu]
  rw [← sub_add_cancel (Boost.height p) (cap p),← add_sub_cancel_right (Boost.precision p) (cap p)]
  refine bridge.affine a b (sub_nonneg.mpr hs.buffer) (cap_nonneg p) hai hbi ?_ ?_
  · intro σ z
    refine le_trans ?_ (Real.exp_le_exp.mpr hs.room)
    rw [Real.exp_add]
    have he:2 ≤ exp 1:= by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    rw [mul_two]
    refine add_le_add ((hbb z σ).trans (Real.exp_le_exp.mpr ?_))
      ((Finset.sum_le_sum fun i _ => hab z i σ).trans ?_)
    · linarith only [hs.hpos]
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hs.size (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [hs.hpos]
  · intro σ t _ Z hZ
    rw [← eu,wind_use,use_eq]
    exact post t Z hZ _ ⟨_,r,hr,_,rfl⟩ _ ⟨_,rfl⟩
private theorem maker:Maker p ch next (dress F g r X) where
  tiny:= tiny_dress g r hs hr hs.tiny
  deform:= deform g r hs hr
  trim t ht:= by
    obtain ⟨Y,hY,hd,hp⟩:= hs.cut t ht
    refine ⟨_,⟨tiny_dress g r hs hr hY,cheap_dress g r hs hr hp⟩,fun q z => ?_⟩
    change Discard p t ((eval (C ∘ q) ∘ dress F g r X) z - (eval (C ∘ q) ∘ dress F g r Y) z)
    rw [eval_dress,eval_dress,useAt,useAt,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    refine High.sum fun i _ => ?_
    rw [← mul_sub]
    exact (hd i).any_mul _
omit hr
theorem makes {T U:O.Idx→ Pol L} (ht:Cash T h c) (hu:Res (tmul X (C ∘ F)) U) :
    Makes p ch next (T + U):= by
  obtain ⟨P,r,hr,q,rfl⟩:= ht
  obtain ⟨m,rfl⟩:= hu
  intro G
  refine ⟨P ⊕ (I.prod J).Param O ⊕ O.Idx,_,
    fun z => MvPolynomial.X (.inr (.inr z)),Sum.elim q (Sum.elim m G),?_,?_,
    maker (Sum.inr ∘ Sum.inl) _ hs (hr.relabel Sum.inl),
    fun _ => (Tiny.var _).mono (cap_nonneg _)⟩
  · rw [eval_dress,use_eq]
    congr 1
    funext
    simp only [Function.comp_apply,eval₂Hom_rename]
    rfl
  · funext; simp
end Harness
end OAT.CurvePeriods.Descent
end
end
end

-- CurvePeriods.Descent.Main
section
noncomputable section
namespace OAT.CurvePeriods.Descent
open Pace MvPolynomial
open Shape hiding C
open scoped OAT.MvPolynomialNorm
open Real (exp)
variable {L:ℕ} {p:Pace L}
open Filter Seed Bridge
public def fee (L:ℕ):ℝ:= (L:ℝ)^10
public def goal (L:ℕ) (O:Shape) (s:ℕ):ℝ :=
  O.gather + 0.61 * R L + s * fee L
public def store (p:Pace L):ℝ:= p.light + 2 * (depth L * p.light)
public def room (p:Pace L) (s:ℕ):ℝ:= 2 * store p + s
public structure Ready (p:Pace L):Prop where
  currency:1000 ≤ (R L:ℝ)
  feePays:100 ≤ fee L
  depthFee:depth L * fee L ≤ 0.01 * R L
  space (s) (hs:s ≤ depth L):4 * room p s + 1 ≤ cap p
  height:lam L ^ 4 * p.N ≤ Boost.height p - cap p
  precision:Boost.precision p + cap p ≤ (m L:ℝ)^20 * p.N
theorem ready:∀ᶠ L in atTop,∀ᶠ p in fast L,Ready p:= by
  filter_upwards [eventually_ge_atTop 10,tendsto_lam.eventually (gt_mem_nhds zero_lt_one),
    tendsto_m.eventually (eventually_ge_atTop 2)] with L hL hlam hm
  have hc₁:0 < lam L ^ 3 - lam L ^ 4 :=
    sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (lam_pos L) hlam (by decide))
  have hc₂:0 < (m L:ℝ)^20 - (m L:ℝ)^10 :=
    sub_pos.mpr (pow_lt_pow_right₀ (by exact_mod_cast hm) (by decide))
  have hc {t:ℝ} (ht:0 < t):∀ᶠ p in fast L,cap p ≤ t * (p.N:ℝ):= by
    filter_upwards [((light_little L).const_mul_left ((L:ℝ)^20)).bound ht] with p hp
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hp
    exact le_trans (le_abs_self _) hp
  filter_upwards [hc hc₁,hc hc₂] with p hb₁ hb₂
  have hL':10 ≤ (L:ℝ):= by exact_mod_cast hL
  have hd:1 ≤ (depth L:ℝ):= by
    rw [depth,Nat.cast_pow]
    exact one_le_pow₀ (by linarith only [hL'])
  have hf:100 ≤ fee L:= by
    refine le_trans (by norm_num:(100:ℝ) ≤ 10^10) ?_
    unfold fee
    gcongr
  have hdf:depth L * fee L ≤ 0.01 * R L:= by
    rw [Pace.R,depth,fee,Nat.cast_pow,Nat.cast_pow]
    have h2:(10:ℝ)^2 ≤ (L:ℝ)^2:= by gcongr
    linear_combination 0.01 * (L:ℝ)^18 * h2
  have hr:10000 * (depth L:ℝ) ≤ R L:= by
    linear_combination 100 * hdf + 100 * (depth L:ℝ) * hf
  refine ⟨by linarith only [hd,hr],hf,hdf,?_,?_,?_⟩
  · intro s hs
    have hl:= light_one p
    rw [Pace.R,Nat.cast_pow] at hr
    unfold room store
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr p.light_pos.le)
    have ha:= le_mul_of_one_le_left p.light_pos.le hd
    have hb:= le_mul_of_one_le_right (Nat.cast_nonneg (depth L)) hl
    linarith only [ha,hb,hl,Nat.cast_le (α:= ℝ) |>.mpr hs]
  · unfold Boost.height
    linarith only [hb₁]
  · unfold Boost.precision
    linarith only [hb₂]
theorem store_lower (p:Pace L):p.light ≤ store p:= by
  have:= p.light_pos
  exact le_add_of_nonneg_right (by positivity)
theorem room_lower (p:Pace L) (s):store p + store p ≤ room p s:= by
  rw [room,two_mul]
  exact le_add_of_nonneg_right (by positivity)
theorem goal_succ (O:Shape) (s:ℕ):goal L O (s+1) = goal L O s + fee L:= by
  simp [goal,add_mul,add_assoc]
variable {n τ:Type} [Fintype n] [DecidableEq n] {Y:Type} [Fintype Y]
  {ch:Chart n τ} {s:ℕ} {I J O:Shape}
section
variable (p) (ch) (Y)
public def Good (s:ℕ) (b:Bundle):Prop :=
  b.Small p ∧ ∀ e:n ↪ Lane L,BridgeStep p s Y b e ch.views ch.high ch.low
public inductive Funded:ℕ→ {I:Shape}→ (I.Idx→ ℂ)→ ℝ→ ℝ→ Prop
  | done {I:Shape} {T:I.Idx→ ℂ} {h c} (ht:Passive L T h c) :
      Funded (depth L) T h c
  | cons {s:ℕ} {I J:Shape} {T:I.Idx→ ℂ} {F:J.Idx→ ℂ}
      {h c h' c':ℝ} {b:Bundle}
      (ht:Passive L T h c)
      (hb:Good p Y ch s b)
      (hr:Res (tmul (b.tensor p Y) F) T)
      (hh:p.light + h' ≤ h)
      (hc:(b.shape p Y).gather + c' ≤ c)
      (tail:Funded (s+1) F h' c') :
      Funded s T h c
end
namespace Funded
variable {T:I.Idx→ ℂ} {h c:ℝ}
theorem passive (hf:Funded p Y ch s T h c):Passive L T h c:= by
  cases hf <;> assumption
theorem prod (hf:Funded p Y ch s T h c) {U:J.Idx→ ℂ} {h' c':ℝ}
    (hu:Passive L U h' c') :
    Funded p Y ch s (tmul T U) (h + h') (c + c'):= by
  induction hf with
  | done ht => exact done (ht.prod hu)
  | cons ht hb hr hh hc _ ih =>
    exact cons (ht.prod hu) hb ((res_assoc' _ _ _).trans (hr.prod (res_refl _)))
      (by rw [← add_assoc]; exact add_le_add hh le_rfl)
      (by rw [← add_assoc]; exact add_le_add hc le_rfl) ih
theorem preload (w:Works p Y) (hg:∀ s < depth L,∃ b,Good p Y ch s b)
    (hs:s ≤ depth L) :
    ∃ (I:Shape) (T:I.Idx→ ℂ),
      Funded p Y ch s T (((depth L:ℝ) - s) * p.light) I.gather ∧
      Starts L T (((depth L:ℝ) - s) * p.light) (((depth L:ℝ) - s) * fee L):= by
  induction hs using Nat.decreasingInduction with
  | self =>
    simp only [sub_self,zero_mul]
    exact ⟨unitFmt,one,by rw [gather_unit]; exact done (Passive.unit L),Starts.unit L⟩
  | of_succ s hs ih =>
    obtain ⟨I,F,hf,hi⟩:= ih
    obtain ⟨b,hb⟩:= hg s hs
    have pass:= (w.bundle b hb.1).prod hf.passive
    have start:Starts L (b.tensor p Y) p.light (fee L):= w.bundleStart b hb.1
    have step (a:ℝ) :
        ((depth L:ℝ) - s) * a = a + ((depth L:ℝ) - (s+1:ℕ)) * a:= by
      push_cast
      ring
    refine ⟨_,tmul (b.tensor p Y) F,?_,?_⟩
    · rw [gather_prod start.nonempty hi.nonempty,step]
      exact cons pass hb (res_refl _) le_rfl le_rfl hf
    · rw [step p.light,step (fee L)]
      exact start.prod hi
end Funded
public def Pool (p:Pace L) (Y:Type) [Fintype Y] (ch:Chart n τ)
    (s:ℕ) (T:O.Idx→ Pol L):Prop :=
  ∃ (I:Shape) (t:I.Idx→ ℂ) (h c:ℝ),
    Funded p Y ch s t h c ∧ h ≤ store p ∧
    (scalarShape p 0).gather + c ≤ goal L O s ∧
    ∃ R₀ reg,
      Cash R₀ (room p s) (goal L O s - R L) ∧
      Res (tmul (scalar p s) (C ∘ t)) reg ∧ T = R₀ + reg
namespace Pool
public def first (p:Pace L) (Y:Type) [Fintype Y] (ch:Chart n τ)
    (O:Shape):Set (O.Idx→ ℂ) :=
  {y | ∃ T,Pool p Y ch 0 T ∧ (∀ z,Limited p (T z)) ∧ ∃ x,eval x ∘ T = y}
variable (r:Ready p) (w:Works p Y)
include w in
theorem first_mem {t:I.Idx→ ℂ} {h c:ℝ} (hf:Funded p Y ch 0 t h c)
    (hh:h ≤ store p) (hc:(scalarShape p 0).gather + c ≤ goal L O 0)
    {x} {v:O.Idx→ ℂ} (hv:Res (tmul (eval x ∘ scalar p 0) t) v) :
    v ∈ first p Y ch O:= by
  obtain ⟨q,rfl⟩:= hv
  let T:= act (C ∘ q) (tmul (scalar p 0) (C ∘ t))
  have lim i:Limited p (scalar p 0 i):= fun d hd =>
    neg_le_neg ((w.controlled 0 (Nat.zero_le _)).mass i d hd)
  refine ⟨T,⟨_,t,_,_,hf,hh,hc,0,T,Cash.zero,⟨_,rfl⟩,(zero_add _).symm⟩,
    fun z => ?_,x,funext fun z => ?_⟩
  · refine High.sum fun i _ => ?_
    rw [← map_kernel]
    exact ((lim _).mul_C _).mul_C _
  · refine (map_act ..).trans ?_
    rw [map_tmul]
    simp [Function.comp_def]
include r w in
theorem launch (hg:∀ s < depth L,∃ b,Good p Y ch s b) :
    ∃ (O:Shape),Fits O (cap p) ∧
      ∃ v:O.Idx→ ℂ,Full L v ∧ v ∈ closure (first p Y ch O):= by
  obtain ⟨I,t,hf,hi⟩:= Funded.preload w hg (Nat.zero_le _)
  rw [Nat.cast_zero,sub_zero] at hf hi
  obtain ⟨x,hx⟩:= w.scalarStart
  obtain ⟨K,cat,c,hcat,O,v,hfit,hfull,hcost,hdeg⟩:= hx.prod hi
  refine ⟨O,Fits.mono hfit ?_,v,hfull,?_⟩
  · have hb:= r.space 0 (Nat.zero_le _)
    simp only [room,store,Nat.cast_zero] at hb
    linarith only [hb,p.light_pos,mul_nonneg (Nat.cast_nonneg (depth L)) p.light_pos.le]
  · refine closure_mono ?_ hdeg
    intro y hy
    refine first_mem w (hf.prod hcat) ?_ ?_ (x:= x) ((res_assoc' _ _ _).trans hy)
    · exact le_of_eq (by unfold store; ring)
    · rw [gather_prod hx.nonempty hi.nonempty] at hcost
      rw [goal,Nat.cast_zero,zero_mul]
      linarith only [hcost,r.depthFee]
section
variable {F:J.Idx→ ℂ} {h c:ℝ} {b:Bundle}
    (hf:Funded p Y ch (s+1) F h c)
    (hh:p.light + h ≤ store p)
    (hc:(scalarShape p 0).gather + ((b.shape p Y).gather + c) ≤ goal L O s)
include r hf hh hc
set_option maxHeartbeats 500000 in
theorem post {e:n ↪ Lane L} {v Z}
    (hm:LowModel p s Y b e (ch.low v) Z)
    {T U:O.Idx→ Pol L}
    (ht:Cash T (room p s) (goal L O s - R L))
    (hu:Res (tmul (wind e (ch.low v)⁻¹ ∘ Z) (C ∘ F)) U) :
    Pool p Y ch (s+1) (T + U):= by
  obtain ⟨reg,thin,rfl,⟨_,f,pf,reg_res⟩,⟨_,g,pg,thin_res⟩⟩:= hm
  obtain ⟨q,rfl⟩:= hu
  let W:= (wind e (ch.low v)⁻¹).toRingHom
  let send z:= act q (tmul (W ∘ z) (C ∘ F))
  change Pool _ _ _ _ (T + send (reg + thin))
  rw [show send (reg + thin) = send thin + send reg by
    rw [add_comm (send _)]
    funext
    simp only [send,act,tmul,Function.comp_apply,Pi.add_apply,map_add,add_mul,
      Finset.sum_add_distrib],← add_assoc]
  have WC {A:Type} (u:A→ ℂ):W ∘ (C ∘ u) = C ∘ u :=
    funext fun _ => pump_C ..
  have hsend z:Res (tmul (W ∘ z) (C ∘ F)) (send z):= ⟨q,rfl⟩
  have rt:Res (C ∘ tmul g F) (send thin):= by
    have ht:= thin_res.map W
    rw [WC] at ht
    rw [map_tmul]
    exact (ht.prod (res_refl _)).trans (hsend _)
  have cash:= Cash.of_passive (pg.prod hf.passive) rt
  refine ⟨_,_,_,_,hf.prod pf,by rwa [add_comm],?_,_,_,ht.add cash ?_ ?_ ?_,?_,rfl⟩
  · rw [goal_succ,fee,regularCost]
    linarith only [hc]
  · simp [room,add_assoc]
  · unfold room
    push_cast
    linarith only [hh,Nat.cast_nonneg (α:= ℝ) s]
  · rw [goal_succ,← le_sub_iff_add_le,thinCost,scalarShape_gather]
    exact max_le (by linarith only [r.feePays]) (by linarith only [r.feePays,hc])
  · have hr:= reg_res.map W
    rw [map_tmul,WC,show W ∘ (pump e (fun _ => ch.low v) ∘ scalar p (s+1)) =
      scalar p (s+1) from unwind_family e (ch.unit v) (scalar p (s+1))] at hr
    rw [map_tmul]
    exact (((res_refl _).prod (res_comm _ _)).trans (res_assoc' _ _ _)).trans
      ((hr.prod (res_refl _)).trans (hsend _))
include w in
theorem harness (hs:s < depth L) (b_ok:Good p Y ch s b) :
    Harness p ch (Pool (O:= O) p Y ch (s+1)) (stock p s Y b) F (room p s)
      (goal L O s - R L) c
      ((scalarShape p s).gather - 0.85 * R L + (b.shape p Y).gather):= by
  have pb:= w.bundle b b_ok.1
  have hl:= store_lower p
  have hs':= room_lower p s
  have:= p.light_pos
  have hroom:p.light + p.light ≤ room p s:= (add_le_add hl hl).trans hs'
  have tiny {t:(scalarShape p s).Idx→ Pol L} (ht:Controlled p t) z :
      Tiny (tmul t (C ∘ b.tensor p Y) z) (room p s):= by
    have hb i:Tiny (t i) p.light :=
      ⟨ht.norm i,show t i ∈ coeffsSubring _ ⊥ by rw [coeffsSubring_bot]; exact ht.integer i⟩
    exact ((hb _).mul (tiny_passive pb _).const).mono hroom
  refine {
    hpos:= (by positivity:0 ≤ p.light + p.light).trans hroom
    room:= r.space _ hs.le
    cost:= ?_
    buffer:= sub_nonneg.mp ((show 0 ≤ lam L ^ 4 * p.N by positivity).trans r.height)
    passive:= hf.passive.mono (by linarith only [p.light_pos,hl,hs',hh]) le_rfl
    size:= ((Fits.prod (w.card s hs.le)) pb.fits).mono hroom
    tiny:= tiny (w.controlled s hs.le)
    cut:= ?_
    rule:= ?_
  }
  · have hc':s * fee L ≤ 0.01 * R L :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.le)
        (by unfold fee; positivity)).trans r.depthFee
    rw [scalarShape_gather,← le_sub_iff_add_le]
    unfold goal at hc ⊢
    apply max_le <;> linarith only [hc',hc,r.currency]
  · intro t ht
    obtain ⟨trim,htrim,hd,hp⟩:= w.finish _ hs.le t ht
    refine ⟨_,tiny htrim,fun i => ?_,fun x => ?_⟩
    · rw [stock,tmul,tmul,← sub_mul]
      apply High.mul_C
      exact hd _
    · rw [map_tmul,show eval x ∘ (C ∘ b.tensor p Y) = b.tensor p Y from funext fun _ => eval_C _]
      exact (hp x).prod pb.price
  · intro e
    exact ⟨_,Boost.Deform.weaken (b_ok.2 e) r.height r.precision,
      fun _ _ hm _ ht _ hu => post r hf hh hc hm ht hu⟩
end
include r w in
theorem runs (hg:∀ s < depth L,∃ b,Good p Y ch s b) :
    Runs p ch:= by
  obtain ⟨O,hfit,hlaunch⟩:= launch r w hg
  refine ⟨O,Pool p Y ch,hfit,hlaunch,?_⟩
  rintro s hs _ ⟨_,t,h,c,hf,hh,hc,T,U,ht,hu,rfl⟩
  cases hf with
  | done => exact (lt_irrefl _ hs).elim
  | cons _ b_ok hr hh' hc' hf =>
    apply (harness r w hf (hh'.trans hh) ((add_le_add le_rfl hc').trans hc) hs b_ok).makes ht
    have hpre:= hr.map (C (σ:= Vars L))
    rw [map_tmul] at hpre
    exact (res_assoc _ _ _).trans (((res_refl _).prod hpre).trans hu)
end Pool
theorem runs [Seed.Results]
    (hb:AdmitsBridge Y ch.views ch.high ch.low) :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,Runs p ch:= by
  filter_upwards [hb,ready,Seed.Results.works Y] with L hb hr hw
  filter_upwards [hb,hr,hw] with p hb hr hw
  exact Pool.runs hr hw hb
end OAT.CurvePeriods.Descent
namespace OAT.CurvePeriods.Bridge
open Descent
theorem KeyFromBridge.assemblyStep [Tensor.Dual.Multiplicity]
    [Boost.Results] [Seed.Results]:KeyFromBridge:= by
  intro K _ _ n _ _ i cmp S D H L hH hL Y _ hb
  exact obstruction D hH hL (runs hb)
end OAT.CurvePeriods.Bridge
end
end

-- CurvePeriods.Loop.Parameters
section
section
noncomputable section
namespace OAT.CurvePeriods.Loop
open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAT.MvPolynomialNorm
variable {L:ℕ}
public def rate (L:ℕ):ℕ:= 2 ^ (1000 * R L)
public def cap (L c:ℕ):ℕ:= rate L ^ c
public def fee (p:Pace L):ℝ:= lam L ^ 8 * p.N
public def retain (p:Pace L) (i:Samples L):ℕ:= ⌈lam L ^ 10 * p.w i⌉₊
public def probe (p:Pace L):ℕ:= ⌈p.light⌉₊
theorem probe_pos (p:Pace L):1 ≤ probe p:= Nat.ceil_pos.mpr p.light_pos
theorem retain_pos (p:Pace L) (i):0 < retain p i :=
  Nat.ceil_pos.mpr (mul_pos (pow_pos (lam_pos L) _) (by exact_mod_cast p.w_pos i))
theorem cap_eq (L c:ℕ):cap L c = 2 ^ (1000 * c * R L):= by
  rw [cap,rate,← pow_mul,mul_right_comm]
theorem cap_pos (L c:ℕ):1 ≤ cap L c:= by rw [cap_eq]; exact pow_pos (by decide:0 < (2:ℕ)) _
public structure SmallClock {I C Y:Type} [Fintype I] [Fintype C] [Fintype Y]
    (k:Clock I C Y) (d:ℕ):Prop where
  order:k.order ≤ d
  card:(Fintype.card k.Idx:ℝ) ≤ exp d
  norm :
    Fintype.card k.Idx * (max 1 (Fintype.card Y:ℝ)) ^ k.order ≤ exp d
public structure JetPlan (p:Pace L) (Y:Type) [Fintype Y] (c:ℕ) (q:ℝ):Prop where
  clock:SmallClock (aMask p Y) (probe p)
  slots :
    (Fintype.card (aMask p Y).Idx:ℝ) * (c * M p) ≤ exp (M p)
  c_ok:2 ≤ c
  q_ok:0 ≤ q
  loglog :
    probe p + (probe p:ℝ) + c * M p +
      (probe p * (q+2) + (q+2) * (c * M p)) ≤ fee p
  exact_cost :
    (∑ i,(aMask p Y).total i * ((c:ℝ) * retain p i + 1)) ≤ fee p
  order (i):c * M p / retain p i ≤ allowance p i
  cm_ok:(c:ℝ) * M p ≤ fee p
  m_ok:(M p:ℝ) ≤ fee p
  m_pos:1 ≤ M p
public structure Schedule (p:Pace L) (ι Y:Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    (V c:ℕ) [NeZero V] (q:ℝ):Prop extends JetPlan p Y c q where
  fast_enough:2 ≤ rate L
  rank:(2:ℝ) / rate L ≤ exp (-200 * R L)
  probe_ok:(V * rate L)^c * probe p ≤ M p
  arc_cost:(c:ℝ) * M p * Real.log V + 1 ≤ fee p
  volume:Fintype.card (Sheet ι V × (aMask p Y).Idx) * ((c:ℝ) * M p) ≤ exp (M p)
  covers:100 * fee p ≤ cost p
  error:exp (-((rate L:ℝ) * M p) + 100 * fee p) ≤ noise p
private lemma clock_ok (L:ℕ) (Y:Type) [Fintype Y] :
    ∀ᶠ p in fast L,SmallClock (aMask p Y) (probe p):= by
  have h:= light_aMask L Y
  filter_upwards [little_light_bound h zero_lt_one,h.card.bound_one,
    (h.card.mul (Sublight.const_pow h (max 1 (Fintype.card Y:ℝ)))).bound_one] with p ho hc hn
  rw [one_mul] at ho
  have hp:p.light ≤ probe p:= Nat.le_ceil _
  exact ⟨Nat.cast_le.mp (ho.trans hp),hc.trans (Real.exp_le_exp.mpr hp),
    hn.trans (Real.exp_le_exp.mpr hp)⟩
private lemma light_le_M (L:ℕ) (C:ℝ) :
    ∀ᶠ p in fast L,C * p.light ≤ M p:= by
  filter_upwards [M_eq L,((light_little L).const_mul_left C).bound (pow_pos (lam_pos L) 20)]
    with p hm h
  rw [hm]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_abs_self _).trans h
private lemma probe_le_M (L C:ℕ) :
    ∀ᶠ p in fast L,C * probe p ≤ M p:= by
  filter_upwards [light_le_M L (C * 2)] with p h
  rw [mul_assoc] at h
  have h':(probe p:ℝ) ≤ 2 * p.light :=
    (Nat.ceil_lt_add_one p.light_pos.le).le.trans
      (by linarith only [p.light_ge_one])
  exact_mod_cast (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg C)).trans h
private lemma vol_ok (L:ℕ) (Y:Type) [Fintype Y] (x c:ℝ) :
    ∀ᶠ p in fast L,(x * Fintype.card (aMask p Y).Idx) * (c * M p) ≤ exp (M p):= by
  have h:= ((Sublight.const x).mul (light_aMask L Y).card).mul
    ((Sublight.const c).mul (sublight_M L))
  filter_upwards [h.bound_one,light_le_M L 1] with p hp h'
  rw [one_mul] at h'
  exact hp.trans (Real.exp_le_exp.mpr h')
private lemma gap {a b:ℕ} (h:b < a) (c:ℝ) (k:ℕ) :
    ∀ᶠ L in atTop,c * (m L:ℝ)^k * lam L ^ a ≤ lam L ^ b:= by
  have ht:= (lam_small k).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with L hL
  change c * (lam L * (m L:ℝ)^k) ≤ 1 at hL
  have hpos:= (lam_pos L).le
  obtain ⟨a,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  calc
    _ = (c * (lam L * (m L:ℝ)^k)) * lam L ^ a:= by rw [pow_succ]; ring
    _ ≤ lam L ^ a:= mul_le_of_le_one_left (by positivity) hL
    _ ≤ _:= pow_le_pow_of_le_one hpos (lam_le_one _) (by omega)
private lemma pay (c:ℝ) (k:ℕ) :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,c * (m L:ℝ)^k * M p ≤ fee p:= by
  filter_upwards [gap (by decide:8 < 20) c k] with L h
  filter_upwards [M_eq L] with p hm
  rw [hm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
private lemma pay' (c:ℝ) :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,c * M p ≤ fee p:= by
  simpa only [pow_zero,mul_one] using pay c 0
private lemma order_ok (c:ℕ) :
    ∀ᶠ L in atTop,∀ p:Pace L,∀ i,c * M p / retain p i ≤ allowance p i:= by
  filter_upwards [gap (by decide:17 < 20) c 0] with L h p i
  rw [pow_zero,mul_one] at h
  have hr:lam L ^ 10 * p.w i ≤ retain p i:= Nat.le_ceil _
  apply Nat.le_floor
  have:= lam_pos L
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < retain p i by exact_mod_cast retain_pos p i)
  calc
    _ ≤ (c:ℝ) * M p:= by exact_mod_cast Nat.div_mul_le_self _ _
    _ ≤ c * lam L ^ 20 * p.N:= by rw [mul_assoc]; gcongr; exact M_le p
    _ ≤ lam L ^ 17 * p.N:= by gcongr
    _ = lam L ^ 7 * p.D i * (lam L ^ 10 * p.w i):= by rw [← p.wD i]; ring
    _ ≤ _:= by gcongr
private lemma slice (L:ℕ) (Y:Type) (c:ℕ) (i:Samples L) :
    ∀ᶠ p in fast L,
      (aMask p Y).total i * ((c:ℝ) * retain p i + 1) ≤
        2*(c*2+1) * (m L:ℝ)^100 * lam L ^ 10 * p.N:= by
  have hm:(1:ℝ) ≤ m L:= by exact_mod_cast m_pos L
  have:= lam_pos L
  filter_upwards [((tendsto_natCast_atTop_atTop.comp (tendsto_w i)).const_mul_atTop
    (pow_pos this 10)).eventually_ge_atTop 1] with p hw
  change 1 ≤ lam L ^ 10 * p.w i at hw
  have hr:(retain p i:ℝ) ≤ 2 * (lam L ^ 10 * p.w i) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [two_mul]; gcongr)
  calc
    _ ≤ (2 * (m L:ℝ)^100 * p.D i) *
        (c * (2 * (lam L ^ 10 * p.w i)) + lam L ^ 10 * p.w i):= by
          gcongr
          simp only [aMask,Seed.slowLen,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,two_mul,add_mul]
          gcongr
          exact le_self_pow₀ hm (by decide)
    _ = _:= by rw [← p.wD i]; ring
private lemma exact_ok (Y:Type) (c:ℕ) :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,
      (∑ i,(aMask p Y).total i * ((c:ℝ) * retain p i + 1)) ≤ fee p:= by
  filter_upwards [gap (by decide:8 < 10) (2*(c*2+1)) 101] with L h
  filter_upwards [eventually_all.mpr (slice L Y c)] with p hs
  apply le_trans (Finset.sum_le_sum (fun i _ => hs i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg p.N))
  exact le_of_eq (by ring)
private lemma jets_ok (Y:Type) [Fintype Y] {c:ℕ} {q:ℝ} (hc:2 ≤ c) (hq:0 ≤ q) :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,JetPlan p Y c q:= by
  filter_upwards [pay' 1,pay' c,pay' (2+c+(q+2)*(1+c)),exact_ok Y c,order_ok c]
    with L hm hcm hlog hex ho
  filter_upwards [clock_ok L Y,vol_ok L Y 1 c,probe_le_M L 1,hm,hcm,hlog,hex]
    with p hclock hslots hd hm hcm hlog hex
  rw [one_mul] at hd hm hslots
  refine ⟨hclock,hslots,hc,hq,?_,hex,ho p,hcm,hm,(probe_pos p).trans hd⟩
  calc
    _ ≤ M p + (M p:ℝ) + c * M p +
        (M p * (q+2) + (q+2) * (c * M p)):= by gcongr
    _ ≤ _:= le_trans (le_of_eq (by ring)) hlog
private lemma rank_ok {L:ℕ} (h:0 < L) :
    2 ≤ rate L ∧ (2:ℝ) / rate L ≤ exp (-200 * R L):= by
  have hR:= R_pos h
  have ha:2 ≤ rate L:= le_self_pow₀ (by decide) (by omega)
  refine ⟨ha,Real.log_le_iff_le_exp (by positivity) |>.mp ?_⟩
  rw [Real.log_div (by positivity) (by positivity),rate]
  push_cast
  rw [Real.log_pow]
  push_cast
  have hR':(1:ℝ) ≤ R L:= by exact_mod_cast hR
  nlinarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
private lemma error_ok {L:ℕ} (h:1 ≤ L) :
    ∀ᶠ p in fast L,exp (-((rate L:ℝ) * M p) + 100 * fee p) ≤ noise p:= by
  have hR:L^2 ≤ R L:= pow_le_pow_right₀ h (by decide)
  have hpos:= R_pos h
  have hl:= lam_pos L
  have hl1:= lam_le_one L
  have hi:1 ≤ (lam L)⁻¹^3:= one_le_pow₀ ((one_le_inv₀ hl).mpr hl1)
  have ha:2^7 * (lam L)⁻¹^23 ≤ rate L:= by
    rw [lam,inv_inv,← pow_mul,← pow_add,rate]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha':2^7 * (lam L)⁻¹^3 ≤ rate L * lam L ^ 20:= by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (pow_nonneg hl.le 20))
    exact le_of_eq (by field_simp)
  filter_upwards [M_eq L] with p hm
  apply Real.exp_le_exp.mpr
  rw [hm,fee,← mul_assoc,← mul_assoc,← neg_mul,← add_mul,← neg_mul _ (p.N:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [ha',hi,show lam L ^ 8 ≤ 1 from pow_le_one₀ hl.le hl1]
private lemma cover_ok :
    ∀ᶠ L in atTop,∀ p:Pace L,100 * fee p ≤ cost p:= by
  filter_upwards [gap (by decide:7 < 8) 100 0] with L h p
  rw [pow_zero,mul_one] at h
  rw [fee,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
private lemma log_K :
    ∀ᶠ L in atTop,Real.log (K L (depth L)) ≤ (m L:ℝ)^2:= by
  filter_upwards [Kbits_upper,pow_le_m_nat 2 4,eventually_ge_atTop 1] with L hb h hL
  have hb':Kbits L (depth L) ≤ m L ^ 2 :=
    (Nat.le_mul_of_pos_right _ (r_pos hL)).trans ((hb _ le_rfl).trans
      (by rw [mul_comm 4,mul_assoc,sq (m L)]; gcongr))
  rw [K_eq]
  push_cast
  rw [Real.log_pow]
  have:Real.log 2 ≤ 1:= (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) this).trans (by exact_mod_cast hb')
theorem scheduled (ι Y:Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    {c:ℕ} {q:ℝ} (hc:2 ≤ c) (hq:0 ≤ q) :
    ∀ᶠ L in atTop,2 ≤ rate L ∧
      ∀ (V:ℕ) [NeZero V],V ≤ K L (depth L) →
        ∀ᶠ p in fast L,Schedule p ι Y V c q:= by
  filter_upwards [jets_ok Y hc hq,pay (c+1) 2,log_K,cover_ok,eventually_ge_atTop 1]
    with L hj hp hl hcov hL
  obtain ⟨ha,hr⟩:= rank_ok hL
  refine ⟨ha,fun V _ hV => ?_⟩
  have hv:Real.log V ≤ (m L:ℝ)^2 :=
    (Real.log_le_log (by exact_mod_cast NeZero.pos V) (Nat.cast_le.mpr hV)).trans hl
  filter_upwards [hj,hp,probe_le_M L ((V * rate L)^c),
    vol_ok L Y (Fintype.card (Sheet ι V)) c,error_ok hL] with p hj hp ht hvol he
  refine ⟨hj,ha,hr,ht,?_,by rwa [Fintype.card_prod,Nat.cast_mul],hcov p,he⟩
  apply le_trans _ hp
  rw [mul_right_comm _ ((m L:ℝ)^2),add_mul,add_mul,one_mul]
  exact add_le_add (by gcongr) (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hj.m_pos) (one_le_pow₀ (by exact_mod_cast m_pos L)))
end OAT.CurvePeriods.Loop
end
end
end

-- CurvePeriods.Loop.Representation
section
section
noncomputable section
namespace OAT.CurvePeriods.Loop
open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAT.MvPolynomialNorm
variable {I C Y:Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R S:Type} [CommSemiring R] [CommSemiring S]
variable (k:Clock I C Y)
public def rep (A:I→ Matrix Y Y R):Matrix k.Idx k.Idx R :=
  k.yLift fun i => (A i)ᵀ
lemma rep_mul (A B:I→ Matrix Y Y R) :
    rep k (A * B) = rep k A * rep k B:= by
  simp only [rep,Pi.mul_apply,transpose_mul,Clock.yLift_mul]
lemma rep_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    rep (R:= R) k 1 = 1:= by
  simp only [rep,Pi.one_apply,transpose_one,Clock.yLift_one]
lemma rep_map (A:I→ Matrix Y Y R) (f:R →+* S) :
    (rep k A).map f = rep k (fun i => (A i).map f) :=
  k.yLift_map _ f
variable {d:ℕ} {k}
lemma rep_poly_small (h:SmallClock k d) {V:Type} {A:I→ Matrix Y Y (MvPolynomial V ℤ)}
    (hA:∀ i x y,(A i x y).totalDegree ≤ 1 ∧ ‖A i x y‖ ≤ 1) (u v) :
    (rep k A u v).totalDegree ≤ d ∧ ‖rep k A u v‖ ≤ exp d:= by
  classical
  constructor
  · refine le_trans (k.degree_aff_le (D:= 1) ?_ (by simp) u v) (by simpa using h.order)
    intro x y
    rw [Clock.yMat_eq,blockDiagonal_apply]
    split
    · rcases x with ⟨c|x,i⟩ <;> rcases y with ⟨c'|y,j⟩
      · rw [fromBlocks_apply₁₁,one_apply]
        split <;> simp
      · simp
      · simp
      · exact (hA i y x).1
    · simp
  · refine (entry_le_opNorm _ u v).trans ((k.norm_yLift_le (le_max_left ..) ?_).trans h.norm)
    intro i
    refine le_max_of_le_right ?_
    simpa using opNorm_le_card (A:= (A i)ᵀ) zero_le_one (fun x y => (hA i y x).2)
section Universal
open MvPolynomial
public def varMatrices (I Y:Type) (i:I):Matrix Y Y (MvPolynomial (I × Y × Y) ℤ) :=
  of fun x y => X (i,x,y)
variable {R:Type} [CommRing R]
lemma rep_eval [Algebra ℤ R] (A:I→ Matrix Y Y R) (u v:k.Idx) :
    rep k A u v =
      aeval (fun p:I × Y × Y => A p.1 p.2.1 p.2.2) (rep k (varMatrices I Y) u v):= by
  let f:MvPolynomial (I × Y × Y) ℤ →+* R:= (aeval (fun p:I × Y × Y => A p.1 p.2.1 p.2.2)).toRingHom
  have hv:(fun i => (varMatrices I Y i).map f) = A:= by
    ext i x y
    simp [varMatrices,f]
  exact (congrArg (fun M => M u v) ((rep_map k _ f).trans (congrArg (rep k) hv))).symm
lemma rep_series_bound (h:SmallClock k d) {K:Type} [Field K] (σ:K →+* ℂ)
    (A:I→ Matrix Y Y (PowerSeries K)) {a:ℝ} (ha:0 ≤ a)
    (hA:∀ i x y n,‖σ (PowerSeries.coeff n (A i x y))‖ ≤ exp (a + a * n)) (u v) (n:ℕ) :
    ‖σ (PowerSeries.coeff n (rep k A u v))‖ ≤ exp (d + (d:ℝ) + n + (d * a + a * n)):= by
  obtain ⟨hd,hn⟩:= rep_poly_small h (A:= varMatrices I Y) (by simp [varMatrices]) u v
  rw [rep_eval A]
  exact norm_map_coeff_aeval_le σ ha (x:= fun p:I × Y × Y => A p.1 p.2.1 p.2.2)
    (fun p n _ => hA _ _ _ n) hd hn
end Universal
open Topology MvPolynomial in
lemma rep_tendsto {T:Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    {α:Type*} {l:Filter α} {A:α→ I→ Matrix Y Y T} {B:I→ Matrix Y Y T}
    (h:∀ i x y,Tendsto (fun a => A a i x y) l (𝓝 (B i x y))) (u v:k.Idx) :
    Tendsto (fun a => rep k (A a) u v) l (𝓝 (rep k B u v)):= by
  conv => enter [1,a]; rw [rep_eval]
  rw [rep_eval B]
  induction rep k (varMatrices I Y) u v using MvPolynomial.induction_on with
  | C => simp [tendsto_const_nhds]
  | add _ _ hx hy => simpa only [map_add] using hx.add hy
  | mul_X _ p hx => simpa only [map_mul,aeval_X] using hx.mul (h p.1 p.2.1 p.2.2)
section ArcTest
open Groups MvPolynomial
variable {ι:Type} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
variable (k) {a:ι→ ℕ} {b:Y→ ℕ} (r:Repeat a b)
public def repTest:Arc.Poly ι k.Idx :=
  rep k fun _ => r.lift (of fun x y => X (false,x,y))
lemma run_repTest {T:Type} [CommRing T] (g:GL ι T) :
    run (repTest k r) g = rep k fun _ => r.lift g.val:= by
  let f:= (aeval (glEntries g) (R:= ℤ)).toRingHom
  change (rep k fun _ => r.lift _).map f = _
  rw [rep_map,← r.lift_map]
  have:(of fun x y => X (false,x,y)).map f = g.val:= by ext; simp [f,glEntries]
  rw [this]
variable {k}
lemma test_repTest [DecidableEq I] [DecidableEq C] (h:SmallClock k d) :
    Test a d (repTest k r):= by
  let z:Arc.Poly ι ι:= of fun x y => X (false,x,y)
  have hs:= rep_poly_small h (A:= fun _ => r.lift z) (by
    intro _ i j
    rcases r.entry i j with he|⟨x,y,he⟩
    · rw [he,one_apply]
      split <;> simp
    · simp [he,z])
  refine ⟨fun u v => (hs u v).1,fun u v => (hs u v).2,h.card,?_,?_⟩
  · rw [run_repTest,Units.val_one,r.lift_one]
    exact rep_one k
  · intro g h _ _
    rw [run_repTest,run_repTest,run_repTest,Units.val_mul,r.lift_mul]
    exact rep_mul ..
end ArcTest
section Frames
public def frame (k:Clock I C Y) (m:ℕ) (A:I→ Matrix Y Y (PowerSeries R)) :
    Matrix (k.Idx × Fin m) (k.Idx × Fin m) R :=
  jetMat m (rep k A)
variable (k) (m:ℕ)
lemma frame_mul (A B:I→ Matrix Y Y (PowerSeries R)) :
    frame k m (A * B) = frame k m A * frame k m B:= by
  rw [frame,rep_mul,jetMat_mul]; rfl
lemma frame_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    frame (R:= R) k m 1 = 1:= by
  rw [frame,rep_one,jetMat_one]
open PowerSeries in
lemma frame_filtered [DecidableEq Y] {T:Type} [CommRing T]
    (A:I→ Matrix Y Y (PowerSeries T)) {l:I→ ℕ} (hl:∀ i,0 < l i)
    (hA:∀ i x y,X ^ l i ∣ (A i - 1) x y)
    {q:I→ ℕ} (hq:∀ i,m / l i ≤ q i) (u v) :
    Clock.Filtered q (cut (frame k m A) u v):= by
  have he:cut (frame k m A) u v =
      if (v:ℕ) ≤ u then (rep k A).map (coeff ((u:ℕ)-v)) else 0:= by
    ext
    rw [cut_apply,frame,jetMat_apply]
    split <;> rfl
  rw [he]
  split
  · refine (k.filtered_yLift_coeff (M:= fun i => (A i)ᵀ) hl ?_ _).mono (fun i =>
      (Nat.div_le_div_right ((Nat.sub_le ..).trans u.isLt.le)).trans (hq i))
    intro i x y
    simpa [one_apply,eq_comm] using hA i y x
  · exact Clock.Filtered.zero
lemma frame_map (A:I→ Matrix Y Y (PowerSeries R)) (f:R →+* S) :
    (frame k m A).map f = frame k m (fun i => (A i).map (PowerSeries.map f)):= by
  rw [frame,←jetMat_map,rep_map,frame]
open Topology
variable {α:Type*} {l:Filter α}
lemma tendsto_matrix_iff {ι κ T:Type*} [TopologicalSpace T]
    {f:α→ Matrix ι κ T} {g:Matrix ι κ T} :
    Tendsto f l (𝓝 g) ↔ ∀ i j,Tendsto (fun a => f a i j) l (𝓝 (g i j)):= by
  refine (tendsto_pi_nhds (f:= fun a i j => f a i j) (g:= fun i j => g i j)).trans ?_
  exact forall_congr' fun _ => tendsto_pi_nhds
open PowerSeries.WithPiTopology in
lemma frame_tendsto {A:α→ I→ Matrix Y Y (PowerSeries R)}
    {B:I→ Matrix Y Y (PowerSeries R)} (f:R →+* ℂ)
    (h:∀ i x y n,Tendsto (fun a => f (PowerSeries.coeff n (A a i x y))) l
      (𝓝 (f (PowerSeries.coeff n (B i x y))))) :
    Tendsto (fun a => (frame k m (A a)).map f) l (𝓝 ((frame k m B).map f)):= by
  rw [tendsto_matrix_iff]
  intro u v
  simp only [frame_map]
  simp only [frame,jetMat_apply]
  split
  · refine (tendsto_iff_coeff_tendsto ..).mp (rep_tendsto ?_ _ _) _
    intro i x y
    rw [tendsto_iff_coeff_tendsto]
    simpa using h i x y
  · exact tendsto_const_nhds
end Frames
public def Paid {ι κ:Type*} (b:ℝ) (A:Matrix ι κ qbar):Prop :=
  ∃ d,Den b d ∧ ∀ u v,IsIntegral ℤ (d * A u v)
namespace Paid
variable {ι κ κ' ι':Type*} {A:Matrix ι κ qbar} {a b:ℝ}
lemma mono (h:Paid a A) (hle:a ≤ b):Paid b A :=
  let ⟨d,hd,hA⟩:= h
  ⟨d,hd.mono hle,hA⟩
lemma integral (h:∀ u v,IsIntegral ℤ (A u v)):Paid 0 A :=
  ⟨1,Den.one,fun u v => (one_mul (A u v)).symm ▸ h u v⟩
lemma one [DecidableEq ι]:Paid 0 (1:Matrix ι ι qbar):= by
  apply integral
  intro u v
  rw [one_apply]
  split
  · exact isIntegral_one
  · exact isIntegral_zero
lemma add {B} (hA:Paid a A) (hB:Paid b B):Paid (a+b) (A+B):= by
  obtain ⟨d,hd,hA⟩:= hA
  obtain ⟨e,he,hB⟩:= hB
  refine ⟨d*e,hd.mul he,fun u v => ?_⟩
  rw [Matrix.add_apply,mul_add,mul_assoc d e (B u v),mul_comm d e,mul_assoc]
  exact (he.integral.mul (hA u v)).add (hd.integral.mul (hB u v))
lemma mul [Fintype κ] {B:Matrix κ κ' qbar} (hA:Paid a A) (hB:Paid b B) :
    Paid (a+b) (A*B):= by
  obtain ⟨d,hd,hA⟩:= hA
  obtain ⟨e,he,hB⟩:= hB
  refine ⟨d*e,hd.mul he,fun u v => ?_⟩
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine IsIntegral.sum _ (fun i _ => ?_)
  rw [mul_mul_mul_comm]
  exact (hA u i).mul (hB i v)
lemma transport (h:Paid a A) (B:Matrix ι' κ' qbar)
    (hB:∀ u v,B u v = 0 ∨ ∃ x y,B u v = A x y):Paid a B:= by
  obtain ⟨d,hd,h⟩:= h
  refine ⟨d,hd,fun u v => ?_⟩
  rcases hB u v with h0|⟨x,y,h1⟩
  · rw [h0,mul_zero]; exact isIntegral_zero
  · rw [h1]; exact h x y
end Paid
section FramePay
open PowerSeries
variable (k) (m:ℕ) [DecidableEq I]
private def Grade (d:qbar) (n:ℕ) (z:PowerSeries qbar):Prop :=
  ∀ j,IsIntegral ℤ (d^n * coeff j z)
private lemma frame_single_paid (i:I) (A:I→ Matrix Y Y (PowerSeries qbar))
    {d:qbar} {b:ℝ} (hd:Den b d)
    (h:∀ j x y,Grade d (if j = i then 1 else 0) (A j x y)) :
    Paid (k.total i * b) (frame k m A):= by
  refine ⟨_,hd.pow _,fun u v => ?_⟩
  rw [frame,jetMat_apply]
  split
  case isFalse => rw [mul_zero]; exact isIntegral_zero
  refine k.yLift_graded (Grade d) ?_ ?_ ?_ ?_ ?_ i (fun j x y => h j y x) u.1 v.1 _
  · intro n j
    rw [map_zero,mul_zero]
    exact isIntegral_zero
  · intro j
    rw [pow_zero,one_mul,coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · intro _ _ _ ha hb j
    rw [map_add,mul_add]
    exact (ha j).add (hb j)
  · intro _ _ _ _ ha hb j
    rw [pow_add,coeff_mul,Finset.mul_sum]
    refine IsIntegral.sum _ (fun _ _ => ?_)
    rw [mul_mul_mul_comm]
    exact (ha _).mul (hb _)
  · intro l n _ ha hle j
    rw [← Nat.sub_add_cancel hle,pow_add,mul_assoc]
    exact (hd.integral.pow _).mul (ha j)
omit [DecidableEq I] in
lemma frame_paid (A:I→ Matrix Y Y (PowerSeries qbar)) (b:I→ ℝ)
    (h:∀ i,∃ d,Den (b i) d ∧ ∀ x y n,IsIntegral ℤ (d * coeff n (A i x y))) :
    Paid (∑ i,k.total i * b i) (frame k m A):= by
  classical
  let F (s:Finset I) (i:I):= if i ∈ s then A i else 1
  suffices ∀ s,Paid (∑ i ∈ s,k.total i * b i) (frame k m (F s)) by
    have hu:F Finset.univ = A:= by funext i; simp [F]
    exact hu ▸ this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,show F ∅ = 1 by funext i; simp [F],frame_one]
    exact Paid.one
  | insert i s hi ih =>
    have hf:F (insert i s) = F {i} * F s:= by
      funext j
      by_cases hji:j = i
      · simp [F,hji,hi]
      · simp [F,hji]
    rw [Finset.sum_insert hi,hf,frame_mul]
    obtain ⟨d,hd,h⟩:= h i
    refine Paid.mul (frame_single_paid k m i _ hd ?_) ih
    intro j x y n
    by_cases hji:j = i
    · simpa [F,hji] using h x y n
    · simp only [F,Finset.mem_singleton,if_neg hji,pow_zero,one_mul,one_apply]
      split
      · rw [coeff_one]
        split
        · exact isIntegral_one
        · exact isIntegral_zero
      · rw [map_zero]
        exact isIntegral_zero
end FramePay
end OAT.CurvePeriods.Loop
end
end
end

-- Arith.AlgHeight.Denominator
section
section
noncomputable section
namespace OAT.Arith
open Gauge Real
section
universe u
variable [ScalarCover.{u}] {ι:Type*}
lemma absolute_scalar {K:Type u} [Field K] [NumberField K]
    {R:Place K→ ℝ} (hR:Light R)
    (hr:∀ w:Place K,¬w.IsInf→ ∃ a,w.abv a = exp (R w))
    (hpos:0 < mean R)
    {L:Type*} [Field L] [IsAlgClosed L] (i:K →+* L) :
    ∃ d:L,d ≠ 0 ∧ ∀ v:Emb L,v.abv d ≤ exp (R (v.comap i).place):= by
  obtain ⟨n,hn⟩:= exists_nat_gt (max 0 (fieldLoss K / mean R))
  obtain ⟨hn,hm⟩:= max_lt_iff.mp hn
  have hn':0 < n:= by exact_mod_cast hn
  obtain ⟨a,ha,h⟩:= ScalarCover.cover (hR.const_mul n)
    (fun w hw ↦ by
      obtain ⟨b,hb⟩:= hr w hw
      exact ⟨b ^ n,by rw [map_pow,hb,exp_nat_mul]⟩)
    (by rw [mean_mul _ hR]; exact (div_le_iff₀ hpos).mp hm.le) _ Function.hasFiniteSupport_zero
  obtain ⟨d,hd⟩:= IsAlgClosed.exists_pow_nat_eq (i a) hn'
  refine ⟨d,?_,fun v ↦ le_of_pow_le_pow_left₀ hn'.ne' (exp_pos _).le ?_⟩
  · rintro rfl
    rw [zero_pow hn'.ne'] at hd
    exact ((map_ne_zero i).mpr ha) hd.symm
  · rw [← map_pow,hd,← exp_nat_mul]
    simpa only [Emb.place_abv,sub_zero] using! h (v.comap i).place
variable {L:Type u} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [IsAlgClosed L]
lemma exists_absolute_coordinates {x:ι→ L} (hx:(Set.range x).Finite)
    {a:ℝ} (ha:projectiveHeight x < a) :
    ∃ d:L,d ≠ 0 ∧ ∀ (v:Emb L) (j:ι),v.abv (d * x j) ≤ exp (v.arch a):= by
  by_cases hx0:x = 0
  · subst x
    exact ⟨1,one_ne_zero,fun v j ↦ by simpa using (exp_pos (v.arch a)).le⟩
  obtain ⟨j,hj⟩:= Function.ne_iff.mp hx0
  have:Nonempty ι:= ⟨j⟩
  let K:= jointField x
  let y:= jointRep x
  have:NumberField K:= numberField_jointField hx
  have hy:(Set.range y).Finite:= finiteRange_jointRep hx
  have hy0:y ≠ 0:= Function.ne_iff.mpr ⟨j,fun h ↦ hj (congrArg Subtype.val h)⟩
  have hm:HasMean (fun w:Place K ↦ log (w.abvMax y)) (projectiveHeight x):= by
    refine ⟨Place.hasFiniteSupport_log_abvMax hy,?_⟩
    rw [projectiveHeight_joint hx,Place.logHeight_eq _ hy]
    rfl
  have hR:= (hasMean_arch a).sub hm
  let i:= algebraMap K L
  obtain ⟨d,hd,h⟩:= absolute_scalar hR.light (fun w hw ↦ by
    obtain ⟨j,hj⟩:= w.exists_eq_abvMax hy
    refine ⟨(y j)⁻¹,?_⟩
    simp [arch,hw,hj,exp_neg,exp_log (w.abvMax_pos hy hy0)])
    (by rw [hR.eq]; exact sub_pos.mpr ha) i
  refine ⟨d,hd,fun v j ↦ ?_⟩
  let w:= (v.comap i).place
  have he:arch w a = v.arch a:= by simp [w,arch,Place.IsInf,Emb.arch]
  have hu:v.abv (x j) ≤ exp (log (w.abvMax y)):= by
    refine le_trans ?_ ((w.le_abvMax hy j).trans (le_exp_log _))
    unfold w
    rw [Emb.place_abv]
    exact le_rfl
  have hd':v.abv d ≤ exp (arch w a - log (w.abvMax y)):= h v
  simpa only [sub_add_cancel,he] using v.abv_mul_le hd' hu
lemma exists_absolute_denom {x:ι→ L} (hx:(Set.range x).Finite)
    {a:ℝ} (ha:affineHeight x < a) :
    ∃ d:L,d ≠ 0 ∧
      (IsIntegral ℤ d ∧ ∀ σ:L →+* ℂ,‖σ d‖ ≤ exp a) ∧
      ∀ i,IsIntegral ℤ (d * x i) ∧ ∀ σ:L →+* ℂ,‖σ (d * x i)‖ ≤ exp a:= by
  obtain ⟨d,hd,h⟩:= exists_absolute_coordinates (finiteRange_option hx 1) ha
  have H (y:L) (hy:∀ v:Emb L,v.abv y ≤ exp (v.arch a)) :
      IsIntegral ℤ y ∧ ∀ σ:L →+* ℂ,‖σ y‖ ≤ exp a :=
    ⟨(Emb.isIntegral_iff y).mpr fun v hv ↦ by simpa [Emb.arch,hv] using hy v,
      fun σ ↦ hy ⟨none,σ⟩⟩
  exact ⟨d,hd,H _ (fun v ↦ by simpa using h v none),fun i ↦ H _ (fun v ↦ h v (some i))⟩
end
lemma exists_denom_qbar [ScalarCover.{0}] {ι:Type*} [Finite ι] (x:ι→ qbar) :
    ∃ d:qbar,d ≠ 0 ∧ IsIntegral ℤ d ∧
      (∀ σ:qbar →+* ℂ,‖σ d‖ ≤ exp (affineHeight x + 1)) ∧
      (∀ i,IsIntegral ℤ (d * x i)):= by
  obtain ⟨d,hd,⟨hi,hn⟩,h⟩:= exists_absolute_denom (Set.finite_range x)
    (lt_add_of_pos_right _ zero_lt_one)
  exact ⟨d,hd,hi,hn,fun i ↦ (h i).1⟩
end OAT.Arith
end
end
end

-- CurvePeriods.Loop.Endpoint
section
section
noncomputable section
namespace OAT.CurvePeriods.Loop
open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAT.MvPolynomialNorm
open Topology MatrixApprox
lemma den_of_height [Gauge.ScalarCover.{0}] {ι:Type} [Finite ι] (x:ι→ qbar)
    {b:ℝ} (h:affineHeight x + 1 ≤ b) :
    ∃ d,Den b d ∧ ∀ i,IsIntegral ℤ (d * x i):= by
  obtain ⟨d,h0,h1,h2,h3⟩:= exists_denom_qbar x
  exact ⟨d,Den.mono ⟨h0,h1,h2⟩ h,h3⟩
public abbrev inc:qbar →+* ℂ:= algebraMap qbar ℂ
public def tuned (s:ℕ) (z:ℂ):qbar :=
  (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose
lemma tuned_integral (s:ℕ) (z:ℂ):IsIntegral ℤ (tuned s z) :=
  (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.2.1
lemma tuned_small (s:ℕ) {z:ℂ} {a:ℝ} (ha:0 ≤ a) (h:‖z‖ ≤ exp a)
    (σ:qbar →+* ℂ):‖σ (tuned s z)‖ ≤ exp (a + 2):= by
  refine ((tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.2.2 σ).trans ?_
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 2,Real.one_le_exp ha]
lemma tuned_limit (z:ℂ):Tendsto (fun s => inc (tuned s z)) atTop (𝓝 z):= by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun s => (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.1)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
variable {ι Y:Type} [Fintype ι] [Fintype Y] [DecidableEq ι] [DecidableEq Y]
variable {t:Transition ι} {h:Hol ι} {a:ι→ ℕ} {b:Y→ ℕ}
variable {L c n:ℕ} {p:Pace L} {q:ℝ}
public abbrev Clk (p:Pace L) (Y:Type):= (aMask p Y).Idx
public def loss (t:Transition ι) (c:ℕ):ℝ:= Module.finrank ℚ t.K * (c:ℝ)
lemma loss_nonneg (t:Transition ι) (c:ℕ):0 ≤ loss t c:= by unfold loss; positivity
open PowerSeries
omit [Fintype Y] [DecidableEq Y] in
private def Tame (q:ℝ) (H:Matrix Y Y (PowerSeries qbar)):Prop :=
  ∀ (σ:qbar →+* ℂ) x y n,‖σ (coeff n (H x y))‖ ≤ exp (q + q * n)
private structure Apt (q:ℝ) (c:ℕ) (H:Hol Y):Prop where
  tame:Tame q H.val
  inv:Tame q (H⁻¹).val
  initial (s:ℕ):∃ d,Den (c * (s:ℝ) + 1) d ∧
    ∀ x y n,n < s→ IsIntegral ℤ (d * coeff n (H.val x y))
open Groups in
private lemma apt_of_light [Gauge.ScalarCover.{0}] [NumberField t.K]
    (hh:Light t c h):Apt (loss t c) c h:= by
  let f (s:ℕ):= fun p:(Bool × ι × ι) × Fin s => coeff p.2 (glEntries h p.1)
  have hb (σ:qbar →+* ℂ) (v) (n:ℕ) :
      ‖σ (coeff n (glEntries h v))‖ ≤ exp (loss t c + loss t c * n):= by
    refine le_trans (Emb.abv_le_numberField ⟨none,σ⟩ (Set.finite_range (f (n+1))) t.K
      (fun g hg i => ⟨i,((mem_GK _).mp hg _ (hh.inField _ _)).symm⟩)
      (v,⟨n,Nat.lt_succ_self n⟩)) ?_
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (hh.height _) (Nat.cast_nonneg _)).trans
      (le_of_eq (by unfold loss; push_cast; ring))
  refine ⟨fun σ x y => hb σ (false,x,y),fun σ x y => hb σ (true,x,y),fun s => ?_⟩
  obtain ⟨d,hd,hcost⟩:= den_of_height (f s) (add_le_add_left (hh.height s) 1)
  exact ⟨d,hd,fun x y n hn => hcost ((false,x,y),⟨n,hn⟩)⟩
private lemma Tame.lift {H:Matrix ι ι (PowerSeries qbar)} (ht:Tame q H)
    (r:Repeat a b) (hq:0 ≤ q):Tame q (r.lift H):= by
  intro σ x y n
  rcases r.entry x y with e|⟨x',y',e⟩
  · rw [e,one_apply]
    have:1 ≤ exp (q + q * n):= Real.one_le_exp (by positivity)
    split
    · rw [coeff_one]
      split
      · rwa [map_one,norm_one]
      · rw [map_zero,norm_zero]; positivity
    · rw [map_zero,map_zero,norm_zero]; positivity
  · rw [e]
    exact ht ..
private lemma Apt.lift (ha:Apt q c h) (r:Repeat a b) (hq:0 ≤ q) :
    Apt q c (r.liftGL h):= by
  refine ⟨ha.tame.lift r hq,by rw [← map_inv]; exact ha.inv.lift r hq,fun s => ?_⟩
  obtain ⟨d,hd,h⟩:= ha.initial s
  refine ⟨d,hd,fun x y n hn => ?_⟩
  rw [Repeat.coe_liftGL]
  rcases r.entry x y with e|⟨x',y',e⟩
  · rw [e,one_apply]
    split
    · rw [coeff_one]
      split
      · rw [mul_one]; exact hd.integral
      · rw [mul_zero]; exact isIntegral_zero
    · rw [map_zero,mul_zero]; exact isIntegral_zero
  · rw [e]
    exact h _ _ _ hn
private lemma tuneSlice {H:Hol Y} (ha:Apt q c H) (hq:0 ≤ q) (k:ℕ) :
    ∃ A:ℕ→ Matrix Y Y (PowerSeries qbar),
      (∀ s,Tame (q+2) (A s)) ∧
      (∀ s x y,X ^ k ∣ (A s - H.val) x y) ∧
      (∀ s,∃ d,Den (c * (k:ℝ) + 1) d ∧
        ∀ x y n,IsIntegral ℤ (d * coeff n (A s x y))) ∧
      ∀ x y n,Tendsto (fun s => inc (coeff n (A s x y))) atTop
        (𝓝 (inc (coeff n (H.val x y)))):= by
  let A s:= Matrix.of fun x y => mk fun n =>
    if n < k then coeff n (H.val x y) else tuned s (inc (coeff n (H.val x y)))
  refine ⟨A,fun s σ x y n => ?_,fun s x y => ?_,fun s => ?_,fun x y n => ?_⟩
  · simp only [A,of_apply,coeff_mk]
    split
    · exact (ha.tame σ x y n).trans (Real.exp_le_exp.mpr (by gcongr <;> linarith))
    · exact (tuned_small s (by positivity) (ha.tame inc x y n) σ).trans
        (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α:= ℝ) n]))
  · rw [X_pow_dvd_iff]
    intro n hn
    simp [A,hn]
  · obtain ⟨d,hd,h⟩:= ha.initial k
    refine ⟨d,hd,fun x y n => ?_⟩
    simp only [A,of_apply,coeff_mk]
    split
    · exact h _ _ _ ‹_›
    · exact hd.integral.mul (tuned_integral ..)
  · by_cases hn:n < k
    · simp [A,hn]
    · simpa [A,hn] using tuned_limit (inc (coeff n (H.val x y)))
lemma log_card_le {ι:Type*} [Fintype ι] {b:ℝ} (hb:0 ≤ b)
    (h:(Fintype.card ι:ℝ) ≤ exp b):Real.log (Fintype.card ι) ≤ b:= by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with e|e
  · rwa [e,Nat.cast_zero,Real.log_zero]
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr h
omit [DecidableEq Y] in
lemma JetPlan.fee_ge_one (hp:JetPlan p Y c q):1 ≤ fee p :=
  le_trans (by exact_mod_cast hp.m_pos) hp.m_ok
omit [DecidableEq Y] in
private lemma frame_size (hp:JetPlan p Y c q) (hn:n ≤ c * M p)
    {A:Samples L→ Matrix Y Y (PowerSeries qbar)} {q':ℝ}
    (hq:0 ≤ q') (hq':q' ≤ q+2)
    (h:∀ i,Tame q' (A i)) (σ:qbar →+* ℂ) :
    MatSmall (fee p) ((frame (aMask p Y) n A).map σ):= by
  intro u v
  rw [map_apply,frame,jetMat_apply]
  split
  · have:(↑((u.2:ℕ) - v.2):ℝ) ≤ c * (M p:ℝ):= by
      exact_mod_cast (Nat.sub_le ..).trans (u.2.isLt.le.trans hn)
    refine (rep_series_bound hp.clock σ A hq (fun i => h i σ) _ _ _).trans
      (Real.exp_le_exp.mpr (le_trans ?_ hp.loglog))
    gcongr
    exact hq.trans hq'
  · rw [map_zero,norm_zero]; positivity
public abbrev Local (p:Pace L) (Y:Type) (n:ℕ):= Clk p Y × Fin n
public structure Okay (W:Matrix (Local p Y n) (Local p Y n) ℂ):Prop where
  small:MatSmall (3 * fee p) W
  filtered (u v):Clock.Filtered (allowance p) (cut W u v)
public structure Patch (T:Matrix (Local p Y n) (Local p Y n) qbar) where
  val:ℕ→ Matrix (Local p Y n) (Local p Y n) qbar
  paid (s):Paid (fee p) (val s)
  limit:Tendsto (fun s => (val s).map inc) atTop (𝓝 (T.map inc))
  left (s) (σ:qbar →+* ℂ):∃ W,Okay W ∧ (val s).map σ = W * T.map σ
  right (s) (σ:qbar →+* ℂ):∃ W,Okay W ∧ (val s).map σ = T.map σ * W
private lemma okay_of_mul (hp:JetPlan p Y c q) (hn:n ≤ c * M p)
    {A B:Samples L→ Matrix Y Y (PowerSeries qbar)} {σ:qbar →+* ℂ}
    (ha:MatSmall (fee p) ((frame (aMask p Y) n A).map σ))
    (hb:MatSmall (fee p) ((frame (aMask p Y) n B).map σ))
    (h:∀ i x y,X ^ retain p i ∣ (A i * B i - 1) x y) :
    Okay ((frame (aMask p Y) n (A * B)).map σ) where
  small:= by
    rw [frame_mul,Matrix.map_mul]
    have hl:Real.log (Fintype.card (Local p Y n)) ≤ fee p:= by
      apply le_trans _ hp.m_ok
      apply log_card_le (by positivity)
      simp only [Local,Clk,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _))
        hp.slots
    refine (ha.mul hb).mono ?_
    unfold Local Clk at hl
    linarith only [hl]
  filtered u v :=
    (frame_filtered _ n (A * B) (retain_pos p) h
      (fun i => (Nat.div_le_div_right hn).trans (hp.order i)) u v).map σ
private lemma patch_of_apt (hp:JetPlan p Y c q) (hn:n ≤ c * M p)
    {H:Hol Y} (ha:Apt q c H) :
    Nonempty (Patch (frame (aMask p Y) n (fun _ => H.val))):= by
  let T:Samples L→ Matrix Y Y (PowerSeries qbar):= fun _ => H.val
  let B:Samples L→ Matrix Y Y (PowerSeries qbar):= fun _ => (H⁻¹).val
  have tb (i):T i * B i = 1:= H.val_inv
  have bt (i):B i * T i = 1:= H.inv_val
  have tb':T * B = 1:= funext tb
  have bt':B * T = 1:= funext bt
  change Nonempty (Patch (frame (aMask p Y) n T))
  choose D hD hdiv hcost hlim using fun i => tuneSlice ha hp.q_ok (retain p i)
  let A (s:ℕ) (i):= D i s
  have hA (s):= frame_size hp hn (A:= A s) (add_nonneg hp.q_ok (by norm_num)) le_rfl (fun i => hD i s)
  have hB:= frame_size hp hn (A:= B) hp.q_ok (le_add_of_nonneg_right (by norm_num))
    (fun _ => ha.inv)
  refine ⟨fun s => frame (aMask p Y) n (A s),fun s => ?_,?_,fun s σ => ?_,fun s σ => ?_⟩
  · exact (frame_paid _ _ _ _ (fun i => hcost i s)).mono hp.exact_cost
  · exact frame_tendsto _ _ inc hlim
  · refine ⟨_,okay_of_mul hp hn (hA s σ) (hB σ) ?_,?_⟩
    · intro i x y
      rw [←tb i,← sub_mul,Matrix.mul_apply]
      exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hdiv i s x j) _)
    · rw [←Matrix.map_mul,←frame_mul,mul_assoc,bt',mul_one]
  · refine ⟨_,okay_of_mul hp hn (hB σ) (hA s σ) ?_,?_⟩
    · intro i x y
      rw [←bt i,←mul_sub,Matrix.mul_apply]
      exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdiv i s j y) _)
    · rw [←Matrix.map_mul,←frame_mul,← mul_assoc,tb',one_mul]
theorem patchable [Gauge.ScalarCover.{0}] [NumberField t.K]
    (r:Repeat a b) (hh:Light t c h)
    (hp:JetPlan p Y c (loss t c)) (hn:n ≤ c * M p) :
    Nonempty (Patch (jetMat n (run (repTest (aMask p Y) r) h))):= by
  rw [run_repTest]
  rw [←Repeat.coe_liftGL,←frame]
  exact patch_of_apt hp hn ((apt_of_light hh).lift r hp.q_ok)
end OAT.CurvePeriods.Loop
end
end
end

-- CurvePeriods.Loop.Rectify
section
section
noncomputable section
namespace OAT.CurvePeriods.Loop
open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAT.MvPolynomialNorm
open Topology MatrixApprox
section Tune
variable {U V:Type*} {b e r:ℝ}
set_option maxHeartbeats 1600000 in
lemma lim_mul {W:Type*} [Fintype V] {A:Matrix U V ℂ} {B:Matrix V W ℂ}
    {X:ℕ→ Matrix U V ℂ} {Y:ℕ→ Matrix V W ℂ}
    (hX:Tendsto X atTop (𝓝 A)) (hY:Tendsto Y atTop (𝓝 B)) :
    Tendsto (fun s => X s * Y s) atTop (𝓝 (A * B)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A,B)).comp (hX.prodMk_nhds hY)
private lemma tuneMat {X:Matrix U V ℂ} (hb:0 ≤ b) (hX:MatSmall b X) :
    ∃ A:ℕ→ Matrix U V qbar,Tendsto (fun s => (A s).map inc) atTop (𝓝 X) ∧
      (∀ s,Paid 0 (A s)) ∧
      ∀ s (σ:qbar →+* ℂ),MatSmall (b + 2) ((A s).map σ) :=
  ⟨fun s => X.map (tuned s),
    tendsto_matrix_iff.mpr (fun u v => tuned_limit (X u v)),
    fun _ => Paid.integral (fun _ _ => tuned_integral ..),
    fun s σ u v => tuned_small s hb (hX u v) σ⟩
variable [Fintype U] [Fintype V]
private lemma tuneRank {X:Matrix U V ℂ} (hb:1 ≤ b)
    (hU:(Fintype.card U:ℝ) ≤ exp b)
    (hX:MatSmall (3*b) X) (hr:LowRank r X) :
    ∃ A:ℕ→ Matrix U V qbar,Tendsto (fun s => (A s).map inc) atTop (𝓝 X) ∧
      ∀ s,Paid 0 (A s) ∧ LowRank r (A s) ∧
        ∀ σ:qbar →+* ℂ,MatSmall (10*b) ((A s).map σ):= by
  obtain ⟨Y,Z,h,hY,hZ⟩:= factor_small (p:= Fin X.rank) hX (by simp)
  obtain ⟨D,hD,dD,hD'⟩:= tuneMat (by positivity) hY
  obtain ⟨E,hE,dE,hE'⟩:= tuneMat le_rfl hZ
  have hlog:Real.log (Fintype.card (Fin X.rank)) ≤ b:= by
    apply log_card_le (by positivity)
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr X.rank_le_card_height).trans hU
  refine ⟨fun s => D s * E s,?_,fun s =>
    ⟨((dD s).mul (dE s)).mono (by simp),(LowRank.mul ..).mono (by rwa [Fintype.card_fin]),
    fun σ => ?_⟩⟩
  · simpa only [Matrix.map_mul,h] using lim_mul hD hE
  · rw [Matrix.map_mul]
    exact ((hD' s σ).mul (hE' s σ)).mono (by linarith only [hlog,hb])
lemma correctRank {X:ℕ→ Matrix U V qbar} {C N:Matrix U V ℂ}
    (hb:1 ≤ b) (he:e ≤ b) (hU:(Fintype.card U:ℝ) ≤ exp b)
    (hX:Tendsto (fun s => (X s).map inc) atTop (𝓝 C))
    (hC:MatSmall b C) (hN:MatSmall b N) (h:Near r e C N) :
    ∃ s,∃ A:Matrix U V qbar,
      MatSmall (e+1) ((X s + A).map inc - N) ∧ Paid 0 A ∧ LowRank r A ∧
      ∀ σ:qbar →+* ℂ,MatSmall (10*b) (A.map σ):= by
  obtain ⟨R,hr,hE⟩:= h.symm
  have hR:MatSmall (3*b) R:= by
    rw [← sub_sub_cancel (N-C) R]
    exact ((hN.sub hC).sub hE).mono
      (by rw [max_self,max_eq_left (by linarith only [he])]; linarith only [hb])
  obtain ⟨A,lim,hA⟩:= tuneRank hb hU hR hr
  obtain ⟨s,hs⟩:= ((hX.add lim).eventually (Metric.ball_mem_nhds _ (Real.exp_pos e))).exists
  rw [dist_eq_norm] at hs
  refine ⟨s,A s,?_,hA s⟩
  rw [Matrix.map_add _ (map_add inc)]
  have:= (MatSmall.of_op hs.le).sub hE
  rwa [max_self,show ∀ Z,Z - (C + R) - (N - C - R) = Z - N by intro Z; abel] at this
end Tune
section Helpers
variable {U V W:Type*} (S:Type*) [DecidableEq S]
lemma paidLast {b:ℝ} {X:Matrix (U × V) (U × V) qbar} (hX:Paid b X) :
    Paid b (onLast S X):= by
  refine hX.transport _ (fun u v => ?_)
  rw [onLast_apply]; split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl
lemma paidSides {b:ℝ} {X:Matrix (U × V) (U × W) qbar} (hX:Paid b X) :
    Paid b (onSides S X):= by
  refine hX.transport _ (fun u v => ?_)
  rw [onSides_apply]; split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl
lemma smallLast {b:ℝ} {X:Matrix (U × V) (U × V) ℂ} (hX:MatSmall b X) :
    MatSmall b (onLast S X):= by
  intro u v
  rw [onLast_apply]; split
  · exact hX ..
  · rw [norm_zero]; positivity
lemma limLast {X:ℕ→ Matrix (U × V) (U × V) ℂ} {Y}
    (h:Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun s => onLast S (X s)) atTop (𝓝 (onLast S Y)):= by
  rw [tendsto_matrix_iff] at h ⊢
  intro u v
  simp only [onLast_apply]
  split
  · exact h ..
  · exact tendsto_const_nhds
lemma op_pay [Fintype U] [Fintype V] {a b c:ℝ} {X:Matrix U V ℂ}
    (hX:MatSmall a X) (hV:(Fintype.card V:ℝ) ≤ exp b) (h:b+a ≤ c) :
    ‖X‖ ≤ exp c :=
  hX.op.trans ((mul_le_mul_of_nonneg_right hV (Real.exp_pos a).le).trans
    (by rwa [←Real.exp_add,Real.exp_le_exp]))
lemma factorsLow {U V:Type} [Fintype U] [Fintype V]
    {X:Matrix U V ℂ} {r:ℝ} (h:LowRank r X):Factors r X :=
  ⟨Fin X.rank,inferInstance,by rwa [Fintype.card_fin],factor_rank X⟩
end Helpers
variable {ι Y:Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {L:ℕ} {p:Pace L}
public abbrev Nodes (p:Pace L) (ι Y:Type) [Fintype ι] [DecidableEq ι] (V n:ℕ) :=
  (Sheet ι V × Clk p Y) × Fin n
public abbrev Panel (p:Pace L) (ι Y:Type) [Fintype ι] [DecidableEq ι] (V n:ℕ) :=
  Matrix (Nodes p ι Y V (M p)) (Nodes p ι Y V n)
open Curves in
public def Menu (t:Transition ι) (w:Poly ι (Clk p Y))
    (V c n:ℕ) [NeZero V] (σ:GQ):Submodule ℂ (Panel p ι Y V n ℂ) :=
  Continuation.allowed (M p) n (simultaneous t σ V w ''
    {z | z ∈ t.moves σ ∧ IsSmall (cap L c) z})
public def dress {V n:ℕ} [NeZero V]
    (D:Matrix (Local p Y (M p)) (Local p Y (M p)) ℂ)
    (X:Panel p ι Y V n ℂ) (E:Matrix (Local p Y n) (Local p Y n) ℂ) :
    Panel p ι Y V n ℂ :=
  onLast (Sheet ι V) D * X * onLast (Sheet ι V) E
open Curves in
public structure Rect (t:Transition ι) (w:Poly ι (Clk p Y))
    (V c n:ℕ) [NeZero V] where
  ge:M p ≤ n
  mat:Panel p ι Y V n qbar
  paid:Paid (cost p) mat
  house (σ:GQ):t.valid σ→ ‖mat.map (emb σ)‖ ≤ exp (cost p)
  model:Panel p ι Y V n ℂ
  high:model ∈ Menu t w V c n 1
  fault :
    ‖Continuation.cut 0 model -
      simultaneous t 1 V w t.target ⊗ₖ (1:Matrix (Fin (M p)) (Fin (M p)) ℂ)‖ ≤
      exp (-5 * M p)
  precise:‖mat.map inc - model‖ ≤ noise p
  low (σ:GQ):t.valid σ →
    ∃ X ∈ Menu t w V c n σ,∃ D E Z,Okay D ∧ Okay E ∧
      Factors (exp (-200 * R L) * Fintype.card (Nodes p ι Y V (M p))) Z ∧
      ‖mat.map (emb σ) - (dress D X E + Z)‖ ≤ noise p
variable {t:Transition ι} {h h':Hol ι} {w:Poly ι (Clk p Y)}
variable {V c n:ℕ} [NeZero V] {q:ℝ}
public structure Patches (C:Panel p ι Y V n qbar) where
  val:ℕ→ Panel p ι Y V n qbar
  paid (s):Paid (3 * fee p) (val s)
  limit:Tendsto (fun s => (val s).map inc) atTop (𝓝 (C.map inc))
  dressed (s) (σ:GQ):∃ D E,Okay D ∧ Okay E ∧
    (val s).map (emb σ) = dress D (C.map (emb σ)) E
set_option maxHeartbeats 1600000 in
lemma patch_sandwich {F:Matrix (Sheet ι V × Fin (M p)) (Sheet ι V × Fin n) qbar}
    (hF:Paid (fee p) F) (a:Patch (jetMat (M p) (run w h'))) (b:Patch (jetMat n (run w h))) :
    Nonempty (Patches (sandwich w h h' F)):= by
  refine ⟨fun s => onLast (Sheet ι V) (a.val s) * onSides (Clk p Y) F * onLast (Sheet ι V) (b.val s),
    fun s => ?_,?_,fun s σ => ?_⟩
  · refine (((paidLast _ (a.paid s)).mul (paidSides _ hF)).mul (paidLast _ (b.paid s))).mono ?_
    exact le_of_eq (by ring)
  · simp only [sandwich,Matrix.map_mul,map_onLast]
    exact lim_mul (lim_mul (limLast _ a.limit) tendsto_const_nhds) (limLast _ b.limit)
  · obtain ⟨D,hD,eD⟩:= a.left s (emb σ)
    obtain ⟨E,hE,eE⟩:= b.right s (emb σ)
    exact ⟨D,E,hD,hE,by simp only [dress,sandwich,Matrix.map_mul,map_onLast,eD,eE,
      onLast_mul,Matrix.mul_assoc]⟩
omit [DecidableEq Y] in
lemma Schedule.card (hp:Schedule p ι Y V c q) (hn:n ≤ c * M p) :
    (Fintype.card (Nodes p ι Y V n):ℝ) ≤ exp (M p):= by
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _)).trans hp.volume
omit [DecidableEq Y] in
lemma Schedule.card' (hp:Schedule p ι Y V c q) (hn:n ≤ c * M p) :
    (Fintype.card (Nodes p ι Y V n):ℝ) ≤ exp (fee p) :=
  (hp.card hn).trans (Real.exp_le_exp.mpr hp.m_ok)
private def quota (p:Pace L) (ι Y:Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    (V:ℕ) [NeZero V]:ℝ :=
  Fintype.card (Nodes p ι Y V (M p)) / (rate L:ℝ)
open Curves in
private structure View (t:Transition ι) (w:Poly ι (Clk p Y)) (c:ℕ) (σ:GQ)
    (C:Panel p ι Y V n ℂ) where
  model:Panel p ι Y V n ℂ
  mem:model ∈ Menu t w V c n σ
  small:MatSmall (fee p) C
  bound:MatSmall (fee p) model
  near:Near (quota p ι Y V) (-((rate L:ℝ) * M p)) C model
  fault:σ = 1→ ‖Continuation.cut 0 model -
      simultaneous t σ V w t.target ⊗ₖ (1:Matrix (Fin (M p)) (Fin (M p)) ℂ)‖ ≤
      exp (-5 * M p)
private lemma view_sandwich (hp:Schedule p ι Y V c q)
    (hw:Test t.grade (probe p) w) (ht:t.delta = 0)
    (x:Realization t h h' 10 c V (rate L) (M p)) (σ:GQ) (hσ:t.valid σ) :
    Nonempty (View t w c σ ((sandwich w h h' x.F).map (emb σ))):= by
  obtain ⟨g,hg,hs,_,X,hX,hb,hf,hn⟩ :=
    x.model σ (probe_pos p) hp.probe_ok hw hσ hp.fast_enough le_rfl
  refine ⟨X,hX,hs.mono hp.cm_ok,hb.mono hp.cm_ok,?_,fun h1 => ?_⟩
  · rwa [quota,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  · rw [ht,map_zero,hg h1] at hf
    refine op_pay hf (hp.card (x.ge.trans x.le)) ?_
    push_cast
    linarith only [Nat.cast_nonneg (α:= ℝ) (M p)]
private lemma dressed_low (hp:Schedule p ι Y V c q)
    (hn:n ≤ c * M p) (hm:M p ≤ c * M p)
    {C A:Panel p ι Y V n ℂ} {σ:GQ} (x:View t w c σ C)
    {D E} (hD:Okay D) (hE:Okay E)
    (hA:MatSmall (10 * fee p) A) (hr:LowRank (quota p ι Y V) A) :
    ‖dress D C E + A‖ ≤ exp (cost p) ∧
    ∃ Z,Factors (exp (-200 * R L) * Fintype.card (Nodes p ι Y V (M p))) Z ∧
      ‖dress D C E + A - (dress D x.model E + Z)‖ ≤ noise p:= by
  have hf:= hp.fee_ge_one
  have hl:= smallLast (Sheet ι V) hD.small
  have hk:= smallLast (Sheet ι V) hE.small
  have hlog:= log_card_le (by positivity) (hp.card' hn)
  have hlog':= log_card_le (by positivity) (hp.card' hm)
  constructor
  · have hs:MatSmall (10 * fee p) (dress D C E) :=
      ((hl.mul x.small).mul hk).mono (by linarith only [hf,hlog,hlog'])
    exact op_pay (hs.add hA) (hp.card' hn)
      (by rw [max_self]; linarith only [hf,hp.covers])
  · obtain ⟨Z,hZ,herr⟩:= (x.near.mul_left hl).mul_right hk
    refine ⟨Z+A,(factorsLow (hZ.add hr)).mono ?_,?_⟩
    · apply le_trans _ (mul_le_mul_of_nonneg_right hp.rank (Nat.cast_nonneg _))
      exact le_of_eq (by unfold quota; ring)
    · rw [← add_assoc,add_sub_add_right_eq_sub,← sub_sub]
      apply le_trans _ hp.error
      exact op_pay herr (hp.card' hn) (by linarith only [hf,hlog,hlog'])
private lemma rectify' (hp:Schedule p ι Y V c q)
    (hn:n ≤ c * M p) (hm:M p ≤ n)
    {C:Panel p ι Y V n qbar} (y:Patches C) (h1:t.valid 1)
    (view:∀ σ,t.valid σ→ Nonempty (View t w c σ (C.map (emb σ)))) :
    Nonempty (Rect t w V c n):= by
  obtain ⟨x⟩:= view 1 h1
  have hf:= hp.fee_ge_one
  obtain ⟨s,A,hprec,hpay,hr,hA⟩:= correctRank hf
    (by exact (neg_nonpos.mpr (by positivity)).trans (by positivity))
    (hp.card' (hm.trans hn)) y.limit x.small x.bound x.near
  refine ⟨hm,y.val s + A,?_,?_,x.model,x.mem,x.fault rfl,?_,?_⟩
  · exact ((y.paid s).add hpay).mono (by linarith only [hf,hp.covers])
  · intro σ hσ
    obtain ⟨x⟩:= view σ hσ
    obtain ⟨D,E,hD,hE,he⟩:= y.dressed s σ
    rw [Matrix.map_add _ (map_add _),he]
    exact (dressed_low hp hn (hm.trans hn) x hD hE (hA _) (hr.map _)).1
  · apply le_trans _ hp.error
    exact op_pay hprec (hp.card' hn) (by linarith only [hf])
  · intro σ hσ
    obtain ⟨x⟩:= view σ hσ
    obtain ⟨D,E,hD,hE,he⟩:= y.dressed s σ
    obtain ⟨Z,hZ,herr⟩:= (dressed_low hp hn (hm.trans hn) x hD hE (hA (emb σ)) (hr.map _)).2
    rw [Matrix.map_add _ (map_add _),he]
    exact ⟨x.model,x.mem,D,E,Z,hD,hE,hZ,herr⟩
theorem rectify [Gauge.ScalarCover.{0}] [NumberField t.K] {b:Y→ ℕ}
    (r:Repeat t.grade b)
    (hp:Schedule p ι Y V c (loss t c)) (ht:t.delta = 0) (h1:t.valid 1)
    (hh:Light t c h) (hh':Light t c h')
    (x:Realization t h h' 10 c V (rate L) (M p)) :
    Nonempty (Rect t (repTest (aMask p Y) r) V c x.l):= by
  obtain ⟨a⟩:= patchable r hh' hp.toJetPlan (x.ge.trans x.le)
  obtain ⟨b'⟩:= patchable r hh hp.toJetPlan x.le
  have hF:Paid (fee p) x.F:= by
    obtain ⟨d,hd,hF⟩:= den_of_height _ ((add_le_add_left x.height 1).trans hp.arc_cost)
    exact ⟨d,hd,fun u v => hF (u,v)⟩
  obtain ⟨y⟩:= patch_sandwich hF a b'
  exact rectify' hp x.le x.ge y h1 (view_sandwich hp (test_repTest r hp.clock) ht x)
end OAT.CurvePeriods.Loop
end
end
end

-- CurvePeriods.Loop.Inflate
section
section
noncomputable section
namespace OAT.CurvePeriods.Loop
open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAT.MvPolynomialNorm
open Curves
lemma copies {G S:Type} [Group G] [Finite S]
    (f:G →* Equiv.Perm S) (hf:∀ s,Function.Injective (fun g => f g s)) :
    ∃ (D:Type) (_:Fintype D) (e:S ≃ G × D),∀ g s,
      e (f g s) = (g * (e s).1,(e s).2):= by
  let:= MulAction.compHom S f
  let D:= Quotient (MulAction.orbitRel G S)
  let a:= Quotient.mk (MulAction.orbitRel G S)
  let F:G × D→ S:= fun p => p.1 • p.2.out
  have hF (g:G) (d:D):a (F (g,d)) = d :=
    Eq.trans (Quotient.sound ⟨g,rfl⟩) d.out_eq
  have hi:Function.Injective F:= by
    rintro ⟨g,d⟩ ⟨g',d'⟩ h
    have:d = d':= by rw [← hF g d,h,hF]
    subst d'
    exact Prod.ext (hf d.out h) rfl
  have hs:Function.Surjective F:= by
    intro s
    obtain ⟨g,hg⟩:= Quotient.exact (a s).out_eq.symm
    exact ⟨(g,a s),hg⟩
  let e:= Equiv.ofBijective F ⟨hi,hs⟩
  refine ⟨D,Fintype.ofFinite D,e.symm,fun g s => ?_⟩
  obtain ⟨⟨u,d⟩,rfl⟩:= e.surjective s
  rw [e.symm_apply_apply,e.symm_apply_eq]
  exact (mul_smul g u d.out).symm
section Cells
variable {G J K L:Type}
public def fiberBlock (X:Matrix ((G × J) × K) ((G × J) × L) ℂ) (u v:G) :
    Matrix (J × K) (J × L) ℂ :=
  Matrix.of fun i j => X ((u,i.1),i.2) ((v,j.1),j.2)
public def cell (X:Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (u v:G) (k:K) (l:L):Matrix J J ℂ :=
  cut (fiberBlock X u v) k l
lemma cell_tensor (X:Matrix (G × J) (G × J) ℂ) (B:Matrix K L ℂ) (u v:G) (k l) :
    cell (X ⊗ₖ B) u v k l = B k l • X.prodBlock u v :=
  Matrix.ext fun _ _ => mul_comm _ _
variable [Fintype G] [Fintype J] [DecidableEq G]
lemma fiberBlock_left [Fintype K] (X:Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (D:Matrix (J × K) (J × K) ℂ) (u v) :
    fiberBlock (onLast G D * X) u v = D * fiberBlock X u v:= by
  ext
  simp [fiberBlock,Matrix.mul_apply,onLast_apply,Fintype.sum_prod_type]
lemma fiberBlock_right [Fintype L] (X:Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (E:Matrix (J × L) (J × L) ℂ) (u v) :
    fiberBlock (X * onLast G E) u v = fiberBlock X u v * E:= by
  ext
  simp [fiberBlock,Matrix.mul_apply,onLast_apply,Fintype.sum_prod_type]
end Cells
variable {ι Y S D:Type} [Fintype ι] [DecidableEq ι]
variable {L V n:ℕ} {p:Pace L}
public def rearrange (p:Pace L) (Y:Type) (e:S ≃ Sheet ι V × D) :
    State p Y S ≃ Nodes p ι Y V (M p) × D where
  toFun:= fun (j,s,k) => ((((e s).1,j),k),(e s).2)
  invFun:= fun (((u,j),k),d) => (j,e.symm (u,d),k)
  left_inv x:= by simp
  right_inv x:= by simp
variable (e:S ≃ Sheet ι V × D) [DecidableEq D]
section Inflate
variable {R:Type} [CommRing R]
public def spread (X:Panel p ι Y V (M p) R) :
    Matrix (State p Y S) (State p Y S) R :=
  (X ⊗ₖ (1:Matrix D D R)).submatrix (rearrange p Y e) (rearrange p Y e)
public def inflate (hn:M p ≤ n) (X:Panel p ι Y V n R) :
    Matrix (State p Y S) (State p Y S) R :=
  spread e (X.submatrix id (Prod.map id (Fin.castLE hn)))
lemma spread_apply (X:Panel p ι Y V (M p) R) (x y:State p Y S) :
    spread e X x y =
      if (e x.2.1).2 = (e y.2.1).2 then
        X (((e x.2.1).1,x.1),x.2.2) (((e y.2.1).1,y.1),y.2.2)
      else 0:= by
  simp [spread,one_apply,rearrange]
lemma spread_sub (X Y':Panel p ι Y V (M p) R) :
    spread e (X - Y') = spread e X - spread e Y':= by
  ext; simp only [Matrix.sub_apply,spread_apply]; split <;> simp
variable (hn:M p ≤ n)
lemma inflate_sub (X Y':Panel p ι Y V n R) :
    inflate e hn (X - Y') = inflate e hn X - inflate e hn Y' :=
  spread_sub ..
lemma inflate_add (X Y':Panel p ι Y V n R) :
    inflate e hn (X + Y') = inflate e hn X + inflate e hn Y':= by
  rw [← sub_eq_iff_eq_add,← inflate_sub,add_sub_cancel_right]
lemma map_inflate {T:Type} [CommRing T] (X:Panel p ι Y V n R) (σ:R →+* T) :
    (inflate e hn X).map σ = inflate e hn (X.map σ):= by
  ext; simp [inflate,spread_apply,apply_ite σ]
lemma cut_inflate (X:Panel p ι Y V n ℂ) (u v) :
    cut (inflate e hn X) u v =
      if (e u.1).2 = (e v.1).2 then
        cell X (e u.1).1 (e v.1).1 u.2 (Fin.castLE hn v.2)
      else 0:= by
  ext; simp only [cut_apply,inflate,spread_apply]
  split <;> rfl
lemma paid_inflate {X:Panel p ι Y V n qbar} {a} (h:Paid a X) :
    Paid a (inflate e hn X):= by
  refine h.transport _ (fun x y => ?_)
  rw [inflate,spread_apply]
  split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl
variable [NeZero V] [Fintype Y]
lemma inflate_eq [DecidableEq Y] (X:Panel p ι Y V n ℂ) :
    inflate e hn X = spread e (Continuation.cut 0 X):= by
  unfold inflate
  congr 1
  ext x y
  rw [Continuation.cut,Matrix.mul_apply,Finset.sum_eq_single_of_mem
    (y.1,Fin.castLE hn y.2) (Finset.mem_univ _)]
  · simp [translateMat_zero_apply,Prod.map]
  · intro z _ hz
    rw [kroneckerMap_apply,translateMat_zero_apply,one_apply]
    split
    · rw [if_neg,mul_zero,mul_zero]
      exact fun h => hz (Prod.ext ‹_› (Fin.ext h))
    · rw [zero_mul,mul_zero]
variable [Fintype S] [Fintype D]
lemma norm_spread_le (X:Panel p ι Y V (M p) ℂ):‖spread e X‖ ≤ ‖X‖:= by
  rw [spread,opNorm_submatrix_equiv]
  exact (opNorm_kronecker_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le)
lemma norm_inflate_le (X:Panel p ι Y V n ℂ):‖inflate e hn X‖ ≤ ‖X‖ :=
  (norm_spread_le ..).trans (opNorm_submatrix_le _ _
    (Function.injective_id.prodMap (Fin.castLE_injective hn)))
lemma rank_inflate {X:Panel p ι Y V n R} {r}
    (h:Factors (r * Fintype.card (Nodes p ι Y V (M p))) X) :
    Factors (r * Fintype.card (State p Y S)) (inflate e hn X):= by
  rw [Fintype.card_congr (rearrange p Y e),Fintype.card_prod,Nat.cast_mul,←mul_assoc]
  exact ((h.submatrix ..).kronecker (Factors.rows _)).submatrix ..
end Inflate
variable [NeZero V] [Fintype Y] [DecidableEq Y]
variable {K:Type} [Field K] [NumberField K] {A:Arm K ι} {B:Arm K Y}
variable (i:RootI K) (v:InfinitePlace K) (g:GL ι ℤ) (r:ArmRepeat A B)
variable {f:GL Y (ZMod V) →* Equiv.Perm S}
private lemma run_lift (σ:GQ) (z:GL ι ℤ) :
    run (repTest (aMask p Y) r.toRepeat) (((A.transition i v g)).dR σ z) = action B (i.move v (emb σ)) p (r.liftGL z):= by
  rw [run_repTest,Arm.transition_dR,r.lift_cmp,r.lift_map]
  rfl
private lemma lift_step (σ:GQ) (z:GL ι ℤ) :
    r.liftGL (((A.transition i v g)).step σ V z) = step B v V (emb σ) (r.liftGL z):= by
  apply Units.ext
  rw [Repeat.coe_liftGL,Arm.transition_step,r.lift_orient,r.lift_map,step_val]
  rfl
private lemma lift_allowed {σ:GQ} {z:GL ι ℤ} {a:ℕ} (ha:1 ≤ a)
    (hz:z ∈ ((A.transition i v g)).moves σ) (hb:IsSmall a z):Allowed B a (r.liftGL z):= by
  refine ⟨r.lift_tri (A.loop_tri hz),fun x y => ?_⟩
  rw [Repeat.coe_liftGL]
  rcases r.entry x y with h|⟨u,s,h⟩
  · rw [h,one_apply]
    split
    · exact ha
    · exact Nat.zero_le _
  · rw [h]
    exact hb (false,u,s)
variable (he:∀ u s,e (f (r.liftGL u) s) = (u * (e s).1,(e s).2))
include he
omit [DecidableEq D] in
private lemma lift_move_iff (σ:GQ) (z:GL ι ℤ) (s t) :
    s = f (step B v V (emb σ) (r.liftGL z)) t ↔
      (e s).1 = ((A.transition i v g)).step σ V z * (e t).1 ∧ (e s).2 = (e t).2:= by
  rw [← e.injective.eq_iff,← lift_step i v g r,he,Prod.ext_iff]
omit [DecidableEq D] in
private lemma mem_cell {σ:GQ} {c:ℕ}
    {X:Panel p ι Y V n ℂ} (hX:X ∈ Menu (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n σ)
    {s t} (h:(e s).2 = (e t).2) (k l) :
    cell X (e s).1 (e t).1 k l ∈
      Submodule.span ℂ {M | ∃ z,Allowed B (cap L c) z ∧ s = f (step B v V (emb σ) z) t ∧
        M = action B (i.move v (emb σ)) p z}:= by
  induction hX using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha
  | mem X hm =>
    rcases hm with ⟨_,⟨z,⟨hz,hb⟩,rfl⟩,Z,rfl⟩
    rw [cell_tensor]
    apply Submodule.smul_mem
    by_cases hs:(e s).1 = ((A.transition i v g)).step σ V z * (e t).1
    · refine Submodule.subset_span ⟨_,lift_allowed i v g r (cap_pos ..) hz hb,
        (lift_move_iff e i v g r he ..).mpr ⟨hs,h⟩,?_⟩
      ext
      simp only [prodBlock_apply,simultaneous,of_apply,if_pos hs,run_lift]
    · have:(simultaneous (A.transition i v g) σ V (repTest (aMask p Y) r.toRepeat) z).prodBlock (e s).1 (e t).1 = 0:= by
        ext
        simp [simultaneous,hs]
      rw [this]
      exact Submodule.zero_mem _
variable {c:ℕ}
private lemma mem_high (hn:M p ≤ n)
    {X:Panel p ι Y V n ℂ} (hX:X ∈ Menu (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n 1) (s t) :
    cut (inflate e hn X) s t ∈ highSpace B v p f (cap L c) s.1 t.1:= by
  rw [cut_inflate]
  split
  next h =>
    simpa only [highSpace,emb_one,step_high,RootI.move_algebraMap] using
      mem_cell e i v g r he hX h s.2 (Fin.castLE hn t.2)
  next => exact Submodule.zero_mem _
private lemma mem_low (hn:M p ≤ n)
    {X:Panel p ι Y V n ℂ} {σ:GQ} (hX:X ∈ Menu (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n σ)
    {P Q} (hP:Okay P) (hQ:Okay Q) (s t) :
    cut (inflate e hn (dress P X Q)) s t ∈ lowSpace i B v p f (cap L c) (emb σ) s.1 t.1:= by
  rw [cut_inflate]
  split
  case isFalse => exact Submodule.zero_mem _
  rename_i h
  rw [cell,dress,fiberBlock_right,fiberBlock_left,cut_mul]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  rw [cut_mul,Matrix.sum_mul]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  rw [←cell]
  have hc:= mem_cell e i v g r he hX h k l
  generalize cell X (e s.1).1 (e t.1).1 k l = Z at hc ⊢
  induction hc using Submodule.span_induction with
  | zero => rw [mul_zero,zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add,add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [mul_smul_comm,smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem _ hm =>
    rcases hm with ⟨z,hz,hz',rfl⟩
    exact Submodule.subset_span ⟨z,hz,hz',_,_,hP.filtered ..,hQ.filtered ..,rfl⟩
variable [DecidableEq S]
private lemma spread_target :
    spread e (simultaneous (A.transition i v g) 1 V (repTest (aMask p Y) r.toRepeat) g ⊗ₖ (1:Matrix (Fin (M p)) (Fin (M p)) ℂ)) =
      target B v p f (r.liftGL g):= by
  ext ⟨x,s,k⟩ ⟨y,t,l⟩
  have hm:= lift_move_iff e i v g r he 1 g s t
  rw [emb_one,step_high] at hm
  simp only [spread_apply,target,kroneckerMap_apply,of_apply,hm,simultaneous,
    run_lift,emb_one,RootI.move_algebraMap]
  split_ifs <;> simp_all
omit he in
lemma all_house {U W:Type} [Fintype U] [Fintype W]
    {X:Matrix U W qbar} {b:ℝ}
    (h:∀ σ:qbar →+* ℂ,RootI.Good σ→ ‖X.map σ‖ ≤ b) (σ:qbar →+* ℂ) :
    ‖X.map σ‖ ≤ b:= by
  by_cases hσ:RootI.Good σ
  · exact h σ hσ
  · apply le_trans _ (h _ (RootI.good_conj hσ))
    apply opNorm_mono
    simp
variable [Fintype S]
private lemma gate_of_copies [Fintype D] (x:Rect (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n) :
    Nonempty (Gate i B v p f (r.liftGL g) (cap L c)):= by
  refine ⟨inflate e x.ge x.mat,paid_inflate e x.ge x.paid,?_,
    inflate e x.ge x.model,mem_high e i v g r he x.ge x.high,?_,?_,?_⟩
  · refine all_house (fun σ hσ => ?_)
    rw [map_inflate]
    exact (norm_inflate_le ..).trans (x.house (galOfEmbedding σ) hσ)
  · rw [inflate_eq,← spread_target e i v g r he,←spread_sub]
    exact (norm_spread_le ..).trans x.fault
  · rw [map_inflate,← inflate_sub]
    exact (norm_inflate_le ..).trans x.precise
  · intro σ hσ
    obtain ⟨X,hX,P,Q,Z,hP,hQ,hZ,herr⟩:= x.low (galOfEmbedding σ) hσ
    refine ⟨_,_,mem_low e i v g r he x.ge hX hP hQ,rank_inflate e x.ge hZ,?_⟩
    rw [map_inflate,← inflate_add,← inflate_sub]
    exact (norm_inflate_le ..).trans herr
omit he in
theorem gate_of_rect (hf:∀ s,Function.Injective (fun z => f z s))
    (x:Rect (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n) :
    Nonempty (Gate i B v p f (r.liftGL g) (cap L c)):= by
  obtain ⟨D',_,e',he'⟩:= copies (f.comp r.liftGL)
    (fun s => (hf s).comp r.liftGL_injective)
  classical
  exact gate_of_copies e' i v g r he' x
end OAT.CurvePeriods.Loop
end
end
end

-- CurvePeriods.Loop.Proof
section
section
noncomputable section
namespace OAT.CurvePeriods.Loop
open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAT.MvPolynomialNorm
private lemma ev_uniform {α:Type*} {l:Filter α} {V₀:ℕ}
    {P:α→ (V:ℕ)→ [NeZero V]→ Prop}
    (h:∀ (V:ℕ) [NeZero V],2 ≤ V→ V ≤ V₀→ ∀ᶠ a in l,P a V) :
    ∀ᶠ a in l,∀ (V:ℕ) [NeZero V],2 ≤ V→ V ≤ V₀→ P a V:= by
  let s:= Set.Icc 2 V₀
  let nz (v:s):NeZero v.val:= ⟨ne_of_gt (lt_of_lt_of_le (by decide) v.property.1)⟩
  filter_upwards [eventually_all.mpr (fun v:s => @h v (nz v) v.property.1 v.property.2)] with a ha
  exact fun V _ hV h₀ => ha ⟨V,hV,h₀⟩
theorem ArcLeGate.assemblyStep [Gauge.ScalarCover.{0}]:ArcLeGate:= by
  intro K _ _ i ι _ _ A hA v g hg Y _ _ B r
  let t:= A.transition i v g
  have harc:Arc.Available t False:= hA hg
  obtain ⟨c,h,h',hc,hh,hh',arc⟩:= harc 10
  refine ⟨1000 * c,?_⟩
  filter_upwards [scheduled ι Y hc (loss_nonneg t c)] with L hL
  apply ev_uniform
  intro V _ hV h₀
  obtain ⟨b,_,hb⟩:= arc hV hL.1
  filter_upwards [hL.2 V h₀,(tendsto_M L).eventually_ge_atTop b] with p hp hm
  intro S _ _ f hf
  obtain ⟨x⟩:= hb ((Nat.le_mul_of_pos_right _ (probe_pos p)).trans hp.probe_ok) hm
  obtain ⟨y⟩:= rectify r.toRepeat hp rfl RootI.good_algebraMap hh hh' x
  rw [← cap_eq]
  exact gate_of_rect i v g r hf y
end OAT.CurvePeriods.Loop
end
end
end


namespace OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  OAT.CurvePeriods.Seed.Results

def H2 : Prop :=
  OAT.CurvePeriods.Boost.Results

def H3 : Prop :=
  OAT.CurvePeriods.Bridge.SwapToBridge

def H4 : Prop :=
  OAT.CurvePeriods.Bridge.KeyFromSwap →
  OAT.CurvePeriods.GateKeyFromArm

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro seed boost bridge swap mult sc
  have down := @OAT.CurvePeriods.Bridge.KeyFromBridge.assemblyStep mult boost seed
  exact ⟨swap (@OAT.CurvePeriods.Bridge.KeyFromSwap.assemblyStep down bridge),
    @OAT.CurvePeriods.Loop.ArcLeGate.assemblyStep sc⟩

end OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
