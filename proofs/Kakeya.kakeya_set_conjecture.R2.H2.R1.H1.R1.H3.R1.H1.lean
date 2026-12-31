import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
import Mathlib

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
/- 下列兼容引理由 Mathlib d13f23b7 中的相应引理改写。Apache-2.0。 -/
section
open Function Module Set
open scoped Manifold ContDiff
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
lemma HasCompactSupport.exists_bound_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  grw [hA i y, ← le_max_right]
  exact Finset.le_sup' A (by grind)


variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} [CompleteSpace 𝕜]
theorem contDiffWithinAt_clm_apply {f : D → E →L[𝕜] F} {s : Set D} {x : D} [FiniteDimensional 𝕜 E] :
    ContDiffWithinAt 𝕜 n f s x ↔ ∀ y, ContDiffWithinAt 𝕜 n (fun x ↦ f x y) s x := by
  refine ⟨fun h y => h.clm_apply contDiffWithinAt_const, fun h => ?_⟩
  let d := finrank 𝕜 E
  have hd : d = finrank 𝕜 (Fin d → 𝕜) := (finrank_fin_fun 𝕜).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.comp_contDiffWithinAt (contDiffWithinAt_pi.mpr fun i ↦ h _)

end
section
open Function Set
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ∞}
theorem exists_contDiff_support_eq_eq_one_iff {s t : Set E} (hs : IsOpen s) (ht : IsClosed t)
    (h : t ⊆ s) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, E)) (n := n) hs ht h
end
section
open Matrix
lemma Matrix.IsHermitian.star_dotProduct_mulVec_comm {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (x y : n → ℂ) :
    star (star x ⬝ᵥ A *ᵥ y) = star y ⬝ᵥ A *ᵥ x := by
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
lemma Matrix.IsSymm.dotProduct_mulVec_comm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {x y : n → ℝ} :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
end
@[simp] lemma smooth1 : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top)
@[simp] lemma smooth2 : (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
@[simp] lemma smooth3 : (3 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤ ⊤ from le_top)
@[simp] lemma smooth4 : (4 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (4 : ℕ∞) ≤ ⊤ from le_top)
@[simp] lemma smooth5 : (5 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact WithTop.coe_le_coe.mpr (show (5 : ℕ∞) ≤ ⊤ from le_top)
open scoped Quaternion
open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1
@[simp] lemma smoothFinite (q : ℕ) : (q : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (show (q : ℕ∞) ≤ ⊤ from le_top)

section
namespace KAB
open Matrix
def q2k (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
theorem qh3 (p q : Quaternion ℝ) :
    q2k (p + q) = q2k p + q2k q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k] <;> ring
theorem qh4 : q2k 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k]
theorem qoX : q2k 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k]
theorem qoY (p q : Quaternion ℝ) :
    q2k (p * q) = q2k p * q2k q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [q2k, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
def qoZ : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := q2k
  map_zero' := qh4
  map_one' := qoX
  map_add' := qh3
  map_mul' := qoY
theorem qwn (q : Quaternion ℝ) :
    q2k (star q) = (q2k q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k]
theorem qMd : Function.Injective q2k := by
  intro p q h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have hr := congrArg Complex.re h00
  have hi := congrArg Complex.im h00
  have hj := congrArg Complex.re h01
  have hk := congrArg Complex.im h01
  exact Quaternion.ext p q hr hi hj hk
def q8 {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    Matrix (m × Fin 2) (n × Fin 2) ℂ :=
  fun i j => q2k (A i.1 j.1) i.2 j.2
theorem q5Y {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    q8 (A + B) = q8 A + q8 B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (qh3 (A i j) (B i j))
theorem qdQ {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    q8 Aᴴ = (q8 A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (qwn (A j i))
theorem qwo {m n : Type*} :
    Function.Injective (q8 : Matrix m n (Quaternion ℝ) → _) := by
  intro A B h
  funext i j
  apply qMd
  ext a b
  exact congrArg (fun M : Matrix (m × Fin 2) (n × Fin 2) ℂ => M (i, a) (j, b)) h
theorem q7c {m n p : Type*} [Fintype n]
    (A : Matrix m n (Quaternion ℝ)) (B : Matrix n p (Quaternion ℝ)) :
    q8 (A * B) = q8 A * q8 B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change qoZ (∑ k, A i k * B k j) a b =
    ∑ k : n × Fin 2, q2k (A i k.1) a k.2 * q2k (B k.1 j) k.2 b
  simp only [map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl
theorem qdR {n : Type*} {A : Matrix n n (Quaternion ℝ)}
    (hA : A.IsHermitian) : (q8 A).IsHermitian := by
  rw [Matrix.IsHermitian, ← qdQ, hA]
def q6W : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def q86 (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  q2k q * q6W
theorem qMe (q : Quaternion ℝ) :
    q86 (star q) = -(q86 q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [q86, q2k, q6W, Matrix.mul_apply,
      Fin.sum_univ_two]
def q3W {n : Type*} (A : Matrix n n (Quaternion ℝ)) :
    Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  fun i j => q86 (A i.1 j.1) i.2 j.2
noncomputable def q3G (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))
noncomputable def qa (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (q3G n (q3W A)).re
theorem qMf (n : ℕ) (c : ℂ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    q3G n (c • M) = c ^ n * q3G n M := by
  unfold q3G
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_left_comm _ (c ^ n)]
  rw [← Finset.mul_sum]
  ring
theorem qp0 (c : ℝ) (q : Quaternion ℝ) :
    q86 (c • q) = (c : ℂ) • q86 q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [q86, q2k, q6W, Matrix.mul_apply,
      Fin.sum_univ_two]
theorem qh5 (n : ℕ) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qa n (c • A) = c ^ n * qa n A := by
  have h : q3W (c • A) = (c : ℂ) • q3W A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
      (qp0 c (A i j))
  unfold qa
  rw [h, qMf, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
def qMg {I : Type*} [Fintype I] (M : Matrix I I ℂ) :
    MultilinearMap ℂ (fun _ : Fin 2 => I → ℂ) ℂ :=
  MultilinearMap.mk' (fun v => v 0 ⬝ᵥ (M *ᵥ v 1))
    (by
      intro v i x y
      fin_cases i <;>
        simp [Function.update, add_dotProduct, dotProduct_add, Matrix.mulVec_add])
    (by
      intro v i c x
      fin_cases i <;>
        simp [Function.update, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul])
def qwp (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    MultilinearMap ℂ (fun _ : Fin n × Fin 2 => (Fin n × Fin 2) → ℂ) ℂ :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compMultilinearMap
    (fun _ => qMg M)).domDomCongr (Equiv.sigmaEquivProd (Fin n) (Fin 2)))
theorem qMh (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    qwp n M v = ∏ i : Fin n, v (i, 0) ⬝ᵥ (M *ᵥ v (i, 1)) := by
  rfl
noncomputable def qkv (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ • (qwp n M).alternatization
theorem qwq (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    qkv n M v =
      q3G n (of fun i j => v i ⬝ᵥ (M *ᵥ v j)) := by
  simp only [qkv, AlternatingMap.smul_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    qMh, q3G, of_apply, smul_eq_mul,
    Units.smul_def, zsmul_eq_mul]
theorem qMi (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    qkv n M (Pi.basisFun ℂ (Fin n × Fin 2)) = q3G n M := by
  rw [qwq]
  congr 1
  ext i j
  simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
theorem qMj (n : ℕ)
    (M B : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    q3G n (B * M * Bᵀ) = B.det * q3G n M := by
  have hb : (of fun i j => B i ⬝ᵥ (M *ᵥ B j)) = B * M * Bᵀ := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have ht := (qkv n M).eq_smul_basis_det
    (Pi.basisFun ℂ (Fin n × Fin 2))
  have he := congrArg (fun f : AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) =>
    f (fun i j => B i j)) ht
  rw [AlternatingMap.smul_apply, qMi, Pi.basisFun_det_apply,
    qwq, hb] at he
  change q3G n (B * M * Bᵀ) = q3G n M * B.det at he
  exact he.trans (mul_comm _ _)
def q87 (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  of fun i j => if i.1 = j.1 then q6W i.2 j.2 else 0
theorem qkw (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q8 A * q87 n = q3W A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, q8, q87,
    q3W, q86, mul_ite]
theorem qwr (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q87 n * (q8 A)ᵀ = q8 Aᴴ * q87 n := by
  rw [qkw]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, q87, of_apply,
    Matrix.transpose_apply, q8, q3W, Matrix.conjTranspose_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (q6W * (q2k (A j i))ᵀ) a b =
    q86 (star (A j i)) a b
  rw [qMe, q86, Matrix.transpose_mul]
  have hj : (q6W)ᵀ = -q6W := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q6W]
  rw [hj, Matrix.neg_mul, neg_neg]
theorem qMk (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q3W (B * A * Bᴴ) =
      q8 B * q3W A * (q8 B)ᵀ := by
  rw [← qkw, q7c, q7c]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← qwr]
  rw [← qkw n A]
  simp only [Matrix.mul_assoc]
theorem qMl (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q3G n (q3W (B * A * Bᴴ)) =
      (q8 B).det * q3G n (q3W A) := by
  rw [qMk, qMj]
theorem qMm (n : ℕ) : (q87 n).det = 1 := by
  have hk : q87 n =
      Matrix.kronecker (1 : Matrix (Fin n) (Fin n) ℂ) q6W := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [q87, Matrix.one_apply, ite_mul]
  rw [hk]
  change (Matrix.kroneckerMap (fun x y : ℂ => x * y)
    (1 : Matrix (Fin n) (Fin n) ℂ) q6W).det = 1
  have hd := Matrix.det_kronecker (1 : Matrix (Fin n) (Fin n) ℂ) q6W
  have hj : q6W.det = 1 := by norm_num [q6W, Matrix.det_fin_two]
  simpa only [Matrix.det_one, hj, one_pow, mul_one] using hd
theorem qws (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (q8 A).det.im = 0 := by
  have h := congrArg Matrix.det (qwr n A)
  rw [Matrix.det_mul, Matrix.det_mul, qdQ, Matrix.det_conjTranspose,
    Matrix.det_transpose, qMm, one_mul, mul_one] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith
theorem qdS (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qa n (B * A * Bᴴ) = (q8 B).det.re * qa n A := by
  unfold qa
  rw [qMl, Complex.mul_re, qws,
    zero_mul, sub_zero]
end KAB
end
section
namespace KAB
open Matrix
theorem qMo {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (f g : I → R)
    (hg : ∀ i j, i ≠ j → g i = 0 ∨ g j = 0) (t : R) :
    (∏ i, (f i + t * g i)) =
      (∏ i, f i) + t * ((∏ i, (f i + g i)) - ∏ i, f i) := by
  classical
  by_cases hz : ∀ i, g i = 0
  · simp [hz]
  · obtain ⟨k, hk⟩ := not_forall.mp hz
    have hzero (i : I) (hi : i ≠ k) : g i = 0 := (hg i k hi).resolve_right hk
    have hp (s : R) : (∏ i, (f i + s * g i)) =
        (f k + s * g k) * ∏ i ∈ Finset.univ.erase k, f i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [hzero i (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
    have hbase : (∏ i, f i) = f k * ∏ i ∈ Finset.univ.erase k, f i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hone := hp 1
    simp only [one_mul] at hone
    rw [hp, hone, hbase]
    ring
def qab (n : ℕ) (k : Fin n) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun i j => if i = (k, 0) ∧ j = (k, 1) then 1
    else if i = (k, 1) ∧ j = (k, 0) then -1 else 0
theorem qwt (n : ℕ) (k : Fin n)
    (i j : Fin n × Fin 2) (h : qab n k i j ≠ 0) :
    i = (k, 0) ∨ j = (k, 0) := by
  by_contra hh
  simp only [not_or] at hh
  simp [qab, hh.1, hh.2] at h
theorem qwu (n : ℕ) (k : Fin n)
    (σ : Equiv.Perm (Fin n × Fin 2)) (i j : Fin n) (hij : i ≠ j) :
    qab n k (σ (i, 0)) (σ (i, 1)) = 0 ∨
      qab n k (σ (j, 0)) (σ (j, 1)) = 0 := by
  by_contra hh
  simp only [not_or] at hh
  have hi := qwt n k _ _ hh.1
  have hj := qwt n k _ _ hh.2
  rcases hi with hi | hi <;> rcases hj with hj | hj
  all_goals
    have he := σ.injective (hi.trans hj.symm)
    exact hij (congrArg Prod.fst he)
theorem qMp (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (k : Fin n) (t : ℂ) :
    q3G n (M + t • qab n k) =
      q3G n M + t * (q3G n (M + qab n k) - q3G n M) := by
  unfold q3G
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [qMo _ _ (qwu n k _)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm _ t]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring
noncomputable def q2v (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j => if i = k ∧ j = k then 1 else 0
theorem qp2 (n : ℕ) (k : Fin n) :
    q3W (q2v n k) = qab n k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    fin_cases a <;> fin_cases b <;>
    simp [q2v, qab, q3W, q86,
      q2k, q6W, Matrix.mul_apply, Fin.sum_univ_two, hi, hj] <;> rfl
theorem qp3 {I : Type*} (A B : Matrix I I (Quaternion ℝ)) :
    q3W (A + B) = q3W A + q3W B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change ((q2k (A i j + B i j)) * q6W) a b = _
  rw [qh3, Matrix.add_mul]
  rfl
theorem qp4 {I : Type*} (A : Matrix I I (Quaternion ℝ)) (s : ℝ) :
    q3W (s • A) = (s : ℂ) • q3W A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (qp0 s (A i j))
theorem qp5 (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (k : Fin n) (t : ℝ) :
    qa n (A + t • q2v n k) =
      qa n A + t * (qa n (A + q2v n k) - qa n A) := by
  unfold qa
  rw [qp3, qp4, qp2,
    qMp]
  rw [qp3, qp2]
  simp
theorem qMs (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => qa n (A + s • q2v n k))
      (qa n (A + q2v n k) - qa n A) t := by
  have hf : (fun s : ℝ => qa n (A + s • q2v n k)) =
      fun s => qa n A + s *
        (qa n (A + q2v n k) - qa n A) := by
    funext s
    exact qp5 n A k s
  rw [hf]
  convert! ((hasDerivAt_id t).mul_const
    (qa n (A + q2v n k) - qa n A)).const_add
      (qa n A) using 1
  simp
end KAB
end
section
namespace KAB
open Matrix
noncomputable def q6i (n : ℕ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) *
        N (σ (i, 0)) (σ (i, 1))
theorem qMt (n : ℕ)
    (M : ℝ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => q3G n (M s)) (q6i n (M t) N) t := by
  unfold q3G q6i
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => h (σ (i, 0)) (σ (i, 1))))
theorem qMu (n : ℕ)
    (M N P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    q6i n M (N + P) =
      q6i n M N + q6i n M P := by
  simp [q6i, mul_add, Finset.sum_add_distrib]
theorem qMv (n : ℕ) (c : ℂ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    q6i n M (c • N) = c * q6i n M N := by
  have hg (a : ℂ) (f g : Fin n → ℂ) :
      a * (∑ i, f i * (c * g i)) = c * (a * ∑ i, f i * g i) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [q6i, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm c]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact hg _ _ _
def qMx (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := q86 q a b
  map_add' p q := by
    unfold q86
    rw [qh3, Matrix.add_mul]
    rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) (qp0 s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h
noncomputable def qkx (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (qMx a b).toContinuousLinearMap
noncomputable def qr (n : ℕ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (q6i n (q3W A) (q3W D)).re
theorem qbj (n : ℕ)
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    HasDerivAt (fun s => qa n (A s)) (qr n (A t) D) t := by
  have hsk : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => q3W (A s) i j) (q3W D i j) t := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact (qkx a b).hasFDerivAt.comp_hasDerivAt t (h i j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (qMt n (fun s => q3W (A s)) (q3W D) t hsk)
theorem qdT (n : ℕ)
    (A D E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qr n A (D + E) = qr n A D + qr n A E := by
  simp only [qr, qp3, qMu, Complex.add_re]
theorem q99 (n : ℕ) (c : ℝ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qr n A (c • D) = c * qr n A D := by
  simp only [qr, qp4, qMv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
end KAB
end
section
namespace KAB
open Matrix
def q8w (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : Equiv.Perm (Fin n × Fin 2) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 => τ) * Equiv.prodCongrRight ρ
theorem qMz (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) (i : Fin n) (a : Fin 2) :
    q8w n τ ρ (i, a) = (τ i, ρ i a) := by
  rfl
theorem qMA (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign (q8w n τ ρ) = ∏ i, Equiv.Perm.sign (ρ i) := by
  rw [q8w, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two, Int.units_mul_self, one_mul]
theorem qMB (n : ℕ) : Function.Injective
    (fun p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)) =>
      q8w n p.1 p.2) := by
  intro ⟨τ, ρ⟩ ⟨τ', ρ'⟩ h
  have ht : τ = τ' := by
    apply Equiv.ext
    intro i
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, 0)).1) h
  have hr : ρ = ρ' := by
    funext i
    apply Equiv.ext
    intro a
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, a)).2) h
  exact Prod.ext ht hr
def qh6 (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2)) : Prop :=
  ∀ i : Fin n, (σ (i, 0)).1 = (σ (i, 1)).1
theorem qMC (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : qh6 n (q8w n τ ρ) := by
  intro i
  rfl
theorem qMD (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2))
    (hσ : qh6 n σ) :
    ∃ (τ : Equiv.Perm (Fin n)) (ρ : Fin n → Equiv.Perm (Fin 2)),
      q8w n τ ρ = σ := by
  have hf (i : Fin n) (a : Fin 2) : (σ (i, a)).1 = (σ (i, 0)).1 := by
    fin_cases a
    · rfl
    · exact (hσ i).symm
  have hinj (i : Fin n) : Function.Injective (fun a : Fin 2 => (σ (i, a)).2) := by
    intro a b hab
    have he : σ (i, a) = σ (i, b) := Prod.ext ((hf i a).trans (hf i b).symm) hab
    exact congrArg Prod.snd (σ.injective he)
  let ρ : Fin n → Equiv.Perm (Fin 2) := fun i =>
    Equiv.ofBijective (fun a : Fin 2 => (σ (i, a)).2) ((Finite.injective_iff_bijective).mp (hinj i))
  have hτ : Function.Injective (fun i : Fin n => (σ (i, 0)).1) := by
    intro i j hij
    obtain ⟨b, hb⟩ := (ρ j).surjective ((σ (i, 0)).2)
    have he : σ (i, 0) = σ (j, b) := Prod.ext (hij.trans (hf j b).symm) hb.symm
    exact congrArg Prod.fst (σ.injective he)
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i : Fin n => (σ (i, 0)).1) ((Finite.injective_iff_bijective).mp hτ)
  refine ⟨τ, ρ, ?_⟩
  apply Equiv.ext
  rintro ⟨i, a⟩
  apply Prod.ext
  · exact (hf i a).symm
  · rfl
theorem qME (ρ : Equiv.Perm (Fin 2)) :
    q6W (ρ 0) (ρ 1) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
  have hs : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hu : ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hs, Fintype.card_perm]
  have hm : ρ ∈ ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) := by
    rw [hu]
    exact Finset.mem_univ ρ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;>
    simp [q6W, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
theorem qMF (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    ((Equiv.Perm.sign (q8w n τ ρ) : ℤ) : ℂ) *
      (∏ i : Fin n, q87 n
        (q8w n τ ρ (i, 0)) (q8w n τ ρ (i, 1))) = 1 := by
  simp only [qMz, q87, of_apply, ite_true,
    qME, qMA, Units.coe_prod, Int.cast_prod]
  rw [← Finset.prod_mul_distrib]
  have hunit (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    have hz : (u : ℤ) * (u : ℤ) = 1 := by
      simp
    exact_mod_cast hz
  simp [hunit]
theorem qMG (n : ℕ) : q3G n (q87 n) = 1 := by
  classical
  let term (σ : Equiv.Perm (Fin n × Fin 2)) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin n, q87 n (σ (i, 0)) (σ (i, 1))
  have hz (σ : Equiv.Perm (Fin n × Fin 2)) (hσ : ¬ qh6 n σ) : term σ = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hσ
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [q87, hi]
  have hsum : (∑ σ, term σ) =
      ∑ p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)),
        term (q8w n p.1 p.2) := by
    calc
      _ = ∑ σ ∈ Finset.univ.filter (qh6 n), term σ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ _ hσ
        apply hz
        simpa using hσ
      _ = _ := by
        symm
        refine Finset.sum_bij (fun p _ => q8w n p.1 p.2) ?_ ?_ ?_ ?_
        · intro p _
          simp [qMC]
        · intro p _ q _ hpq
          exact qMB n hpq
        · intro σ hσ
          have hp : qh6 n σ := (Finset.mem_filter.mp hσ).2
          obtain ⟨τ, ρ, h⟩ := qMD n σ hp
          exact ⟨(τ, ρ), Finset.mem_univ _, h⟩
        · intro p _
          rfl
  unfold q3G
  change (2 ^ n * (n.factorial : ℂ))⁻¹ * (∑ σ, term σ) = 1
  rw [hsum]
  have hterm (p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2))) :
      term (q8w n p.1 p.2) = 1 := qMF n p.1 p.2
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin]
  norm_num only [Nat.factorial_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
theorem q5Z (n : ℕ) :
    q8 (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [q8, Matrix.one_apply, qoX]
  · simp [q8, hij, qh4]
theorem qh7 (n : ℕ) :
    qa n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  unfold qa
  rw [← qkw, q5Z, Matrix.one_mul,
    qMG]
  rfl
theorem qMH (n : ℕ) (B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qa n (B * Bᴴ) = (q8 B).det.re := by
  simpa only [Matrix.mul_one, qh7, mul_one] using
    qdS n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) B
end KAB
end
section
namespace KAB
open Matrix
noncomputable def qky {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℂ) : ℂ :=
  ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i : I, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i
theorem qMI {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) (qky (M t) N) t := by
  simp only [Matrix.det_apply', qky]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h (σ i) i))
theorem qMJ {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I ℂ) : qky 1 N = N.trace := by
  classical
  have hex (σ : Equiv.Perm I) (hσ : σ ≠ 1) (i : I) :
      ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra h
    push Not at h
    apply hσ
    apply Equiv.ext
    intro j
    by_cases hj : j = i
    · subst j
      by_cases hi : σ i = i
      · exact hi
      · exact σ.injective (h (σ i) hi)
    · exact h j hj
  unfold qky
  rw [Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp [Matrix.trace, Matrix.one_apply]
  · intro σ _ hσ
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, hji, hj⟩ := hex σ hσ i
    have hp : (∏ l ∈ Finset.univ.erase i, (1 : Matrix I I ℂ) (σ l) l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      simp [hj]
    rw [hp, zero_mul]
  · simp
theorem qwv {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ) (hM : M t = 1)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) N.trace t := by
  have hd := qMI M N t h
  rw [hM, qMJ] at hd
  exact hd
theorem qww {I J K : Type*} [Fintype J]
    (A : ℝ → Matrix I J (Quaternion ℝ)) (B : ℝ → Matrix J K (Quaternion ℝ))
    (D : Matrix I J (Quaternion ℝ)) (E : Matrix J K (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hB : ∀ j k, HasDerivAt (fun s => B s j k) (E j k) t) :
    ∀ i k, HasDerivAt (fun s => (A s * B s) i k)
      ((D * B t + A t * E) i k) t := by
  intro i k
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hA i j).mul (hB j k))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using! h
def qwx : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ where
  toFun := star
  map_add' := star_add
  map_smul' s q := by
    ext <;> simp
noncomputable def qkz : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  qwx.toContinuousLinearMap
theorem qMK {I J : Type*}
    (A : ℝ → Matrix I J (Quaternion ℝ)) (D : Matrix I J (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    ∀ j i, HasDerivAt (fun s => (A s)ᴴ j i) (Dᴴ j i) t := by
  intro j i
  exact qkz.hasFDerivAt.comp_hasDerivAt t (hA i j)
theorem qwy (s : ℝ) (q : Quaternion ℝ) :
    q2k (s • q) = s • q2k q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2k]
theorem q49 {I J : Type*} (s : ℝ) (A : Matrix I J (Quaternion ℝ)) :
    q8 (s • A) = s • q8 A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (qwy s (A i j))
theorem q9a (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (q8 A).trace.re = 2 * ∑ i : Fin n, (A i i).re := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, q8, q2k,
    Finset.mul_sum, two_mul]
theorem qp6 (n : ℕ)
    (A E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qr n A (E * A + A * Eᴴ) =
      (q8 E).trace.re * qa n A := by
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s => 1 + s • E
  have hB0 : B 0 = 1 := by simp [B]
  have hB : ∀ i j, HasDerivAt (fun s => B s i j) (E i j) 0 := by
    intro i j
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j +
      s • E i j) (E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (E i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j) using 1
    simp
  have hBA : ∀ i j, HasDerivAt (fun s => (B s * A) i j) ((E * A) i j) 0 := by
    have h := qww B (fun _ => A) E 0 0 hB
      (fun i j => hasDerivAt_const 0 (A i j))
    simpa only [hB0, Matrix.mul_zero, add_zero] using h
  have hF : ∀ i j, HasDerivAt (fun s => (B s * A * (B s)ᴴ) i j)
      ((E * A + A * Eᴴ) i j) 0 := by
    have h := qww (fun s => B s * A) (fun s => (B s)ᴴ)
      (E * A) Eᴴ 0 hBA (qMK B E 0 hB)
    simpa only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using h
  have hm := qbj n (fun s => B s * A * (B s)ᴴ) (E * A + A * Eᴴ) 0 hF
  simp only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at hm
  have hCB (s : ℝ) : q8 (B s) = 1 + s • q8 E := by
    dsimp only [B]
    rw [q5Y, q5Z, q49]
  have hC : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => q8 (B s) i j) (q8 E i j) 0 := by
    intro i j
    simp only [hCB]
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j +
      s • q8 E i j) (q8 E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (q8 E i j)).const_add
      ((1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j) using 1
    simp
  have hd := qwv (fun s => q8 (B s)) (q8 E) 0
    (by rw [hB0, q5Z]) hC
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).mul_const (qa n A)
  have hf : (fun s => qa n (B s * A * (B s)ᴴ)) =
      fun s => (q8 (B s)).det.re * qa n A := by
    funext s
    exact qdS n A (B s)
  rw [hf] at hm
  exact hm.unique hr
theorem qcm {I J : Type*}
    (s : ℝ) (A : Matrix I J (Quaternion ℝ)) : (s • A)ᴴ = s • Aᴴ := by
  apply Matrix.ext
  intro i j
  exact qwx.map_smul s (A j i)
theorem qwz (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (∑ i, ((A * B) i i).re) = ∑ i, ((B * A) i i).re := by
  have h := congrArg Complex.re (Matrix.trace_mul_comm (q8 A) (q8 B))
  rw [← q7c, ← q7c, q9a, q9a] at h
  linarith
theorem qf7 (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAC : A * C = 1) (hCA : C * A = 1) :
    qr n A D = qa n A * ∑ i, ((C * D) i i).re := by
  have hAe : Aᴴ = A := hA
  have hDe : Dᴴ = D := hD
  have hCe : Cᴴ = C := by
    have hleft : Cᴴ * A = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hAe] using
        congrArg Matrix.conjTranspose hAC
    calc
      Cᴴ = Cᴴ * (A * C) := by rw [hAC, Matrix.mul_one]
      _ = (Cᴴ * A) * C := (Matrix.mul_assoc _ _ _).symm
      _ = C := by rw [hleft, Matrix.one_mul]
  let E : Matrix (Fin n) (Fin n) (Quaternion ℝ) := (1 / 2 : ℝ) • (D * C)
  have hEL : E * A = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hCA, Matrix.mul_one]
  have hER : A * Eᴴ = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [qcm, Matrix.conjTranspose_mul, hCe, hDe,
      Matrix.mul_smul, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  have hE : E * A + A * Eᴴ = D := by
    rw [hEL, hER, ← add_smul]
    norm_num
  have htrace : (q8 E).trace.re = ∑ i, ((C * D) i i).re := by
    rw [q9a]
    calc
      2 * ∑ i : Fin n, (E i i).re = 2 * ∑ i : Fin n, (1 / 2 : ℝ) * ((D * C) i i).re := rfl
      _ = ∑ i : Fin n, ((D * C) i i).re := by rw [← Finset.mul_sum]; ring
      _ = _ := qwz n D C
  have h := qp6 n A E
  rw [hE, htrace] at h
  exact h.trans (mul_comm _ _)
end KAB
end
section
namespace KAB
open Matrix
open scoped MatrixOrder ComplexOrder
theorem q51 {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : (q8 A).IsHermitian) : A.IsHermitian := by
  apply qwo
  rw [qdQ]
  exact hA
theorem qp7 {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1
theorem qf8 (n : ℕ)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosDef) (hAC : A * C = 1) :
    (q8 C).PosDef := by
  have h : q8 A * q8 C = 1 := by
    rw [← q7c, hAC, q5Z]
  rw [← Matrix.inv_eq_right_inv h]
  exact hA.inv
theorem qwA (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosDef) (hD : (q8 D).PosSemidef)
    (hAC : A * C = 1) (hCA : C * A = 1) (hdet : 0 ≤ qa n A) :
    0 ≤ qr n A D := by
  rw [qf7 n A D C (q51 hA.isHermitian)
    (q51 hD.isHermitian) hAC hCA]
  apply mul_nonneg hdet
  have hC := (qf8 n A C hA hAC).posSemidef
  have h := qp7 hC hD
  rw [← q7c, q9a] at h
  linarith
end KAB
end
section
namespace KAF
open scoped Matrix
noncomputable section
abbrev Q := Quaternion ℝ
def qZ {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) (a : m) : Q := ∑ α, ξ (a, α) • e α
def qW {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
  fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
def outer {m : Type*} (g : m → Q) : Matrix m m Q :=
  fun a b => g a * star (g b)
private theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → Q) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]
private theorem coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : Q) = ∑ i ∈ t, (f i : Q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, Quaternion.coe_add]
def q3 : Fin 4 → Q := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
lemma expandfourSlotsre (i : Fin 4) : (q3 i).re = if i = 0 then 1 else 0 := by
  fin_cases i <;> rfl
lemma expandfourSlotsimI (i : Fin 4) : (q3 i).imI = if i = 1 then 1 else 0 := by
  fin_cases i <;> rfl
lemma expandfourSlotsimJ (i : Fin 4) : (q3 i).imJ = if i = 2 then 1 else 0 := by
  fin_cases i <;> rfl
lemma expandfourSlotsimK (i : Fin 4) : (q3 i).imK = if i = 3 then 1 else 0 := by
  fin_cases i <;> rfl
theorem qML (α β : Fin 4) :
    (q3 α * star (q3 β)).re = if α = β then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_mul, Quaternion.imI_star, Quaternion.imJ_mul, Quaternion.imJ_star, Quaternion.imK_mul, Quaternion.imK_star, expandfourSlotsre, expandfourSlotsimI, expandfourSlotsimJ, expandfourSlotsimK] <;> norm_num <;> simp
theorem qkA {m : Type*} (ξ : m × Fin 4 → ℝ) (a : m) :
    qZ q3 ξ a = ⟨ξ (a, 0), ξ (a, 1), ξ (a, 2), ξ (a, 3)⟩ := by
  unfold qZ
  rw [Fin.sum_univ_four]
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul] <;> simp [q3]
theorem qkB {m : Type*} :
    Function.Injective (qZ (m := m) q3) := by
  intro ξ η h
  funext ⟨a, α⟩
  have ha := congrFun h a
  rw [qkA, qkA] at ha
  fin_cases α
  · exact congrArg (fun q : Q => q.re) ha
  · exact congrArg (fun q : Q => q.imI) ha
  · exact congrArg (fun q : Q => q.imJ) ha
  · exact congrArg (fun q : Q => q.imK) ha
theorem qMN {m s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (a : m) :
    (qW e H a a).re = ∑ α, H (a, α) (a, α) := by
  simp only [qW, re_sum, Quaternion.re_smul, smul_eq_mul, he]
  simp
theorem qcn {m : Type*} (g : m → Q) :
    (outer g).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp [Matrix.conjTranspose_apply, outer]
theorem qh8 {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    (qW e H).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, qW, star_sum,
    Quaternion.star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [hH.apply]
theorem qMO {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    Matrix.trace (qW e H) = ((Matrix.trace H : ℝ) : Q) := by
  have hd (a : m) : qW e H a a =
      ((∑ α, H (a, α) (a, α) : ℝ) : Q) := by
    have hh := (qh8 e H hH).apply a a
    rw [Quaternion.star_eq_self] at hh
    rw [hh, qMN e he]
  simp only [Matrix.trace, Matrix.diag, hd, Fintype.sum_prod_type]
  rw [coe_sum]
theorem qdU {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) :
    qW e (fun a b => ξ a * ξ b) = outer (qZ e ξ) := by
  apply Matrix.ext
  intro a b
  simp only [qW, outer, qZ, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]
theorem qMP {m s : Type*} [Fintype s] (e : s → Q)
    (ξ η : m × s → ℝ) :
    qW e (Matrix.of (fun a b => ξ a * η b)) =
      Matrix.of (fun a b => qZ e ξ a * star (qZ e η b)) := by
  apply Matrix.ext
  intro a b
  simp only [qW, Matrix.of_apply, qZ, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]
theorem qbk {m s : Type*} [Fintype s] (e : s → Q)
    (A B : Matrix (m × s) (m × s) ℝ) :
    qW e (A + B) = qW e A + qW e B := by
  apply Matrix.ext
  intro a b
  simp [qW, add_smul, Finset.sum_add_distrib]
theorem q9b {m s : Type*} [Fintype s] (e : s → Q)
    (A : Matrix (m × s) (m × s) ℝ) (c : ℝ) :
    qW e (c • A) = c • qW e A := by
  apply Matrix.ext
  intro a b
  simp [qW, Finset.smul_sum, mul_smul]
theorem qkC {m : Type*} [Fintype m] (g x : m → Q) (a : m) :
    (outer g *ᵥ x) a = g a * ∑ b, star (g b) * x b := by
  simp [Matrix.mulVec, dotProduct, outer, Finset.mul_sum, mul_assoc]
theorem qMQ {m : Type*} [Fintype m] (g x : m → Q) :
    ∑ a, star (x a) * (outer g *ᵥ x) a =
      star (∑ a, star (g a) * x a) * (∑ a, star (g a) * x a) := by
  simp only [qkC, star_sum, star_mul, star_star, Finset.sum_mul, mul_assoc]
theorem qwB {m : Type*} [Fintype m] (g x : m → Q) :
    0 ≤ (∑ a, star (x a) * (outer g *ᵥ x) a).re := by
  rw [qMQ]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  nlinarith [sq_nonneg (∑ a, star (g a) * x a).re,
    sq_nonneg (∑ a, star (g a) * x a).imI,
    sq_nonneg (∑ a, star (g a) * x a).imJ,
    sq_nonneg (∑ a, star (g a) * x a).imK]
end
end KAF
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAE
theorem qwC {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 := by
  have htaylor (x : ℝ) : taylorWithinEval f 2 univ a x =
      f a + (x - a) ^ 2 / 2 * deriv (deriv f) a := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ,
      hmax.deriv_eq_zero]
    ring_nf
    simp
  have hlim := (taylor_isLittleO_univ (x₀ := a) hf).tendsto_div_nhds_zero
  have hlim' : Tendsto (fun x ↦ (f x - f a) / (x - a) ^ 2)
      (𝓝[≠] a) (𝓝 (deriv (deriv f) a / 2)) := by
    have hadd := (hlim.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)).add_const
      (deriv (deriv f) a / 2)
    simp only [zero_add] at hadd
    apply hadd.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
    rw [htaylor]
    field_simp
    ring
  have hle : ∀ᶠ x in 𝓝[≠] a, (f x - f a) / (x - a) ^ 2 ≤ 0 := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds] with x hx
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)
  have h := le_of_tendsto hlim' hle
  linarith
theorem qkE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) (v : E) :
    (fderiv ℝ (fderiv ℝ f) x v) v ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ f (x + t • v) v) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hline t)
  have hgd : deriv g = fun t ↦ fderiv ℝ f (x + t • v) v :=
    funext fun t ↦ (hg t).deriv
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsecond : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    have hh := hf'.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simpa [Function.comp_def] using HasDerivAt.clm_apply hh (hasDerivAt_const 0 v)
  have hgcont : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlinecont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hlinet : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hlinecont.tendsto 0
  have hmaxg : IsLocalMax g 0 := by
    change ∀ᶠ t in 𝓝 0, g t ≤ g 0
    simpa [g] using hlinet.eventually hmax
  have h := qwC hgcont hmaxg
  rw [hgd, hsecond.deriv] at h
  exact h
end KAE
end
end
section
noncomputable section
namespace KAE
open KAF
open scoped Matrix
abbrev q0 (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)
def qd {m s : ℕ} (i : Fin m × Fin s) : q0 m s :=
  EuclideanSpace.single i 1
def q5I {m s : ℕ} (f : q0 m s → ℝ) (x : q0 m s) :
    Fin m × Fin s → ℝ :=
  fun i ↦ fderiv ℝ f x (qd i)
def qT {m s : ℕ} (f : q0 m s → ℝ) (x : q0 m s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (qd i)) (qd j)
def q4 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : q0 m s → ℝ) (x : q0 m s) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  KAF.qW e (qT f x)
def q1g {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : q0 m s → ℝ) (x : q0 m s) : Fin m → Quaternion ℝ :=
  KAF.qZ e (q5I f x)
theorem qMZ {m s : ℕ} {f g : q0 m s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : q0 m s) :
    qT (fun y ↦ f y + c • g y) x = qT f x + c • qT g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  apply Matrix.ext
  intro i j
  simp only [qT]
  rw [hD, hD₂]
  simp only [qT, add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
theorem q5J {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : q0 m s → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : q0 m s) :
    q4 e (fun y ↦ f y + c • g y) x =
      q4 e f x + c • q4 e g x := by
  simp only [q4, qMZ hf hg, KAF.qbk, KAF.q9b]
theorem qbl {m s : ℕ} {f : q0 m s → ℝ}
    {x : q0 m s} (hf : ContDiffAt ℝ 2 f x) :
    (qT f x).IsSymm := by
  apply Matrix.ext
  intro i j
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (qd j) (qd i)
theorem q4r {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : q0 m s → ℝ} {x : q0 m s}
    (hf : ContDiffAt ℝ 2 f x) :
    (q4 e f x).IsHermitian :=
  KAF.qh8 e _ (qbl hf)
theorem qwD {m s : ℕ} (f : q0 m s → ℝ)
    (x : q0 m s) :
    Matrix.trace (qT f x) = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin m × Fin s) ℝ)]
  simp [Matrix.trace, Matrix.diag, qT, qd, iteratedFDeriv_two_apply]
theorem qp9 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {f : q0 m s → ℝ} {x : q0 m s}
    (hf : ContDiffAt ℝ 2 f x) :
    Matrix.trace (q4 e f x) =
      ((Laplacian.laplacian f x : ℝ) : Quaternion ℝ) := by
  rw [q4, KAF.qMO e he _ (qbl hf), qwD]
theorem qN0 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v w : E) : (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v) w =
      2 * inner ℝ v w := by
  rw [fderiv_norm_sq, fderiv_const_smul (innerSL ℝ).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, smul_apply]
  change (2 : ℕ) • (inner ℝ v w) = 2 * inner ℝ v w
  simp [two_smul, two_mul]
theorem qwE {m s : ℕ} (x : q0 m s) :
    qT (fun y : q0 m s ↦ ‖y‖ ^ 2) x =
      (2 : ℝ) • (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) := by
  ext i j
  simp [qT, qN0, qd,
    EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]
theorem qkF {m s : ℕ} (f : q0 m s → ℝ)
    (x v w : q0 m s) :
    (∑ i, ∑ j, v i * qT f x i j * w j) =
      (fderiv ℝ (fderiv ℝ f) x v) w := by
  have hv : (∑ i, v i • qd i) = v := by
    simpa [qd] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr v
  have hw : (∑ i, w i • qd i) = w := by
    simpa [qd] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr w
  symm
  calc
    (fderiv ℝ (fderiv ℝ f) x v) w =
        (fderiv ℝ (fderiv ℝ f) x (∑ i, v i • qd i))
          (∑ j, w j • qd j) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold qT
      ring
theorem qpb {m s : ℕ}
    {f : q0 m s → ℝ} {x : q0 m s}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    (-qT f x).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · exact (Matrix.isHermitian_iff_isSymm.mpr (qbl hf.contDiffAt)).neg
  · intro z
    let v : q0 m s := WithLp.toLp 2 z
    have h := qkE hf hmax v
    rw [← qkF f x v v] at h
    have heq : star z ⬝ᵥ (-qT f x *ᵥ z) =
        -(∑ i, ∑ j, v i * qT f x i j * v j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, neg_mul, mul_neg, Finset.sum_neg_distrib]
      simp only [v, mul_assoc]
    rw [heq]
    exact neg_nonneg.mpr h
end KAE
end
end
section
noncomputable section
namespace KAE
open KAF
open scoped Matrix MatrixOrder
def qC {m : ℕ} (A : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : Quaternion ℝ :=
  ∑ i, ∑ j, star (z i) * A i j * z j
theorem qf9 {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : qC (A + B) z =
      qC A z + qC B z := by
  simp [qC, mul_add, add_mul, Finset.sum_add_distrib]
theorem qN1 {m : ℕ} {ι : Type*} (t : Finset ι)
    (A : ι → Matrix (Fin m) (Fin m) (Quaternion ℝ)) (z : Fin m → Quaternion ℝ) :
    qC (∑ k ∈ t, A k) z = ∑ k ∈ t, qC (A k) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [qC]
  | @insert k t hk ih => simp [hk, qf9, ih]
theorem qN2 {m s : ℕ} {ι : Type*} (t : Finset ι)
    (e : Fin s → Quaternion ℝ) (A : ι → Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) :
    KAF.qW e (∑ k ∈ t, A k) = ∑ k ∈ t, KAF.qW e (A k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Matrix.ext
    intro i j
    simp [KAF.qW]
  | @insert k t hk ih => simp [hk, KAF.qbk, ih]
theorem qwF {m : ℕ} (g z : Fin m → Quaternion ℝ) :
    0 ≤ (qC (KAF.outer g) z).re := by
  simpa only [qC, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using KAF.qwB g z
theorem qN3 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ} (hH : H.PosSemidef)
    (z : Fin m → Quaternion ℝ) : 0 ≤ (qC (KAF.qW e H) z).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose]
  have hC : Cᴴ * C = ∑ k, Matrix.of (fun i j ↦ C k i * C k j) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply]
  rw [hC, qN2]
  have hrow (k : Fin m × Fin s) :
      KAF.qW e (Matrix.of (fun i j ↦ C k i * C k j)) =
        KAF.outer (KAF.qZ e (fun i ↦ C k i)) := KAF.qdU e (fun i ↦ C k i)
  simp_rw [hrow]
  rw [qN1]
  have hre : (∑ k, qC (KAF.outer (KAF.qZ e (fun i ↦ C k i))) z).re =
      ∑ k, (qC (KAF.outer (KAF.qZ e (fun i ↦ C k i))) z).re := by
    let F : Fin m × Fin s → Quaternion ℝ := fun k ↦
      qC (KAF.outer (KAF.qZ e (fun i ↦ C k i))) z
    change (∑ k, F k).re = ∑ k, (F k).re
    generalize (Finset.univ : Finset (Fin m × Fin s)) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih => simp [hk, ih]
  rw [hre]
  exact Finset.sum_nonneg fun k _ ↦ qwF _ _
theorem qwG {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α, e α * star (e α) = 1) :
    KAF.qW (m := Fin m) e (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) =
      s • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [KAF.qW, Matrix.one_apply, he]
  · simp [KAF.qW, hij]
theorem qwH {m : ℕ} (x : q0 m 4) :
    q4 KAF.q3 (fun y : q0 m 4 ↦ ‖y‖ ^ 2) x =
      (8 : ℝ) • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  have he (α : Fin 4) : KAF.q3 α * star (KAF.q3 α) = 1 := by
    fin_cases α <;> ext <;> simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_mul, Quaternion.imI_star, Quaternion.imJ_mul, Quaternion.imJ_star, Quaternion.imK_mul, Quaternion.imK_star, KAF.expandfourSlotsre, KAF.expandfourSlotsimI, KAF.expandfourSlotsimJ, KAF.expandfourSlotsimK] <;> norm_num <;> simp
  unfold q4
  rw [qwE, KAF.q9b, qwG KAF.q3 he]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
end KAE
end
end
section
noncomputable section
namespace KAB
open scoped MatrixOrder ComplexOrder
open Matrix KAE KAF
def q7y {n : ℕ} (z : Fin n → Quaternion ℝ) : Fin n × Fin 2 → ℂ :=
  fun i ↦ q2k (z i.1) i.2 0
def qac {n : ℕ} (v : Fin n × Fin 2 → ℂ) : Fin n → Quaternion ℝ :=
  fun i ↦ ⟨(v (i, 0)).re, (v (i, 0)).im, -(v (i, 1)).re, (v (i, 1)).im⟩
@[simp] theorem qpc {n : ℕ} (v : Fin n × Fin 2 → ℂ) :
    q7y (qac v) = v := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [q7y, qac, q2k]
@[simp] theorem qN4 {n : ℕ} (z : Fin n → Quaternion ℝ) :
    qac (q7y z) = z := by
  funext i
  ext <;> simp [q7y, qac, q2k]
@[simp] theorem qN5 (n : ℕ) : q7y (0 : Fin n → Quaternion ℝ) = 0 := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [q7y, q2k]
@[simp] theorem qN6 (n : ℕ) :
    qac (0 : Fin n × Fin 2 → ℂ) = 0 := by
  funext i
  ext <;> simp [qac]
theorem qN7 (n : ℕ) :
    Function.Injective (q7y (n := n)) :=
  Function.LeftInverse.injective qN4
theorem qN8 (n : ℕ) :
    Function.Injective (qac (n := n)) :=
  Function.LeftInverse.injective qpc
theorem qN9 (p q r : Quaternion ℝ) :
    q2k (star p * q * r) 0 0 =
      ∑ a : Fin 2, ∑ b : Fin 2,
        star (q2k p a 0) * q2k q a b * q2k r b 0 := by
  rw [qoY, qoY, qwn]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem qNa {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    star (q7y z) ⬝ᵥ q8 A *ᵥ q7y z =
      q2k (KAE.qC A z) 0 0 := by
  change _ = qoZ (∑ i, ∑ j, star (z i) * A i j * z j) 0 0
  simp only [map_sum, Matrix.sum_apply]
  change _ = ∑ i, ∑ j, q2k (star (z i) * A i j * z j) 0 0
  simp only [qN9]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    q7y, q8, Pi.star_apply, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
theorem qkG {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    (star (q7y z) ⬝ᵥ q8 A *ᵥ q7y z).re =
      (KAE.qC A z).re := by
  rw [qNa]
  rfl
theorem qwI {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have h := congrArg Complex.im (hA.star_dotProduct_mulVec_comm v v)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith
theorem q6j {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (q8 A).PosSemidef ↔ ∀ z, 0 ≤ (KAE.qC A z).re := by
  constructor
  · intro h z
    have hz := h.dotProduct_mulVec_nonneg (q7y z)
    have hre := (Complex.nonneg_iff.mp hz).1
    simpa only [qkG] using hre
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (qdR hA) ?_
    intro v
    apply Complex.nonneg_iff.mpr
    constructor
    · have hz := h (qac v)
      rwa [← qkG, qpc] at hz
    · exact (qwI (qdR hA) v).symm
theorem qad {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (q8 A).PosDef ↔ ∀ z ≠ 0, 0 < (KAE.qC A z).re := by
  constructor
  · intro h z hz
    have hcz : q7y z ≠ 0 := by
      intro heq
      exact hz ((qN7 n) (heq.trans (qN5 n).symm))
    have hq := h.dotProduct_mulVec_pos hcz
    have hre := (Complex.pos_iff.mp hq).1
    simpa only [qkG] using hre
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (qdR hA) ?_
    intro v hv
    have hqv : qac v ≠ 0 := by
      intro heq
      exact hv ((qN8 n) (heq.trans (qN6 n).symm))
    apply Complex.pos_iff.mpr
    constructor
    · have hz := h (qac v) hqv
      rwa [← qkG, qpc] at hz
    · exact (qwI (qdR hA) v).symm
theorem qpd {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ} (hH : H.PosSemidef) :
    (q8 (KAF.qW e H)).PosSemidef := by
  apply (q6j (KAF.qh8 e H (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian))).mpr
  exact KAE.qN3 e hH
end KAB
end
end
section
noncomputable section
namespace KAB
open Matrix KAE
open scoped MatrixOrder ComplexOrder
def qh9 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (Fin n → Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' := by
    intro c z
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
theorem qfa {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    KAE.qC A z = star z ⬝ᵥ A *ᵥ z := by
  simp only [KAE.qC, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    mul_assoc]
theorem qNb {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (KAE.qC A z).re) : Function.Injective A.mulVec := by
  change Function.Injective (qh9 A)
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  by_contra hne
  have hp := hpos z hne
  have hz' : A *ᵥ z = 0 := hz
  rw [qfa, hz'] at hp
  simp at hp
theorem qNc {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (KAE.qC A z).re) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 := by
  have hi := qNb A hpos
  have hs : Function.Surjective (qh9 A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  have hAC : A * C = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hv (Pi.single j 1)) i
    change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
    change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
    simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  refine ⟨C, hAC, ?_⟩
  have he : A * (C * A) = A * 1 := by rw [← Matrix.mul_assoc, hAC, one_mul, mul_one]
  apply Matrix.ext
  intro i j
  apply congrFun (hi (a₁ := fun k ↦ (C * A) k j) (a₂ := fun k ↦ (1 : Matrix _ _ _) k j) ?_) i
  funext k
  exact congrFun (congrFun he k) j
theorem qae {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (q8 A).PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 :=
  qNc A
    ((qad (q51 hA.isHermitian)).mp hA)
end KAB
end
end
section
namespace KAB
open Set
theorem qNd {f c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (c t * f t) t)
    (h0 : 0 < f 0) : 0 < f 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hz
    let g : ℝ → ℝ := fun s ↦ f (t - s)
    have hmem : ∀ s ∈ Icc 0 t, t - s ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hg : ContinuousOn g (Icc 0 t) :=
      hfc.comp (continuous_const.sub continuous_id).continuousOn hmem
    have hg' : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt g (-(c (t - s) * f (t - s))) (Ici s) s := by
      intro s hs
      have hd := (hf (t - s) (hmem s ⟨hs.1, hs.2.le⟩)).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert! hd.hasDerivWithinAt using 1
      simp
    have hb : ∀ s ∈ Ico 0 t, ‖-(c (t - s) * f (t - s))‖ ≤ C * ‖g s‖ := by
      intro s hs
      simpa only [norm_neg, norm_mul, g] using
        mul_le_mul_of_nonneg_right (hC (t - s) (hmem s ⟨hs.1, hs.2.le⟩))
          (norm_nonneg (f (t - s)))
    have hzall := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg hg'
      (show g 0 = 0 by simpa [g] using hz) hb
    have hz0 := hzall t ⟨ht.1, le_rfl⟩
    simp only [g, sub_self] at hz0
    linarith
  by_contra hn
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hfc
    (show 0 ∈ Icc (f 1) (f 0) from ⟨le_of_not_gt hn, h0.le⟩)
  exact hne t ht hft
end KAB
end
section
noncomputable section
namespace KAB
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem qwJ {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    q8 (A - B) = q8 A - q8 B := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b)
    (qoZ.map_sub (A i j) (B i j))
theorem qha {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosDef) (hD : D.IsHermitian) :
    qr n A D = qa n A *
      (((q8 A)⁻¹ * q8 D).trace.re / 2) := by
  obtain ⟨C, hAC, hCA⟩ := qae A hA
  have hi : (q8 A)⁻¹ = q8 C := by
    apply Matrix.inv_eq_right_inv
    rw [← q7c, hAC, q5Z]
  rw [qf7 n A D C (q51 hA.isHermitian)
    hD hAC hCA, hi, ← q7c, q9a]
  ring
theorem qwK {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • (1 : Matrix ι ι ℂ) + t • A).PosDef := by
  by_cases he : t = 1
  · simpa [he] using hA
  · exact (Matrix.PosDef.one.smul (sub_pos.mpr (lt_of_le_of_ne ht.2 he))).add_posSemidef
      (hA.posSemidef.smul ht.1)
theorem qNe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  have hd : A.det ≠ 0 := hA.det_pos.ne'
  simpa only [Ring.inverse_eq_inv'] using!
    (continuousAt_id.inv₀ hd : ContinuousAt (fun z : ℂ ↦ z⁻¹) A.det)
theorem q58 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (q8 A).PosDef) :
    0 < qa n A := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (q51 hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : q8 (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • q8 A := by
    simp only [B, D, q5Y, q49, qwJ, q5Z,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (q8 (B t)).PosDef := by
    rw [hBform]
    exact qwK hA ht
  have hBcont : Continuous (fun t ↦ q8 (B t)) := by
    simp_rw [hBform]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let c : ℝ → ℝ := fun t ↦ (((q8 (B t))⁻¹ * q8 D).trace.re / 2)
  have hc : ContinuousOn c (Icc (0 : ℝ) 1) := by
    intro t ht
    have hi : ContinuousAt (fun s : ℝ ↦ (q8 (B s))⁻¹) t :=
      (qNe (hBpos t ht)).comp
        (f := fun s : ℝ ↦ q8 (B s)) hBcont.continuousAt
    have htrace : ContinuousAt (fun s : ℝ ↦
        ((q8 (B s))⁻¹ * q8 D).trace) t := by
      exact continuous_id.matrix_trace.continuousAt.comp
        (f := fun s : ℝ ↦ (q8 (B s))⁻¹ * q8 D) (hi.mul continuousAt_const)
    have hr : ContinuousAt (fun s : ℝ ↦
        ((q8 (B s))⁻¹ * q8 D).trace.re) t :=
      Complex.continuous_re.continuousAt.comp
        (f := fun s : ℝ ↦ ((q8 (B s))⁻¹ * q8 D).trace) htrace
    exact (hr.div_const 2).continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ qa n (B s)) (c t * qa n (B t)) t := by
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ B s i j) (D i j) t := by
      convert! (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (D i j)) using 1
      simp
    convert! qbj n B D t hentry using 1
    rw [qha (B t) D (hBpos t ht) hD]
    exact mul_comm _ _
  have hp := qNd hc hder
    (show 0 < qa n (B 0) by simp [B, qh7])
  simpa [B, D] using hp
end KAB
end
end
section
noncomputable section
namespace KAB
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem qdV {m n : Type*} :
    q8 (0 : Matrix m n (Quaternion ℝ)) = 0 := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) qh4
theorem qNf {ι : Type*} [Fintype ι]
    (A C : Matrix ι ι ℂ) (i : ι) :
    (C * A * Cᴴ) i i =
      star (fun j ↦ star (C i j)) ⬝ᵥ A *ᵥ (fun j ↦ star (C i j)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem qNg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    0 < (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose] at hB0 ⊢
  have hC0 : C ≠ 0 := by
    intro h
    apply hB0
    simp [h]
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hC0 (Matrix.ext h)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hP := hA.posSemidef.mul_mul_conjTranspose_same C
  have heq : (C * A * Cᴴ).trace.re = ∑ k, ((C * A * Cᴴ) k k).re := by
    simp [Matrix.trace]
  rw [heq]
  apply Finset.sum_pos'
  · intro k _
    exact (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [qNf]
    apply (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos ?_)).1
    intro h
    have he := congrFun h j
    simp only [Pi.zero_apply, star_eq_zero] at he
    exact hij he
theorem qfb {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosDef) (hD : (q8 D).PosSemidef) :
    0 ≤ qr n A D := by
  obtain ⟨C, hAC, hCA⟩ := qae A hA
  exact qwA n A D C hA hD hAC hCA
    (q58 A hA).le
theorem qpe {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosDef) (hD : (q8 D).PosSemidef) (hD0 : D ≠ 0) :
    0 < qr n A D := by
  rw [qha A D hA (q51 hD.isHermitian)]
  apply mul_pos (q58 A hA)
  apply div_pos _ (by norm_num)
  apply qNg hA.inv hD
  intro he
  apply hD0
  apply qwo
  exact he.trans qdV.symm
theorem q9c {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ qa n (A + s • D)) (qr n (A + t • D) D) t := by
  apply qbj
  intro i j
  convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
  simp
theorem qwL {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosDef) (hD : (q8 (B - A)).PosSemidef) :
    qa n A ≤ qa n B := by
  let D := B - A
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (q8 (A + t • D)).PosDef := by
    rw [q5Y, q49]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ qa n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (q9c A D t).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (q9c A D t).hasDerivWithinAt)
    (fun t ht ↦ qfb _ _ (hpos t (interior_subset ht)) hD)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_le_one
theorem qpf {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosDef) (hD : (q8 (B - A)).PosSemidef) (hBA : B ≠ A) :
    qa n A < qa n B := by
  let D := B - A
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hBA
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (q8 (A + t • D)).PosDef := by
    rw [q5Y, q49]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ qa n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (q9c A D t).continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (q9c A D t).hasDerivWithinAt)
    (fun t ht ↦ qpe _ _ (hpos t (interior_subset ht)) hD hD0)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_lt_one
end KAB
end
end
section
noncomputable section
namespace KAB
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
theorem qdW {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (q8 (A + t • 1)).PosDef := by
  rw [q5Y, q49, q5Z]
  exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul ht)
theorem qpg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosSemidef) : 0 ≤ qa n A := by
  have hc := (q9c A 1 0).continuousAt
  have ht : Tendsto (fun t : ℝ ↦ qa n (A + t • 1)) (𝓝[>] 0)
      (𝓝 (qa n (A + (0 : ℝ) • 1))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ qa n (A + t • 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (q58 _ (qdW A hA ht)).le
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos
theorem qph {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ q3W A i j) := by
  exact (qkx i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))
theorem q7z (n : ℕ) : Continuous (qa n) := by
  unfold qa q3G
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact qph (σ (i, 0)) (σ (i, 1))
theorem q9d (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) ×
      Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ qr n p.1 p.2) := by
  unfold qr q6i
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    exact (qph (σ (j, 0)) (σ (j, 1))).comp continuous_fst
  · exact (qph (σ (i, 0)) (σ (i, 1))).comp continuous_snd
end KAB
end
end
section
noncomputable section
namespace KAB
open Matrix KAE KAF
open scoped MatrixOrder ComplexOrder
def qfc (L : Quaternion ℝ →ₗ[ℝ] ℝ) : Quaternion ℝ :=
  ⟨L 1, L ⟨0, 1, 0, 0⟩, L ⟨0, 0, 1, 0⟩, L ⟨0, 0, 0, 1⟩⟩
theorem qNh (L : Quaternion ℝ →ₗ[ℝ] ℝ) (q : Quaternion ℝ) :
    (star (qfc L) * q).re = L q := by
  let i : Quaternion ℝ := ⟨0,1,0,0⟩
  let j : Quaternion ℝ := ⟨0,0,1,0⟩
  let k : Quaternion ℝ := ⟨0,0,0,1⟩
  have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • i + q.imJ • j + q.imK • k := by
    apply Quaternion.ext <;> simp <;> simp [i,j,k]
  have hL : L q = q.re * L 1 + q.imI * L i + q.imJ * L j + q.imK * L k := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  dsimp [qfc, i, j, k]
  ring
def qwN {n : ℕ} (i j : Fin n) :
    Quaternion ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun := Matrix.single i j
  map_add' := Matrix.single_add i j
  map_smul' := fun c q ↦ (Matrix.smul_single c i j q).symm
def qbm (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := qr n A
  map_add' := qdT n A
  map_smul' := fun c D ↦ q99 n c A D
def q9e (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j ↦ star (qfc ((qbm n A).comp
    (qwN j i)))
def q1n {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ := A.trace.re
theorem q8y {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (s.sum f).re = s.sum (fun i ↦ (f i).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
theorem qkH {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n (A * B) = q1n (B * A) := by
  change (∑ i, (A * B) i i).re = (∑ i, (B * A) i i).re
  simpa only [q8y] using qwz n A B
theorem qwO {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n Aᴴ = q1n A := by
  simp [q1n, Matrix.trace_conjTranspose]
theorem qkI {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n (A + B) = q1n A + q1n B := by simp [q1n]
theorem qkJ {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n (c • A) = c * q1n A := by simp [q1n]
theorem qNi (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q1n (q9e n A * D) = qr n A D := by
  change (∑ i, (q9e n A * D) i i).re = qbm n A D
  conv_rhs => rw [Matrix.matrix_eq_sum_single D]
  simp only [map_sum, q8y, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact qNh ((qbm n A).comp (qwN i j))
    (D i j)
def q18 (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (1 / 2 : ℝ) • (q9e n A + (q9e n A)ᴴ)
theorem qNj {n : ℕ} (C D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : q1n (Cᴴ * D) = q1n (C * D) := by
  have hDe : Dᴴ = D := hD
  calc
    q1n (Cᴴ * D) = q1n (D * C)ᴴ := by rw [Matrix.conjTranspose_mul, hDe]
    _ = q1n (D * C) := qwO _
    _ = q1n (C * D) := qkH _ _
theorem q8z (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : q1n (q18 n A * D) = qr n A D := by
  rw [q18, Matrix.smul_mul, Matrix.add_mul, qkJ, qkI,
    qNj _ _ hD, qNi]
  ring
end KAB
end
end
section
noncomputable section
namespace KAF
open scoped Matrix
variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
def qNs (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Matrix m m Q where
  toFun := qW e
  map_add' := qbk e
  map_smul' c A := q9b e A c
end KAF
end
end
section
noncomputable section
namespace KAF
open scoped Matrix Matrix.Norms.Elementwise
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
def q2w (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (qNs e).toContinuousLinearMap
end KAF
end
end
section
namespace KAB
open Matrix
theorem qwU (n : ℕ)
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hH : H.IsHermitian)
    (v : Fin n → Quaternion ℝ) (k : Fin n) (hvk : v k = 1)
    (hv : H *ᵥ v = 0) : qa n H = 0 := by
  let e : Fin n → Quaternion ℝ := Pi.single k 1
  let R : Matrix (Fin n) (Fin n) (Quaternion ℝ) := 1 - vecMulVec v e
  have hHeq : Hᴴ = H := hH
  have hright : H * R = H := by
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hv]
    simp
  have hleft : Rᴴ * H = H := by
    simpa only [Matrix.conjTranspose_mul, hHeq] using congrArg Matrix.conjTranspose hright
  have hcong : Rᴴ * H * (Rᴴ)ᴴ = H := by
    rw [Matrix.conjTranspose_conjTranspose, hleft, hright]
  have hdet : (q8 R).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (k, 0)
    rintro ⟨j, b⟩
    have hrow : R k j = 0 := by
      simp [R, e, Matrix.one_apply, vecMulVec_apply, hvk, Pi.single_apply, eq_comm]
    change q2k (R k j) 0 b = 0
    rw [hrow, qh4]
    rfl
  have h := qdS n H Rᴴ
  rw [hcong, qdQ, Matrix.det_conjTranspose, hdet] at h
  simpa using h
end KAB
end
section
noncomputable section
namespace KAB
open Matrix
theorem qpo {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (i j : Fin n) (q : Quaternion ℝ) :
    q1n (C * Matrix.single i j q) = (C j i * q).re := by
  change (∑ k, ∑ l, C k l * Matrix.single i j q l k).re = (C j i * q).re
  simp [Matrix.single, ite_and, mul_ite]
end KAB
end
end
section
noncomputable section
namespace KAB
open Matrix KAE
open scoped MatrixOrder ComplexOrder
theorem qwX (n : ℕ) (k : Fin n) :
    q2v n k = Matrix.single k k (1 : Quaternion ℝ) := by
  apply Matrix.ext
  intro i j
  simp [q2v, Matrix.single, eq_comm]
theorem qwY (n : ℕ) (k : Fin n) :
    (q2v n k).IsHermitian := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [Matrix.conjTranspose_apply, q2v, hi, hj]
theorem qhf (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) :
    (q18 n A k k).re =
      qa n (A + q2v n k) - qa n A := by
  have hd := (q9c A (q2v n k) 0).unique
    (qMs n A k 0)
  simp only [zero_smul, add_zero] at hd
  calc
    (q18 n A k k).re = q1n (q18 n A * q2v n k) := by
      rw [qwX, qpo, mul_one]
    _ = qr n A (q2v n k) :=
      q8z n A _ (qwY n k)
    _ = _ := hd
end KAB
end
end
section
noncomputable section
namespace KAB
open Matrix KAF
theorem qwZ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hi : Function.Injective A.mulVec) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 := by
  have hs : Function.Surjective (qh9 A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  refine ⟨C, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hv (Pi.single j 1)) i
  change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
  change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
def q6X {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  1 + vecMulVec (v - Pi.single k 1) (Pi.single k 1)
theorem qpp {n : ℕ} (v x : Fin n → Quaternion ℝ) (k : Fin n) :
    q6X v k *ᵥ x = fun i ↦ x i +
      (v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) * x k := by
  funext i
  rw [q6X, Matrix.add_mulVec, Matrix.one_mulVec]
  change x i + (∑ j, ((v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) *
    (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) j) * x j) = _
  simp [Pi.single_apply, mul_ite, ite_mul]
theorem qx0 {n : ℕ} (v : Fin n → Quaternion ℝ)
    (k : Fin n) (hk : v k ≠ 0) : Function.Injective (q6X v k).mulVec := by
  change Function.Injective (qh9 (q6X v k))
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have he : q6X v k *ᵥ x = 0 := hx
  have hh := congrFun he k
  rw [qpp] at hh
  simp only [Pi.single_eq_same, Pi.zero_apply] at hh
  have hvx : v k * x k = 0 := by
    calc
      v k * x k = x k + (v k - 1) * x k := by noncomm_ring
      _ = 0 := hh
  have hxk : x k = 0 := (mul_eq_zero.mp hvx).resolve_left hk
  funext i
  have hi := congrFun he i
  rw [qpp] at hi
  simpa only [hxk, mul_zero, add_zero] using hi
theorem qx1 {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    q6X v k *ᵥ Pi.single k 1 = v := by
  rw [qpp]
  funext i
  simp
theorem qpq {n : ℕ} (B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) : B * KAF.outer v * Bᴴ = KAF.outer (B *ᵥ v) := by
  change B * vecMulVec v (star v) * Bᴴ = vecMulVec (B *ᵥ v) (star (B *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
theorem qx2 {n : ℕ} (k : Fin n) :
    q2v n k = KAF.outer (Pi.single k (1 : Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [q2v, KAF.outer, hi, hj]
theorem qx3 {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    q6X v k * q2v n k * (q6X v k)ᴴ = KAF.outer v := by
  rw [qx2, qpq, qx1]
theorem qx4 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    qa n (A + t • KAF.outer v) = qa n A +
      t * (qa n (A + KAF.outer v) - qa n A) := by
  by_cases hv : v = 0
  · subst v
    have hz : KAF.outer (0 : Fin n → Quaternion ℝ) = 0 := by ext i j <;> simp [KAF.outer]
    simp only [hz, smul_zero, add_zero, sub_self, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let B := q6X v k
    obtain ⟨C, hBC⟩ := qwZ B
      (qx0 v k hk)
    let D := C * A * Cᴴ
    have hstar : Cᴴ * Bᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBC, Matrix.conjTranspose_one]
    have hbase : B * D * Bᴴ = A := by
      calc
        B * D * Bᴴ = (B * C) * A * (Cᴴ * Bᴴ) := by simp only [D, Matrix.mul_assoc]
        _ = A := by rw [hBC, hstar, Matrix.one_mul, Matrix.mul_one]
    have hproj : B * q2v n k * Bᴴ = KAF.outer v := qx3 v k
    have hrep (s : ℝ) : B * (D + s • q2v n k) * Bᴴ = A + s • KAF.outer v := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbase, hproj]
    have hf (s : ℝ) : qa n (A + s • KAF.outer v) = (q8 B).det.re *
        (qa n D + s * (qa n (D + q2v n k) - qa n D)) := by
      rw [← hrep s, qdS, qp5]
    have h0 := hf 0
    have h1 := hf 1
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [one_smul, one_mul] at h1
    linear_combination hf t - (1 - t) * h0 - t * h1
theorem qx5 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    qr n A (KAF.outer v) = qa n (A + KAF.outer v) - qa n A := by
  have hc : HasDerivAt (fun s : ℝ ↦ qa n (A + s • KAF.outer v))
      (qa n (A + KAF.outer v) - qa n A) 0 := by
    simp_rw [qx4]
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const
      (qa n (A + KAF.outer v) - qa n A)).const_add (qa n A) using 1
    simp
  have hd := q9c A (KAF.outer v) 0
  simpa only [zero_smul, add_zero] using hd.unique hc
theorem qpr {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    qa n (A + t • KAF.outer v) = qa n A + t * qr n A (KAF.outer v) := by
  rw [qx4, qx5]
end KAB
end
end
section
noncomputable section
namespace KAB
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
theorem qx6 {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ q3W A i j) := by
  exact (qkx i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ (Quaternion ℝ) i.1 j.1)
theorem qhg (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (qa n) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    q3G n (q3W A))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold q3G
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact qx6 k (σ (i, 0)) (σ (i, 1))
end KAB
end
end
section
open Filter Set
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
def qM {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : q0 n 4 → ℝ) (x : q0 n 4) : ℝ :=
  KAB.qr n (A x) (q4 KAF.q3 f x)
theorem qcq {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : q0 n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : q0 n 4) :
    qM A (fun y ↦ f y + c • g y) x =
      qM A f x + c * qM A g x := by
  simp only [qM, q5J KAF.q3 hf hg,
    KAB.qdT, KAB.q99]
theorem qpx {n : ℕ}
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : q0 n 4 → ℝ} {x : q0 n 4}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAB.q8 (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 ≤ KAB.qa n (A x)) (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    qM A f x ≤ 0 := by
  have hH := KAB.qpd KAF.q3
    (qpb hf hmax)
  have h := KAB.qwA n (A x) _ C hA hH hAC hCA hdet
  have hn : KAF.qW KAF.q3 (-qT f x) =
      (-1 : ℝ) • q4 KAF.q3 f x := by
    rw [← neg_one_smul ℝ (qT f x), KAF.q9b]
    rfl
  rw [hn, KAB.q99] at h
  unfold qM
  linarith
theorem qO2 {n : ℕ} (hn : 1 ≤ n)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAB.q8 A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < KAB.qa n A) : 0 < KAB.qr n A 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hC := KAB.qf8 n A C hA hAC
  have ht := (Complex.pos_iff.mp hC.trace_pos).1
  rw [KAB.q9a] at ht
  rw [KAB.qf7 n A 1 C (KAB.q51 hA.isHermitian)
    (by simp) hAC hCA, Matrix.mul_one]
  exact mul_pos hdet (by linarith)
theorem qO3 {n : ℕ} (hn : 1 ≤ n)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (x : q0 n 4) (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAB.q8 (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 < KAB.qa n (A x)) :
    0 < qM A (fun y ↦ ‖y‖ ^ 2) x := by
  rw [qM, qwH, KAB.q99]
  exact mul_pos (by norm_num) (qO2 hn (A x) C hA hAC hCA hdet)
theorem qO4 {n : ℕ}
    {A C : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : q0 n 4 → ℝ} {K : Set (q0 n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (KAB.q8 (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 ≤ KAB.qa n (A x))
    (hL : ∀ x ∈ interior K, 0 < qM A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
    have hnonpos := qpx (C y)
      (hA y hyi) (hAC y hyi) (hCA y hyi) (hdet y hyi) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)
theorem qO5 {n : ℕ} (hn : 1 ≤ n)
    {A C : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : q0 n 4 → ℝ} {K : Set (q0 n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (KAB.q8 (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 < KAB.qa n (A x))
    (hL : ∀ x ∈ interior K, 0 ≤ qM A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  let b : q0 n 4 → ℝ := fun y ↦ ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    apply qO4 hK (hf.add (hb.const_smul ε)) hA hAC hCA
      (fun y hy ↦ (hdet y hy).le) ?_ ?_ x hx
    · intro y hy
      rw [qcq A hf hb]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε
        (qO3 hn y (C y) (hA y hy) (hAC y hy) (hCA y hy) (hdet y hy)))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith
end KAE
end
end
section
noncomputable section
namespace KAE
open KAF KAB
theorem qxl {n s : ℕ} {f : q0 n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (qT f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold qT
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const
theorem q7e {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (q4 e f) := by
  have hH := qxl hf
  unfold q4 KAF.qW
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const
theorem qcr {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x ↦ KAB.qa n (q4 e f x)) :=
  (KAB.q7z n).comp (q7e e hf)
theorem qxm {X : Type*} [TopologicalSpace X]
    {n : ℕ} (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : Continuous A) (hR : Continuous R) :
    Continuous (fun p : X × ℝ ↦ ‖KAB.qr n (A p.1 + p.2 • R p.1) (R p.1)‖) := by
  have hc : Continuous (fun p : X × ℝ ↦ (A p.1 + p.2 • R p.1, R p.1)) := by fun_prop
  exact ((KAB.q9d n).comp
    (f := fun p : X × ℝ ↦ (A p.1 + p.2 • R p.1, R p.1)) hc).norm
end KAE
end
end
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qO6 {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAB.q8 A).PosSemidef) (hR : (KAB.q8 R).PosDef)
    {b : ℝ} (hb : 0 < b) : b ^ n * KAB.qa n R ≤ KAB.qa n (A + b • R) := by
  have hbR : (KAB.q8 (b • R)).PosDef := by
    rw [KAB.q49]
    exact hR.smul hb
  have h := KAB.qwL (b • R) (A + b • R) hbR (by simpa using hA)
  simpa only [KAB.qh5] using h
theorem qkS {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAB.q8 A).PosSemidef) (hR : (KAB.q8 R).PosDef)
    {b : ℝ} (hb : 0 < b) : (KAB.q8 (A + b • R)).PosDef := by
  rw [KAB.q5Y, KAB.q49]
  exact Matrix.PosDef.posSemidef_add hA (hR.smul hb)
theorem qxn {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hA : ∀ x ∈ K, (KAB.q8 (A x)).PosSemidef)
    (hR : ∀ x ∈ K, (KAB.q8 (R x)).PosDef)
    (hRcont : ContinuousOn (fun x ↦ KAB.qa n (R x)) K) (hF : ContinuousOn F K) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ K, F x < KAB.qa n (A x + b • R x) := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hRcont
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hKne hF
  let d : ℝ := KAB.qa n (R y)
  have hd : 0 < d := KAB.q58 (R y) (hR y hy)
  let b : ℝ := max 1 ((F z + 1) / d)
  have hb : 1 ≤ b := le_max_left _ _
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hbd : F z < b * d := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 ((F z + 1) / d)) hd.le
    change (F z + 1) / d * d ≤ b * d at h
    rw [div_mul_cancel₀ _ hd.ne'] at h
    linarith
  have hbpow : b ≤ b ^ n := le_self_pow₀ hb (by omega)
  refine ⟨b, hb, ?_⟩
  intro x hx
  calc
    F x ≤ F z := hmax hx
    _ < b * d := hbd
    _ ≤ b ^ n * KAB.qa n (R x) :=
      mul_le_mul hbpow (hmin hx) hd.le (pow_nonneg hbpos.le _)
    _ ≤ KAB.qa n (A x + b • R x) := qO6 (A x) (R x) (hA x hx) (hR x hx) hbpos
theorem qxo {X : Type*} [TopologicalSpace X]
    {n : ℕ} {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hzero : ∀ x ∈ K, KAB.qa n (A x) = 0)
    (hF : ContinuousOn F K) (hFpos : ∀ x ∈ K, 0 < F x)
    (hD : ContinuousOn (fun p : X × ℝ ↦
      ‖KAB.qr n (A p.1 + p.2 • R p.1) (R p.1)‖) (K ×ˢ Icc 0 1)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ x ∈ K, KAB.qa n (A x + b • R x) < F x := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF
  obtain ⟨p, hp, hmax⟩ := (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_isMaxOn
    (hKne.prod (nonempty_Icc.mpr zero_le_one)) hD
  let d : ℝ := F y
  let C : ℝ := ‖KAB.qr n (A p.1 + p.2 • R p.1) (R p.1)‖ + 1
  have hd : 0 < d := hFpos y hy
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ x ∈ K, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖KAB.qr n (A x + t • R x) (R x)‖ ≤ C := by
    intro x hx t ht
    have h := hmax (show (x, t) ∈ K ×ˢ Icc 0 1 from ⟨hx, ht.1, ht.2.le⟩)
    exact h.trans (by dsimp [C]; linarith)
  let b : ℝ := min (1 / 2) (d / (2 * (C + 1)))
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hble : b ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hCb : C * b < d := by
    have hbsecond : b ≤ d / (2 * (C + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hbsecond
    nlinarith
  refine ⟨b, hbpos, hble, ?_⟩
  intro x hx
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ KAB.qa n (A x + s • R x))
        (KAB.qr n (A x + t • R x) (R x)) (Icc (0 : ℝ) 1) t := by
    intro t ht
    exact (KAB.q9c (A x) (R x) t).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder (hbound x hx) b ⟨hbpos.le, hble⟩
  simp only [zero_smul, add_zero, hzero x hx, sub_zero, Real.norm_eq_abs] at hmv
  calc
    KAB.qa n (A x + b • R x) ≤ |KAB.qa n (A x + b • R x)| := le_abs_self _
    _ ≤ C * b := hmv
    _ < d := hCb
    _ ≤ F x := hmin hx
end KAE
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qxp {n : ℕ} (hn : 1 ≤ n)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : q0 n 4 → ℝ} {K : Set (q0 n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (KAB.q8 (A x)).PosDef)
    (hL : ∀ x ∈ interior K, 0 ≤ qM A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  classical
  have hi : ∀ x, ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ),
      x ∈ interior K → A x * C = 1 ∧ C * A x = 1 := by
    intro x
    by_cases hx : x ∈ interior K
    · obtain ⟨C, hC⟩ := KAB.qae (A x) (hA x hx)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose C hC using hi
  exact qO5 hn hK hf hA
    (fun x hx ↦ (hC x hx).1) (fun x hx ↦ (hC x hx).2)
    (fun x hx ↦ KAB.q58 (A x) (hA x hx)) hL hbd
theorem qxq {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (c : ℝ) (x : q0 n s) : q4 e (fun _ ↦ c) x = 0 := by
  unfold q4 qT KAF.qW
  funext a b
  simp
theorem qpy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : q0 n s) :
    q4 e (fun y ↦ c • f y) x = c • q4 e f x := by
  simpa only [zero_add, qxq] using
    q5J e (show ContDiff ℝ 2 (fun _ : q0 n s ↦ (0 : ℝ)) from contDiff_const) hf c x
theorem qkT {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : q0 n 4 → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : q0 n 4) :
    qM A (fun y ↦ c • f y) x = c * qM A f x := by
  simp only [qM, qpy KAF.q3 hf, KAB.q99]
end KAE
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAE
open KAF KAB
section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qe (f : E → F) (v : E) (x : E) : F := fderiv ℝ f x v
theorem q29 {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (qe f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const
theorem q4N {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    qe (qe f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold qe
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp
theorem qkU {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    qe (qe f w) v x =
      qe (qe f v) w x := by
  rw [q4N hf, q4N hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
theorem qpz {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    qe (qe (qe f j) i) v x =
      qe (qe (qe f v) j) i x := by
  have hj : ContDiff ℝ 2 (qe f j) := q29 hf (by norm_num) j
  rw [qkU hj]
  have heq : qe (qe f j) v =
      qe (qe f v) j := by
    funext y
    exact qkU (hf.of_le (by norm_num)) v j y
  rw [heq]
theorem qO8 {f : E → F} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (qe f v (x + t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl
end Directional
theorem qxr {n s : ℕ} {f : q0 n s → ℝ}
    (hf : ContDiff ℝ 2 f) (x : q0 n s) (i j : Fin n × Fin s) :
    qT f x i j = qe
      (qe f (qd j)) (qd i) x :=
  (q4N hf _ _ _).symm
theorem qO9 {n s : ℕ} {f : q0 n s → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : q0 n s) (t : ℝ) (i j : Fin n × Fin s) :
    HasDerivAt (fun a : ℝ ↦ qT f (x + a • v) i j)
      (qT (qe f v) (x + t • v) i j) t := by
  have hj : ContDiff ℝ 2 (qe f (qd j)) :=
    q29 hf (by norm_num) _
  have hji : ContDiff ℝ 1 (qe (qe f (qd j)) (qd i)) :=
    q29 hj (by norm_num) _
  have hpath := qO8 (hji.differentiable (by norm_num)) x v t
  rw [qpz hf] at hpath
  have hv : ContDiff ℝ 2 (qe f v) := q29 hf (by norm_num) v
  simpa only [qxr (hf.of_le (by norm_num)), qxr hv] using hpath
theorem qkV {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 3 f) (x v : q0 n s)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun a : ℝ ↦ q4 e f (x + a • v) i j)
      (q4 e (qe f v) (x + t • v) i j) t := by
  unfold q4 KAF.qW
  convert (preTransparency := .instances) HasDerivAt.sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.sum (u := Finset.univ)
      (fun β _ ↦ (qO9 hf x v t (i, α) (j, β)).smul_const (e α * star (e β)))) using 1
  funext a
  simp only [Finset.sum_apply]
theorem qOa {n : ℕ} {f : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : q0 n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ KAB.qa n (q4 KAF.q3 f (x + a • v)))
      (qM (q4 KAF.q3 f) (qe f v) (x + t • v)) t :=
  KAB.qbj n _ _ t (qkV KAF.q3 hf x v t)
theorem qff {n : ℕ} {f F : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : q0 n 4} (v : q0 n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ KAB.qa n (q4 KAF.q3 f y)) =ᶠ[𝓝 x] F) :
    qM (q4 KAF.q3 f) (qe f v) x =
      qe F v x := by
  have hc : Continuous (fun a : ℝ ↦ x + a • v) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hD := (qOa hf x v 0).congr_of_eventuallyEq (heq.comp_tendsto ht).symm
  have hFx : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hF
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hFD := hFx.hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, qe] using hD.unique hFD
theorem qOb {n : ℕ} {f F : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {Ω : Set (q0 n 4)} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℝ F Ω)
    (heq : ∀ x ∈ Ω, KAB.qa n (q4 KAF.q3 f x) = F x)
    (v : q0 n 4) {x : q0 n 4} (hx : x ∈ Ω) :
    qM (q4 KAF.q3 f) (qe f v) x =
      qe F v x := by
  apply qff hf v ((hF x hx).differentiableAt (hΩ.mem_nhds hx))
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy
end KAE
end
end
section
open scoped ComplexOrder
noncomputable section
namespace KAE
theorem qOc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    A.det.re ≤ A.trace.re ^ Fintype.card ι := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  have ht : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    rfl
  rw [hd, ht]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤ ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j :=
      Finset.prod_le_prod (fun i _ ↦ hA.eigenvalues_nonneg i)
        (fun i _ ↦ Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i))
    _ = (∑ i, hA.isHermitian.eigenvalues i) ^ Fintype.card ι := by simp
theorem qOd {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef) (hAB : A * B = 1)
    {M : ℝ} (hM : A.det.re ≤ M) : 1 / (M + 1) ≤ B.trace.re := by
  have ha : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1
  have hS : 0 < B.trace.re := (Complex.pos_iff.mp hB.trace_pos).1
  have hm : 0 < M := ha.trans_le hM
  have hdet : A.det.re * B.det.re = 1 := by
    have h := congrArg Complex.re (congrArg Matrix.det hAB)
    have hai : A.det.im = 0 := by
      rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      rfl
    simpa only [Matrix.det_mul, Matrix.det_one, Complex.mul_re, hai, zero_mul,
      sub_zero, Complex.one_re] using h
  by_contra hnot
  have hlt : B.trace.re < 1 / (M + 1) := lt_of_not_ge hnot
  have hS1 : B.trace.re ≤ 1 := hlt.le.trans ((div_le_iff₀ (by linarith : 0 < M + 1)).mpr (by linarith))
  have hp1 (k : ℕ) : B.trace.re ^ k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hk hS.le).trans (by simpa using hS1)
  have hp : B.trace.re ^ Fintype.card ι ≤ B.trace.re := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
    rw [hk, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp1 k) hS.le
  have hdb : B.det.re ≤ B.trace.re := (qOc B hB.posSemidef).trans hp
  have hle : 1 ≤ M * B.trace.re := by
    calc
      1 = A.det.re * B.det.re := hdet.symm
      _ ≤ A.det.re * B.trace.re := mul_le_mul_of_nonneg_left hdb ha.le
      _ ≤ M * B.trace.re := mul_le_mul_of_nonneg_right hM hS.le
  have hlt' := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hlt
  nlinarith
end KAE
end
end
section
noncomputable section
namespace KAB
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem qOe {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) :
    HasDerivAt (fun s ↦ (M s).det) ((M t).det * ((M t)⁻¹ * N).trace) t := by
  let F : ℝ → Matrix I I ℂ := fun s ↦ (M t)⁻¹ * M s
  have hF : F t = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hdF (i j : I) : HasDerivAt (fun s ↦ F s i j) (((M t)⁻¹ * N) i j) t := by
    simpa only [F, Matrix.mul_apply] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ (h k j).const_mul ((M t)⁻¹ i k))
  have hd := (qwv F _ t hF hdF).const_mul (M t).det
  have he (s : ℝ) : (M t).det * (F s).det = (M s).det := by
    rw [← Matrix.det_mul]
    simp only [F, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  simpa only [he] using hd
theorem qkW {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (q8 A).PosDef) :
    qa n A ^ 2 = (q8 A).det.re := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (q51 hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : q8 (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • q8 A := by
    simp only [B, D, q5Y, q49, qwJ, q5Z,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (q8 (B t)).PosDef := by
    rw [hBform]
    exact qwK hA ht
  let f : ℝ → ℝ := fun t ↦ qa n (B t) ^ 2 / (q8 (B t)).det.re
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hm : HasDerivAt (fun s ↦ qa n (B s))
        (qa n (B t) * (((q8 (B t))⁻¹ * q8 D).trace.re / 2)) t := by
      convert! q9c 1 D t using 1
      exact (qha (B t) D (hBpos t ht) hD).symm
    have he (i j : Fin n × Fin 2) :
        HasDerivAt (fun s ↦ q8 (B s) i j) (q8 D i j) t := by
      simp only [B, q5Y, q49, Matrix.add_apply, Matrix.smul_apply]
      convert! (hasDerivAt_const t (q8 (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (q8 D i j)) using 1
      simp
    have hc := qOe (fun s ↦ q8 (B s))
      (q8 D) t (hBpos t ht).det_pos.ne' he
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    change HasDerivAt (fun s ↦ (q8 (B s)).det.re)
      ((q8 (B t)).det * ((q8 (B t))⁻¹ * q8 D).trace).re t at hr
    rw [Complex.mul_re, qws, zero_mul, sub_zero] at hr
    have hden : (q8 (B t)).det.re ≠ 0 := (hBpos t ht).det_pos.1.ne'
    change HasDerivAt (fun s ↦ qa n (B s) ^ 2 / (q8 (B s)).det.re) 0 t
    convert! (hm.pow 2).div hr hden using 1
    simp only [Pi.pow_apply]
    field_simp
    ; ring
  have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := 1)
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (C := 0) (fun _ _ ↦ by simp) (by simp) (by simp)
  have h10 : f 1 = f 0 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using hnorm) (norm_nonneg _)))
  have hratio : qa n A ^ 2 / (q8 A).det.re = 1 := by
    simpa [f, B, D, qh7, q5Z] using h10
  exact (div_eq_one_iff_eq (hA.det_pos.1.ne')).mp hratio
end KAB
end
end
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qxs {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (KAB.q8 A).PosDef)
    {M : ℝ} (hM : KAB.qa n A ≤ M) :
    KAB.qa n A / (2 * (M ^ 2 + 1)) ≤ KAB.qr n A 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hAC, hCA⟩ := KAB.qae A hA
  have hC := KAB.qf8 n A C hA hAC
  have hac : KAB.q8 A * KAB.q8 C = 1 := by
    rw [← KAB.q7c, hAC, KAB.q5Z]
  have hpos := KAB.q58 A hA
  have hmb : (KAB.q8 A).det.re ≤ M ^ 2 := by
    rw [← KAB.qkW A hA]
    nlinarith
  have ht := qOd (KAB.q8 A) (KAB.q8 C) hA hC hac hmb
  rw [KAB.q9a] at ht
  rw [KAB.qf7 n A 1 C (KAB.q51 hA.isHermitian)
    (by simp) hAC hCA, Matrix.mul_one]
  have hden : 0 < M ^ 2 + 1 := by positivity
  have ht' := (div_le_iff₀ hden).mp ht
  have hm := mul_le_mul_of_nonneg_left ht' hpos.le
  apply (div_le_iff₀ (by positivity : 0 < 2 * (M ^ 2 + 1))).mpr
  nlinarith
theorem qxt {n : ℕ} (hn : 1 ≤ n)
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (KAB.q8 A).PosDef)
    {m M r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : m ≤ KAB.qa n A) (hmax : KAB.qa n A ≤ M)
    (hR : (KAB.q8 (R - r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef) :
    r₀ * (m / (2 * (M ^ 2 + 1))) ≤ KAB.qr n A R := by
  have hI := qxs hn A hA hmax
  have hquot : m / (2 * (M ^ 2 + 1)) ≤ KAB.qa n A / (2 * (M ^ 2 + 1)) :=
    div_le_div_of_nonneg_right hmin (by positivity)
  have hbound := mul_le_mul_of_nonneg_left (hquot.trans hI) hr₀.le
  have hdiff := KAB.qfb A (R - r₀ • 1) hA hR
  have hsplit : KAB.qr n A R =
      KAB.qr n A (R - r₀ • 1) + r₀ * KAB.qr n A 1 := by
    calc
      KAB.qr n A R = KAB.qr n A ((R - r₀ • 1) + r₀ • 1) := by
        rw [sub_add_cancel]
      _ = _ := by rw [KAB.qdT, KAB.q99]
  rw [hsplit]
  linarith
end KAE
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAE
section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qOf {u r : E → ℝ} {x v : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|)
    (hinward : fderiv ℝ r x v < 0) :
    |fderiv ℝ u x v| ≤ C * |fderiv ℝ r x v| := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hu' : DifferentiableAt ℝ u (x + (0 : ℝ) • v) := by simpa using hu
  have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by simpa using hr
  have hDu := hu'.hasFDerivAt.comp_hasDerivAt 0 hline
  have hDr := hr'.hasFDerivAt.comp_hasDerivAt 0 hline
  have htu : Tendsto (fun t : ℝ ↦ u (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u x v)) := by
    simpa [hux, div_eq_inv_mul] using hDu.tendsto_slope_zero_right
  have htr : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ r x v)) := by
    simpa [hrx, div_eq_inv_mul] using hDr.tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    htr.eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |u (x + t • v) / t| ≤ C * |r (x + t • v) / t| := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by
      simpa using (div_lt_iff₀ htpos).mp hn
    have hb := div_le_div_of_nonneg_right (hc hrneg) htpos.le
    simpa only [abs_div, abs_of_pos htpos, mul_div_assoc] using hb
  exact le_of_tendsto_of_tendsto htu.abs (tendsto_const_nhds.mul htr.abs) hle
theorem qOg (f g : E →L[ℝ] ℝ) (hg : g ≠ 0) (C : ℝ)
    (hbound : ∀ v, g v < 0 → |f v| ≤ C * |g v|) :
    ∀ v, |f v| ≤ C * |g v| := by
  have hw : ∃ w, g w < 0 := by
    have he : ∃ w, g w ≠ 0 := by
      by_contra h
      push Not at h
      apply hg
      ext w
      exact h w
    obtain ⟨w, hw⟩ := he
    by_cases hn : g w < 0
    · exact ⟨w, hn⟩
    · refine ⟨-w, ?_⟩
      simp only [map_neg]
      exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))
  obtain ⟨w, hw⟩ := hw
  intro v
  by_cases hn : g v < 0
  · exact hbound v hn
  by_cases hp : 0 < g v
  · simpa only [map_neg, abs_neg] using hbound (-v) (by simpa using neg_neg_of_pos hp)
  have hz : g v = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, |f (v + ε • w)| ≤ C * |g (v + ε • w)| := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply hbound
    simp only [map_add, map_smul, smul_eq_mul, hz, zero_add]
    exact mul_neg_of_pos_of_neg hε hw
  have hfT : Tendsto (fun ε : ℝ ↦ |f (v + ε • w)|) (𝓝[>] 0) (𝓝 |f v|) := by
    have hc : Continuous (fun ε : ℝ ↦ |f (v + ε • w)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hgT : Tendsto (fun ε : ℝ ↦ C * |g (v + ε • w)|) (𝓝[>] 0) (𝓝 (C * |g v|)) := by
    have hc : Continuous (fun ε : ℝ ↦ C * |g (v + ε • w)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hfT hgT hε
theorem qxu {u r : E → ℝ} {x : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|) :
    ∀ v, |fderiv ℝ u x v| ≤ C * |fderiv ℝ r x v| := by
  apply qOg _ _ hrne C
  intro v hv
  exact qOf hu hr hux hrx hcontrol hv
theorem qOh {u r : E → ℝ} {x : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0) (hC : 0 ≤ C)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|) :
    ‖fderiv ℝ u x‖ ≤ C * ‖fderiv ℝ r x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro v
  calc
    ‖fderiv ℝ u x v‖ ≤ C * ‖fderiv ℝ r x v‖ := by
      simpa only [Real.norm_eq_abs] using qxu hu hr hux hrx hrne hcontrol v
    _ ≤ C * (‖fderiv ℝ r x‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hC
    _ = _ := by ring
theorem qOi {u r : E → ℝ} {K : Set E} {x : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ‖fderiv ℝ u x‖ ≤ B * ‖fderiv ℝ r x‖ := by
  apply qOh hu hr hux hrx hrne (hb.trans hbB)
  filter_upwards [hnear] with y hy
  intro hry
  obtain ⟨hl, hu⟩ := hbarriers y (hy hry)
  have hnonpos : u y ≤ 0 := hu.trans (mul_nonpos_of_nonneg_of_nonpos hb hry.le)
  rw [abs_of_nonpos hnonpos, abs_of_neg hry]
  nlinarith
theorem qOj {f u r : E → ℝ}
    {K : Set E} {x : E} {b B : ℝ}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ‖fderiv ℝ (fun y ↦ f y + u y) x‖ ≤ ‖fderiv ℝ f x‖ + B * ‖fderiv ℝ r x‖ := by
  have hd : fderiv ℝ (fun y ↦ f y + u y) x = fderiv ℝ f x + fderiv ℝ u x :=
    (hf.hasFDerivAt.add hu.hasFDerivAt).fderiv
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (qOi hu hr hux hrx hrne hb hbB hbarriers hnear))
end NormedSpace
end KAE
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qOk {u r : E → ℝ} {x v : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → B * r y ≤ u y ∧ u y ≤ b * r y)
    (hinward : fderiv ℝ r x v < 0) :
    B * fderiv ℝ r x v ≤ fderiv ℝ u x v ∧
      fderiv ℝ u x v ≤ b * fderiv ℝ r x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hu' : DifferentiableAt ℝ u (x + (0 : ℝ) • v) := by simpa using hu
  have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by simpa using hr
  have hDu := hu'.hasFDerivAt.comp_hasDerivAt 0 hline
  have hDr := hr'.hasFDerivAt.comp_hasDerivAt 0 hline
  have htu : Tendsto (fun t : ℝ ↦ u (x + t • v) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ u x v)) := by
    simpa [hux, div_eq_inv_mul] using hDu.tendsto_slope_zero_right
  have htr : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ r x v)) := by
    simpa [hrx, div_eq_inv_mul] using hDr.tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    htr.eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      B * (r (x + t • v) / t) ≤ u (x + t • v) / t ∧
      u (x + t • v) / t ≤ b * (r (x + t • v) / t) := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by
      simpa using (div_lt_iff₀ htpos).mp hn
    constructor
    · simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hc hrneg).1 htpos.le
    · simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hc hrneg).2 htpos.le
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul htr) htu (hle.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto htu (tendsto_const_nhds.mul htr) (hle.mono fun _ h ↦ h.2)⟩
theorem qpA (f g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hker : ∀ v, g v = 0 → f v = 0) : ∃ a : ℝ, f = a • g := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  refine ⟨f w / g w, ?_⟩
  ext v
  have hz : g (v - (g v / g w) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have hfz := hker _ hz
  simp only [map_sub, map_smul, smul_eq_mul] at hfz
  change f v = (f w / g w) * g v
  calc
    f v = (g v / g w) * f w := sub_eq_zero.mp hfz
    _ = _ := by ring
theorem qfg (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ w, g w < 0 := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  by_cases hn : g w < 0
  · exact ⟨w, hn⟩
  · refine ⟨-w, ?_⟩
    simp only [map_neg]
    exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))
theorem qkX {u r : E → ℝ} {K : Set E}
    {x : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (_ : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ∃ a : ℝ, b ≤ a ∧ a ≤ B ∧ fderiv ℝ u x = a • fderiv ℝ r x := by
  have hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → B * r y ≤ u y ∧ u y ≤ b * r y := by
    filter_upwards [hnear] with y hy
    exact fun h ↦ hbarriers y (hy h)
  have habs : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ B * |r y| := by
    filter_upwards [hcontrol] with y hy
    intro hry
    obtain ⟨hl, hu⟩ := hy hry
    have hnonpos : u y ≤ 0 := hu.trans (mul_nonpos_of_nonneg_of_nonpos hb hry.le)
    rw [abs_of_nonpos hnonpos, abs_of_neg hry]
    nlinarith
  have hbound := qxu hu hr hux hrx hrne habs
  obtain ⟨a, ha⟩ := qpA (fderiv ℝ u x) (fderiv ℝ r x) hrne
    (fun v hv ↦ by simpa only [hv, abs_zero, mul_zero, abs_nonpos_iff] using hbound v)
  obtain ⟨w, hw⟩ := qfg (fderiv ℝ r x) hrne
  have hineq := qOk hu hr hux hrx hcontrol hw
  simp only [ha, smul_apply, smul_eq_mul] at hineq
  exact ⟨a, (mul_le_mul_right_of_neg hw).mp hineq.2,
    (mul_le_mul_right_of_neg hw).mp hineq.1, ha⟩
end KAE
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qfh (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := qfg g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne
theorem qhj [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} {r' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hr : HasStrictFDerivAt r r' x) (hrne : r' ≠ 0)
    (hf : HasFDerivAt f f' x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → f y = 0) (hv : r' v = 0) : f' v = 0 := by
  let hsurj := qfh r' hrne
  let I : r'.ker → E := hr.implicitFunction r r' hsurj (r x)
  have hIx : I 0 = x := hr.implicitFunction_apply_image hsurj
  have hI : HasFDerivAt I r'.ker.subtypeL 0 := (hr.to_implicitFunction hsurj).hasFDerivAt
  have hIt : Tendsto I (𝓝 0) (𝓝 x) := hIx ▸ hI.continuousAt.tendsto
  have hp : Tendsto (fun z : r'.ker ↦ (r x, z)) (𝓝 0) (𝓝 (r x, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ z : r'.ker in 𝓝 0, r (I z) = r x :=
    hp.eventually (hr.map_implicitFunction_eq hsurj)
  have heq : (fun z : r'.ker ↦ f (I z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) := by
    filter_upwards [hIt.eventually hzero, hlevel] with z hz hl
    exact hz hl
  have hfI : HasFDerivAt f f' (I 0) := by simpa only [hIx] using hf
  have hcomp : HasFDerivAt (fun z ↦ f (I z)) (f'.comp r'.ker.subtypeL) 0 := hfI.comp 0 hI
  have hder : f'.comp r'.ker.subtypeL = 0 := by
    rw [← hcomp.fderiv, heq.fderiv_eq]
    simp
  have heval := congrArg (fun L : r'.ker →L[ℝ] F ↦ L ⟨v, hv⟩) hder
  simpa using heval
theorem qhk [CompleteSpace E]
    {r u : E → ℝ} {x : E}
    (hr : HasStrictFDerivAt r (fderiv ℝ r x) x) (hrne : fderiv ℝ r x ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    ∃ a : ℝ, fderiv ℝ u x = a • fderiv ℝ r x := by
  apply qpA _ _ hrne
  intro v hv
  exact qhj hr hrne hu.hasFDerivAt hzero hv
theorem qkY [CompleteSpace E]
    {r u : E → ℝ} {x v z : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hv : fderiv ℝ r x v = 0) (hz : fderiv ℝ r x z = 0) :
    fderiv ℝ (fderiv ℝ u) x v z = a * fderiv ℝ (fderiv ℝ r) x v z := by
  obtain ⟨w, hw⟩ := qfg (fderiv ℝ r x) hrne
  have hDr (q : E) : ContDiff ℝ 1 (qe r q) :=
    q29 hr (by norm_num) q
  have hDu (q : E) : ContDiff ℝ 1 (qe u q) :=
    q29 hu (by norm_num) q
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 y, r p = r x → u p = 0 := by
    obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hzero
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact Filter.mem_of_superset (hUopen.mem_nhds hy) hU
  have hnonzero : ∀ᶠ y in 𝓝 x, qe r w y ≠ 0 :=
    ((hDr w).continuous.tendsto x).eventually (eventually_ne_nhds hw.ne)
  have hcross : ∀ᶠ y in 𝓝 x, r y = r x →
      qe r w y * qe u z y -
        qe u w y * qe r z y = 0 := by
    filter_upwards [hlocal, hnonzero] with y hy hyn
    intro hry
    have hyrne : fderiv ℝ r y ≠ 0 := by
      intro heq
      exact hyn (by simp [qe, heq])
    have hzy : ∀ᶠ p in 𝓝 y, r p = r y → u p = 0 := by
      simpa only [hry] using hy
    obtain ⟨c, hc⟩ := qhk (hr.hasStrictFDerivAt (by norm_num))
      hyrne ((hu.differentiable (by norm_num)) y) hzy
    simp only [qe, hc, smul_apply, smul_eq_mul]
    ring
  have hprod := (((hDr w).differentiable (by norm_num) x).hasFDerivAt.mul
    ((hDu z).differentiable (by norm_num) x).hasFDerivAt).sub
    (((hDu w).differentiable (by norm_num) x).hasFDerivAt.mul
      ((hDr z).differentiable (by norm_num) x).hasFDerivAt)
  have hd := qhj (hr.hasStrictFDerivAt (by norm_num))
    hrne hprod hcross hv
  have hrr (p q : E) : fderiv ℝ (qe r q) x p =
      fderiv ℝ (fderiv ℝ r) x p q := q4N hr p q x
  have huu (p q : E) : fderiv ℝ (qe u q) x p =
      fderiv ℝ (fderiv ℝ u) x p q := q4N hu p q x
  have huz : qe u z x = 0 := by
    simp only [qe, hfactor, smul_apply, smul_eq_mul, hz, mul_zero]
  have huw : qe u w x = a * fderiv ℝ r x w := by
    simp only [qe, hfactor, smul_apply, smul_eq_mul]
  simp only [sub_apply, add_apply, smul_apply,
    smul_eq_mul, hrr, huu] at hd
  rw [huz, huw] at hd
  simp only [qe, hz, zero_mul, add_zero] at hd
  have heq : fderiv ℝ r x w * (fderiv ℝ (fderiv ℝ u) x v z -
      a * fderiv ℝ (fderiv ℝ r) x v z) = 0 := by nlinarith [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne)
end KAE
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAE
open KAF
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qOs (H : E →L[ℝ] E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hsymm : ∀ v w, H v w = H w v)
    (htan : ∀ v w, g v = 0 → g w = 0 → H v w = 0) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w, H v w = g v * l w + l v * g w := by
  obtain ⟨e₀, he₀⟩ := qfg g hg
  let e := (g e₀)⁻¹ • e₀
  have he : g e = 1 := by simp [e, he₀.ne]
  refine ⟨H e - (H e e / 2) • g, ?_⟩
  intro v w
  have h := htan (v - g v • e) (w - g w • e) (by simp [he]) (by simp [he])
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h ⊢
  rw [hsymm e v]
  nlinarith [h]
theorem qOt [CompleteSpace E]
    {r u : E → ℝ} {x : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w,
      fderiv ℝ (fderiv ℝ u) x v w = a * fderiv ℝ (fderiv ℝ r) x v w +
        fderiv ℝ r x v * l w + l v * fderiv ℝ r x w := by
  let H := fderiv ℝ (fderiv ℝ u) x - a • fderiv ℝ (fderiv ℝ r) x
  have hs : ∀ v w, H v w = H w v := by
    intro v w
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [(hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w,
      (hr.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w]
  have ht : ∀ v w, fderiv ℝ r x v = 0 → fderiv ℝ r x w = 0 → H v w = 0 := by
    intro v w hv hw
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [qkY hr hu hrne hzero hfactor hv hw]
    ring
  obtain ⟨l, hl⟩ := qOs H (fderiv ℝ r x) hrne hs ht
  refine ⟨l, fun v w ↦ ?_⟩
  have h := hl v w
  simp only [H, sub_apply, smul_apply, smul_eq_mul] at h
  linarith
end Normed
theorem qOu {n s : ℕ}
    {r u : q0 n s → ℝ} {x : q0 n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n × Fin s → ℝ, qT u x = a • qT r x +
      Matrix.of (fun i j ↦ q5I r x i * l j) +
      Matrix.of (fun i j ↦ l i * q5I r x j) := by
  obtain ⟨l, hl⟩ := qOt hr hu hrne hzero hfactor
  refine ⟨fun i ↦ l (qd i), ?_⟩
  ext i j
  exact hl (qd i) (qd j)
theorem qxz {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : q0 n s → ℝ} {x : q0 n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n → Quaternion ℝ, q4 e u x = a • q4 e r x +
      Matrix.of (fun i j ↦ q1g e r x i * star (l j)) +
      Matrix.of (fun i j ↦ l i * star (q1g e r x j)) := by
  obtain ⟨l, hl⟩ := qOu hr hu hrne hzero hfactor
  refine ⟨KAF.qZ e l, ?_⟩
  simp only [q4, q1g, hl, KAF.qbk,
    KAF.q9b, KAF.qMP]
theorem qkZ {n : ℕ} (a : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    qC (a • A) z = a • qC A z := by
  simp [qC, Finset.smul_sum]
theorem qpD {n : ℕ} (g l z : Fin n → Quaternion ℝ) :
    qC (Matrix.of (fun i j ↦ g i * star (l j))) z =
      (∑ i, star (z i) * g i) * (∑ j, star (l j) * z j) := by
  simp only [qC, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem qOv {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : q0 n s → ℝ} {x : q0 n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (z : Fin n → Quaternion ℝ)
    (hz : ∑ i, star (q1g e r x i) * z i = 0) :
    qC (q4 e u x) z =
      a • qC (q4 e r x) z := by
  obtain ⟨l, hl⟩ := qxz e hr hu hrne hzero hfactor
  have hz' : ∑ i, star (z i) * q1g e r x i = 0 := by
    simpa only [star_sum, star_mul, star_star, star_zero] using congrArg star hz
  rw [hl, qf9, qf9, qkZ,
    qpD, qpD, hz', hz]
  simp
end KAE
end
end
section
noncomputable section
namespace KAB
open Matrix KAE
open scoped MatrixOrder ComplexOrder
def qpE (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv := by intro i; refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv := by rintro (a | i); cases a; rfl; rfl
def qxA (n : ℕ) :
    Fin (n + 1) × Fin 2 ≃ (Unit × Fin 2) ⊕ (Fin n × Fin 2) :=
  (Equiv.prodCongr (qpE n) (Equiv.refl (Fin 2))).trans
    (Equiv.sumProdDistrib Unit (Fin n) (Fin 2))
def q6k {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  (Matrix.fromBlocks A B C D).submatrix (qpE n) (qpE n)
@[simp] theorem qq5905 {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : q6k A B C D 0 0 = A () () := rfl
@[simp] theorem qq5906 {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (j : Fin n) :
    q6k A B C D 0 j.succ = B () j := rfl
@[simp] theorem qq5907 {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i : Fin n) :
    q6k A B C D i.succ 0 = C i () := rfl
@[simp] theorem qq5908 {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i j : Fin n) :
    q6k A B C D i.succ j.succ = D i j := rfl
theorem qpF {I : Type*} [DecidableEq I] :
    q8 (1 : Matrix I I (Quaternion ℝ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    simp [q8, Matrix.one_apply, qoX]
  · simp [q8, hij, qh4]
theorem qOx {n : ℕ}
    (A E : Matrix Unit Unit (Quaternion ℝ))
    (B F : Matrix Unit (Fin n) (Quaternion ℝ))
    (C G : Matrix (Fin n) Unit (Quaternion ℝ))
    (D H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q6k A B C D * q6k E F G H =
      q6k (A * E + B * G) (A * F + B * H)
        (C * E + D * G) (C * F + D * H) := by
  unfold q6k
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
theorem qxB {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (q6k A B C D)ᴴ = q6k Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp only [q6k, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]
theorem qOy {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q8 (q6k A B C D) =
      (Matrix.fromBlocks (q8 A) (q8 B) (q8 C) (q8 D)).submatrix
        (qxA n) (qxA n) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> rfl
theorem qxC {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (q8 (q6k A B C D)).det =
      (Matrix.fromBlocks (q8 A) (q8 B) (q8 C) (q8 D)).det := by
  rw [qOy, Matrix.det_submatrix_equiv_self]
theorem qOz {n : ℕ}
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) :
    (q8 (q6k (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
      (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).det = 1 := by
  rw [qxC, qpF, qpF,
    qdV, Matrix.det_fromBlocks_zero₂₁]
  simp
def q4C {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  q6k (s • (1 : Matrix Unit Unit (Quaternion ℝ))) 0 0 D
theorem qpG {n : ℕ} (s : ℝ)
    {D : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hD : D.IsHermitian) :
    (q4C s D).IsHermitian := by
  rw [Matrix.IsHermitian, q4C, qxB]
  simp only [qcm, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero]
  rw [hD]
theorem qxD {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin (n + 1) → Quaternion ℝ) :
    (KAE.qC (q4C s D) z).re =
      s * Quaternion.normSq (z 0) + (KAE.qC D (fun i ↦ z i.succ)).re := by
  have h : KAE.qC (q4C s D) z =
      star (z 0) * (s • (1 : Quaternion ℝ)) * z 0 +
        KAE.qC D (fun i ↦ z i.succ) := by
    simp [KAE.qC, Fin.sum_univ_succ, q4C]
  rw [h]
  change (star (z 0) * (s • (1 : Quaternion ℝ)) * z 0).re + _ = _
  congr 1
  simp [Quaternion.star_mul_self]
theorem qOA {n : ℕ} {s : ℝ}
    (hs : 0 < s) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (q8 D).PosDef) : (q8 (q4C s D)).PosDef := by
  have hDH := q51 hD.isHermitian
  apply (qad (qpG s hDH)).mpr
  intro z hz
  rw [qxD]
  have hn : 0 ≤ s * Quaternion.normSq (z 0) := mul_nonneg hs.le Quaternion.normSq_nonneg
  have ht := (q6j hDH).mp hD.posSemidef (fun i ↦ z i.succ)
  by_cases htail : (fun i : Fin n ↦ z i.succ) = 0
  · have hz0 : z 0 ≠ 0 := by
      intro he
      apply hz
      funext i
      refine Fin.cases he (fun j ↦ ?_) i
      exact congrFun htail j
    have hp : 0 < Quaternion.normSq (z 0) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hz0))
    exact add_pos_of_pos_of_nonneg (mul_pos hs hp) ht
  · exact add_pos_of_nonneg_of_pos hn ((qad hDH).mp hD _ htail)
theorem qOB {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (q8 (q4C 1 D)).det = (q8 D).det := by
  unfold q4C
  rw [one_smul, qxC, qpF,
    qdV, qdV, Matrix.det_fromBlocks_zero₂₁]
  simp
theorem qOC {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (q8 D).PosDef) :
    qa (n + 1) (q4C 1 D) = qa n D := by
  have hp := qOA (by norm_num : (0 : ℝ) < 1) D hD
  have hsq := qkW (q4C 1 D) hp
  rw [qOB] at hsq
  have hsqD := qkW D hD
  have ha := q58 (q4C 1 D) hp
  have hb := q58 D hD
  nlinarith
theorem qxE {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q4C s D = q4C 0 D + s • q2v (n + 1) 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [q4C, q2v]
theorem qOD {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    qa (n + 1) (q4C 0 D) = 0 := by
  apply qwU (n + 1) (q4C 0 D)
    (qpG 0 hD) (Pi.single 0 1) 0 (by simp)
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, q4C]
theorem qOE {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (q8 D).PosDef) :
    qa (n + 1) (q4C s D) = s * qa n D := by
  have h0 := qOD D (q51 hD.isHermitian)
  have h1 : q4C 0 D + q2v (n + 1) 0 = q4C 1 D := by
    simpa using (qxE 1 D).symm
  rw [qxE, qp5, h0, h1,
    qOC D hD]
  ring
end KAB
end
end
section
noncomputable section
namespace KAB
open Matrix KAE
open scoped MatrixOrder ComplexOrder
def q7B {n : ℕ} (c : Fin n → Quaternion ℝ) :
    Matrix (Fin n) Unit (Quaternion ℝ) := fun i _ ↦ c i
def q6D {n : ℕ} (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  q6k (ell • (1 : Matrix Unit Unit (Quaternion ℝ)))
    (q7B c)ᴴ (q7B c) D
def qdY {n : ℕ} (B : Matrix Unit (Fin n) (Quaternion ℝ)) :=
  q6k (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
    (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))
theorem qpH {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian) :
    A = q6D (A 0 0).re (fun i ↦ A i.succ 0) (A.submatrix Fin.succ Fin.succ) := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · change A 0 0 = (A 0 0).re • (1 : Quaternion ℝ)
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
    exact Quaternion.star_eq_self.mp (congrFun (congrFun hA 0) 0)
  · change A 0 j.succ = star (A j.succ 0)
    exact (congrFun (congrFun hA 0) j.succ).symm
  · rfl
  · rfl
theorem qOF {n : ℕ} (s : ℝ)
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qdY B * q4C s D * (qdY B)ᴴ =
      q6k (s • 1 + B * D * Bᴴ) (B * D) (D * Bᴴ) D := by
  simp only [qdY, q4C, qxB, qOx,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
theorem qOG {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (c : Fin n → Quaternion ℝ) :
    ((q7B c)ᴴ * C * q7B c) () () = KAE.qC C c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, q7B,
    KAE.qC, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem qOH (A : Matrix Unit Unit (Quaternion ℝ))
    (hA : A.IsHermitian) : A = (A () ()).re • 1 := by
  have hs : star (A () ()) = A () () := congrFun (congrFun hA ()) ()
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  change A () () = (A () ()).re • (1 : Quaternion ℝ)
  rw [← Quaternion.coe_mul_eq_smul, mul_one]
  exact Quaternion.star_eq_self.mp hs
theorem qOI {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (c : Fin n → Quaternion ℝ) :
    (q7B c)ᴴ * C * q7B c = (KAE.qC C c).re • 1 := by
  rw [← qOG]
  apply qOH
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hC, Matrix.mul_assoc]
theorem qxF {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hC : C.IsHermitian) (hDC : D * C = 1) (hCD : C * D = 1) :
    qdY ((q7B c)ᴴ * C) *
      q4C (ell - (KAE.qC C c).re) D *
        (qdY ((q7B c)ᴴ * C))ᴴ = q6D ell c D := by
  rw [qOF]
  have hr : ((q7B c)ᴴ * C) * D = (q7B c)ᴴ := by
    rw [Matrix.mul_assoc, hCD, Matrix.mul_one]
  have hl : D * ((q7B c)ᴴ * C)ᴴ = q7B c := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
      ← Matrix.mul_assoc, hDC, Matrix.one_mul]
  rw [hr, hl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
    ← Matrix.mul_assoc, qOI C hC c]
  rw [← add_smul, sub_add_cancel]
  rfl
theorem qpI {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (q8 D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    qa (n + 1) (q6D ell c D) =
      (ell - (KAE.qC C c).re) * qa n D := by
  have hC := q51 (qf8 n D C hD hDC).isHermitian
  have h := qdS (n + 1)
    (q4C (ell - (KAE.qC C c).re) D)
    (qdY ((q7B c)ᴴ * C))
  rw [qxF ell c D C hC hDC hCD] at h
  rw [qdY, qOz, Complex.one_re, one_mul,
    qOE _ D hD] at h
  exact h
theorem qxG {n : ℕ} (ell t : ℝ)
    (c : Fin n → Quaternion ℝ) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    q6D ell c D + t • q2v (n + 1) 0 =
      q6D (ell + t) c D := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [q6D, q2v, add_smul]
theorem qxH {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (q8 D).PosDef) :
    (q18 (n + 1) (q6D ell c D) 0 0).re = qa n D := by
  obtain ⟨C,hDC,hCD⟩ := qae D hD
  rw [qhf]
  have he := qxG ell 1 c D
  simp only [one_smul] at he
  rw [he, qpI _ _ D C hD hDC hCD,
    qpI _ _ D C hD hDC hCD]
  ring
end KAB
end
end
section
open scoped Matrix
noncomputable section
namespace KAE
abbrev Q := Quaternion ℝ
def q1o {ι : Type*} [Fintype ι] (x y : ι → Q) : Q :=
  ∑ i, star (x i) * y i
def qcs {ι : Type*} [Fintype ι] (ν v : ι → Q) : Matrix ι ι Q :=
  fun a b ↦ v a * star (ν b) - ν a * star (v b) -
    ν a * q1o ν v * star (ν b)
theorem qpK {ι : Type*} [Fintype ι] (x y : ι → Q) :
    star (q1o x y) = q1o y x := by
  simp [q1o, star_sum, star_mul]
theorem qxN (q : Q) (h : q.re = 0) : star q = -q := by
  ext <;> simp [h]
theorem qP1 {ι : Type*} [Fintype ι] (ν v : ι → Q)
    (htangent : (q1o ν v).re = 0) :
    (qcs ν v)ᴴ = -qcs ν v := by
  have ha := qxN (q1o ν v) htangent
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, qcs, Matrix.neg_apply,
    star_sub, star_mul, star_star, ha]
  noncomm_ring
theorem qP2 {ι : Type*} [Fintype ι] (ν v : ι → Q)
    (hunit : q1o ν ν = 1)
    (htangent : (q1o ν v).re = 0) :
    qcs ν v *ᵥ ν = v := by
  have ha := qxN (q1o ν v) htangent
  have hswap : q1o v ν = -q1o ν v := by
    rw [← qpK, ha]
  funext a
  simp only [Matrix.mulVec, dotProduct, qcs, sub_mul,
    Finset.sum_sub_distrib, mul_assoc]
  simp only [← Finset.mul_sum]
  change v a * q1o ν ν -
    ν a * q1o v ν -
    ν a * (q1o ν v * q1o ν ν) = v a
  rw [hunit, hswap]
  noncomm_ring
end KAE
end
end
section
noncomputable section
namespace KAE
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q1s (f : E → ℝ) (e : E) (A : E →L[ℝ] E) (x : E) : ℝ :=
  fderiv ℝ f x (e + A x)
theorem qdZ {f : E → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : E) (A : E →L[ℝ] E) :
    ContDiff ℝ m (q1s f e A) :=
  (hf.fderiv_right hmn).clm_apply (contDiff_const.add A.contDiff)
theorem qpL {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (e : E) (A : E →L[ℝ] E) (v x : E) :
    qe (q1s f e A) v x =
      fderiv ℝ f x (A v) + (fderiv ℝ (fderiv ℝ f) x v) (e + A x) := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  unfold qe q1s
  rw [fderiv_clm_apply (hD x) (hX x)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
theorem qpM {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e : E) (A : E →L[ℝ] E) (v w x : E) :
    (fderiv ℝ (fderiv ℝ (q1s f e A)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) (e + A x) +
        (fderiv ℝ (fderiv ℝ f) x v) (A w) +
        (fderiv ℝ (fderiv ℝ f) x w) (A v) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hXf : ContDiff ℝ 2 (q1s f e A) := qdZ hf (by norm_num) e A
  have hD1 := (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y ↦ fderiv ℝ f y (A w)) :=
    hD1.clm_apply (differentiable_const (A w))
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  have hfirst : qe (q1s f e A) w =
      fun y ↦ fderiv ℝ f y (A w) + (fderiv ℝ (fderiv ℝ f) y w) (e + A y) := by
    funext y
    exact qpL hf2 e A w y
  rw [← q4N hXf v w x, hfirst]
  unfold qe
  have hadd : fderiv ℝ (fun y ↦ fderiv ℝ f y (A w) +
      (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) x +
        fderiv ℝ (fun y ↦ (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x :=
    ((hQ x).hasFDerivAt.add ((hP x).clm_apply (hX x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (differentiableAt_const (A w)),
    fderiv_clm_apply (hP x) (hX x),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm]
theorem ql3 {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e v w x : E) :
    (fderiv ℝ (fderiv ℝ (qe f e)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) e := by
  have heq : q1s f e 0 = qe f e := by
    funext y
    simp [q1s, qe]
  have h := qpM hf e 0 v w x
  rw [heq] at h
  simpa using h
end Calculus
end KAE
end
end
section
open scoped Matrix
noncomputable section
namespace KAE
open KAF
def q17 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B
def q31 {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  fun i j ↦ (star (KAF.q3 i.2) * A i.1 j.1 * KAF.q3 j.2).re
def q6E (n s : ℕ) (e : Fin s → Q) : Matrix (Fin n) (Fin n × Fin s) Q :=
  fun a j ↦ if a = j.1 then e j.2 else 0
def q1t {ι κ : Type*} (H : Matrix ι κ ℝ) : Matrix ι κ Q :=
  H.map (algebraMap ℝ Q)
theorem qe0 {ι κ : Type*} (H : Matrix ι κ ℝ) (i : ι) (j : κ) :
    q1t H i j = H i j • (1 : Q) := by
  simp only [q1t, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]
theorem qpN {ι κ η : Type*} [Fintype κ]
    (H : Matrix ι κ ℝ) (B : Matrix κ η ℝ) : q1t (H * B) = q1t H * q1t B := by
  apply Matrix.ext
  intro i j
  simp only [q1t, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
theorem qP3 {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix (Fin n × Fin s) ι Q) (a : Fin n) (j : ι) :
    (q6E n s e * B) a j = ∑ α, e α * B (a, α) j := by
  classical
  simp [q6E, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]
theorem qxO {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix ι (Fin n × Fin s) Q) (i : ι) (a : Fin n) :
    (B * (q6E n s e)ᴴ) i a = ∑ α, B i (a, α) * star (e α) := by
  classical
  simp [q6E, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite]
theorem qP4 (q : Q) (α : Fin 4) :
    (∑ β, (star (KAF.q3 α) * q * KAF.q3 β).re • star (KAF.q3 β)) =
      star (KAF.q3 α) * q := by
  generalize star (KAF.q3 α) * q = p
  rw [Fin.sum_univ_four]
  apply Quaternion.ext <;> simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_star, Quaternion.re_mul, Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_star, Quaternion.imI_mul, Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_star, Quaternion.imJ_mul, Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_star, Quaternion.imK_mul, KAF.expandfourSlotsre, KAF.expandfourSlotsimI, KAF.expandfourSlotsimJ, KAF.expandfourSlotsimK, smul_eq_mul] <;> norm_num <;> simp
theorem qfm {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    KAF.qW e H = q6E n s e * q1t H * (q6E n s e)ᴴ := by
  classical
  apply Matrix.ext
  intro a b
  rw [qxO]
  simp_rw [qP3, qe0, mul_smul_comm, mul_one,
    Finset.sum_mul, smul_mul_assoc]
  unfold KAF.qW
  rw [Finset.sum_comm]
theorem qxP {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q1t (q31 A) * (q6E n 4 KAF.q3)ᴴ =
      (q6E n 4 KAF.q3)ᴴ * A := by
  classical
  apply Matrix.ext
  rintro ⟨a, α⟩ b
  rw [qxO]
  have hr : ((q6E n 4 KAF.q3)ᴴ * A) (a, α) b = star (KAF.q3 α) * A a b := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, q6E, apply_ite, ite_mul]
  rw [hr]
  simp_rw [qe0, smul_mul_assoc, one_mul]
  exact qP4 (A a b) α
theorem qP5 {n : ℕ}
    (H : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ)
    (A : Matrix (Fin n) (Fin n) Q) :
    KAF.qW KAF.q3 (H * q31 A) = KAF.qW KAF.q3 H * A := by
  rw [qfm, qfm]
  rw [qpN, Matrix.mul_assoc, Matrix.mul_assoc, qxP]
  simp only [Matrix.mul_assoc]
theorem qpO {ι κ : Type*} (H : Matrix ι κ ℝ) :
    q1t Hᵀ = (q1t H)ᴴ := by
  apply Matrix.ext
  intro i j
  simp [q1t, Matrix.conjTranspose_apply]
theorem qpP {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    KAF.qW e Hᵀ = (KAF.qW e H)ᴴ := by
  rw [qfm, qfm]
  simp only [qpO, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
theorem qxQ {n s : ℕ} (f : q0 n s → ℝ)
    (B : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (x : q0 n s)
    (i j : Fin n × Fin s) :
    (fderiv ℝ (fderiv ℝ f) x (qd i))
      (q17 B (qd j)) = (qT f x * B) i j := by
  classical
  have hB (k : Fin n × Fin s) : (q17 B (qd j)) k = B k j := by
    simp [q17, qd, Matrix.mulVec, dotProduct]
  rw [← qkF]
  simp_rw [hB]
  simp [qd, Matrix.mul_apply]
theorem qP6 {n s : ℕ} {f : q0 n s → ℝ}
    (hf : ContDiff ℝ 3 f) (e x : q0 n s)
    (B : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    qT (q1s f e (q17 B)) x =
      qT (qe f (e + q17 B x)) x +
        qT f x * B + (qT f x * B)ᵀ := by
  apply Matrix.ext
  intro i j
  change (fderiv ℝ (fderiv ℝ (q1s f e (q17 B))) x
      (qd i)) (qd j) =
    (fderiv ℝ (fderiv ℝ (qe f (e + q17 B x))) x
      (qd i)) (qd j) +
        (qT f x * B) i j + (qT f x * B) j i
  rw [qpM hf, ql3 hf,
    qxQ, qxQ]
theorem qP7 {n : ℕ} {f : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (e x : q0 n 4)
    (A : Matrix (Fin n) (Fin n) Q) :
    q4 KAF.q3 (q1s f e (q17 (q31 A))) x =
      q4 KAF.q3
        (qe f (e + q17 (q31 A) x)) x +
          q4 KAF.q3 f x * A + Aᴴ * q4 KAF.q3 f x := by
  unfold q4
  rw [qP6 hf, KAF.qbk, KAF.qbk,
    qpP]
  simp_rw [qP5]
  rw [Matrix.conjTranspose_mul]
  rw [KAF.qh8 KAF.q3 _ (qbl (hf.of_le (by norm_num)).contDiffAt)]
end KAE
end
end
section
noncomputable section
namespace KAE
open KAF KAB
open scoped Matrix ComplexOrder
theorem q8y {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
theorem qhb (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring
theorem qTj {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ) :
    (∑ i, ((C * KAF.outer g) i i).re) = (qC C g).re := by
  simp only [Matrix.mul_apply, KAF.outer, qC, q8y]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using qhb (C i j * g j) (star (g i))
theorem qzC {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ)
    (hA : (KAB.q8 A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < KAB.qa n A) (hg : g ≠ 0) :
    0 < KAB.qr n A (KAF.outer g) := by
  have hC := KAB.qf8 n A C hA hAC
  have hq := (KAB.qad (KAB.q51 hC.isHermitian)).mp hC g hg
  rw [KAB.qf7 n A (KAF.outer g) C (KAB.q51 hA.isHermitian)
    (KAF.qcn g) hAC hCA, qTj]
  exact mul_pos hdet hq
end KAE
end
end
section
open Set Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qlo
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hpos : ∀ x ∈ K, ∀ v ≠ 0, 0 < q x v)
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ q x v := by
  obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
    (hKne.prod hsphere) hq
  have hpnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  have hpne : p.2 ≠ 0 := by intro h; simp [h] at hpnorm
  refine ⟨q p.1 p.2, hpos p.1 hp.1 p.2 hpne, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.ge
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q p.1 p.2 ≤ q x u :=
      hmin (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)
    calc
      q p.1 p.2 * ‖v‖ ^ 2 ≤ q x u * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hqu (sq_nonneg _)
      _ = q x (‖v‖ • u) := (mul_comm _ _).trans (hscale x hx ‖v‖ u).symm
      _ = q x v := by rw [hvu]
theorem qTm
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v, q x v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨p, hp, hmax⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMaxOn
    (hKne.prod hsphere) hq
  refine ⟨|q p.1 p.2| + 1, by positivity, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.le
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q x u ≤ |q p.1 p.2| + 1 :=
      (hmax (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)).trans
        ((le_abs_self _).trans (by linarith))
    calc
      q x v = q x (‖v‖ • u) := by rw [hvu]
      _ = ‖v‖ ^ 2 * q x u := hscale x hx ‖v‖ u
      _ ≤ ‖v‖ ^ 2 * (|q p.1 p.2| + 1) := mul_le_mul_of_nonneg_left hqu (sq_nonneg _)
      _ = (|q p.1 p.2| + 1) * ‖v‖ ^ 2 := mul_comm _ _
def qcE {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (ξ : q0 n s) : ℝ :=
  (qC C (KAF.qZ e ξ)).re
theorem qzD {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r : ℝ) (ξ : q0 n s) :
    KAF.qZ e (r • ξ) = r • KAF.qZ e ξ := by
  funext a
  simp [KAF.qZ, Finset.smul_sum, smul_smul, PiLp.smul_apply]
theorem qzE {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    qC C (r • g) = r ^ 2 • qC C g := by
  simp [qC, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]
theorem qTn {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (r : ℝ) (ξ : q0 n s) :
    qcE e C (r • ξ) = r ^ 2 * qcE e C ξ := by
  simp only [qcE, qzD, qzE]
  rfl
theorem qTo {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (KAF.qZ (m := Fin n) e))
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : (KAB.q8 C).PosDef)
    (ξ : q0 n s) (hξ : ξ ≠ 0) : 0 < qcE e C ξ := by
  apply (KAB.qad (KAB.q51 hC.isHermitian)).mp hC
  intro hg
  have hzero : KAF.qZ e (0 : Fin n × Fin s → ℝ) = 0 := by
    funext a
    simp [KAF.qZ]
  have hfun : (ξ : Fin n × Fin s → ℝ) = 0 := he (hg.trans hzero.symm)
  exact hξ (by ext i; exact congrFun hfun i)
theorem qlp {n : ℕ} (hn : 1 ≤ n) :
    (sphere (0 : q0 n 4) 1).Nonempty := by
  let i : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  refine ⟨qd i, ?_⟩
  simp [qd]
theorem qTp {X : Type*} [TopologicalSpace X]
    {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C) :
    Continuous (fun p : X × q0 n s ↦ qcE e (C p.1) p.2) := by
  unfold qcE qC KAF.qZ
  apply Quaternion.continuous_re.comp
  fun_prop
theorem qTq {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C)
    (hpos : ∀ x ∈ K, (KAB.q8 (C x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : q0 n 4,
      c * ‖ξ‖ ^ 2 ≤ qcE KAF.q3 (C x) ξ := by
  let q : X → q0 n 4 → ℝ := fun x ξ ↦ qcE KAF.q3 (C x) ξ
  have hq : ContinuousOn (fun p : X × q0 n 4 ↦ q p.1 p.2)
      (K ×ˢ sphere 0 1) := (qTp KAF.q3 C hC).continuousOn
  have hp : ∀ x ∈ K, ∀ ξ ≠ 0, 0 < q x ξ := by
    intro x hx ξ hξ
    exact qTo KAF.q3 KAF.qkB (C x) (hpos x hx) ξ hξ
  have hs : ∀ x ∈ K, ∀ (r : ℝ) ξ, q x (r • ξ) = r ^ 2 * q x ξ := by
    intro x hx r ξ
    exact qTn KAF.q3 (C x) r ξ
  exact qlo hK hKne (qlp hn) q hq hp hs
end KAE
end
end
section
noncomputable section
namespace KAA
open Set Matrix _root_.MeasureTheory KAF KAE KAB
open scoped ContDiff Matrix.Norms.Elementwise
theorem qqM {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : KAE.q0 n s → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (KAE.q4 e ψ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hH : ContDiff ℝ ∞ (KAE.qT ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (KAF.q2w e).contDiff.comp hH
end KAA
end
end
section
noncomputable section
namespace KAA
open Set Filter
open scoped Topology Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qax {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {k : ℕ∞} :
    ∃ χ : E → ℝ, ContDiff ℝ k χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0)) := by
  have hd : Disjoint Uᶜ K := disjoint_left.mpr (fun x hx hk => hx (hKU hk))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hU.isClosed_compl hK.isClosed hd (n := k)
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.mp f.contMDiff
  · intro x hx
    exact hf1.filter_mono (nhds_le_nhdsSet hx)
  · intro x hx
    exact hf0.filter_mono (nhds_le_nhdsSet hx)
omit [FiniteDimensional ℝ E] in
theorem qea {U : Set E} (hU : IsOpen U) {k : ℕ∞}
    {χ : E → ℝ} (hχ : ContDiff ℝ k χ)
    (hzero : ∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0))
    {f : E → F} (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
  · apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [hy, zero_smul]
end KAA
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
theorem qie {r f : E → ℝ} {K : Set E} (p : E → E)
    (hr : Continuous r) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    {y : E} (hy : r y < 0) (hmax : IsMaxOn f K y) : IsLocalMax f y := by
  have hnear : ∀ᶠ z in 𝓝 y, r z < 0 := (isOpen_lt hr continuous_const).mem_nhds hy
  filter_upwards [hnear] with z hz
  rw [← hfp z hz.le]
  exact hmax (hrep z hz.le)
end KAE
end
end
section
open Set Module
open scoped Topology
noncomputable section
namespace KAE
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def q2A (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (x : E) : E :=
  e.symm (ZSpan.fract b (e x).1, (e x).2)
def q6 {W : Type*} (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (f : E → W) : Prop :=
  ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (e.symm ((e x).1 + (l : P), (e x).2)) = f x
theorem q6.representative {W : Type*} {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : E → W} (hf : q6 e b f) (x : E) :
    f (q2A e b x) = f x := by
  simpa only [q2A, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    using hf x (-ZSpan.floor b (e x).1)
def q1S (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (C : Set V)
    (r : E → ℝ) : Set E :=
  e.symm '' ((parallelepiped b) ×ˢ C) ∩ {x | r x ≤ 0}
theorem q3Y (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r) :
    IsCompact (q1S e b C r) := by
  apply IsCompact.inter_right _ (isClosed_le hr continuous_const)
  exact (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
theorem q4F (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} {r : E → ℝ} (hr : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) {x : E} (hx : r x ≤ 0) :
    q2A e b x ∈ q1S e b C r := by
  constructor
  · refine ⟨(ZSpan.fract b (e x).1, (e x).2), ⟨?_, hbounded x hx⟩, rfl⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b (e x).1)
  · change r (q2A e b x) ≤ 0
    rw [hr.representative]
    exact hx
end KAE
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qXW {n : ℕ} (hn : 1 ≤ n)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f w : q0 n 4 → ℝ} {K : Set (q0 n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hw : ContDiff ℝ 2 w)
    (hA : ∀ x ∈ interior K, (KAB.q8 (A x)).PosDef)
    (hL : ∀ x ∈ interior K, |qM A f x| ≤ -qM A w x)
    (hbd : ∀ x ∈ K, x ∉ interior K → |f x| ≤ w x) :
    ∀ x ∈ K, |f x| ≤ w x := by
  have hp : ∀ x ∈ K, f x + (-1 : ℝ) • w x ≤ 0 := by
    apply qxp hn hK (hf.add (hw.const_smul (-1 : ℝ))) hA
    · intro x hx
      rw [qcq A hf hw]
      have := (abs_le.mp (hL x hx)).1
      linarith
    · intro x hx hxi
      have := (le_abs_self (f x)).trans (hbd x hx hxi)
      simp only [smul_eq_mul]
      linarith
  have hm : ∀ x ∈ K, (-1 : ℝ) • f x + (-1 : ℝ) • w x ≤ 0 := by
    apply qxp hn hK
      ((hf.const_smul (-1 : ℝ)).add (hw.const_smul (-1 : ℝ))) hA
    · intro x hx
      rw [qcq A (hf.const_smul (-1 : ℝ)) hw,
        qkT A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith
    · intro x hx hxi
      have := (neg_le_abs (f x)).trans (hbd x hx hxi)
      simp only [smul_eq_mul]
      linarith
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  simp only [smul_eq_mul] at hp' hm'
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem qXX {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (KAB.q8 A).PosDef)
    (r₀ : ℝ)
    (hR : (KAB.q8 (R - r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef) :
    r₀ * KAB.qr n A 1 ≤ KAB.qr n A R := by
  have hpos := KAB.qfb A (R - r₀ • 1) hA hR
  have hsplit : KAB.qr n A R =
      KAB.qr n A (R - r₀ • 1) + r₀ * KAB.qr n A 1 := by
    calc
      _ = KAB.qr n A ((R - r₀ • 1) + r₀ • 1) := by rw [sub_add_cancel]
      _ = _ := by rw [KAB.qdT, KAB.q99]
  linarith
theorem qXY {n : ℕ} (hn : 1 ≤ n)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : q0 n 4 → ℝ} {K : Set (q0 n 4)}
    {C M r₀ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (KAB.q8 (A x)).PosDef)
    (hR : ∀ x ∈ interior K, (KAB.q8 (q4 KAF.q3 r x -
      r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior K, |qM A f x| ≤ C * KAB.qr n (A x) 1)
    (hbd : ∀ x ∈ K, x ∉ interior K →
      |f x| ≤ M * ‖x‖ ^ 2 - ((C + 8 * M) / r₀) * r x) :
    ∀ x ∈ K, |f x| ≤ M * ‖x‖ ^ 2 - ((C + 8 * M) / r₀) * r x := by
  let c := (C + 8 * M) / r₀
  have hc : 0 ≤ c := div_nonneg (by positivity) hr₀.le
  have hcr : c * r₀ = C + 8 * M := div_mul_cancel₀ _ hr₀.ne'
  let w : q0 n 4 → ℝ := fun x ↦ M • ‖x‖ ^ 2 + (-c) • r x
  have hq : ContDiff ℝ 2 (fun x : q0 n 4 ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hw : ContDiff ℝ 2 w := (hq.const_smul M).add (hr.const_smul (-c))
  have hresult := qXW hn hK hf hw hA
    (fun x hx ↦ ?_) (fun x hx hxi ↦ ?_)
  · simpa only [w, c, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hresult
  · have hrLower := qXX (A x) (q4 KAF.q3 r x)
      (hA x hx) r₀ (hR x hx)
    have hscaled := mul_le_mul_of_nonneg_left hrLower hc
    have hcancel : c * (r₀ * KAB.qr n (A x) 1) =
        (C + 8 * M) * KAB.qr n (A x) 1 := by rw [← mul_assoc, hcr]
    rw [hcancel] at hscaled
    have hwL : qM A w x =
        M * (8 * KAB.qr n (A x) 1) - c * qM A r x := by
      rw [show w = (fun y ↦ M • ‖y‖ ^ 2 + (-c) • r y) from rfl,
        qcq A (hq.const_smul M) hr,
        qkT A hq]
      simp only [qM, qwH, KAB.q99]
      ring
    rw [hwL]
    have hforce := hL x hx
    change (C + 8 * M) * KAB.qr n (A x) 1 ≤ c * qM A r x at hscaled
    nlinarith
  · simpa only [w, c, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hbd x hx hxi
end KAE
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAE
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qXZ {u w r : E → ℝ} {x v : E}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x)
    (hr : DifferentiableAt ℝ r x) (hux : u x = 0) (hwx : w x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ w y)
    (hinward : fderiv ℝ r x v < 0) : |fderiv ℝ u x v| ≤ fderiv ℝ w x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hslope (f : E → ℝ) (hf : DifferentiableAt ℝ f x) (hfx : f x = 0) :
      Tendsto (fun t : ℝ ↦ f (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
    have hf' : DifferentiableAt ℝ f (x + (0 : ℝ) • v) := by simpa using hf
    simpa [hfx, div_eq_inv_mul] using
      (hf'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    (hslope r hr hrx).eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, |u (x + t • v) / t| ≤ w (x + t • v) / t := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by simpa using (div_lt_iff₀ htpos).mp hn
    simpa only [abs_div, abs_of_pos htpos] using
      div_le_div_of_nonneg_right (hc hrneg) htpos.le
  exact le_of_tendsto_of_tendsto (hslope u hu hux).abs (hslope w hw hwx) hle
end Normed
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem qY0 {u r : E → ℝ} {v : E} {M c : ℝ}
    (hu : DifferentiableAt ℝ u 0) (hr : DifferentiableAt ℝ r 0)
    (hu0 : u 0 = 0) (hr0 : r 0 = 0)
    (hcontrol : ∀ᶠ y in 𝓝 (0 : E), r y < 0 → |u y| ≤ M * ‖y‖ ^ 2 - c * r y)
    (hinward : fderiv ℝ r 0 v < 0) : |fderiv ℝ u 0 v| ≤ -c * fderiv ℝ r 0 v := by
  let w : E → ℝ := fun y ↦ M • ‖y‖ ^ 2 + (-c) • r y
  have hq : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) 0 :=
    ((contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun y : E ↦ ‖y‖ ^ 2)).differentiable (by norm_num)) 0
  have hw := (hq.hasFDerivAt.const_smul M).add (hr.hasFDerivAt.const_smul (-c))
  have hw0 : w 0 = 0 := by simp [w, hr0]
  have hwD : fderiv ℝ w 0 v = -c * fderiv ℝ r 0 v := by
    have heq : fderiv ℝ w 0 = M • fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) 0 +
        (-c) • fderiv ℝ r 0 := hw.fderiv
    rw [heq, fderiv_norm_sq_apply]
    simp
  have hbound : |fderiv ℝ u 0 v| ≤ fderiv ℝ w 0 v := by
    apply qXZ (w := w) hu hw.differentiableAt hr hu0 hw0 hr0 ?_ hinward
    simpa only [w, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hcontrol
  simpa only [hwD] using hbound
theorem qY1 {u r : E → ℝ} {e v : E}
    {A : E →L[ℝ] E} {a M c : ℝ}
    (hu : ContDiff ℝ 2 u) (hr : DifferentiableAt ℝ r 0) (hr0 : r 0 = 0)
    (hfactor : fderiv ℝ u 0 = a • fderiv ℝ r 0)
    (he : fderiv ℝ r 0 e = 0) (hAv : fderiv ℝ r 0 (A v) = 0)
    (hinward : fderiv ℝ r 0 v < 0)
    (hcontrol : ∀ᶠ y in 𝓝 (0 : E), r y < 0 →
      |q1s u e A y| ≤ M * ‖y‖ ^ 2 - c * r y) :
    |fderiv ℝ (fderiv ℝ u) 0 v e| ≤ -c * fderiv ℝ r 0 v := by
  have hX : ContDiff ℝ 1 (q1s u e A) :=
    qdZ hu (by norm_num) e A
  have hX0 : q1s u e A 0 = 0 := by
    simp [q1s, hfactor, he]
  have hDX : fderiv ℝ (q1s u e A) 0 v = fderiv ℝ (fderiv ℝ u) 0 v e := by
    have h := qpL hu e A v (0 : E)
    simpa only [qe, map_zero, add_zero, hfactor, smul_apply,
      smul_eq_mul, hAv, mul_zero, zero_add] using h
  have hb := qY0
    ((hX.differentiable (by norm_num)) 0) hr hX0 hr0 hcontrol hinward
  simpa only [hDX] using hb
end InnerProduct
end KAE
end
end
section
open Set Filter Metric
open scoped Topology ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q5f (r : E → ℝ) (R : ℝ) : Set E :=
  {x | r x ≤ 0} ∩ closedBall 0 R
omit [NormedSpace ℝ E] in
theorem qY2 [ProperSpace E] {r : E → ℝ} (hr : Continuous r) (R : ℝ) :
    IsCompact (q5f r R) := by
  apply (isCompact_closedBall (0 : E) R).of_isClosed_subset
    ((isClosed_le hr continuous_const).inter isClosed_closedBall)
  exact fun _ h ↦ h.2
omit [NormedSpace ℝ E] in
theorem qY3 {r : E → ℝ} (hr : Continuous r)
    {R : ℝ} {x : E} (hrx : r x < 0) (hx : ‖x‖ < R) :
    x ∈ interior (q5f r R) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen ({y | r y < 0} ∩ ball (0 : E) R) :=
    (isOpen_lt hr continuous_const).inter isOpen_ball
  have hm : x ∈ {y | r y < 0} ∩ ball (0 : E) R := ⟨hrx, by simpa using hx⟩
  apply Filter.mem_of_superset (ho.mem_nhds hm)
  intro y hy
  have hry : r y < 0 := hy.1
  exact ⟨hry.le, ball_subset_closedBall hy.2⟩
omit [NormedSpace ℝ E] in
theorem qY4 {r : E → ℝ} (hr : Continuous r)
    {R : ℝ} {x : E} (hx : x ∈ q5f r R)
    (hxi : x ∉ interior (q5f r R)) : r x = 0 ∨ ‖x‖ = R := by
  by_cases h : r x = 0
  · exact Or.inl h
  right
  by_contra hn
  have hnorm : ‖x‖ ≤ R := by simpa using hx.2
  exact hxi (qY3 hr (lt_of_le_of_ne hx.1 h)
    (lt_of_le_of_ne hnorm hn))
omit [NormedSpace ℝ E] in
theorem qY5 {r : E → ℝ} {R : ℝ} (hR : 0 < R) :
    ∀ᶠ y in 𝓝 (0 : E), r y < 0 → y ∈ q5f r R := by
  filter_upwards [ball_mem_nhds (0 : E) hR] with y hy
  exact fun hry ↦ ⟨hry.le, ball_subset_closedBall hy⟩
omit [NormedSpace ℝ E] in
theorem qY6 {r f : E → ℝ} {R C D c : ℝ}
    (hr : Continuous r) (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hlevel : ∀ x ∈ q5f r R, r x = 0 → |f x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ q5f r R, |f x| ≤ D) :
    ∀ x ∈ q5f r R, x ∉ interior (q5f r R) →
      |f x| ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 - c * r x := by
  intro x hx hxi
  have hrad : 0 < R ^ 2 := sq_pos_of_pos hR
  have hDC : 0 ≤ D / R ^ 2 := div_nonneg hD hrad.le
  have hrterm : c * r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx.1
  rcases qY4 hr hx hxi with hrx | hnorm
  · have h := hlevel x hx hrx
    have hm : C * ‖x‖ ^ 2 ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDC) (sq_nonneg ‖x‖)
    exact (h.trans hm).trans (by linarith)
  · have h := hsize x hx
    have hcancel : (D / R ^ 2) * R ^ 2 = D := div_mul_cancel₀ _ hrad.ne'
    have hpos : 0 ≤ C * R ^ 2 := mul_nonneg hC hrad.le
    rw [hnorm]
    nlinarith
theorem qY7 {n : ℕ} (hn : 1 ≤ n)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : q0 n 4 → ℝ} {R C D F r₀ : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior (q5f r R), (KAB.q8 (A x)).PosDef)
    (hconvex : ∀ x ∈ interior (q5f r R),
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior (q5f r R),
      |qM A f x| ≤ F * KAB.qr n (A x) 1)
    (hlevel : ∀ x ∈ q5f r R, r x = 0 → |f x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ q5f r R, |f x| ≤ D) :
    ∀ x ∈ q5f r R, |f x| ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 -
      ((F + 8 * (C + D / R ^ 2)) / r₀) * r x := by
  have hM : 0 ≤ C + D / R ^ 2 := add_nonneg hC (div_nonneg hD (sq_nonneg _))
  apply qXY hn hF hM hr₀
    (qY2 hr.continuous R) hf hr hA hconvex hL
  exact qY6 hr.continuous hR hC hD
    (div_nonneg (by positivity) hr₀.le) hlevel hsize
theorem qY8 {n : ℕ} (hn : 1 ≤ n)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {u r : q0 n 4 → ℝ} {e v : q0 n 4}
    {B : q0 n 4 →L[ℝ] q0 n 4} {a R C D F r₀ : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hu : ContDiff ℝ 3 u) (hr : ContDiff ℝ 2 r) (hr0 : r 0 = 0)
    (hfactor : fderiv ℝ u 0 = a • fderiv ℝ r 0)
    (he : fderiv ℝ r 0 e = 0) (hBv : fderiv ℝ r 0 (B v) = 0)
    (hinward : fderiv ℝ r 0 v < 0)
    (hA : ∀ x ∈ interior (q5f r R), (KAB.q8 (A x)).PosDef)
    (hconvex : ∀ x ∈ interior (q5f r R),
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior (q5f r R),
      |qM A (q1s u e B) x| ≤ F * KAB.qr n (A x) 1)
    (hlevel : ∀ x ∈ q5f r R, r x = 0 →
      |q1s u e B x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ q5f r R, |q1s u e B x| ≤ D) :
    |fderiv ℝ (fderiv ℝ u) 0 v e| ≤
      -((F + 8 * (C + D / R ^ 2)) / r₀) * fderiv ℝ r 0 v := by
  have hbound := qY7 hn hR hC hD hF hr₀
    (qdZ hu (by norm_num) e B) hr hA hconvex hL hlevel hsize
  apply qY1 (hu.of_le (by norm_num))
    ((hr.differentiable (by norm_num)) 0) hr0 hfactor he hBv hinward
  filter_upwards [qY5 (r := r) hR] with y hy
  exact fun hry ↦ hbound y (hy hry)
end KAE
end
end
section
noncomputable section
namespace KAE
open KAF
section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qry (f : E → F) (a x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x = fderiv ℝ (fderiv ℝ f) (a + x) := by
  have hD : fderiv ℝ (fun y ↦ f (a + y)) = fun y ↦ fderiv ℝ f (a + y) :=
    funext fun y ↦ fderiv_comp_add_left a
  rw [hD, fderiv_comp_add_left]
theorem qY9 (f : E → ℝ) (a e x : E) (A : E →L[ℝ] E) :
    q1s (fun y ↦ f (a + y)) e A x =
      q1s f (e - A a) A (a + x) := by
  simp only [q1s, fderiv_comp_add_left]
  have heq : e - A a + A (a + x) = e + A x := by rw [map_add]; abel
  rw [heq]
end Normed
theorem qip {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : q0 n s → ℝ) (a x : q0 n s) :
    q4 e (fun y ↦ f (a + y)) x = q4 e f (a + x) := by
  have heq : qT (fun y ↦ f (a + y)) x = qT f (a + x) := by
    apply Matrix.ext
    intro i j
    change fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x (qd i) (qd j) = _
    rw [qry]
    rfl
  exact congrArg (KAF.qW e) heq
theorem qYa {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : q0 n 4 → ℝ) (a x : q0 n 4) :
    qM (fun y ↦ A (a + y)) (fun y ↦ f (a + y)) x =
      qM A f (a + x) := by
  simp only [qM, qip]
end KAE
end
end
section
open Set Module
noncomputable section
namespace KAE
open KAF
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem q6.comp {W X : Type*} {f : E → W} (hf : q6 e b f)
    (g : W → X) : q6 e b (fun x ↦ g (f x)) := by
  intro x l
  exact congrArg g (hf x l)
omit [Fintype ι] in
theorem q6.add {f g : E → ℝ} (hf : q6 e b f)
    (hg : q6 e b g) : q6 e b (fun x ↦ f x + g x) := by
  intro x l
  exact congrArg₂ (· + ·) (hf x l) (hg x l)
omit [Fintype ι] in
theorem q6.smul {f : E → ℝ} (hf : q6 e b f) (c : ℝ) :
    q6 e b (fun x ↦ c • f x) := hf.comp (fun y ↦ c • y)
theorem q3j (e : E ≃L[ℝ] P × V) (x : E) (l : P) :
    e.symm ((e x).1 + l, (e x).2) = e.symm (l, 0) + x := by
  apply e.injective
  simp only [e.apply_symm_apply, map_add]
  exact Prod.ext (add_comm _ _) (zero_add _).symm
omit [Fintype ι] in
theorem q6.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : q6 e b f) : q6 e b (_root_.fderiv ℝ f) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have htranslate : (fun z ↦ f (t + z)) = f := by
    funext z
    rw [show t + z = e.symm ((e z).1 + (l : P), (e z).2) from
      (q3j e z (l : P)).symm]
    exact hf z l
  rw [q3j]
  change _root_.fderiv ℝ f (t + x) = _root_.fderiv ℝ f x
  calc
    _ = _root_.fderiv ℝ (fun z ↦ f (t + z)) x := (fderiv_comp_add_left t).symm
    _ = _ := by rw [htranslate]
omit [Fintype ι] in
theorem q6.q4 {n s : ℕ}
    {e : q0 n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : q0 n s → ℝ} (hf : q6 e b f)
    (slots : Fin s → Quaternion ℝ) :
    q6 e b (KAE.q4 slots f) := by
  intro x l
  unfold KAE.q4 KAE.qT
  rw [hf.fderiv.fderiv x l]
end KAE
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qBm {n : ℕ}
    {f g r : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : q0 n 4}
    (hrpos : (KAB.q8 (q4 KAF.q3 r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (KAB.q8 (q4 KAF.q3 g x - q4 KAF.q3 f x)).PosDef := by
  let F : q0 n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := KAB.qpd KAF.q3
    (qpb hF hmax)
  have hn : KAF.qW KAF.q3 (-qT F x) = -q4 KAF.q3 F x := by
    rw [← neg_one_smul ℝ (qT F x), KAF.q9b]
    simp only [q4, neg_one_smul]
  rw [hn] at hN
  have hHF : q4 KAF.q3 F x =
      q4 KAF.q3 f x + (-1 : ℝ) • q4 KAF.q3 g x +
        ε • q4 KAF.q3 r x := by
    dsimp only [F]
    rw [q5J KAF.q3 (hf.add (hg.const_smul (-1 : ℝ))) hr,
      q5J KAF.q3 hf hg]
  have hgap : q4 KAF.q3 g x - q4 KAF.q3 f x =
      -q4 KAF.q3 F x + ε • q4 KAF.q3 r x := by
    rw [hHF]
    module
  rw [hgap, KAB.q5Y, KAB.q49]
  exact Matrix.PosDef.posSemidef_add hN (hrpos.smul hε)
theorem qYb {n : ℕ} (hn : 1 ≤ n)
    {f g r : q0 n 4 → ℝ} {K : Set (q0 n 4)}
    (p : q0 n 4 → q0 n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (KAB.q8 (q4 KAF.q3 r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (KAB.q8 (q4 KAF.q3 f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      KAB.qa n (q4 KAF.q3 g x) ≤ KAB.qa n (q4 KAF.q3 f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : q0 n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hF.continuous.continuousOn
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := qie p hr.continuous hrep hFp hyneg hmax
      have hgap := qBm hf hg hr hε (hrpos y hyneg) hlocal
      have hne : q4 KAF.q3 g y ≠ q4 KAF.q3 f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, KAB.q8, KAB.q2k] at hr
      have hlt := KAB.qpf
        (q4 KAF.q3 f y) (q4 KAF.q3 g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 :=
    le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle
section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qlY {n : ℕ} (hn : 1 ≤ n)
    (e : q0 n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : q6 e b r) (hfper : q6 e b f)
    (hgper : q6 e b g)
    (hrpos : ∀ x, r x < 0 → (KAB.q8 (q4 KAF.q3 r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (KAB.q8 (q4 KAF.q3 f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      KAB.qa n (q4 KAF.q3 g x) ≤ KAB.qa n (q4 KAF.q3 f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact qYb hn (q2A e b)
    (q3Y e b hC hr.continuous) inter_subset_right hf hg hr
    (fun x hx ↦ q4F e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd
end Lattice
end KAE
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qYc {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f K) {x₀ : E} (hx₀ : x₀ ∈ K)
    (_hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (_hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (l : E →L[ℝ] ℝ) (hl : ‖l‖ * R < -f x₀) :
    ∃ y ∈ interior K, ∀ z ∈ K, f y + l (z - y) ≤ f z := by
  let g : E → ℝ := fun x ↦ f x - l (x - x₀)
  have hg : ContinuousOn g K := hf.sub (l.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x₀, hx₀⟩ hg
  have hyi : y ∈ interior K := by
    by_contra hyn
    have hb := hboundary y hy hyn
    have hmy : f y - l (y - x₀) ≤ f x₀ := by
      have h : g y ≤ g x₀ := hmin hx₀
      simpa only [g, sub_self, map_zero, sub_zero] using h
    have hly : l (y - x₀) ≤ ‖l‖ * R :=
      (le_abs_self _).trans ((l.le_opNorm (y - x₀)).trans
        (mul_le_mul_of_nonneg_left (hradius y hy) (norm_nonneg l)))
    linarith
  refine ⟨y, hyi, ?_⟩
  intro z hz
  have h : f y - l (y - x₀) ≤ f z - l (z - x₀) := hmin hz
  simp only [map_sub] at h ⊢
  linarith
theorem qYd {K : Set E} {f : E → ℝ} {y : E}
    (hy : y ∈ interior K) (hf : DifferentiableAt ℝ f y) (l : E →L[ℝ] ℝ)
    (hsupport : ∀ z ∈ K, f y + l (z - y) ≤ f z) : fderiv ℝ f y = l := by
  have hmin : IsLocalMin (fun z ↦ f z - l z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    have h := hsupport z hz
    rw [map_sub] at h
    linarith
  have hd := hf.hasFDerivAt.sub l.hasFDerivAt
  have hz : fderiv ℝ f y - l = 0 := hd.fderiv.symm.trans hmin.fderiv_eq_zero
  exact sub_eq_zero.mp hz
def qcU (K : Set E) (f : E → ℝ) : Set E :=
  {y | y ∈ interior K ∧ ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z}
theorem qYe {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {y : E} (hy : y ∈ qcU K f) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) y v v := by
  let l := fderiv ℝ f y
  have hmax : IsLocalMax (fun z ↦ l z - f z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy.1] with z hz
    have h := hy.2 z hz
    change f y + l (z - y) ≤ f z at h
    rw [map_sub] at h
    linarith
  have hf₁ := hf.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun z ↦ l z - f z) = fun z ↦ l - fderiv ℝ f z := by
    funext z
    exact (l.hasFDerivAt.sub (hf₁ z).hasFDerivAt).fderiv
  have hD₂ : fderiv ℝ (fun z ↦ l - fderiv ℝ f z) y = -fderiv ℝ (fderiv ℝ f) y := by
    have hd : HasFDerivAt (fun z ↦ l - fderiv ℝ f z)
        (0 - fderiv ℝ (fderiv ℝ f) y) y :=
      (hasFDerivAt_const l y).sub (hf₂ y).hasFDerivAt
    simpa only [zero_sub] using hd.fderiv
  have h := KAE.qkE (l.contDiff.sub hf) hmax v
  rw [hD, hD₂] at h
  simpa using h
theorem qYf {K : Set E} {f : E → ℝ}
    (hf : Continuous f) (hDf : Continuous (fderiv ℝ f)) :
    IsClosed {y | ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z} := by
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  exact isClosed_le (hf.add (hDf.clm_apply (continuous_const.sub continuous_id))) continuous_const
theorem qYg {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E →L[ℝ] ℝ) (-f x₀ / R) ⊆ fderiv ℝ f '' qcU K f := by
  intro l hl
  have hl' : ‖l‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hl)
  obtain ⟨y, hy, hsupport⟩ := qYc hK hf.continuous.continuousOn
    hx₀ hnegative hboundary hR hradius l hl'
  have heq := qYd hy (hf y) l hsupport
  exact ⟨y, ⟨hy, by simpa only [heq] using hsupport⟩, heq⟩
end KAD
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
theorem qYh {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (qcU K f) := by
  have hDf : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  exact isOpen_interior.measurableSet.inter
    (qYf hf.continuous hDf).measurableSet
omit [MeasurableSpace E] [BorelSpace E] in
theorem qYi {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' qcU K f := by
  intro v hv
  have hl : InnerProductSpace.toDual ℝ E v ∈ Metric.ball 0 (-f x₀ / R) := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  obtain ⟨y, hy, heq⟩ := qYg hK hf hx₀ hnegative
    hboundary hR hradius hl
  refine ⟨y, hy, ?_⟩
  simp only [gradient, heq, LinearIsometryEquiv.symm_apply_apply]
end KAD
end
end
section
open Matrix
noncomputable section
namespace KAD
theorem qYj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    |A.det| ≤ A.trace ^ Fintype.card ι := by
  rw [abs_of_nonneg hA.det_nonneg, hA.isHermitian.det_eq_prod_eigenvalues,
    hA.isHermitian.trace_eq_sum_eigenvalues]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤
        ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j := by
      apply Finset.prod_le_prod
      · intro i _
        exact hA.eigenvalues_nonneg i
      · intro i _
        exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = _ := by simp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qYk (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsPositive) :
    |A.det| ≤ (LinearMap.trace ℝ E A.toLinearMap) ^ Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hM := (LinearMap.posSemidef_toMatrix_iff b).mpr hA
  have h := qYj hM
  simpa only [LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace,
    Fintype.card_fin] using h
end KAD
end
end
section
open Set InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem q8Q {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x (hf₂ x).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
theorem q8d {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ v (fderiv ℝ (gradient f) x w)
  rw [real_inner_comm (fderiv ℝ (gradient f) x w) v,
    q8Q hf, q8Q hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
theorem qrz {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ qcU K f) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
  refine ⟨q8d hf x, ?_⟩
  intro v
  change 0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v
  rw [q8Q hf]
  exact qYe hf hx v
theorem qrA {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient f) x).toLinearMap = Laplacian.laplacian f x := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  change inner ℝ (fderiv ℝ (gradient f) x (b i)) (b i) = _
  rw [q8Q hf]
  simp [iteratedFDeriv_two_apply]
theorem qYl {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ qcU K f) :
    |(fderiv ℝ (gradient f) x).det| ≤ Laplacian.laplacian f x ^ Module.finrank ℝ E := by
  have h := qYk _ (qrz hf hx)
  rwa [qrA hf] at h
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qBn (A H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsPositive) {lam : ℝ}
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v)) :
    lam * LinearMap.trace ℝ E H.toLinearMap ≤
      LinearMap.trace ℝ E (A.comp H).toLinearMap := by
  let b := hH.isSymmetric.eigenvectorBasis rfl
  let e := hH.isSymmetric.eigenvalues rfl
  have he (i : Fin (Module.finrank ℝ E)) : 0 ≤ e i := by
    exact eigenvalue_nonneg_of_nonneg (hH.isSymmetric.hasEigenvalue_eigenvalues rfl i)
      hH.re_inner_nonneg_right
  have hHb (i : Fin (Module.finrank ℝ E)) : H (b i) = e i • b i :=
    hH.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hH.isSymmetric.trace_eq_sum_eigenvalues rfl, LinearMap.trace_eq_sum_inner _ b]
  change lam * (∑ i, e i) ≤ ∑ i, inner ℝ (b i) (A (H (b i)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change lam * e i ≤ inner ℝ (b i) (A (H (b i)))
  rw [hHb, map_smul, real_inner_smul_right]
  have ha : lam ≤ inner ℝ (b i) (A (b i)) := by
    simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left ha (he i)
def qp (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((A x).comp (fderiv ℝ (gradient f) x)).toLinearMap
theorem qYm {K : Set E}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (A : E → E →L[ℝ] E)
    {x : E} (hx : x ∈ qcU K f) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    Laplacian.laplacian f x ≤ qp A f x / lam := by
  have h := qBn (A x) (fderiv ℝ (gradient f) x)
    (qrz hf hx) hA
  rw [qrA hf] at h
  exact (le_div_iff₀ hlam).mpr (by simpa only [qp, mul_comm] using h)
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qep {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) :=
  (toDual ℝ E).symm.differentiable.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
theorem qYn {f : E → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (x : E) :
    gradient (fun y ↦ c - f y) x = -gradient f x := by
  simp only [gradient, ((hf x).hasFDerivAt.const_sub c).fderiv, map_neg]
theorem qlZ (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    qp A (fun y ↦ c - f y) x = -qp A f x := by
  have hg : gradient (fun y ↦ c - f y) = fun y ↦ -gradient f y :=
    funext (qYn (hf.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ c - f y)) x = -fderiv ℝ (gradient f) x := by
    rw [hg]
    exact ((qep hf x).hasFDerivAt.neg).fderiv
  unfold qp
  rw [hD, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]
theorem qBo {f g : E → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (c : ℝ) (x : E) :
    gradient (fun y ↦ f y + c • g y) x = gradient f x + c • gradient g x := by
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) x =
      fderiv ℝ f x + c • fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add ((hg x).hasFDerivAt.const_smul c)).fderiv
  simp only [gradient, hD, map_add, map_smul]
theorem qbB (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    qp A (fun y ↦ f y + c • g y) x =
      qp A f x + c * qp A g x := by
  have hgrad : gradient (fun y ↦ f y + c • g y) =
      fun y ↦ gradient f y + c • gradient g y :=
    funext (qBo (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ f y + c • g y)) x =
      fderiv ℝ (gradient f) x + c • fderiv ℝ (gradient g) x := by
    rw [hgrad]
    exact ((qep hf x).hasFDerivAt.add
      ((qep hg x).hasFDerivAt.const_smul c)).fderiv
  unfold qp
  rw [hD, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul]
  rfl
theorem qBp (A : E →L[ℝ] E) {L : ℝ}
    (hA : ∀ v : E, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    LinearMap.trace ℝ E A.toLinearMap ≤ L * Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    ∑ i, inner ℝ (b i) (A (b i)) ≤ ∑ _i : Fin (Module.finrank ℝ E), L := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
    _ = _ := by simp [mul_comm]
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def q1k (z : E) (r : ℝ) (x : E) : E := z + r • x
omit [FiniteDimensional ℝ E] in
theorem qrB (z : E) (r : ℝ) :
    ContDiff ℝ ⊤ (q1k z r) := contDiff_const.add (contDiff_id.const_smul r)
omit [FiniteDimensional ℝ E] in
theorem qrC (z : E) (r : ℝ) (x : E) :
    HasFDerivAt (q1k z r) (r • ContinuousLinearMap.id ℝ E) x := by
  change HasFDerivAt (fun y : E ↦ z + r • y) _ x
  have h : HasFDerivAt (fun y : E ↦ z + r • y)
      (0 + r • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_const z x).add ((hasFDerivAt_id x).const_smul r)
  simpa only [zero_add] using h
theorem qBq {f : E → ℝ} (hf : Differentiable ℝ f)
    (z : E) (r : ℝ) (x : E) :
    gradient (fun y ↦ f (q1k z r y)) x = r • gradient f (q1k z r x) := by
  have hd : fderiv ℝ (fun y ↦ f (q1k z r y)) x =
      (fderiv ℝ f (q1k z r x)).comp (r • ContinuousLinearMap.id ℝ E) :=
    ((hf (q1k z r x)).hasFDerivAt.comp x (qrC z r x)).fderiv
  have heq : (fderiv ℝ f (q1k z r x)).comp (r • ContinuousLinearMap.id ℝ E) =
      r • fderiv ℝ f (q1k z r x) := by
    ext v
    simp
  rw [gradient, hd, heq, map_smul]
  rfl
theorem qBr {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) (r : ℝ) (x : E) :
    fderiv ℝ (gradient (fun y ↦ f (q1k z r y))) x =
      r ^ 2 • fderiv ℝ (gradient f) (q1k z r x) := by
  have hg : gradient (fun y ↦ f (q1k z r y)) =
      fun y ↦ r • gradient f (q1k z r y) :=
    funext (qBq (hf.differentiable (by norm_num)) z r)
  have hd : HasFDerivAt (fun y ↦ r • gradient f (q1k z r y))
      (r • (fderiv ℝ (gradient f) (q1k z r x)).comp
        (r • ContinuousLinearMap.id ℝ E)) x :=
    (((qep hf (q1k z r x)).hasFDerivAt.comp x
      (qrC z r x)).const_smul r)
  rw [hg, hd.fderiv]
  ext v
  simp [smul_smul, pow_two]
theorem qm0 (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (z : E) (r : ℝ) (x : E) :
    qp (fun y ↦ A (q1k z r y)) (fun y ↦ f (q1k z r y)) x =
      r ^ 2 * qp A f (q1k z r x) := by
  unfold qp
  rw [qBr hf, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl
theorem qYo (A : E → E →L[ℝ] E) (x : E) :
    qp A (fun _ ↦ 0) x = 0 := by
  simp [qp]
theorem qiq (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    qp A (fun y ↦ c • f y) x = c * qp A f x := by
  simpa only [zero_add, qYo] using
    (qbB A (f := fun _ ↦ 0) contDiff_const hf c x)
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qYp (x : E) : gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  rw [gradient, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  change (toDual ℝ E).symm ((2 : ℕ) • (toDual ℝ E) x) = _
  rw [map_nsmul, LinearIsometryEquiv.symm_apply_apply]
  simp only [two_smul]
omit [FiniteDimensional ℝ E] in
theorem qBs (z : E) : ContDiff ℝ ⊤ (fun y : E ↦ ‖y - z‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
theorem qYq (z x : E) :
    gradient (fun y : E ↦ ‖y - z‖ ^ 2) x = (2 : ℝ) • (x - z) := by
  have hd : Differentiable ℝ (fun y : E ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ : ContDiff ℝ ⊤ (fun y : E ↦ ‖y‖ ^ 2)).differentiable (by simp)
  have h := qBq hd (-z) 1 x
  simpa only [q1k, one_smul, qYp, sub_eq_add_neg, add_comm] using h
theorem qYr (z x : E) :
    fderiv ℝ (gradient (fun y : E ↦ ‖y - z‖ ^ 2)) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
  have hg : gradient (fun y : E ↦ ‖y - z‖ ^ 2) = fun y ↦ (2 : ℝ) • (y - z) :=
    funext (qYq z)
  rw [hg]
  exact (((hasFDerivAt_id x).sub_const z).const_smul (2 : ℝ)).fderiv
theorem qBt (A : E → E →L[ℝ] E) (z x : E) :
    qp A (fun y : E ↦ ‖y - z‖ ^ 2) x =
      2 * LinearMap.trace ℝ E (A x).toLinearMap := by
  rw [qp, qYr]
  have he : (A x).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ E) = (2 : ℝ) • A x := by
    ext v
    simp
  rw [he, ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl
def q8e (z : E) (R : ℝ) (x : E) : ℝ := R ^ 2 - ‖x - z‖ ^ 2
omit [FiniteDimensional ℝ E] in
theorem qm1 (z : E) (R : ℝ) :
    ContDiff ℝ ⊤ (q8e z R) := contDiff_const.sub (qBs z)
theorem qBu (A : E → E →L[ℝ] E) (z x : E) (R : ℝ) :
    qp A (q8e z R) x =
      -2 * LinearMap.trace ℝ E (A x).toLinearMap := by
  change qp A (fun y ↦ R ^ 2 - ‖y - z‖ ^ 2) x = _
  rw [qlZ A ((qBs z).of_le (by simp)),
    qBt]
  ring
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qrD {z x : E} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ Metric.closedBall z R) : 0 ≤ q8e z R x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  dsimp [q8e]
  nlinarith [norm_nonneg (x - z)]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qYs (z x : E) (R : ℝ) : q8e z R x ≤ R ^ 2 := by
  dsimp [q8e]
  nlinarith [sq_nonneg ‖x - z‖]
theorem qrE (A : E →L[ℝ] E) {lam : ℝ}
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v)) :
    lam * Module.finrank ℝ E ≤ LinearMap.trace ℝ E A.toLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    lam * Module.finrank ℝ E = ∑ _i : Fin (Module.finrank ℝ E), lam := by simp [mul_comm]
    _ ≤ ∑ i, inner ℝ (b i) (A (b i)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
theorem qYt (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z x : E) (R : ℝ) {lam K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hLu : qp A u x ≤ 2 * K * lam * Module.finrank ℝ E) :
    qp A (fun y ↦ u y + K • q8e z R y) x ≤ 0 := by
  rw [qbB A hu ((qm1 z R).of_le (by simp)),
    qBu]
  have htr := mul_le_mul_of_nonneg_left (qrE (A x) hA) hK
  nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qYu
    (A : E → E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E}
    (hmax : IsLocalMax f x) (hA : ∀ v : E, 0 ≤ inner ℝ v (A x v)) :
    qp A f x ≤ 0 := by
  have hH : (-fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
    constructor
    · intro v w
      change inner ℝ (-(fderiv ℝ (gradient f) x v)) w = inner ℝ v (-(fderiv ℝ (gradient f) x w))
      rw [inner_neg_left, inner_neg_right]
      exact congrArg (fun t : ℝ => -t) (q8d hf x v w)
    · intro v
      change 0 ≤ inner ℝ (-(fderiv ℝ (gradient f) x v)) v
      rw [inner_neg_left, q8Q hf]
      exact neg_nonneg.mpr (KAE.qkE hf hmax v)
  have ht := qBn (A x) (-fderiv ℝ (gradient f) x) hH
    (lam := 0) (fun v => by simpa using hA v)
  simpa only [zero_mul, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg,
    map_neg, neg_nonneg, qp] using ht
theorem qYv
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (hL : ∀ x ∈ interior K, 0 < qp A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · exact False.elim ((not_lt_of_ge (qYu A hf
      (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)) (hA y hyi))) (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)
theorem qYw
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (htrace : ∀ x ∈ interior K, 0 < LinearMap.trace ℝ E (A x).toLinearMap)
    (hL : ∀ x ∈ interior K, 0 ≤ qp A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  let b := fun y : E => ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hbL (y : E) : qp A b y = 2 * LinearMap.trace ℝ E (A y).toLinearMap := by
    simpa only [sub_zero] using qBt A (0 : E) y
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    apply qYv A hK (hf.add (hb.const_smul ε)) hA _ _ x hx
    · intro y hy
      rw [qbB A hf hb, hbL]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε (mul_pos (by norm_num) (htrace y hy)))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ => f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ => f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  exact sub_nonpos.mp (le_of_tendsto ht he)
theorem qYx
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (htrace : ∀ x ∈ interior K, 0 < LinearMap.trace ℝ E (A x).toLinearMap)
    (hL : ∀ x ∈ interior K, qp A g x ≤ qp A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) : ∀ x ∈ K, f x ≤ g x := by
  have hh := qYw A hK (hf.add (hg.const_smul (-1 : ℝ)))
    (M := 0) hA htrace (fun x hx => ?_) (fun x hx hxi => ?_)
  · intro x hx
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hh x hx
  · rw [qbB A hf hg]
    linarith [hL x hx]
  · simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def q3Z (a : ℝ) (x : E) : ℝ := Real.exp (-a * ‖x‖ ^ 2)
omit [FiniteDimensional ℝ E] in
theorem qBv (a : ℝ) : ContDiff ℝ ⊤ (q3Z (E := E) a) := by
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qBw (a : ℝ) (x : E) : 0 < q3Z a x := Real.exp_pos _
omit [FiniteDimensional ℝ E] in
theorem qBx (a : ℝ) (x : E) :
    HasFDerivAt (q3Z a) ((-2 * a * q3Z a x) • innerSL ℝ x) x := by
  have h : HasFDerivAt (q3Z a)
      (q3Z a x • (-a • ((2 : ℕ) • innerSL ℝ x))) x :=
    (Real.hasDerivAt_exp (-a * ‖x‖ ^ 2)).comp_hasFDerivAt x
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-a))
  have heq : q3Z a x • (-a • ((2 : ℕ) • innerSL ℝ x)) =
      (-2 * a * q3Z a x) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
    ring
  rwa [heq] at h
theorem qYy (a : ℝ) (x : E) :
    gradient (q3Z a) x = (-2 * a * q3Z a x) • x := by
  rw [gradient, (qBx a x).fderiv]
  change (toDual ℝ E).symm ((-2 * a * q3Z a x) • (toDual ℝ E) x) = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
theorem qYz (a : ℝ) (x : E) :
    fderiv ℝ (gradient (q3Z a)) x =
      (-2 * a * q3Z a x) • ContinuousLinearMap.id ℝ E +
        (4 * a ^ 2 * q3Z a x) • rankOne ℝ x x := by
  have hgrad : gradient (q3Z (E := E) a) =
      fun y ↦ (-2 * a * q3Z a y) • y := funext (qYy a)
  rw [hgrad]
  have h : HasFDerivAt (fun y : E ↦ (-2 * a * q3Z a y) • y)
      ((-2 * a * q3Z a x) • ContinuousLinearMap.id ℝ E +
        ((-2 * a) • ((-2 * a * q3Z a x) • innerSL ℝ x)).smulRight x) x :=
    ((qBx a x).const_mul (-2 * a)).smul (hasFDerivAt_id x)
  rw [h.fderiv]
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, rankOne_apply, smul_smul, smul_eq_mul]
  module
theorem qYA (A : E →L[ℝ] E) (x : E) (c d : ℝ) :
    LinearMap.trace ℝ E (A.comp
      (c • ContinuousLinearMap.id ℝ E + d • rankOne ℝ x x)).toLinearMap =
      c * LinearMap.trace ℝ E A.toLinearMap + d * inner ℝ x (A x) := by
  have hop : A.comp (c • ContinuousLinearMap.id ℝ E + d • rankOne ℝ x x) =
      c • A + d • rankOne ℝ (A x) x := by
    ext v
    simp [ContinuousLinearMap.comp_apply, rankOne_apply]
  rw [hop]
  change LinearMap.trace ℝ E
    (c • A.toLinearMap + d • (rankOne ℝ (A x) x).toLinearMap) = _
  rw [map_add, map_smul, map_smul, trace_rankOne]
  rfl
theorem qYB (A : E → E →L[ℝ] E) (a : ℝ) (x : E) :
    qp A (q3Z a) x =
      2 * a * q3Z a x *
        (2 * a * inner ℝ x (A x x) - LinearMap.trace ℝ E (A x).toLinearMap) := by
  rw [qp, qYz, qYA]
  ring
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def q6N (a R : ℝ) (x : E) : ℝ := Real.exp (-a * R ^ 2) - q3Z a x
omit [FiniteDimensional ℝ E] in
theorem qm2 (a R : ℝ) :
    ContDiff ℝ ⊤ (q6N (E := E) a R) :=
  contDiff_const.sub (qBv a)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qBy (a R : ℝ) {x : E} (hx : ‖x‖ = R) :
    q6N a R x = 0 := by simp [q6N, q3Z, hx]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qBz {a : ℝ} (ha : 0 ≤ a) (x : E) :
    q3Z a x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qBA {a : ℝ} (ha : 0 ≤ a) (R : ℝ) (x : E) :
    -1 ≤ q6N a R x := by
  have h := qBz ha x
  have hpos := Real.exp_pos (-a * R ^ 2)
  dsimp [q6N]
  linarith
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qYC {a r R : ℝ} (ha : 0 < a)
    (hr : 0 ≤ r) (hrR : r < R) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ x : E, ‖x‖ ≤ r → q6N a R x ≤ -eta := by
  refine ⟨Real.exp (-a * r ^ 2) - Real.exp (-a * R ^ 2), ?_, ?_⟩
  · apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    have hs : r ^ 2 < R ^ 2 := by nlinarith
    nlinarith
  · intro x hx
    have hs : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
    have he : Real.exp (-a * r ^ 2) ≤ q3Z a x := by
      apply Real.exp_le_exp.mpr
      nlinarith
    dsimp [q6N]
    linarith
theorem qBB (A : E → E →L[ℝ] E) (a R : ℝ) (x : E) :
    qp A (q6N a R) x =
      2 * a * q3Z a x *
        (LinearMap.trace ℝ E (A x).toLinearMap - 2 * a * inner ℝ x (A x x)) := by
  change qp A (fun y ↦ Real.exp (-a * R ^ 2) - q3Z a y) x = _
  rw [qlZ A ((qBv a).of_le (by simp)),
    qYB]
  ring
theorem qBC
    (A : E → E →L[ℝ] E) {a lam L r : ℝ} (R : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (x : E) (hx : r ^ 2 ≤ ‖x‖ ^ 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    qp A (q6N a R) x ≤ 0 := by
  rw [qBB]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonneg (by positivity) (qBw a x).le
  · have htr := qBp (A x) hhi
    have hq := mul_le_mul_of_nonneg_left (hlo x) (show 0 ≤ 2 * a by positivity)
    have hr := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * a * lam by positivity)
    nlinarith
theorem qYD
    (A : E → E →L[ℝ] E) {a lam L : ℝ} (R : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hL : 0 ≤ L) (x : E)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    qp A (q6N a R) x ≤ 2 * a * (L * Module.finrank ℝ E) := by
  rw [qBB]
  have htr := qBp (A x) hhi
  have hq : 0 ≤ inner ℝ x (A x x) :=
    (mul_nonneg hlam (sq_nonneg _)).trans (hlo x)
  have hterm : LinearMap.trace ℝ E (A x).toLinearMap - 2 * a * inner ℝ x (A x x) ≤
      L * Module.finrank ℝ E := by nlinarith
  calc
    _ ≤ (2 * a * q3Z a x) * (L * Module.finrank ℝ E) :=
      mul_le_mul_of_nonneg_left hterm
        (mul_nonneg (by positivity) (qBw a x).le)
    _ ≤ _ := by
      have hg := mul_le_mul_of_nonneg_left (qBz ha x)
        (show 0 ≤ (2 * a) * (L * (Module.finrank ℝ E : ℝ)) by positivity)
      nlinarith only [hg]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def q8R (a R l k : ℝ) (x : E) : ℝ :=
  (-l) • q6N a R x + (-k) • q8e 0 R x
omit [FiniteDimensional ℝ E] in
theorem qYE (a R l k : ℝ) : ContDiff ℝ 2 (q8R (E := E) a R l k) :=
  ((qm2 a R).of_le (by simp)).const_smul (-l) |>.add
    (((qm1 0 R).of_le (by simp)).const_smul (-k))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qYF (a R l k : ℝ) {x : E} (hx : ‖x‖ = R) :
    q8R a R l k x = 0 := by
  simp [q8R, qBy a R hx, q8e, hx]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qYG {a R l k : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hl : 0 ≤ l) (hk : 0 ≤ k) {x : E} (hx : ‖x‖ ≤ R) : q8R a R l k x ≤ l := by
  have hg := mul_le_mul_of_nonneg_left (qBA ha R x) hl
  have hq := mul_nonneg hk (qrD hR
    (show x ∈ Metric.closedBall (0 : E) R by simpa using hx))
  dsimp only [q8R, smul_eq_mul]
  linarith
theorem qYH (A : E → E →L[ℝ] E) (a R l k : ℝ) (x : E) :
    qp A (q8R a R l k) x =
      -l * qp A (q6N a R) x +
        2 * k * LinearMap.trace ℝ E (A x).toLinearMap := by
  unfold q8R
  rw [qbB A
    (((qm2 a R).of_le (by simp)).const_smul (-l))
    ((qm1 0 R).of_le (by simp)),
    qiq A ((qm2 a R).of_le (by simp)),
    qBu]
  ring
theorem qYI (A : E → E →L[ℝ] E)
    {a R l k lam L r : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 ≤ lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (x : E) (hx : r ^ 2 ≤ ‖x‖ ^ 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    2 * k * lam * Module.finrank ℝ E ≤ qp A (q8R a R l k) x := by
  rw [qYH]
  have hg := qBC A R ha hlam hscale x hx hlo hhi
  have ht := mul_le_mul_of_nonneg_left (qrE (A x) hlo)
    (show 0 ≤ 2 * k by positivity)
  have hp : 0 ≤ -l * qp A (q6N a R) x := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr hl) hg
  nlinarith only [ht, hp]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qYJ {a R l k : ℝ} (hl : 0 ≤ l) (x : E) :
    (l * a * Real.exp (-a * R ^ 2) - k) * (R ^ 2 - ‖x‖ ^ 2) ≤ q8R a R l k x := by
  have he : Real.exp (-a * ‖x‖ ^ 2) =
      Real.exp (-a * R ^ 2) * Real.exp (a * (R ^ 2 - ‖x‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * (R ^ 2 - ‖x‖ ^ 2)))
    (Real.exp_pos (-a * R ^ 2)).le
  rw [← he] at hh
  have hlh := mul_le_mul_of_nonneg_left hh hl
  dsimp only [q8R, q6N, q3Z, q8e, smul_eq_mul]
  simp only [sub_zero]
  nlinarith only [hlh]
omit [FiniteDimensional ℝ E] in
theorem qYK {a R l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (v : E) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    (l * a * R * Real.exp (-a * R ^ 2) - 2 * k * R) * t ≤
      q8R a R l k ((t - R) • v) := by
  have hn : ‖(t - R) • v‖ ^ 2 = (R - t) ^ 2 := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hg := qYJ (a := a) (R := R) (k := k) hl ((t - R) • v)
  rw [hn] at hg
  have hc : 0 ≤ l * a * Real.exp (-a * R ^ 2) := by positivity
  have hgaplo : R * t ≤ R ^ 2 - (R - t) ^ 2 := by nlinarith
  have hgaphi : R ^ 2 - (R - t) ^ 2 ≤ 2 * R * t := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hgaplo hc
  have hq := mul_le_mul_of_nonneg_left hgaphi hk
  nlinarith only [hg, hp, hq]
theorem qYL [Nontrivial E]
    (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l k lam L : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrR : r < R)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hlo : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2)
    (hLu : ∀ x, r ≤ ‖x‖ → ‖x‖ < R → qp A u x ≤ 2 * k * lam * Module.finrank ℝ E)
    (hinner : ∀ x, ‖x‖ = r → l ≤ u x) (houter : ∀ x, ‖x‖ = R → 0 ≤ u x) :
    ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → q8R a R l k x ≤ u x := by
  let K : Set E := {x | r ≤ ‖x‖} ∩ Metric.closedBall 0 R
  have hK : IsCompact K := by
    simpa only [K, inter_comm] using (isCompact_closedBall (0 : E) R).inter_right
      (isClosed_le (f := fun _ : E => r) continuous_const continuous_norm)
  have hmem (x : E) : x ∈ K ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ R := by simp [K]
  have hi (x : E) (hx : x ∈ interior K) : ‖x‖ < R := by
    have hiBall : x ∈ interior (Metric.closedBall (0 : E) R) :=
      interior_mono (show K ⊆ Metric.closedBall 0 R from inter_subset_right) hx
    simpa only [interior_closedBall', Metric.mem_ball, dist_zero_right] using hiBall
  have hcompare := qYx A hK (qYE a R l k) hu
    (fun x hx v => (mul_nonneg hlam.le (sq_nonneg ‖v‖)).trans
      (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2 v))
    (fun x hx => (mul_pos hlam (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))).trans_le
      (qrE (A x)
        (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)))
    (fun x hx => (hLu x ((hmem x).mp (interior_subset hx)).1 (hi x hx)).trans
      (qYI A ha hl hk hlam.le hscale x
        (by nlinarith [(hmem x).mp (interior_subset hx)])
        (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)
        (hhi x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)))
    (fun x hx hxi => ?_)
  · intro x hrx hxR
    exact hcompare x ((hmem x).mpr ⟨hrx, hxR⟩)
  · have hx' := (hmem x).mp hx
    by_cases hxr : ‖x‖ = r
    · exact (qYG ha (hr.trans hrR.le) hl hk hx'.2).trans (hinner x hxr)
    by_cases hxR : ‖x‖ = R
    · rw [qYF a R l k hxR]
      exact houter x hxR
    apply False.elim ∘ hxi
    have hU : IsOpen {y : E | r < ‖y‖ ∧ ‖y‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (hU.mem_nhds
      (show r < ‖x‖ ∧ ‖x‖ < R from ⟨lt_of_le_of_ne hx'.1 (Ne.symm hxr), lt_of_le_of_ne hx'.2 hxR⟩))
    intro y hy
    exact (hmem y).mpr ⟨hy.1.le, hy.2.le⟩
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
def qf (v : E) : Set E := {x | ‖x‖ ≤ 1 ∧ 0 ≤ inner ℝ v x}
def q2C (v : E) : Set E := {x | ‖x‖ < 1 ∧ 0 < inner ℝ v x}
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem qm3 (v x : E) (hv : ‖v‖ = 1) :
    ‖x - (inner ℝ v x) • v‖ ≤ ‖x‖ := by
  have he : ‖x - (inner ℝ v x) • v‖ ^ 2 = ‖x‖ ^ 2 - (inner ℝ v x) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm x v]
    ring
  nlinarith [norm_nonneg x, norm_nonneg (x - (inner ℝ v x) • v), sq_nonneg (inner ℝ v x)]
theorem qYM
    (v : E) (hv : ‖v‖ = 1) (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l k lam L : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hRsmall : R ≤ 1 / 4)
    (hr : 0 < r) (hrsmall : r ≤ R / 4) (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hpos : ∀ y ∈ qf v, 0 ≤ u y)
    (hlo : ∀ y ∈ qf v, ∀ w : E, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A y w))
    (hhi : ∀ y ∈ qf v, ∀ w : E, inner ℝ w (A y w) ≤ L * ‖w‖ ^ 2)
    (hLu : ∀ y ∈ q2C v, qp A u y ≤ 2 * k * lam * Module.finrank ℝ E)
    (hinner : ∀ y ∈ Metric.closedBall (R • v) (2 * r), l ≤ u y) :
    ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      (l * a * R * Real.exp (-a * R ^ 2) - 2 * k * R) * inner ℝ v x ≤ u x := by
  intro x hxr ht
  let t := inner ℝ v x
  let w := x - t • v
  let z := w + R • v
  have ht_norm : t ≤ ‖x‖ := by
    simpa only [hv, one_mul] using real_inner_le_norm v x
  have ht_le : t ≤ r := ht_norm.trans hxr
  have hw : ‖w‖ ≤ r := (qm3 v x hv).trans hxr
  have hwv : inner ℝ v w = 0 := by simp [w, t, inner_sub_right, real_inner_smul_right,
    hv]
  have hzv : inner ℝ v z = R := by simp [z, inner_add_right, hwv, real_inner_smul_right,
    hv]
  have hznorm : ‖z‖ ≤ r + R := by
    exact (norm_add_le w (R • v)).trans (add_le_add hw (by simp [norm_smul, hv, abs_of_pos hR]))
  have hheight (y : E) : -‖y‖ ≤ inner ℝ v y := by
    have hh := abs_real_inner_le_norm v y
    rw [hv, one_mul, abs_le] at hh
    exact hh.1
  have hclosed (y : E) (hy : ‖y‖ ≤ R) : z + y ∈ qf v := by
    constructor
    · have hn := (norm_add_le z y).trans (add_le_add hznorm hy)
      nlinarith
    · rw [inner_add_right, hzv]
      linarith [hheight y]
  have hopen (y : E) (hy : ‖y‖ < R) : z + y ∈ q2C v := by
    constructor
    · have hn := (norm_add_le z y).trans (add_le_add hznorm hy.le)
      nlinarith
    · rw [inner_add_right, hzv]
      linarith [hheight y]
  have hutrans : ContDiff ℝ 2 (fun y => u (z + y)) :=
    hu.comp (contDiff_const.add contDiff_id)
  have htrace (y : E) : qp (fun q => A (z + q)) (fun q => u (z + q)) y =
      qp A u (z + y) := by
    simpa only [q1k, one_smul, one_pow, one_mul] using qm0 A hu z 1 y
  have hcomp := qYL (fun y => A (z + y)) hutrans ha hr.le
    (by linarith : r < R) hl hk hlam hscale
    (fun y _ hy => hlo (z + y) (hclosed y hy))
    (fun y _ hy => hhi (z + y) (hclosed y hy))
    (fun y _ hy => by rw [htrace]; exact hLu (z + y) (hopen y hy))
    (fun y hy => hinner (z + y) (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have he : z + y - R • v = w + y := by dsimp [z]; module
      rw [he]
      exact (norm_add_le w y).trans (by linarith)))
    (fun y hy => hpos (z + y) (hclosed y hy.le))
  have hynorm : ‖(t - R) • v‖ = R - t := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith : t - R ≤ 0)]
    ring
  have hylo : r ≤ ‖(t - R) • v‖ := by rw [hynorm]; linarith
  have hyhi : ‖(t - R) • v‖ ≤ R := by rw [hynorm]; linarith
  have hux := hcomp ((t - R) • v) hylo hyhi
  have he : z + (t - R) • v = x := by dsimp [z, w]; module
  rw [he] at hux
  exact (qYK ha hl hk v hv ht (by linarith : t ≤ R)).trans hux
end KAD
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
def q7I (K : Set E) (f : E → ℝ) : Set E :=
  qcU K f ∩ {x | f x < 0}
omit [FiniteDimensional ℝ E] in
theorem qBD {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (q7I K f) :=
  (qYh hf).inter (isOpen_lt hf.continuous continuous_const).measurableSet
omit [MeasurableSpace E] [BorelSpace E] in
theorem qYN {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' q7I K f := by
  intro v hv
  obtain ⟨y, hy, heq⟩ := qYi hK hf hx₀ hnegative
    hboundary hR hradius hv
  refine ⟨y, ⟨hy, ?_⟩, heq⟩
  have hs := hy.2 x₀ hx₀
  have hnorm : ‖fderiv ℝ f y‖ = ‖v‖ := by
    rw [← toDual_gradient, heq, LinearIsometryEquiv.norm_map]
  have hsmall : ‖v‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hv)
  have hl : fderiv ℝ f y (y - x₀) ≤ ‖v‖ * R := by
    calc
      _ ≤ ‖fderiv ℝ f y‖ * ‖y - x₀‖ := (le_abs_self _).trans ((fderiv ℝ f y).le_opNorm _)
      _ ≤ ‖v‖ * R := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left
          (hradius y (interior_subset hy.1)) (norm_nonneg v)
  rw [map_sub] at hs hl
  change f y < 0
  linarith
theorem qYO
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in q7I K f, ENNReal.ofReal |(fderiv ℝ (gradient f) x).det| ∂μ := by
  have hgrad : Differentiable ℝ (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.differentiable.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  exact (measure_mono (qYN hK
    (hf.differentiable (by norm_num)) hx₀ hnegative hboundary hR hradius)).trans
      (addHaar_image_le_lintegral_abs_det_fderiv μ (qBD hf)
        (fun x _ ↦ (hgrad x).hasFDerivAt.hasFDerivWithinAt))
theorem qYP
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ q7I K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : E → ℝ) (hg : ∀ x ∈ q7I K f, qp A f x ≤ g x) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in q7I K f,
        ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E) ∂μ := by
  refine (qYO μ hK hf hx₀ hnegative
    hboundary hR hradius).trans ?_
  apply setLIntegral_mono' (qBD hf)
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  refine (qYl hf hx.1).trans ?_
  have hnonneg : 0 ≤ Laplacian.laplacian f x := by
    have h := (qrz hf hx.1).trace_nonneg
    rwa [qrA hf] at h
  have hupper : Laplacian.laplacian f x ≤ max (g x) 0 / lam :=
    (qYm hf A hx.1 hlam (hA x hx)).trans
      (div_le_div_of_nonneg_right ((hg x hx).trans (le_max_left _ _)) hlam.le)
  exact pow_le_pow_left₀ hnonneg hupper _
end KAD
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem qYQ
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ q7I K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    {S : Set E} (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (hinside : ∀ x ∈ q7I K f, x ∈ S → qp A f x ≤ B)
    (houtside : ∀ x ∈ q7I K f, x ∉ S → qp A f x ≤ 0) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ENNReal.ofReal (B / lam) ^ Module.finrank ℝ E * μ (q7I K f ∩ S) := by
  classical
  let g : E → ℝ := fun x ↦ if x ∈ S then B else 0
  have hg : ∀ x ∈ q7I K f, qp A f x ≤ g x := by
    intro x hx
    by_cases hs : x ∈ S
    · simpa only [g, if_pos hs] using hinside x hx hs
    · simpa only [g, if_neg hs] using houtside x hx hs
  have h := qYP μ hK hf hx₀ hnegative hboundary hR hradius A hlam hA g hg
  have hn : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have heq : (fun x ↦ ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E)) =
      S.indicator (fun _ ↦ ENNReal.ofReal (B / lam) ^ Module.finrank ℝ E) := by
    funext x
    by_cases hs : x ∈ S
    · simp only [g, if_pos hs, max_eq_left hB, indicator_of_mem hs,
        ENNReal.ofReal_pow (div_nonneg hB hlam.le)]
    · simp only [g, if_neg hs, max_self, zero_div, zero_pow hn,
        ENNReal.ofReal_zero, indicator_of_notMem hs]
  rw [heq, lintegral_indicator hS, lintegral_const] at h
  simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply hS, inter_comm S] using h
end KAD
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem qYR (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M C : ℝ, 1 < M ∧ 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) (2 * R)), qp A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) R, u x₀ ≤ 1 →
        μ (Metric.ball (0 : E) (1 / (4 * R))) ≤
          ENNReal.ofReal C * μ {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  have hRpos : 0 < R := by linarith
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  let a : ℝ := L * d / (2 * lam) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * (1 : ℝ) ^ 2 := by
    have ht : L * d ≤ a * (2 * lam) := (div_le_iff₀ (by positivity)).mp (by dsimp [a]; linarith)
    dsimp [d] at ht
    nlinarith
  obtain ⟨eta, heta, hgap⟩ := qYC (E := E) ha (r := R) (R := 2 * R)
    hRpos.le (by linarith)
  let c : ℝ := 2 / eta
  have hc : 0 < c := by dsimp [c]; positivity
  have hceta : c * eta = 2 := by dsimp [c]; field_simp
  let D : ℝ := c * (2 * a * (L * d))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨c + 1, (D / lam) ^ Module.finrank ℝ E, by linarith, by positivity, ?_⟩
  intro A u hu hunonneg hlow hupp hLu x₀ hx₀ hux₀
  let K : Set E := Metric.closedBall 0 (2 * R)
  let w : E → ℝ := q6N a (2 * R)
  let f : E → ℝ := fun x ↦ u x + c • w x
  have hw : ContDiff ℝ 2 w := (qm2 a (2 * R)).of_le (by simp)
  have hf : ContDiff ℝ 2 f := hu.add (hw.const_smul c)
  have hxnorm : ‖x₀‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx₀
  have hxK : x₀ ∈ K := by
    change dist x₀ 0 ≤ 2 * R
    simpa only [dist_zero_right] using hxnorm.trans (by linarith)
  have hfsmall : f x₀ ≤ -1 := by
    have hg := mul_le_mul_of_nonneg_left (hgap x₀ hxnorm) hc.le
    change u x₀ + c * q6N a (2 * R) x₀ ≤ -1
    nlinarith
  have hbd : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x := by
    intro x hx hxi
    have hxn : ‖x‖ ≤ 2 * R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hxe : ‖x‖ = 2 * R := by
      apply le_antisymm hxn
      by_contra hn
      have hxb : x ∈ Metric.ball (0 : E) (2 * R) := by
        simpa only [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hn
      exact hxi ((interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball) hxb)
    have hwz : w x = 0 := qBy a (2 * R) hxe
    simpa only [f, hwz, smul_zero, add_zero] using hunonneg x hx
  have hrad : ∀ x ∈ K, ‖x - x₀‖ ≤ 4 * R := by
    intro x hx
    have hxn : ‖x‖ ≤ 2 * R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    exact (norm_sub_le x x₀).trans (by linarith)
  have hLf (x : E) : qp A f x = qp A u x + c * qp A w x :=
    qbB A hu hw c x
  have hinside : ∀ x ∈ q7I K f, x ∈ Metric.ball (0 : E) 1 →
      qp A f x ≤ D := by
    intro x hx _
    have hxK' : x ∈ K := interior_subset hx.1.1
    have hwupper := qYD A (2 * R) ha.le hlam.le hL.le x
      (hlow x hxK') (hupp x hxK')
    have h := mul_le_mul_of_nonneg_left hwupper hc.le
    rw [hLf]
    have hLu' := hLu x hx.1.1
    change qp A u x + c * qp A (q6N a (2 * R)) x ≤ D
    dsimp [D, d]
    linarith
  have houtside : ∀ x ∈ q7I K f, x ∉ Metric.ball (0 : E) 1 →
      qp A f x ≤ 0 := by
    intro x hx hxs
    have hxK' : x ∈ K := interior_subset hx.1.1
    have hxn : 1 ≤ ‖x‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxs
    have hwneg := qBC A (2 * R) ha.le hlam.le hscale x
      (by nlinarith : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2) (hlow x hxK') (hupp x hxK')
    rw [hLf]
    exact add_nonpos (hLu x hx.1.1) (mul_nonpos_of_nonneg_of_nonpos hc.le hwneg)
  have habp := qYQ μ (isCompact_closedBall (0 : E) (2 * R)) hf hxK
    (by linarith : f x₀ < 0) hbd (by positivity : (0 : ℝ) < 4 * R) hrad A hlam
    (fun x hx ↦ hlow x (interior_subset hx.1.1)) Metric.isOpen_ball.measurableSet hD.le hinside houtside
  have hsub : q7I K f ∩ Metric.ball (0 : E) 1 ⊆
      {x : E | ‖x‖ < 1 ∧ u x ≤ c + 1} := by
    intro x hx
    refine ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hx.2, ?_⟩
    have hfneg : u x + c * w x < 0 := hx.1.2
    have hwlower := mul_le_mul_of_nonneg_left (qBA ha.le (2 * R) x) hc.le
    change c * (-1) ≤ c * w x at hwlower
    nlinarith
  calc
    μ (Metric.ball (0 : E) (1 / (4 * R))) ≤ μ (Metric.ball (0 : E) (-f x₀ / (4 * R))) :=
      measure_mono (Metric.ball_subset_ball (by gcongr; linarith))
    _ ≤ _ := habp
    _ ≤ ENNReal.ofReal (D / lam) ^ Module.finrank ℝ E * μ {x : E | ‖x‖ < 1 ∧ u x ≤ c + 1} :=
      mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ = _ := by rw [ENNReal.ofReal_pow (div_pos hD hlam).le]
end KAD
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem qYS (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) (2 * R)), qp A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) R, u x₀ ≤ 1 →
        delta * μ.real (Metric.ball (0 : E) 1) ≤ μ.real {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  obtain ⟨M, C, hM, hC, hest⟩ := qYR μ hlam hL hR
  have hRpos : 0 < R := by linarith
  let q : ℝ := (1 / (4 * R) : ℝ) ^ Module.finrank ℝ E
  have hq : 0 < q := by dsimp [q]; positivity
  let delta : ℝ := min (1 / 2) (q / C)
  have hd : 0 < delta := lt_min (by norm_num) (div_pos hq hC)
  refine ⟨M, delta, hM, hd, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  have h := hest A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  let S : Set E := {x | ‖x‖ < 1 ∧ u x ≤ M}
  have hSsub : S ⊆ Metric.ball (0 : E) 1 := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx.1
  have hSfinite : μ S ≠ ⊤ := ne_of_lt ((measure_mono hSsub).trans_lt measure_ball_lt_top)
  have hfinite : ENNReal.ofReal C * μ S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfinite
  have hr : μ.real (Metric.ball (0 : E) (1 / (4 * R))) ≤ C * μ.real S := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using
      ENNReal.toReal_mono hfinite h
  have hscale : μ.real (Metric.ball (0 : E) (1 / (4 * R))) = q * μ.real (Metric.ball (0 : E) 1) := by
    have he := congrArg ENNReal.toReal (addHaar_ball_of_pos μ (0 : E)
      (by positivity : (0 : ℝ) < 1 / (4 * R)))
    simpa only [measureReal_def, q, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le] using he
  rw [hscale] at hr
  calc
    delta * μ.real (Metric.ball (0 : E) 1) ≤ (q / C) * μ.real (Metric.ball (0 : E) 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (measureReal_nonneg)
    _ ≤ μ.real S := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hC).mpr (by nlinarith only [hr])
end KAD
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Pointwise
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qir (z x : E) {r : ℝ} (hr : r ≠ 0) :
    q1k z r (r⁻¹ • (x - z)) = x := by
  simp [q1k, smul_smul, hr]
omit [FiniteDimensional ℝ E] in
theorem qrF (z : E) {r : ℝ} (hr : r ≠ 0) :
    Function.Surjective (q1k z r) :=
  fun x ↦ ⟨r⁻¹ • (x - z), qir z x hr⟩
omit [FiniteDimensional ℝ E] in
theorem q9A (z x : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (q1k z r x) z = r * ‖x‖ := by
  simp [dist_eq_norm, q1k, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
omit [FiniteDimensional ℝ E] in
theorem qYT (z : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    q1k z r '' Metric.ball (0 : E) R = Metric.ball z (r * R) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, q9A z x hr.le]
    exact mul_lt_mul_of_pos_left (by simpa using hx) hr
  · intro hy
    obtain ⟨x, rfl⟩ := qrF z hr.ne' y
    refine ⟨x, ?_, rfl⟩
    rw [Metric.mem_ball, q9A z x hr.le] at hy
    have hx : ‖x‖ < R := by nlinarith
    simpa using hx
variable [MeasurableSpace E] [BorelSpace E]
theorem qYU (μ : Measure E) [IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ (q1k z r '' S) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ S := by
  have heq : q1k z r '' S = (fun y : E ↦ -z + y) ⁻¹' (r • S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change -z + (z + r • x) ∈ r • S
      simpa using smul_mem_smul_set hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨x, hx, ?_⟩
      change z + r • x = y
      change r • x = -z + y at hxy
      rw [hxy]
      abel
  rw [heq, measure_preimage_add, addHaar_smul_of_nonneg μ hr]
theorem qBE (μ : Measure E) [IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ.real (q1k z r '' S) = r ^ Module.finrank ℝ E * μ.real S := by
  simp only [measureReal_def, qYU μ z hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
end KAD
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem qYV (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * R * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * R * r), qp A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall z (R * r), u x₀ ≤ t →
        delta * μ.real (Metric.ball z r) ≤
          μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
  obtain ⟨M, delta, hM, hd, hd1, hg⟩ := qYS μ hlam hL hR
  have hRpos : 0 < R := by linarith
  refine ⟨M, delta, hM, hd, hd1, ?_⟩
  intro z r t hr ht A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  let v : E → ℝ := fun y ↦ t⁻¹ • u (q1k z r y)
  let B : E → E →L[ℝ] E := fun y ↦ A (q1k z r y)
  have hcomp : ContDiff ℝ 2 (fun y ↦ u (q1k z r y)) :=
    hu.comp ((qrB z r).of_le (by simp))
  have hv : ContDiff ℝ 2 v := hcomp.const_smul t⁻¹
  have hmap (y : E) (hy : y ∈ Metric.closedBall (0 : E) (2 * R)) :
      q1k z r y ∈ Metric.closedBall z (2 * R * r) := by
    rw [Metric.mem_closedBall, q9A z y hr.le]
    have hn : ‖y‖ ≤ 2 * R := by simpa using hy
    nlinarith
  have hmap' (y : E) (hy : y ∈ interior (Metric.closedBall (0 : E) (2 * R))) :
      q1k z r y ∈ Metric.ball z (2 * R * r) := by
    rw [interior_closedBall _ (by positivity : 2 * R ≠ 0)] at hy
    rw [Metric.mem_ball, q9A z y hr.le]
    have hn : ‖y‖ < 2 * R := by simpa using hy
    nlinarith
  obtain ⟨y₀, hy₀⟩ := qrF z hr.ne' x₀
  have hy₀ball : y₀ ∈ Metric.closedBall (0 : E) R := by
    have hdist := q9A z y₀ hr.le
    rw [hy₀] at hdist
    have hnorm : ‖y₀‖ ≤ R := by
      have hh : dist x₀ z ≤ R * r := hx₀
      nlinarith
    simpa using hnorm
  have hv₀ : v y₀ ≤ 1 := by
    dsimp [v]
    rw [hy₀]
    calc
      t⁻¹ * u x₀ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hux₀ (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ ht.ne'
  have hest := hg B v hv
    (fun y hy ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg _ (hmap y hy)))
    (fun y hy w ↦ hlo _ (hmap y hy) w)
    (fun y hy w ↦ hhi _ (hmap y hy) w)
    (fun y hy ↦ by
      change qp B (fun y ↦ t⁻¹ • u (q1k z r y)) y ≤ 0
      rw [qiq B hcomp]
      change t⁻¹ * qp (fun y ↦ A (q1k z r y))
        (fun y ↦ u (q1k z r y)) y ≤ 0
      rw [qm0 A hu]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (hLu _ (hmap' y hy))))
    y₀ hy₀ball hv₀
  let S : Set E := {y | ‖y‖ < 1 ∧ v y ≤ M}
  have himage : q1k z r '' S = {x : E | dist x z < r ∧ u x ≤ t * M} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [q9A z y hr.le]
        nlinarith [hy.1]
      · have hh : u (q1k z r y) / t ≤ M := by
          simpa only [v, smul_eq_mul, div_eq_mul_inv, mul_comm] using hy.2
        have hh' := (div_le_iff₀ ht).mp hh
        simpa only [mul_comm] using hh'
    · intro hx
      obtain ⟨y, rfl⟩ := qrF z hr.ne' x
      change dist (q1k z r y) z < r ∧ u (q1k z r y) ≤ t * M at hx
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · rw [q9A z y hr.le] at hx
        nlinarith [hx.1]
      · have hh : u (q1k z r y) / t ≤ M :=
          (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hx.2)
        simpa only [v, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh
  calc
    delta * μ.real (Metric.ball z r) =
        r ^ Module.finrank ℝ E * (delta * μ.real (Metric.ball (0 : E) 1)) := by
      have hh := qBE μ z hr.le (Metric.ball (0 : E) 1)
      rw [qYT z hr, mul_one] at hh
      rw [hh]
      ring
    _ ≤ r ^ Module.finrank ℝ E * μ.real S :=
      mul_le_mul_of_nonneg_left hest (pow_nonneg hr.le _)
    _ = μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
      rw [← qBE μ z hr.le S, himage]
end KAD
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {X I : Type*}
def qis (Q : I → Set X) (S : Set I) : Set I :=
  {i | i ∈ S ∧ ∀ j ∈ S, Q i ⊆ Q j → j = i}
theorem qYW (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    {i : I} (hi : i ∈ S) :
    ∃ j ∈ qis Q S, Q i ⊆ Q j := by
  suffices h : ∀ n i, rank i = n → i ∈ S → ∃ j ∈ qis Q S, Q i ⊆ Q j by
    exact h (rank i) i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hir hi
    by_cases hm : ∀ j ∈ S, Q i ⊆ Q j → j = i
    · exact ⟨i, ⟨hi, hm⟩, Subset.rfl⟩
    · push Not at hm
      obtain ⟨j, hj, hij, hji⟩ := hm
      have hlt : rank j < n := hir ▸ hrank i j hij hji
      obtain ⟨k, hk, hjk⟩ := ih (rank j) hlt j rfl hj
      exact ⟨k, hk, hij.trans hjk⟩
theorem qYX (Q : I → Set X) (S : Set I)
    (hlaminar : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i) :
    (qis Q S).PairwiseDisjoint Q := by
  intro i hi j hj hne
  rcases hlaminar i j with hdisj | hij | hji
  · exact hdisj
  · exact (hne (hi.2 j hj.1 hij).symm).elim
  · exact (hne (hj.2 i hi.1 hji)).elim
theorem qYY (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    {A : Set X} (hcover : A ⊆ ⋃ i ∈ S, Q i) :
    A ⊆ ⋃ i : qis Q S, Q i := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨j, hj, hij⟩ := qYW Q rank S hrank hi
  exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hxi⟩
theorem qYZ [MeasurableSpace X] [Countable I]
    (μ : Measure X) (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    (hlaminar : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i)
    (hmeas : ∀ i, MeasurableSet (Q i)) {A B : Set X} {theta : ℝ≥0∞}
    (hcover : A ⊆ ⋃ i ∈ S, Q i)
    (hsub : ∀ i ∈ S, Q i ⊆ B)
    (hdensity : ∀ i ∈ S, μ (A ∩ Q i) ≤ theta * μ (Q i)) :
    μ A ≤ theta * μ B := by
  let M := qis Q S
  have hc : A ⊆ ⋃ i : M, A ∩ Q i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (qYY Q rank S hrank hcover hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hp : Pairwise (fun i j : M ↦ Disjoint (Q i) (Q j)) := by
    intro i j hij
    exact qYX Q S hlaminar i.property j.property
      (fun h ↦ hij (Subtype.ext h))
  have hU : (⋃ i : M, Q i) ⊆ B := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hsub i i.property.1 hi
  calc
    μ A ≤ μ (⋃ i : M, A ∩ Q i) := measure_mono hc
    _ ≤ ∑' i : M, μ (A ∩ Q i) := measure_iUnion_le _
    _ ≤ ∑' i : M, theta * μ (Q i) := ENNReal.tsum_le_tsum fun i ↦ hdensity i i.property.1
    _ = theta * (∑' i : M, μ (Q i)) := ENNReal.tsum_mul_left
    _ = theta * μ (⋃ i : M, Q i) := by rw [measure_iUnion hp (fun i ↦ hmeas i)]
    _ ≤ theta * μ B := mul_le_mul_of_nonneg_left (measure_mono hU) zero_le
end KAD
end
end
section
open Set BoxIntegral
noncomputable section
namespace KAD
variable {ι : Type*}
def q1G (B : Box ι) : List (Set ι) → Box ι
  | [] => B
  | s :: w => q1G (B.splitCenterBox s) w
theorem qbC (B : Box ι) (w : List (Set ι)) : q1G B w ≤ B := by
  induction w generalizing B with
  | nil => exact le_rfl
  | cons s w ih => exact (ih _).trans (B.splitCenterBox_le s)
theorem qrG (B : Box ι) (w : List (Set ι)) (i : ι) :
    (q1G B w).upper i - (q1G B w).lower i =
      (B.upper i - B.lower i) / 2 ^ w.length := by
  induction w generalizing B with
  | nil => simp [q1G]
  | cons s w ih =>
    simp only [q1G, ih, Box.upper_sub_lower_splitCenterBox, List.length_cons,
      pow_succ, div_div]
    rw [mul_comm (2 : ℝ)]
theorem qZ0 [Nonempty ι] (B : Box ι) (s : Set ι) :
    ¬B ≤ B.splitCenterBox s := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hl := (Box.le_iff_bounds.mp h).1 i
  have hu := (Box.le_iff_bounds.mp h).2 i
  have hw := B.upper_sub_lower_splitCenterBox s i
  have hp := B.lower_lt_upper i
  linarith
theorem qBF (B : Box ι) {s t : Set ι}
    (hst : s ≠ t) (v w : List (Set ι)) :
    Disjoint (q1G B (s :: v) : Set (ι → ℝ)) (q1G B (t :: w)) :=
  (B.disjoint_splitCenterBox hst).mono (qbC _ v) (qbC _ w)
theorem qZ1 (B : Box ι) (v w : List (Set ι)) :
    Disjoint (q1G B v : Set (ι → ℝ)) (q1G B w) ∨
      q1G B v ≤ q1G B w ∨ q1G B w ≤ q1G B v := by
  induction v generalizing B w with
  | nil => exact Or.inr (Or.inr (qbC B w))
  | cons s v ih =>
    cases w with
    | nil => exact Or.inr (Or.inl (qbC B (s :: v)))
    | cons t w =>
      by_cases hst : s = t
      · subst t
        exact ih (B.splitCenterBox s) w
      · exact Or.inl (qBF B hst v w)
theorem qZ2 [Nonempty ι] (B : Box ι)
    (v w : List (Set ι)) (hsub : q1G B v ≤ q1G B w) (hne : w ≠ v) :
    w.length < v.length := by
  induction v generalizing B w with
  | nil =>
    cases w with
    | nil => exact (hne rfl).elim
    | cons t w =>
      exact (qZ0 B t (hsub.trans (qbC _ w))).elim
  | cons s v ih =>
    cases w with
    | nil => simp
    | cons t w =>
      by_cases hst : s = t
      · subst t
        exact Nat.succ_lt_succ (ih (B.splitCenterBox s) w hsub
          (fun h ↦ hne (congrArg (List.cons s) h)))
      · have hd := qBF B hst v w
        obtain ⟨x, hx⟩ := (q1G B (s :: v)).nonempty_coe
        exact (Set.disjoint_left.mp hd hx (hsub hx)).elim
theorem qZ3 (P : Box ι → Prop) (B : Box ι)
    (w : List (Set ι)) (hroot : P B) (hleaf : ¬P (q1G B w)) :
    ∃ (v : List (Set ι)) (s : Set ι), P (q1G B v) ∧
      ¬P ((q1G B v).splitCenterBox s) ∧
      q1G B w ≤ (q1G B v).splitCenterBox s := by
  induction w generalizing B with
  | nil => exact (hleaf hroot).elim
  | cons s w ih =>
    by_cases hs : P (B.splitCenterBox s)
    · obtain ⟨v, t, hv, ht, hsub⟩ := ih (B.splitCenterBox s) hs hleaf
      exact ⟨s :: v, t, hv, ht, hsub⟩
    · exact ⟨[], s, hroot, hs, qbC _ w⟩
end KAD
end
end
section
open Set BoxIntegral Filter
open scoped Topology
noncomputable section
namespace KAD
variable {ι : Type*}
theorem qZ4 (B : Box ι) {x : ι → ℝ} (hx : x ∈ B) (n : ℕ) :
    ∃ w : List (Set ι), w.length = n ∧ x ∈ q1G B w := by
  induction n generalizing B with
  | zero => exact ⟨[], rfl, hx⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := Box.exists_mem_splitCenterBox.mpr hx
    obtain ⟨w, hw, hxw⟩ := ih (B.splitCenterBox s) hs
    exact ⟨s :: w, by simp [hw], hxw⟩
theorem qZ5 [Fintype ι] (B : Box ι) (w : List (Set ι)) :
    (q1G B w).distortion = B.distortion :=
  Box.distortion_eq_of_sub_eq_div (qrG B w)
theorem qZ6 [Fintype ι] (B : Box ι) (w : List (Set ι)) (i : ι)
    {x y : ι → ℝ} (hx : x ∈ q1G B w) (hy : y ∈ q1G B w) :
    dist x y ≤ (B.distortion : ℝ) * ((B.upper i - B.lower i) / 2 ^ w.length) := by
  calc
    dist x y ≤ dist (q1G B w).lower (q1G B w).upper :=
      Real.dist_le_of_mem_pi_Icc (Box.coe_subset_Icc hx) (Box.coe_subset_Icc hy)
    _ ≤ (q1G B w).distortion *
        ((q1G B w).upper i - (q1G B w).lower i) :=
      (q1G B w).dist_le_distortion_mul i
    _ = _ := by rw [qZ5, qrG]
theorem qZ7 [Fintype ι] [Nonempty ι]
    (B : Box ι) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ}
    (hx : x ∈ B) (hxU : x ∈ U) :
    ∃ w : List (Set ι), x ∈ q1G B w ∧ (q1G B w : Set (ι → ℝ)) ⊆ U := by
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ht : Tendsto (fun n : ℕ ↦ (B.distortion : ℝ) * ((B.upper i - B.lower i) / 2 ^ n))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds heps)).exists
  obtain ⟨w, hw, hxw⟩ := qZ4 B hx n
  refine ⟨w, hxw, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  have hd := qZ6 B w i hy hxw
  rw [hw] at hd
  exact hd.trans_lt hn
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {ι : Type*}
theorem qZ8 {a b : ℝ≥0∞}
    (ha : a < 1) (hb : b ≠ 0) (hbt : b ≠ ⊤) : a * b < b := by
  have hat : a ≠ ⊤ := ne_of_lt (ha.trans (by simp))
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hat hbt) hbt).mp
  rw [ENNReal.toReal_mul]
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos hb hbt
  have ha' : a.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hat (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr ha
  nlinarith
theorem qZ9 [Fintype ι] [Nonempty ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] (B : Box ι)
    {A D : Set (ι → ℝ)} (hA : IsOpen A) {theta : ℝ≥0∞} (htheta : theta < 1)
    (hpos : ∀ w : List (Set ι), μ (q1G B w : Set (ι → ℝ)) ≠ 0)
    (hroot : μ (A ∩ (B : Set (ι → ℝ))) ≤ theta * μ B)
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * μ ((q1G B w).splitCenterBox s : Set (ι → ℝ)) <
        μ (A ∩ ((q1G B w).splitCenterBox s : Set (ι → ℝ))) →
      (q1G B w : Set (ι → ℝ)) ⊆ D) :
    μ (A ∩ (B : Set (ι → ℝ))) ≤ theta * μ D := by
  let P : Box ι → Prop := fun Q ↦ μ (A ∩ (Q : Set (ι → ℝ))) ≤ theta * μ Q
  let S : Set (List (Set ι)) :=
    {w | P (q1G B w) ∧ ∃ s : Set ι, ¬P ((q1G B w).splitCenterBox s)}
  have hcover : A ∩ (B : Set (ι → ℝ)) ⊆ ⋃ w ∈ S, (q1G B w : Set (ι → ℝ)) := by
    intro x hx
    obtain ⟨w, hxw, hwA⟩ := qZ7 B hA hx.2 hx.1
    have hbad : ¬P (q1G B w) := by
      dsimp [P]
      rw [inter_eq_right.mpr hwA]
      exact not_le_of_gt (qZ8 htheta (hpos w)
        ((q1G B w).measure_coe_lt_top μ).ne)
    obtain ⟨v, s, hv, hs, hsub⟩ := qZ3 P B w hroot hbad
    exact mem_iUnion₂.mpr ⟨v, ⟨hv, s, hs⟩,
      (q1G B v).splitCenterBox_le s (hsub hxw)⟩
  apply qYZ μ
    (fun w : List (Set ι) ↦ (q1G B w : Set (ι → ℝ))) List.length S
    (fun v w hsub hne ↦ qZ2 B v w hsub hne)
    (qZ1 B) (fun w ↦ (q1G B w).measurableSet_coe) hcover
  · intro w hw
    obtain ⟨s, hs⟩ := hw.2
    exact hparent w s (lt_of_not_ge hs)
  · intro w hw
    have heq : (A ∩ (B : Set (ι → ℝ))) ∩ (q1G B w : Set (ι → ℝ)) =
        A ∩ (q1G B w : Set (ι → ℝ)) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩,
        fun hx ↦ ⟨⟨hx.1, qbC B w hx.2⟩, hx.2⟩⟩
    rw [heq]
    exact hw.1
theorem qZa [Fintype ι] (B : Box ι) :
    volume (B : Set (ι → ℝ)) ≠ 0 := by
  have hp : 0 < (volume (B : Set (ι → ℝ))).toReal := by
    rw [Box.volume_apply']
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (B.lower_lt_upper i)
  intro hz
  simp [hz] at hp
theorem qZb [Fintype ι] [Nonempty ι] (B : Box ι)
    {A D : Set (ι → ℝ)} (hA : IsOpen A) {theta : ℝ≥0∞} (htheta : theta < 1)
    (hroot : volume (A ∩ (B : Set (ι → ℝ))) ≤ theta * volume (B : Set (ι → ℝ)))
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * volume ((q1G B w).splitCenterBox s : Set (ι → ℝ)) <
        volume (A ∩ ((q1G B w).splitCenterBox s : Set (ι → ℝ))) →
      (q1G B w : Set (ι → ℝ)) ⊆ D) :
    volume (A ∩ (B : Set (ι → ℝ))) ≤ theta * volume D :=
  qZ9 volume B hA htheta
    (fun w ↦ qZa (q1G B w)) hroot hparent
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def q15 (B : Box ι) : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' (B : Set (ι → ℝ))
def q1q (B : Box ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (B.lower i + B.upper i) / 2)
theorem qBG (x : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, ‖x i‖ ≤ r) : ‖x‖ ≤ (Fintype.card ι : ℝ) * r := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι)))
  have hs : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = _ := by simp
  have hdd : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hdd (sq_nonneg r)
  have hp : 0 ≤ (Fintype.card ι : ℝ) * r := by positivity
  nlinarith [norm_nonneg x]
omit [Nonempty ι] in
theorem qm4 (B : Box ι) {r : ℝ}
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    Metric.ball (q1q B) r ⊆ q15 B := by
  intro x hx
  have hn : ‖x - q1q B‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  change ∀ i, B.lower i < x i ∧ x i ≤ B.upper i
  intro i
  have ha := PiLp.norm_apply_le (x - q1q B) i
  change |x i - (B.lower i + B.upper i) / 2| ≤ ‖x - q1q B‖ at ha
  have hab := abs_lt.mp (ha.trans_lt hn)
  constructor <;> linarith [hwidth i, hab.1, hab.2]
theorem qeq (B : Box ι) {r : ℝ} (hr : 0 ≤ r)
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    q15 B ⊆ Metric.closedBall (q1q B) ((Fintype.card ι : ℝ) * r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply qBG _ hr
  intro i
  change |x i - (B.lower i + B.upper i) / 2| ≤ r
  have hxi : B.lower i < x i ∧ x i ≤ B.upper i := hx i
  rw [abs_le]
  constructor <;> linarith [hwidth i, hxi.1, hxi.2]
omit [Nonempty ι] in
theorem qit (B : Box ι) :
    volume (q15 B) = volume (B : Set (ι → ℝ)) :=
  (PiLp.volume_preserving_ofLp ι).measure_preimage B.measurableSet_coe.nullMeasurableSet
end KAD
end
end
section
open Set BoxIntegral
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Fintype ι] [Nonempty ι] in
theorem qBH {B C : Box ι} (h : B ≤ C) : q15 B ⊆ q15 C :=
  fun _ hx ↦ h hx
omit [Fintype ι] [Nonempty ι] in
theorem qZc (B : Box ι) : q1q B ∈ q15 B := by
  change ∀ i, B.lower i < (B.lower i + B.upper i) / 2 ∧
    (B.lower i + B.upper i) / 2 ≤ B.upper i
  intro i
  constructor <;> linarith [B.lower_lt_upper i]
omit [Fintype ι] in
theorem qZd {B C : Box ι} {r R : ℝ} (h : B ≤ C)
    (hB : ∀ i, B.upper i - B.lower i = 2 * r)
    (hC : ∀ i, C.upper i - C.lower i = 2 * R) : r ≤ R := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hlo := (Box.le_iff_bounds.mp h).1 i
  have hhi := (Box.le_iff_bounds.mp h).2 i
  linarith [hB i, hC i]
omit [Fintype ι] [Nonempty ι] in
theorem qZe (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 4 * r) (s : Set ι) (i : ι) :
    (B.splitCenterBox s).upper i - (B.splitCenterBox s).lower i = 2 * r := by
  rw [Box.upper_sub_lower_splitCenterBox, hB]
  ring
theorem qZf (B : Box ι) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ i, B.upper i - B.lower i = 4 * r) (s : Set ι) :
    q15 B ⊆ Metric.closedBall (q1q (B.splitCenterBox s))
      (3 * (Fintype.card ι : ℝ) * r) := by
  intro x hx
  have hn : ‖x - q1q (B.splitCenterBox s)‖ ≤
      (Fintype.card ι : ℝ) * (3 * r) := by
    apply qBG _ (by positivity)
    intro i
    change |x i - ((B.splitCenterBox s).lower i + (B.splitCenterBox s).upper i) / 2| ≤ 3 * r
    have hxi : B.lower i < x i ∧ x i ≤ B.upper i := hx i
    by_cases hi : i ∈ s
    · simp only [Box.splitCenterBox, Set.piecewise, hi, ite_true]
      rw [abs_le]
      constructor <;> linarith [hB i, hxi.1, hxi.2]
    · simp only [Box.splitCenterBox, Set.piecewise, hi, ite_false]
      rw [abs_le]
      constructor <;> linarith [hB i, hxi.1, hxi.2]
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem qfQ (B : Box ι) : MeasurableSet (q15 B) :=
  B.measurableSet_coe.preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).continuous.measurable
omit [Nonempty ι] in
theorem qrH (B : Box ι) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) :
    volume ((WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ))) = volume (A ∩ q15 B) := by
  have heq : WithLp.toLp 2 ⁻¹' (A ∩ q15 B) =
      (WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ)) := by
    ext x
    simp [q15]
  rw [← heq]
  exact (PiLp.volume_preserving_toLp ι).measure_preimage
    (hA.inter (qfQ B)).nullMeasurableSet
theorem qZg (B : Box ι)
    {A D : Set (EuclideanSpace ℝ ι)} (hA : IsOpen A) (hD : MeasurableSet D)
    {theta : ℝ≥0∞} (htheta : theta < 1)
    (hroot : volume (A ∩ q15 B) ≤ theta * volume (q15 B))
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * volume (q15 ((q1G B w).splitCenterBox s)) <
        volume (A ∩ q15 ((q1G B w).splitCenterBox s)) →
      q15 (q1G B w) ⊆ D) :
    volume (A ∩ q15 B) ≤ theta * volume D := by
  have ht : Continuous (@WithLp.toLp 2 (ι → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous
  have hroot' : volume ((WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ))) ≤
      theta * volume (B : Set (ι → ℝ)) := by
    rw [qrH B hA.measurableSet, ← qit B]
    exact hroot
  have h := qZb B (hA.preimage ht) htheta hroot'
    (D := WithLp.toLp 2 ⁻¹' D) (fun w s hd ↦ by
      rw [qrH _ hA.measurableSet, ← qit] at hd
      intro x hx
      exact hparent w s hd hx)
  rw [qrH B hA.measurableSet,
    (PiLp.volume_preserving_toLp ι).measure_preimage hD.nullMeasurableSet] at h
  exact h
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem qZh (B : Box ι) {r : ℝ}
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    volume.real (q15 B) = (2 * r) ^ Fintype.card ι := by
  simp only [measureReal_def, qit, Box.volume_apply', hwidth,
    Finset.prod_const, Finset.card_univ]
omit [Nonempty ι] in
theorem qZi {delta : ℝ} (hd : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧ ∀ (B : Box ι) (r : ℝ), 0 < r →
      (∀ i, B.upper i - B.lower i = 2 * r) →
      eta * volume.real (q15 B) ≤
        delta * volume.real (Metric.ball (q1q B) r) := by
  let omega : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
  have hw : 0 < omega := ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume _ (by norm_num))) measure_ball_lt_top.ne
  let c : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hc : 0 < c := by dsimp [c]; positivity
  let eta : ℝ := min (1 / 2) (delta * omega / c)
  have he : 0 < eta := lt_min (by norm_num) (div_pos (mul_pos hd hw) hc)
  refine ⟨eta, he, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro B r hr hwidth
  have hcoef : eta * c ≤ delta * omega :=
    (le_div_iff₀ hc).mp (min_le_right _ _)
  have hball : volume.real (Metric.ball (q1q B) r) =
      r ^ Fintype.card ι * omega := by
    have h := congrArg ENNReal.toReal (addHaar_ball_of_pos volume (q1q B) hr)
    simpa only [measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace, omega] using h
  rw [qZh B hwidth, hball]
  calc
    eta * (2 * r) ^ Fintype.card ι = (eta * c) * r ^ Fintype.card ι := by
      dsimp [c]
      rw [mul_pow]
      ring
    _ ≤ (delta * omega) * r ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr.le _)
    _ = delta * (r ^ Fintype.card ι * omega) := by ring
end KAD
end
end
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem qZj (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * R * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * R * r), qp A u x ≤ 0) →
      μ.real {x : E | dist x z < r ∧ u x ≤ t * M} < delta * μ.real (Metric.ball z r) →
      ∀ x ∈ Metric.closedBall z (R * r), t < u x := by
  obtain ⟨M, delta, hM, hd, hd1, hg⟩ := qYV μ hlam hL hR
  refine ⟨M, delta, hM, hd, hd1, ?_⟩
  intro z r t hr ht A u hu hnonneg hlo hhi hLu hsmall x hx
  apply lt_of_not_ge
  intro hux
  exact (not_le_of_gt hsmall) (hg z r t hr ht A u hu hnonneg hlo hhi hLu x hx hux)
end KAD
end
end
section
open Set _root_.MeasureTheory
noncomputable section
namespace KAD
variable {X : Type*} [MeasurableSpace X]
theorem qZk (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (hfinite : μ S ≠ ⊤) {u : X → ℝ} (hu : Measurable u) (t : ℝ) :
    μ.real (S ∩ {x | u x ≤ t}) + μ.real (S ∩ {x | t < u x}) = μ.real S := by
  have hd : Disjoint (S ∩ {x | u x ≤ t}) (S ∩ {x | t < u x}) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact not_lt_of_ge (show u x ≤ t from hx.2) (show t < u x from hy.2)
  have hU : (S ∩ {x | u x ≤ t}) ∪ (S ∩ {x | t < u x}) = S := by
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      by_cases ht : t < u x
      · exact Or.inr ⟨hx, ht⟩
      · exact Or.inl ⟨hx, le_of_not_gt ht⟩
  have hlow : μ (S ∩ {x | u x ≤ t}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hhigh : μ (S ∩ {x | t < u x}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have h := measureReal_union hd (hS.inter (measurableSet_lt measurable_const hu)) hlow hhigh
  rw [hU] at h
  exact h.symm
theorem qZl (μ : Measure X) {S T : Set X}
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤) (hTS : T ⊆ S)
    {u : X → ℝ} (hu : Measurable u) {t eta : ℝ}
    (hhigh : (1 - eta) * μ.real S < μ.real (S ∩ {x | t < u x})) :
    μ.real (T ∩ {x | u x ≤ t}) < eta * μ.real S := by
  have hadd := qZk μ hS hfinite hu t
  have hlow : μ (S ∩ {x | u x ≤ t}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hmono := measureReal_mono (inter_subset_inter_left _ hTS) hlow
  linarith
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem qZm {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M eta : ℝ, 1 < M ∧ 0 < eta ∧ eta < 1 ∧
      ∀ (B : Box ι) (r t : ℝ), 0 < r → 0 < t →
      (∀ i, B.upper i - B.lower i = 2 * r) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (q1q B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (q1q B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (q1q B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (q1q B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), qp A u x ≤ 0) →
      (1 - eta) * volume.real (q15 B) <
        volume.real (q15 B ∩ {x | t * M < u x}) →
      ∀ x ∈ Metric.closedBall (q1q B) (3 * (Fintype.card ι : ℝ) * r), t < u x := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι)))
  have hR : 1 ≤ 3 * (Fintype.card ι : ℝ) := by linarith
  obtain ⟨M, delta, hM, hdelta, _, hg⟩ := qZj
    (volume : Measure (EuclideanSpace ℝ ι)) hlam hL hR
  obtain ⟨eta, heta, heta1, he⟩ := qZi (ι := ι) hdelta
  refine ⟨M, eta, hM, heta, heta1, ?_⟩
  intro B r t hr ht hwidth A u hu hnonneg hlo hhi hLu hhigh
  let C := B
  have hCwidth : ∀ i, C.upper i - C.lower i = 2 * r := hwidth
  have hCfinite : volume (q15 C) ≠ ⊤ := by
    rw [qit]
    exact (C.measure_coe_lt_top volume).ne
  have hsmall := qZl volume (qfQ C) hCfinite
    (qm4 C hCwidth) hu.continuous.measurable hhigh
  have hsmall' : volume.real {x : EuclideanSpace ℝ ι |
      dist x (q1q C) < r ∧ u x ≤ t * M} <
      delta * volume.real (Metric.ball (q1q C) r) :=
    hsmall.trans_le (he C r hr hCwidth)
  exact hg (q1q C) r t hr ht A u hu hnonneg hlo hhi hLu hsmall'
end KAD
end
end
section
open Set BoxIntegral
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem qBI {B C : Box ι} {r R : ℝ} (hCB : C ≤ B)
    (_ : 0 < r) (hR : 0 < R)
    (hC : ∀ i, C.upper i - C.lower i = 2 * r)
    (hB : ∀ i, B.upper i - B.lower i = 2 * R) :
    Metric.closedBall (q1q C) (2 * (3 * (Fintype.card ι : ℝ)) * r) ⊆
      Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcenter := qeq B hR.le hB
    (qBH hCB (qZc C))
  have hrr := qZd hCB hC hB
  have hscale := mul_le_mul_of_nonneg_left hrr
    (show 0 ≤ 6 * (Fintype.card ι : ℝ) by positivity)
  intro x hx
  rw [Metric.mem_ball]
  rw [Metric.mem_closedBall] at hx hcenter
  have htri := dist_triangle x (q1q C) (q1q B)
  have hdR := mul_pos hd hR
  nlinarith
omit [Fintype ι] [Nonempty ι] in
theorem qZn (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 2 * r) (w : List (Set ι)) (i : ι) :
    (q1G B w).upper i - (q1G B w).lower i =
      2 * (r / (2 : ℝ) ^ w.length) := by
  rw [qrG, hB]
  ring
omit [Fintype ι] [Nonempty ι] in
theorem qZo (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 2 * r) (w : List (Set ι)) (i : ι) :
    (q1G B w).upper i - (q1G B w).lower i =
      4 * (r / (2 : ℝ) ^ (w.length + 1)) := by
  rw [qZn B hB, pow_succ]
  ring
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem qBJ (B : Box ι) {theta : ℝ} (htheta : 0 ≤ theta)
    {S : Set (EuclideanSpace ℝ ι)} (hS : S ⊆ q15 B)
    (h : ENNReal.ofReal theta * volume (q15 B) < volume S) :
    theta * volume.real (q15 B) < volume.real S := by
  have hB : volume (q15 B) ≠ ⊤ := by
    rw [qit]
    exact (B.measure_coe_lt_top volume).ne
  have hSf : volume S ≠ ⊤ := ne_of_lt ((measure_mono hS).trans_lt hB.lt_top)
  have hprod : ENNReal.ofReal theta * volume (q15 B) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hreal := (ENNReal.toReal_lt_toReal hprod hSf).mpr h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal htheta] using hreal
theorem qZp {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M theta : ℝ, 1 < M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R),
        qp A u x ≤ 0) →
      (∃ x ∈ q15 B, u x ≤ 1) →
      ∀ t : ℝ, 1 ≤ t →
      volume ({x | t * M < u x} ∩ q15 B) ≤
        ENNReal.ofReal theta * volume ({x | t < u x} ∩ q15 B) := by
  obtain ⟨M, eta, hM, heta, heta1, hg⟩ := qZm (ι := ι) hlam hL
  have htpos : 0 < 1 - eta := sub_pos.mpr heta1
  have htlt : 1 - eta < 1 := by linarith
  refine ⟨M, 1 - eta, hM, htpos, htlt, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hx0 t ht
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hdomain := qBI (B := B) (C := B) le_rfl hR hR hB hB
  have hroot : volume ({x | t * M < u x} ∩ q15 B) ≤
      ENNReal.ofReal (1 - eta) * volume (q15 B) := by
    by_contra hn
    have hdensity := qBJ B htpos.le inter_subset_right (lt_of_not_ge hn)
    rw [inter_comm] at hdensity
    have hpoint := hg B R t hR ht' hB A u hu
      (fun x hx ↦ hnonneg x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hlo x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hhi x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hLu x (hdomain (Metric.ball_subset_closedBall hx))) hdensity
    obtain ⟨x0, hx0, hu0⟩ := hx0
    have hrad : (Fintype.card ι : ℝ) * R ≤ 3 * (Fintype.card ι : ℝ) * R := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
    have hmem := Metric.closedBall_subset_closedBall hrad
      (qeq B hR.le hB hx0)
    exact (not_lt_of_ge (hu0.trans ht)) (hpoint x0 hmem)
  apply qZg B (isOpen_lt continuous_const hu.continuous)
    ((isOpen_lt continuous_const hu.continuous).measurableSet.inter (qfQ B))
    (ENNReal.ofReal_lt_one.mpr htlt) hroot
  intro w s hdensity x hx
  let P := q1G B w
  let C := P.splitCenterBox s
  let r : ℝ := R / 2 ^ (w.length + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  have hP : ∀ i, P.upper i - P.lower i = 4 * r := qZo B hB w
  have hC : ∀ i, C.upper i - C.lower i = 2 * r := qZe P hP s
  have hCB : C ≤ B := (P.splitCenterBox_le s).trans (qbC B w)
  have hdom := qBI hCB hr hR hC hB
  have hreal := qBJ C htpos.le inter_subset_right hdensity
  rw [inter_comm] at hreal
  have hpoint := hg C r t hr ht' hC A u hu
    (fun x hx ↦ hnonneg x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hlo x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hhi x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hLu x (hdom (Metric.ball_subset_closedBall hx))) hreal
  exact ⟨hpoint x (qZf P hr.le hP s hx),
    qBH (qbC B w) hx⟩
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem qZq {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M theta : ℝ, 1 < M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R),
        qp A u x ≤ 0) →
      (∃ x ∈ q15 B, u x ≤ 1) →
      ∀ k : ℕ, volume ({x | M ^ k < u x} ∩ q15 B) ≤
        ENNReal.ofReal theta ^ k * volume (q15 B) := by
  obtain ⟨M, theta, hM, htheta, htheta1, hdecay⟩ :=
    qZp (ι := ι) hlam hL
  refine ⟨M, theta, hM, htheta, htheta1, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hpoint k
  induction k with
  | zero => simpa only [pow_zero, one_mul] using (measure_mono inter_subset_right :
      volume ({x | (1 : ℝ) < u x} ∩ q15 B) ≤ volume (q15 B))
  | succ k ih =>
      have hstep := hdecay B R hR hB A u hu hnonneg hlo hhi hLu hpoint
        (M ^ k) (one_le_pow₀ hM.le)
      calc
        volume ({x | M ^ (k + 1) < u x} ∩ q15 B) ≤
            ENNReal.ofReal theta * volume ({x | M ^ k < u x} ∩ q15 B) := by
          simpa only [pow_succ] using hstep
        _ ≤ ENNReal.ofReal theta * (ENNReal.ofReal theta ^ k * volume (q15 B)) :=
          mul_le_mul_of_nonneg_left ih zero_le
        _ = ENNReal.ofReal theta ^ (k + 1) * volume (q15 B) := by
          rw [pow_succ]
          ac_rfl
end KAD
end
end
section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace KAD
theorem qZr {M t : ℝ} (hM : 1 < M) (ht : 1 < t) :
    ∃ k : ℕ, M ^ k < t ∧ t ≤ M ^ (k + 1) := by
  have hex : ∃ n : ℕ, t ≤ M ^ n := by
    obtain ⟨n, _, hn⟩ := exists_nat_pow_near ht.le hM
    exact ⟨n + 1, hn.le⟩
  have hn0 : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    exact not_le_of_gt ht hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  simpa only [hk] using Nat.find_spec hex
theorem qZs {M theta : ℝ} (hM : 1 < M) (htheta : theta < 1) :
    ∃ p : ℝ, 0 < p ∧ theta * M ^ p < 1 := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hc : ContinuousAt (fun p : ℝ ↦ theta * M ^ p) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow hM0.ne')
  have he : ∀ᶠ p : ℝ in 𝓝 0, theta * M ^ p < 1 :=
    hc.eventually (gt_mem_nhds (by simpa only [Real.rpow_zero, mul_one] using htheta))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r / 2, by positivity, hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
  linarith
theorem qZt {M p : ℝ} (hM : 1 < M) (hp : 0 ≤ p) (t : ℝ) :
    ENNReal.ofReal t ^ p ≤ 1 + ∑' k : ℕ,
      if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0 := by
  by_cases ht : t ≤ 1
  · have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr ht) hp
    have h' : ENNReal.ofReal t ^ p ≤ 1 := by simpa only [ENNReal.one_rpow] using h
    exact h'.trans le_self_add
  · obtain ⟨k, hk, hk'⟩ := qZr hM (lt_of_not_ge ht)
    have hM0 : 0 ≤ M := (zero_lt_one.trans hM).le
    have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk') hp
    have hb : ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := by
      simpa only [ENNReal.ofReal_pow hM0, ← ENNReal.rpow_natCast_mul,
        mul_comm (↑(k + 1) : ℝ) p, ENNReal.rpow_mul_natCast] using h
    calc
      ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := hb
      _ = (if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0) := by rw [if_pos hk]
      _ ≤ ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 :=
        ENNReal.le_tsum (f := fun j : ℕ ↦
          if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0) k
      _ ≤ 1 + ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 := le_add_self
end KAD
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {X : Type*} [MeasurableSpace X]
theorem qZu (mu : Measure X) {u : X → ℝ}
    (hu : Measurable u) {M theta p : ℝ} (hM : 1 < M) (hp : 0 ≤ p)
    (htail : ∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) :
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤
      (1 + (ENNReal.ofReal M ^ p) *
        ∑' k : ℕ, ((ENNReal.ofReal M ^ p) * ENNReal.ofReal theta) ^ k) * mu univ := by
  let a := ENNReal.ofReal M ^ p
  let f : ℕ → X → ℝ≥0∞ := fun k x ↦ if M ^ k < u x then a ^ (k + 1) else 0
  have hf (k : ℕ) : Measurable (f k) := by
    change Measurable ({x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)))
    exact measurable_const.indicator (measurableSet_lt measurable_const hu)
  have hi (k : ℕ) : ∫⁻ x, f k x ∂mu = a ^ (k + 1) * mu {x | M ^ k < u x} := by
    change (∫⁻ x, {x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)) x ∂mu) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hu), lintegral_const]
    simp only [Measure.restrict_apply_univ]
  calc
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ∫⁻ x, 1 + ∑' k : ℕ, f k x ∂mu :=
      lintegral_mono (fun x ↦ qZt hM hp (u x))
    _ = mu univ + ∑' k : ℕ, a ^ (k + 1) * mu {x | M ^ k < u x} := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
        lintegral_tsum (fun k ↦ (hf k).aemeasurable)]
      congr 1
      exact tsum_congr hi
    _ ≤ mu univ + ∑' k : ℕ, a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) := by
      exact add_le_add le_rfl
        (ENNReal.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (htail k) zero_le))
    _ = (1 + a * ∑' k : ℕ, (a * ENNReal.ofReal theta) ^ k) * mu univ := by
      have he (k : ℕ) : a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) =
          (a * (a * ENNReal.ofReal theta) ^ k) * mu univ := by
        rw [pow_succ, mul_pow]
        ac_rfl
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, add_mul, one_mul]
end KAD
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {X : Type*} [MeasurableSpace X]
theorem qZv {M theta : ℝ} (hM : 1 < M)
    (htheta : 0 < theta) (htheta1 : theta < 1) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (mu : Measure X) (u : X → ℝ), Measurable u →
      (∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) →
      ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ENNReal.ofReal C * mu univ := by
  obtain ⟨p, hp, hqreal⟩ := qZs hM htheta1
  have hM0 : 0 < M := zero_lt_one.trans hM
  let a : ℝ≥0∞ := ENNReal.ofReal M ^ p
  let q : ℝ≥0∞ := a * ENNReal.ofReal theta
  have hqeq : q = ENNReal.ofReal (theta * M ^ p) := by
    dsimp [q, a]
    rw [ENNReal.ofReal_mul htheta.le, ENNReal.ofReal_rpow_of_pos hM0]
    exact mul_comm _ _
  have hq : q < 1 := by
    rw [hqeq]
    exact ENNReal.ofReal_lt_one.mpr hqreal
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hs : (∑' k : ℕ, q ^ k) ≠ ⊤ := (tsum_geometric_lt_top.mpr hq).ne
  let K : ℝ≥0∞ := 1 + a * ∑' k : ℕ, q ^ k
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top ha hs⟩
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one le_self_add
  refine ⟨p, K.toReal, hp, ENNReal.toReal_pos hKpos.ne' hK, ?_⟩
  intro mu u hu htail
  rw [ENNReal.ofReal_toReal hK]
  exact qZu mu hu hM hp.le htail
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem qZw {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R),
        qp A u x ≤ 0) →
      (∃ x ∈ q15 B, u x ≤ 1) →
      ∫⁻ x in q15 B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal C * volume (q15 B) := by
  obtain ⟨M, theta, hM, htheta, htheta1, htail⟩ :=
    qZq (ι := ι) hlam hL
  obtain ⟨p, C, hp, hC, hm⟩ := qZv
    (X := EuclideanSpace ℝ ι) hM htheta htheta1
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hpoint
  have h := hm (volume.restrict (q15 B)) u hu.continuous.measurable (fun k ↦ by
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hu.continuous.measurable),
      Measure.restrict_apply_univ]
    exact htail B R hR hB A u hu hnonneg hlo hhi hLu hpoint k)
  simpa only [Measure.restrict_apply_univ] using h
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
theorem qZx {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (u : X → ℝ) {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu) =
      ENNReal.ofReal t ^ p * ∫⁻ x, ENNReal.ofReal (t⁻¹ * u x) ^ p ∂mu := by
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  have he : ENNReal.ofReal (u x) = ENNReal.ofReal t * ENNReal.ofReal (t⁻¹ * u x) := by
    rw [← ENNReal.ofReal_mul ht.le, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ hp]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem qZy {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R t : ℝ), 0 < R → 0 < t →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R),
        qp A u x ≤ 0) →
      (∃ x ∈ q15 B, u x ≤ t) →
      ∫⁻ x in q15 B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal (C * t ^ p) * volume (q15 B) := by
  obtain ⟨p, C, hp, hC, hmain⟩ := qZw (ι := ι) hlam hL
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R t hR ht hB A u hu hnonneg hlo hhi hLu hpoint
  have hnonneg' : ∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R),
      0 ≤ t⁻¹ • u x := fun x hx ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg x hx)
  have hLu' : ∀ x ∈ Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R),
      qp A (fun y ↦ t⁻¹ • u y) x ≤ 0 := by
    intro x hx
    rw [qiq A hu]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (hLu x hx)
  have hpoint' : ∃ x ∈ q15 B, t⁻¹ • u x ≤ 1 := by
    obtain ⟨x, hx, hux⟩ := hpoint
    refine ⟨x, hx, ?_⟩
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using (div_le_one ht).mpr hux
  have hn := hmain B R hR hB A (fun y ↦ t⁻¹ • u y) (hu.const_smul t⁻¹)
    hnonneg' hlo hhi hLu' hpoint'
  calc
    (∫⁻ x in q15 B, ENNReal.ofReal (u x) ^ p) = ENNReal.ofReal t ^ p *
        ∫⁻ x in q15 B, ENNReal.ofReal (t⁻¹ * u x) ^ p :=
      qZx _ u ht hp.le
    _ ≤ ENNReal.ofReal t ^ p * (ENNReal.ofReal C * volume (q15 B)) :=
      mul_le_mul_of_nonneg_left hn zero_le
    _ = ENNReal.ofReal (C * t ^ p) * volume (q15 B) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_pos ht]
      ac_rfl
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem qBK {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R t K : ℝ), 0 < R → 0 < t → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R),
        qp A u x ≤ 2 * K * lam * Fintype.card ι) →
      (∃ x ∈ q15 B, u x ≤ t) →
      ∫⁻ x in q15 B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal (C * (t + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2) ^ p) *
          volume (q15 B) := by
  obtain ⟨p, C, hp, hC, hh⟩ := qZy (ι := ι) hlam hL
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R t K hR ht hK hB A u hu hnonneg hlo hhi hLu hpoint
  let D : ℝ := 8 * (Fintype.card ι : ℝ) * R
  let w := fun x ↦ u x + K • q8e (q1q B) D x
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 < t + K * D ^ 2 := by nlinarith [mul_nonneg hK (sq_nonneg D)]
  have hQ : q15 B ⊆ Metric.closedBall (q1q B) D := by
    apply (qeq B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    dsimp [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  have hw : ContDiff ℝ 2 w :=
    hu.add (((qm1 (q1q B) D).of_le (by simp)).const_smul K)
  have hwn : ∀ x ∈ Metric.closedBall (q1q B) D, 0 ≤ w x := by
    intro x hx
    exact add_nonneg (hnonneg x hx) (mul_nonneg hK (qrD hD hx))
  have hwL : ∀ x ∈ Metric.ball (q1q B) D, qp A w x ≤ 0 := by
    intro x hx
    apply qYt A hu (q1q B) x D hK
      (hlo x (Metric.ball_subset_closedBall hx))
    simpa only [finrank_euclideanSpace] using hLu x hx
  have hwp : ∃ x ∈ q15 B, w x ≤ t + K * D ^ 2 := by
    obtain ⟨x, hx, hux⟩ := hpoint
    refine ⟨x, hx, ?_⟩
    have hqb := mul_le_mul_of_nonneg_left (qYs (q1q B) x D) hK
    change u x + K * q8e (q1q B) D x ≤ _
    linarith
  have hbound := hh B R (t + K * D ^ 2) hR hT hB A w hw hwn hlo hhi hwL hwp
  apply le_trans (lintegral_mono_ae ?_) hbound
  filter_upwards [ae_restrict_mem (qfQ B)] with x hx
  apply ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
  have hq := mul_nonneg hK (qrD hD (hQ hx))
  change u x ≤ u x + K * q8e (q1q B) D x
  linarith
end KAD
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
theorem qZz {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (f : X → ℝ≥0∞)
    {a : ℝ≥0∞} (h : (∫⁻ x in S, f x ∂μ) < a * μ S) :
    ∃ x ∈ S, f x < a := by
  by_contra! hn
  have hlo : a * μ S ≤ ∫⁻ x in S, f x ∂μ := by
    calc
      _ = ∫⁻ _x in S, a ∂μ := by simp
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [ae_restrict_mem hS] with x hx
        exact hn x hx)
  exact (not_lt_of_ge hlo) h
theorem qZA {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] (μ : Measure X) {S : Set X}
    (hS : MeasurableSet S) (hμ0 : μ S ≠ 0) (hμfin : μ S ≠ ∞)
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    {A : ℝ} (hA : 0 < A)
    (hbound : ∀ i, (∫⁻ x in S, f i x ∂μ) ≤ ENNReal.ofReal A * μ S) :
    ∃ x ∈ S, ∀ i, f i x < ENNReal.ofReal (2 * (Fintype.card I : ℝ) * A) := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hsum : (∫⁻ x in S, ∑ i, f i x ∂μ) ≤ ENNReal.ofReal (N * A) * μ S := by
    calc
      _ = ∑ i, ∫⁻ x in S, f i x ∂μ := by
        exact lintegral_finsetSum _ (fun i _ ↦ hf i)
      _ ≤ ∑ _i : I, ENNReal.ofReal A * μ S := Finset.sum_le_sum (fun i _ ↦ hbound i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        rw [ENNReal.ofReal_mul hN.le]
        congr 2
        simp [N]
  have hstrict : ENNReal.ofReal (N * A) * μ S <
      ENNReal.ofReal (2 * N * A) * μ S := by
    apply (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)).mp
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ N * A),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * N * A)]
    exact mul_lt_mul_of_pos_right (by nlinarith) (ENNReal.toReal_pos hμ0 hμfin)
  obtain ⟨x, hx, hxsum⟩ := qZz μ hS
    (fun x ↦ ∑ i, f i x) (hsum.trans_lt hstrict)
  refine ⟨x, hx, fun i ↦ ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ bot_le) (Finset.mem_univ i)).trans_lt hxsum
end KAD
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
theorem qBL {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] {p C : ℝ} (hp : 0 < p) (hC : 0 < C) :
    ∃ K > 0, ∀ (μ : Measure X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ∞ →
      ∀ D : ℝ, 0 < D → ∀ v : I → X → ℝ,
      (∀ i, Measurable (v i)) → (∀ i x, x ∈ S → 0 ≤ v i x) →
      (∀ i, (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
        ENNReal.ofReal (C * D ^ p) * μ S) →
      ∃ x ∈ S, ∀ i, v i x ≤ K * D := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let K := (2 * N * C) ^ p⁻¹
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hKpow : K ^ p = 2 * N * C := Real.rpow_inv_rpow (by positivity) hp.ne'
  refine ⟨K, hK, ?_⟩
  intro μ S hS hμ0 hμfin D hD v hv hnonneg hbound
  have hf (i : I) : Measurable (fun x ↦ ENNReal.ofReal (v i x) ^ p) := by
    fun_prop
  obtain ⟨x, hx, hpoint⟩ := qZA μ hS hμ0 hμfin
    (fun i x ↦ ENNReal.ofReal (v i x) ^ p) hf (by positivity : 0 < C * D ^ p) hbound
  refine ⟨x, hx, fun i ↦ ?_⟩
  have hi := hpoint i
  rw [ENNReal.ofReal_rpow_of_nonneg (hnonneg i x hx) hp.le] at hi
  have hreal : (v i x) ^ p < 2 * N * (C * D ^ p) := by
    by_contra! hn
    exact (not_le_of_gt hi) (ENNReal.ofReal_le_ofReal hn)
  apply (Real.rpow_le_rpow_iff (hnonneg i x hx) (mul_nonneg hK.le hD.le) hp).mp
  rw [Real.mul_rpow hK.le hD.le, hKpow]
  nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
theorem qZB
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : Box ι) (R K s : ℝ), 0 < R → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : Fin 2 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (v : Fin 2 → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (v j)) →
      (∀ j, ∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ v j x) →
      (∀ j, ∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (A j x w)) →
      (∀ j, ∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ w,
        inner ℝ w (A j x w) ≤ L * ‖w‖ ^ 2) →
      (∀ j, ∀ x ∈ Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R),
        qp (A j) (v j) x ≤ 2 * K * lam * Fintype.card ι) →
      (∀ x ∈ q15 B, s ≤ v 0 x + v 1 x) →
      ∃ j : Fin 2, ∀ x ∈ q15 B,
        c * s - K * (8 * (Fintype.card ι : ℝ) * R) ^ 2 ≤ v j x := by
  classical
  obtain ⟨p, H, hp, hH, hh⟩ := qBK (ι := ι) hlam hL
  obtain ⟨J, hJ, hj⟩ := qBL
    (X := EuclideanSpace ℝ ι) (I := Fin 2) hp hH
  let c := 1 / (4 * J)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro B R K s hR hK hB A v hv hnonneg hlo hhi hLu hsum
  let D := 8 * (Fintype.card ι : ℝ) * R
  let t := c * s - K * D ^ 2
  have hQ : q15 B ⊆ Metric.closedBall (q1q B) D := by
    apply (qeq B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    dsimp [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  by_cases ht : t ≤ 0
  · exact ⟨0, fun x hx => ht.trans (hnonneg 0 x (hQ hx))⟩
  have htpos : 0 < t := lt_of_not_ge ht
  have hcs : 0 < c * s := by
    have he : 0 ≤ K * D ^ 2 := mul_nonneg hK (sq_nonneg _)
    dsimp only [t] at htpos
    linarith
  have hs : 0 < s := (mul_pos_iff_of_pos_left hc).mp hcs
  by_contra! hn
  have hQ0 : volume (q15 B) ≠ 0 := ne_of_gt
    ((Metric.measure_ball_pos volume (q1q B) hR).trans_le
      (measure_mono (qm4 B hB)))
  have hQfin : volume (q15 B) ≠ ∞ := ne_of_lt
    ((measure_mono hQ).trans_lt measure_closedBall_lt_top)
  have hmoment (j : Fin 2) : (∫⁻ x in q15 B, ENNReal.ofReal (v j x) ^ p) ≤
      ENNReal.ofReal (H * (c * s) ^ p) * volume (q15 B) := by
    obtain ⟨x, hx, hvx⟩ := hn j
    have h := hh B R t K hR htpos hK hB (A j) (v j) (hv j)
      (hnonneg j) (hlo j) (hhi j) (hLu j) ⟨x, hx, hvx.le⟩
    have he : t + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2 = c * s := by dsimp [t, D]; ring
    simpa only [he] using h
  obtain ⟨x, hx, hpoint⟩ := hj volume (q15 B) (qfQ B)
    hQ0 hQfin (c * s) hcs v (fun j => (hv j).continuous.measurable)
    (fun j x hx => hnonneg j x (hQ hx)) hmoment
  have hzero := hpoint 0
  have hone := hpoint 1
  have he : J * (c * s) = s / 4 := by dsimp [c]; field_simp
  rw [he] at hzero hone
  linarith [hsum x hx]
end KAD
end
end
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
theorem qZC {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] {p H δ C E : ℝ}
    (hp : 0 < p) (hH : 0 < H) (hδ : 0 < δ) (hC : 0 < C) (hE : 0 ≤ E) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (μ : Measure X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ∞ →
      ∀ (v : I → X → ℝ) (d : I → ℝ) (r small large : ℝ),
      0 < r → (∀ i, 0 ≤ d i) → (∀ i, Measurable (v i)) →
      (∀ i x, x ∈ S → 0 ≤ v i x) →
      (∀ i, (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
        ENNReal.ofReal (H * (d i + r) ^ p) * μ S) →
      (∀ y ∈ S, δ * small ≤ C * (∑ i, v i y) + E * r) →
      (∑ i, d i) ≤ large - small → small ≤ θ * large + r := by
  classical
  obtain ⟨K, hK, hpoint⟩ := qBL (X := X) (I := I) hp hH
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let A := (C * N * K + E) / δ
  have hA : 0 < A := div_pos (by positivity) hδ
  let θ := A / (1 + A)
  have hθ : 0 < θ := div_pos hA (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro μ S hS hμ0 hμfin v d r small large hr hd hv hnonneg hmom hcomp hdiff
  let D := (∑ i, d i) + r
  have hsumd : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ ↦ hd i)
  have hD : 0 < D := by dsimp [D]; linarith
  have hrD : r ≤ D := by dsimp [D]; linarith
  have hdi (i : I) : d i + r ≤ D := by
    have h := Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ i)
    dsimp [D]
    linarith
  have hmomD (i : I) : (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
      ENNReal.ofReal (H * D ^ p) * μ S := by
    apply (hmom i).trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hd i]) (hdi i) hp.le) hH.le
  obtain ⟨y, hy, hyv⟩ := hpoint μ S hS hμ0 hμfin D hD v hv hnonneg hmomD
  have hvsum : (∑ i, v i y) ≤ N * (K * D) := by
    calc
      _ ≤ ∑ _i : I, K * D := Finset.sum_le_sum (fun i _ ↦ hyv i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hraw : δ * small ≤ (C * N * K + E) * D := by
    have hc := hcomp y hy
    have hcv := mul_le_mul_of_nonneg_left hvsum hC.le
    have he := mul_le_mul_of_nonneg_left hrD hE
    nlinarith
  have hcontrol : small ≤ A * D := by
    calc
      small ≤ ((C * N * K + E) * D) / δ :=
        (le_div_iff₀ hδ).mpr (by nlinarith [hraw])
      _ = A * D := by dsimp [A]; ring
  have hcontrol' : small ≤ A * (large - small + r) := by
    apply hcontrol.trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    dsimp [D]
    linarith
  have hlast : small ≤ θ * (large + r) := by
    dsimp [θ]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + A)).mpr
    nlinarith
  apply hlast.trans
  nlinarith [mul_le_mul_of_nonneg_right hθ1.le hr.le]
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qZD (u v : E) (a b : ℝ) :
    ((a + b) / 2) • rankOne ℝ (u + v) (u + v) +
      ((a - b) / 2) • rankOne ℝ (u - v) (u - v) =
    a • rankOne ℝ u u + a • rankOne ℝ v v +
      b • rankOne ℝ u v + b • rankOne ℝ v u := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module
omit [FiniteDimensional ℝ E] in
theorem qZE (u v : E) :
    rankOne ℝ (u + v) (u + v) + rankOne ℝ (u - v) (u - v) =
      (2 : ℝ) • rankOne ℝ u u + (2 : ℝ) • rankOne ℝ v v := by
  simpa only [add_zero, sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, zero_smul, add_zero] using qZD u v 2 0
omit [FiniteDimensional ℝ E] in
theorem qZF {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]
omit [FiniteDimensional ℝ E] in
theorem qrI {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (qZF b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]
omit [FiniteDimensional ℝ E] in
theorem qZG {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) :
    (∑ i, rankOne ℝ (b i) (b i)) +
      ∑ i, ∑ j, (rankOne ℝ (b i + b j) (b i + b j) +
        rankOne ℝ (b i - b j) (b i - b j)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp_rw [qZE, Finset.sum_add_distrib]
  have hleft : (∑ i : I, ∑ _j : I, (2 : ℝ) • rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ i, rankOne ℝ (b i) (b i)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  have hright : (∑ _i : I, ∑ j : I, (2 : ℝ) • rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ j, rankOne ℝ (b j) (b j)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  rw [hleft, hright, b.sum_rankOne_eq_id]
  module
end KAD
end
end
section
noncomputable section
namespace KAD
theorem qZH
    {B J V : Type*} [Fintype B] [Nonempty B] [Fintype J]
    [AddCommGroup V] [Module ℝ V]
    (v : B → J → V) (P : V) (hframe : ∀ b, ∑ j, v b j = P)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ δ > 0, ∀ b₀ : B, ∀ a : J → ℝ,
      (∀ j, m ≤ a j ∧ a j ≤ M) →
      ∃ c : B → J → ℝ,
        (∀ b j, δ ≤ c b j ∧ c b j ≤ M) ∧
        (∑ b, ∑ j, c b j • v b j) = ∑ j, a j • v b₀ j := by
  classical
  let N : ℝ := Fintype.card B
  have hN : 1 ≤ N := by
    have hn : 1 ≤ Fintype.card B := Fintype.card_pos
    dsimp [N]
    exact_mod_cast hn
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let δ := m / (2 * N)
  have hδ : 0 < δ := div_pos hm (by positivity)
  have hδeq : δ * (2 * N) = m := div_mul_cancel₀ _ (by positivity)
  have hδN : δ ≤ δ * N := by nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro b₀ a ha
  let c : B → J → ℝ := fun b j ↦ δ + if b = b₀ then a j - δ * N else 0
  refine ⟨c, ?_, ?_⟩
  · intro b j
    by_cases hb : b = b₀
    · simp only [c, hb, ite_true]
      constructor <;> nlinarith [(ha j).1, (ha j).2]
    · simp only [c, hb, ite_false, add_zero]
      exact ⟨le_rfl, by nlinarith⟩
  · have hs (b : B) : (∑ j, c b j • v b j) =
        δ • P + if b = b₀ then (∑ j, a j • v b₀ j) - (δ * N) • P else 0 := by
      by_cases hb : b = b₀
      · subst b
        simp only [c, ite_true, add_smul, sub_smul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.smul_sum, hframe]
      · simp only [c, hb, ite_false, add_zero, ← Finset.smul_sum, hframe]
    simp_rw [hs]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Nat.cast_smul_eq_nsmul ℝ]
    change N • (δ • P) + ((∑ j, a j • v b₀ j) - (δ * N) • P) = _
    module
end KAD
end
end
section
noncomputable section
namespace KAD
theorem qZI {I : Type*} [Fintype I]
    (a M x y : I → ℝ) {δ C e : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, δ ≤ a i ∧ a i ≤ C)
    (hx : ∀ i, x i ≤ M i) (hy : ∀ i, y i ≤ M i)
    (hrel : -e ≤ ∑ i, a i * (x i - y i)) (k : I) :
    δ * (M k - x k) ≤ C * (∑ i, (M i - y i)) + e := by
  classical
  have ha0 (i) : 0 ≤ a i := hδ.trans (ha i).1
  have hfirst : δ * (M k - x k) ≤ ∑ i, a i * (M i - x i) := by
    calc
      _ ≤ a k * (M k - x k) :=
        mul_le_mul_of_nonneg_right (ha k).1 (sub_nonneg.mpr (hx k))
      _ ≤ ∑ i, a i * (M i - x i) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha0 i) (sub_nonneg.mpr (hx i)))
          (Finset.mem_univ k)
  have hsecond : (∑ i, a i * (M i - y i)) ≤ C * (∑ i, (M i - y i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (ha i).2 (sub_nonneg.mpr (hy i))
  have hid : (∑ i, a i * (M i - x i)) + (∑ i, a i * (x i - y i)) =
      ∑ i, a i * (M i - y i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith
end KAD
end
end
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KAD
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
theorem qZJ {lam L δ C F : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C) (hF : 0 ≤ F) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (B : Box ι) (R K : ℝ), 0 < R → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ) (M m Msmall msmall : J → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ z,
        lam * ‖z‖ ^ 2 ≤ inner ℝ z (A x z)) →
      (∀ x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R), ∀ z,
        inner ℝ z (A x z) ≤ L * ‖z‖ ^ 2) →
      (∀ j x, x ∈ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R) →
        m j ≤ w j x ∧ w j x ≤ M j) →
      (∀ j x, x ∈ Metric.ball (q1q B) (8 * (Fintype.card ι : ℝ) * R) →
        -(2 * K * lam * Fintype.card ι) ≤ qp A (w j) x) →
      (∀ j, m j ≤ msmall j ∧ msmall j ≤ Msmall j ∧ Msmall j ≤ M j) →
      (∀ j, ∃ x ∈ q15 B, w j x = Msmall j) →
      (∀ j, ∃ x ∈ q15 B, w j x = msmall j) →
      (∀ x ∈ q15 B, ∀ y ∈ q15 B,
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * R) ≤ ∑ j, a j * (w j x - w j y)) →
      (∑ j, (Msmall j - msmall j)) ≤ θ * (∑ j, (M j - m j)) +
        (R + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2) := by
  classical
  obtain ⟨p, H, hp, hH, hh⟩ := qBK (ι := ι) hlam hL
  let N : ℝ := Fintype.card J
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  obtain ⟨θ, hθ, hθ1, hosc⟩ := qZC
    (X := EuclideanSpace ℝ ι) (I := J) hp hH hδ (mul_pos hN hC) (mul_nonneg hN.le hF)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro B R K hR hK hB A w M m Msmall msmall hw hlo hhi houter hsource hlevels hmax hmin hrel
  let r := R + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2
  let d : J → ℝ := fun j ↦ M j - Msmall j
  let v : J → EuclideanSpace ℝ ι → ℝ := fun j x ↦ M j - w j x
  have hr : 0 < r := by dsimp [r]; positivity
  have hRr : R ≤ r := by dsimp [r]; nlinarith [mul_nonneg hK (sq_nonneg (8 * (Fintype.card ι : ℝ) * R))]
  have hd (j : J) : 0 ≤ d j := sub_nonneg.mpr (hlevels j).2.2
  have hQ : q15 B ⊆ Metric.closedBall (q1q B) (8 * (Fintype.card ι : ℝ) * R) := by
    apply (qeq B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  have hQ0 : volume (q15 B) ≠ 0 := ne_of_gt
    ((Metric.measure_ball_pos volume (q1q B) hR).trans_le
      (measure_mono (qm4 B hB)))
  have hQfin : volume (q15 B) ≠ ∞ := ne_of_lt
    ((measure_mono hQ).trans_lt measure_closedBall_lt_top)
  have hv (j : J) : ContDiff ℝ 2 (v j) := contDiff_const.sub (hw j)
  have hvnonneg (j : J) (x) (hx : x ∈ q15 B) : 0 ≤ v j x :=
    sub_nonneg.mpr (houter j x (hQ hx)).2
  have hmom (j : J) : (∫⁻ x in q15 B, ENNReal.ofReal (v j x) ^ p) ≤
      ENNReal.ofReal (H * (d j + r) ^ p) * volume (q15 B) := by
    have ht : 0 < d j + R := add_pos_of_nonneg_of_pos (hd j) hR
    have hpoint : ∃ x ∈ q15 B, v j x ≤ d j + R := by
      obtain ⟨x, hx, hxw⟩ := hmax j
      refine ⟨x, hx, ?_⟩
      dsimp [v, d]
      rw [hxw]
      linarith
    have hs := hh B R (d j + R) K hR ht hK hB A (v j) (hv j)
      (fun x hx ↦ sub_nonneg.mpr (houter j x hx).2) hlo hhi (by
        intro x hx
        change qp A (fun y ↦ M j - w j y) x ≤ _
        rw [qlZ A (hw j)]
        linarith [hsource j x hx]) hpoint
    simpa only [r, add_assoc] using hs
  have hcomp (y) (hy : y ∈ q15 B) :
      δ * (∑ j, (Msmall j - msmall j)) ≤ (N * C) * (∑ j, v j y) + (N * F) * r := by
    have hk (j : J) : δ * (Msmall j - msmall j) ≤ C * (∑ i, v i y) + F * R := by
      obtain ⟨x, hx, hxw⟩ := hmin j
      obtain ⟨a, ha, har⟩ := hrel x hx y hy
      have hc := qZI a M (fun i ↦ w i x) (fun i ↦ w i y)
        hδ.le ha (fun i ↦ (houter i x (hQ hx)).2) (fun i ↦ (houter i y (hQ hy)).2) har j
      rw [hxw] at hc
      apply le_trans _ hc
      exact mul_le_mul_of_nonneg_left (by linarith [(hlevels j).2.2]) hδ.le
    calc
      _ = ∑ j, δ * (Msmall j - msmall j) := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : J, (C * (∑ i, v i y) + F * R) := Finset.sum_le_sum (fun j _ ↦ hk j)
      _ = (N * C) * (∑ i, v i y) + (N * F) * R := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [N]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hRr (mul_nonneg hN.le hF))
  have hdiff : (∑ j, d j) ≤ (∑ j, (M j - m j)) - ∑ j, (Msmall j - msmall j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [d]
    linarith [(hlevels j).1]
  exact hosc volume (q15 B) (qfQ B) hQ0 hQfin v d r
    (∑ j, (Msmall j - msmall j)) (∑ j, (M j - m j)) hr hd
    (fun j ↦ (hv j).continuous.measurable) hvnonneg hmom hcomp hdiff
end KAD
end
end
section
open Set Metric
noncomputable section
namespace KAD
variable {E : Type*} [MetricSpace E] [ProperSpace E]
def q8f (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sSup (w '' closedBall z r)
def q8g (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sInf (w '' closedBall z r)
theorem qcV {w : E → ℝ} (hw : Continuous w)
    {z x : E} {r : ℝ} (hx : x ∈ closedBall z r) :
    q8g w z r ≤ w x ∧ w x ≤ q8f w z r := by
  exact ⟨csInf_le ((isCompact_closedBall z r).bddBelow_image hw.continuousOn)
      (mem_image_of_mem w hx),
    le_csSup ((isCompact_closedBall z r).bddAbove_image hw.continuousOn)
      (mem_image_of_mem w hx)⟩
theorem qrJ {w : E → ℝ} (hw : Continuous w) (z : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x ∈ closedBall z r, w x = q8f w z r := by
  have hne : (closedBall z r).Nonempty := ⟨z, by simp [hr]⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn hne hw.continuousOn
  refine ⟨x, hx, le_antisymm (qcV hw hx).2 ?_⟩
  apply csSup_le (hne.image w)
  rintro a ⟨y, hy, rfl⟩
  exact hmax hy
theorem qrK {w : E → ℝ} (hw : Continuous w) (z : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x ∈ closedBall z r, w x = q8g w z r := by
  have hne : (closedBall z r).Nonempty := ⟨z, by simp [hr]⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall z r).exists_isMinOn hne hw.continuousOn
  refine ⟨x, hx, le_antisymm ?_ (qcV hw hx).1⟩
  apply le_csInf (hne.image w)
  rintro a ⟨y, hy, rfl⟩
  exact hmin hy
theorem qBM {w : E → ℝ} (hw : Continuous w) (z : E) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    q8g w z s ≤ q8g w z r ∧ q8f w z r ≤ q8f w z s := by
  obtain ⟨x, hx, hxw⟩ := qrK hw z hr
  obtain ⟨y, hy, hyw⟩ := qrJ hw z hr
  constructor
  · rw [← hxw]
    exact (qcV hw (closedBall_subset_closedBall hrs hx)).1
  · rw [← hyw]
    exact (qcV hw (closedBall_subset_closedBall hrs hy)).2
def qaF {J : Type*} [Fintype J] (w : J → E → ℝ) (z : E) (r : ℝ) : ℝ :=
  ∑ j, (q8f (w j) z r - q8g (w j) z r)
theorem qZK {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    qaF w z r ≤ qaF w z s := by
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨hlo, hhi⟩ := qBM (hw j) z hr hrs
  linarith
theorem qZL {w : E → ℝ} (hw : Continuous w)
    {z x y : E} {r : ℝ} (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    |w x - w y| ≤ q8f w z r - q8g w z r := by
  obtain ⟨hxl, hxu⟩ := qcV hw hx
  obtain ⟨hyl, hyu⟩ := qcV hw hy
  rw [abs_le]
  constructor <;> linarith
theorem qZM {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r W : ℝ}
    (hr : 0 ≤ r) (hbound : ∀ j x, x ∈ closedBall z r → |w j x| ≤ W) :
    qaF w z r ≤ 2 * W * Fintype.card J := by
  calc
    _ ≤ ∑ _j : J, 2 * W := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨x, hx, hxw⟩ := qrJ (hw j) z hr
      obtain ⟨y, hy, hyw⟩ := qrK (hw j) z hr
      have hxu := (abs_le.mp (hbound j x hx)).2
      have hyl := (abs_le.mp (hbound j y hy)).1
      rw [← hxw, ← hyw]
      linarith
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end KAD
end
end
section
open Set Metric BoxIntegral
noncomputable section
namespace KAD
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def qcW (z : EuclideanSpace ℝ ι) (r : ℝ) (hr : 0 < r) : Box ι where
  lower i := z i - r
  upper i := z i + r
  lower_lt_upper i := by linarith
omit [Fintype ι] [Nonempty ι] in
theorem qiu (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) (i : ι) :
    (qcW z r hr).upper i - (qcW z r hr).lower i = 2 * r := by
  dsimp [qcW]
  ring
omit [Fintype ι] [Nonempty ι] in
theorem qrL (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    q1q (qcW z r hr) = z := by
  ext i
  change (z i - r + (z i + r)) / 2 = z i
  ring
omit [Nonempty ι] in
theorem qBN (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    closedBall z r ⊆ q15 (qcW z (2 * r) (by positivity)) := by
  have h := qm4 (qcW z (2 * r) (by positivity))
    (qiu z (by positivity))
  rw [qrL] at h
  exact (closedBall_subset_ball (by linarith : r < 2 * r)).trans h
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace BoxIntegral
theorem qZN
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ r q C : ℝ, 0 < r ∧ r < 1 ∧ 0 < q ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (K s : ℝ), 0 ≤ K → 0 ≤ s →
      ∀ (A : Fin 2 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : Fin 2 → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (u j)) →
      (∀ j, ∀ x ∈ qf v, 0 ≤ u j x) →
      (∀ j, ∀ x ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A j x w)) →
      (∀ j, ∀ x ∈ qf v, ∀ w, inner ℝ w (A j x w) ≤ L * ‖w‖ ^ 2) →
      (∀ j, ∀ x ∈ q2C v,
        qp (A j) (u j) x ≤ 2 * K * lam * Fintype.card ι) →
      (∀ x ∈ qf v, s * inner ℝ v x ≤ u 0 x + u 1 x) →
      ∃ j : Fin 2, ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
        (q * s - C * K) * inner ℝ v x ≤ u j x := by
  classical
  obtain ⟨c, hc, hpair⟩ := qZB (ι := ι) hlam hL
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let r : ℝ := 1 / (1024 * (d + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : 1024 * (d + 1) * r = 1 := by dsimp [r]; field_simp
  have hrsmall : r ≤ 1 / 1024 := by nlinarith [mul_pos hd hr]
  let H := 32 * d * r
  have hH : 0 < H := by dsimp [H]; positivity
  have hHsmall : H ≤ 1 / 8 := by dsimp [H]; nlinarith
  let a := L * d / (lam * r ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hae : a * (lam * r ^ 2) = L * d := div_mul_cancel₀ _ (by positivity)
  let P := a * (1 / 4) * Real.exp (-a * (1 / 4) ^ 2)
  have hP : 0 < P := by dsimp [P]; positivity
  let q := c / 8 * P
  let C := H ^ 2 * P + 1 / 2
  refine ⟨r, q, C, hr, by linarith, by dsimp [q]; positivity,
    by dsimp [C]; positivity, ?_⟩
  intro v hv K s hK hs A u hu hpos hlo hhi hLu hsum
  let z := (1 / 4 : ℝ) • v
  let B := qcW z (4 * r) (by positivity)
  have hz : ‖z‖ = 1 / 4 := by simp [z, norm_smul, hv]
  have hzv : inner ℝ v z = 1 / 4 := by simp [z, real_inner_smul_right, hv]
  have hcenter : q1q B = z := qrL z (by positivity)
  have hheight (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) :
      1 / 8 ≤ inner ℝ v x := by
    have hdist : ‖x - z‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hinner := abs_real_inner_le_norm v (x - z)
    rw [hv, one_mul, inner_sub_right, hzv, abs_le] at hinner
    linarith [hinner.1]
  have hnorm (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) : ‖x‖ < 1 := by
    have hdist : ‖x - z‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  have hclosed (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) :
      x ∈ qf v := ⟨(hnorm x hx).le, (by linarith [hheight x hx])⟩
  have hopen (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.ball z H) :
      x ∈ q2C v :=
    ⟨hnorm x (Metric.ball_subset_closedBall hx), by linarith [hheight x (Metric.ball_subset_closedBall hx)]⟩
  have hrad : 8 * (Fintype.card ι : ℝ) * (4 * r) = H := by dsimp [H, d]; ring
  have hQ : q15 B ⊆ Metric.closedBall z H := by
    have hh := qeq B (by positivity : (0 : ℝ) ≤ 4 * r)
      (qiu z (by positivity))
    rw [hcenter] at hh
    apply hh.trans
    apply Metric.closedBall_subset_closedBall
    dsimp [H, d]
    nlinarith [mul_pos hd hr]
  obtain ⟨j, hj⟩ := hpair B (4 * r) K (s / 8) (by positivity) hK
    (qiu z (by positivity)) A u hu
    (fun j x hx => hpos j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hlo j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hhi j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hLu j x (hopen x (by simpa only [hcenter, hrad] using hx)))
    (fun x hx => (by
      have hh := mul_le_mul_of_nonneg_left (hheight x (hQ hx)) hs
      exact (by nlinarith : s / 8 ≤ s * inner ℝ v x).trans (hsum x (hclosed x (hQ hx)))))
  let l := max (c * (s / 8) - K * H ^ 2) 0
  have hl : 0 ≤ l := le_max_right _ _
  have hinner : ∀ x ∈ Metric.closedBall z (2 * r), l ≤ u j x := by
    intro x hx
    have hxQ : x ∈ q15 B := by
      have hh := qBN z (by positivity : (0 : ℝ) < 2 * r) hx
      convert (preTransparency := .instances) hh using 1 ; simp only [B]; congr 2 ; ring
    apply max_le
    · simpa only [hrad] using hj x hxQ
    · exact hpos j x (hclosed x (hQ hxQ))
  have hhopf := qYM v hv (A j) (hu j) ha.le
    (by norm_num : (0 : ℝ) < 1 / 4) (le_refl _) hr (by linarith)
    hl hK hlam (by simpa only [finrank_euclideanSpace] using (by nlinarith [hae] : L * d ≤ 2 * a * lam * r ^ 2))
    (hpos j) (hlo j) (hhi j)
    (by simpa only [finrank_euclideanSpace] using hLu j) hinner
  refine ⟨j, ?_⟩
  intro x hx ht
  have hcoeff : q * s - C * K ≤ l * a * (1 / 4) * Real.exp (-a * (1 / 4) ^ 2) - 2 * K * (1 / 4) := by
    have hh := mul_le_mul_of_nonneg_right (le_max_left (c * (s / 8) - K * H ^ 2) 0) hP.le
    dsimp only [q, C, l, P] at *
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoeff ht).trans (hhopf x hx ht)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
section LinearHeight
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qZO (v : E) : gradient (fun x => inner ℝ v x) = fun _ => v := by
  funext x
  change (toDual ℝ E).symm (fderiv ℝ (toDual ℝ E v) x) = v
  rw [(toDual ℝ E v).fderiv]
  exact (toDual ℝ E).symm_apply_apply v
theorem qBO (A : E → E →L[ℝ] E) (v x : E) :
    qp A (fun y => inner ℝ v y) x = 0 := by
  unfold qp
  rw [qZO]
  simp
theorem qZP (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (v : E) (m : ℝ) (x : E) :
    qp A (fun y => u y - m * inner ℝ v y) x = qp A u x := by
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ E v).contDiff
  have he : (fun y => u y - m * inner ℝ v y) = fun y => u y + (-m) • inner ℝ v y := by
    funext y; simp [sub_eq_add_neg]
  rw [he, qbB A hu hh, qBO]
  ring
theorem qZQ (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (v : E) (m : ℝ) (x : E) :
    qp A (fun y => m * inner ℝ v y - u y) x = -qp A u x := by
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ E v).contDiff
  have hn : ContDiff ℝ 2 (fun y => (0 : ℝ) - u y) := contDiff_const.sub hu
  have he : (fun y => m * inner ℝ v y - u y) = fun y => (0 - u y) + m • inner ℝ v y := by
    funext y; simp only [smul_eq_mul]; ring
  rw [he, qbB A hn hh, qBO,
    qlZ A hu]
  ring
end LinearHeight
theorem qZR
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ r θ C : ℝ, 0 < r ∧ r < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (K m M : ℝ), 0 ≤ K → m ≤ M →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ qf v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ qf v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ q2C v, |qp A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∃ m' M' : ℝ, m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧
        M' - m' ≤ (1 - θ) * (M - m) + C * K ∧
        ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
          m' * inner ℝ v x ≤ u x ∧ u x ≤ M' * inner ℝ v x := by
  classical
  obtain ⟨r, q, C, hr, hr1, hq, hC, hpair⟩ := qZN (ι := ι) hlam hL
  let θ := min q (1 / 2)
  have ht : 0 < θ := lt_min hq (by norm_num)
  have htq : θ ≤ q := min_le_left _ _
  have ht1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r, θ, C, hr, hr1, ht, ht1, hC, ?_⟩
  intro v hv K m M hK hmM A u hu hbound hlo hhi hLu
  let w : Fin 2 → EuclideanSpace ℝ ι → ℝ :=
    ![fun x => u x - m * inner ℝ v x, fun x => M * inner ℝ v x - u x]
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ (EuclideanSpace ℝ ι) v).contDiff
  have hw (j : Fin 2) : ContDiff ℝ 2 (w j) := by
    fin_cases j
    · exact hu.sub (contDiff_const.mul hh)
    · exact (contDiff_const.mul hh).sub hu
  have hwpos (j : Fin 2) (x : EuclideanSpace ℝ ι) (hx : x ∈ qf v) : 0 ≤ w j x := by
    have hh := hbound x hx
    fin_cases j <;> dsimp [w] <;> linarith
  have hweq (j : Fin 2) (x : EuclideanSpace ℝ ι) (hx : x ∈ q2C v) :
      qp A (w j) x ≤ 2 * K * lam * Fintype.card ι := by
    have hh := abs_le.mp (hLu x hx)
    fin_cases j
    · change qp A (fun y => u y - m * inner ℝ v y) x ≤ _
      rw [qZP A hu]
      exact hh.2
    · change qp A (fun y => M * inner ℝ v y - u y) x ≤ _
      rw [qZQ A hu]
      linarith
  obtain ⟨j, hj⟩ := hpair v hv K (M - m) hK (sub_nonneg.mpr hmM)
    (fun _ => A) w hw hwpos (fun _ => hlo) (fun _ => hhi) hweq
    (fun x _ => by dsimp [w]; ring_nf; rfl)
  let δ := max (θ * (M - m) - C * K) 0
  have hd0 : 0 ≤ δ := le_max_right _ _
  have hdW : δ ≤ M - m := by
    apply max_le
    · have hh := mul_le_mul_of_nonneg_right ht1.le (sub_nonneg.mpr hmM)
      nlinarith [mul_nonneg hC.le hK]
    · linarith
  have hdcore : θ * (M - m) - C * K ≤ δ := le_max_left _ _
  have hsmall (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) (htx : 0 ≤ inner ℝ v x) :
      x ∈ qf v := ⟨hx.trans hr1.le, htx⟩
  have hraise (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) (htx : 0 ≤ inner ℝ v x) :
      δ * inner ℝ v x ≤ w j x := by
    by_cases hcore : 0 ≤ θ * (M - m) - C * K
    · have hd : δ = θ * (M - m) - C * K := max_eq_left hcore
      rw [hd]
      apply le_trans _ (hj x hx htx)
      apply mul_le_mul_of_nonneg_right _ htx
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right htq (sub_nonneg.mpr hmM)) _
    · have hd : δ = 0 := max_eq_right (le_of_not_ge hcore)
      rw [hd, zero_mul]
      exact hwpos j x (hsmall x hx htx)
  fin_cases j
  · refine ⟨m + δ, M, by linarith, by linarith, le_refl _, by nlinarith, ?_⟩
    intro x hx htx
    have hb := hbound x (hsmall x hx htx)
    have hh := hraise x hx htx
    dsimp [w] at hh
    constructor <;> nlinarith
  · refine ⟨m, M - δ, le_refl _, by linarith, by linarith, by nlinarith, ?_⟩
    intro x hx htx
    have hb := hbound x (hsmall x hx htx)
    have hh := hraise x hx htx
    dsimp [w] at hh
    constructor <;> nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
theorem qZS
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {R : ℝ} (hR : R ≠ 0) (x : E) :
    qp (fun y => A (R • y)) (fun y => R⁻¹ * u (R • y)) x =
      R * qp A u (R • x) := by
  have hh : ContDiff ℝ 2 (fun y : E => u (R • y)) := hu.comp (contDiff_id.const_smul R)
  have hs := qiq (fun y => A (R • y)) hh R⁻¹ x
  simp only [smul_eq_mul] at hs
  rw [hs]
  have he := qm0 A hu (0 : E) R x
  simp only [q1k, zero_add] at he
  rw [he]
  field_simp
theorem qZT
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ ρ θ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (R K m M : ℝ), 0 < R → 0 ≤ K → m ≤ M →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x, ‖x‖ < R → 0 < inner ℝ v x → |qp A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∃ m' M' : ℝ, m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧
        M' - m' ≤ (1 - θ) * (M - m) + C * K * R ∧
        ∀ x, ‖x‖ ≤ ρ * R → 0 ≤ inner ℝ v x →
          m' * inner ℝ v x ≤ u x ∧ u x ≤ M' * inner ℝ v x := by
  obtain ⟨ρ, θ, C, hρ, hρ1, ht, ht1, hC, hstep⟩ := qZR (ι := ι) hlam hL
  refine ⟨ρ, θ, C, hρ, hρ1, ht, ht1, hC, ?_⟩
  intro v hv R K m M hR hK hmM A u hu hbound hlo hhi hLu
  let ur := fun x : EuclideanSpace ℝ ι => R⁻¹ * u (R • x)
  have hur : ContDiff ℝ 2 ur := contDiff_const.mul (hu.comp (contDiff_id.const_smul R))
  have hnorm (x : EuclideanSpace ℝ ι) : ‖R • x‖ = R * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hheight (x : EuclideanSpace ℝ ι) : inner ℝ v (R • x) = R * inner ℝ v x :=
    real_inner_smul_right _ _ _
  have hclosed (x : EuclideanSpace ℝ ι) (hx : x ∈ qf v) :
      ‖R • x‖ ≤ R ∧ 0 ≤ inner ℝ v (R • x) := by
    rw [hnorm, hheight]
    exact ⟨by nlinarith [hx.1], mul_nonneg hR.le hx.2⟩
  obtain ⟨m', M', hml, hmM', hMu, hwidth, hnew⟩ := hstep v hv (K * R) m M
    (mul_nonneg hK hR.le) hmM (fun x => A (R • x)) ur hur
    (fun x hx => by
      have hh := hbound (R • x) (hclosed x hx).1 (hclosed x hx).2
      rw [hheight] at hh
      dsimp [ur]
      constructor
      · have h := mul_le_mul_of_nonneg_left hh.1 (inv_nonneg.mpr hR.le)
        simpa [← mul_assoc, mul_right_comm R⁻¹ m R, hR.ne'] using h
      · have h := mul_le_mul_of_nonneg_left hh.2 (inv_nonneg.mpr hR.le)
        simpa [← mul_assoc, mul_right_comm R⁻¹ M R, hR.ne'] using h)
    (fun x hx => hlo (R • x) (hclosed x hx).1 (hclosed x hx).2)
    (fun x hx => hhi (R • x) (hclosed x hx).1 (hclosed x hx).2)
    (fun x hx => by
      have hh := hLu (R • x) (by rw [hnorm]; nlinarith [hx.1])
        (by rw [hheight]; exact mul_pos hR hx.2)
      rw [qZS _ hu hR.ne', abs_mul, abs_of_pos hR]
      nlinarith)
  refine ⟨m', M', hml, hmM', hMu, by nlinarith [hwidth], ?_⟩
  intro x hx htx
  have hy : ‖R⁻¹ • x‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr (by nlinarith)
  have hty : 0 ≤ inner ℝ v (R⁻¹ • x) := by
    rw [real_inner_smul_right]; exact mul_nonneg (inv_nonneg.mpr hR.le) htx
  have hh := hnew (R⁻¹ • x) hy hty
  dsimp [ur] at hh
  simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, real_inner_smul_right] at hh
  constructor
  · have h := mul_le_mul_of_nonneg_left hh.1 hR.le
    simpa [← mul_assoc, hR.ne', mul_comm R m'] using h
  · have h := mul_le_mul_of_nonneg_left hh.2 hR.le
    simpa [← mul_assoc, hR.ne', mul_comm R M'] using h
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def q8h (v : E) (u : E → ℝ) (r : ℝ) : Set ℝ :=
  (fun x => u x / inner ℝ v x) '' {x | ‖x‖ ≤ r ∧ 0 < inner ℝ v x}
def qbD (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sInf (q8h v u r)
def qbE (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sSup (q8h v u r)
def qcX (v : E) (u : E → ℝ) (r : ℝ) : ℝ :=
  qbE v u r - qbD v u r
theorem qBP (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r : ℝ} (hr : 0 < r) : (q8h v u r).Nonempty := by
  refine ⟨u (r • v) / inner ℝ v (r • v), r • v, ?_, rfl⟩
  constructor
  · simp [norm_smul, hv, abs_of_pos hr]
  · simpa [real_inner_smul_right, hv] using hr
theorem qZU (v : E) (u : E → ℝ) {r R : ℝ} (hrR : r ≤ R) :
    q8h v u r ⊆ q8h v u R := by
  rintro t ⟨x, hx, rfl⟩
  exact ⟨x, ⟨hx.1.trans hrR, hx.2⟩, rfl⟩
theorem qrM (v : E) (u : E → ℝ) {r m M : ℝ}
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    ∀ t ∈ q8h v u r, m ≤ t ∧ t ≤ M := by
  rintro t ⟨x, hx, rfl⟩
  have h := hb x hx.1 hx.2.le
  exact ⟨(le_div_iff₀ hx.2).mpr h.1, (div_le_iff₀ hx.2).mpr h.2⟩
theorem qrN (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r m M : ℝ} (hr : 0 < r)
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    m ≤ qbD v u r ∧ qbD v u r ≤ qbE v u r ∧
      qbE v u r ≤ M := by
  have hne := qBP v hv u hr
  have hs := qrM v u hb
  have hbelow : BddBelow (q8h v u r) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (q8h v u r) := ⟨M, fun t ht => (hs t ht).2⟩
  refine ⟨le_csInf hne (fun t ht => (hs t ht).1), ?_, csSup_le hne (fun t ht => (hs t ht).2)⟩
  obtain ⟨t, ht⟩ := hne
  exact (csInf_le hbelow ht).trans (le_csSup habove ht)
theorem qrO (v : E) (u : E → ℝ)
    {r m M : ℝ}
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      qbD v u r * inner ℝ v x ≤ u x ∧
        u x ≤ qbE v u r * inner ℝ v x := by
  have hs := qrM v u hb
  have hbelow : BddBelow (q8h v u r) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (q8h v u r) := ⟨M, fun t ht => (hs t ht).2⟩
  intro x hx ht
  obtain he | he := ht.eq_or_lt
  · have hh := hb x hx ht
    simp only [← he, mul_zero] at hh ⊢
    exact hh
  · have hm : u x / inner ℝ v x ∈ q8h v u r := ⟨x, ⟨hx, he⟩, rfl⟩
    exact ⟨(le_div_iff₀ he).mp (csInf_le hbelow hm), (div_le_iff₀ he).mp (le_csSup habove hm)⟩
theorem qZV (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r R m M : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hb : ∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    qcX v u r ≤ qcX v u R := by
  have hne := qBP v hv u hr
  have hs := qrM v u hb
  have hbelow : BddBelow (q8h v u R) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (q8h v u R) := ⟨M, fun t ht => (hs t ht).2⟩
  have hsub := qZU v u hrR
  have hsup : qbE v u r ≤ qbE v u R :=
    csSup_le hne (fun t ht => le_csSup habove (hsub ht))
  have hinf : qbD v u R ≤ qbD v u r :=
    le_csInf hne (fun t ht => csInf_le hbelow (hsub ht))
  exact sub_le_sub hsup hinf
end KAD
end
end
section
open Filter
open scoped Topology
noncomputable section
namespace KAD
theorem qZW {ρ θ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ max ρ θ < ρ ^ α := by
  have hc : ContinuousAt (fun α : ℝ ↦ ρ ^ α) 0 :=
    Real.continuousAt_const_rpow hρ.ne'
  have he : ∀ᶠ α : ℝ in 𝓝 0, max ρ θ < ρ ^ α :=
    hc.eventually (lt_mem_nhds (by simpa only [Real.rpow_zero] using max_lt hρ1 hθ1))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  let α := min (r / 2) (1 / 2)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  refine ⟨α, hα, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hα]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
theorem qZX {ρ θ q B C : ℝ}
    (hρ : 0 ≤ ρ) (hρq : ρ ≤ q) (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hsize : θ * C + B ≤ C * q) (ω : ℕ → ℝ) (hstart : ω 0 ≤ C)
    (hstep : ∀ k, ω (k + 1) ≤ θ * ω k + B * ρ ^ k) :
    ∀ k, ω k ≤ C * q ^ k := by
  intro k
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
      calc
        ω (k + 1) ≤ θ * ω k + B * ρ ^ k := hstep k
        _ ≤ θ * (C * q ^ k) + B * q ^ k := add_le_add
          (mul_le_mul_of_nonneg_left ih hθ)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρq k) hB)
        _ = (θ * C + B) * q ^ k := by ring
        _ ≤ (C * q) * q ^ k := mul_le_mul_of_nonneg_right hsize (pow_nonneg (hρ.trans hρq) k)
        _ = C * q ^ (k + 1) := by rw [pow_succ]; ring
theorem qZY {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ k : ℕ, ρ ^ (k + 1) < r ∧ r ≤ ρ ^ k := by
  have ht : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1
  have hex : ∃ k : ℕ, ρ ^ k < r := (ht.eventually (gt_mem_nhds hr)).exists
  have hn : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨k, ?_, ?_⟩
  · simpa only [hk, Nat.succ_eq_add_one] using Nat.find_spec hex
  · exact le_of_not_gt (Nat.find_min hex (by omega))
end KAD
end
end
section
noncomputable section
namespace KAD
theorem qBQ {ρ θ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∃ C > 0, ∀ ω : ℝ → ℝ, ω 1 ≤ A →
        (∀ r s, 0 < r → r ≤ s → s ≤ 1 → ω r ≤ ω s) →
        (∀ r, 0 < r → r ≤ 1 → ω (ρ * r) ≤ θ * ω r + B * r) →
        ∀ r, 0 < r → r ≤ 1 → ω r ≤ C * r ^ α := by
  obtain ⟨α, hα, hα1, hgap⟩ := qZW hρ hρ1 hθ1
  let q := ρ ^ α
  have hq : 0 < q := Real.rpow_pos_of_pos hρ _
  have hρq : ρ ≤ q := (le_max_left _ _).trans hgap.le
  have hθq : θ < q := (le_max_right _ _).trans_lt hgap
  refine ⟨α, hα, hα1, ?_⟩
  intro A B hA hB
  let D := A + B / (q - θ) + 1
  have hdiv : 0 ≤ B / (q - θ) := div_nonneg hB (sub_nonneg.mpr hθq.le)
  have hD : 0 < D := by dsimp [D]; linarith
  have hAD : A ≤ D := by dsimp [D]; linarith
  have hBD : B ≤ D * (q - θ) := (div_le_iff₀ (sub_pos.mpr hθq)).mp (by
    dsimp [D]
    linarith)
  have hsize : θ * D + B ≤ D * q := by nlinarith
  refine ⟨D / q, div_pos hD hq, ?_⟩
  intro ω hstart hmono hstep
  have hseq : ∀ k : ℕ, ω (ρ ^ k) ≤ D * q ^ k := by
    apply qZX hρ.le hρq hθ hB hsize
      (fun k ↦ ω (ρ ^ k))
    · simpa using hstart.trans hAD
    · intro k
      have hs := hstep (ρ ^ k) (pow_pos hρ k) (pow_le_one₀ hρ.le hρ1.le)
      simpa only [pow_succ, mul_comm (ρ ^ k) ρ] using hs
  have hpowers (k : ℕ) : (ρ ^ k) ^ α = q ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Real.mul_rpow (pow_nonneg hρ.le k) hρ.le, ih, pow_succ]
  intro r hr hr1
  obtain ⟨k, hklo, hkhi⟩ := qZY hρ hρ1 hr hr1
  have hpow : q ^ k * q ≤ r ^ α := by
    have h := Real.rpow_le_rpow (pow_nonneg hρ.le (k + 1)) hklo.le hα.le
    rwa [hpowers, pow_succ] at h
  calc
    ω r ≤ ω (ρ ^ k) := hmono r (ρ ^ k) hr hkhi (pow_le_one₀ hρ.le hρ1.le)
    _ ≤ D * q ^ k := hseq k
    _ ≤ D * (r ^ α / q) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mpr hpow) hD.le
    _ = (D / q) * r ^ α := by ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
theorem qZZ
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ qf v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ qf v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ q2C v, |qp A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → qcX v u r ≤ C * r ^ α := by
  obtain ⟨ρ, θ, D, hρ, hρ1, ht, ht1, hD, hstep⟩ := qZT (ι := ι) hlam hL
  obtain ⟨α, hα, hα1, hholder⟩ := qBQ hρ hρ1
    (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ < 1)
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder (M - m) (D * K) (sub_nonneg.mpr hmM) (mul_nonneg hD.le hK)
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu
  have hb (r : ℝ) (hr1 : r ≤ 1) : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x :=
    fun x hx htx => hbound x ⟨hx.trans hr1, htx⟩
  apply hCbound (qcX v u)
  · have hh := qrN v hv u (by norm_num : (0 : ℝ) < 1) (hb 1 le_rfl)
    dsimp [qcX]
    linarith [hh.1, hh.2.2]
  · intro r s hr hrs hs1
    exact qZV v hv u hr hrs (hb s hs1)
  · intro r hr hr1
    have hext := qrN v hv u hr (hb r hr1)
    obtain ⟨m', M', _, _, _, hwidth, hnew⟩ := hstep v hv r K
      (qbD v u r) (qbE v u r) hr hK hext.2.1 A u hu
      (qrO v u (hb r hr1))
      (fun x hx ht => hlo x ⟨hx.trans hr1, ht⟩)
      (fun x hx ht => hhi x ⟨hx.trans hr1, ht⟩)
      (fun x hx ht => hLu x ⟨hx.trans_le hr1, ht⟩)
    have hext' := qrN v hv u (mul_pos hρ hr) hnew
    dsimp [qcX] at *
    nlinarith [hext'.1, hext'.2.2]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
theorem qq3844
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : ‖v‖ = 1) (u : E → ℝ) (hu : DifferentiableAt ℝ u 0)
    {r m M : ℝ} (hr : 0 < r)
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    qbD v u r ≤ fderiv ℝ u 0 v ∧ fderiv ℝ u 0 v ≤ qbE v u r := by
  have hb0 := hb 0 (by simpa using hr.le) (by simp)
  simp only [inner_zero_right, mul_zero] at hb0
  have hu0 : u 0 = 0 := le_antisymm hb0.2 hb0.1
  have hd : HasDerivAt (fun t : ℝ => u (t • v)) (fderiv ℝ u 0 v) 0 := by
    have hf : HasFDerivAt u (fderiv ℝ u 0) (id (0 : ℝ) • v) := by simpa using hu.hasFDerivAt
    simpa using! hf.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hlim : Tendsto (fun t : ℝ => u (t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u 0 v)) := by
    simpa [hu0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      u (t • v) / t ∈ Icc (qbD v u r) (qbE v u r) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht htr
    have ht0 : 0 < t := ht
    have hn : ‖t • v‖ ≤ r := by simp [norm_smul, hv, abs_of_pos ht0]; exact htr.le
    have hh : inner ℝ v (t • v) = t := by simp [real_inner_smul_right, hv]
    have hpoint := qrO v u hb (t • v) hn (by rw [hh]; exact ht0.le)
    rw [hh] at hpoint
    exact ⟨(le_div_iff₀ ht0).mpr hpoint.1, (div_le_iff₀ ht0).mpr hpoint.2⟩
  exact isClosed_Icc.mem_of_tendsto hlim hev
theorem qq3845
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ qf v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ qf v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ q2C v, |qp A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u 0 v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := qZZ (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu r hr hr1 x hx ht
  have hb : ∀ y, ‖y‖ ≤ r → 0 ≤ inner ℝ v y →
      m * inner ℝ v y ≤ u y ∧ u y ≤ M * inner ℝ v y :=
    fun y hy hty => hbound y ⟨hy.trans hr1, hty⟩
  have hpoint := qrO v u hb x hx ht
  have hderiv := qq3844 v hv u
    (hu.differentiable (by norm_num) 0) hr hb
  have hlow := mul_le_mul_of_nonneg_right hderiv.1 ht
  have hhigh := mul_le_mul_of_nonneg_right hderiv.2 ht
  have herror : |u x - (fderiv ℝ u 0 v) * inner ℝ v x| ≤
      qcX v u r * inner ℝ v x := by
    rw [abs_le]
    dsimp [qcX]
    constructor <;> nlinarith [hpoint.1, hpoint.2]
  exact herror.trans (mul_le_mul_of_nonneg_right (hCbound v hv A u hu hbound hlo hhi hLu r hr hr1) ht)
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq3846 (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    qp (fun y => A (z + R • y)) (fun y => R⁻¹ * u (z + R • y)) x =
      R * qp A u (z + R • x) := by
  have hh : ContDiff ℝ 2 (fun y : E => u (z + R • y)) :=
    hu.comp (contDiff_const.add (contDiff_id.const_smul R))
  have hs := qiq (fun y => A (z + R • y)) hh R⁻¹ x
  simp only [smul_eq_mul] at hs
  rw [hs]
  have he := qm0 A hu z R x
  change qp (fun y => A (z + R • y)) (fun y => u (z + R • y)) x = _ at he
  rw [he]
  change R⁻¹ * (R ^ 2 * qp A u (z + R • x)) = _
  field_simp
omit [FiniteDimensional ℝ E] in
theorem qq3847 {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z : E) {R : ℝ} (hR : R ≠ 0) (x w : E) :
    fderiv ℝ (fun y => R⁻¹ * u (z + R • y)) x w = fderiv ℝ u (z + R • x) w := by
  have hd := (((hu.differentiable (by norm_num) (z + R • x)).hasFDerivAt.comp x
    (qrC z R x)).const_smul R⁻¹).fderiv
  change fderiv ℝ (fun y => R⁻¹ * u (z + R • y)) x = _ at hd
  rw [hd]
  simp [smul_smul, hR]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
theorem qBR
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ qf v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ qf v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ q2C v, |qp A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u z v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := qq3845 (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu z hz hzv
  let w := fun y => (1 / 2 : ℝ)⁻¹ * u (z + (1 / 2 : ℝ) • y)
  let Az := fun y => A (z + (1 / 2 : ℝ) • y)
  have hw : ContDiff ℝ 2 w :=
    contDiff_const.mul (hu.comp (contDiff_const.add (contDiff_id.const_smul _)))
  have hh (y : EuclideanSpace ℝ ι) : inner ℝ v (z + (1 / 2 : ℝ) • y) = inner ℝ v y / 2 := by
    rw [inner_add_right, hzv, real_inner_smul_right]; ring
  have hn (y : EuclideanSpace ℝ ι) (hy : ‖y‖ ≤ 1) : ‖z + (1 / 2 : ℝ) • y‖ < 1 := by
    have hb := norm_add_le z ((1 / 2 : ℝ) • y)
    rw [norm_smul] at hb
    norm_num at hb
    linarith
  have hclosed (y : EuclideanSpace ℝ ι) (hy : y ∈ qf v) :
      z + (1 / 2 : ℝ) • y ∈ qf v :=
    ⟨(hn y hy.1).le, by rw [hh]; exact div_nonneg hy.2 (by norm_num)⟩
  have hopen (y : EuclideanSpace ℝ ι) (hy : y ∈ q2C v) :
      z + (1 / 2 : ℝ) • y ∈ q2C v :=
    ⟨hn y hy.1.le, by rw [hh]; exact div_pos hy.2 (by norm_num)⟩
  have hwb (y : EuclideanSpace ℝ ι) (hy : y ∈ qf v) :
      m * inner ℝ v y ≤ w y ∧ w y ≤ M * inner ℝ v y := by
    have hb := hbound _ (hclosed y hy)
    rw [hh] at hb
    dsimp [w]
    norm_num
    constructor <;> nlinarith [hb.1, hb.2]
  have hwL (y : EuclideanSpace ℝ ι) (hy : y ∈ q2C v) :
      |qp Az w y| ≤ 2 * K * lam * Fintype.card ι := by
    have ht := qq3846 A hu z (by norm_num : (1 / 2 : ℝ) ≠ 0) y
    change qp Az w y = _ at ht
    rw [ht, abs_mul]
    norm_num
    have hb := hLu _ (hopen y hy)
    nlinarith [abs_nonneg (qp A u (z + (1 / 2 : ℝ) • y))]
  have hD : fderiv ℝ w 0 v = fderiv ℝ u z v := by
    simpa only [smul_zero, add_zero] using
      qq3847 hu z (by norm_num : (1 / 2 : ℝ) ≠ 0) 0 v
  have hresult := hCbound v hv Az w hw hwb
    (fun y hy => hlo _ (hclosed y hy)) (fun y hy => hhi _ (hclosed y hy)) hwL
  intro r hr hr1 x hx htx
  let y := (2 : ℝ) • (x - z)
  have hyn : ‖y‖ ≤ r := by dsimp [y]; rw [norm_smul]; norm_num; linarith
  have hyh : inner ℝ v y = 2 * inner ℝ v x := by
    dsimp [y]; rw [real_inner_smul_right, inner_sub_right, hzv]; ring
  have hypos : 0 ≤ inner ℝ v y := by rw [hyh]; positivity
  have hypoint : z + (1 / 2 : ℝ) • y = x := by dsimp [y]; module
  have hb := hresult r hr hr1 y hyn hypos
  rw [hD, hyh] at hb
  dsimp [w] at hb
  rw [hypoint] at hb
  norm_num at hb
  have he : 2 * u x - (fderiv ℝ u z) v * (2 * inner ℝ v x) =
      2 * (u x - (fderiv ℝ u z) v * inner ℝ v x) := by ring
  rw [he, abs_mul] at hb
  norm_num at hb
  nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
theorem qq3848
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ qf v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ qf v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ q2C v, |qp A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := qBR (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨2 * C * (4 : ℝ) ^ α, by positivity, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu z z' hz hz' hvz hvz'
  by_cases he : z = z'
  · subst z'
    simp [Real.zero_rpow hα.ne']
  let d := ‖z - z'‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hdsmall : d ≤ 1 / 4 := (norm_sub_le z z').trans (by linarith)
  let x := z + d • v
  have hheight : inner ℝ v x = d := by simp [x, inner_add_right, hvz, real_inner_smul_right, hv]
  have hnorm : ‖x - z‖ ≤ (4 * d) / 2 := by
    have heq : x - z = d • v := by dsimp [x]; abel
    rw [heq, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hd]
    linarith
  have hnorm' : ‖x - z'‖ ≤ (4 * d) / 2 := by
    have heq : x - z' = (z - z') + d • v := by dsimp [x]; abel
    rw [heq]
    have hn := norm_add_le (z - z') (d • v)
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hd] at hn
    dsimp [d] at *
    linarith
  have hfirst := hCbound v hv A u hu hbound hlo hhi hLu z (by linarith) hvz
    (4 * d) (by positivity) (by linarith) x hnorm (by rw [hheight]; exact hd.le)
  have hsecond := hCbound v hv A u hu hbound hlo hhi hLu z' (by linarith) hvz'
    (4 * d) (by positivity) (by linarith) x hnorm' (by rw [hheight]; exact hd.le)
  rw [hheight] at hfirst hsecond
  have htriangle := abs_sub_le (u x - fderiv ℝ u z' v * d) 0 (u x - fderiv ℝ u z v * d)
  have hid : (u x - fderiv ℝ u z' v * d) - (u x - fderiv ℝ u z v * d) =
      (fderiv ℝ u z v - fderiv ℝ u z' v) * d := by ring
  rw [hid, abs_mul, abs_of_pos hd] at htriangle
  simp only [sub_zero, zero_sub, abs_neg] at htriangle
  have hdiv : |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ 2 * C * (4 * d) ^ α := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith
  calc
    |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ 2 * C * (4 * d) ^ α := hdiv
    _ = (2 * C * (4 : ℝ) ^ α) * ‖z - z'‖ ^ α := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hd.le]
      dsimp [d]
      ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qfR {K : Set E} (hK : IsCompact K)
    {f : E → F} {k : ℕ} (hf : ∀ x ∈ K, ContDiffAt ℝ k f x) :
    ∃ g : E → F, ContDiff ℝ k g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  let U : Set E := {x | ContDiffAt ℝ k f x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ k f x from hx).eventually (by simp)
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ :=
    KAA.qax hK hU hf (k := (k : ℕ∞))
  refine ⟨fun x => χ x • f x, KAA.qea hU hχ hχzero
    (fun x hx => (show ContDiffAt ℝ k f x from hx).contDiffWithinAt), ?_⟩
  intro x hx
  filter_upwards [hχone x hx] with y hy
  simp only [hy, one_smul]
theorem qcY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E → E →L[ℝ] E) {f g : E → ℝ} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) : qp A f x = qp A g x := by
  have hgrad : gradient f =ᶠ[𝓝 x] gradient g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    exact congrArg ((toDual ℝ E).symm) (hy.fderiv_eq (𝕜 := ℝ))
  simp only [qp, hgrad.fderiv_eq (𝕜 := ℝ)]
theorem qq3849
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ),
      (∀ x ∈ qf v, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ qf v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ qf v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ q2C v, |qp A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hbound⟩ := qq3848 (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hm hK
  obtain ⟨C, hC, hbound⟩ := hbound m M K hm hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hb hlo hhi hLu z z' hz hz' hvz hvz'
  have hc : IsCompact (qf v) := by
    have he : qf v = Metric.closedBall 0 1 ∩ {x | 0 ≤ inner ℝ v x} := by
      ext x
      simp [qf, Metric.mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨g, hg, hgu⟩ := qfR hc hu
  have hzmem : z ∈ qf v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ qf v := ⟨by linarith, by simp [hvz']⟩
  rw [← (hgu z hzmem).fderiv_eq (𝕜 := ℝ), ← (hgu z' hzmem').fderiv_eq (𝕜 := ℝ)]
  apply hbound v hv A g hg _ hlo hhi _ z z' hz hz' hvz hvz'
  · intro x hx
    rw [(hgu x hx).eq_of_nhds]
    exact hb x hx
  · intro x hx
    rw [qcY A (hgu x ⟨hx.1.le, hx.2.le⟩)]
    exact hLu x hx
end KAD
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAH
abbrev q5U (X : Type*) := {p : X × X // p.1 ≠ p.2}
variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
def qs7 (α : ℝ) : Submodule ℝ ((X →ᵇ F) × (q5U X →ᵇ F)) where
  carrier := {p | ∀ q : q5U X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  zero_mem' := by simp
  add_mem' := by
    intro p r hp hr q
    change (dist q.val.1 q.val.2) ^ α • (p.2 q + r.2 q) =
      (p.1 q.val.1 + r.1 q.val.1) - (p.1 q.val.2 + r.1 q.val.2)
    rw [smul_add, hp q, hr q]
    abel
  smul_mem' := by
    intro c p hp q
    change (dist q.val.1 q.val.2) ^ α • (c • p.2 q) =
      c • p.1 q.val.1 - c • p.1 q.val.2
    rw [smul_comm, hp q, smul_sub]
abbrev q1 (α : ℝ) : Type _ := ↥(qs7 X F α)
variable {X F}
def qeu (x : X) : (X →ᵇ F) →L[ℝ] F :=
  BoundedContinuousFunction.evalCLM ℝ x
theorem qq3965 (α : ℝ) :
    IsClosed (qs7 X F α : Set ((X →ᵇ F) × (q5U X →ᵇ F))) := by
  change IsClosed {p : (X →ᵇ F) × (q5U X →ᵇ F) | ∀ q : q5U X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro q
  exact isClosed_eq
    (((qeu q).continuous.comp continuous_snd).const_smul _)
    (((qeu q.val.1).continuous.comp continuous_fst).sub
      ((qeu q.val.2).continuous.comp continuous_fst))
instance {α : ℝ} [CompleteSpace F] : CompleteSpace (q1 X F α) :=
  (qq3965 (X := X) (F := F) α).isComplete.completeSpace_coe
namespace q1
variable {α : ℝ}
def value (f : q1 X F α) : X →ᵇ F := f.val.1
theorem qiD (f : q1 X F α) : ‖q1.value f‖ ≤ ‖f‖ :=
  le_max_left _ _
theorem norm_sub_le (f : q1 X F α) (x y : X) :
    ‖q1.value f x - q1.value f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  let q : q5U X := ⟨(x, y), hxy⟩
  have hq : (dist x y) ^ α • f.val.2 q = f.val.1 x - f.val.1 y := f.property q
  have hweight : 0 ≤ (dist x y) ^ α := Real.rpow_nonneg dist_nonneg _
  change ‖f.val.1 x - f.val.1 y‖ ≤ _
  rw [← hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  have hbound : ‖f.val.2 q‖ ≤ ‖f‖ :=
    (f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left hbound hweight).trans_eq (mul_comm _ _)
end q1
end KAH
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAH
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
def q1i (α : ℝ) (f : X → F) (q : q5U X) : F :=
  ((dist q.val.1 q.val.2) ^ α)⁻¹ • (f q.val.1 - f q.val.2)
theorem q6O {α : ℝ} (hα : 0 ≤ α) {f : X → F}
    (hf : Continuous f) : Continuous (q1i α f) := by
  have hd : Continuous (fun q : q5U X ↦ dist q.val.1 q.val.2) :=
    continuous_subtype_val.fst.dist continuous_subtype_val.snd
  have hw : Continuous (fun q : q5U X ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹) :=
    ((Real.continuous_rpow_const hα).comp hd).inv₀
      (fun q ↦ (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne')
  exact hw.smul ((hf.comp continuous_subtype_val.fst).sub
    (hf.comp continuous_subtype_val.snd))
theorem q8i {α C : ℝ} {f : X → F}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) (q : q5U X) :
    ‖q1i α f q‖ ≤ C := by
  have hw : 0 < (dist q.val.1 q.val.2) ^ α :=
    Real.rpow_pos_of_pos (dist_pos.mpr q.property) α
  unfold q1i
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  calc
    _ ≤ ((dist q.val.1 q.val.2) ^ α)⁻¹ * (C * (dist q.val.1 q.val.2) ^ α) :=
      mul_le_mul_of_nonneg_left (hf _ _) (inv_nonneg.mpr hw.le)
    _ = C := by field_simp
namespace q1
def ofBounded {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : q1 X F α := by
  let q : q5U X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (q1i α f) (q6O hα f.continuous) C
    (q8i hf)
  refine ⟨(f, q), ?_⟩
  intro p
  change (dist p.val.1 p.val.2) ^ α •
      (((dist p.val.1 p.val.2) ^ α)⁻¹ • (f p.val.1 - f p.val.2)) = _
  rw [smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos (dist_pos.mpr p.property) α).ne', one_smul]
theorem q5g {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) :
    ‖q1.ofBounded hα f hf‖ ≤ max ‖f‖ C := by
  change max ‖f‖ ‖BoundedContinuousFunction.ofNormedAddCommGroup
    (q1i α f) (q6O hα f.continuous) C
    (q8i hf)‖ ≤ max ‖f‖ C
  apply max_le_max le_rfl
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC
    (q8i hf)
theorem q2D {α : ℝ} : Function.Injective (q1.value (X := X) (F := F) (α := α)) := by
  intro f g hfg
  apply Subtype.ext
  apply Prod.ext
  · exact hfg
  · apply BoundedContinuousFunction.ext
    intro q
    have heval (x) : f.val.1 x = g.val.1 x := congrArg (fun h : X →ᵇ F ↦ h x) hfg
    have h : (dist q.val.1 q.val.2) ^ α • f.val.2 q =
        (dist q.val.1 q.val.2) ^ α • g.val.2 q := by
      rw [f.property q, g.property q, heval, heval]
    have hw : (dist q.val.1 q.val.2) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne'
    have hi := congrArg (fun z : F ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using hi
end q1
end KAH
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace KAH.q1
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
@[simp] theorem qq5952 : q1.value (0 : q1 X F α) = 0 := rfl
@[simp] theorem qfV (f g : q1 X F α) : q1.value (f + g) = q1.value f + q1.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : q1 X F α) : q1.value (c • f) = c • q1.value f := rfl
def qq3966 : q1 X F α →ₗ[ℝ] (X →ᵇ F) where
  toFun := q1.value
  map_add' := q1.qfV
  map_smul' := q1.value_smul
def q4H : q1 X F α →L[ℝ] (X →ᵇ F) :=
  (q1.qq3966 (X := X) (F := F) (α := α)).mkContinuous 1 (by
    intro f
    change ‖q1.value f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using q1.qiD f)
@[simp] theorem qq5953 (f : q1 X F α) : q1.q4H f = q1.value f := rfl
end KAH.q1
end
end
section
noncomputable section
namespace KAB
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator Topology
theorem qq3971 {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) : HasDerivAt M N t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℂ))))
  convert! hd using 1
  · funext s
    ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  · ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
theorem qq3972 {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M t)⁻¹ * N * (M t)⁻¹)) t := by
  have hu : IsUnit (M t) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hu
  have hui : (↑(u⁻¹) : Matrix I I ℂ) = (M t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu] at hd
  have hh := hd.comp_hasDerivAt t hM
  change HasDerivAt (fun s ↦ Ring.inverse (M s))
    (-((↑(u⁻¹) : Matrix I I ℂ) * N * (↑(u⁻¹) : Matrix I I ℂ))) t at hh
  rw [hui] at hh
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hh
def qq3973 (I : Type*) [Fintype I] : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by simp
  map_smul' r A := by simp
def qq3974 (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →L[ℝ] ℝ := (qq3973 I).toContinuousLinearMap
theorem qq3975 {I : Type*} [Fintype I] [DecidableEq I]
    (M D : ℝ → Matrix I I ℂ) (N E : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) (hD : HasDerivAt D E t) :
    HasDerivAt (fun s ↦ ((M s)⁻¹ * D s).trace.re / 2)
      (((M t)⁻¹ * E).trace.re / 2 -
        ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2) t := by
  have hd := (qq3972 M N t hdet hM).mul hD
  have ht := (qq3974 I).hasFDerivAt.comp_hasDerivAt t hd
  have hh := ht.div_const 2
  convert! hh using 1
  change ((M t)⁻¹ * E).trace.re / 2 -
    ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2 =
    (-((M t)⁻¹ * N * (M t)⁻¹) * D t + (M t)⁻¹ * E).trace.re / 2
  simp only [Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re]
  ring
theorem qCf {I : Type*} [Fintype I] [DecidableEq I]
    (A D : Matrix I I ℂ) (hA : A.PosDef) (hD : D.IsHermitian) :
    0 ≤ (A⁻¹ * D * A⁻¹ * D).trace.re := by
  have hp : (D * A⁻¹ * D).PosSemidef := by
    have hDe : Dᴴ = D := hD
    simpa only [hDe] using hA.inv.posSemidef.mul_mul_conjTranspose_same D
  simpa only [Matrix.mul_assoc] using qp7 hA.inv.posSemidef hp
def qq3976 (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := q2k q a b
  map_add' p q := by rw [qh3]; rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) (qwy s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h
def qq3977 (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (qq3976 a b).toContinuousLinearMap
theorem qCg {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ q8 (A s)) (q8 D) t := by
  apply qq3971
  rintro ⟨i, a⟩ ⟨j, b⟩
  exact (qq3977 a b).hasFDerivAt.comp_hasDerivAt t (h i j)
theorem qCh {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hA : (q8 (A t)).PosDef) (hD : D.IsHermitian)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ Real.log (qa n (A s)))
      (((q8 (A t))⁻¹ * q8 D).trace.re / 2) t := by
  have hm := q58 (A t) hA
  convert! (qbj n A D t h).log hm.ne' using 1
  rw [qha (A t) D hA hD]
  field_simp
theorem qq3978 {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (q8 (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t) :
    HasDerivAt (fun s ↦ ((q8 (A s))⁻¹ * q8 (D s)).trace.re / 2)
      (((q8 (A t))⁻¹ * q8 E).trace.re / 2 -
        ((q8 (A t))⁻¹ * q8 (D t) *
          (q8 (A t))⁻¹ * q8 (D t)).trace.re / 2) t := by
  exact qq3975 (fun s ↦ q8 (A s))
    (fun s ↦ q8 (D s)) (q8 (D t)) (q8 E) t hpos.det_pos.ne'
    (qCg A (D t) t hA)
    (qCg D E t hD)
theorem qCi {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (q8 (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (q8 (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    HasDerivAt (deriv (fun s ↦ Real.log (qa n (A s))))
      (((q8 (A t))⁻¹ * q8 E).trace.re / 2 -
        ((q8 (A t))⁻¹ * q8 (D t) *
          (q8 (A t))⁻¹ * q8 (D t)).trace.re / 2) t := by
  apply (qq3978 A D E t hpos hA hD).congr_of_eventuallyEq
  filter_upwards [hlocal] with s hs
  exact (qCh A (D s) s hs.1 hs.2.1 hs.2.2).deriv
theorem qq3979 {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (q8 (A t)).PosDef) (hHerm : (D t).IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (q8 (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    deriv (deriv (fun s ↦ Real.log (qa n (A s)))) t ≤
      ((q8 (A t))⁻¹ * q8 E).trace.re / 2 := by
  rw [(qCi A D E t hpos hA hD hlocal).deriv]
  exact sub_le_self _ (div_nonneg
    (qCf _ _ hpos (qdR hHerm))
    (by norm_num))
theorem qq3980 {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (q8 (A t)).PosDef) (hHerm : (D t).IsHermitian) (hE : E.IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (q8 (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    qa n (A t) * deriv (deriv (fun s ↦ Real.log (qa n (A s)))) t ≤
      qr n (A t) E := by
  rw [qha (A t) E hpos hE]
  exact mul_le_mul_of_nonneg_left
    (qq3979 A D E t hpos hHerm hA hD hlocal)
    (q58 (A t) hpos).le
theorem qq3981 {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) (hD : D.IsHermitian)
    (hpos : (q8 (A + t • D)).PosDef)
    (hlocal : ∀ᶠ s in 𝓝 t, (q8 (A + s • D)).PosDef) :
    HasDerivAt (deriv (fun s ↦ Real.log (qa n (A + s • D))))
      (-((q8 (A + t • D))⁻¹ * q8 D *
          (q8 (A + t • D))⁻¹ * q8 D).trace.re / 2) t := by
  have hentry (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    convert! (hasDerivAt_const s (A i j)).add ((hasDerivAt_id s).smul_const (D i j)) using 1
    simp
  have hevent : ∀ᶠ s in 𝓝 t, (q8 (A + s • D)).PosDef ∧ D.IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    filter_upwards [hlocal] with s hs
    exact ⟨hs, hD, hentry s⟩
  simpa only [qdV, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
    zero_div, zero_sub, neg_div] using
    qCi (fun s ↦ A + s • D) (fun _ ↦ D) 0 t
      hpos (hentry t) (fun i j ↦ hasDerivAt_const t (D i j)) hevent
theorem qq3982 {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (a b : ℝ)
    (hD : D.IsHermitian)
    (hpos : ∀ t ∈ Set.Icc a b, (q8 (A + t • D)).PosDef) :
    ConcaveOn ℝ (Set.Icc a b) (fun t ↦ Real.log (qa n (A + t • D))) := by
  have hfirst (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun s ↦ Real.log (qa n (A + s • D)))
        (((q8 (A + t • D))⁻¹ * q8 D).trace.re / 2) t := by
    apply qCh (fun s ↦ A + s • D) D t (hpos t ht) hD
    intro i j
    convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
    simp
  have hsecond (t : ℝ) (ht : t ∈ interior (Set.Icc a b)) :
      HasDerivAt (deriv (fun s ↦ Real.log (qa n (A + s • D))))
        (-((q8 (A + t • D))⁻¹ * q8 D *
          (q8 (A + t • D))⁻¹ * q8 D).trace.re / 2) t := by
    apply qq3981 A D t hD (hpos t (interior_subset ht))
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact hpos s (interior_subset hs)
  apply concaveOn_of_deriv2_nonpos (convex_Icc a b)
    (fun t ht ↦ (hfirst t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hfirst t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hsecond t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  change deriv (deriv (fun s ↦ Real.log (qa n (A + s • D)))) t ≤ 0
  rw [(hsecond t ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (qCf _ _
      (hpos t (interior_subset ht)) (qdR hD))) (by norm_num)
theorem qq3983 (n : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) (Quaternion ℝ) | (q8 A).PosDef} := by
  intro A hA B hB a b ha hb hab
  change (q8 A).PosDef at hA
  change (q8 B).PosDef at hB
  change (q8 (a • A + b • B)).PosDef
  rw [q5Y, q49, q49]
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hB
  · exact (hA.smul (lt_of_le_of_ne ha (Ne.symm ha0))).add_posSemidef (hB.posSemidef.smul hb)
end KAB
end
end
section
open Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qCj {n : ℕ}
    {ψ F : q0 n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (q0 n 4)} (hΩ : IsOpen Ω)
    (hA : ∀ x ∈ Ω, (KAB.q8 (q4 KAF.q3 ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, KAB.qa n (q4 KAF.q3 ψ x) = F x)
    (v : q0 n 4) {x : q0 n 4} (hx : x ∈ Ω) :
    F x * deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      qM (q4 KAF.q3 ψ)
        (qe (qe ψ v) v) x := by
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hv3 : ContDiff ℝ 3 (qe ψ v) :=
    q29 hψ (by norm_num) v
  have hv2 : ContDiff ℝ 2 (qe ψ v) := hv3.of_le (by norm_num)
  have hvv2 : ContDiff ℝ 2 (qe (qe ψ v) v) :=
    q29 hv3 (by norm_num) v
  have hc : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Ω := ht.eventually (hΩ.mem_nhds hx)
  have hpos : (KAB.q8 (q4 KAF.q3 ψ (x + (0 : ℝ) • v))).PosDef := by
    simpa only [zero_smul, add_zero] using hA x hx
  have hD (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ q4 KAF.q3 (qe ψ v)
        (x + t • v) i j)
        (q4 KAF.q3 (qe (qe ψ v) v) x i j) 0 := by
    simpa only [zero_smul, add_zero] using qkV KAF.q3 hv3 x v 0 i j
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0,
      (KAB.q8 (q4 KAF.q3 ψ (x + t • v))).PosDef ∧
      (q4 KAF.q3 (qe ψ v) (x + t • v)).IsHermitian ∧
      ∀ i j, HasDerivAt (fun s : ℝ ↦ q4 KAF.q3 ψ (x + s • v) i j)
        (q4 KAF.q3 (qe ψ v) (x + t • v) i j) t := by
    filter_upwards [hnear] with t ht
    exact ⟨hA _ ht, q4r KAF.q3 hv2.contDiffAt,
      qkV KAF.q3 hψ3 x v t⟩
  have hb := KAB.qq3980
    (fun t : ℝ ↦ q4 KAF.q3 ψ (x + t • v))
    (fun t : ℝ ↦ q4 KAF.q3 (qe ψ v) (x + t • v))
    (q4 KAF.q3 (qe (qe ψ v) v) x) 0
    hpos (q4r KAF.q3 hv2.contDiffAt)
    (q4r KAF.q3 hvv2.contDiffAt)
    (qkV KAF.q3 hψ3 x v 0) hD hlocal
  have hlog : (fun t : ℝ ↦ Real.log (KAB.qa n (q4 KAF.q3 ψ (x + t • v))))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ Real.log (F (x + t • v))) := by
    filter_upwards [hnear] with t ht
    rw [heq _ ht]
  rw [hlog.deriv.deriv_eq] at hb
  simpa only [zero_smul, add_zero, heq x hx, qM] using hb
end KAE
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq3984 {n : ℕ}
    {ψ : q0 n 4 → ℝ} {x : q0 n 4}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : (KAB.q8 (q4 KAF.q3 ψ x)).PosSemidef) :
    0 ≤ (qT ψ x).trace := by
  have hc := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  rw [KAB.q9a] at hc
  have ht := congrArg (fun q : Quaternion ℝ ↦ q.re)
    (qp9 KAF.q3 KAF.qML hψ)
  simp [Matrix.trace] at ht
  have hre (t : Finset (Fin n)) :
      (∑ i ∈ t, q4 KAF.q3 ψ x i i).re =
        ∑ i ∈ t, (q4 KAF.q3 ψ x i i).re := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [hi, ih]
  rw [hre] at ht
  rw [qwD]
  linarith
theorem qaI {m s : ℕ} (i : Fin m × Fin s) :
    ‖qd i‖ = 1 := by
  simp [qd]
theorem qq3985 {m s : ℕ} {ψ : q0 m s → ℝ}
    {x : q0 m s} (hψ : ContDiffAt ℝ 2 ψ x) {C : ℝ} (hC : 0 ≤ C)
    (htrace : 0 ≤ (qT ψ x).trace)
    (hupper : ∀ v : q0 m s,
      (fderiv ℝ (fderiv ℝ ψ) x v) v ≤ C * ‖v‖ ^ 2)
    (i j : Fin m × Fin s) :
    |qT ψ x i j| ≤ ((Fintype.card (Fin m × Fin s) : ℝ) + 2) * C := by
  classical
  let H := qT ψ x
  let d : ℝ := Fintype.card (Fin m × Fin s)
  have hdiag (k : Fin m × Fin s) : H k k ≤ C := by
    simpa only [H, qT, qaI, one_pow, mul_one] using hupper (qd k)
  have hlower (k : Fin m × Fin s) : -d * C ≤ H k k := by
    have hs : ∑ a ∈ Finset.univ.erase k, H a a ≤ d * C := by
      calc
        ∑ a ∈ Finset.univ.erase k, H a a ≤ ∑ _a ∈ Finset.univ.erase k, C :=
          Finset.sum_le_sum fun a _ ↦ hdiag a
        _ ≤ ∑ _a : Fin m × Fin s, C :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ) (fun _ _ _ ↦ hC)
        _ = d * C := by simp [d]
    have he : (∑ a ∈ Finset.univ.erase k, H a a) + H k k = H.trace := by
      exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
    change 0 ≤ H.trace at htrace
    linarith
  have hnormp : ‖qd i + qd j‖ ≤ 2 := by
    simpa only [qaI, one_add_one_eq_two] using norm_add_le (qd i) (qd j)
  have hnormm : ‖qd i - qd j‖ ≤ 2 := by
    simpa only [qaI, one_add_one_eq_two] using norm_sub_le (qd i) (qd j)
  have hp := hupper (qd i + qd j)
  have hm := hupper (qd i - qd j)
  have hp' : C * ‖qd i + qd j‖ ^ 2 ≤ 4 * C := by
    have hs : ‖qd i + qd j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (qd i + qd j)]
    nlinarith
  have hm' : C * ‖qd i - qd j‖ ^ 2 ≤ 4 * C := by
    have hs : ‖qd i - qd j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (qd i - qd j)]
    nlinarith
  have hsym : H j i = H i j := by
    exact (hψ.isSymmSndFDerivAt (by norm_num)).eq (qd j) (qd i)
  simp only [map_add, map_sub, add_apply, sub_apply] at hp hm
  change H i i + H j i + (H i j + H j j) ≤ _ at hp
  change H i i - H j i - (H i j - H j j) ≤ _ at hm
  rw [hsym] at hp hm
  have hi := hlower i
  have hj := hlower j
  change |H i j| ≤ (d + 2) * C
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
theorem qs8 {m s : ℕ} (ψ : q0 m s → ℝ)
    (x : q0 m s) {C : ℝ} (hC : 0 ≤ C)
    (hentry : ∀ i j, |qT ψ x i j| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (Fintype.card (Fin m × Fin s) : ℝ) ^ 2 * C := by
  classical
  let d : ℝ := Fintype.card (Fin m × Fin s)
  have hcoord (v : q0 m s) (i : Fin m × Fin s) : |v i| ≤ ‖v‖ := by
    simpa [qd, EuclideanSpace.inner_single_left] using
      abs_real_inner_le_norm (qd i) v
  have hbound (v w : q0 m s) :
      |(fderiv ℝ (fderiv ℝ ψ) x v) w| ≤ (d ^ 2 * C * ‖v‖) * ‖w‖ := by
    rw [← qkF ψ x v w]
    calc
      |∑ i, ∑ j, v i * qT ψ x i j * w j| ≤
          ∑ i, ∑ j, |v i * qT ψ x i j * w j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m × Fin s, ∑ _j : Fin m × Fin s, ‖v‖ * C * ‖w‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hcoord v i) (hentry i j) (abs_nonneg _) (norm_nonneg _))
          (hcoord w j) (abs_nonneg _) (mul_nonneg (norm_nonneg _) hC)
      _ = (d ^ 2 * C * ‖v‖) * ‖w‖ := by simp [d]; ring
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) hC)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact hbound v w
theorem qq3986 {n : ℕ}
    {ψ : q0 n 4 → ℝ} {x : q0 n 4}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : (KAB.q8 (q4 KAF.q3 ψ x)).PosSemidef)
    {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ v : q0 n 4,
      (fderiv ℝ (fderiv ℝ ψ) x v) v ≤ C * ‖v‖ ^ 2) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (Fintype.card (Fin n × Fin 4) : ℝ) ^ 2 *
      (((Fintype.card (Fin n × Fin 4) : ℝ) + 2) * C) := by
  apply qs8 ψ x (by positivity)
  exact qq3985 hψ hC (qq3984 hψ hA) hupper
end KAE
end
end
section
open scoped Matrix RealInnerProductSpace
noncomputable section
namespace KAE
open KAF
theorem qCk {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q31 Aᴴ = (q31 A)ᵀ := by
  ext i j
  change (star (KAF.q3 i.2) * star (A j.1 i.1) * KAF.q3 j.2).re =
    (star (KAF.q3 j.2) * A j.1 i.1 * KAF.q3 i.2).re
  rw [← Quaternion.re_star (star (KAF.q3 j.2) * A j.1 i.1 * KAF.q3 i.2)]
  simp only [star_mul, star_star, mul_assoc]
theorem qq3987 {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q31 (-A) = -q31 A := by
  ext i j
  simp [q31]
theorem qq3988 {n : ℕ} {A : Matrix (Fin n) (Fin n) Q}
    (hA : Aᴴ = -A) : (q31 A)ᵀ = -q31 A := by
  rw [← qCk, hA, qq3987]
theorem qq3989 {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q6E n 4 KAF.q3 * q1t (q31 A) =
      A * q6E n 4 KAF.q3 := by
  have h := congrArg Matrix.conjTranspose (qxP Aᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← qpO,
    qCk, Matrix.transpose_transpose] at h
  exact h
def qiF {ι : Type*} (x : ι → ℝ) : ι → Q := fun i ↦ algebraMap ℝ Q (x i)
theorem qCl {n : ℕ} (x : Fin n × Fin 4 → ℝ) :
    KAF.qZ KAF.q3 x = q6E n 4 KAF.q3 *ᵥ qiF x := by
  funext i
  simp [KAF.qZ, q6E, qiF, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  change x (i, α) • KAF.q3 α = KAF.q3 α * algebraMap ℝ Q (x (i, α))
  rw [Algebra.smul_def]
  exact Algebra.commutes (x (i, α)) (KAF.q3 α)
theorem qq3990 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    qiF (q17 B x) = q1t B *ᵥ qiF x := by
  funext i
  have hi := congrFun (Matrix.ofLp_toEuclideanCLM B x) i
  change algebraMap ℝ Q ((q17 B x) i) = _
  rw [show (q17 B x) i = (B *ᵥ x) i from hi]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, q1t, Matrix.map_apply,
    qiF]
theorem qq3991 {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (x : q0 n 4) :
    KAF.qZ KAF.q3 (q17 (q31 A) x) =
      A *ᵥ KAF.qZ KAF.q3 x := by
  rw [qCl, qq3990,
    Matrix.mulVec_mulVec, qq3989,
    ← Matrix.mulVec_mulVec, ← qCl]
theorem qs9 {n : ℕ} (x y : q0 n 4) :
    (q1o (KAF.qZ KAF.q3 x) (KAF.qZ KAF.q3 y)).re =
      ⟪x, y⟫ := by
  rw [q1o, q8y]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  apply Finset.sum_congr rfl
  intro i _
  rw [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  simp only [KAF.qkA]
  ring
theorem qCm {n : ℕ} (x : q0 n 4) :
    q1o (KAF.qZ KAF.q3 x) (KAF.qZ KAF.q3 x) =
      ‖x‖ ^ 2 • (1 : Q) := by
  let q := q1o (KAF.qZ KAF.q3 x) (KAF.qZ KAF.q3 x)
  have hs : star q = q := qpK _ _
  have hI : q.imI = 0 := by
    have h := congrArg (fun a : Q ↦ a.imI) hs
    change -q.imI = q.imI at h
    linarith
  have hJ : q.imJ = 0 := by
    have h := congrArg (fun a : Q ↦ a.imJ) hs
    change -q.imJ = q.imJ at h
    linarith
  have hK : q.imK = 0 := by
    have h := congrArg (fun a : Q ↦ a.imK) hs
    change -q.imK = q.imK at h
    linarith
  have hR : q.re = ‖x‖ ^ 2 := by
    dsimp only [q]
    rw [qs9, real_inner_self_eq_norm_sq]
  change q = _
  ext <;> simp [hR, hI, hJ, hK]
theorem qq3992 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (x y : EuclideanSpace ℝ ι) :
    ⟪x, q17 B y⟫ = -⟪q17 B x, y⟫ := by
  have hswap : ⟪q17 B x, y⟫ = ⟪y, q17 B x⟫ := real_inner_comm _ _
  rw [hswap]
  simp only [q17, Matrix.inner_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij := congrFun (congrFun hB i) j
  change B j i = -B i j at hij
  rw [hij]
  ring
end KAE
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace KAE
open KAF
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def qd2 (ν v : E) : E := v - ⟪ν, v⟫_ℝ • ν
theorem qsa {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    ⟪ν, qd2 ν v⟫_ℝ = 0 := by
  simp [qd2, inner_sub_right, real_inner_smul_right,
    hν]
theorem qCn {ν v : E} (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖qd2 ν v‖ ≤ 2 := by
  have hi : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  calc
    _ ≤ ‖v‖ + ‖⟪ν, v⟫_ℝ • ν‖ := norm_sub_le _ _
    _ = ‖v‖ + |⟪ν, v⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hν, mul_one]
    _ ≤ 2 := by linarith
theorem qsb (H : E →L[ℝ] E →L[ℝ] ℝ) {ν v w : E}
    (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hH : ∀ x y, H x y = H y x) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ x y, ⟪ν, x⟫_ℝ = 0 → ⟪ν, y⟫_ℝ = 0 → |H x y| ≤ T * ‖x‖ * ‖y‖)
    (hm : ∀ x, ⟪ν, x⟫_ℝ = 0 → |H ν x| ≤ M * ‖x‖) :
    |H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ| ≤ 4 * T + 4 * M := by
  let x := qd2 ν v
  let y := qd2 ν w
  have hx : ‖x‖ ≤ 2 := qCn hν hv
  have hy : ‖y‖ ≤ 2 := qCn hν hw
  have hx0 : ⟪ν, x⟫_ℝ = 0 := qsa hν v
  have hy0 : ⟪ν, y⟫_ℝ = 0 := qsa hν w
  have hav : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  have haw : |⟪ν, w⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν w).trans (by simpa [hν] using hw)
  have hxy : |H x y| ≤ 4 * T := by
    have hprod : ‖x‖ * ‖y‖ ≤ 4 := by
      calc
        _ ≤ 2 * 2 := mul_le_mul hx hy (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    calc
      _ ≤ T * ‖x‖ * ‖y‖ := ht x y hx0 hy0
      _ = T * (‖x‖ * ‖y‖) := mul_assoc _ _ _
      _ ≤ T * 4 := mul_le_mul_of_nonneg_left hprod hT
      _ = 4 * T := mul_comm _ _
  have hmx : |H ν x| ≤ 2 * M := (hm x hx0).trans (by nlinarith)
  have hmy : |H ν y| ≤ 2 * M := (hm y hy0).trans (by nlinarith)
  have hxterm : |⟪ν, w⟫_ℝ * H ν x| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right haw (abs_nonneg _)).trans (by simpa using hmx)
  have hyterm : |⟪ν, v⟫_ℝ * H ν y| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hav (abs_nonneg _)).trans (by simpa using hmy)
  have heq : H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ =
      H x y + ⟪ν, v⟫_ℝ * H ν y + ⟪ν, w⟫_ℝ * H ν x := by
    simp only [x, y, qd2, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    rw [hH v ν]
    ring
  rw [heq]
  calc
    _ ≤ |H x y + ⟪ν, v⟫_ℝ * H ν y| + |⟪ν, w⟫_ℝ * H ν x| := abs_add_le _ _
    _ ≤ (|H x y| + |⟪ν, v⟫_ℝ * H ν y|) + |⟪ν, w⟫_ℝ * H ν x| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * T + 4 * M := by linarith
end Inner
end KAE
end
end
section
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF
local instance qq5954 {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm
def qiG {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := KAF.qW e
  map_add' := KAF.qbk e
  map_smul' c A := KAF.q9b e A c
def qd3 {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q where
  toLinearMap := qiG e
  cont := (qiG e).continuous_of_finiteDimensional
def qiH {n s : ℕ} (e : Fin s → Q) : ℝ := ‖qd3 (n := n) e‖
theorem qsc {n s : ℕ} (e : Fin s → Q) : 0 ≤ qiH (n := n) e :=
  ContinuousLinearMap.opNorm_nonneg _
theorem qCo {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    ‖KAF.qW e H‖ ≤ qiH (n := n) e * ‖H‖ :=
  (qd3 e).le_opNorm H
def qCp {n s : ℕ} (e : Fin s → Q) :
    q0 n s →ₗ[ℝ] (Fin n → Q) where
  toFun := fun x ↦ KAF.qZ e x
  map_add' := by
    intro x y
    funext i
    simp [KAF.qZ, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp [KAF.qZ, PiLp.smul_apply, Finset.smul_sum, smul_smul]
def qiI {n s : ℕ} (e : Fin s → Q) :
    q0 n s →L[ℝ] (Fin n → Q) where
  toLinearMap := qCp e
  cont := (qCp e).continuous_of_finiteDimensional
theorem qq3993 {n s : ℕ} (e : Fin s → Q) (v : q0 n s) :
    ‖KAF.qZ e v‖ ≤ ‖qiI (n := n) e‖ * ‖v‖ :=
  (qiI e).le_opNorm v
end KAE
end
end
section
open Filter Set
open scoped Matrix Topology
noncomputable section
namespace KAE
open KAF KAB
theorem qq3994 {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) : (KAB.q8 A).trace.re = 0 := by
  have hdiag (i : Fin n) : (A i i).re = 0 := by
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) Q ↦ (B i i).re) hA
    simp at h
    linarith
  rw [KAB.q9a]
  simp only [hdiag, Finset.sum_const_zero, mul_zero]
theorem qq3995 {n : ℕ} (H A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) : KAB.qr n H (Aᴴ * H + H * A) = 0 := by
  have hAt : (Aᴴ)ᴴ = -(Aᴴ) := by
    rw [Matrix.conjTranspose_conjTranspose, hA, neg_neg]
  have h := KAB.qp6 n H Aᴴ
  rw [qq3994 Aᴴ hAt] at h
  simpa only [Matrix.conjTranspose_conjTranspose, zero_mul] using h
theorem qq3996 {n : ℕ} {ψ F : q0 n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (e : q0 n 4) (A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) {x : q0 n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ KAB.qa n (q4 KAF.q3 ψ y)) =ᶠ[𝓝 x] F) :
    qM (q4 KAF.q3 ψ)
        (q1s ψ e (q17 (q31 A))) x =
      q1s F e (q17 (q31 A)) x := by
  have hc : KAB.qr n (q4 KAF.q3 ψ x)
      (q4 KAF.q3 ψ x * A + Aᴴ * q4 KAF.q3 ψ x) = 0 := by
    simpa only [add_comm] using qq3995 (q4 KAF.q3 ψ x) A hA
  unfold qM
  rw [qP7 hψ, add_assoc, KAB.qdT, hc, add_zero]
  exact qff hψ
    (e + q17 (q31 A) x) hF heq
end KAE
end
end
section
open Filter Set
open scoped Topology ComplexOrder Matrix
noncomputable section
namespace KAE
open KAF KAB
theorem qq3997 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : E) (A : E →L[ℝ] E) :
    q1s (fun y ↦ f y + g y) e A =
      fun y ↦ q1s f e A y + q1s g e A y := by
  funext x
  have hd : fderiv ℝ (fun y ↦ f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv
  unfold q1s
  rw [hd]
  rfl
theorem qq3998 {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) Q) (hA : (KAB.q8 A).PosDef) (C : ℝ)
    (hplus : (KAB.q8 (D + C • 1)).PosSemidef)
    (hminus : (KAB.q8 ((-1 : ℝ) • D + C • 1)).PosSemidef) :
    |KAB.qr n A D| ≤ C * KAB.qr n A 1 := by
  have hp := KAB.qfb A (D + C • 1) hA hplus
  have hm := KAB.qfb A ((-1 : ℝ) • D + C • 1) hA hminus
  simp only [KAB.qdT, KAB.q99] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem qq3999 {n : ℕ}
    {B₀ u F : q0 n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hu : ContDiff ℝ 3 u)
    (e : q0 n 4) (R : Matrix (Fin n) (Fin n) Q) (hR : Rᴴ = -R)
    {x : q0 n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ KAB.qa n (q4 KAF.q3 (fun z ↦ B₀ z + u z) y))
      =ᶠ[𝓝 x] F) :
    qM (q4 KAF.q3 (fun z ↦ B₀ z + u z))
      (q1s u e (q17 (q31 R))) x =
      q1s F e (q17 (q31 R)) x -
      qM (q4 KAF.q3 (fun z ↦ B₀ z + u z))
        (q1s B₀ e (q17 (q31 R))) x := by
  have hid := qq3996 (hB₀.add hu) e R hR hF heq
  rw [qq3997 (hB₀.differentiable (by norm_num))
    (hu.differentiable (by norm_num))] at hid
  have hb : ContDiff ℝ 2 (q1s B₀ e (q17 (q31 R))) :=
    qdZ hB₀ (by norm_num) _ _
  have hh : ContDiff ℝ 2 (q1s u e (q17 (q31 R))) :=
    qdZ hu (by norm_num) _ _
  have hadd := qcq
    (q4 KAF.q3 (fun z ↦ B₀ z + u z)) hb hh 1 x
  simp only [one_smul, one_mul] at hadd
  rw [hadd] at hid
  linarith
theorem qq4000 {n : ℕ}
    {B₀ u F : q0 n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hu : ContDiff ℝ 3 u)
    (e : q0 n 4) (R : Matrix (Fin n) (Fin n) Q) (hR : Rᴴ = -R)
    {x : q0 n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ KAB.qa n (q4 KAF.q3 (fun z ↦ B₀ z + u z) y))
      =ᶠ[𝓝 x] F) {κ L K : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hA : (KAB.q8 (q4 KAF.q3 (fun z ↦ B₀ z + u z) x)).PosDef)
    (htrace : κ ≤ KAB.qr n
      (q4 KAF.q3 (fun z ↦ B₀ z + u z) x) 1)
    (hFbound : |q1s F e (q17 (q31 R)) x| ≤ L)
    (hplus : (KAB.q8 (q4 KAF.q3
      (q1s B₀ e (q17 (q31 R))) x + K • 1)).PosSemidef)
    (hminus : (KAB.q8 ((-1 : ℝ) • q4 KAF.q3
      (q1s B₀ e (q17 (q31 R))) x + K • 1)).PosSemidef) :
    |qM (q4 KAF.q3 (fun z ↦ B₀ z + u z))
      (q1s u e (q17 (q31 R))) x| ≤
      (L / κ + K) * KAB.qr n
        (q4 KAF.q3 (fun z ↦ B₀ z + u z) x) 1 := by
  let A := q4 KAF.q3 (fun z ↦ B₀ z + u z) x
  let D := q4 KAF.q3
    (q1s B₀ e (q17 (q31 R))) x
  have hDb : |KAB.qr n A D| ≤ K * KAB.qr n A 1 :=
    qq3998 A D hA K hplus hminus
  have hLb : L ≤ (L / κ) * KAB.qr n A 1 := by
    have h := mul_le_mul_of_nonneg_left htrace (div_nonneg hL hκ.le)
    rwa [div_mul_cancel₀ _ hκ.ne'] at h
  rw [qq3999 hB₀ hu e R hR hF heq]
  calc
    _ ≤ |q1s F e (q17 (q31 R)) x| +
        |KAB.qr n A D| := by
      simpa only [A, D, qM, sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (q1s F e (q17 (q31 R)) x)
          0 (KAB.qr n A D))
    _ ≤ L + K * KAB.qr n A 1 := add_le_add hFbound hDb
    _ ≤ (L / κ) * KAB.qr n A 1 + K * KAB.qr n A 1 :=
      add_le_add hLb le_rfl
    _ = _ := by ring
end KAE
end
end
section
open Set Filter
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
namespace KAE
open KAF KAB
private theorem qmf {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x ↦ (⟨f x, g x⟩ : ℂ)) =
      (fun x ↦ (f x : ℂ) + (g x : ℂ) * Complex.I) := by
    funext x
    apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)
theorem qCq {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : Continuous A) :
    Continuous (fun x ↦ KAB.q8 (A x)) := by
  apply continuous_pi
  rintro ⟨i, α⟩
  apply continuous_pi
  rintro ⟨j, β⟩
  have ha : Continuous (fun x ↦ A x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  fin_cases α <;> fin_cases β
  · exact qmf (Quaternion.continuous_re.comp ha) (Quaternion.continuous_imI.comp ha)
  · exact qmf (Quaternion.continuous_imJ.comp ha) (Quaternion.continuous_imK.comp ha)
  · exact qmf (Quaternion.continuous_imJ.comp ha).neg (Quaternion.continuous_imK.comp ha)
  · exact qmf (Quaternion.continuous_re.comp ha) (Quaternion.continuous_imI.comp ha).neg
theorem qq4001 {n : ℕ} (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) {K : ℝ} (hK : ‖KAB.q8 D‖ ≤ K) :
    (KAB.q8 (D + K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef ∧
    (KAB.q8 (-D + K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef := by
  have hself : IsSelfAdjoint (KAB.q8 D) := KAB.qdR hD
  have hupper : KAB.q8 D ≤ ‖KAB.q8 D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hself.le_algebraMap_norm_self
  have hlower : -(‖KAB.q8 D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)) ≤ KAB.q8 D := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hself.neg_algebraMap_norm_le_self
  have hm : ‖KAB.q8 D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) ≤ K • 1 :=
    smul_le_smul_of_nonneg_right hK (Matrix.PosSemidef.one.nonneg)
  have hneg : KAB.q8 (-D) = -KAB.q8 D := by
    simpa only [neg_one_smul] using KAB.q49 (-1 : ℝ) D
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [KAB.q5Y, KAB.q49, KAB.q5Z]
    have h := sub_nonneg.mpr ((neg_le_neg hm).trans hlower)
    simpa only [sub_neg_eq_add] using h
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [KAB.q5Y, hneg, KAB.q49, KAB.q5Z]
    have h := sub_nonneg.mpr (hupper.trans hm)
    simpa only [sub_eq_add_neg, add_comm] using h
end KAE
end
end
section
open Set Filter
open scoped Matrix ComplexOrder Topology
noncomputable section
namespace KAE
open KAF KAB
theorem qq4002 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) KAF.Q) (hA : (KAB.q8 A).PosSemidef) :
    KAB.qa n A ^ 2 = (KAB.q8 A).det.re := by
  have hline : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin n) (Fin n) KAF.Q)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hleft : Continuous (fun t : ℝ ↦ KAB.qa n (A + t • 1) ^ 2) :=
    ((KAB.q7z n).comp hline).pow 2
  have hright : Continuous (fun t : ℝ ↦ (KAB.q8 (A + t • 1)).det.re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    simp only [KAB.q5Y, KAB.q49, KAB.q5Z]
    fun_prop
  have hclosed := isClosed_eq hleft hright
  have hsub : Ioi (0 : ℝ) ⊆ {t | KAB.qa n (A + t • 1) ^ 2 = (KAB.q8 (A + t • 1)).det.re} := by
    intro t ht
    exact KAB.qkW _ (KAB.qdW A hA ht)
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
  have heq : KAB.qa n (A + (0 : ℝ) • 1) ^ 2 = (KAB.q8 (A + (0 : ℝ) • 1)).det.re :=
    closure_minimal hsub hclosed hzero
  simpa only [zero_smul, add_zero] using heq
theorem qq4003 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hdet : 0 < A.det.re) : A.PosDef := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  rw [hd] at hdet
  apply hA.isHermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hi : hA.isHermitian.eigenvalues i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet.ne') i (Finset.mem_univ i)
  exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) hi.symm
theorem qmg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) KAF.Q) (hA : (KAB.q8 A).PosSemidef)
    (hdet : 0 < KAB.qa n A) : (KAB.q8 A).PosDef := by
  apply qq4003 _ hA
  rw [← qq4002 A hA]
  positivity
end KAE
end
end
section
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
def q5y {E Y : Type*} [Zero Y] {K : Set E} (f : K → Y) (x : E) : Y := by
  classical
  exact if hx : x ∈ K then f ⟨x, hx⟩ else 0
theorem qiJ {E Y : Type*} [Zero Y] {K : Set E}
    (f : K → Y) {x : E} (hx : x ∈ K) : q5y f x = f ⟨x, hx⟩ := by
  simp only [q5y, dif_pos hx]
theorem qsd {E Y : Type*} [UniformSpace Y] [Zero Y]
    {K : Set E} {u : ℕ → E → Y} {v : K → Y}
    (h : TendstoUniformly (fun k (x : K) ↦ u k x) v atTop) :
    TendstoUniformlyOn u (q5y v) atTop K := by
  intro U hU
  filter_upwards [h U hU] with k hk
  intro x hx
  simpa only [qiJ v hx] using hk ⟨x, hx⟩
end KAE
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAH
open KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qc {K : Set E} (f : K →ᵇ F) : E → F := KAE.q5y (fun x ↦ f x)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem q1b {K : Set E} (f : K →ᵇ F) {x : E} (hx : x ∈ K) :
    qc f x = f ⟨x, hx⟩ := KAE.qiJ _ hx
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qCr {K : Set E} :
    qc (0 : K →ᵇ F) = 0 := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAE.q5y, hx]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qfW {K : Set E} (f g : K →ᵇ F) :
    qc (f + g) = qc f + qc g := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAE.q5y, hx]
omit [NormedSpace ℝ E] in
theorem qCs {K : Set E} (c : ℝ) (f : K →ᵇ F) :
    qc (c • f) = c • qc f := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAE.q5y, hx]
def qse {Ω K : Set E} (hΩK : Ω ⊆ K) :
    Submodule ℝ ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  carrier := {p | ∀ x (hx : x ∈ Ω),
    HasFDerivAt (qc p.1) (p.2 ⟨x, hΩK hx⟩) x}
  zero_mem' := by
    intro x hx
    change HasFDerivAt (qc (0 : K →ᵇ F)) 0 x
    rw [qCr]
    exact hasFDerivAt_const (0 : F) x
  add_mem' := by
    intro p q hp hq x hx
    change HasFDerivAt (qc (p.1 + q.1))
      (p.2 ⟨x, hΩK hx⟩ + q.2 ⟨x, hΩK hx⟩) x
    rw [qfW]
    exact (hp x hx).add (hq x hx)
  smul_mem' := by
    intro c p hp x hx
    change HasFDerivAt (qc (c • p.1)) (c • p.2 ⟨x, hΩK hx⟩) x
    rw [qCs]
    exact (hp x hx).const_smul c
theorem qCt {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) :
    IsClosed (qse (F := F) hΩK : Set ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)))) := by
  let : MetricSpace (K →ᵇ F) := BoundedContinuousFunction.instMetricSpace
  let : MetricSpace (K →ᵇ (E →L[ℝ] F)) := BoundedContinuousFunction.instMetricSpace
  apply IsSeqClosed.isClosed
  intro p q hp hq
  have hf : TendstoUniformly (fun k x ↦ (p k).1 x) q.1 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_fst.tendsto q).comp hq)
  have hD : TendstoUniformly (fun k x ↦ (p k).2 x) q.2 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_snd.tendsto q).comp hq)
  have hf' : TendstoUniformly (fun k (x : K) ↦ qc (p k).1 x)
      (fun x ↦ q.1 x) atTop := by
    have heq : (fun k (x : K) ↦ qc (p k).1 x) =
        fun k (x : K) ↦ (p k).1 x := by
      funext k x
      exact q1b _ x.property
    rw [heq]
    exact hf
  have hD' : TendstoUniformly (fun k (x : K) ↦ qc (p k).2 x)
      (fun x ↦ q.2 x) atTop := by
    have heq : (fun k (x : K) ↦ qc (p k).2 x) =
        fun k (x : K) ↦ (p k).2 x := by
      funext k x
      exact q1b _ x.property
    rw [heq]
    exact hD
  have hflim : TendstoUniformlyOn (fun k ↦ qc (p k).1)
      (qc q.1) atTop Ω := (KAE.qsd hf').mono hΩK
  have hDlim : TendstoLocallyUniformlyOn (fun k ↦ qc (p k).2)
      (qc q.2) atTop Ω :=
    ((KAE.qsd hD').mono hΩK).tendstoLocallyUniformlyOn
  intro x hx
  have hh := hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hDlim
    (fun k y hy ↦ by
      rw [q1b _ (hΩK hy)]
      exact hp k y hy)
    (fun y hy ↦ hflim.tendsto_at hy) hx
  rwa [q1b _ (hΩK hx)] at hh
end KAH
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAH
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance qq5955 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq5956 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq5957 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5958 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
abbrev qiK (K : Set E) (α : ℝ) :=
  (K →ᵇ F) × (K →ᵇ (E →L[ℝ] F)) × q1 K (E →L[ℝ] E →L[ℝ] F) α
def qCu (K : Set E) (α : ℝ) :
    qiK (F := F) K α →L[ℝ] ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))) where
  toFun p := (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk continuous_snd.fst
def qCv (K : Set E) (α : ℝ) :
    qiK (F := F) K α →L[ℝ]
      ((K →ᵇ (E →L[ℝ] F)) × (K →ᵇ (E →L[ℝ] E →L[ℝ] F))) where
  toFun p := (p.2.1, KAH.q1.value p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.prodMk (KAH.q1.q4H.continuous.comp continuous_snd.snd)
def qsf {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    Submodule ℝ (qiK (F := F) K α) :=
  (qse (F := F) hΩK).comap (qCu K α).toLinearMap ⊓
  (qse (F := E →L[ℝ] F) hΩK).comap (qCv K α).toLinearMap
abbrev q2 {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(qsf (F := F) hΩK α)
instance qq5959 {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (q2 (F := F) hΩK α) := inferInstance
instance qq5960 {Ω K : Set E} (hΩK : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (q2 (F := F) hΩK α) := inferInstance
theorem qCw {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) :
    IsClosed (qsf (F := F) hΩK α : Set (qiK (F := F) K α)) := by
  exact ((qCt (F := F) hΩ hΩK).preimage
    (qCu K α).continuous).inter
    ((qCt (F := E →L[ℝ] F) hΩ hΩK).preimage
      (qCv K α).continuous)
instance {Ω K : Set E} [Fact (IsOpen Ω)] (hΩK : Ω ⊆ K) (α : ℝ) [CompleteSpace F] :
    CompleteSpace (q2 (F := F) hΩK α) := by
  let : CompleteSpace (E →L[ℝ] F) := inferInstance
  let : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := inferInstance
  let : CompleteSpace (K →ᵇ F) := inferInstance
  let : CompleteSpace (K →ᵇ (E →L[ℝ] F)) := inferInstance
  let : CompleteSpace (q1 K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace ((K →ᵇ (E →L[ℝ] F)) ×
      q1 K (E →L[ℝ] E →L[ℝ] F) α) := inferInstance
  let : CompleteSpace (qiK (F := F) K α) := inferInstance
  exact (qCw (F := F) Fact.out hΩK α).isComplete.completeSpace_coe
namespace q2
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
def value (f : q2 (F := F) hΩK α) : K →ᵇ F := f.val.1
def qs (f : q2 (F := F) hΩK α) : K →ᵇ (E →L[ℝ] F) := f.val.2.1
def qt (f : q2 (F := F) hΩK α) : K →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
  KAH.q1.value f.val.2.2
end q2
end KAH
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAH
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qiM {K : Set E} (f : E → F) (hf : ContinuousOn f K) (C : ℝ)
    (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : K →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : K ↦ f x)
    (continuousOn_iff_continuous_domRestrict.mp hf) C (fun x ↦ hC x x.property)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qCy {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (f : E → F) (hf : ContinuousOn f K) (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C)
    {x : E} (hx : x ∈ Ω) :
    qc (qiM f hf C hC) =ᶠ[𝓝 x] f := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [q1b _ (hΩK hy)]
  rfl
namespace q2
def qbL {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (f : E → F) (hf : ContDiff ℝ 2 f) {M₀ M₁ M₂ H : ℝ}
    (h₀ : ∀ x ∈ K, ‖f x‖ ≤ M₀)
    (h₁ : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M₁)
    (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
    (hh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * (dist x y) ^ α) :
    q2 (F := F) hΩK α := by
  have hf₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hf₁.fderiv_right (by norm_num)
  let v := qiM f hf.continuous.continuousOn M₀ h₀
  let G := qiM (fderiv ℝ f) hf₁.continuous.continuousOn M₁ h₁
  let B := qiM (fderiv ℝ (fderiv ℝ f)) hf₂.continuous.continuousOn M₂ h₂
  let J := KAH.q1.ofBounded hα B (fun x y ↦ hh x x.property y y.property)
  refine ⟨(v, G, J), ?_, ?_⟩
  · intro x hx
    change HasFDerivAt (qc v) (fderiv ℝ f x) x
    exact ((hf.differentiable (by norm_num) x).hasFDerivAt).congr_of_eventuallyEq
      (qCy hΩ hΩK f hf.continuous.continuousOn M₀ h₀ hx)
  · intro x hx
    change HasFDerivAt (qc G) (fderiv ℝ (fderiv ℝ f) x) x
    exact ((hf₁.differentiable (by norm_num) x).hasFDerivAt).congr_of_eventuallyEq
      (qCy hΩ hΩK (fderiv ℝ f) hf₁.continuous.continuousOn M₁ h₁ hx)
section Evaluation
variable {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
  (f : E → F) (hf : ContDiff ℝ 2 f) {M₀ M₁ M₂ H : ℝ}
  (h₀ : ∀ x ∈ K, ‖f x‖ ≤ M₀)
  (h₁ : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M₁)
  (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
  (hh : ∀ x ∈ K, ∀ y ∈ K,
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * (dist x y) ^ α)
@[simp] theorem qq5961 (x : K) :
    q2.value (q2.qbL hΩ hΩK hα f hf h₀ h₁ h₂ hh) x = f x := rfl
@[simp] theorem qq5962 (x : K) :
    q2.qs (q2.qbL hΩ hΩK hα f hf h₀ h₁ h₂ hh) x = fderiv ℝ f x := rfl
@[simp] theorem qq5963 (x : K) :
    q2.qt (q2.qbL hΩ hΩK hα f hf h₀ h₁ h₂ hh) x =
      fderiv ℝ (fderiv ℝ f) x := rfl
end Evaluation
end q2
end KAH
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAH.q1
theorem q4S {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : q1 X F α)
    (hv : ∀ x, ‖q1.value f x‖ ≤ C)
    (hh : ∀ x y, ‖q1.value f x - q1.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = q1.ofBounded hα (q1.value f) hh := q1.q2D rfl
  have hb := q1.q5g hα (q1.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)
end KAH.q1
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAH
namespace q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq5964 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq5965 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq5966 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5967 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
@[simp] theorem qbM (f g : q2 (F := F) hΩK α) :
    q2.value (f - g) = q2.value f - q2.value g := rfl
@[simp] theorem qq5968 (f g : q2 (F := F) hΩK α) :
    q2.qs (f - g) = q2.qs f - q2.qs g := rfl
@[simp] theorem qq5969 (f g : q2 (F := F) hΩK α) :
    q2.qt (f - g) = q2.qt f - q2.qt g := rfl
theorem q4S (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : q2 (F := F) hΩK α)
    (h₀ : ∀ x, ‖q2.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖q2.qs f x‖ ≤ C)
    (h₂ : ∀ x, ‖q2.qt f x‖ ≤ C)
    (hh : ∀ x y, ‖q2.qt f x - q2.qt f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := KAH.q1.q4S hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)
end q2
end KAH
end
end
section
open Set Module Metric
noncomputable section
namespace KAE
theorem qez {E P V F J ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : J → E → F) (hg : ∀ p, q6 e b (g p))
    {α C M : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hnorm : ∀ p x, r x ≤ 0 → ‖g p x‖ ≤ M)
    (hholder : ∀ p x, x ∈ cthickening 1 (q1S e b K r) ∩ {z | r z ≤ 0} →
      ∀ y, y ∈ cthickening 1 (q1S e b K r) ∩ {z | r z ≤ 0} →
        ‖g p x - g p y‖ ≤ C * (dist x y) ^ α) :
    ∀ p x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖g p x - g p y‖ ≤ (C + 2 * M) * (dist x y) ^ α := by
  intro p x hx y hy
  by_cases hxy : dist x y ≤ 1
  · let l : Submodule.span ℤ (Set.range b) := -ZSpan.floor b (e x).1
    let t : E := e.symm ((l : P), 0)
    have hrep : t + x = q2A e b x := by
      change e.symm ((l : P), 0) + x = _
      rw [← q3j]
      simp only [l, q2A, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    have hcell : t + x ∈ q1S e b K r := by
      rw [hrep]
      exact q4F e b hr hbounded hx
    have hshift (z : E) : g p (t + z) = g p z := by
      simpa only [q3j, t] using hg p z l
    have hrshift (z : E) : r (t + z) = r z := by
      simpa only [q3j, t] using hr z l
    have hball : closedBall (t + x) 1 ⊆ cthickening 1 (q1S e b K r) :=
      (closedBall_subset_cthickening_singleton _ _).trans
        (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hcell))
    have hx' : t + x ∈ cthickening 1 (q1S e b K r) ∩ {z | r z ≤ 0} :=
      ⟨hball (by simp), by change r (t + x) ≤ 0; rwa [hrshift]⟩
    have hy' : t + y ∈ cthickening 1 (q1S e b K r) ∩ {z | r z ≤ 0} := by
      refine ⟨hball ?_, by change r (t + y) ≤ 0; rwa [hrshift]⟩
      simpa only [mem_closedBall, dist_add_left, dist_comm y x] using hxy
    have hh := hholder p (t + x) hx' (t + y) hy'
    rw [hshift, hshift, dist_add_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · have hdist : 1 ≤ (dist x y) ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      ‖g p x - g p y‖ ≤ ‖g p x‖ + ‖g p y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hnorm p x hx, hnorm p y hy]
      _ ≤ C + 2 * M := by linarith
      _ ≤ (C + 2 * M) * (dist x y) ^ α := le_mul_of_one_le_right (by positivity) hdist
end KAE
end
end
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace KAG
open KAE
variable {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
theorem qsW
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hrp : KAE.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (hu : ∀ j, KAE.q6 e b (u j))
    {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ S : Set E, IsCompact S → ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ S → ‖u j x‖ ≤ C) ∧
      (∀ j x, x ∈ S → ∀ y, y ∈ S → ‖u j x-u j y‖ ≤ C*dist x y^α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, r x ≤ 0 → ‖u j x‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖u j x-u j y‖ ≤ C*dist x y^α) := by
  let S := KAE.q1S e b K r
  have hS : IsCompact S := KAE.q3Y e b hK hr
  obtain ⟨C,hC,hCB,hCH⟩ := hb (cthickening 1 S) hS.cthickening
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  have hB j x (hx : r x ≤ 0) : ‖u j x‖ ≤ C := by
    rw [← (hu j).representative x]
    exact hCB j _ (hsub (KAE.q4F e b hrp hbounded hx))
  have hH := KAE.qez e b hrp hbounded u hu hα hC.le hC.le hB
    (fun j x hx y hy ↦ hCH j x hx.1 y hy.1)
  refine ⟨C+2*C,by positivity,?_,hH⟩
  intro j x hx
  exact (hB j x hx).trans (by linarith)
end KAG
end
end
section
open Set Module
noncomputable section
namespace KAE
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem q78 {W : Type*} [SeminormedAddCommGroup W]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {f : E → W} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : q6 e lat f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, r x ≤ 0 → ‖f x‖ ≤ M := by
  let K := q1S e lat C r
  have hK : IsCompact K := q3Y e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hf.mono hKD).norm
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro x hx
  have hrep : q2A e lat x ∈ K :=
    q4F e lat hrper hbounded hx
  have hm : ‖f (q2A e lat x)‖ ≤ M := hM (mem_image_of_mem _ hrep)
  rw [hfper.representative] at hm
  exact hm.trans (by linarith [le_max_left M 0])
theorem qsX
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) (hne : {x | r x ≤ 0}.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : q6 e lat f)
    (hpos : ∀ x, r x ≤ 0 → 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, r x ≤ 0 → m ≤ f x := by
  let K := q1S e lat C r
  have hK : IsCompact K := q3Y e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : q2A e lat x ∈ K :=
    q4F e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne (hf.mono hKD)
  refine ⟨f y, hpos y (hKD hy), ?_⟩
  intro x hx
  have hm : f y ≤ f (q2A e lat x) := hmin (hrep x hx)
  rwa [hfper.representative] at hm
theorem qEb
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r f : E → ℝ} (hr : Continuous r)
    (hrper : q6 e lat r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hf : ContDiff ℝ 2 f) (hfper : q6 e lat f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := by
  apply q78 e lat hC hr hrper hbounded
    _ hfper.fderiv.fderiv
  exact ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuous.continuousOn
end KAE
end
end
section
open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qdh
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qmI
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : q6 e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, r x ≤ 0 → ‖f x‖ ≤ C) ∧
      ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨C,hC,hCB,hCH⟩ := KAG.qsW
    e b hK hr hrp hbounded (fun _ : ℕ ↦ f) (fun _ ↦ hfp) hα (by
      intro S hS
      obtain ⟨M,hM,hMB,hMH⟩ := qdh f hf hS hα hα1
      exact ⟨M,hM,fun _ ↦ hMB,fun _ ↦ hMH⟩)
  exact ⟨C,hC,hCB 0,hCH 0⟩
end KAE
end
end
section
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq4315 {X V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] {f : X → V} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  exact (hC (mem_image_of_mem _ hx)).trans (by linarith [le_max_left C 0])
end KAE
end
end
section
open scoped Matrix
noncomputable section
namespace KAE
open KAF KAB
def qjf {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Fin n → Q :=
  fun j ↦ if j = k then 0 else star (ν j)
def qeB {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  Matrix.vecMulVec (Pi.single k 1) (qjf ν k)
theorem qq4316 {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    qeB ν k * qeB ν k = 0 := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k
  · subst i
    simp [qeB, qjf, Matrix.mul_apply, Matrix.vecMulVec,
      Pi.single_apply, mul_ite, ite_mul]
  · simp [qeB, Matrix.mul_apply, Matrix.vecMulVec, Pi.single_apply, hi]
def qeC {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  KAB.q6X ν k * (1 - qeB ν k)
theorem qq4317 {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    qeC ν k = KAB.q6X ν k - Matrix.vecMulVec ν (qjf ν k) := by
  unfold qeC qeB
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, KAB.qx1]
theorem qEz {n : ℕ} (ν : Fin n → Q) (k i j : Fin n) :
    qeC ν k i j =
      if j = k then ν i else (if i = j then 1 else 0) - ν i * star (ν j) := by
  rw [qq4317]
  by_cases hj : j = k
  · subst j
    by_cases hi : i = k <;> simp [KAB.q6X, qjf, Matrix.vecMulVec,
      Pi.single_apply, hi]
  · simp [KAB.q6X, qjf, Matrix.vecMulVec, Pi.single_apply,
      Matrix.one_apply, hj]
theorem qq4318 {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    (fun i ↦ qeC ν k i k) = ν := by
  funext i
  simp [qEz]
theorem qq4319 {n : ℕ} (ν : Fin n → Q) (k j : Fin n)
    (hν : q1o ν ν = 1) (hj : j ≠ k) :
    q1o ν (fun i ↦ qeC ν k i j) = 0 := by
  simp only [q1o, qEz, if_neg hj, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← mul_assoc, ← Finset.sum_mul]
  change star (ν j) - q1o ν ν * star (ν j) = 0
  rw [hν, one_mul, sub_self]
theorem qq4320 {n : ℕ} (ν : Fin n → Q) (k : Fin n)
    (hk : ν k ≠ 0) : ∃ C : Matrix (Fin n) (Fin n) Q, qeC ν k * C = 1 := by
  obtain ⟨C, hC⟩ := KAB.qwZ (KAB.q6X ν k)
    (KAB.qx0 ν k hk)
  let N := qeB ν k
  have hN : N * N = 0 := qq4316 ν k
  have hS : (1 - N) * (1 + N) = 1 := by
    calc
      _ = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hN, sub_zero]
  refine ⟨(1 + N) * C, ?_⟩
  change (KAB.q6X ν k * (1 - N)) * ((1 + N) * C) = 1
  calc
    _ = KAB.q6X ν k * ((1 - N) * (1 + N)) * C := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hS, Matrix.mul_one, hC]
theorem qq4321 {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q)
    (z : Fin n → Q) : qC (Bᴴ * A * B) z = qC A (B *ᵥ z) := by
  simp only [KAB.qfa, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]
theorem qq4322 {n : ℕ} (ν : Fin n → Q)
    (B : Matrix (Fin n) (Fin n) Q) (z : Fin n → Q) :
    q1o ν (B *ᵥ z) = ∑ j, q1o ν (fun i ↦ B i j) * z j := by
  simp only [q1o, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem qq4323 {n : ℕ} (ν : Fin (n + 1) → Q)
    (hν : q1o ν ν = 1) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q,
      (fun i ↦ B i 0) = ν ∧ Function.Injective B.mulVec ∧
      (∀ j : Fin n, q1o ν (fun i ↦ B i j.succ) = 0) := by
  have hk : ∃ k, ν k ≠ 0 := by
    by_contra he
    push Not at he
    have hz : ν = 0 := funext he
    simp [hz, q1o] at hν
  obtain ⟨k, hk⟩ := hk
  obtain ⟨C, hC⟩ := qq4320 ν k hk
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
  let B := (qeC ν k).submatrix id σ
  let D := C.submatrix σ id
  have hBD : B * D = 1 := by
    dsimp only [B, D]
    rw [Matrix.submatrix_mul_equiv, hC]
    rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa only [B, Matrix.submatrix_apply, id_eq, σ, Equiv.swap_apply_left] using
      qq4318 ν k
  · apply (LinearMap.injective_iff_surjective (f := KAB.qh9 B)).mpr
    intro y
    refine ⟨D *ᵥ y, ?_⟩
    change B *ᵥ (D *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hBD, Matrix.one_mulVec]
  · intro j
    apply qq4319 ν k (σ j.succ) hν
    have hs : σ 0 = k := Equiv.swap_apply_left _ _
    intro he
    have : j.succ = 0 := σ.injective (he.trans hs.symm)
    exact Fin.succ_ne_zero j this
end KAE
end
end
section
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq4324 {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (qC A z).re) :
    (KAB.q8 (A.submatrix Fin.succ Fin.succ)).PosDef := by
  apply (KAB.qad (hA.submatrix Fin.succ)).mpr
  intro z hz
  let w : Fin (n + 1) → Q := Fin.cases 0 z
  have hw : w ≠ 0 := by
    intro he
    apply hz
    funext i
    exact congrFun he i.succ
  have hp := hT w hw rfl
  simpa only [qC, Fin.sum_univ_succ, w, Fin.cases_zero, Fin.cases_succ,
    star_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Matrix.submatrix_apply] using hp
theorem qq4325 {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (qC A z).re) :
    0 < (KAB.q18 (n + 1) A 0 0).re := by
  have hD := qq4324 A hA hT
  conv_rhs => rw [KAB.qpH A hA]
  rw [KAB.qxH _ _ _ hD]
  exact KAB.q58 _ hD
end KAE
end
end
section
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq4326 {n : ℕ} (ν : Fin (n + 1) → Q)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
    (hν : q1o ν ν = 1) (hcol : (fun i ↦ B i 0) = ν)
    (ht : ∀ j : Fin n, q1o ν (fun i ↦ B i j.succ) = 0)
    (z : Fin (n + 1) → Q) : q1o ν (B *ᵥ z) = z 0 := by
  rw [qq4322, Fin.sum_univ_succ, hcol, hν]
  simp only [ht, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
theorem qq4327 {n : ℕ} (ν : Fin (n + 1) → Q)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
    (hν : q1o ν ν = 1) (hcol : (fun i ↦ B i 0) = ν)
    (ht : ∀ j : Fin n, q1o ν (fun i ↦ B i j.succ) = 0) :
    Bᴴ *ᵥ ν = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change q1o (fun i ↦ B i 0) ν = _
    rw [hcol, hν]
    simp
  · change q1o (fun i ↦ B i j.succ) ν = _
    rw [← qpK, ht, star_zero]
    simp [Fin.succ_ne_zero]
theorem qq4328 {n : ℕ} (B : Matrix (Fin n) (Fin n) Q) :
    0 ≤ (KAB.q8 Bᴴ).det.re := by
  rw [← KAB.qMH]
  apply KAB.qpg
  simp only [Matrix.conjTranspose_conjTranspose, KAB.q7c, KAB.qdQ]
  exact Matrix.posSemidef_conjTranspose_mul_self _
theorem qq4329 {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (ν : Fin (n + 1) → Q) (hν : q1o ν ν = 1)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → q1o ν z = 0 →
      0 < (qC A z).re) :
    0 < KAB.qr (n + 1) A (KAF.outer ν) := by
  obtain ⟨B, hcol, hBi, ht⟩ := qq4323 ν hν
  have hH : (Bᴴ * A * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul B hA
  have hTB : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 →
      0 < (qC (Bᴴ * A * B) z).re := by
    intro z hz hz0
    rw [qq4321]
    apply hT _ ?_ ((qq4326 ν B hν hcol ht z).trans hz0)
    intro he
    apply hz
    apply hBi
    simpa using he
  have hpos := qq4325 (Bᴴ * A * B) hH hTB
  have hout : Bᴴ * KAF.outer ν * B = KAB.q2v (n + 1) 0 := by
    have ho := KAB.qpq Bᴴ ν
    simpa only [Matrix.conjTranspose_conjTranspose,
      qq4327 ν B hν hcol ht, KAB.qx2] using ho
  have hsum : Bᴴ * (A + KAF.outer ν) * B = Bᴴ * A * B + KAB.q2v (n + 1) 0 := by
    rw [Matrix.mul_add, Matrix.add_mul, hout]
  have hdet (D : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) :
      KAB.qa (n + 1) (Bᴴ * D * B) = (KAB.q8 Bᴴ).det.re * KAB.qa (n + 1) D := by
    simpa only [Matrix.conjTranspose_conjTranspose] using KAB.qdS (n + 1) D Bᴴ
  rw [KAB.qhf, ← hsum, hdet, hdet] at hpos
  rw [KAB.qx5]
  have hnonneg := qq4328 B
  by_contra h
  have hdiff : KAB.qa (n + 1) (A + KAF.outer ν) - KAB.qa (n + 1) A ≤ 0 := le_of_not_gt h
  have hm := mul_nonpos_of_nonneg_of_nonpos hnonneg hdiff
  nlinarith
end KAE
end
end
section
open Set
open scoped Matrix ComplexOrder MatrixOrder Topology
noncomputable section
namespace KAE
open KAF KAB
theorem qEA {X : Type*} [TopologicalSpace X] {n : ℕ}
    {ν : X → Fin n → Q} (hν : Continuous ν) : Continuous (fun x ↦ KAF.outer (ν x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_apply i).comp hν).mul (((continuous_apply j).comp hν).star)
theorem qq4330 {X : Type*} [TopologicalSpace X] {n : ℕ}
    {S : Set X} (hS : IsCompact S)
    {A : X → Matrix (Fin (n + 1)) (Fin (n + 1)) Q} {ν : X → Fin (n + 1) → Q}
    (hA : Continuous A) (hν : Continuous ν)
    (hAH : ∀ x ∈ S, (A x).IsHermitian)
    (hunit : ∀ x ∈ S, q1o (ν x) (ν x) = 1)
    (ht : ∀ x ∈ S, ∀ z : Fin (n + 1) → Q, z ≠ 0 → q1o (ν x) z = 0 →
      0 < (qC (A x) z).re) (F : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ a : ℝ,
      |KAB.qa (n + 1) (A x + a • KAF.outer (ν x))| ≤ F → |a| ≤ C := by
  by_cases hne : S.Nonempty
  · let c : X → ℝ := fun x ↦ KAB.qr (n + 1) (A x) (KAF.outer (ν x))
    have hp : Continuous (fun x ↦ (A x, KAF.outer (ν x))) :=
      hA.prodMk (qEA hν)
    have hc : Continuous c := (KAB.q9d (n + 1)).comp
      (f := fun x ↦ (A x, KAF.outer (ν x))) hp
    have hcpos : ∀ x ∈ S, 0 < c x := fun x hx ↦
      qq4329 (A x) (hAH x hx) (ν x) (hunit x hx) (ht x hx)
    obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
    have hc₀ : 0 < c x₀ := hcpos x₀ hx₀
    obtain ⟨K, hK⟩ := hS.bddAbove_image (((KAB.q7z (n + 1)).comp hA).abs.continuousOn)
    let C := (|F| + max K 0 + 1) / c x₀
    have hC : 0 < C := div_pos (by positivity) hc₀
    refine ⟨C, hC, ?_⟩
    intro x hx a hdet
    have hkx : |KAB.qa (n + 1) (A x)| ≤ max K 0 :=
      (hK (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    have hcx : c x₀ ≤ c x := hmin hx
    have heq : a * c x = KAB.qa (n + 1) (A x + a • KAF.outer (ν x)) - KAB.qa (n + 1) (A x) := by
      rw [KAB.qpr]
      dsimp only [c]
      ring
    have hprod : |a| * c x ≤ |F| + max K 0 := by
      calc
        _ = |a * c x| := by rw [abs_mul, abs_of_pos (hcpos x hx)]
        _ = |KAB.qa (n + 1) (A x + a • KAF.outer (ν x)) - KAB.qa (n + 1) (A x)| := congrArg abs heq
        _ ≤ |KAB.qa (n + 1) (A x + a • KAF.outer (ν x))| + |KAB.qa (n + 1) (A x)| := abs_sub _ _
        _ ≤ |F| + max K 0 := add_le_add (hdet.trans (le_abs_self F)) hkx
    apply (le_div_iff₀ hc₀).mpr
    exact (mul_le_mul_of_nonneg_left hcx (abs_nonneg a)).trans (hprod.trans (by linarith))
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim
end KAE
end
end
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAB
def q6P {n : ℕ} (ν z : Fin n → Q) : Fin n → Q :=
  fun i ↦ z i - ν i * q1o ν z
theorem qq4331 {n : ℕ} (ν z : Fin n → Q)
    (hν : q1o ν ν = 1) :
    q1o ν (q6P ν z) = 0 := by
  simp only [q6P, q1o, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  change q1o ν z - q1o ν ν * q1o ν z = 0
  rw [hν, one_mul, sub_self]
theorem qq4332 {n : ℕ} (ν z : Fin n → Q)
    (h : q1o ν z = 0) : q6P ν z = z := by
  funext i
  simp [q6P, h]
theorem qt5 {X : Type*} [TopologicalSpace X] {n : ℕ}
    {u v : X → Fin n → Q} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ q1o (u x) (v x)) := by
  unfold q1o
  fun_prop
theorem qeD {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} {z : X → Fin n → Q}
    (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ (qC (A x) (z x)).re) := by
  apply Quaternion.continuous_re.comp
  unfold qC
  fun_prop
theorem qq4333 {X : Type*} [TopologicalSpace X] {n : ℕ}
    {ν z : X → Fin n → Q} (hν : Continuous ν) (hz : Continuous z) :
    Continuous (fun x ↦ q6P (ν x) (z x)) := by
  have hp := qt5 hν hz
  unfold q6P
  fun_prop
def qEB (n : ℕ) (K L c : ℝ) :
    Set (Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q)) :=
  {p | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ L ∧ p.1.IsHermitian ∧ q1o p.2 p.2 = 1 ∧
    ∀ z, c * (qC 1 (q6P p.2 z)).re ≤
      (qC p.1 (q6P p.2 z)).re}
theorem qq4334 (n : ℕ) (K L c : ℝ) :
    IsCompact (qEB n K L c) := by
  apply ((isCompact_closedBall (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) K).prod
    (isCompact_closedBall (0 : Fin (n + 1) → Q) L)).of_isClosed_subset
  · refine (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter (?_ : IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        p.1.IsHermitian ∧ q1o p.2 p.2 = 1 ∧
          ∀ z, c * (qC 1 (q6P p.2 z)).re ≤
            (qC p.1 (q6P p.2 z)).re}))
    refine (isClosed_eq (by fun_prop) continuous_fst).inter
      ((isClosed_eq (qt5 continuous_snd continuous_snd) continuous_const).inter ?_)
    have hf : ∀ z : Fin (n + 1) → Q, IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        c * (qC 1 (q6P p.2 z)).re ≤
          (qC p.1 (q6P p.2 z)).re} := by
      intro z
      have hp : Continuous (fun p : Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) ↦
          q6P p.2 z) :=
        qq4333 continuous_snd continuous_const
      exact isClosed_le (continuous_const.mul (qeD continuous_const hp))
        (qeD continuous_fst hp)
    have heq : (⋂ z : Fin (n + 1) → Q, {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        c * (qC 1 (q6P p.2 z)).re ≤
          (qC p.1 (q6P p.2 z)).re}) =
        (fun p ↦ ∀ z, c * (qC 1 (q6P p.2 z)).re ≤
          (qC p.1 (q6P p.2 z)).re) := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    exact heq ▸ isClosed_iInter hf
  · intro p hp
    exact ⟨by simpa using hp.1, by simpa using hp.2.1⟩
theorem qq4335 (n : ℕ) (K L c F : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
      (ν : Fin (n + 1) → Q) (a : ℝ),
      ‖A‖ ≤ K → ‖ν‖ ≤ L → A.IsHermitian → q1o ν ν = 1 →
      (∀ z, q1o ν z = 0 → c * (qC 1 z).re ≤ (qC A z).re) →
      |KAB.qa (n + 1) (A + a • KAF.outer ν)| ≤ F → |a| ≤ C := by
  have hpos : ∀ p ∈ qEB n K L c, ∀ z : Fin (n + 1) → Q,
      z ≠ 0 → q1o p.2 z = 0 → 0 < (qC p.1 z).re := by
    intro p hp z hz ht
    have h := hp.2.2.2.2 z
    rw [qq4332 _ _ ht] at h
    have hi : (KAB.q8 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)).PosDef := by
      rw [KAB.q5Z]
      exact Matrix.PosDef.one
    have hzpos := (KAB.qad Matrix.isHermitian_one).mp hi z hz
    exact (mul_pos hc hzpos).trans_le h
  obtain ⟨C, hC, hbound⟩ := qq4330
    (qq4334 n K L c) continuous_fst continuous_snd
    (fun p hp ↦ hp.2.2.1) (fun p hp ↦ hp.2.2.2.1) hpos F
  refine ⟨C, hC, ?_⟩
  intro A ν a hA hν hAH hunit ht hdet
  apply hbound (A, ν) ?_ a hdet
  refine ⟨hA, hν, hAH, hunit, ?_⟩
  intro z
  exact ht _ (qq4331 ν z hunit)
end KAE
end
end
section
open Set Filter
open scoped Topology ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qEC {E : Type*} [TopologicalSpace E]
    {r : E → ℝ} (hr : Continuous r) {x : E} (hx : r x < 0) :
    x ∈ interior {y | r y ≤ 0} := by
  apply mem_interior.mpr
  exact ⟨{y | r y < 0}, fun y (hy : r y < 0) ↦ hy.le, isOpen_lt hr continuous_const, hx⟩
theorem qt6 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    {x | r x ≤ 0} ⊆ closure (interior {x | r x ≤ 0}) := by
  intro x hx
  by_cases hz : r x = 0
  · obtain ⟨v, hv⟩ := qfg (fderiv ℝ r x) (hreg x hz)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by
      simpa using hr.differentiable (by norm_num) x
    have hslope : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ r x v)) := by
      simpa [hz, div_eq_inv_mul] using
        (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
    have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior {x | r x ≤ 0} := by
      filter_upwards [hslope.eventually (eventually_lt_nhds hv), self_mem_nhdsWithin] with t ht htp
      apply qEC hr.continuous
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    exact mem_closure_of_tendsto hpoint hnear
  · exact subset_closure (qEC hr.continuous (lt_of_le_of_ne hx hz))
theorem qdl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r f g : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x ∈ interior {x | r x ≤ 0}, f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  exact closure_minimal heq (isClosed_eq hf hg) (qt6 hr hreg hx)
theorem qED {n : ℕ}
    {r ψ : q0 n 4 → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (hpos : ∀ x ∈ interior {x | r x ≤ 0}, (KAB.q8 (q4 KAF.q3 ψ x)).PosDef) :
    ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 ψ x)).PosSemidef := by
  intro x hx
  apply (KAB.q6j (q4r KAF.q3 hψ.contDiffAt)).mpr
  intro z
  have hc : Continuous (fun y ↦ (qC (q4 KAF.q3 ψ y) z).re) :=
    qeD (q7e KAF.q3 hψ) continuous_const
  have hsub : interior {y | r y ≤ 0} ⊆
      {y | 0 ≤ (qC (q4 KAF.q3 ψ y) z).re} := by
    intro y hy
    exact (KAB.q6j (q4r KAF.q3 hψ.contDiffAt)).mp
      (hpos y hy).posSemidef z
  exact closure_minimal hsub (isClosed_le continuous_const hc)
    (qt6 hr hreg hx)
end KAE
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace KAE
theorem q8Y {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) {x : E}
    (hx : x ∈ interior {y | r y ≤ 0}) : r x < 0 := by
  have hle : r x ≤ 0 := interior_subset (s := {y | r y ≤ 0}) hx
  by_contra hn
  have hz : r x = 0 := le_antisymm hle (le_of_not_gt hn)
  have hmax : IsLocalMax r x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa only [hz] using hy
  exact hreg x hz hmax.fderiv_eq_zero
end KAE
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def q46 (H : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun T := LinearMap.trace ℝ E (T.comp H).toLinearMap
  map_add' T U := by
    change LinearMap.trace ℝ E
      (T.toLinearMap.comp H.toLinearMap + U.toLinearMap.comp H.toLinearMap) = _
    exact map_add _ _ _
  map_smul' c T := by
    change LinearMap.trace ℝ E (c • T.toLinearMap.comp H.toLinearMap) = _
    exact map_smul _ _ _
theorem qmR (H : E →L[ℝ] E) (u v : E) :
    q46 H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]
def q6v {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) : E →L[ℝ] E :=
  ∑ j, ∑ i, (L (rankOne ℝ (b i) (b j)) / 2) •
    (rankOne ℝ (b j) (b i) + rankOne ℝ (b i) (b j))
omit [FiniteDimensional ℝ E] in
theorem qEE {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    (q6v b L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (q6v b L x) y =
    inner ℝ x (q6v b L y)
  simp only [q6v, sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, add_apply,
    rankOne_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x (b j), real_inner_comm x (b i)]
  ring
theorem qjg {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    q46 H (q6v b L) = L H := by
  conv_rhs => rw [qrI b H]
  simp only [q6v, map_sum, map_smul, map_add,
    qmR, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring
theorem qEF {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (v : E) :
    inner ℝ v (q6v b L v) = L (rankOne ℝ v v) := by
  have hr : (rankOne ℝ v v).toLinearMap.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm x v]
    ring
  have h := qjg b L (rankOne ℝ v v) hr
  have hc : q46 (rankOne ℝ v v) (q6v b L) =
      q46 (q6v b L) (rankOne ℝ v v) := by
    change LinearMap.trace ℝ E
      ((q6v b L).toLinearMap * (rankOne ℝ v v).toLinearMap) =
      LinearMap.trace ℝ E
        ((rankOne ℝ v v).toLinearMap * (q6v b L).toLinearMap)
    rw [LinearMap.trace_mul_comm]
  rw [hc, qmR] at h
  exact h
end KAD
end
end
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAB
def qga (n : ℕ) (R m : ℝ) : Set (Matrix (Fin n) (Fin n) Q) :=
  {A | ‖A‖ ≤ R ∧ A.IsHermitian ∧ (∀ z, 0 ≤ (qC A z).re) ∧ m ≤ KAB.qa n A}
theorem qq4336 (n : ℕ) (R m : ℝ) :
    IsCompact (qga n R m) := by
  apply (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) Q) R).of_isClosed_subset
  · have hHerm : IsClosed {A : Matrix (Fin n) (Fin n) Q | A.IsHermitian} :=
      isClosed_eq (by fun_prop) continuous_id
    have hq : IsClosed {A : Matrix (Fin n) (Fin n) Q | ∀ z, 0 ≤ (qC A z).re} := by
      have heq : {A : Matrix (Fin n) (Fin n) Q | ∀ z, 0 ≤ (qC A z).re} =
          ⋂ z : Fin n → Q, {A | 0 ≤ (qC A z).re} := by
        ext A
        simp
      rw [heq]
      exact isClosed_iInter (fun z ↦ isClosed_le continuous_const
        (qeD continuous_id continuous_const))
    exact (isClosed_le continuous_norm continuous_const).inter
      (hHerm.inter (hq.inter (isClosed_le continuous_const (KAB.q7z n))))
  · intro A hA
    simpa only [mem_closedBall, dist_zero_right] using hA.1
theorem qq4337 {n : ℕ} {R m : ℝ} (hm : 0 < m)
    {A : Matrix (Fin n) (Fin n) Q} (hA : A ∈ qga n R m) :
    (KAB.q8 A).PosDef := by
  exact qmg A
    ((KAB.q6j hA.2.1).mpr hA.2.2.1) (hm.trans_le hA.2.2.2)
theorem qq4338 {n : ℕ} (a : ℝ) (g : Fin n → Q) :
    KAF.outer (a • g) = a ^ 2 • KAF.outer g := by
  apply Matrix.ext
  intro i j
  simp [KAF.outer, Pi.smul_apply, smul_smul, pow_two]
def q2j {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : q0 n 4) : ℝ :=
  KAB.qr n A (KAF.outer (KAF.qZ KAF.q3 v)) / KAB.qa n A
theorem qq4339 {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (a : ℝ) (v : q0 n 4) :
    q2j A (a • v) = a ^ 2 * q2j A v := by
  unfold q2j
  rw [qzD, qq4338, KAB.q99]
  ring
theorem qEG {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (KAB.q8 A).PosDef) (v : q0 n 4) (hv : v ≠ 0) :
    0 < q2j A v := by
  have hd := KAB.q58 A hA
  obtain ⟨C, hAC, hCA⟩ := KAB.qae A hA
  apply div_pos _ hd
  apply qzC A C _ hA hAC hCA hd
  intro hz
  have hzero : KAF.qZ KAF.q3 (0 : Fin n × Fin 4 → ℝ) = 0 := by
    funext i
    simp [KAF.qZ]
  have heq := KAF.qkB (hz.trans hzero.symm)
  apply hv
  ext i
  exact congrFun heq i
theorem qq4340 {n : ℕ} {R m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun p : Matrix (Fin n) (Fin n) Q × q0 n 4 ↦
      q2j p.1 p.2) (qga n R m ×ˢ sphere 0 1) := by
  have hg : Continuous (fun p : Matrix (Fin n) (Fin n) Q × q0 n 4 ↦
      KAF.qZ KAF.q3 p.2) := by
    unfold KAF.qZ
    fun_prop
  have ho : Continuous (fun p : Matrix (Fin n) (Fin n) Q × q0 n 4 ↦
      KAF.outer (KAF.qZ KAF.q3 p.2)) :=
    qEA (n := n) (ν := fun p : Matrix (Fin n) (Fin n) Q × q0 n 4 ↦
      KAF.qZ KAF.q3 p.2) hg
  have hp : Continuous (fun p : Matrix (Fin n) (Fin n) Q × q0 n 4 ↦
      (p.1, KAF.outer (KAF.qZ KAF.q3 p.2))) := continuous_fst.prodMk ho
  have hn : Continuous (fun p : Matrix (Fin n) (Fin n) Q × q0 n 4 ↦
      KAB.qr n p.1 (KAF.outer (KAF.qZ KAF.q3 p.2))) :=
    (KAB.q9d n).comp
      (f := fun p : Matrix (Fin n) (Fin n) Q × q0 n 4 ↦
        (p.1, KAF.outer (KAF.qZ KAF.q3 p.2))) hp
  exact hn.continuousOn.div ((KAB.q7z n).comp continuous_fst).continuousOn
    (fun p hp ↦ (hm.trans_le hp.1.2.2.2).ne')
theorem qq4341 {n : ℕ} (hn : 1 ≤ n)
    (R m : ℝ) (hm : 0 < m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A ∈ qga n R m,
      ∀ v : q0 n 4, c * ‖v‖ ^ 2 ≤ q2j A v ∧
        q2j A v ≤ C * ‖v‖ ^ 2 := by
  by_cases hne : (qga n R m).Nonempty
  · have hK := qq4336 n R m
    have hq := qq4340 (n := n) (R := R) hm
    have hs : ∀ A ∈ qga n R m, ∀ (a : ℝ) v,
        q2j A (a • v) = a ^ 2 * q2j A v :=
      fun A _ a v ↦ qq4339 A a v
    obtain ⟨c, hc, hlo⟩ := qlo hK hne
      (qlp hn) q2j hq
      (fun A hA v hv ↦ qEG A (qq4337 hm hA) v hv) hs
    obtain ⟨C, hC, hhi⟩ := qTm hK hne
      (qlp hn) q2j hq hs
    exact ⟨c, C, hc, hC, fun A hA v ↦ ⟨hlo A hA v, hhi A hA v⟩⟩
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun A hA ↦ (hne ⟨A, hA⟩).elim⟩
end KAE
end
end
section
open InnerProductSpace
open scoped Matrix
noncomputable section
namespace KAE
open KAF KAB KAD
def qaU {n s : ℕ} :
    (q0 n s →L[ℝ] q0 n s) →ₗ[ℝ]
      Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ where
  toFun H i j := inner ℝ (H (qd i)) (qd j)
  map_add' H K := by
    ext i j
    change inner ℝ ((H + K) (qd i)) (qd j) =
      inner ℝ (H (qd i)) (qd j) +
        inner ℝ (K (qd i)) (qd j)
    simp only [add_apply, inner_add_left]
  map_smul' c H := by
    ext i j
    change inner ℝ ((c • H) (qd i)) (qd j) =
      c * inner ℝ (H (qd i)) (qd j)
    simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
theorem qjh {n s : ℕ}
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 2 f) (x : q0 n s) :
    qaU (fderiv ℝ (gradient f) x) = qT f x := by
  ext i j
  exact KAD.q8Q hf x (qd i) (qd j)
theorem qEH {n s : ℕ} (v : q0 n s) :
    qaU (rankOne ℝ v v) = fun i j ↦ v i * v j := by
  ext i j
  change inner ℝ (rankOne ℝ v v (qd i)) (qd j) = v i * v j
  simp [rankOne_apply, qd,
    EuclideanSpace.inner_single_right]
def qmS {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (q0 n 4 →L[ℝ] q0 n 4) →ₗ[ℝ] ℝ :=
  (KAB.qa n A)⁻¹ • (KAB.qbm n A).comp
    ((qiG KAF.q3).comp qaU)
theorem qmT {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (H : q0 n 4 →L[ℝ] q0 n 4) :
    qmS A H =
      KAB.qr n A (KAF.qW KAF.q3 (qaU H)) /
        KAB.qa n A := by
  change (KAB.qa n A)⁻¹ *
    KAB.qr n A (KAF.qW KAF.q3 (qaU H)) = _
  ring
def qD {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q0 n 4 →L[ℝ] q0 n 4 :=
  KAD.q6v (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (qmS A)
theorem qmU {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (qD A).toLinearMap.IsSymmetric :=
  KAD.qEE _ _
theorem qeE {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : q0 n 4) :
    inner ℝ v (qD A v) = q2j A v := by
  rw [qD, KAD.qEF, qmT,
    qEH, KAF.qdU]
  rfl
theorem qt7 {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) Q)
    {f : q0 n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : q0 n 4) :
    KAD.qp (fun y ↦ qD (A y)) f x =
      qM A f x / KAB.qa n (A x) := by
  change KAD.q46 (fderiv ℝ (gradient f) x)
    (KAD.q6v _ (qmS (A x))) = _
  rw [KAD.qjg _ _ _ (KAD.q8d hf x),
    qmT, qjh hf]
  rfl
end KAE
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qq4342 (u v : E) (eps a : ℝ) :
    ((eps + a) / 4) • rankOne ℝ (u + v) (u + v) +
      ((eps - a) / 4) • rankOne ℝ (u - v) (u - v) =
    (eps / 2) • rankOne ℝ u u + (eps / 2) • rankOne ℝ v v +
      (1 / 2 : ℝ) • (a • rankOne ℝ u v) + (1 / 2 : ℝ) • (a • rankOne ℝ v u) := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module
omit [FiniteDimensional ℝ E] in
theorem qq4343 {I : Type*} [Fintype I]
    (b : I → E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) :
    (∑ j, ∑ i, a i j • rankOne ℝ (b j) (b i)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ha j i]
omit [FiniteDimensional ℝ E] in
theorem qq4344 {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i)
    (eps : ℝ) :
    (∑ j, ∑ i, (((eps + a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
      ((eps - a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      (eps * Fintype.card I) • ContinuousLinearMap.id ℝ E +
        ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hdiag1 : (∑ _j : I, ∑ i : I, rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      b.sum_rankOne_eq_id]
  have hdiag2 : (∑ j : I, ∑ _i : I, rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, b.sum_rankOne_eq_id]
  simp_rw [qq4342, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hdiag1, hdiag2, qq4343 b a ha]
  module
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]
def q5h (a : I → I → ℝ) (i j : I) : ℝ := if i = j then 0 else a i j
omit [Fintype I] in
theorem qq4345 {a : I → I → ℝ} (ha : ∀ i j, a i j = a j i) :
    ∀ i j, q5h a i j = q5h a j i := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [q5h, h, Ne.symm h, ite_false, ha i j]
omit [FiniteDimensional ℝ E] in
theorem qq4346 (b : I → E) (a : I → I → ℝ) :
    (∑ j, a j j • rankOne ℝ (b j) (b j)) +
      ∑ j, ∑ i, q5h a i j • rankOne ℝ (b i) (b j) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hsplit (i j : I) : a i j • rankOne ℝ (b i) (b j) =
      (if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
        q5h a i j • rankOne ℝ (b i) (b j) := by
    by_cases h : i = j
    · subst j; simp [q5h]
    · simp [q5h, h]
  symm
  calc
    (∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j)) =
        ∑ j, ∑ i, ((if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
          q5h a i j • rankOne ℝ (b i) (b j)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact hsplit i j
    _ = _ := by simp [Finset.sum_add_distrib]
omit [FiniteDimensional ℝ E] in
theorem qq4347 (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ j, (a j j - eps * Fintype.card I) • rankOne ℝ (b j) (b j)) +
      (∑ j, ∑ i,
        (((eps + q5h a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
        ((eps - q5h a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [qq4344 b (q5h a) (qq4345 ha) eps]
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, b.sum_rankOne_eq_id,
    ← qq4346 b a]
  module
theorem qq4348 {a : I → I → ℝ} {lam eps : ℝ}
    (hdiag : ∀ i, lam ≤ a i i) (hsmall : ∀ i j, |q5h a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    (∀ i, lam / 2 ≤ a i i - eps * Fintype.card I) ∧
      (∀ i j, eps / 8 ≤ (eps + q5h a i j) / 4 ∧
        eps / 8 ≤ (eps - q5h a i j) / 4) := by
  constructor
  · intro i; linarith [hdiag i]
  · intro i j
    have h := abs_le.mp (hsmall i j)
    constructor <;> linarith [h.1, h.2]
end KAD
end
end
section
open Set InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def qeF (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : Set (E →L[ℝ] E) :=
  {A | ∀ i j, i ≠ j → |inner ℝ (b i) (A (b j))| < eps}
omit [FiniteDimensional ℝ E] in
theorem qq4349 (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : IsOpen (qeF b eps) := by
  have heq : qeF b eps =
      ⋂ i, ⋂ j, {A : E →L[ℝ] E | i ≠ j → |inner ℝ (b i) (A (b j))| < eps} := by
    ext A
    simp [qeF]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have hc : Continuous (fun A : E →L[ℝ] E ↦ inner ℝ (b i) (A (b j))) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    simpa only [ne_eq, hij, not_false_eq_true, true_implies] using
      isOpen_lt hc.abs (continuous_const : Continuous (fun _ : E →L[ℝ] E ↦ eps))
theorem qq4350 (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, A ∈ qeF b eps := by
  let b := hA.eigenvectorBasis rfl
  refine ⟨b, ?_⟩
  intro i j hij
  change |inner ℝ (b i) (A.toLinearMap (b j))| < eps
  have he : A.toLinearMap (b j) = (hA.eigenvalues rfl j : ℝ) • b j :=
    hA.apply_eigenvectorBasis rfl j
  rw [he, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, abs_zero]
  exact heps
theorem qq4351 {K : Set (E →L[ℝ] E)} (hK : IsCompact K)
    (hself : ∀ A ∈ K, A.toLinearMap.IsSymmetric) {eps : ℝ} (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A ∈ K, ∃ b ∈ bs, A ∈ qeF b eps := by
  classical
  obtain ⟨bs, hbs⟩ := hK.elim_finite_subcover (fun b ↦ qeF b eps)
    (fun b ↦ qq4349 b eps) (by
      intro A hAK
      obtain ⟨b, hb⟩ := qq4350 A (hself A hAK) heps
      exact mem_iUnion.mpr ⟨b, hb⟩)
  refine ⟨bs, ?_⟩
  intro A hAK
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hbs hAK)
  obtain ⟨hb, hAb⟩ := mem_iUnion.mp hb
  exact ⟨b, hb, hAb⟩
end KAD
end
end
section
open Set InnerProductSpace Metric
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qEI (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) {L : ℝ} (hL : 0 ≤ L)
    (hlo : ∀ x, 0 ≤ inner ℝ x (A x))
    (hhi : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) : ‖A‖ ≤ L := by
  rw [A.norm_eq_iSup_rayleighQuotient hA]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hL
  have hx0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  change |inner ℝ (A x) x / ‖x‖ ^ 2| ≤ L
  rw [← real_inner_comm (A x) x, abs_of_nonneg (div_nonneg (hlo x) (sq_nonneg _))]
  exact (div_le_iff₀ hx0).mpr (hhi x)
omit [FiniteDimensional ℝ E] in
theorem qq4352 :
    IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} := by
  change IsClosed {A : E →L[ℝ] E | ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_eq ((continuous_id.clm_apply continuous_const).inner continuous_const)
    (continuous_const.inner (continuous_id.clm_apply continuous_const))
theorem qq4353 (L : ℝ) :
    IsCompact (closedBall (0 : E →L[ℝ] E) L ∩
      {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric}) :=
  (isCompact_closedBall _ _).inter_right qq4352
theorem qq4354 {L eps : ℝ} (hL : 0 ≤ L) (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, 0 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ b ∈ bs, A ∈ qeF b eps := by
  obtain ⟨bs, hbs⟩ := qq4351 (qq4353 (E := E) L)
    (fun _ h ↦ h.2) heps
  refine ⟨bs, ?_⟩
  intro A hA hlo hhi
  apply hbs A
  exact ⟨by simpa using qEI A hA hL hlo hhi, hA⟩
end KAD
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qgb {n : ℕ}
    {r ψ F : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hF : Continuous F)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hpos : ∀ x, r x < 0 → (KAB.q8 (q4 KAF.q3 ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → KAB.qa n (q4 KAF.q3 ψ x) = F x) :
    ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 ψ x)).PosDef := by
  have hpsd := qED hr hreg hψ
    (fun x hx ↦ hpos x (q8Y hreg hx))
  have hclosed := qdl hr hreg
    (qcr KAF.q3 hψ) hF
    (fun x hx ↦ heq x (q8Y hreg hx))
  intro x hx
  apply qmg _ (hpsd x hx)
  rw [hclosed x hx]
  exact hFpos x hx
theorem qq4355 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ v : q0 n 4,
      c * ‖v‖ ^ 2 ≤ q2j A v ∧ q2j A v ≤ C * ‖v‖ ^ 2) :
    ‖qD A‖ ≤ C := by
  apply KAD.qEI _ (qmU A) hC
  · intro v
    rw [qeE]
    exact (mul_nonneg hc (sq_nonneg _)).trans (h v).1
  · intro v
    rw [qeE]
    exact (h v).2
end KAE
end
end
section
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace KAH
open KAE
theorem qq4356 {E F J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α N : ℝ}
    (hα : 0 ≤ α) (hN : 0 ≤ N) (f : J → E → F)
    (hf : ∀ i, ContDiff ℝ 2 (f i))
    (h₀ : ∀ i x, x ∈ K → ‖f i x‖ ≤ N)
    (h₁ : ∀ i x, x ∈ K → ‖fderiv ℝ (f i) x‖ ≤ N)
    (h₂ : ∀ i x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ N)
    (hh : ∀ i x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (f i)) x - fderiv ℝ (fderiv ℝ (f i)) y‖ ≤ N * (dist x y) ^ α) :
    ∃ Φ : J → q2 (F := F) hΩK α, ∀ i, ‖Φ i‖ ≤ N ∧
      (∀ x : K, KAH.q2.value (Φ i) x = f i x) ∧
      (∀ x : K, KAH.q2.qs (Φ i) x = fderiv ℝ (f i) x) ∧
      (∀ x : K, KAH.q2.qt (Φ i) x = fderiv ℝ (fderiv ℝ (f i)) x) := by
  let Φ := fun i ↦ KAH.q2.qbL hΩ hΩK hα (f i) (hf i) (h₀ i) (h₁ i) (h₂ i) (hh i)
  refine ⟨Φ, fun i ↦ ⟨?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  apply KAH.q2.q4S hα hN
  · intro x; exact h₀ i x x.property
  · intro x; exact h₁ i x x.property
  · intro x; exact h₂ i x x.property
  · intro x y; exact hh i x x.property y y.property
theorem qmV {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hK : KAE.q6 e b (fun x ↦ x ∈ K))
    (u : q2 (F := F) hΩK α) (f : E → F)
    (hf : KAE.q6 e b f) (hu : ∀ x : K, KAH.q2.value u x = f x) :
    KAE.q6 e b (qc (KAH.q2.value u)) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ K ↔ x ∈ K := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · change qc _ y = qc _ x
    rw [q1b _ (hy.mpr hx), q1b _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ K := fun h ↦ hx (hy.mp h)
    change qc _ y = qc _ x
    simp only [qc, KAE.q5y, dif_neg hx, dif_neg hy']
end KAH
end
end
section
open Filter Set Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq4364 {n : ℕ}
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : q0 n 4 → ℝ} {K : Set (q0 n 4)} {M : ℝ}
    (p : q0 n 4 → q0 n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiff ℝ 2 f) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (KAB.q8 (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < qM A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hf.continuous.continuousOn
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := qie p hr hrep hfp hyneg hmax
    obtain ⟨C, hAC, hCA⟩ := KAB.qae (A y) (hA y hyneg)
    have hnonpos := qpx C (hA y hyneg) hAC hCA
      (KAB.q58 (A y) (hA y hyneg)).le hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq4365 {n : ℕ}
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : q0 n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : q6 e lat r) (hfper : q6 e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (KAB.q8 (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ qM A f x)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply qq4364 (A := A)
      (q2A e lat)
      (q3Y e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.const_smul ε))
      (fun z hz ↦ q4F e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [qcq A hf hr]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
theorem qt9 {n : ℕ}
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : q0 n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : q6 e lat r) (hfper : q6 e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (KAB.q8 (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ qM A f x + c * qM A r x)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ B) :
    ∀ x, r x ≤ 0 → f x ≤ B - c * r x := by
  have hbound := qq4365 e lat hC hr (hf.add (hr.const_smul c))
    hrper (hfper.add (hrper.smul c)) hbounded hA
    (fun x hx ↦ by rw [qcq A hf hr]; exact hL x hx) hrL
    (fun x hx ↦ by simpa only [hx, smul_zero, add_zero] using hbd x hx)
  intro x hx
  have h := hbound x hx
  change f x + c * r x ≤ B at h
  linarith
theorem qEM {n : ℕ}
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : q0 n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : q6 e lat r) (hfper : q6 e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (KAB.q8 (A x)).PosDef)
    (hL : ∀ x, r x < 0 → |qM A f x| ≤ c * qM A r x)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    (hbd : ∀ x, r x = 0 → |f x| ≤ B) :
    ∀ x, r x ≤ 0 → |f x| ≤ B - c * r x := by
  have hp := qt9 e lat hC hr hf hrper hfper hbounded hA
    (fun x hx ↦ by have := (abs_le.mp (hL x hx)).1; linarith) hrL
    (fun x hx ↦ (le_abs_self _).trans (hbd x hx))
  have hm := qt9 e lat hC hr (hf.const_smul (-1 : ℝ))
    hrper (hfper.smul (-1)) hbounded hA
    (fun x hx ↦ by
      rw [qkT A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith) hrL
    (fun x hx ↦ by simpa using (neg_le_abs _).trans (hbd x hx))
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  change -1 * f x ≤ B - c * r x at hm'
  exact abs_le.mpr ⟨by linarith, hp'⟩
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq4366 {n : ℕ} (hn : 1 ≤ n)
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {ψ r F : q0 n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F {x | r x < 0})
    (hrper : q6 e lat r) (hψper : q6 e lat ψ)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (KAB.q8 (q4 KAF.q3 ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → KAB.qa n (q4 KAF.q3 ψ x) = F x)
    (v : q0 n 4) {m M r₀ L B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x, r x < 0 → m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x, r x < 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x, r x < 0 → |qe F v x| ≤ L)
    (hboundary : ∀ x, r x = 0 → |qe ψ v x| ≤ B) :
    ∀ x, r x ≤ 0 → |qe ψ v x| ≤
      B - (L / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoercive (x) (hx : r x < 0) :
      κ ≤ qM (q4 KAF.q3 ψ) r x := by
    apply qxt hn _ _ (hA x hx) hr₀
    · rw [heq x hx]; exact (hdataBounds x hx).1
    · rw [heq x hx]; exact (hdataBounds x hx).2
    · exact hconvex x hx
  apply qEM e lat hC hr
    (q29 hψ (by norm_num) v) hrper
    (hψper.fderiv.comp (fun D ↦ D v)) hbounded hA
  · intro x hx
    rw [qOb hψ
      (isOpen_lt hr.continuous continuous_const) hF heq v hx]
    calc
      |qe F v x| ≤ L := hdata x hx
      _ = (L / κ) * κ := (div_mul_cancel₀ L hκ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoercive x hx) (div_nonneg hL hκ.le)
  · exact fun x hx ↦ hκ.trans_le (hcoercive x hx)
  · exact hboundary
theorem qq4367 {n : ℕ} (hn : 1 ≤ n)
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {ψ r F : q0 n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hrper : q6 e lat r) (hψper : q6 e lat ψ)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (KAB.q8 (q4 KAF.q3 ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → KAB.qa n (q4 KAF.q3 ψ x) = F x)
    (v : q0 n 4) {m M r₀ L B : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x, r x < 0 → m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x, r x < 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x, r x < 0 →
      -L ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ x, r x = 0 →
      qe (qe ψ v) v x ≤ B) :
    ∀ x, r x ≤ 0 → qe (qe ψ v) v x ≤
      B - ((L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoercive (x) (hx : r x < 0) :
      κ ≤ qM (q4 KAF.q3 ψ) r x := by
    apply qxt hn _ _ (hA x hx) hr₀
    · rw [heq x hx]; exact (hdataBounds x hx).1
    · rw [heq x hx]; exact (hdataBounds x hx).2
    · exact hconvex x hx
  have hv3 : ContDiff ℝ 3 (qe ψ v) :=
    q29 hψ (by norm_num) v
  have hvper : q6 e lat (qe ψ v) :=
    hψper.fderiv.comp (fun D ↦ D v)
  apply qt9 e lat hC hr
    (q29 hv3 (by norm_num) v) hrper
    (hvper.fderiv.comp (fun D ↦ D v)) hbounded hA
  · intro x hx
    have hFx : 0 ≤ F x := (hm.trans_le (hdataBounds x hx).1).le
    have hprod := mul_le_mul_of_nonneg_left (hdata x hx) hFx
    have hLM := mul_le_mul_of_nonneg_left (hdataBounds x hx).2 hL
    have hsecond := qCj hψ
      (isOpen_lt hr.continuous continuous_const) hA heq v hx
    have hc := mul_le_mul_of_nonneg_left (hcoercive x hx)
      (div_nonneg (mul_nonneg hL hM) hκ.le)
    rw [div_mul_cancel₀ _ hκ.ne'] at hc
    change 0 ≤ _ + ((L * M) / κ) * _
    nlinarith
  · exact fun x hx ↦ hκ.trans_le (hcoercive x hx)
  · exact hboundary
end KAE
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qEN {n : ℕ} (hn : 1 ≤ n)
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ : q0 n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hconvex : ∀ x, r x < 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∀ {m U L : ℝ}, 0 < m → 0 ≤ U → 0 ≤ L →
    ∃ G : ℝ, 0 < G ∧ ∀ F : q0 n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → m ≤ F x) →
      (∀ x, r x ≤ 0 → F x ≤ U) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L) →
      ∀ u : q0 n 4 → ℝ, ContDiff ℝ 3 u →
      q6 e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        KAB.qa n (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G := by
  intro m U L hm hU hL
  obtain ⟨D₀, hD₀, hBD⟩ := q78 e lat hC hr.continuous hrper hbounded
    (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := q78 e lat hC hr.continuous hrper hbounded
    (hr.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hrper.fderiv
  obtain ⟨R, hR, hrR⟩ := q78 e lat hC hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let A := D₀ + B * Dᵣ
  let c := L / (r₀ * (m / (2 * (U ^ 2 + 1))))
  have hB : 0 ≤ B := hb.trans hbB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨A + c * R + D₀ + 1, by positivity, ?_⟩
  intro F hF hmin hFU hFL u hu huper huz hub hup hueq x hx
  have hbd (z) (hz : r z = 0) : ‖fderiv ℝ (fun w ↦ B₀ w + u w) z‖ ≤ A := by
    exact (qOj
      (hB₀.differentiable (by norm_num) z) (hu.differentiable (by norm_num) z)
      (hr.differentiable (by norm_num) z) (huz z hz) hz (hreg z hz)
      hb hbB hub (Eventually.of_forall (fun _ ht ↦ ht.le))).trans
        (add_le_add (hBD z hz.le) (mul_le_mul_of_nonneg_left (hrD z hz.le) hB))
  have hgrad : ‖fderiv ℝ (fun z ↦ B₀ z + u z) x‖ ≤ A - c * r x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have := mul_nonpos_of_nonneg_of_nonpos hc hx
      linarith)
    intro v
    have hd (z) (hz : r z < 0) : |qe F v z| ≤ L * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ F z) v).trans
        (mul_le_mul_of_nonneg_right (hFL z hz.le) (norm_nonneg v))
    have hbv (z) (hz : r z = 0) :
        |qe (fun w ↦ B₀ w + u w) v z| ≤ A * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun w ↦ B₀ w + u w) z) v).trans
        (mul_le_mul_of_nonneg_right (hbd z hz) (norm_nonneg v))
    have hv := qq4366 hn e lat hC (hB₀.add hu) hr
      (hF.differentiable (by norm_num)).differentiableOn hrper (hBper.add huper)
      hbounded hup hueq v hm hr₀ (mul_nonneg hL (norm_nonneg v))
      (fun z hz ↦ ⟨hmin z hz.le, hFU z hz.le⟩)
      hconvex hd hbv x hx
    change |qe (fun z ↦ B₀ z + u z) v x| ≤ _
    convert (preTransparency := .instances) hv using 1 ; dsimp [c] ; ring
  have hrx : -r x ≤ R := (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hsplit : fderiv ℝ u x = fderiv ℝ (fun z ↦ B₀ z + u z) x - fderiv ℝ B₀ x := by
    change fderiv ℝ u x = fderiv ℝ (B₀ + u) x - fderiv ℝ B₀ x
    rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
    abel
  rw [hsplit]
  have hnorm := (norm_sub_le (fderiv ℝ (fun z ↦ B₀ z + u z) x) (fderiv ℝ B₀ x)).trans
    (add_le_add hgrad (hBD x hx))
  nlinarith [mul_le_mul_of_nonneg_left hrx hc]
end KAE
end
end
section
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
noncomputable section
namespace KAE
open KAF KAB
theorem qjk {n s : ℕ} (ν : q0 n s) (i : Fin n × Fin s) :
    ⟪ν, qd i⟫_ℝ = ν i := by
  simp [qd, EuclideanSpace.inner_single_right]
def qdm {n s : ℕ} (ψ : q0 n s → ℝ)
    (x ν : q0 n s) : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun i j ↦ qT ψ x i j - fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j
theorem qq4368 {n s : ℕ} {ψ : q0 n s → ℝ}
    {x : q0 n s} (hψ : ContDiffAt ℝ 2 ψ x) (ν : q0 n s) :
    (qdm ψ x ν).IsSymm := by
  have hH := qbl hψ
  apply Matrix.ext
  intro i j
  have hij := congrFun (congrFun hH i) j
  change qT ψ x j i = qT ψ x i j at hij
  change qT ψ x j i - _ * ν j * ν i = qT ψ x i j - _ * ν i * ν j
  rw [hij]
  ring
theorem qq4369 {n s : ℕ} (e : Fin s → Q)
    (ψ : q0 n s → ℝ) (x ν : q0 n s) :
    q4 e ψ x = KAF.qW e (qdm ψ x ν) +
      fderiv ℝ (fderiv ℝ ψ) x ν ν • KAF.outer (KAF.qZ e ν) := by
  have heq : qT ψ x = qdm ψ x ν +
      fderiv ℝ (fderiv ℝ ψ) x ν ν • (Matrix.of (fun i j ↦ ν i * ν j)) := by
    apply Matrix.ext
    intro i j
    simp only [qdm, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  rw [q4, heq, KAF.qbk, KAF.q9b]
  change KAF.qW e (qdm ψ x ν) +
    fderiv ℝ (fderiv ℝ ψ) x ν ν • KAF.qW e (fun i j ↦ ν i * ν j) = _
  rw [KAF.qdU]
theorem qq4370 {n s : ℕ} {ψ : q0 n s → ℝ}
    {x ν : q0 n s} (hψ : ContDiffAt ℝ 2 ψ x) (hν : ‖ν‖ = 1)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
      |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) :
    ‖qdm ψ x ν‖ ≤ 4 * T + 4 * M := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  have h := qsb (fderiv ℝ (fderiv ℝ ψ) x) hν
    (le_of_eq (qaI i)) (le_of_eq (qaI j))
    (hψ.isSymmSndFDerivAt (by norm_num)).eq hT hM ht hm
  simpa only [qdm, qT, Real.norm_eq_abs, qjk] using h
theorem qq4371 {n : ℕ} (ν z : Fin n → Q)
    (h : q1o ν z = 0) : qC (KAF.outer ν) z = 0 := by
  change qC (Matrix.of (fun i j ↦ ν i * star (ν j))) z = 0
  rw [qpD]
  change (∑ i, star (z i) * ν i) * q1o ν z = 0
  rw [h, mul_zero]
theorem qq4372 (n : ℕ) (T M c F : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : q0 (n + 1) 4 → ℝ)
      (x ν : q0 (n + 1) 4),
      ContDiffAt ℝ 2 ψ x → ‖ν‖ = 1 →
      (∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
        |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖) →
      (∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) →
      (∀ z, q1o (KAF.qZ KAF.q3 ν) z = 0 →
        c * (qC 1 z).re ≤ (qC (q4 KAF.q3 ψ x) z).re) →
      |KAB.qa (n + 1) (q4 KAF.q3 ψ x)| ≤ F →
      |fderiv ℝ (fderiv ℝ ψ) x ν ν| ≤ C := by
  let K := qiH (n := n + 1) KAF.q3 * (4 * T + 4 * M)
  let L := ‖qiI (n := n + 1) KAF.q3‖
  obtain ⟨C, hC, hbound⟩ := qq4335 n K L c F hc
  refine ⟨C, hC, ?_⟩
  intro ψ x ν hψ hν ht hm htq hdet
  let A := KAF.qW KAF.q3 (qdm ψ x ν)
  let g := KAF.qZ KAF.q3 ν
  have hA : ‖A‖ ≤ K := (qCo KAF.q3 _).trans
    (mul_le_mul_of_nonneg_left (qq4370 hψ hν hT hM ht hm)
      (qsc KAF.q3))
  have hg : ‖g‖ ≤ L := by simpa only [g, L, hν, mul_one] using qq3993 KAF.q3 ν
  have hAH : A.IsHermitian := KAF.qh8 KAF.q3 _ (qq4368 hψ ν)
  have hunit : q1o g g = 1 := by
    simpa only [g, hν, one_pow, one_smul] using qCm ν
  have hsplit := qq4369 KAF.q3 ψ x ν
  have hcoercive : ∀ z, q1o g z = 0 →
      c * (qC 1 z).re ≤ (qC A z).re := by
    intro z hz
    have h := htq z hz
    rw [hsplit, qf9, qkZ,
      qq4371 _ _ hz, smul_zero, add_zero] at h
    exact h
  apply hbound A g _ hA hg hAH hunit hcoercive
  simpa only [A, g, ← hsplit] using hdet
end KAE
end
end
section
open Filter
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
namespace KAE
open KAF KAB
theorem qEO {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q) (z : Fin n → Q) :
    qC (A - B) z = qC A z - qC B z := by
  simp only [qC, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
theorem qq4373 {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (_ : A.IsHermitian) (r : ℝ)
    (hshift : (KAB.q8 (A - r • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef)
    (z : Fin n → Q) : r * (qC 1 z).re ≤ (qC A z).re := by
  have hH : (A - r • (1 : Matrix (Fin n) (Fin n) Q)).IsHermitian :=
    KAB.q51 hshift.isHermitian
  have h := (KAB.q6j hH).mp hshift z
  rw [qEO, qkZ] at h
  change 0 ≤ (qC A z).re - r * (qC 1 z).re at h
  linarith
theorem qq4374 {n s : ℕ} (e : Fin s → Q)
    {r : q0 n s → ℝ} {x ν : q0 n s} {k : ℝ}
    (h : fderiv ℝ r x = k • innerSL ℝ ν) :
    q1g e r x = k • KAF.qZ e ν := by
  funext a
  simp only [q1g, KAF.qZ, q5I, h, smul_apply,
    innerSL_apply_apply, qjk, Pi.smul_apply, Finset.smul_sum,
    smul_smul, smul_eq_mul]
theorem qq4375 {n : ℕ} (a : ℝ) (u v : Fin n → Q) :
    q1o (a • u) v = a • q1o u v := by
  simp [q1o, Finset.smul_sum]
theorem qq4376 {n : ℕ}
    {B₀ r u : q0 n 4 → ℝ} {x ν : q0 n 4}
    {a b r₀ k : ℝ} (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (hrne : fderiv ℝ r x ≠ 0) (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hnormal : fderiv ℝ r x = k • innerSL ℝ ν)
    (hb : 0 ≤ b) (hba : b ≤ a) (hr₀ : 0 ≤ r₀)
    (hbase : (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hconvex : (KAB.q8 (q4 KAF.q3 r x - r₀ •
      (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef)
    (z : Fin n → Q) (hz : q1o (KAF.qZ KAF.q3 ν) z = 0) :
    (b * r₀) * (qC 1 z).re ≤
      (qC (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) z).re := by
  have hz' : q1o (q1g KAF.q3 r x) z = 0 := by
    rw [qq4374 KAF.q3 hnormal, qq4375, hz, smul_zero]
  have htan := qOv KAF.q3 hr hu hrne hzero hfactor z hz'
  have hR := qq4373 (q4 KAF.q3 r x)
    (q4r KAF.q3 hr.contDiffAt) r₀ hconvex z
  have hB := (KAB.q6j
    (q4r KAF.q3 hB₀.contDiffAt)).mp hbase z
  have hI : 0 ≤ (qC (1 : Matrix (Fin n) (Fin n) Q) z).re := by
    apply (KAB.q6j Matrix.isHermitian_one).mp
    · rw [KAB.q5Z]
      exact Matrix.PosSemidef.one
  have heq : q4 KAF.q3 (fun y ↦ B₀ y + u y) x =
      q4 KAF.q3 B₀ x + q4 KAF.q3 u x := by
    simpa only [one_smul] using q5J KAF.q3 hB₀ hu 1 x
  rw [heq, qf9, htan]
  change b * r₀ * (qC 1 z).re ≤
    (qC (q4 KAF.q3 B₀ x) z).re +
      a * (qC (q4 KAF.q3 r x) z).re
  have ha : 0 ≤ a := hb.trans hba
  have h1 := mul_le_mul_of_nonneg_left hR ha
  have h2 := mul_le_mul_of_nonneg_right hba (mul_nonneg hr₀ hI)
  nlinarith
end KAE
end
end
section
open Filter
open scoped Topology
noncomputable section
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qgd {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (fun y ↦ f y + g y) = fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    funext y
    exact fderiv_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [heq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
theorem qge (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    |H v w| ≤ ‖H‖ * ‖v‖ * ‖w‖ := by
  calc
    |H v w| = ‖H v w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖H v‖ * ‖w‖ := (H v).le_opNorm w
    _ ≤ (‖H‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg w)
theorem qq4377 [CompleteSpace E]
    {B₀ r u : E → ℝ} {x v w : E} {a A : ℝ}
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (hrne : fderiv ℝ r x ≠ 0) (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (ha : 0 ≤ a) (haA : a ≤ A) (hv : fderiv ℝ r x v = 0) (hw : fderiv ℝ r x w = 0) :
    |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v w| ≤
      (‖fderiv ℝ (fderiv ℝ B₀) x‖ + A * ‖fderiv ℝ (fderiv ℝ r) x‖) * ‖v‖ * ‖w‖ := by
  rw [qgd hB₀ hu]
  simp only [add_apply]
  rw [qkY hr hu hrne hzero hfactor hv hw]
  calc
    |fderiv ℝ (fderiv ℝ B₀) x v w + a * fderiv ℝ (fderiv ℝ r) x v w| ≤
        |fderiv ℝ (fderiv ℝ B₀) x v w| + |a * fderiv ℝ (fderiv ℝ r) x v w| := abs_add_le _ _
    _ = |fderiv ℝ (fderiv ℝ B₀) x v w| + a * |fderiv ℝ (fderiv ℝ r) x v w| := by
      rw [abs_mul, abs_of_nonneg ha]
    _ ≤ ‖fderiv ℝ (fderiv ℝ B₀) x‖ * ‖v‖ * ‖w‖ +
        a * (‖fderiv ℝ (fderiv ℝ r) x‖ * ‖v‖ * ‖w‖) :=
      add_le_add (qge _ v w) (mul_le_mul_of_nonneg_left (qge _ v w) ha)
    _ ≤ ‖fderiv ℝ (fderiv ℝ B₀) x‖ * ‖v‖ * ‖w‖ +
        A * (‖fderiv ℝ (fderiv ℝ r) x‖ * ‖v‖ * ‖w‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right haA (by positivity))
    _ = _ := by ring
end KAE
end
end
section
open scoped Topology InnerProductSpace Matrix
noncomputable section
namespace KAE
open KAF
def q3A {n : ℕ} (g : q0 n 4 →L[ℝ] ℝ) : q0 n 4 :=
  ‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (q0 n 4)).symm g
theorem qjl {n : ℕ} {g : q0 n 4 →L[ℝ] ℝ} (hg : g ≠ 0) :
    ‖q3A g‖ = 1 := by
  simp only [q3A, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    LinearIsometryEquiv.norm_map]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)
theorem qmW {n : ℕ} {g : q0 n 4 →L[ℝ] ℝ} (hg : g ≠ 0) :
    g = ‖g‖ • innerSL ℝ (q3A g) := by
  ext w
  simp only [q3A, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  exact InnerProductSpace.toDual_symm_apply.symm
def qbR {n : ℕ} (g : q0 n 4 →L[ℝ] ℝ)
    (H : q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ)
    (e : q0 n 4) : q0 n 4 :=
  ‖g‖⁻¹ • qd2 (q3A g)
    ((InnerProductSpace.toDual ℝ (q0 n 4)).symm (H.flip e))
def qbS {n : ℕ} (g : q0 n 4 →L[ℝ] ℝ)
    (H : q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ)
    (e : q0 n 4) : Matrix (Fin n) (Fin n) Q :=
  qcs (KAF.qZ KAF.q3 (q3A g))
    (KAF.qZ KAF.q3 (qbR g H e))
theorem qEP {n : ℕ} {g : q0 n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ)
    (e : q0 n 4) : ⟪q3A g, qbR g H e⟫_ℝ = 0 := by
  simp only [qbR, real_inner_smul_right,
    qsa (qjl hg), mul_zero]
theorem qEQ {n : ℕ} {g : q0 n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ)
    (e : q0 n 4) :
    (qbS g H e)ᴴ = -qbS g H e ∧
      q17 (q31 (qbS g H e)) (q3A g) =
        qbR g H e := by
  have ht : (q1o (KAF.qZ KAF.q3 (q3A g))
      (KAF.qZ KAF.q3 (qbR g H e))).re = 0 := by
    rw [qs9, qEP hg]
  have hu : q1o (KAF.qZ KAF.q3 (q3A g))
      (KAF.qZ KAF.q3 (q3A g)) = 1 := by
    rw [qCm, qjl hg]
    simp
  refine ⟨qP1 _ _ ht, ?_⟩
  have hh : KAF.qZ KAF.q3
      (q17 (q31 (qbS g H e)) (q3A g)) =
      KAF.qZ KAF.q3 (qbR g H e) := by
    rw [qq3991]
    exact qP2 _ _ hu ht
  have heq := KAF.qkB hh
  ext i
  exact congrFun heq i
theorem qER {n : ℕ} {g : q0 n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ)
    (e : q0 n 4) :
    g (q17 (q31 (qbS g H e)) (q3A g)) = 0 ∧
    ∀ w, g w = 0 → g (q17 (q31 (qbS g H e)) w) + H w e = 0 := by
  obtain ⟨hskew, hact⟩ := qEQ hg H e
  have hgval (w) : g w = ‖g‖ * ⟪q3A g, w⟫_ℝ := by
    conv_lhs => rw [qmW hg]
    rfl
  constructor
  · rw [hact, hgval, qEP hg, mul_zero]
  intro w hw
  have hwν : ⟪q3A g, w⟫_ℝ = 0 := by
    exact (mul_eq_zero.mp ((hgval w).symm.trans hw)).resolve_left (norm_ne_zero_iff.mpr hg)
  have hvw : ⟪qbR g H e, w⟫_ℝ = ‖g‖⁻¹ * H w e := by
    simp only [qbR, qd2, real_inner_smul_left,
      inner_sub_left, hwν, mul_zero, sub_zero, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.flip_apply]
  rw [hgval, qq3992 (qq3988 hskew), hact, hvw]
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  ring
section Continuity
variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}
theorem qta {g : X → q0 n 4 →L[ℝ] ℝ}
    (hg : ContinuousAt g x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ q3A (g y)) x := by
  exact (hg.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    ((InnerProductSpace.toDual ℝ (q0 n 4)).symm.continuous.continuousAt.comp hg)
theorem qq4378 {g : X → q0 n 4 →L[ℝ] ℝ}
    {H : X → q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ}
    {e : X → q0 n 4} (hg : ContinuousAt g x) (hH : ContinuousAt H x)
    (he : ContinuousAt e x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ qbR (g y) (H y) (e y)) x := by
  have hν := qta hg hne
  have hf : ContinuousAt (fun y ↦ (H y).flip (e y)) x :=
    ((ContinuousLinearMap.flipₗᵢ ℝ (q0 n 4) (q0 n 4) ℝ).continuous.continuousAt.comp hH).clm_apply he
  have hz := (InnerProductSpace.toDual ℝ (q0 n 4)).symm.continuous.continuousAt.comp hf
  exact (hg.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    (hz.sub ((hν.inner (𝕜 := ℝ) hz).smul hν))
theorem qq4379 {ν v : X → Fin n → Q}
    (hν : ContinuousAt ν x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y ↦ qcs (ν y) (v y)) x := by
  have hp : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ q1o p.1 p.2) :=
    qt5 continuous_fst continuous_snd
  have hc : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ qcs p.1 p.2) := by
    have hνi (i : Fin n) : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hvi (i : Fin n) : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ p.2 i) :=
      (continuous_apply i).comp continuous_snd
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (((hvi i).mul (hνi j).star).sub ((hνi i).mul (hvi j).star)).sub
      (((hνi i).mul hp).mul (hνi j).star)
  exact hc.continuousAt.comp (f := fun y ↦ (ν y, v y)) (hν.prodMk hv)
theorem qq4380 {g : X → q0 n 4 →L[ℝ] ℝ}
    {H : X → q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ}
    {e : X → q0 n 4} (hg : ContinuousAt g x) (hH : ContinuousAt H x)
    (he : ContinuousAt e x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ qbS (g y) (H y) (e y)) x := by
  apply qq4379
  · exact (qiI KAF.q3).continuous.continuousAt.comp
      (qta hg hne)
  · exact (qiI KAF.q3).continuous.continuousAt.comp
      (qq4378 hg hH he hne)
end Continuity
theorem qES {P : Type*} [TopologicalSpace P] {n : ℕ}
    {r : q0 n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    {z e : P → q0 n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    Continuous (fun p ↦ qbS (fderiv ℝ r (z p))
      (fderiv ℝ (fderiv ℝ r) (z p)) (e p)) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ r)) :=
    (hD.fderiv_right (m := 0) (by norm_num)).continuous
  rw [continuous_iff_continuousAt]
  intro p
  exact qq4380 (hD.continuous.comp hz).continuousAt
    (hD2.comp hz).continuousAt he.continuousAt (hreg p)
end KAE
end
end
section
open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF
theorem qtb {n : ℕ} :
    Continuous (q17 (ι := Fin n × Fin 4)) :=
  (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
theorem qtc {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} (hA : Continuous A) :
    Continuous (fun x ↦ q31 (A x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply Quaternion.continuous_re.comp
  exact (continuous_const.mul ((continuous_apply j.1).comp
    ((continuous_apply i.1).comp hA))).mul continuous_const
section Family
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qET {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    {e z v w : X → E} {A : X → E →L[ℝ] E}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z)
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (q1s f (e x) (A x)))
      (z x) (v x) (w x)) := by
  have hD2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hD3 : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) :=
    (hD2.fderiv_right (m := 0) (by norm_num)).continuous
  simp_rw [qpM hf]
  exact (((hD3.comp hz).clm_apply hv).clm_apply hw).clm_apply (he.add (hA.clm_apply hz)) |>.add
    (((hD2.continuous.comp hz).clm_apply hv).clm_apply (hA.clm_apply hw)) |>.add
    (((hD2.continuous.comp hz).clm_apply hw).clm_apply (hA.clm_apply hv))
end Family
theorem qq4381
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : q0 n 4 → ℝ} (hf : ContDiff ℝ 3 f)
    {e z : X → q0 n 4}
    {A : X → q0 n 4 →L[ℝ] q0 n 4}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ q4 KAF.q3 (q1s f (e x) (A x)) (z x)) := by
  apply (qd3 KAF.q3).continuous.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact qET hf he hA hz continuous_const continuous_const
theorem qq4382
    {X : Type*} [TopologicalSpace X] {n s : ℕ}
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 3 f)
    {e z : X → q0 n s}
    {A : X → q0 n s →L[ℝ] q0 n s}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ qT (q1s f (e x) (A x)) (z x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact qET hf he hA hz continuous_const continuous_const
theorem qq4383
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n s : ℕ}
    {f : q0 n s → ℝ} (hf : ContDiff ℝ 3 f)
    {e : P → q0 n s} {A : P → q0 n s →L[ℝ] q0 n s}
    (he : Continuous e) (hA : Continuous A)
    {S : Set (q0 n s)} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x, x ∈ S →
      ‖fderiv ℝ (fderiv ℝ (q1s f (e p) (A p))) x‖ ≤ C := by
  have hc : Continuous (fun z : q0 n s × P ↦
      ‖qT (q1s f (e z.2) (A z.2)) z.1‖) :=
    (qq4382 hf (he.comp continuous_snd)
      (hA.comp continuous_snd) continuous_fst).norm
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set P))).bddAbove_image hc.continuousOn
  let B := max D 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(Fintype.card (Fin n × Fin s) : ℝ) ^ 2 * B + 1, by positivity, ?_⟩
  intro p x hx
  have hbound : ‖qT (q1s f (e p) (A p)) x‖ ≤ B := by
    have h := hD (mem_image_of_mem _ (show (x, p) ∈ S ×ˢ (univ : Set P) from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [B]; linarith [le_max_left D 0])
  have helem := (Matrix.norm_le_iff hB.le).mp hbound
  have hnorm := qs8 (q1s f (e p) (A p)) x hB.le
    (by simpa only [Real.norm_eq_abs] using helem)
  linarith
theorem qEU
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : P → E} {A : P → E →L[ℝ] E} (he : Continuous e) (hA : Continuous A)
    {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ∀ G : ℝ, 0 ≤ G →
      (∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ G) → ∀ p x, x ∈ S →
        |q1s u (e p) (A p) x| ≤ G * C := by
  have hc : Continuous (fun z : E × P ↦ ‖e z.2 + A z.2 z.1‖) :=
    ((he.comp continuous_snd).add ((hA.comp continuous_snd).clm_apply continuous_fst)).norm
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set P))).bddAbove_image hc.continuousOn
  let C := max D 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u G hG hgrad p x hx
  have hfield : ‖e p + A p x‖ ≤ C := by
    have h := hD (mem_image_of_mem _ (show (x, p) ∈ S ×ˢ (univ : Set P) from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [C]; linarith [le_max_left D 0])
  calc
    |q1s u (e p) (A p) x| = ‖fderiv ℝ u x (e p + A p x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖e p + A p x‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ G * C := mul_le_mul (hgrad x hx) hfield (norm_nonneg _) hG
end KAE
end
end
section
open Set Filter Metric
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
namespace KAE
open KAF KAB
def qEV {n : ℕ} (r : q0 n 4 → ℝ)
    (x e : q0 n 4) : Matrix (Fin n) (Fin n) Q :=
  qbS (fderiv ℝ r x) (fderiv ℝ (fderiv ℝ r) x) e
def qeG {n : ℕ} (r : q0 n 4 → ℝ)
    (x e : q0 n 4) : q0 n 4 →L[ℝ] q0 n 4 :=
  q17 (q31 (qEV r x e))
def qaV {n : ℕ} (r : q0 n 4 → ℝ)
    (x e : q0 n 4) : q0 n 4 :=
  e - qeG r x e x
def qmX {n : ℕ} (r : q0 n 4 → ℝ)
    (x e : q0 n 4) : ℝ :=
  fderiv ℝ (fderiv ℝ r) x (q3A (fderiv ℝ r x)) e / ‖fderiv ℝ r x‖
theorem qq4384 {n : ℕ} {r : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) {x : q0 n 4} (hg : fderiv ℝ r x ≠ 0)
    (e : q0 n 4) :
    fderiv ℝ (q1s r (qaV r x e) (qeG r x e)) x =
      qmX r x e • fderiv ℝ r x := by
  let g := fderiv ℝ r x
  let H := fderiv ℝ (fderiv ℝ r) x
  let A := qeG r x e
  let f := q1s r (qaV r x e) A
  have hd (w) : fderiv ℝ f x w = g (A w) + H w e := by
    simpa only [f, A, qaV, qe, sub_add_cancel] using
      qpL hr (qaV r x e) A w x
  have hj := qER hg H e
  have hker : ∀ w, g w = 0 → fderiv ℝ f x w = 0 := by
    intro w hw
    rw [hd]
    exact hj.2 w hw
  obtain ⟨a, ha⟩ := qpA (fderiv ℝ f x) g hg hker
  have hv : g (q3A g) = ‖g‖ := by
    have hv' := congrArg (fun l : q0 n 4 →L[ℝ] ℝ ↦ l (q3A g))
      (qmW (g := g) hg)
    simpa [innerSL_apply_apply, qjl (g := g) hg] using hv'
  have heval := congrArg (fun l : q0 n 4 →L[ℝ] ℝ ↦ l (q3A g)) ha
  rw [hd] at heval
  change g (A (q3A g)) + H (q3A g) e = a * g (q3A g) at heval
  have hnormal : g (A (q3A g)) = 0 := hj.1
  rw [hnormal, zero_add, hv] at heval
  have haeq : a = qmX r x e :=
    (eq_div_iff (norm_ne_zero_iff.mpr hg)).mpr heval.symm
  exact ha.trans (by rw [haeq])
end KAE
end
end
section
open Set Metric
noncomputable section
namespace KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qq4385 {f : E → F} (hf : ContDiff ℝ 2 f)
    {x : E} (hfx : f x = 0) (hDx : fderiv ℝ f x = 0) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C) :
    ∀ y ∈ closedBall x R, ‖f y‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hx : x ∈ closedBall x R := mem_closedBall_self hR
  have hgrad : ∀ y ∈ closedBall x R, ‖fderiv ℝ f y‖ ≤ C * ‖y - x‖ := by
    intro y hy
    simpa only [hDx, sub_zero] using
      (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdDf z) hbound hx hy
  intro y hy
  have hyR : ‖y - x‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hgrad' : ∀ z ∈ closedBall x ‖y - x‖, ‖fderiv ℝ f z‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have hzy : ‖z - x‖ ≤ ‖y - x‖ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hzR : z ∈ closedBall x R := by simpa only [mem_closedBall, dist_eq_norm] using hzy.trans hyR
    exact (hgrad z hzR).trans (mul_le_mul_of_nonneg_left hzy hC)
  have hx' : x ∈ closedBall x ‖y - x‖ := mem_closedBall_self (norm_nonneg _)
  have hy' : y ∈ closedBall x ‖y - x‖ := by simp [mem_closedBall, dist_eq_norm]
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdf z) hgrad' hx' hy'
  simpa only [hfx, sub_zero, pow_two, mul_assoc] using h
theorem qtd {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ a • f y)) x = a • fderiv ℝ (fderiv ℝ f) x := by
  have hD : fderiv ℝ (fun y ↦ a • f y) = fun y ↦ a • fderiv ℝ f y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.const_smul a).fderiv
  rw [hD]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) x).hasFDerivAt.const_smul a).fderiv
theorem qq4386 {f r : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hr : ContDiff ℝ 2 r) {x : E} {a A C D R : ℝ}
    (hfx : f x = 0) (hrx : r x = 0) (hDx : fderiv ℝ f x = a • fderiv ℝ r x)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (ha : |a| ≤ A)
    (hfbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C)
    (hrbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ r) y‖ ≤ D) :
    ∀ y ∈ closedBall x R, r y = 0 → |f y| ≤ (C + A * D) * ‖y - x‖ ^ 2 := by
  let g : E → ℝ := fun y ↦ f y + (-a) • r y
  have hg : ContDiff ℝ 2 g := hf.add (hr.const_smul (-a))
  have hgx : g x = 0 := by simp [g, hfx, hrx]
  have hDgx : fderiv ℝ g x = 0 := by
    have hd : fderiv ℝ g x = fderiv ℝ f x + (-a) • fderiv ℝ r x :=
      ((hf.differentiable (by norm_num) x).hasFDerivAt.add
        ((hr.differentiable (by norm_num) x).hasFDerivAt.const_smul (-a))).fderiv
    rw [hd, hDx]
    simp
  have hgbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C + A * D := by
    intro y hy
    change ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y + (-a) • r y)) y‖ ≤ _
    rw [qgd hf (hr.const_smul (-a)), qtd hr]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ + ‖(-a) • fderiv ℝ (fderiv ℝ r) y‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ + |a| * ‖fderiv ℝ (fderiv ℝ r) y‖ := by
        apply add_le_add le_rfl
        simpa only [Real.norm_eq_abs, abs_neg] using
          ContinuousLinearMap.opNorm_smul_le (-a) (fderiv ℝ (fderiv ℝ r) y)
      _ ≤ C + A * D := add_le_add (hfbound y hy)
        (mul_le_mul ha (hrbound y hy) (ContinuousLinearMap.opNorm_nonneg _) hA)
  intro y hy hry
  have h := qq4385 hg hgx hDgx (by positivity) hR hgbound y hy
  simpa only [g, hry, smul_zero, add_zero, Real.norm_eq_abs] using h
end KAE
end
end
section
open Set Metric
open scoped Topology
noncomputable section
namespace KAE
open KAF
theorem qq4387 {P : Type*} [TopologicalSpace P] {n : ℕ}
    {r : q0 n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    {z e : P → q0 n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    Continuous (fun p ↦ qmX r (z p) (e p)) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ r)) :=
    (hD.fderiv_right (m := 0) (by norm_num)).continuous
  have hν : Continuous (fun p ↦ q3A (fderiv ℝ r (z p))) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact qta (hD.continuous.comp hz).continuousAt (hreg p)
  exact (((hD2.comp hz).clm_apply hν).clm_apply he).div (hD.continuous.comp hz).norm
    (fun p ↦ norm_ne_zero_iff.mpr (hreg p))
theorem qq4388
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ}
    {r : q0 n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    {z e : P → q0 n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, r (z p) = 0 → fderiv ℝ r (z p) (e p) = 0 →
      ∀ y, ‖y - z p‖ ≤ 1 → r y = 0 →
        |q1s r (qaV r (z p) (e p))
          (qeG r (z p) (e p)) y| ≤ C * ‖y - z p‖ ^ 2 := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hRot := qES hr2 hz he hreg
  have hA : Continuous (fun p ↦ qeG r (z p) (e p)) :=
    qtb.comp (qtc hRot)
  have htrans : Continuous (fun p ↦ qaV r (z p) (e p)) :=
    he.sub (hA.clm_apply hz)
  obtain ⟨R₀, hR₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hz.norm.continuousOn
  let R := max R₀ 0 + 2
  let W := closedBall (0 : q0 n 4) R
  have hW : IsCompact W := isCompact_closedBall _ _
  have hball : ∀ p, closedBall (z p) 1 ⊆ W := by
    intro p y hy
    have hzR : ‖z p‖ ≤ R₀ := hR₀ (mem_image_of_mem _ (mem_univ p))
    have hyz : ‖y - z p‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hn : ‖y‖ ≤ ‖y - z p‖ + ‖z p‖ := by simpa only [sub_add_cancel] using norm_add_le (y - z p) (z p)
    change dist y 0 ≤ R
    rw [dist_zero_right]
    dsimp [R]
    linarith [le_max_left R₀ 0]
  obtain ⟨D, hD, hDf⟩ := qq4383 hr htrans hA hW
  have hD2 : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ r) x‖) :=
    (((hr2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous).norm
  obtain ⟨B₀, hB₀⟩ := hW.bddAbove_image hD2.continuousOn
  let B := max B₀ 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hDr : ∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ r) y‖ ≤ B := by
    intro y hy
    have h := hB₀ (mem_image_of_mem _ hy)
    exact h.trans (by dsimp [B]; linarith [le_max_left B₀ 0])
  have hfac := qq4387 hr2 hz he hreg
  obtain ⟨L₀, hL₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hfac.abs.continuousOn
  let L := max L₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hfactor : ∀ p, |qmX r (z p) (e p)| ≤ L := by
    intro p
    have h := hL₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [L]; linarith [le_max_left L₀ 0])
  refine ⟨D + L * B, by positivity, ?_⟩
  intro p hrp hep y hy hry
  have hfx : q1s r (qaV r (z p) (e p))
      (qeG r (z p) (e p)) (z p) = 0 := by
    simpa only [q1s, qaV, sub_add_cancel] using hep
  apply qq4386
    (qdZ hr (by norm_num) _ _) hr2 hfx hrp
    (qq4384 hr2 (hreg p) (e p)) hL.le hD.le hB.le (by norm_num)
    (hfactor p) (fun t ht ↦ hDf p t (hball p ht)) (fun t ht ↦ hDr t (hball p ht)) y
    (by simpa only [mem_closedBall, dist_eq_norm] using hy) hry
end KAE
end
end
section
open Set Filter Metric
open scoped Topology ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qte {n : ℕ} (r : q0 n 4 → ℝ)
    (a : q0 n 4) {R : ℝ} {y : q0 n 4}
    (hy : y ∈ interior (q5f (fun z ↦ r (a + z)) R)) :
    a + y ∈ interior {z | r z ≤ 0} := by
  have hsub : q5f (fun z ↦ r (a + z)) R ⊆
      (fun z ↦ a + z) ⁻¹' {z | r z ≤ 0} := fun _ h ↦ h.1
  exact (Homeomorph.addLeft a).isOpenMap.interior_preimage_subset_preimage_interior
    (interior_mono hsub hy)
theorem qq4389 {n : ℕ} (hn : 1 ≤ n)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {u r : q0 n 4 → ℝ} {x e v : q0 n 4}
    {B : q0 n 4 →L[ℝ] q0 n 4} {a C D F r₀ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hu : ContDiff ℝ 3 u) (hr : ContDiff ℝ 2 r) (hrx : r x = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (he : fderiv ℝ r x e = 0) (hBv : fderiv ℝ r x (B v) = 0)
    (hinward : fderiv ℝ r x v < 0)
    (hA : ∀ y ∈ interior {z | r z ≤ 0}, (KAB.q8 (A y)).PosDef)
    (hconvex : ∀ y ∈ interior {z | r z ≤ 0},
      (KAB.q8 (q4 KAF.q3 r y - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ y ∈ interior {z | r z ≤ 0}, ‖y - x‖ ≤ 1 →
      |qM A (q1s u (e - B x) B) y| ≤ F * KAB.qr n (A y) 1)
    (hlevel : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |q1s u (e - B x) B y| ≤ C * ‖y - x‖ ^ 2)
    (hsize : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → |q1s u (e - B x) B y| ≤ D) :
    |fderiv ℝ (fderiv ℝ u) x v e| ≤ -((F + 8 * (C + D)) / r₀) * fderiv ℝ r x v := by
  let ut := fun y ↦ u (x + y)
  let rt := fun y ↦ r (x + y)
  let At := fun y ↦ A (x + y)
  have hut : ContDiff ℝ 3 ut := hu.comp (contDiff_const.add contDiff_id)
  have hrt : ContDiff ℝ 2 rt := hr.comp (contDiff_const.add contDiff_id)
  have hrt0 : rt 0 = 0 := by simpa [rt] using hrx
  have hfac : fderiv ℝ ut 0 = a • fderiv ℝ rt 0 := by
    simpa only [ut, rt, fderiv_comp_add_left, add_zero] using hfactor
  have het : fderiv ℝ rt 0 e = 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using he
  have hBvt : fderiv ℝ rt 0 (B v) = 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using hBv
  have hint : fderiv ℝ rt 0 v < 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using hinward
  have hXt : q1s ut e B = fun y ↦ q1s u (e - B x) B (x + y) := by
    funext y
    exact qY9 u x e y B
  have h := qY8 hn (A := At) (R := 1) (by norm_num) hC hD hF hr₀
    hut hrt hrt0 hfac het hBvt hint
    (fun y hy ↦ hA (x + y) (qte r x hy))
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy hry ↦ ?_) (fun y hy ↦ ?_)
  · simpa only [ut, rt, qry, fderiv_comp_add_left, add_zero, one_pow, div_one] using h
  · simpa only [rt, qip] using
      hconvex (x + y) (qte r x hy)
  · rw [hXt, qYa]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by
      simpa only [add_sub_cancel_left, mem_closedBall, dist_zero_right] using (interior_subset hy).2
    exact hL (x + y) (qte r x hy) hy'
  · rw [hXt]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by simpa [add_sub_cancel_left] using hy.2
    simpa only [add_sub_cancel_left] using hlevel (x + y) hy.1 hy' hry
  · rw [hXt]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by simpa [add_sub_cancel_left] using hy.2
    exact hsize (x + y) hy.1 hy'
end KAE
end
end
section
open Set Filter
open scoped Topology
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qq4390 {u r : E → ℝ} {K : Set E}
    {x : E} {b B : ℝ} (e : E) (A : E →L[ℝ] E)
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    |q1s u e A x| ≤ B * |q1s r e A x| := by
  obtain ⟨a, hba, haB, ha⟩ := qkX
    hu hr hux hrx hrne hb hbB hbarriers hnear
  have hapos : 0 ≤ a := hb.trans hba
  simp only [q1s, ha, smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hapos]
  exact mul_le_mul_of_nonneg_right haB (abs_nonneg _)
end KAE
end
section
open Set Metric
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq4391 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l g : E →L[ℝ] ℝ) {C : ℝ}
    (h : ∀ v, g v = 0 → ‖v‖ ≤ 1 → |l v| ≤ C) :
    ∀ v, g v = 0 → |l v| ≤ C * ‖v‖ := by
  intro v hv
  by_cases hz : v = 0
  · simp [hz]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hz
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn.ne']
  have hgw : g w = 0 := by simp [w, hv]
  have hb := h w hgw hw.le
  have heq : l v = ‖v‖ * l w := by
    simp only [w, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [heq, abs_mul, abs_of_pos hn]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb hn.le
end KAE
end
end
section
open Set Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace KAE
open KAF KAB
theorem qq4392 {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {n : ℕ} {B₀ : q0 n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀)
    {e : P → q0 n 4} {R : P → Matrix (Fin n) (Fin n) Q}
    (he : Continuous e) (hR : Continuous R) (hskew : ∀ p, (R p)ᴴ = -R p)
    {S : Set (q0 n 4)} (hS : IsCompact S) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : q0 n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ L) →
      ∀ p u, ContDiff ℝ 3 u → ∀ x ∈ S,
      (KAB.q8 (q4 KAF.q3 (fun z ↦ B₀ z + u z) x)).PosDef →
      κ ≤ KAB.qr n (q4 KAF.q3 (fun z ↦ B₀ z + u z) x) 1 →
      (fun y ↦ KAB.qa n (q4 KAF.q3 (fun z ↦ B₀ z + u z) y)) =ᶠ[𝓝 x] F →
      |qM (q4 KAF.q3 (fun z ↦ B₀ z + u z))
        (q1s u (e p) (q17 (q31 (R p)))) x| ≤
        C * KAB.qr n (q4 KAF.q3 (fun z ↦ B₀ z + u z) x) 1 := by
  let A : P → q0 n 4 →L[ℝ] q0 n 4 :=
    fun p ↦ q17 (q31 (R p))
  have hA : Continuous A := qtb.comp (qtc hR)
  let T : Set (q0 n 4 × P) := S ×ˢ univ
  have hT : IsCompact T := hS.prod isCompact_univ
  have hD : Continuous (fun z : q0 n 4 × P ↦
      ‖KAB.q8 (q4 KAF.q3 (q1s B₀ (e z.2) (A z.2)) z.1)‖) :=
    (qCq (qq4381 hB₀
      (he.comp continuous_snd) (hA.comp continuous_snd) continuous_fst)).norm
  obtain ⟨K₀, hK₀⟩ := hT.bddAbove_image hD.continuousOn
  let K := max K₀ 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hDle : ∀ p x, x ∈ S →
      ‖KAB.q8 (q4 KAF.q3 (q1s B₀ (e p) (A p)) x)‖ ≤ K := by
    intro p x hx
    have h := hK₀ (mem_image_of_mem _ (show (x, p) ∈ T from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [K]; linarith [le_max_left K₀ 0])
  obtain ⟨D, hDpos, hsize⟩ := qEU he hA hS
  refine ⟨L * D / κ + K, by positivity, ?_⟩
  intro F hF hFL p u hu x hx hpos htrace heq
  have hXB : ContDiff ℝ 2 (q1s B₀ (e p) (A p)) :=
    qdZ hB₀ (by norm_num) _ _
  obtain ⟨hp, hm⟩ := qq4001 _
    (q4r KAF.q3 hXB.contDiffAt) (hDle p x hx)
  exact qq4000 hB₀ hu (e p) (R p) (hskew p)
    (hF.differentiable (by norm_num) x) heq hκ (mul_nonneg hL hDpos.le) hpos htrace (hsize F L hL hFL p x hx) hp
    (by simpa only [neg_one_smul] using hm)
end KAE
end
end
section
open Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder Matrix InnerProductSpace
noncomputable section
namespace KAE
open KAF KAB
theorem qq4393
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ} (hn : 1 ≤ n)
    {r B₀ : q0 n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {z e : P → q0 n 4} (hz : Continuous z) (he : Continuous e)
    (hcenter : ∀ p, r (z p) = 0) {b B G κ r₀ L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : q0 n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₀) →
      ∀ u : q0 n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ KAB.qr n (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → KAB.qa n (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ p, fderiv ℝ r (z p) (e p) = 0 →
        |fderiv ℝ (fderiv ℝ u) (z p) (q3A (fderiv ℝ r (z p))) (e p)| ≤ M := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  let K : Set (q0 n 4) :=
    (fun p : P × q0 n 4 ↦ z p.1 + p.2) ''
      (univ ×ˢ closedBall 0 1) ∩ {x | r x ≤ 0}
  have hK : IsCompact K :=
    (((isCompact_univ : IsCompact (univ : Set P)).prod (isCompact_closedBall 0 1)).image
      ((hz.comp continuous_fst).add continuous_snd)).inter_right
        (isClosed_le hr.continuous continuous_const)
  have hKm (p : P) (y : q0 n 4) (hy : r y ≤ 0) (hball : ‖y - z p‖ ≤ 1) :
      y ∈ K := by
    refine ⟨⟨(p, y - z p), ⟨mem_univ p, ?_⟩, ?_⟩, hy⟩
    · simpa only [mem_closedBall, dist_zero_right] using hball
    · dsimp
      abel
  have hregp := fun p ↦ hreg (z p) (hcenter p)
  let R : P → Matrix (Fin n) (Fin n) Q := fun p ↦ qEV r (z p) (e p)
  let A : P → q0 n 4 →L[ℝ] q0 n 4 :=
    fun p ↦ qeG r (z p) (e p)
  let t : P → q0 n 4 := fun p ↦ qaV r (z p) (e p)
  have hR : Continuous R := qES hr2 hz he hregp
  have hA : Continuous A := qtb.comp (qtc hR)
  have ht : Continuous t := he.sub (hA.clm_apply hz)
  have hskew : ∀ p, (R p)ᴴ = -R p := fun p ↦ (qEQ (hregp p) _ _).1
  obtain ⟨C, hC, hforce⟩ := qq4392 hB₀ ht hR hskew hK hκ hL₀
  obtain ⟨D, hD, hquad⟩ := qq4388 hr hz he hregp
  obtain ⟨L, hL, hsize⟩ := qEU ht hA hK
  have hnorm : Continuous (fun p ↦ ‖fderiv ℝ r (z p)‖) :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).continuous.comp hz).norm
  obtain ⟨N₀, hN₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hnorm.continuousOn
  let N := max N₀ 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hNbound : ∀ p, ‖fderiv ℝ r (z p)‖ ≤ N := by
    intro p
    have h := hN₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [N]; linarith [le_max_left N₀ 0])
  have hB : 0 ≤ B := hb.trans hbB
  let c := (C + 8 * (B * D + G * L)) / r₀
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * N, mul_pos hc hN, ?_⟩
  intro F hF hFL u hu huz hub hug hup hutr hueq p hep
  let x := z p
  let ν := q3A (fderiv ℝ r x)
  have hnear (y : q0 n 4) :
      ∀ᶠ w in 𝓝 y, r w < 0 → w ∈ {x | r x ≤ 0} :=
    Eventually.of_forall fun _ hw ↦ hw.le
  obtain ⟨a, hba, haB, hfac⟩ := qkX
    (hu.differentiable (by norm_num) x) (hr2.differentiable (by norm_num) x)
    (huz x (hcenter p)) (hcenter p) (hregp p) hb hbB hub (hnear x)
  have hnormal : fderiv ℝ r x ν = ‖fderiv ℝ r x‖ := by
    have h := congrArg (fun l : q0 n 4 →L[ℝ] ℝ ↦ l ν)
      (qmW (hregp p))
    simpa [ν, x, innerSL_apply_apply, qjl (hregp p)] using h
  have hrot : fderiv ℝ r x (A p ν) = 0 := (qER (hregp p) _ _).1
  have hneg : fderiv ℝ r x (-ν) < 0 := by
    rw [map_neg, hnormal]
    exact neg_neg_of_pos (norm_pos_iff.mpr (hregp p))
  have hrotneg : fderiv ℝ r x (A p (-ν)) = 0 := by rw [map_neg, map_neg, hrot, neg_zero]
  have hboundary : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |q1s u (e p - A p x) (A p) y| ≤ B * D * ‖y - x‖ ^ 2 := by
    intro y hy hyx hry
    have hbnd := qq4390 (e p - A p x) (A p)
      (hu.differentiable (by norm_num) y) (hr2.differentiable (by norm_num) y)
      (huz y hry) hry (hreg y hry) hb hbB hub (hnear y)
    have hq := hquad p (hcenter p) hep y hyx hry
    exact hbnd.trans (by simpa only [x, A, qaV, mul_assoc] using
      mul_le_mul_of_nonneg_left hq hB)
  have hforcing : ∀ y ∈ interior {x | r x ≤ 0}, ‖y - x‖ ≤ 1 →
      |qM (q4 KAF.q3 (fun y ↦ B₀ y + u y))
        (q1s u (e p - A p x) (A p)) y| ≤
        C * KAB.qr n (q4 KAF.q3 (fun y ↦ B₀ y + u y) y) 1 := by
    intro y hy hyball
    have heq : (fun w ↦ KAB.qa n (q4 KAF.q3 (fun v ↦ B₀ v + u v) w)) =ᶠ[𝓝 y] F := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
      exact hueq w hw
    exact hforce F hF (fun w hw ↦ hFL w hw.2) p u hu y (hKm p y (interior_subset (s := {x | r x ≤ 0}) hy) hyball)
      (hup y hy) (hutr y hy) heq
  have h := qq4389 hn (mul_nonneg hB hD.le) (mul_nonneg hG hL.le)
    hC.le hr₀ hu hr2 (hcenter p) hfac hep hrotneg hneg hup hconvex hforcing hboundary
    (fun y hy hyball ↦ hsize u G hG (fun w hw ↦ hug w hw.2) p y (hKm p y hy hyball))
  have hbound : |fderiv ℝ (fderiv ℝ u) x ν (e p)| ≤ c * ‖fderiv ℝ r x‖ := by
    have hnormal' : fderiv ℝ r (z p) ν = ‖fderiv ℝ r (z p)‖ := hnormal
    simpa only [x, map_neg, neg_apply, abs_neg, hnormal', neg_mul_neg, c] using h
  exact hbound.trans (mul_le_mul_of_nonneg_left (hNbound p) hc.le)
end KAE
end
end
section
open Set Metric Module
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq4394 {n : ℕ} (hn : 1 ≤ n)
    (split : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ : q0 n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : q6 split lat r)
    (hbounded : ∀ x, r x ≤ 0 → (split x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B G κ r₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : q0 n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₀) →
      ∀ u : q0 n 4 → ℝ, ContDiff ℝ 3 u →
      q6 split lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ KAB.qr n (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → KAB.qa n (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (q3A (fderiv ℝ r x)) v| ≤ M * ‖v‖ := by
  let K := q1S split lat C r
  let S := K ∩ {x | r x = 0}
  have hK : IsCompact K := q3Y split lat hC hr.continuous
  have hS : IsCompact S := hK.inter_right (isClosed_eq hr.continuous continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : q0 n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := S × closedBall (0 : q0 n 4) 1
  let z : T → q0 n 4 := fun p ↦ p.1.1
  let e : T → q0 n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e := continuous_subtype_val.comp continuous_snd
  have hcenter : ∀ p, r (z p) = 0 := fun p ↦ p.1.2.2
  obtain ⟨M, hM, hbound⟩ := qq4393 hn hr hB₀ hreg
    hz he hcenter hL₀ hb hbB hG hκ hr₀ hconvex
  refine ⟨M, hM, ?_⟩
  intro F hF hFL u hu huper huz hub hug hup hutr hueq x hx
  let y := q2A split lat x
  have hy : y ∈ S := ⟨q4F split lat hrper hbounded hx.le,
    by change r (q2A split lat x) = 0; rw [hrper.representative, hx]⟩
  have hDr : fderiv ℝ r y = fderiv ℝ r x := hrper.fderiv.representative x
  have hD2u : fderiv ℝ (fderiv ℝ u) y = fderiv ℝ (fderiv ℝ u) x :=
    huper.fderiv.fderiv.representative x
  apply qq4391 (fderiv ℝ (fderiv ℝ u) x (q3A (fderiv ℝ r x)))
    (fderiv ℝ r x)
  intro v hv hnv
  have hv' : v ∈ closedBall (0 : q0 n 4) 1 := by simpa using hnv
  have h := hbound F hF hFL u hu huz hub hug hup hutr hueq (⟨y, hy⟩, ⟨v, hv'⟩)
  change fderiv ℝ r y v = 0 →
    |fderiv ℝ (fderiv ℝ u) y (q3A (fderiv ℝ r y)) v| ≤ M at h
  rw [hDr, hD2u] at h
  exact h hv
end KAE
end
end
section
open scoped InnerProductSpace Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAB
theorem qq4395 {n s : ℕ} {ψ : q0 n s → ℝ}
    {x ν : q0 n s} (hψ : ContDiffAt ℝ 2 ψ x) (hν : ‖ν‖ = 1)
    {T M C : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ht : ∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
      |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖)
    (hn : |fderiv ℝ (fderiv ℝ ψ) x ν ν| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤
      (Fintype.card (Fin n × Fin s) : ℝ) ^ 2 * (4 * T + 4 * M + C) := by
  apply qs8 ψ x (by positivity)
  intro i j
  have hv : |ν i| ≤ 1 := by
    simpa only [qjk, hν, qaI, mul_one] using
      abs_real_inner_le_norm ν (qd i)
  have hw : |ν j| ≤ 1 := by
    simpa only [qjk, hν, qaI, mul_one] using
      abs_real_inner_le_norm ν (qd j)
  have hrem := qsb (fderiv ℝ (fderiv ℝ ψ) x) hν
    (le_of_eq (qaI i)) (le_of_eq (qaI j))
    (hψ.isSymmSndFDerivAt (by norm_num)).eq hT hM ht hm
  simp only [qjk] at hrem
  have hprod : |fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| ≤ C := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (C * 1) * 1 := mul_le_mul (mul_le_mul hn hv (abs_nonneg _) hC) hw
        (abs_nonneg _) (mul_nonneg hC zero_le_one)
      _ = C := by ring
  calc
    |qT ψ x i j| = |(fderiv ℝ (fderiv ℝ ψ) x (qd i) (qd j) -
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j) +
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| := by rw [sub_add_cancel]; rfl
    _ ≤ |fderiv ℝ (fderiv ℝ ψ) x (qd i) (qd j) -
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| +
        |fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| := abs_add_le _ _
    _ ≤ 4 * T + 4 * M + C := add_le_add hrem hprod
theorem qq4396 (n : ℕ) (T M c F : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : q0 (n + 1) 4 → ℝ)
      (x ν : q0 (n + 1) 4),
      ContDiffAt ℝ 2 ψ x → ‖ν‖ = 1 →
      (∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
        |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖) →
      (∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) →
      (∀ z, q1o (KAF.qZ KAF.q3 ν) z = 0 →
        c * (qC 1 z).re ≤ (qC (q4 KAF.q3 ψ x) z).re) →
      |KAB.qa (n + 1) (q4 KAF.q3 ψ x)| ≤ F →
      ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ C := by
  obtain ⟨N, hN, hn⟩ := qq4372 n T M c F hT hM hc
  let C := (Fintype.card (Fin (n + 1) × Fin 4) : ℝ) ^ 2 * (4 * T + 4 * M + N)
  refine ⟨C + 1, by dsimp [C]; positivity, ?_⟩
  intro ψ x ν hψ hν ht hm hq hdet
  exact (qq4395 hψ hν hT hM hN.le ht hm
    (hn ψ x ν hψ hν ht hm hq hdet)).trans (by dsimp [C]; linarith)
end KAE
end
end
section
open Set Filter
open scoped Topology InnerProductSpace ComplexOrder MatrixOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq4397 {n : ℕ}
    {r B₀ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 2 B₀)
    {K₀ Kᵣ : ℝ} (hK₀ : 0 < K₀) (hKᵣ : 0 < Kᵣ)
    (hD₀ : ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ B₀) x‖ ≤ K₀)
    (hDᵣ : ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ r) x‖ ≤ Kᵣ)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ M F : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hbase : ∀ x, r x = 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x = 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : q0 (n + 1) 4 → ℝ, ContDiff ℝ 2 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (q3A (fderiv ℝ r x)) v| ≤ M * ‖v‖) →
      (∀ x, r x = 0 →
        |KAB.qa (n + 1) (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)| ≤ F) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hB : 0 ≤ B := hb.le.trans hbB
  obtain ⟨C, hC, hfull⟩ := qq4396 n
    (K₀ + B * Kᵣ) (K₀ + M) (b * r₀) F
    (show 0 ≤ K₀ + B * Kᵣ by positivity) (show 0 ≤ K₀ + M by positivity)
    (mul_pos hb hr₀)
  refine ⟨C, hC, ?_⟩
  intro u hu huz hub hum hud x hx
  let ν := q3A (fderiv ℝ r x)
  have hg := hreg x hx
  have hν : ‖ν‖ = 1 := qjl hg
  have hnormal : fderiv ℝ r x = ‖fderiv ℝ r x‖ • innerSL ℝ ν := qmW hg
  have hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    Eventually.of_forall (fun y hy ↦ huz y (hy.trans hx))
  obtain ⟨a, hba, haB, hfactor⟩ := qkX
    (hu.differentiable (by norm_num) x) (hr.differentiable (by norm_num) x)
    (huz x hx) hx hg hb.le hbB hub (Eventually.of_forall (fun _ hy ↦ hy.le))
  have htangent : ∀ v, ⟪ν, v⟫_ℝ = 0 → fderiv ℝ r x v = 0 := by
    intro v hv
    have he := congrArg (fun l : q0 (n + 1) 4 →L[ℝ] ℝ ↦ l v) hnormal
    simpa only [smul_apply, innerSL_apply_apply, smul_eq_mul, hv, mul_zero] using he
  apply hfull _ x ν (hB₀.add hu).contDiffAt hν
  · intro v w hv hw
    have ht := qq4377 hB₀ hr hu hg hzero hfactor
      (hb.le.trans hba) haB (htangent v hv) (htangent w hw)
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (add_le_add (hD₀ x hx) (mul_le_mul_of_nonneg_left (hDᵣ x hx) hB))
        (norm_nonneg v)) (norm_nonneg w))
  · intro v hv
    rw [qgd hB₀ hu]
    simp only [add_apply]
    calc
      |fderiv ℝ (fderiv ℝ B₀) x ν v + fderiv ℝ (fderiv ℝ u) x ν v| ≤
          |fderiv ℝ (fderiv ℝ B₀) x ν v| + |fderiv ℝ (fderiv ℝ u) x ν v| := abs_add_le _ _
      _ ≤ K₀ * ‖v‖ + M * ‖v‖ := add_le_add
        ((qge _ ν v).trans (by
          rw [hν, mul_one]
          exact mul_le_mul_of_nonneg_right (hD₀ x hx) (norm_nonneg v)))
        (hum x hx v (htangent v hv))
      _ = (K₀ + M) * ‖v‖ := (add_mul _ _ _).symm
  · intro z hz
    exact qq4376 hB₀ hr hu hg hzero hfactor hnormal
      hb.le hba hr₀.le (hbase x hx) (hconvex x hx) z hz
  · exact hud x hx
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq4398 {n : ℕ}
    (e : q0 (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ m U L : ℝ} (hm : 0 < m) (hU : 0 ≤ U) (hL : 0 ≤ L) (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x = 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : q0 (n + 1) 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ U) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L) →
      ∀ u : q0 (n + 1) 4 → ℝ, ContDiff ℝ 3 u →
      q6 e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x ≤ 0 → KAB.qa (n + 1) (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  obtain ⟨G, hG, hgrad⟩ := qEN hn e lat hK hr2 hB₀
    hrper hBper hbounded hreg hb.le hbB hr₀ (fun x hx ↦ hconvex x hx.le) hm hU hL
  let κ := m / (2 * (U ^ 2 + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hci : ∀ x ∈ interior {x | r x ≤ 0},
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef :=
    fun x hx ↦ hconvex x (interior_subset (s := {x | r x ≤ 0}) hx)
  obtain ⟨M, hM, hmixed⟩ := qq4394 hn e lat hK hr hB₀
    hrper hbounded hreg hL hb.le hbB hG.le hκ hr₀ hci
  obtain ⟨D₀, hD₀, hBD⟩ := qEb e lat hK hr.continuous
    hrper hbounded hB2 hBper
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := qEb e lat hK hr.continuous
    hrper hbounded hr2 hrper
  obtain ⟨C, hC, hfull⟩ := qq4397 hr2 hB2 hD₀ hDᵣ
    (fun x hx ↦ hBD x hx.le) (fun x hx ↦ hrD x hx.le) hreg hb hbB hr₀ hM.le hbase
    (fun x hx ↦ hconvex x hx.le) (F := U)
  refine ⟨C, hC, ?_⟩
  intro F hF hmin hFU hFL u hu huper huz hub hup hueq
  have hupi : ∀ x ∈ interior {x | r x ≤ 0},
      (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef :=
    fun x hx ↦ hup x (q8Y hreg hx)
  have hug := hgrad F hF hmin hFU hFL u hu huper huz hub hup (fun x hx ↦ hueq x hx.le)
  have hutr : ∀ x ∈ interior {x | r x ≤ 0},
      κ ≤ KAB.qr (n + 1) (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) 1 := by
    intro x hx
    have hxD : r x ≤ 0 := interior_subset (s := {x | r x ≤ 0}) hx
    have hupper : F x ≤ U := hFU x hxD
    have h := qxs hn
      (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) (hupi x hx)
      (M := U)
      (by rw [hueq x hxD]; exact hupper)
    rw [hueq x hxD] at h
    exact (div_le_div_of_nonneg_right (hmin x hxD) (by positivity)).trans h
  apply hfull u (hu.of_le (by norm_num)) huz hub
    (hmixed F hF hFL u hu huper huz hub hug hupi hutr hueq)
  intro x hx
  rw [hueq x hx.le]
  rw [abs_of_pos (hm.trans_le (hmin x hx.le))]
  exact hFU x hx.le
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qEW {n : ℕ} (hn : 1 ≤ n)
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {B₀ r : q0 n 4 → ℝ}
    (hne : {x | r x ≤ 0}.Nonempty)
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hBper : q6 e lat B₀) (hrper : q6 e lat r)
    (hA : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hR : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 r x)).PosDef)
    (hzero : ∀ x, r x ≤ 0 → KAB.qa n (q4 KAF.q3 B₀ x) = 0)
    {m U : ℝ} (hm : 0 < m) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ F : q0 n 4 → ℝ,
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ U) →
      ∀ u : q0 n 4 → ℝ, ContDiff ℝ 2 u →
      q6 e lat u →
      (∀ x, r x < 0 → (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → KAB.qa n (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = F x) →
      (∀ x, r x = 0 → u x = 0) →
      ∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x := by
  let K := q1S e lat C r
  have hK : IsCompact K := q3Y e lat hC hr.continuous
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : q2A e lat x ∈ K :=
    q4F e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  let A := q4 KAF.q3 B₀
  let R := q4 KAF.q3 r
  have hAc : Continuous A := q7e KAF.q3 hB₀
  have hRc : Continuous R := q7e KAF.q3 hr
  obtain ⟨B, hB1, hlarge⟩ := qxn hn hK hKne
    A R (fun _ ↦ U) (fun x hx ↦ hA x (hKD hx)) (fun x hx ↦ hR x (hKD hx))
    ((KAB.q7z n).comp hRc).continuousOn continuousOn_const
  obtain ⟨b, hb, hb1, hsmall⟩ := qxo hK hKne
    A R (fun _ ↦ m) (fun x hx ↦ hzero x (hKD hx)) continuousOn_const (fun _ _ ↦ hm)
    (qxm A R hAc hRc).continuousOn
  have hbB : b ≤ B := hb1.trans hB1
  have hboundsD (x) (hx : r x ≤ 0) :
      KAB.qa n (A x + b • R x) < m ∧ U < KAB.qa n (A x + B • R x) := by
    have hsmall' := hsmall _ (hrep x hx)
    have hlarge' := hlarge _ (hrep x hx)
    dsimp only [A, R] at hsmall' hlarge' ⊢
    simpa only [(hBper.q4 KAF.q3).representative,
      (hrper.q4 KAF.q3).representative] using And.intro hsmall' hlarge'
  refine ⟨b, B, hb, hbB, ?_⟩
  intro F hmin hmax u hu huper husol heq hubd
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x, r x ≤ 0 → B₀ x + B • r x ≤ B₀ x + u x := by
    apply qlY hn e lat hC
      (hB₀.add (hr.const_smul B)) (hB₀.add hu) hr hbounded hrper
      (hBper.add (hrper.smul B)) (hBper.add huper) (fun x hx ↦ hR x hx.le)
    · intro x hx
      rw [q5J KAF.q3 hB₀ hr]
      exact qkS _ _ (hA x hx.le) (hR x hx.le) hB
    · intro x hx
      rw [heq x hx, q5J KAF.q3 hB₀ hr]
      exact (hmax x hx.le).trans (hboundsD x hx.le).2.le
    · intro x hx
      simp [hx, hubd x hx]
  have hupper : ∀ x, r x ≤ 0 → B₀ x + u x ≤ B₀ x + b • r x := by
    apply qlY hn e lat hC
      (hB₀.add hu) (hB₀.add (hr.const_smul b)) hr hbounded hrper
      (hBper.add huper) (hBper.add (hrper.smul b)) (fun x hx ↦ hR x hx.le) husol
    · intro x hx
      rw [heq x hx, q5J KAF.q3 hB₀ hr]
      exact (hboundsD x hx.le).1.le.trans (hmin x hx.le)
    · intro x hx
      simp [hx, hubd x hx]
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx
end KAE
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace KAE
theorem qtf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    intro t
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (hline 0).continuousAt.tendsto
  have hnear := ht.eventually (hf.eventually (by norm_num))
  have heq : deriv (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ f (x + t • v) v := by
    filter_upwards [hnear] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [heq.deriv_eq]
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := hline 0
  have hD' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hD.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v))
      (fderiv ℝ (fderiv ℝ f) x v) 0 := by
    exact hD'.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, add_zero, map_zero] using
    (hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv
theorem qq4399 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {K : Set E} (hK : IsCompact K) (hpos : ∀ x ∈ K, 0 < F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 := by
  have hloc : ∀ x ∈ K, ContDiffAt ℝ 2 (fun z ↦ Real.log (F z)) x := by
    intro x hx
    exact hF.contDiffAt.log (hpos x hx).ne'
  have hc : ContinuousOn (fun x ↦ ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x‖) K := by
    intro x hx
    exact (((hloc x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨D, hD⟩ := hK.bddAbove_image hc
  let L := max D 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro x hx v
  rw [qtf (hloc x hx)]
  have hb : ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x‖ ≤ L :=
    (hD (mem_image_of_mem _ hx)).trans (by dsimp [L]; linarith [le_max_left D 0])
  have h := (qge (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x) v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg v)) (norm_nonneg v))
  have hlow := (neg_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x v v))
  nlinarith
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq4400 {n : ℕ}
    (e : q0 (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ m M L₁ L : ℝ} (hr₀ : 0 < r₀) (hm : 0 < m) (hM : 0 ≤ M)
    (hL₁ : 0 ≤ L₁) (hL : 0 ≤ L)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n + 1) (q4 KAF.q3 B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : q0 (n + 1) 4 → ℝ, ContDiff ℝ 2 F →
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ M) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₁) →
      (∀ x, r x ≤ 0 → ∀ v, -L * ‖v‖ ^ 2 ≤
        deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ u : q0 (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      q6 e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → KAB.qa (n + 1) (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  have hR : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 r x)).PosDef := by
    intro x hx
    have hu : (KAB.q8 (r₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosDef := by
      rw [KAB.q49, KAB.q5Z]
      exact Matrix.PosDef.one.smul hr₀
    simpa only [← KAB.q5Y, sub_add_cancel] using
      Matrix.PosDef.posSemidef_add (hconvex x hx) hu
  obtain ⟨b, B, hb, hbB, hbar⟩ := qEW hn e lat hK hne
    hB2 hr2 hbounded hBper hrper hbase hR hdet (U := M) hm
  obtain ⟨D, hD, hbnd⟩ := qq4398 e lat hK hr
    (hB₀.of_le (by norm_num)) hrper hBper hbounded hreg hm hM hL₁ hb hbB hr₀
    (fun x hx ↦ hbase x hx.le) hconvex
  obtain ⟨R, hRpos, hrR⟩ := q78 e lat hK hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let c := (L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  let H := d ^ 2 * ((d + 2) * (D + c * R))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨D + H + 1, by positivity, ?_⟩
  intro F hF hmin hFM hFL hlog u hu huper huz hup hueq x hx
  have hψ : ContDiff ℝ 4 (fun y ↦ B₀ y + u y) := hB₀.add hu
  have heqD : ∀ z, r z ≤ 0 →
      KAB.qa (n + 1) (q4 KAF.q3 (fun y ↦ B₀ y + u y) z) = F z :=
    qdl (hr.of_le (by norm_num)) hreg
      (qcr KAF.q3 (hψ.of_le (by norm_num)))
      hF.continuous (fun z hz ↦ hueq z (q8Y hreg hz))
  have hub := hbar F hmin hFM u (hu.of_le (by norm_num)) huper hup hueq huz
  have hboundary := hbnd F (hF.of_le (by norm_num)) hmin hFM hFL u (hu.of_le (by norm_num)) huper huz hub hup heqD
  by_cases hx0 : r x = 0
  · exact (hboundary x hx0).trans (by linarith)
  have hxneg : r x < 0 := lt_of_le_of_ne hx hx0
  have hrx : -r x ≤ R := (neg_le_abs _).trans
    (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hinner : D - c * r x ≤ D + c * R := by
    nlinarith [mul_le_mul_of_nonneg_left hrx hc]
  have hnorm : ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ H := by
    apply qq3986 (hψ.of_le (by norm_num)).contDiffAt
      (hup x hxneg).posSemidef (show 0 ≤ D + c * R by positivity)
    intro v
    have hbdir (z) (hz : r z = 0) :
        qe (qe (fun y ↦ B₀ y + u y) v) v z ≤ D * ‖v‖ ^ 2 := by
      rw [q4N (hψ.of_le (by norm_num))]
      calc
        _ ≤ |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z v v| := le_abs_self _
        _ ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z‖ * ‖v‖ * ‖v‖ := qge _ _ _
        _ ≤ D * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hboundary z hz) (norm_nonneg v)) (norm_nonneg v)
        _ = _ := by ring
    have hv := qq4367 hn e lat hK hψ hr2 hrper
      (hBper.add huper) hbounded hup hueq v hm hM hr₀ (mul_nonneg hL (sq_nonneg ‖v‖))
      (fun z hz ↦ ⟨hmin z hz.le, hFM z hz.le⟩)
      (fun z hz ↦ hconvex z hz.le)
      (fun z hz ↦ by simpa only [neg_mul] using hlog z hz.le v) hbdir x hx
    rw [q4N (hψ.of_le (by norm_num))] at hv
    have hv' : fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v v ≤ (D - c * r x) * ‖v‖ ^ 2 := by
      convert (preTransparency := .instances) hv using 1 ; dsimp [c] ; ring
    exact hv'.trans (mul_le_mul_of_nonneg_right hinner (sq_nonneg _))
  exact hnorm.trans (by linarith)
end KAE
end
end
section
open Set Module
noncomputable section
namespace KAE
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def q1a (F₀ F₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - t) * F₀ x + t * F₁ x
theorem q7n {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) (t : ℝ) :
    ContDiff ℝ 2 (q1a F₀ F₁ t) :=
  (contDiff_const.mul h₀).add (contDiff_const.mul h₁)
theorem qEX {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) :
    ContDiff ℝ 2 (fun p : ℝ × E ↦ q1a F₀ F₁ p.1 p.2) :=
  ((contDiff_const.sub contDiff_fst).mul (h₀.comp contDiff_snd)).add
    (contDiff_fst.mul (h₁.comp contDiff_snd))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem q9N {F₀ F₁ : E → ℝ} {x : E} {t : ℝ}
    (h₀ : 0 < F₀ x) (h₁ : 0 < F₁ x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < q1a F₀ F₁ t x := by
  dsimp [q1a]
  by_cases h : t = 1
  · simpa [h] using h₁
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) h₀) (mul_nonneg ht.1 h₁.le)
omit [Fintype ι] in
theorem qtg (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {F₀ F₁ : E → ℝ} (h₀ : q6 e lat F₀) (h₁ : q6 e lat F₁)
    (t : ℝ) : q6 e lat (q1a F₀ F₁ t) := by
  unfold q1a
  exact (h₀.smul (1 - t)).add (h₁.smul t)
theorem qeH
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ m U L : ℝ, 0 < m ∧ 0 < U ∧ 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 →
      m ≤ q1a F₀ F₁ t x ∧ q1a F₀ F₁ t x ≤ U ∧
      ‖fderiv ℝ (q1a F₀ F₁ t) x‖ ≤ L := by
  obtain ⟨m₀, hm₀, hmin₀⟩ := qsX e lat hK hr hrper hbounded hne
    h₀.continuous.continuousOn hp₀ hpos₀
  obtain ⟨m₁, hm₁, hmin₁⟩ := qsX e lat hK hr hrper hbounded hne
    h₁.continuous.continuousOn hp₁ hpos₁
  obtain ⟨U₀, hU₀, hmax₀⟩ := q78 e lat hK hr hrper hbounded
    h₀.continuous.continuousOn hp₀
  obtain ⟨U₁, hU₁, hmax₁⟩ := q78 e lat hK hr hrper hbounded
    h₁.continuous.continuousOn hp₁
  obtain ⟨L₀, hL₀, hD₀⟩ := q78 e lat hK hr hrper hbounded
    (h₀.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₀.fderiv
  obtain ⟨L₁, hL₁, hD₁⟩ := q78 e lat hK hr hrper hbounded
    (h₁.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₁.fderiv
  refine ⟨min m₀ m₁, U₀ + U₁, L₀ + L₁, lt_min hm₀ hm₁, by positivity, by positivity, ?_⟩
  intro t ht x hx
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hl₀ := (min_le_left m₀ m₁).trans (hmin₀ x hx)
  have hl₁ := (min_le_right m₀ m₁).trans (hmin₁ x hx)
  have hu₀ : F₀ x ≤ U₀ := (le_abs_self _).trans (hmax₀ x hx)
  have hu₁ : F₁ x ≤ U₁ := (le_abs_self _).trans (hmax₁ x hx)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [q1a]
    nlinarith [mul_le_mul_of_nonneg_left hl₀ ht', mul_le_mul_of_nonneg_left hl₁ ht.1]
  · dsimp [q1a]
    nlinarith [mul_le_mul_of_nonneg_left hu₀ ht', mul_le_mul_of_nonneg_left hu₁ ht.1,
      mul_nonneg ht.1 hU₀.le, mul_nonneg ht' hU₁.le]
  · have hd := (((h₀.differentiable (by norm_num) x).hasFDerivAt.const_smul (1 - t)).add
        ((h₁.differentiable (by norm_num) x).hasFDerivAt.const_smul t)).fderiv
    change fderiv ℝ (q1a F₀ F₁ t) x = _ at hd
    rw [hd]
    calc
      _ ≤ ‖(1 - t) • fderiv ℝ F₀ x‖ + ‖t • fderiv ℝ F₁ x‖ := norm_add_le _ _
      _ = (1 - t) * ‖fderiv ℝ F₀ x‖ + t * ‖fderiv ℝ F₁ x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht', abs_of_nonneg ht.1]
      _ ≤ (1 - t) * L₀ + t * L₁ := add_le_add
        (mul_le_mul_of_nonneg_left (hD₀ x hx) ht') (mul_le_mul_of_nonneg_left (hD₁ x hx) ht.1)
      _ ≤ L₀ + L₁ := by nlinarith [mul_nonneg ht.1 hL₀.le, mul_nonneg ht' hL₁.le]
theorem qEY
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 → ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun s : ℝ ↦
        Real.log (q1a F₀ F₁ t (x + s • v)))) 0 := by
  let C := q1S e lat K r
  have hC : IsCompact C := q3Y e lat hK hr
  let G : ℝ × E → ℝ := fun p ↦ q1a F₀ F₁ p.1 p.2
  have hG : ContDiff ℝ 2 G := qEX h₀ h₁
  obtain ⟨L, hL, hbound⟩ := qq4399 hG
    (isCompact_Icc.prod hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ C))
    (fun p hp ↦ q9N (hpos₀ p.2 hp.2.2) (hpos₁ p.2 hp.2.2) hp.1)
  refine ⟨L, hL, ?_⟩
  intro t ht x hx v
  let y := q2A e lat x
  have hy : y ∈ C := q4F e lat hrper hbounded hx
  have hraw := hbound (t, y) ⟨ht, hy⟩ (0, v)
  have hres : -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun s : ℝ ↦
      Real.log (q1a F₀ F₁ t (y + s • v)))) 0 := by
    simpa [G, Prod.norm_def, max_eq_right (norm_nonneg v)] using hraw
  have hp := qtg e lat hp₀ hp₁ t
  have hloc (z) (hz : r z ≤ 0) :
      ContDiffAt ℝ 2 (fun w ↦ Real.log (q1a F₀ F₁ t w)) z :=
    (q7n h₀ h₁ t).contDiffAt.log
      (q9N (hpos₀ z hz) (hpos₁ z hz) ht).ne'
  rw [qtf (hloc x hx)]
  rw [qtf (hloc y hy.2)] at hres
  have heq := ((hp.comp Real.log).fderiv.fderiv).representative x
  change fderiv ℝ (fderiv ℝ (fun w ↦ Real.log (q1a F₀ F₁ t w))) y = _ at heq
  rwa [heq] at hres
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qmY {n : ℕ}
    (e : q0 (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n + 1) (q4 KAF.q3 B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : q0 (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      q6 e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → KAB.qa (n + 1) (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = q1a F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  obtain ⟨m, U, L₁, hm, hU, hL₁, hb⟩ := qeH e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨L₂, hL₂, hlog⟩ := qEY e lat hK
    hr.continuous hrper hbounded hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨C, hC, hbound⟩ := qq4400 e lat hK
    hr hB₀ hrper hBper hbounded hne hreg hr₀ hm hU.le hL₁.le hL₂.le hbase hdet hconvex
  refine ⟨C, hC, ?_⟩
  intro t ht
  exact hbound (q1a F₀ F₁ t) (q7n hF₀ hF₁ t)
    (fun x hx ↦ (hb t ht x hx).1) (fun x hx ↦ (hb t ht x hx).2.1)
    (fun x hx ↦ (hb t ht x hx).2.2) (hlog t ht)
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAB
def q7o {n : ℕ} (B₀ r : q0 n 4 → ℝ) (x : q0 n 4) : ℝ :=
  KAB.qa n (q4 KAF.q3 (fun y ↦ B₀ y + r y) x)
theorem qmZ {n : ℕ} {B₀ r : q0 n 4 → ℝ}
    (hB : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) {x : q0 n 4}
    (hbase : (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hconvex : (KAB.q8 (q4 KAF.q3 r x)).PosDef) :
    0 < q7o B₀ r x := by
  apply KAB.q58
  have hadd := q5J KAF.q3 hB hr (1 : ℝ) x
  simp only [one_smul] at hadd
  rw [hadd, KAB.q5Y]
  exact Matrix.PosDef.posSemidef_add hbase hconvex
theorem qth {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {n : ℕ}
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {B₀ r : q0 n 4 → ℝ}
    (hB : q6 e lat B₀) (hr : q6 e lat r) :
    q6 e lat (q7o B₀ r) :=
  ((hB.add hr).q4 KAF.q3).comp (KAB.qa n)
end KAE
end
end
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
structure qR {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : q0 n 4 → ℝ) where
  t : ℝ
  parameter : t ∈ Icc (0 : ℝ) 1
  u : q0 n 4 → ℝ
  smooth : ContDiff ℝ 4 u
  periodic : q6 e lat u
  zero : ∀ x, r x = 0 → u x = 0
  positive : ∀ x, r x < 0 →
    (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    KAB.qa n (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = q1a F₀ F₁ t x
end KAE
end
end
section
noncomputable section
namespace KAD
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q8k (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) (y : E) : E :=
  (y - x) + (r y - r x - g (y - x)) • w
theorem qtl (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    q8k r x g w x = 0 := by simp [q8k]
theorem qtm (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (q8k r x g w y) = r y - r x := by
  simp only [q8k, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring
theorem qn5 {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (q8k r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)
theorem qtn {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (q8k r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (q8k r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h
theorem qq4431 [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R : ℝ), 0 < R ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ y ∈ Metric.closedBall 0 R, ContDiffAt ℝ 3 F y) ∧
      (∀ y ∈ Metric.closedBall 0 R, q8k r x (fderiv ℝ r x) w (F y) = y) ∧
      (∀ y ∈ Metric.closedBall 0 R, r (F y) - r x = fderiv ℝ r x y) := by
  have hsurj := KAE.qfh (fderiv ℝ r x) hg
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hsurj 1
  let P := q8k r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (qn5 hr x _ w).contDiffAt
  have hd : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    qtn (hr.differentiable (by norm_num) x).hasFDerivAt w
  let F := hP.localInverse hd (by norm_num)
  have hPx : P x = 0 := qtl r x _ w
  have hF0 : F 0 = x := by rw [← hPx]; exact hP.localInverse_apply_image hd (by norm_num)
  have hF : ContDiffAt ℝ 3 F 0 := by
    rw [← hPx]; exact hP.to_localInverse hd (by norm_num)
  have hstrict := hP.hasStrictFDerivAt' hd (by norm_num)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (0 : E), P (F y) = y := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.eventually_right_inverse
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 3 F y ∧ P (F y) = y :=
    (hF.eventually (by norm_num)).and hinv
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : Metric.closedBall (0 : E) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨w, F, ε / 2, by positivity, hw, hF0, hDF,
    (fun y hy => (heps (hsmall hy)).1), (fun y hy => (heps (hsmall hy)).2), ?_⟩
  intro y hy
  have he := congrArg (fderiv ℝ r x) (heps (hsmall hy)).2
  rwa [qtm r x _ w hw] at he
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qq4432 {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 3 f y ∧ ‖fderiv ℝ f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f y‖ ≤ C := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  have h3 : ContinuousAt (iteratedFDeriv ℝ 3 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  let C := ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 3 f x‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have h1C : ‖fderiv ℝ f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 2 f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h2C : ‖iteratedFDeriv ℝ 2 f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h3C : ‖iteratedFDeriv ℝ 3 f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 2 f x)]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf.eventually (by norm_num),
    h1.continuousAt.norm.tendsto.eventually (eventually_lt_nhds h1C),
    h2.norm.tendsto.eventually (eventually_lt_nhds h2C),
    h3.norm.tendsto.eventually (eventually_lt_nhds h3C)] with y hy h1y h2y h3y
  exact ⟨hy, h1y.le, h2y.le, h3y.le⟩
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def qP (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp T.adjoint)
theorem qFc (T A : E →L[ℝ] E) (v : E) :
    inner ℝ v (qP T A v) = inner ℝ (T.adjoint v) (A (T.adjoint v)) := by
  exact (T.adjoint_inner_left (A (T.adjoint v)) v).symm
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qFd (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp
omit [FiniteDimensional ℝ E] in
theorem qFe (T D : E →L[ℝ] E) {C : ℝ}
    (hDT : D.comp T = ContinuousLinearMap.id ℝ E) (hD : ‖D‖ ≤ C) (v : E) :
    ‖v‖ ≤ C * ‖T v‖ := by
  have h := D.le_opNorm (T v)
  have he : D (T v) = v := congrArg (fun L : E →L[ℝ] E => L v) hDT
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
theorem qq4433 (T D A : E →L[ℝ] E)
    {C lam L : ℝ} (hC : 0 < C) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hTD : T.comp D = ContinuousLinearMap.id ℝ E) (hT : ‖T‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hlo : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    ∀ v, (lam / C ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ v (qP T A v) ∧
      inner ℝ v (qP T A v) ≤ (L * C ^ 2) * ‖v‖ ^ 2 := by
  intro v
  rw [qFc]
  have hda : D.adjoint.comp T.adjoint = ContinuousLinearMap.id ℝ E := by
    have h := congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → (E →L[ℝ] E)) hTD
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using h
  have hd : ‖v‖ ≤ C * ‖T.adjoint v‖ := qFe T.adjoint D.adjoint hda
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hD) v
  have ht : ‖T.adjoint v‖ ≤ C * ‖v‖ :=
    (T.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT) (norm_nonneg v))
  have hsq : ‖v‖ ^ 2 ≤ C ^ 2 * ‖T.adjoint v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg v) hd]
  have hsq' : ‖T.adjoint v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg (T.adjoint v)) ht]
  constructor
  · apply le_trans _ (hlo (T.adjoint v))
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh := mul_le_mul_of_nonneg_left hsq hlam
    nlinarith
  · exact (hhi (T.adjoint v)).trans (by nlinarith [mul_le_mul_of_nonneg_left hsq' hL])
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq4435 {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c0, hv, hc0, hnormal⟩ := qFd (fderiv ℝ r x) hg
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hright, hlevel⟩ := qq4431 hr x hg
  have hFU : ∀ᶠ y in 𝓝 (0 : E), F y ∈ U := by
    have hh := hDF.continuousAt.tendsto.eventually (hU.mem_nhds (show F 0 ∈ U by simpa [hF0]))
    exact hh
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.ball 0 R ∧ F y ∈ U :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : E) hR) hFU
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let S : E → E := fun z => F (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • q8k r x (fderiv ℝ r x) w y
  have hscaled (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.ball (0 : E) ε := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    dsimp [ρ]
    nlinarith
  have hinR (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.closedBall (0 : E) R :=
    Metric.ball_subset_closedBall (heps (hscaled z hz)).1
  have hS (z : E) (hz : z ∈ Metric.closedBall (0 : E) 2) : ContDiffAt ℝ 3 S z := by
    have hz' : ‖z‖ ≤ 4 := by have := Metric.mem_closedBall.mp hz; simp only [dist_zero_right] at this; linarith
    exact (hF _ (hinR z hz')).comp z (contDiffAt_const.smul contDiffAt_id)
  obtain ⟨G, hG, hGS⟩ := qfR (k := 3) (isCompact_closedBall (0 : E) 2)
    (fun z hz => by simpa using hS z hz)
  have hG0 : G 0 = x := by
    rw [(hGS 0 (by simp)).eq_of_nhds]
    simpa [S] using hF0
  have hP : ContDiff ℝ 3 P := contDiff_const.smul (qn5 hr x _ w)
  refine ⟨v, ρ * c0, G, P, hv, mul_pos hρ hc0, by simpa using hG, hP, hG0, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 2 := by simpa using hz
  have hGSz := (hGS z hz).eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hGSz]
    exact (heps (hscaled z (by linarith))).2
  · have hznear : z ∈ Metric.ball (0 : E) 4 := by simpa using (show ‖z‖ < 4 by linarith)
    filter_upwards [hGS z hz, Metric.isOpen_ball.mem_nhds hznear] with y hy hyball
    rw [hy]
    have hnorm : ‖y‖ ≤ 4 := by have := Metric.mem_ball.mp hyball; simp only [dist_zero_right] at this; exact this.le
    change ρ⁻¹ • q8k r x (fderiv ℝ r x) w (F (ρ • y)) = y
    rw [hright _ (hinR y hnorm), smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [hGSz]
    change r (F (ρ • z)) - r x = _
    rw [hlevel _ (hinR z (by linarith)), hnormal]
    simp only [real_inner_smul_right]
    ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Filter
open scoped Topology
theorem q8Z
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem q6w {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
omit [FiniteDimensional ℝ E] in
theorem qjm (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (g y))) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
  have hz : fderiv ℝ (fun _ : E => L) (g x) = 0 := by
    simp
  simpa only [hL, hz, zero_apply, zero_add] using!
    q8Z L.contDiff.contDiffAt hg v w
theorem qeI {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => u (g y))) x =
      (fderiv ℝ g x).adjoint.comp ((fderiv ℝ (gradient u) (g x)).comp (fderiv ℝ g x)) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u (g x) (g y))) x := by
  have hcomp : ContDiffAt ℝ 2 (fun y => u (g y)) x := hu.comp x hg
  have hlin : ContDiffAt ℝ 2 (fun y => fderiv ℝ u (g x) (g y)) x :=
    (fderiv ℝ u (g x)).contDiff.contDiffAt.comp x hg
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [q6w hcomp,
    ContinuousLinearMap.adjoint_inner_left, q6w hu,
    q6w hlin,
    qjm _ hg]
  exact q8Z hu hg v w
theorem qq4436 (A : E → E →L[ℝ] E) {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    qp A (fun y => u (g y)) x =
      qp (fun _ => qP (fderiv ℝ g x) (A x)) u (g x) +
      qp A (fun y => fderiv ℝ u (g x) (g y)) x := by
  unfold qp
  rw [qeI hu hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  let a := (A x).toLinearMap
  let t := (fderiv ℝ g x).toLinearMap
  let s := (fderiv ℝ g x).adjoint.toLinearMap
  let h := (fderiv ℝ (gradient u) (g x)).toLinearMap
  change LinearMap.trace ℝ E (a * (s * (h * t))) = LinearMap.trace ℝ E ((t * (a * s)) * h)
  simpa only [mul_assoc] using LinearMap.trace_mul_comm ℝ (a * s * h) t
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qq4437 {g : E → E} (x v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) x v w‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖w‖ := by
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh
theorem qto (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (gradient (fun y => L (g y))) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let H := fderiv ℝ (gradient (fun y => L (g y))) x
  have hk : ContDiffAt ℝ 2 (fun y => L (g y)) x := L.contDiff.contDiffAt.comp x hg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖H v‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖
  by_cases hz : H v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖H v‖ := norm_pos_iff.mpr hz
  have he : ‖H v‖ ^ 2 = L (fderiv ℝ (fderiv ℝ g) x v (H v)) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (fderiv ℝ (gradient (fun y => L (g y))) x v) (H v) = _
    rw [q6w hk, qjm L hg]
  have hb := (L.le_opNorm (fderiv ℝ (fderiv ℝ g) x v (H v))).trans
    (mul_le_mul_of_nonneg_left (qq4437 x v (H v)) (norm_nonneg L))
  rw [Real.norm_eq_abs, ← he, abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith
theorem qn6 (T : E →L[ℝ] E) :
    |LinearMap.trace ℝ E T.toLinearMap| ≤ Module.finrank ℝ E * ‖T‖ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    |∑ i, inner ℝ (b i) (T (b i))| ≤ ∑ i, |inner ℝ (b i) (T (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hh := abs_real_inner_le_norm (b i) (T (b i))
      rw [b.orthonormal.norm_eq_one i, one_mul] at hh
      exact hh.trans (by simpa only [b.orthonormal.norm_eq_one i, mul_one] using T.le_opNorm (b i))
    _ = _ := by simp []
theorem qq4438 (A : E → E →L[ℝ] E) (L : E →L[ℝ] ℝ)
    {g : E → E} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    |qp A (fun y => L (g y)) x| ≤
      Module.finrank ℝ E * ‖A x‖ * ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  unfold qp
  have htrace := qn6 ((A x).comp (fderiv ℝ (gradient (fun y => L (g y))) x))
  have hnorm := ((A x).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (qto L hg) (norm_nonneg _))
  have hh := htrace.trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
  simpa only [mul_assoc] using hh
end KAD
end
end
section
noncomputable section
namespace KAD
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qn7 (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]
theorem qn8 {P F : E → E} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : DifferentiableAt ℝ F y)
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    (fderiv ℝ F y).comp (fderiv ℝ P (F y)) = ContinuousLinearMap.id ℝ E := by
  apply qn7
  have hcomp := (hP.hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  have he := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ F) y = fderiv ℝ id y at he
  rw [hcomp] at he
  simpa using he
theorem qq4439 (D J A : E →L[ℝ] E) :
    qP D (qP J A) =
      qP (D.comp J) A := by
  ext v
  simp [qP, ContinuousLinearMap.adjoint_comp]
theorem qq4440 (D J A : E →L[ℝ] E)
    (hDJ : D.comp J = ContinuousLinearMap.id ℝ E) :
    qP D (qP J A) = A := by
  rw [qq4439, hDJ]
  simp [qP, ContinuousLinearMap.adjoint_id]
theorem qFf (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    qp (fun z => qP (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y =
    qp A u (F y) +
      qp (fun z => qP (fderiv ℝ P (F z)) (A (F z)))
        (fun z => fderiv ℝ u (F y) (F z)) y := by
  rw [qq4436 _ hu hF]
  rw [qq4440 _ _ _
    (qn8 hP (hF.differentiableAt (by norm_num)) hinv)]
  rfl
theorem qFg (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    |qp (fun z => qP (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y| ≤
    |qp A u (F y)| +
      Module.finrank ℝ E * ‖qP (fderiv ℝ P (F y)) (A (F y))‖ *
        ‖fderiv ℝ u (F y)‖ * ‖iteratedFDeriv ℝ 2 F y‖ := by
  rw [qFf A hP hF hu hinv]
  exact (abs_add_le _ _).trans (add_le_add_right (qq4438 _ _ hF) _)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter
open scoped Topology
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qjn {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3
end General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qjo {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, qn7 (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩
theorem qtp {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c C : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧ 1 ≤ C ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := qq4435 hr x hg hU hxU
  obtain ⟨C1, hC1, hB1⟩ := qjn hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C2, hC2, hB2⟩ := qjn hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨v, c, max C1 C2, G, P, hv, hc, hC1.trans (le_max_left _ _), hG, hP, hG0, ?_⟩
  intro z hz
  have h1 := hB1 z hz
  have h2 := hB2 (G z) ⟨z, hz, rfl⟩
  exact ⟨(hchart z hz).1, (hchart z hz).2.1, (hchart z hz).2.2,
    h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.1.trans (le_max_right _ _)⟩
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qtr {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := qjo hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'
theorem qFm {P G : E → E} {x : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = x)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 (0 : E)] id) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      (∀ y ∈ Metric.closedBall x ρ, G (P y) = y ∧ ‖P y‖ ≤ 1 / 8) ∧
      (∀ y ∈ Metric.closedBall x ρ, ∀ y' ∈ Metric.closedBall x ρ,
        ‖P y - P y'‖ ≤ C * ‖y - y'‖) := by
  have hPx : P x = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun y => G (P y)) =ᶠ[𝓝 x] id := by
    simpa only [hG0] using qtr (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ y in 𝓝 x, ‖P y‖ < 1 / 8 := by
    have hc : ContinuousAt (fun y => ‖P y‖) x := (hP.contDiffAt (x := x)).continuousAt.norm
    exact hc.tendsto.eventually (eventually_lt_nhds (by rw [hPx, norm_zero]; norm_num))
  obtain ⟨C, hC, hbound⟩ := qq4432 (hP.contDiffAt (x := x))
  have hgood : ∀ᶠ y in 𝓝 x, G (P y) = y ∧ ‖P y‖ < 1 / 8 ∧ ‖fderiv ℝ P y‖ ≤ C := by
    filter_upwards [hleft, hsmall, hbound] with y hy hs hb
    exact ⟨hy, hs, hb.2.1⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨ε / 2, C, by positivity, hC, ?_, ?_⟩
  · intro y hy
    have hh := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
    exact ⟨hh.1, hh.2.1.le⟩
  · intro y hy y' hy'
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ Metric.closedBall x (ε / 2)) => hP.differentiable (by norm_num) z)
      _ (convex_closedBall _ _) hy' hy
    intro z hz
    exact (heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz)).2.2
end KAD
end
end
section
noncomputable section
namespace KAD
open KAE InnerProductSpace
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def qh (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)
theorem q3q {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (qh u T) :=
  (hu.fderiv_right hmn).clm_apply hT
theorem qu8 {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    KAE.qe (qh u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold KAE.qe qh
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (hT x)]
  rfl
theorem qgq {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (v w x : E) :
    fderiv ℝ (fderiv ℝ (qh u T)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w (T x) +
      fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ T x w) +
      fderiv ℝ (fderiv ℝ u) x w (fderiv ℝ T x v) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x v w) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 2 (qh u T) := q3q hu hT (by norm_num)
  have hD1 := (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y => fderiv ℝ T y w) :=
    hDT.clm_apply (differentiable_const w)
  have hfirst : KAE.qe (qh u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (qu8 hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← KAE.q4N hf v w x, hfirst]
  unfold KAE.qe
  have hadd : fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w) +
      fderiv ℝ (fderiv ℝ u) y w (T y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w)) x +
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w (T y)) x :=
    (((hD1 x).clm_apply (hQ x)).hasFDerivAt.add
      ((hP x).clm_apply (hT.differentiable (by norm_num) x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (hQ x), fderiv_clm_apply (hP x) (hT.differentiable (by norm_num) x),
    fderiv_clm_apply (hDT x) (differentiableAt_const w),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm, add_assoc]
end Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq4794 {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    fderiv ℝ (gradient (qh u T)) x =
      fderiv ℝ (gradient (KAE.qe u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf := q3q hu hT (m := 2) (by norm_num)
  have hd := KAE.q29 hu (m := 2) (by norm_num) (T x)
  have hl : ContDiff ℝ 2 (fun y => fderiv ℝ u x (T y)) := (fderiv ℝ u x).contDiff.comp hT
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [q6w hf.contDiffAt, qgq hu hT,
    q6w hd.contDiffAt, KAE.ql3 hu,
    ContinuousLinearMap.adjoint_inner_left,
    q6w hu2.contDiffAt, q6w hu2.contDiffAt,
    q6w hl.contDiffAt, qjm _ hT.contDiffAt]
  rw [(hu2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (fderiv ℝ T x v) w]
end KAD
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace KAE
open KAF KAB KAD KAH
def qub {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (q0 n 4 →L[ℝ] q0 n 4) →ₗ[ℝ] ℝ :=
  (KAB.qbm n A).comp
    ((qiG KAF.q3).comp qaU)
def q1c {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q0 n 4 →L[ℝ] q0 n 4 :=
  KAD.q6v (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (qub A)
theorem qHx {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : q0 n 4) :
    inner ℝ v (q1c A v) =
      KAB.qr n A (KAF.outer (KAF.qZ KAF.q3 v)) := by
  rw [q1c, KAD.qEF]
  change KAB.qr n A (KAF.qW KAF.q3
    (qaU (rankOne ℝ v v))) = _
  rw [qEH, KAF.qdU]
theorem qHy {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (KAB.q8 A).PosDef) (v : q0 n 4) :
    inner ℝ v (q1c A v) = KAB.qa n A * q2j A v := by
  rw [qHx, q2j]
  exact (mul_div_cancel₀ _ (KAB.q58 A hA).ne').symm
theorem qq4803 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : (KAB.q8 A).PosDef)
    {a B lam L : ℝ} (_ : 0 ≤ a) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hdet : a ≤ KAB.qa n A ∧ KAB.qa n A ≤ B)
    (hell : ∀ v : q0 n 4,
      lam * ‖v‖ ^ 2 ≤ q2j A v ∧ q2j A v ≤ L * ‖v‖ ^ 2)
    (v : q0 n 4) :
    (a * lam) * ‖v‖ ^ 2 ≤ inner ℝ v (q1c A v) ∧
      inner ℝ v (q1c A v) ≤ (B * L) * ‖v‖ ^ 2 := by
  rw [qHy A hA]
  have hp : 0 ≤ KAB.qa n A := (KAB.q58 A hA).le
  constructor
  · calc
      (a * lam) * ‖v‖ ^ 2 = a * (lam * ‖v‖ ^ 2) := by ring
      _ ≤ KAB.qa n A * q2j A v :=
        mul_le_mul hdet.1 (hell v).1 (mul_nonneg hlam (sq_nonneg _)) hp
  · calc
      KAB.qa n A * q2j A v ≤ KAB.qa n A * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hell v).2 hp
      _ ≤ B * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hdet.2 (mul_nonneg hL (sq_nonneg _))
      _ = (B * L) * ‖v‖ ^ 2 := by ring
end KAE
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qHK (D R A : E →L[ℝ] E) :
    q46 (D + R) A = q46 D A + q46 R A := by
  simp [q46, ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add]
omit [FiniteDimensional ℝ E] in
theorem qHL (t : ℝ) (D A : E →L[ℝ] E) :
    q46 (t • D) A = t * q46 D A := by
  simp [q46, ContinuousLinearMap.toLinearMap_smul]
omit [FiniteDimensional ℝ E] in
theorem qq4836 (D A : E →L[ℝ] E) : q46 (-D) A = -q46 D A := by
  simp [q46, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg]
theorem qHM (A : E →L[ℝ] E) (v : E) :
    q46 (rankOne ℝ v v) A = inner ℝ v (A v) := by
  rw [← qmR A v v]
  exact LinearMap.trace_mul_comm ℝ A.toLinearMap (rankOne ℝ v v).toLinearMap
theorem qHN (D A : E →L[ℝ] E) :
    |q46 D A| ≤ Module.finrank ℝ E * ‖A‖ * ‖D‖ := by
  have hm := mul_le_mul_of_nonneg_left (A.opNorm_comp_le D) (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (qn6 (A.comp D)).trans
    (by simpa only [mul_assoc] using hm)
theorem qq4837 (A B R : E →L[ℝ] E) (v : E) {t delta lam N : ℝ}
    (_ : 0 ≤ lam) (_ : 0 ≤ N)
    (hA : lam ≤ inner ℝ v (A v)) (hB : lam ≤ inner ℝ v (B v))
    (hAn : ‖A‖ ≤ N) (hBn : ‖B‖ ≤ N)
    (hupper : delta ≤ q46 (t • rankOne ℝ v v + R) A)
    (hlower : -delta ≤ q46 (-(t • rankOne ℝ v v + R)) B) :
    lam * |t| ≤ |delta| + Module.finrank ℝ E * N * ‖R‖ := by
  have hRA : |q46 R A| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (qHN R A).trans (by gcongr)
  have hRB : |q46 R B| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (qHN R B).trans (by gcongr)
  rw [qHK, qHL, qHM] at hupper
  rw [qq4836, qHK, qHL, qHM] at hlower
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hmul := mul_le_mul_of_nonneg_left hB ht
    linarith [le_abs_self delta, neg_abs_le (q46 R B)]
  · rw [abs_of_nonpos ht]
    have hmul := mul_le_mul_of_nonpos_left hA ht
    linarith [neg_abs_le delta, le_abs_self (q46 R A)]
end KAD
end
end
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qHO {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAB.q8 A).PosDef) (hB : (KAB.q8 B).PosDef) :
    Real.log (KAB.qa n B) - Real.log (KAB.qa n A) ≤
      KAB.qr n A (B - A) / KAB.qa n A := by
  have hD : (B - A).IsHermitian :=
    (KAB.q51 hB.isHermitian).sub
      (KAB.q51 hA.isHermitian)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (KAB.q8 (A + t • (B - A))).PosDef := by
    have hh := KAB.qq3983 n hA hB (sub_nonneg.mpr ht.2) ht.1
      (show (1 - t) + t = 1 by ring)
    have he : (1 - t) • A + t • B = A + t • (B - A) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [he] at hh
  have hc := KAB.qq3982 A (B - A) 0 1 hD hpos
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ (A + t • (B - A)) i j) ((B - A) i j) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (A i j)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const ((B - A) i j)) using 1
    simp
  have hder : HasDerivAt (fun t : ℝ ↦ KAB.qa n (A + t • (B - A)))
      (KAB.qr n A (B - A)) 0 := by
    simpa only [zero_smul, add_zero] using
      KAB.qbj n (fun t : ℝ ↦ A + t • (B - A)) (B - A) 0 hentry
  have hlog := hder.log (by
    simpa only [zero_smul, add_zero] using (KAB.q58 A hA).ne')
  have hs := hc.slope_le_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one hlog
  have hab : A + (B - A) = B := by abel
  simpa [slope, hab] using hs
end KAE
end
end
section
noncomputable section
namespace KAD
open KAE KAF KAB InnerProductSpace
open scoped Matrix ComplexOrder
theorem qHP {n : ℕ} {f g : KAE.q0 n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : KAE.q0 n 4)
    (hfx : (KAB.q8 (KAE.q4 KAF.q3 f x)).PosDef)
    (hgy : (KAB.q8 (KAE.q4 KAF.q3 g y)).PosDef) :
    Real.log (KAB.qa n (KAE.q4 KAF.q3 g y)) -
      Real.log (KAB.qa n (KAE.q4 KAF.q3 f x)) ≤
      q46 (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x)
        (KAE.qD (KAE.q4 KAF.q3 f x)) := by
  have hsym : (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric :=
    (q8d hg y).sub (q8d hf x)
  change _ ≤ q46 _ (q6v _ _)
  rw [qjg _ _ _ hsym, KAE.qmT]
  have he : KAF.qW KAF.q3
      (KAE.qaU (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x)) =
      KAE.q4 KAF.q3 g y - KAE.q4 KAF.q3 f x := by
    rw [map_sub, KAE.qjh hg,
      KAE.qjh hf]
    exact (KAE.qiG KAF.q3).map_sub (KAE.qT g y) (KAE.qT f x)
  rw [he]
  exact KAE.qHO _ _ hfx hgy
theorem qq4838 {n : ℕ} {f g : KAE.q0 n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : KAE.q0 n 4)
    (R : KAE.q0 n 4 →L[ℝ] KAE.q0 n 4) {t lam N : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N)
    (hfx : (KAB.q8 (KAE.q4 KAF.q3 f x)).PosDef)
    (hgy : (KAB.q8 (KAE.q4 KAF.q3 g y)).PosDef)
    (hA : lam ≤ inner ℝ v (KAE.qD (KAE.q4 KAF.q3 f x) v))
    (hB : lam ≤ inner ℝ v (KAE.qD (KAE.q4 KAF.q3 g y) v))
    (hAn : ‖KAE.qD (KAE.q4 KAF.q3 f x)‖ ≤ N)
    (hBn : ‖KAE.qD (KAE.q4 KAF.q3 g y)‖ ≤ N)
    (hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ v v + R) :
    |t| ≤ (|Real.log (KAB.qa n (KAE.q4 KAF.q3 g y)) -
      Real.log (KAB.qa n (KAE.q4 KAF.q3 f x))| +
      Module.finrank ℝ (KAE.q0 n 4) * N * ‖R‖) / lam := by
  apply (le_div_iff₀ hlam).mpr
  have ha := qHP hf hg x y hfx hgy
  have hb := qHP hg hf y x hgy hfx
  rw [hdecomp] at ha
  have hreverse : fderiv ℝ (gradient f) x - fderiv ℝ (gradient g) y =
      -(t • rankOne ℝ v v + R) := by rw [← hdecomp]; abel
  rw [hreverse] at hb
  have hb' : -(Real.log (KAB.qa n (KAE.q4 KAF.q3 g y)) -
      Real.log (KAB.qa n (KAE.q4 KAF.q3 f x))) ≤
      q46 (-(t • rankOne ℝ v v + R))
        (KAE.qD (KAE.q4 KAF.q3 g y)) := by linarith
  have hh := qq4837 _ _ R v hlam.le hN hA hB hAn hBn ha hb'
  nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace KAE KAF KAB
open scoped Matrix ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def q28 (Q H : E →L[ℝ] E) : E →L[ℝ] E := Q.adjoint.comp (H.comp Q)
theorem qq4839 (Q : E →L[ℝ] E) (v : E) :
    q28 Q (rankOne ℝ v v) = rankOne ℝ (Q.adjoint v) (Q.adjoint v) := by
  ext x
  simp only [q28, ContinuousLinearMap.comp_apply, rankOne_apply, map_smul]
  rw [ContinuousLinearMap.adjoint_inner_left]
theorem qjQ (Q H : E →L[ℝ] E) :
    ‖q28 Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith
theorem qnM (Q H K : E →L[ℝ] E) :
    q28 Q (H - K) = q28 Q H - q28 Q K := by
  ext x; simp [q28]
theorem qq4840 (Q H : E →L[ℝ] E) (t : ℝ) :
    q28 Q (t • H) = t • q28 Q H := by
  ext x; simp [q28]
theorem qq4841 (D H Q : E →L[ℝ] E) (v : E) (t : ℝ)
    {C Err Rem : ℝ} (hC : 0 ≤ C) (hQ : ‖Q‖ ≤ C)
    (hErr : ‖D - q28 Q H‖ ≤ Err)
    (hRem : ‖H - t • rankOne ℝ v v‖ ≤ Rem) :
    ‖D - t • rankOne ℝ (Q.adjoint v) (Q.adjoint v)‖ ≤ Err + C ^ 2 * Rem := by
  have hid : D - t • rankOne ℝ (Q.adjoint v) (Q.adjoint v) =
      (D - q28 Q H) + q28 Q (H - t • rankOne ℝ v v) := by
    rw [qnM, qq4840, qq4839]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add hErr
  apply (qjQ Q _).trans
  exact mul_le_mul (by nlinarith [norm_nonneg Q]) hRem (norm_nonneg _) (sq_nonneg C)
theorem qHQ {n : ℕ} {f g : KAE.q0 n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : KAE.q0 n 4)
    (Q J H : KAE.q0 n 4 →L[ℝ] KAE.q0 n 4) {t lam N C Err Rem F : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N) (hC : 0 < C) (hv : ‖v‖ = 1)
    (hQJ : Q.comp J = ContinuousLinearMap.id ℝ (KAE.q0 n 4))
    (hQ : ‖Q‖ ≤ C) (hJ : ‖J‖ ≤ C)
    (hfx : (KAB.q8 (KAE.q4 KAF.q3 f x)).PosDef)
    (hgy : (KAB.q8 (KAE.q4 KAF.q3 g y)).PosDef)
    (hA : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (KAE.qD (KAE.q4 KAF.q3 f x) w))
    (hB : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (KAE.qD (KAE.q4 KAF.q3 g y) w))
    (hAn : ‖KAE.qD (KAE.q4 KAF.q3 f x)‖ ≤ N)
    (hBn : ‖KAE.qD (KAE.q4 KAF.q3 g y)‖ ≤ N)
    (hErr : ‖(fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x) - q28 Q H‖ ≤ Err)
    (hRem : ‖H - t • rankOne ℝ v v‖ ≤ Rem)
    (hlog : |Real.log (KAB.qa n (KAE.q4 KAF.q3 g y)) -
      Real.log (KAB.qa n (KAE.q4 KAF.q3 f x))| ≤ F) :
    ‖fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x‖ ≤
      C ^ 2 * ((F + Module.finrank ℝ (KAE.q0 n 4) * N * (Err + C ^ 2 * Rem)) /
        (lam / C ^ 2)) + (Err + C ^ 2 * Rem) := by
  let ξ := Q.adjoint v
  let R := (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x) - t • rankOne ℝ ξ ξ
  have hR : ‖R‖ ≤ Err + C ^ 2 * Rem := qq4841 _ H Q v t hC.le hQ hErr hRem
  have hadj : J.adjoint.comp Q.adjoint = ContinuousLinearMap.id ℝ (KAE.q0 n 4) := by
    have hh := congrArg (ContinuousLinearMap.adjoint :
      (KAE.q0 n 4 →L[ℝ] KAE.q0 n 4) → _) hQJ
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using hh
  have hlo : 1 ≤ C * ‖ξ‖ := by
    simpa only [hv] using qFe Q.adjoint J.adjoint hadj
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hJ) v
  have hhi : ‖ξ‖ ≤ C := by
    have hh := (Q.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hQ) (norm_nonneg v))
    simpa only [hv, mul_one] using hh
  have hc : lam / C ^ 2 ≤ lam * ‖ξ‖ ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh : 1 ≤ C ^ 2 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (C * ‖ξ‖ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hh hlam.le]
  have ht := qq4838 hf hg x y ξ R (div_pos hlam (sq_pos_of_pos hC)) hN
    hfx hgy (hc.trans (hA ξ)) (hc.trans (hB ξ)) hAn hBn (by dsimp [R]; abel)
  have ht' : |t| ≤ (F + Module.finrank ℝ (KAE.q0 n 4) * N * (Err + C ^ 2 * Rem)) /
      (lam / C ^ 2) := ht.trans (div_le_div_of_nonneg_right
        (add_le_add hlog (mul_le_mul_of_nonneg_left hR (by positivity))) (by positivity))
  have hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ ξ ξ + R := by
    dsimp [R]; abel
  rw [hdecomp]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hR
  rw [norm_smul, norm_rankOne]
  have hs : ‖ξ‖ * ‖ξ‖ ≤ C ^ 2 := by nlinarith [norm_nonneg ξ]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg t)).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left ht' (sq_nonneg C))
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem q9Y (v : E) : Convex ℝ (qf v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hx' : x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx.1
    have hy' : y ∈ Metric.closedBall (0 : E) 1 := by simpa using hy.1
    simpa using (convex_closedBall (0 : E) 1) hx' hy' ha hb hab
  · simpa [inner_add_right, real_inner_smul_right] using
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem qHR (v : E) (hv : ‖v‖ = 1) {u : E → ℝ} {G : ℝ}
    (hu : ∀ x ∈ qf v, DifferentiableAt ℝ u x)
    (hgrad : ∀ x ∈ qf v, ‖fderiv ℝ u x‖ ≤ G)
    (hzero : ∀ x, ‖x‖ ≤ 1 → inner ℝ v x = 0 → u x = 0) :
    ∀ x ∈ qf v, (-G) * inner ℝ v x ≤ u x ∧ u x ≤ G * inner ℝ v x := by
  intro x hx
  let z := x - (inner ℝ v x) • v
  have hz : ‖z‖ ≤ 1 := (qm3 v x hv).trans hx.1
  have hperp : inner ℝ v z = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, hv]
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le hu hgrad (q9Y v)
    (show z ∈ qf v from ⟨hz, by simp [hperp]⟩) hx
  have he : x - z = (inner ℝ v x) • v := by dsimp only [z]; abel
  rw [hzero z hz hperp, sub_zero, Real.norm_eq_abs, he, norm_smul, hv, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hx.2] at hb
  exact ⟨by linarith [(abs_le.mp hb).1], (abs_le.mp hb).2⟩
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
theorem qq4842
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ qf v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ qf v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ qf v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ qf v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ qf v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ qf v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ qf v, ‖qP (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ qf v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (qP (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ qf v, ∀ w,
        inner ℝ w (qP (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ q2C v, |qp A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u (F z) (fderiv ℝ F z v) - fderiv ℝ u (F z') (fderiv ℝ F z' v)| ≤
          C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := qq3849 (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z z' hz hz' hvz hvz'
  let B := fun z => qP (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ qf v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ qf v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ qf v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ q2C v) : |qp B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ qf v := ⟨hz.1.le, hz.2.le⟩
    have hh := qFg A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := qHR v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ qf v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ qf v := ⟨by linarith, by simp [hvz']⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z z' hz hz' hvz hvz'
  rw [hWD z hzmem, hWD z' hzmem'] at hh
  exact hh
end KAD
end
end
section
noncomputable section
namespace KAD
open KAE InnerProductSpace Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq4843 {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    ‖fderiv ℝ (gradient (qh u T)) x -
        fderiv ℝ (gradient (KAE.qe u (T x))) x‖ ≤
      2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
      ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖ := by
  rw [qq4794 hu hT]
  have he : fderiv ℝ (gradient (KAE.qe u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x -
      fderiv ℝ (gradient (KAE.qe u (T x))) x =
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by abel
  rw [he]
  have h1 := (fderiv ℝ T x).adjoint.opNorm_comp_le (fderiv ℝ (gradient u) x)
  rw [ContinuousLinearMap.adjoint.norm_map] at h1
  have h2 := (fderiv ℝ (gradient u) x).opNorm_comp_le (fderiv ℝ T x)
  have h3 := qto (x := x) (fderiv ℝ u x) hT.contDiffAt
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by nlinarith)
theorem qq4844 (A : E → E →L[ℝ] E) {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    |qp A (qh u T) x| ≤
      |qp A (KAE.qe u (T x)) x| +
      Module.finrank ℝ E * ‖A x‖ *
        (2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖) := by
  let D := fderiv ℝ (gradient (qh u T)) x -
    fderiv ℝ (gradient (KAE.qe u (T x))) x
  have he : qp A (qh u T) x -
      qp A (KAE.qe u (T x)) x =
      LinearMap.trace ℝ E ((A x).comp D).toLinearMap := by
    simp [qp, D, ContinuousLinearMap.comp_sub, ContinuousLinearMap.toLinearMap_sub]
  have ht := (qn6 ((A x).comp D)).trans
    (mul_le_mul_of_nonneg_left ((A x).opNorm_comp_le D) (Nat.cast_nonneg _))
  have hb := mul_le_mul_of_nonneg_left (qq4843 hu hT x)
    (mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) (norm_nonneg (A x)))
  have htriangle := abs_sub_le (qp A (qh u T) x)
    (qp A (KAE.qe u (T x)) x) 0
  rw [sub_zero, sub_zero, he] at htriangle
  dsimp only [D] at ht
  nlinarith
theorem qq4845 {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (x : E) :
    ‖fderiv ℝ (qh u T) x‖ ≤
      ‖fderiv ℝ u x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ (gradient u) x‖ * ‖T x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he := qu8 hu hT v x
  change fderiv ℝ (qh u T) x v = _ at he
  rw [he, ← q6w hu.contDiffAt]
  have h1 := (fderiv ℝ u x).le_opNorm (fderiv ℝ T x v)
  have h2 := (fderiv ℝ T x).le_opNorm v
  have h3 := abs_real_inner_le_norm (fderiv ℝ (gradient u) x v) (T x)
  have h4 := (fderiv ℝ (gradient u) x).le_opNorm v
  have hh := norm_add_le (fderiv ℝ u x (fderiv ℝ T x v))
    (inner ℝ (fderiv ℝ (gradient u) x v) (T x))
  calc
    _ ≤ ‖fderiv ℝ u x (fderiv ℝ T x v)‖ + |inner ℝ (fderiv ℝ (gradient u) x v) (T x)| := hh
    _ ≤ ‖fderiv ℝ u x‖ * (‖fderiv ℝ T x‖ * ‖v‖) +
        (‖fderiv ℝ (gradient u) x‖ * ‖v‖) * ‖T x‖ :=
      add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
        (h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)))
    _ = _ := by ring
theorem qq4846 {n : ℕ}
    {u f : KAE.q0 n 4 → ℝ} {T : KAE.q0 n 4 → KAE.q0 n 4}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) {x : KAE.q0 n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => KAB.qa n (KAE.q4 KAF.q3 u y))
      =ᶠ[nhds x] f) :
    |qp (fun y => KAE.qD (KAE.q4 KAF.q3 u y))
      (qh u T) x| ≤
    ‖fderiv ℝ f x‖ * ‖T x‖ / |f x| +
      Module.finrank ℝ (KAE.q0 n 4) *
        ‖KAE.qD (KAE.q4 KAF.q3 u x)‖ *
        (2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖) := by
  have hd := KAE.q29 hu (m := 2) (by norm_num) (T x)
  have hid : qp (fun y => KAE.qD (KAE.q4 KAF.q3 u y))
      (KAE.qe u (T x)) x = KAE.qe f (T x) x / f x := by
    rw [KAE.qt7 _ hd, KAE.qff hu (T x) hf heq,
      heq.eq_of_nhds]
  have hb := qq4844
    (fun y => KAE.qD (KAE.q4 KAF.q3 u y)) hu hT x
  rw [hid, abs_div] at hb
  exact hb.trans (add_le_add
    (div_le_div_of_nonneg_right (show |KAE.qe f (T x) x| ≤
      ‖fderiv ℝ f x‖ * ‖T x‖ from (fderiv ℝ f x).le_opNorm (T x)) (abs_nonneg _)) le_rfl)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE KAF KAB
open scoped Topology
def qgv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (T F : E → E) (v z : E) : ℝ :=
  fderiv ℝ (qh u T) (F z) (fderiv ℝ F z v)
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem quj {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    toDual ℝ E (fderiv ℝ (gradient f) x v) = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  exact q8Q hf x v w
theorem q96 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  rw [← quj hf x v]
  exact ((toDual ℝ E).norm_map _).symm
theorem q9Z {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  simp only [sub_apply]
  rw [← quj hf x v, ← quj hf y v, ← map_sub]
  exact ((toDual ℝ E).norm_map _).symm
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
section Norms
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem qb7 {g : E → F} (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro v w
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh
end Norms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance qq6138 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6139 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6140 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6141 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem qHS (A : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ (A v) w| ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  by_cases hz : A v = 0
  · simpa [hz] using hC
  have hp : 0 < ‖A v‖ := norm_pos_iff.mpr hz
  let w := ‖A v‖⁻¹ • A v
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (A v) w = ‖A v‖ := by
    simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simpa only [hi, abs_of_nonneg (norm_nonneg _)] using h v w hv.le hw
def q3r (u : E → ℝ) (G : E → E) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient (fun y => fderiv ℝ u (G z) (G y))) z
theorem qq4847 {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z v w : E) :
    inner ℝ (q3r u G z v) w =
      fderiv ℝ u (G z) (fderiv ℝ (fderiv ℝ G) z v w) := by
  have hL : ContDiff ℝ 2 (fun y => fderiv ℝ u (G z) (G y)) := (fderiv ℝ u (G z)).contDiff.comp hG
  rw [q3r, q6w hL.contDiffAt,
    qjm _ hG.contDiffAt]
theorem quk {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z z' : E) :
    ‖q3r u G z - q3r u G z'‖ ≤
      ‖fderiv ℝ u (G z) - fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z‖ +
      ‖fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) z'‖ := by
  apply qHS _ (by positivity)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left, qq4847 hG]
  let L := fderiv ℝ u (G z)
  let L' := fderiv ℝ u (G z')
  let B := fderiv ℝ (fderiv ℝ G) z
  let B' := fderiv ℝ (fderiv ℝ G) z'
  have hid : L (B v w) - L' (B' v w) = (L - L') (B v w) + L' ((B - B') v w) := by
    simp only [sub_apply, map_sub]
    ring
  change |L (B v w) - L' (B' v w)| ≤ _
  rw [hid]
  have hb : ‖B v w‖ ≤ ‖B‖ := by
    exact (B.le_opNorm₂ v w).trans (by nlinarith [norm_nonneg B, mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  have hb' : ‖(B - B') v w‖ ≤ ‖B - B'‖ := by
    exact ((B - B').le_opNorm₂ v w).trans
      (by nlinarith [norm_nonneg (B - B'), mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact ((L - L').le_opNorm (B v w)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (L'.le_opNorm ((B - B') v w)).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
omit [FiniteDimensional ℝ E] in
theorem qul {G : E → E} (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z‖ ≤ ‖iteratedFDeriv ℝ 3 G z‖ := by
  have h := qb7 (g := fderiv ℝ G) z
  simpa only [norm_iteratedFDeriv_fderiv] using h
theorem qHT {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖q3r u G z - q3r u G z'‖ ≤ (V ^ 3 + V ^ 2) * ‖z - z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ V ^ 2 := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← q96 hu] at hh
    exact hh.trans (by nlinarith [mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hV])
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (qul y).trans (hG3 y hy)) hS hz' hz
  apply (quk (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((qb7 z).trans (hG2 z hz))
    (norm_nonneg _) (by positivity : 0 ≤ V ^ 2 * ‖z - z'‖)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hV
  nlinarith
theorem qq4848 {f : E → ℝ} {S : Set E} {V : ℝ}
    (hf : ContDiff ℝ 3 f) (hS : Convex ℝ S)
    (h3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 f x‖ ≤ V)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ V * ‖x - y‖ := by
  have hDf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD2f : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hDf.fderiv_right (by norm_num)
  have hbound (z) (hz : z ∈ S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ V := by
    have hh := qb7 (g := fderiv ℝ f) z
    have hh' : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ ‖iteratedFDeriv ℝ 3 f z‖ := by
      simpa only [norm_iteratedFDeriv_fderiv] using hh
    exact hh'.trans (h3 z hz)
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ S) => hD2f.differentiable (by norm_num) z) hbound hS hy hx
  apply le_trans _ hd
  apply qHS _ (norm_nonneg _)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left,
    q6w (hf.of_le (by norm_num)).contDiffAt]
  change ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) v w‖ ≤ _
  apply (ContinuousLinearMap.le_opNorm₂ _ v w).trans
  nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y),
    mul_le_mul hv hw (norm_nonneg _) zero_le_one]
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq4849 (Q H K : E →L[ℝ] E) :
    q28 Q (H + K) = q28 Q H + q28 Q K := by
  ext x; simp [q28]
theorem qHU (Q J A : E →L[ℝ] E)
    (hJQ : J.comp Q = ContinuousLinearMap.id ℝ E) :
    q28 Q (q28 J A) = A := by
  have hadj : Q.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using
      congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → _) hJQ
  have ha : Q.adjoint * J.adjoint = 1 := hadj
  have hj : J * Q = 1 := hJQ
  change Q.adjoint * ((J.adjoint * (A * J)) * Q) = A
  calc
    _ = (Q.adjoint * J.adjoint) * A * (J * Q) := by noncomm_ring
    _ = A := by rw [ha, hj, one_mul, mul_one]
theorem qum (J K A : E →L[ℝ] E) :
    ‖q28 J A - q28 K A‖ ≤
      ‖J - K‖ * ‖A‖ * ‖J‖ + ‖K‖ * ‖A‖ * ‖J - K‖ := by
  have hid : q28 J A - q28 K A =
      (J.adjoint - K.adjoint) * A * J + K.adjoint * A * (J - K) := by
    change J.adjoint * (A * J) - K.adjoint * (A * K) = _
    noncomm_ring
  rw [hid]
  have h1 := (norm_mul_le ((J.adjoint - K.adjoint) * A) J).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (J.adjoint - K.adjoint) A) (norm_nonneg _))
  have h2 := (norm_mul_le (K.adjoint * A) (J - K)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le K.adjoint A) (norm_nonneg _))
  have hn : ‖J.adjoint - K.adjoint‖ = ‖J - K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simpa only [hn, ContinuousLinearMap.adjoint.norm_map] using
    (norm_add_le _ _).trans (add_le_add h1 h2)
theorem qHV {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) (Q : E →L[ℝ] E)
    (hQ : ‖Q‖ ≤ V) (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ E) :
    ‖(fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')) -
      q28 Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z')‖ ≤
      (3 * V ^ 5 + V ^ 4) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : (A - B) -
      q28 Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z') =
      q28 Q ((q28 K B - q28 J B) -
        (q3r u G z - q3r u G z')) := by
    rw [qeI hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      qeI hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (A - B) - q28 Q
      ((q28 J A + q3r u G z) -
        (q28 K B + q3r u G z')) = _
    simp only [qnM, qq4849,
      qHU Q J A hJQ, qHU Q J B hJQ]
    abel
  change ‖(A - B) - _‖ ≤ _
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (qb7 y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖q28 K B - q28 J B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    rw [norm_sub_rev]
    apply (qum J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := qHT hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hinner := (norm_sub_le _ _).trans (add_le_add hvar hcur)
  apply (qjQ Q _).trans
  have hq2 : ‖Q‖ ^ 2 ≤ V ^ 2 := by nlinarith [norm_nonneg Q]
  have hh := mul_le_mul hq2 hinner (norm_nonneg _) (sq_nonneg V)
  nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Filter Set InnerProductSpace KAE KAF KAB
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qnN {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (T : E → E) : qh (fun x => f x - g x) T =
      fun x => qh f T x - qh g T x := by
  funext x
  unfold qh
  rw [show fderiv ℝ (fun x => f x - g x) x = fderiv ℝ f x - fderiv ℝ g x from
    ((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv]
  rfl
theorem qHW (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    qp A (fun y => f y - g y) x = qp A f x - qp A g x := by
  simpa only [neg_one_smul, sub_eq_add_neg, neg_one_mul] using qbB A hf hg (-1) x
theorem qq4850 (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) :
    |qp A f x| ≤ Module.finrank ℝ E * ‖A x‖ * ‖fderiv ℝ (gradient f) x‖ := by
  have hb := mul_le_mul_of_nonneg_left ((A x).opNorm_comp_le (fderiv ℝ (gradient f) x))
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (qn6 ((A x).comp (fderiv ℝ (gradient f) x))).trans
    (by simpa only [mul_assoc] using hb)
theorem qHX {n : ℕ}
    {ψ B f : KAE.q0 n 4 → ℝ} {T : KAE.q0 n 4 → KAE.q0 n 4}
    (hψ : ContDiff ℝ 3 ψ) (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) {x : KAE.q0 n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => KAB.qa n (KAE.q4 KAF.q3 ψ y)) =ᶠ[𝓝 x] f) :
    |qp (fun y => KAE.qD (KAE.q4 KAF.q3 ψ y))
      (qh (fun y => ψ y - B y) T) x| ≤
      ‖fderiv ℝ f x‖ * ‖T x‖ / |f x| +
      Module.finrank ℝ (KAE.q0 n 4) * ‖KAE.qD (KAE.q4 KAF.q3 ψ x)‖ *
        (2 * ‖fderiv ℝ (gradient ψ) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ ψ x‖ * ‖iteratedFDeriv ℝ 2 T x‖ +
          ‖fderiv ℝ (gradient (qh B T)) x‖) := by
  rw [qnN (hψ.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    qHW _ (q3q hψ hT (by norm_num))
      (q3q hB hT (by norm_num))]
  have hmain := qq4846 hψ hT hf heq
  have hback := qq4850
    (fun y => KAE.qD (KAE.q4 KAF.q3 ψ y)) (qh B T) x
  have ht := abs_sub_le
    (qp (fun y => KAE.qD (KAE.q4 KAF.q3 ψ y)) (qh ψ T) x)
    0 (qp (fun y => KAE.qD (KAE.q4 KAF.q3 ψ y)) (qh B T) x)
  simp only [sub_zero, zero_sub, abs_neg] at ht
  nlinarith
theorem qHY {ψ B : E → ℝ} {T : E → E}
    (hψ : ContDiff ℝ 3 ψ) (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) (x : E) :
    ‖fderiv ℝ (qh (fun y => ψ y - B y) T) x‖ ≤
      ‖fderiv ℝ ψ x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ (gradient ψ) x‖ * ‖T x‖ +
        ‖fderiv ℝ (qh B T) x‖ := by
  have hp := (q3q hψ hT (by norm_num)).differentiable (by norm_num) x
  have hb := (q3q hB hT (by norm_num)).differentiable (by norm_num) x
  rw [qnN (hψ.differentiable (by norm_num)) (hB.differentiable (by norm_num))]
  rw [show fderiv ℝ (fun y => qh ψ T y - qh B T y) x =
    fderiv ℝ (qh ψ T) x - fderiv ℝ (qh B T) x from
      (hp.hasFDerivAt.sub hb.hasFDerivAt).fderiv]
  exact (norm_sub_le _ _).trans (add_le_add
    (qq4845 (hψ.of_le (by norm_num)) (hT.differentiable (by norm_num)) x) le_rfl)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE KAF KAB
open scoped Topology
theorem qq4851 {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : KAE.q0 n 4), ‖v‖ = 1 →
      ∀ (P F T : KAE.q0 n 4 → KAE.q0 n 4)
        (u B f : KAE.q0 n 4 → ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 3 B → ContDiff ℝ 2 T →
      (∀ z ∈ qf v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ qf v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ qf v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ qf v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖T (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ T (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (qh B T) (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (gradient (qh B T)) (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ qf v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ qf v, ‖KAE.qD (KAE.q4 KAF.q3 u (F z))‖ ≤ V) →
      (∀ z ∈ qf v, ‖qP (fderiv ℝ P (F z))
        (KAE.qD (KAE.q4 KAF.q3 u (F z)))‖ ≤ V) →
      (∀ z ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (qP (fderiv ℝ P (F z))
          (KAE.qD (KAE.q4 KAF.q3 u (F z))) w)) →
      (∀ z ∈ qf v, ∀ w, inner ℝ w
        (qP (fderiv ℝ P (F z))
          (KAE.qD (KAE.q4 KAF.q3 u (F z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ q2C v, DifferentiableAt ℝ f (F z)) →
      (∀ z ∈ q2C v, ‖fderiv ℝ f (F z)‖ / |f (F z)| ≤ V) →
      (∀ z ∈ q2C v,
        (fun y => KAB.qa n (KAE.q4 KAF.q3 u y)) =ᶠ[𝓝 (F z)] f) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → qh (fun y => u y - B y) T (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |qgv (fun y => u y - B y) T F v z - qgv (fun y => u y - B y) T F v z'| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := qq4842 (ι := Fin n × Fin 4) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Module.finrank ℝ (KAE.q0 n 4)
  let W := max V (max (2 * V ^ 2 + V) (V ^ 2 + d * V * (3 * V ^ 2 + V)))
  have hVW : V ≤ W := le_max_left _ _
  have h2W : 2 * V ^ 2 + V ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h3W : V ^ 2 + d * V * (3 * V ^ 2 + V) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv P F T u B f hu hB hT hF hP hinv hDu hD2u hT0 hT1 hT2 hBack1 hBack2 hF1 hF2 hA hBB hlo hhi hf hf1 heq hzero
  have hfield : ContDiff ℝ 2 (qh (fun y => u y - B y) T) :=
    q3q (hu.sub hB) hT (by norm_num)
  apply hholder v hv (fun y => KAE.qD (KAE.q4 KAF.q3 u y)) P F
    (qh (fun y => u y - B y) T) hF (fun _ _ => hfield.contDiffAt) hP hinv _
    (fun z hz => (hF1 z hz).trans hVW) (fun z hz => (hF2 z hz).trans hVW)
    (fun z hz => (hBB z hz).trans hVW) hlo hhi _ hzero
  · intro z hz
    apply (qHY hu hB hT (F z)).trans
    apply le_trans _ h2W
    have h1 := mul_le_mul (hDu z hz) (hT1 z hz) (norm_nonneg _) hV
    have h2 := mul_le_mul (hD2u z hz) (hT0 z hz) (norm_nonneg _) hV
    have h3 := hBack1 z hz
    nlinarith
  · intro z hz
    have hzc : z ∈ qf v := ⟨hz.1.le, hz.2.le⟩
    apply (qHX hu hB hT (hf z hz) (heq z hz)).trans
    apply le_trans _ h3W
    have h0 : ‖fderiv ℝ f (F z)‖ * ‖T (F z)‖ / |f (F z)| ≤ V ^ 2 := by
      rw [mul_div_right_comm]
      have h := mul_le_mul (hf1 z hz) (hT0 z hzc) (norm_nonneg _) hV
      nlinarith
    have h1 : 2 * ‖fderiv ℝ (gradient u) (F z)‖ * ‖fderiv ℝ T (F z)‖ +
        ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 T (F z)‖ +
        ‖fderiv ℝ (gradient (qh B T)) (F z)‖ ≤ 3 * V ^ 2 + V := by
      have h := mul_le_mul (hD2u z hzc) (hT1 z hzc) (norm_nonneg _) hV
      have h' := mul_le_mul (hDu z hzc) (hT2 z hzc) (norm_nonneg _) hV
      have h'' := hBack2 z hzc
      nlinarith
    apply add_le_add h0
    change d * ‖KAE.qD (KAE.q4 KAF.q3 u (F z))‖ * _ ≤ _
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hA z hzc) (Nat.cast_nonneg _)) h1
      (by positivity) (by positivity)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def q26 (F P : E → E) (e y : E) : E := fderiv ℝ F (P y) e
omit [FiniteDimensional ℝ E] in
theorem qjR {F P : E → E}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (e : E) :
    ContDiff ℝ 2 (q26 F P e) := by
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact (hDF.comp (hP.of_le (by norm_num))).clm_apply contDiff_const
omit [FiniteDimensional ℝ E] in
theorem qnO {F P : E → E} {u : E → ℝ}
    (hF : Differentiable ℝ F) (hu : Differentiable ℝ u) (e z : E)
    (hinv : P (F z) = z) :
    qh u (q26 F P e) (F z) =
      fderiv ℝ (fun y => u (F y)) z e := by
  rw [show fderiv ℝ (fun y => u (F y)) z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) from
      ((hu (F z)).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv]
  simp only [qh, q26, hinv, ContinuousLinearMap.comp_apply]
omit [FiniteDimensional ℝ E] in
theorem qnP {F P : E → E} {u : E → ℝ}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (e v z : E) (hinv : (fun y => P (F y)) =ᶠ[𝓝 z] id) :
    qgv u (q26 F P e) F v z =
      fderiv ℝ (fderiv ℝ (fun y => u (F y))) z v e := by
  have hT := qjR hF hP e
  have hW : ContDiff ℝ 2 (qh u (q26 F P e)) :=
    q3q hu hT (by norm_num)
  have hcomp : (fun y => qh u (q26 F P e) (F y)) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ (fun q => u (F q)) y e) := by
    filter_upwards [hinv] with y hy
    exact qnO (hF.differentiable (by norm_num))
      (hu.differentiable (by norm_num)) e y hy
  have hder := hcomp.fderiv_eq (𝕜 := ℝ)
  have hl : fderiv ℝ (fun y => qh u (q26 F P e) (F y)) z =
      (fderiv ℝ (qh u (q26 F P e)) (F z)).comp (fderiv ℝ F z) :=
    ((hW.differentiable (by norm_num) (F z)).hasFDerivAt.comp z
      (hF.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hUF : ContDiff ℝ 3 (fun y => u (F y)) := hu.comp hF
  have hDUF : ContDiff ℝ 2 (fderiv ℝ (fun y => u (F y))) := hUF.fderiv_right (by norm_num)
  have hr := ((hDUF.differentiable (by norm_num) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const e z)).fderiv
  rw [hl, hr] at hder
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L v) hder
  simpa [qgv] using hh
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qun {u : E → ℝ} {z : E} (hu : DifferentiableAt ℝ u z)
    {v e : E} (hv : ‖v‖ = 1) (hvz : inner ℝ v z = 0) (he : inner ℝ v e = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply KAE.qhj ell.hasStrictFDerivAt hell hu.hasFDerivAt _ he
  filter_upwards [hzero] with y hy hlevel
  exact hy (hlevel.trans hvz)
theorem qq4852 {u : E → ℝ} (hu : Differentiable ℝ u)
    {v z e : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (he : inner ℝ v e = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply KAE.qhj ell.hasStrictFDerivAt hell (hu z).hasFDerivAt _ he
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)] with y hy
  intro hlevel
  apply hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le)
  change inner ℝ v y = inner ℝ v z at hlevel
  exact hlevel.trans hvz
theorem qHZ {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {v z e f : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (he : inner ℝ v e = 0) (hf : inner ℝ v f = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) z e f = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  have hl : ∀ᶠ y in 𝓝 z, ell y = ell z → u y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)] with y hy
    intro hlevel
    apply hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le)
    exact hlevel.trans hvz
  obtain ⟨a, ha⟩ := KAE.qhk
    (by simpa only [ell.hasFDerivAt.fderiv] using ell.hasStrictFDerivAt (x := z))
    (by simpa only [ell.hasFDerivAt.fderiv] using hell) (hu.differentiable (by norm_num) z) hl
  have hder : fderiv ℝ (ell : E → ℝ) = fun _ => ell := funext fun y => ell.hasFDerivAt.fderiv
  have hh := KAE.qkY (x := z) (v := e) (z := f) ell.contDiff hu
    (by simpa only [hder] using hell) hl ha
    (by rw [hder]; exact he) (by rw [hder]; exact hf)
  simpa [hder] using hh
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace KAE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qI0 (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, inner ℝ ν v = 0 → inner ℝ ν w = 0 →
      |inner ℝ (H v) w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, inner ℝ ν v = 0 → |inner ℝ (H ν) v| ≤ M * ‖v‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 4 * T + 4 * M := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (toDual ℝ E).toContinuousLinearMap.comp H
  let R := H - inner ℝ (H ν) ν • rankOne ℝ ν ν
  have hB (v w : E) : B v w = inner ℝ (H v) w := rfl
  have hs (v w : E) : B v w = B w v := by
    rw [hB, hB]
    exact (hH v w).trans (real_inner_comm v (H w)).symm
  have he (v w : E) : inner ℝ (R v) w =
      B v w - B ν ν * inner ℝ ν v * inner ℝ ν w := by
    simp only [R, sub_apply, smul_apply, rankOne_apply, inner_sub_left,
      real_inner_smul_left, hB]
    ring
  have hunit (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      |inner ℝ (R v) w| ≤ 4 * T + 4 * M := by
    rw [he]
    exact KAE.qsb B hν hv hw hs hT hM ht hm
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  change ‖R v‖ ≤ 4 * T + 4 * M
  by_cases hz : R v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖R v‖ := norm_pos_iff.mpr hz
  let w := (‖R v‖⁻¹ : ℝ) • R v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (R v) w = ‖R v‖ := by
    rw [show w = (‖R v‖⁻¹ : ℝ) • R v from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hb := hunit v w hv.le hw.le
  rwa [hi, abs_of_nonneg (norm_nonneg _)] at hb
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qI1 (ell : E →L[ℝ] ℝ) (v : E) {M : ℝ}
    (hb : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 → |ell e| ≤ M) :
    ∀ e, inner ℝ v e = 0 → |ell e| ≤ M * ‖e‖ := by
  intro e he
  by_cases hz : e = 0
  · simp [hz]
  have hp : 0 < ‖e‖ := norm_pos_iff.mpr hz
  let q := ‖e‖⁻¹ • e
  have hq : ‖q‖ ≤ 1 := by simp [q, norm_smul, hp.ne']
  have hvq : inner ℝ v q = 0 := by simp [q, real_inner_smul_right, he]
  have h := hb q hq hvq
  have heq : ell q = ‖e‖⁻¹ * ell e := by simp [q]
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hp)] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  calc
    |ell e| = ‖e‖ * (‖e‖⁻¹ * |ell e|) := by field_simp
    _ ≤ ‖e‖ * M := hh
    _ = M * ‖e‖ := mul_comm _ _
theorem qq4853 {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    {v z z' : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → w y = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ w) z v e - fderiv ℝ (fderiv ℝ w) z' v e| ≤ M) :
    let H := fderiv ℝ (gradient w) z - fderiv ℝ (gradient w) z'
    ‖H - inner ℝ (H v) v • rankOne ℝ v v‖ ≤ 4 * M := by
  dsimp only
  let H := fderiv ℝ (gradient w) z - fderiv ℝ (gradient w) z'
  have hH : H.toLinearMap.IsSymmetric :=
    (q8d hw z).sub (q8d hw z')
  have heval (a b : E) : inner ℝ (H a) b =
      fderiv ℝ (fderiv ℝ w) z a b - fderiv ℝ (fderiv ℝ w) z' a b := by
    simp only [H, sub_apply, inner_sub_left, q6w hw.contDiffAt]
  have ht (a b : E) (ha : inner ℝ v a = 0) (hb : inner ℝ v b = 0) : inner ℝ (H a) b = 0 := by
    rw [heval, qHZ hw hv hz hvz ha hb hzero,
      qHZ hw hv hz' hvz' ha hb hzero, sub_self]
  have hm' : ∀ e, inner ℝ v e = 0 → |inner ℝ (H v) e| ≤ M * ‖e‖ := by
    apply qI1 ((toDual ℝ E) (H v)) v
    intro e he hve
    change |inner ℝ (H v) e| ≤ M
    rw [heval]
    exact hm e he hve
  simpa [H] using qI0 H hv hH (le_refl 0) hM
    (fun a b ha hb => by rw [ht a b ha hb]; simp) hm'
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qgw {u B : E → ℝ} (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (x : E) :
    fderiv ℝ (gradient (fun y => u y - B y)) x =
      fderiv ℝ (gradient u) x - fderiv ℝ (gradient B) x := by
  have hgrad : gradient (fun y => u y - B y) = fun y => gradient u y - gradient B y := by
    funext y
    simpa only [neg_one_smul, sub_eq_add_neg] using qBo
      (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)) (-1) y
  rw [hgrad]
  exact ((qep hu x).hasFDerivAt.sub (qep hB x).hasFDerivAt).fderiv
theorem quo {B : E → ℝ} (hB : ContDiff ℝ 3 B)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (gradient B) x - fderiv ℝ (gradient B) y‖ ≤ C * ‖x - y‖ := by
  have hc : Continuous (fun x => ‖iteratedFDeriv ℝ 3 B x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hB.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx y hy
  apply qq4848 hB hconv _ hx hy
  intro z hz
  exact (by simpa using hC z hz : ‖iteratedFDeriv ℝ 3 B z‖ ≤ C).trans (le_max_right _ _)
theorem qq4854 {u B : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B)
    {v z z' : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = B y)
    {M Err : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u y - B y)) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u y - B y)) z' v e| ≤ M)
    (hBdiff : ‖fderiv ℝ (gradient B) z - fderiv ℝ (gradient B) z'‖ ≤ Err) :
    ∃ t : ℝ, ‖(fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) z') -
      t • rankOne ℝ v v‖ ≤ 4 * M + Err := by
  let H := fderiv ℝ (gradient (fun y => u y - B y)) z -
    fderiv ℝ (gradient (fun y => u y - B y)) z'
  let t := inner ℝ (H v) v
  have hrem : ‖H - t • rankOne ℝ v v‖ ≤ 4 * M :=
    qq4853 (hu.sub hB) hv hz hz' hvz hvz'
      (fun y hy hyv => sub_eq_zero.mpr (hzero y hy hyv)) hM hm
  have hid : (fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) z') - t • rankOne ℝ v v =
      (H - t • rankOne ℝ v v) + (fderiv ℝ (gradient B) z - fderiv ℝ (gradient B) z') := by
    dsimp only [H]
    rw [qgw hu hB, qgw hu hB]
    abel
  refine ⟨t, ?_⟩
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add hrem hBdiff)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qup {Q : E → E →L[ℝ] F} (hQ : ContDiff ℝ 2 Q)
    {e : E} (he : ‖e‖ ≤ 1) (x : E) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => Q y e) x‖ ≤ ‖iteratedFDeriv ℝ k Q x‖ := by
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F e
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖f e‖ ≤ 1 * ‖f‖
    calc
      ‖f e‖ ≤ ‖f‖ * ‖e‖ := f.le_opNorm e
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = 1 * ‖f‖ := by ring
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (L ∘ Q) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hQ.contDiffAt hk']
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _))
theorem qI2 {Q : E → E →L[ℝ] F} (hQ : ContDiff ℝ 2 Q)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E, ‖e‖ ≤ 1 → ∀ x ∈ K,
      ‖Q x e‖ ≤ C ∧ ‖fderiv ℝ (fun y => Q y e) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 2 (fun y => Q y e) x‖ ≤ C := by
  have hc1 : Continuous (fun x => ‖iteratedFDeriv ℝ 1 Q x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hQ.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun x => ‖iteratedFDeriv ℝ 2 Q x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hQ.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let C := max 1 (max C0 (max C1 C2))
  have h0 : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : C1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2 : C2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro e he x hx
  refine ⟨?_, ?_, ?_⟩
  · have hb := qup hQ he x (k := 0) (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hb
    exact hb.trans ((hC0 x hx).trans h0)
  · have hb := qup hQ he x (k := 1) (by norm_num)
    simp only [norm_iteratedFDeriv_one] at hb
    exact hb.trans ((by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ Q x‖ ≤ C1).trans h1)
  · have hc : ‖iteratedFDeriv ℝ 2 Q x‖ ≤ C2 := by simpa using hC2 x hx
    exact (qup hQ he x (by norm_num)).trans (hc.trans h2)
end General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qI3
    {G P : E → E} {B : E → ℝ} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hB : ContDiff ℝ 3 B) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E, ‖e‖ ≤ 1 → ∀ x ∈ K,
      ‖q26 G P e x‖ ≤ C ∧
      ‖fderiv ℝ (q26 G P e) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (q26 G P e) x‖ ≤ C ∧
      ‖fderiv ℝ (qh B (q26 G P e)) x‖ ≤ C ∧
      ‖fderiv ℝ (gradient (qh B (q26 G P e))) x‖ ≤ C := by
  let Q : E → E →L[ℝ] E := fun y => fderiv ℝ G (P y)
  have hQ : ContDiff ℝ 2 Q := (hG.fderiv_right (by norm_num)).comp (hP.of_le (by norm_num))
  let R : E → E →L[ℝ] ℝ := fun y => (fderiv ℝ B y).comp (Q y)
  have hR : ContDiff ℝ 2 R := (hB.fderiv_right (by norm_num)).clm_comp hQ
  obtain ⟨C1, hC1, hb1⟩ := qI2 hQ hK
  obtain ⟨C2, hC2, hb2⟩ := qI2 hR hK
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  intro e he x hx
  have h1 := hb1 e he x hx
  have h2 := hb2 e he x hx
  refine ⟨h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.2.1.trans (le_max_right _ _), ?_⟩
  have hW : ContDiff ℝ 2 (qh B (q26 G P e)) :=
    q3q hB (qjR hG hP e) (by norm_num)
  rw [q96 hW]
  exact (qb7 x).trans (h2.2.2.trans (le_max_right _ _))
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE KAF KAB
open scoped Topology
theorem qq4855 {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (P G : KAE.q0 n 4 → KAE.q0 n 4) (B : KAE.q0 n 4 → ℝ),
      ContDiff ℝ 3 P → ContDiff ℝ 3 G → ContDiff ℝ 3 B →
      ∀ V : ℝ, 0 ≤ V → ∃ C : ℝ, 0 < C ∧
      ∀ (v : KAE.q0 n 4), ‖v‖ = 1 →
      (∀ z ∈ qf v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      ∀ (u f : KAE.q0 n 4 → ℝ), ContDiff ℝ 3 u →
      (∀ z ∈ qf v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖KAE.qD (KAE.q4 KAF.q3 u (G z))‖ ≤ V) →
      (∀ z ∈ qf v, ‖qP (fderiv ℝ P (G z))
        (KAE.qD (KAE.q4 KAF.q3 u (G z)))‖ ≤ V) →
      (∀ z ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (qP (fderiv ℝ P (G z))
          (KAE.qD (KAE.q4 KAF.q3 u (G z))) w)) →
      (∀ z ∈ qf v, ∀ w, inner ℝ w
        (qP (fderiv ℝ P (G z))
          (KAE.qD (KAE.q4 KAF.q3 u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ q2C v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ q2C v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ q2C v,
        (fun y => KAB.qa n (KAE.q4 KAF.q3 u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
          fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := qq4851 (n := n) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro P G B hP hG hB V hV
  let K := Metric.closedBall (0 : KAE.q0 n 4) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨CT, hCT, hbT⟩ := qI3 hG hP hB (hK.image hG.continuous)
  have hc1 : Continuous (fun z => ‖iteratedFDeriv ℝ 1 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun z => ‖iteratedFDeriv ℝ 2 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let W := max V (max CT (max C1 C2))
  have hVW : V ≤ W := le_max_left _ _
  have hTW : CT ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h1W : C1 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2W : C2 ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv hinv u f hu hDu hD2u hA hAA hlo hhi hf hf1 heq hzero e he hve
  have hTK (z) (hz : z ∈ qf v) := hbT e he (G z) ⟨z, by simpa [K] using hz.1, rfl⟩
  have hG1 (z) (hz : z ∈ qf v) : ‖fderiv ℝ G z‖ ≤ W := by
    have hh := hC1 z (by simpa [K] using hz.1)
    exact (by simpa [norm_iteratedFDeriv_one] using hh : ‖fderiv ℝ G z‖ ≤ C1).trans h1W
  have hG2 (z) (hz : z ∈ qf v) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ W := by
    exact (by simpa using hC2 z (by simpa [K] using hz.1) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ C2).trans h2W
  have hfieldzero (z) (hz : ‖z‖ ≤ 1) (hvz : inner ℝ v z = 0) :
      qh (fun y => u y - B y) (q26 G P e) (G z) = 0 := by
    rw [qnO (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e z ((hinv z ⟨hz, hvz.ge⟩).eq_of_nhds)]
    apply qun
      (((hu.sub hB).comp hG).differentiable (by norm_num) z) hv hvz hve
    have hz2 : z ∈ Metric.ball (0 : KAE.q0 n 4) 2 := by simpa using (show ‖z‖ < 2 by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz2] with y hy hyv
    exact sub_eq_zero.mpr (hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le) hyv)
  have hn := hholder v hv P G (q26 G P e) u B f hu hB
    (qjR hG hP e) (fun _ _ => (hG.of_le (by norm_num)).contDiffAt)
    (fun _ _ => hP.differentiable (by norm_num) _) hinv
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW)
    (fun z hz => (hTK z hz).1.trans hTW) (fun z hz => (hTK z hz).2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.1.trans hTW) (fun z hz => (hTK z hz).2.2.2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.2.2.trans hTW) hG1 hG2
    (fun z hz => (hA z hz).trans hVW) (fun z hz => (hAA z hz).trans hVW)
    hlo hhi hf (fun z hz => (hf1 z hz).trans hVW) heq hfieldzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ qf v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ qf v := ⟨by linarith, hvz'.ge⟩
  simpa only [qnP hG hP (hu.sub hB) e v z (hinv z hzc),
    qnP hG hP (hu.sub hB) e v z' (hinv z' hz'c)] using hn z z' hz hz' hvz hvz'
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace KAE KAF KAB
open scoped Matrix ComplexOrder
theorem qq4856 {n : ℕ} [Nonempty (Fin n)]
    {u B : KAE.q0 n 4 → ℝ} {G : KAE.q0 n 4 → KAE.q0 n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : KAE.q0 n 4} {V lam α M K D : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : ‖z‖ ≤ 1 / 8) (hz' : ‖z'‖ ≤ 1 / 8)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hu1 : ∀ y ∈ qf v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ qf v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ qf v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ qf v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ qf v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : KAE.q0 n 4 →L[ℝ] KAE.q0 n 4)
    (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (KAE.q0 n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (KAE.q0 n 4))
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u (G y) = B (G y))
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ M * ‖z - z'‖ ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (KAB.q8 (KAE.q4 KAF.q3 u (G z))).PosDef)
    (hpos' : (KAB.q8 (KAE.q4 KAF.q3 u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (KAE.qD (KAE.q4 KAF.q3 u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (KAE.qD (KAE.q4 KAF.q3 u (G z')) w))
    (hA : ‖KAE.qD (KAE.q4 KAF.q3 u (G z))‖ ≤ V)
    (hA' : ‖KAE.qD (KAE.q4 KAF.q3 u (G z'))‖ ≤ V)
    (hlog : |Real.log (KAB.qa n (KAE.q4 KAF.q3 u (G z))) -
      Real.log (KAB.qa n (KAE.q4 KAF.q3 u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (KAE.q0 n 4) * V * R) / (lam / V ^ 2)) + R) *
        ‖z - z'‖ ^ α := by
  have hzc : z ∈ qf v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ qf v := ⟨by linarith, hvz'.ge⟩
  have hdist : ‖z - z'‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have hpow := Real.self_le_rpow_of_le_one (norm_nonneg (z - z')) hdist hα
  let s := ‖z - z'‖ ^ α
  have hs : 0 ≤ s := Real.rpow_nonneg (norm_nonneg _) _
  have hdist_s : ‖z - z'‖ ≤ s := hpow
  have hbackground : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * s :=
    hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := qq4854
    (u := fun y => u (G y)) (B := fun y => B (G y))
    (hu.comp (hG.of_le (by norm_num))) (hB.comp (hG.of_le (by norm_num))) hv
    (by linarith) (by linarith) hvz hvz' hzero (mul_nonneg hM hs) hm hbackground
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (4 * M + K) * s := by
    convert (preTransparency := .instances) ht using 1 ; dsimp [s] ; ring
  have herr := qHV hu hG (q9Y v) hV.le
    hu1 hu2 hG1 hG2 hG3 hzc hz'c Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := qHQ hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hzc) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert (preTransparency := .instances) hb using 1 ; dsimp [s] ; ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace KAE KAF KAB
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qq4857 {v z : E} (hv : ‖v‖ = 1)
    (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0) : z ∈ closure (q2C v) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ((1 - ‖z‖) / 2) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ (1 - ‖z‖) / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 2 := min_le_right _ _
  refine ⟨z + t • v, ⟨?_, ?_⟩, ?_⟩
  · have hn : ‖t • v‖ = t := by simp [norm_smul, abs_of_pos ht, hv]
    exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith)
  · simp only [inner_add_right, real_inner_smul_right, hvz, real_inner_self_eq_norm_sq, hv]
    nlinarith
  · have hn : dist (z + t • v) z = t := by
      simp [dist_eq_norm, norm_smul, abs_of_pos ht, hv]
    simpa only [dist_comm z] using (hn.trans_lt (by linarith : t < ε))
omit [FiniteDimensional ℝ E] in
theorem qI4 {f : E → ℝ} {G : E → E} {S : Set E} {V W : ℝ}
    (hS : Convex ℝ S) (hf : ∀ z ∈ S, DifferentiableAt ℝ f (G z))
    (hG : ∀ z ∈ S, DifferentiableAt ℝ G z)
    (hne : ∀ z ∈ S, f (G z) ≠ 0)
    (hV : 0 ≤ V) (_ : 0 ≤ W)
    (hdf : ∀ z ∈ S, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V)
    (hdG : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ W)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    |Real.log (f (G z)) - Real.log (f (G z'))| ≤ V * W * ‖z - z'‖ := by
  have hd (y) (hy : y ∈ S) := ((hf y hy).hasFDerivAt.log (hne y hy)).comp y (hG y hy).hasFDerivAt
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hd y hy).differentiableAt) _ hS hz' hz
  intro y hy
  rw [(hd y hy).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hm := mul_le_mul (hdf y hy) (hdG y hy) (norm_nonneg _) hV
  simpa only [div_eq_mul_inv, mul_comm (|f (G y)|⁻¹)] using hm
theorem qI5 {n : ℕ}
    {u f : KAE.q0 n 4 → ℝ} {G : KAE.q0 n 4 → KAE.q0 n 4}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hG : Continuous G)
    {v z : KAE.q0 n 4} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (heq : ∀ y ∈ q2C v, KAB.qa n (KAE.q4 KAF.q3 u (G y)) = f (G y)) :
    KAB.qa n (KAE.q4 KAF.q3 u (G z)) = f (G z) :=
  (Set.EqOn.closure heq ((KAE.qcr KAF.q3 hu).comp hG) (hf.comp hG))
    (qq4857 hv hz hvz)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE KAF KAB
open scoped Topology Matrix ComplexOrder
theorem qq4858 {n : ℕ} [Nonempty (Fin n)]
    {lam L mu V : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hmu : 0 < mu) (hV : 0 < V)
    (P G : KAE.q0 n 4 → KAE.q0 n 4) (B : KAE.q0 n 4 → ℝ)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hB : ContDiff ℝ 3 B) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (v : KAE.q0 n 4), ‖v‖ = 1 →
      (∀ z ∈ qf v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ qf v, ‖fderiv ℝ P (G z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ G z‖ ≤ V) →
      (∀ z ∈ qf v, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V) →
      (∀ z ∈ qf v, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V) →
      ∀ (u f : KAE.q0 n 4 → ℝ), ContDiff ℝ 3 u → Continuous f →
      (∀ z ∈ qf v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ qf v, (KAB.q8 (KAE.q4 KAF.q3 u (G z))).PosDef) →
      (∀ z ∈ qf v, ‖KAE.qD (KAE.q4 KAF.q3 u (G z))‖ ≤ V) →
      (∀ z ∈ qf v, ‖qP (fderiv ℝ P (G z))
        (KAE.qD (KAE.q4 KAF.q3 u (G z)))‖ ≤ V) →
      (∀ z ∈ qf v, ∀ w, mu * ‖w‖ ^ 2 ≤ inner ℝ w
        (KAE.qD (KAE.q4 KAF.q3 u (G z)) w)) →
      (∀ z ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (qP (fderiv ℝ P (G z))
          (KAE.qD (KAE.q4 KAF.q3 u (G z))) w)) →
      (∀ z ∈ qf v, ∀ w, inner ℝ w
        (qP (fderiv ℝ P (G z))
          (KAE.qD (KAE.q4 KAF.q3 u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ qf v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ qf v, f (G z) ≠ 0) →
      (∀ z ∈ qf v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ q2C v,
        (fun y => KAB.qa n (KAE.q4 KAF.q3 u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hmixed⟩ := qq4855 (n := n) hlam hL
  obtain ⟨M, hM, hmixed⟩ := hmixed P G B hP hG hB V hV.le
  obtain ⟨K, hK, hback⟩ := quo
    (B := fun y => B (G y)) (hB.comp hG) (isCompact_closedBall (0 : KAE.q0 n 4) 1)
    (convex_closedBall _ _)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (KAE.q0 n 4) * V * R) / (mu / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro v hv hinv hP1 hG1 hG2 hG3 u f hu hf hDu hD2u hpos hA hAA hraw hlo hhi hdf hfne hf1 heq hzero
  have hopen (y) (hy : y ∈ q2C v) : y ∈ qf v := ⟨hy.1.le, hy.2.le⟩
  have hm := hmixed v hv hinv u f hu hDu hD2u hA hAA hlo hhi
    (fun y hy => hdf y (hopen y hy)) (fun y hy => hf1 y (hopen y hy)) heq hzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ qf v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ qf v := ⟨by linarith, hvz'.ge⟩
  have hJ := qjo (hP.differentiable (by norm_num) (G z))
    (hG.differentiable (by norm_num) z) (hinv z hzc)
  have hlog := qI4 (q9Y v) hdf
    (fun y _ => hG.differentiable (by norm_num) y) hfne hV.le hV.le hf1 hG1 hzc hz'c
  have heqpoint (y) (hy : ‖y‖ < 1) (hvy : inner ℝ v y = 0) :
      KAB.qa n (KAE.q4 KAF.q3 u (G y)) = f (G y) :=
    qI5 (hu.of_le (by norm_num)) hf hG.continuous hv hy hvy
      (fun a ha => (heq a ha).eq_of_nhds)
  have hlog' : |Real.log (KAB.qa n (KAE.q4 KAF.q3 u (G z))) -
      Real.log (KAB.qa n (KAE.q4 KAF.q3 u (G z')))| ≤ V ^ 2 * ‖z - z'‖ := by
    rw [heqpoint z (by linarith) hvz, heqpoint z' (by linarith) hvz']
    simpa only [pow_two] using hlog
  exact qq4856 (hu.of_le (by norm_num)) (hB.of_le (by norm_num)) hG
    hv hV hmu hα1.le hM.le hK.le (sq_nonneg V) hz hz' hvz hvz' hDu hD2u hG1 hG2 hG3
    (fderiv ℝ P (G z)) (hP1 z hzc) hJ.2 hJ.1
    (fun y hy hyv => hzero y (by linarith) hyv)
    (fun e he hve => hm e he hve z z' hz hz' hvz hvz')
    (hback z (by simpa using hzc.1) z' (by simpa using hz'c.1))
    (hpos z hzc) (hpos z' hz'c) (hraw z hzc) (hraw z' hz'c) (hA z hzc) (hA z' hz'c) hlog'
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE KAF KAB
open scoped Topology Matrix ComplexOrder
theorem qnQ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T A : E →L[ℝ] E) :
    ‖qP T A‖ ≤ ‖T‖ ^ 2 * ‖A‖ := by
  simpa only [q28, qP, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint.norm_map] using qjQ T.adjoint A
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric
theorem qq4967
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {t A K b : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hf : ∀ y ∈ closedBall x t, DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x t, ‖f y‖ ≤ A)
    (hder : ∀ y ∈ closedBall x t,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * ‖y - x‖ ^ b) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / t + K * t ^ b := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := x + t • v
  have hzx : z - x = t • v := by dsimp [z]; abel
  have hn : ‖z - x‖ = t := by rw [hzx, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hz : z ∈ closedBall x t := by
    simpa only [mem_closedBall, dist_eq_norm, hn] using (le_rfl : t ≤ t)
  have hr := Convex.norm_image_sub_le_of_norm_fderiv_le' hf
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_closedBall, dist_eq_norm] using hy) hb) hK))
    (convex_closedBall x t) hx hz
  rw [hn] at hr
  have hvv : ‖f z - f x‖ ≤ 2 * A :=
    (norm_sub_le _ _).trans (by linarith [hval z hz, hval x hx])
  have hd : ‖fderiv ℝ f x (z - x)‖ ≤ 2 * A + K * t ^ b * t := by
    have he : fderiv ℝ f x (z - x) = (f z - f x) - (f z - f x - fderiv ℝ f x (z - x)) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hvv hr)
  rw [hzx, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hd
  calc
    ‖fderiv ℝ f x v‖ ≤ (2 * A + K * t ^ b * t) / t :=
      (le_div_iff₀ ht).2 (by nlinarith)
    _ = 2 * A / t + K * t ^ b := by field_simp
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric
theorem qq4968
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A + B) * h ^ (a * b / (1 + b)) := by
  let k := a / (1 + b)
  let γ := a * b / (1 + b)
  have hden : 0 < 1 + b := by linarith
  have hk : 0 < k := div_pos ha hden
  have hkγ : k + γ = a := by dsimp [k, γ]; field_simp
  have hbγ : (1 + k) * b = b + γ := by dsimp [k, γ]; field_simp
  let t := h ^ (1 + k) / 2
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hh _) (by norm_num)
  have hth : t ≤ h / 2 := by
    have hp : h ^ (1 + k) ≤ h ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    simpa only [Real.rpow_one] using div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2)
  have hsub : closedBall x t ⊆ closedBall x (h / 2) := closedBall_subset_closedBall hth
  have hp := qq4967 ht
    (show 0 ≤ A * h ^ (1 + a) by positivity)
    (show 0 ≤ B / h ^ b by positivity) hb.le
    (fun y hy => hf y (hsub hy)) (fun y hy => hval y (hsub hy))
    (fun y hy => by
      have hd := hder y (hsub hy)
      rw [Real.div_rpow (norm_nonneg _) hh.le] at hd
      exact hd.trans_eq (by ring))
  have hpower : h ^ (1 + a) = h ^ (1 + k) * h ^ γ := by
    rw [← Real.rpow_add hh]
    congr 1
    linarith [hkγ]
  have hfirst : 2 * (A * h ^ (1 + a)) / t = 4 * A * h ^ γ := by
    rw [hpower]
    dsimp [t]
    field_simp
    ring
  have hsecond : (B / h ^ b) * t ^ b ≤ B * h ^ γ := by
    have htbase : t ≤ h ^ (1 + k) := by
      dsimp [t]
      linarith [Real.rpow_pos_of_pos hh (1 + k)]
    have hpow := Real.rpow_le_rpow ht.le htbase hb.le
    have he : (h ^ (1 + k)) ^ b = h ^ b * h ^ γ := by
      rw [← Real.rpow_mul hh.le, hbγ, Real.rpow_add hh]
    rw [he] at hpow
    calc
      (B / h ^ b) * t ^ b ≤ (B / h ^ b) * (h ^ b * h ^ γ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = B * h ^ γ := by field_simp
  rw [hfirst] at hp
  dsimp only [γ] at *
  nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric
theorem qq4969
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h κ A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (κ * h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (κ * h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (κ * h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  have hscale : 0 < κ * h := mul_pos hκ hh
  have hscaleh : κ * h ≤ h := mul_le_of_le_one_left hh.le hκ1
  have hscale1 : κ * h ≤ 1 := hscaleh.trans hh1
  have hkpow : 0 < κ ^ (1 + a) := Real.rpow_pos_of_pos hκ _
  have hp := qq4968 hscale hscale1
    (show 0 ≤ A / κ ^ (1 + a) by positivity) hB ha hb hf
    (fun y hy => by
      have he : (A / κ ^ (1 + a)) * (κ * h) ^ (1 + a) = A * h ^ (1 + a) := by
        rw [Real.mul_rpow hκ.le hh.le]
        field_simp
      rw [he]
      exact hval y hy)
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (norm_nonneg _) hscale hscaleh) hb.le) hB))
  have hγ : 0 ≤ a * b / (1 + b) := by positivity
  have hpow := Real.rpow_le_rpow hscale.le hscaleh hγ
  have hcoef : 0 ≤ 4 * (A / κ ^ (1 + a)) + B := by positivity
  apply hp.trans
  convert (preTransparency := .instances) mul_le_mul_of_nonneg_left hpow hcoef using 1 ; ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric InnerProductSpace
theorem qq4970
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {v z : E} {h κ A B a b s : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ y ∈ closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - s * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - s • innerSL ℝ v‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  let x := z + h • v
  let L : E →L[ℝ] ℝ := s • innerSL ℝ v
  let f := fun y => u y - L y
  have hx : x ∈ closedBall x (κ * h / 2) := mem_closedBall_self (by positivity)
  have hfx (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      HasFDerivAt f (fderiv ℝ u y - L) y :=
    (hu y hy).hasFDerivAt.sub L.hasFDerivAt
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hheight : inner ℝ v x = h := by
    dsimp [x]
    rw [inner_add_right, hz, real_inner_smul_right, hvv]
    ring
  have hval (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      ‖f y‖ ≤ (2 * A) * h ^ (1 + a) := by
    have hdist : ‖y - x‖ ≤ h / 2 := by
      have hd : ‖y - x‖ ≤ κ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
      exact hd.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hκ1) (by norm_num))
    have hheightdiff : |inner ℝ v y - h| ≤ h / 2 := by
      calc
        |inner ℝ v y - h| = |inner ℝ v (y - x)| := by rw [inner_sub_right, hheight]
        _ ≤ h / 2 := (abs_real_inner_le_norm v (y - x)).trans
          (by simpa only [hv, one_mul] using hdist)
    have hypos : 0 ≤ inner ℝ v y := by linarith [(abs_le.mp hheightdiff).1]
    have hyupper : inner ℝ v y ≤ 2 * h := by linarith [(abs_le.mp hheightdiff).2]
    have hxz : ‖x - z‖ = h := by
      dsimp [x]
      rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hh]
    have hynorm : ‖y - z‖ ≤ 2 * h := by
      have hn := norm_add_le (y - x) (x - z)
      rw [sub_add_sub_cancel, hxz] at hn
      linarith
    have he := hexp y hynorm hypos
    change |u y - s * inner ℝ v y| ≤ _
    calc
      _ ≤ A * h ^ a * inner ℝ v y := he
      _ ≤ A * h ^ a * (2 * h) := mul_le_mul_of_nonneg_left hyupper (by positivity)
      _ = (2 * A) * h ^ (1 + a) := by rw [Real.rpow_add hh, Real.rpow_one]; ring
  have hp := qq4969 hh hh1 hκ hκ1 (show 0 ≤ 2 * A by positivity)
    hB ha hb (fun y hy => (hfx y hy).differentiableAt) hval (fun y hy => by
      rw [(hfx y hy).fderiv, (hfx x hx).fderiv]
      simpa only [sub_sub_sub_cancel_right] using hder y hy)
  rw [(hfx x hx).fderiv] at hp
  convert (preTransparency := .instances) hp using 1 ; ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qIT {u : E → ℝ} {z v : E}
    (hu : DifferentiableAt ℝ u z) (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z = (fderiv ℝ u z v) • innerSL ℝ v := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  ext w
  let e := w - (inner ℝ v w) • v
  have he : inner ℝ v e = 0 := by
    simp only [e, inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_self]
  have hde := qun hu hv hz he hzero
  change fderiv ℝ u z (w - (inner ℝ v w) • v) = 0 at hde
  rw [map_sub, map_smul] at hde
  change fderiv ℝ u z w = fderiv ℝ u z v * inner ℝ v w
  change fderiv ℝ u z w - inner ℝ v w * fderiv ℝ u z v = 0 at hde
  nlinarith
theorem qq4971
    {u : E → ℝ} {v z : E} {h κ A B a b : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (huz : DifferentiableAt ℝ u z)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0)
    (hu : ∀ y ∈ Metric.closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - (fderiv ℝ u z v) * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ Metric.closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - fderiv ℝ u z‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  rw [qIT huz hv hz hzero]
  exact qq4970 hv hz hh hh1 hκ hκ1
    hA hB ha hb hu hexp hder
end KAD
end
end
section
noncomputable section
open Set Module
namespace KAC
open KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qk2 (f g : E → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    fderiv ℝ (KAE.q1a f g t) x = (1-t) • fderiv ℝ f x+t • fderiv ℝ g x := by
  exact (((hf x).hasFDerivAt.const_smul (1-t)).add
    ((hg x).hasFDerivAt.const_smul t)).fderiv
theorem qk3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : F} {C D t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖(1-t) • x+t • y‖ ≤ C+D := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  calc
    _ ≤ ‖(1-t) • x‖+‖t • y‖ := norm_add_le _ _
    _ = (1-t)*‖x‖+t*‖y‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht',abs_of_nonneg ht.1]
    _ ≤ (1-t)*C+t*D := add_le_add
      (mul_le_mul_of_nonneg_left hx ht') (mul_le_mul_of_nonneg_left hy ht.1)
    _ ≤ C+D := by nlinarith [mul_nonneg ht.1 hC,mul_nonneg ht' hD]
theorem qq5088 [ProperSpace E]
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAE.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : KAE.q6 e b f) (hgp : KAE.q6 e b g)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B > 0, ∀ t ∈ Icc (0:ℝ) 1,
      (∀ x, r x ≤ 0 → ‖fderiv ℝ (KAE.q1a f g t) x‖ ≤ B) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (KAE.q1a f g t) x-fderiv ℝ (KAE.q1a f g t) y‖ ≤ B*dist x y^α) := by
  obtain ⟨C,hC,hCn,hCh⟩ := KAE.qmI e b hK hr hrp hbounded
    (fderiv ℝ f) (hf.fderiv_right (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨D,hD,hDn,hDh⟩ := KAE.qmI e b hK hr hrp hbounded
    (fderiv ℝ g) (hg.fderiv_right (by norm_num)) hgp.fderiv hα hα1
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro t ht
  constructor
  · intro x hx
    rw [qk2 f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    exact qk3 ht hC.le hD.le (hCn x hx) (hDn x hx)
  · intro x hx y hy
    rw [qk2 f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
      qk2 f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    have heq : (1-t) • fderiv ℝ f x+t • fderiv ℝ g x-
        ((1-t) • fderiv ℝ f y+t • fderiv ℝ g y) =
        (1-t) • (fderiv ℝ f x-fderiv ℝ f y)+t • (fderiv ℝ g x-fderiv ℝ g y) := by module
    rw [heq]
    have hp := Real.rpow_nonneg (show 0 ≤ dist x y from dist_nonneg) α
    exact (qk3 ht (mul_nonneg hC.le hp) (mul_nonneg hD.le hp)
      (hCh x hx y hy) (hDh x hx y hy)).trans_eq (by ring)
end KAC
end
end
section
open Set
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAB
theorem qq5089 {n s : ℕ}
    (ψ : q0 n s → ℝ) (x : q0 n s) :
    ‖qT ψ x‖ ≤ ‖fderiv ℝ (fderiv ℝ ψ) x‖ := by
  apply (Matrix.norm_le_iff (ContinuousLinearMap.opNorm_nonneg _)).mpr
  intro i j
  simpa only [qT, Real.norm_eq_abs, qaI, mul_one] using
    qge (fderiv ℝ (fderiv ℝ ψ) x) (qd i) (qd j)
theorem qq5090 {n s : ℕ} (e : Fin s → Q)
    (ψ : q0 n s → ℝ) (x : q0 n s) :
    ‖q4 e ψ x‖ ≤ qiH (n := n) e * ‖fderiv ℝ (fderiv ℝ ψ) x‖ := by
  exact (qCo e (qT ψ x)).trans
    (mul_le_mul_of_nonneg_left (qq5089 ψ x) (qsc e))
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qJB {n : ℕ}
    (e : q0 (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n + 1) (q4 KAF.q3 B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : q0 (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      q6 e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        KAB.qa (n + 1) (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = q1a F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ∀ v : q0 (n + 1) 4,
        c * ‖v‖ ^ 2 ≤ q2j (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) v ∧
        q2j (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨B, hB, hnorm⟩ := qmY e lat hK hr hB₀ hF₀ hF₁
    hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨m, U, L, hm, _, _, hmin⟩ := qeH e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  let R := qiH (n := n + 1) KAF.q3 * B
  obtain ⟨c, C, hc, hC, hell⟩ := qq4341
    (by omega : 1 ≤ n + 1) R m hm
  refine ⟨c, C, hc, hC, ?_⟩
  intro t ht u hu huper huz hup hueq x hx v
  have hψ : ContDiff ℝ 2 (fun y ↦ B₀ y + u y) := (hB₀.add hu).of_le (by norm_num)
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have heq := qdl hr1 hreg
    (qcr KAF.q3 hψ) (q7n hF₀ hF₁ t).continuous
    (fun z hz ↦ hueq z (q8Y hreg hz))
  have hpsd := qED hr1 hreg hψ
    (fun z hz ↦ hup z (q8Y hreg hz)) x hx
  have hbound : ‖q4 KAF.q3 (fun y ↦ B₀ y + u y) x‖ ≤ R :=
    (qq5090 KAF.q3 _ x).trans
      (mul_le_mul_of_nonneg_left (hnorm t ht u hu huper huz hup hueq x hx) (qsc KAF.q3))
  apply hell _ ⟨hbound, q4r KAF.q3 hψ.contDiffAt,
    (KAB.q6j (q4r KAF.q3 hψ.contDiffAt)).mp hpsd, ?_⟩ v
  rw [heq x hx]
  exact (hmin t ht x hx).1
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qJC {n : ℕ}
    (e : q0 (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n + 1) (q4 KAF.q3 B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : q0 (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      q6 e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (KAB.q8 (q4 KAF.q3 (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → KAB.qa (n + 1) (q4 KAF.q3 (fun y ↦ B₀ y + u y) x) = q1a F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ‖B₀ x + u x‖ ≤ C₀ ∧
        ‖fderiv ℝ (fun y ↦ B₀ y + u y) x‖ ≤ C₁ := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  have hR : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 r x)).PosDef := by
    intro x hx
    have hu : (KAB.q8 (r₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosDef := by
      rw [KAB.q49, KAB.q5Z]
      exact Matrix.PosDef.one.smul hr₀
    simpa only [← KAB.q5Y, sub_add_cancel] using
      Matrix.PosDef.posSemidef_add (hconvex x hx) hu
  obtain ⟨m, U, L, hm, hU, hL, hdata⟩ := qeH e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨b, B, hb, hbB, hbar⟩ := qEW hn e lat hK hne
    hB2 hr2 hbounded hBper hrper hbase hR hdet (U := U) hm
  have hB : 0 < B := hb.trans_le hbB
  obtain ⟨G, hG, hgrad⟩ := qEN hn e lat hK
    hr2 (hB₀.of_le (by norm_num)) hrper hBper hbounded hreg hb.le hbB hr₀
    (fun x hx ↦ hconvex x hx.le) hm hU.le hL.le
  obtain ⟨A₀, hA₀, hval⟩ := q78 e lat hK hr.continuous
    hrper hbounded hB₀.continuous.continuousOn hBper
  obtain ⟨A₁, hA₁, hder⟩ := q78 e lat hK hr.continuous
    hrper hbounded (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨R, hRpos, hrval⟩ := q78 e lat hK hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  refine ⟨A₀ + B * R, A₁ + G, by positivity, by positivity, ?_⟩
  intro t ht u hu huper huz hup hueq x hx
  have hf := q7n hF₀ hF₁ t
  have hmin := fun z hz ↦ (hdata t ht z hz).1
  have hmax := fun z hz ↦ (hdata t ht z hz).2.1
  have hDF := fun z hz ↦ (hdata t ht z hz).2.2
  have hub := hbar (q1a F₀ F₁ t) hmin hmax u
    (hu.of_le (by norm_num)) huper hup hueq huz
  have hug := hgrad (q1a F₀ F₁ t) (hf.of_le (by norm_num)) hmin hmax hDF
    u (hu.of_le (by norm_num)) huper huz hub hup hueq
  have huneg : u x ≤ 0 := (hub x hx).2.trans (mul_nonpos_of_nonneg_of_nonpos hb.le hx)
  have hrnorm : -r x ≤ R := (neg_le_abs _).trans (hrval x hx)
  have hunorm : ‖u x‖ ≤ B * R := by
    rw [Real.norm_eq_abs, abs_of_nonpos huneg]
    nlinarith [(hub x hx).1, mul_le_mul_of_nonneg_left hrnorm hB.le]
  refine ⟨(norm_add_le _ _).trans (add_le_add (hval x hx) hunorm), ?_⟩
  change ‖fderiv ℝ (B₀ + u) x‖ ≤ A₁ + G
  rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
  exact (norm_add_le _ _).trans (add_le_add (hder x hx) (hug x hx))
end KAE
end
end
section
open Set Filter
noncomputable section
namespace KAE
theorem qq5091 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hpos₀ : ∀ x ∈ S, 0 < F₀ x) (hpos₁ : ∀ x ∈ S, 0 < F₁ x) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ y ∈ S,
      |Real.log (q1a F₀ F₁ t x) - Real.log (q1a F₀ F₁ t y)| ≤
        L * dist x y := by
  let G : ℝ × E → ℝ := fun p ↦ Real.log (q1a F₀ F₁ p.1 p.2)
  have hlocal : LocallyLipschitzOn (Icc (0 : ℝ) 1 ×ˢ S) G := by
    intro p hp
    have hg : ContDiffAt ℝ 1 G p :=
      ((qEX h₀ h₁).contDiffAt.log
        (q9N (hpos₀ p.2 hp.2) (hpos₁ p.2 hp.2) hp.1).ne').of_le (by norm_num)
    obtain ⟨K, U, hU, hKU⟩ := hg.exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hKU⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod hS) hlocal
  refine ⟨(L : ℝ) + 1, by positivity, ?_⟩
  intro t ht x hx y hy
  have hb := hL.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
  have hb' : |Real.log (q1a F₀ F₁ t x) - Real.log (q1a F₀ F₁ t y)| ≤
      (L : ℝ) * dist x y := by simpa [G, Real.dist_eq, Prod.dist_eq, max_eq_right (dist_nonneg)] using hb
  exact hb'.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
end KAE
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
theorem qq5092
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ),
      (∀ x ∈ qf v, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ qf v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ qf v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ q2C v, |qp A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u z v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hbound⟩ := qBR (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hm hK
  obtain ⟨C, hC, hbound⟩ := hbound m M K hm hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hb hlo hhi hLu z hz hzv r hr hr1 x hx hxv
  have hc : IsCompact (qf v) := by
    have he : qf v = Metric.closedBall 0 1 ∩ {x | 0 ≤ inner ℝ v x} := by
      ext x
      simp [qf, Metric.mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨g, hg, hgu⟩ := qfR hc hu
  have hzmem : z ∈ qf v := ⟨by linarith, by simp [hzv]⟩
  have hxmem : x ∈ qf v := by
    refine ⟨?_, hxv⟩
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  have hh := hbound v hv A g hg (fun y hy => by
    rw [(hgu y hy).eq_of_nhds]; exact hb y hy) hlo hhi
    (fun y hy => by
      rw [qcY A (hgu y ⟨hy.1.le, hy.2.le⟩)]
      exact hLu y hy) z hz hzv r hr hr1 x hx hxv
  rwa [(hgu x hxmem).eq_of_nhds, (hgu z hzmem).fderiv_eq (𝕜 := ℝ)] at hh
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace
open scoped Topology
theorem qq5093
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ qf v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ qf v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ qf v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ qf v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ qf v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ qf v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ qf v, ‖qP (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ qf v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (qP (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ qf v, ∀ w,
        inner ℝ w (qP (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ q2C v, |qp A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u (F x) - (fderiv ℝ u (F z) (fderiv ℝ F z v)) * inner ℝ v x| ≤
          C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := qq5092 (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z hz hvz r hr hr1 x hx hxv
  let B := fun z => qP (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ qf v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ qf v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ qf v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ q2C v) : |qp B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ qf v := ⟨hz.1.le, hz.2.le⟩
    have hh := qFg A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := qHR v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ qf v := ⟨by linarith, by simp [hvz]⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z hz hvz r hr hr1 x hx hxv
  rw [hWD z hzmem] at hh
  exact hh
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE KAF KAB
open scoped Topology
theorem qq5094 {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : KAE.q0 n 4), ‖v‖ = 1 →
      ∀ (P F T : KAE.q0 n 4 → KAE.q0 n 4)
        (u B f : KAE.q0 n 4 → ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 3 B → ContDiff ℝ 2 T →
      (∀ z ∈ qf v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ qf v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ qf v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ qf v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖T (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ T (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (qh B T) (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (gradient (qh B T)) (F z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ qf v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ qf v, ‖KAE.qD (KAE.q4 KAF.q3 u (F z))‖ ≤ V) →
      (∀ z ∈ qf v, ‖qP (fderiv ℝ P (F z))
        (KAE.qD (KAE.q4 KAF.q3 u (F z)))‖ ≤ V) →
      (∀ z ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (qP (fderiv ℝ P (F z))
          (KAE.qD (KAE.q4 KAF.q3 u (F z))) w)) →
      (∀ z ∈ qf v, ∀ w, inner ℝ w
        (qP (fderiv ℝ P (F z))
          (KAE.qD (KAE.q4 KAF.q3 u (F z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ q2C v, DifferentiableAt ℝ f (F z)) →
      (∀ z ∈ q2C v, ‖fderiv ℝ f (F z)‖ / |f (F z)| ≤ V) →
      (∀ z ∈ q2C v,
        (fun y => KAB.qa n (KAE.q4 KAF.q3 u y)) =ᶠ[𝓝 (F z)] f) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → qh (fun y => u y - B y) T (F z) = 0) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |qh (fun y => u y - B y) T (F x) -
          qgv (fun y => u y - B y) T F v z * inner ℝ v x| ≤
            C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := qq5093 (ι := Fin n × Fin 4) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Module.finrank ℝ (KAE.q0 n 4)
  let W := max V (max (2 * V ^ 2 + V) (V ^ 2 + d * V * (3 * V ^ 2 + V)))
  have hVW : V ≤ W := le_max_left _ _
  have h2W : 2 * V ^ 2 + V ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h3W : V ^ 2 + d * V * (3 * V ^ 2 + V) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv P F T u B f hu hB hT hF hP hinv hDu hD2u hT0 hT1 hT2 hBack1 hBack2 hF1 hF2 hA hBB hlo hhi hf hf1 heq hzero
  have hfield : ContDiff ℝ 2 (qh (fun y => u y - B y) T) :=
    q3q (hu.sub hB) hT (by norm_num)
  apply hholder v hv (fun y => KAE.qD (KAE.q4 KAF.q3 u y)) P F
    (qh (fun y => u y - B y) T) hF (fun _ _ => hfield.contDiffAt) hP hinv _
    (fun z hz => (hF1 z hz).trans hVW) (fun z hz => (hF2 z hz).trans hVW)
    (fun z hz => (hBB z hz).trans hVW) hlo hhi _ hzero
  · intro z hz
    apply (qHY hu hB hT (F z)).trans
    apply le_trans _ h2W
    have h1 := mul_le_mul (hDu z hz) (hT1 z hz) (norm_nonneg _) hV
    have h2 := mul_le_mul (hD2u z hz) (hT0 z hz) (norm_nonneg _) hV
    have h3 := hBack1 z hz
    nlinarith
  · intro z hz
    have hzc : z ∈ qf v := ⟨hz.1.le, hz.2.le⟩
    apply (qHX hu hB hT (hf z hz) (heq z hz)).trans
    apply le_trans _ h3W
    have h0 : ‖fderiv ℝ f (F z)‖ * ‖T (F z)‖ / |f (F z)| ≤ V ^ 2 := by
      rw [mul_div_right_comm]
      have h := mul_le_mul (hf1 z hz) (hT0 z hzc) (norm_nonneg _) hV
      nlinarith
    have h1 : 2 * ‖fderiv ℝ (gradient u) (F z)‖ * ‖fderiv ℝ T (F z)‖ +
        ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 T (F z)‖ +
        ‖fderiv ℝ (gradient (qh B T)) (F z)‖ ≤ 3 * V ^ 2 + V := by
      have h := mul_le_mul (hD2u z hzc) (hT1 z hzc) (norm_nonneg _) hV
      have h' := mul_le_mul (hDu z hzc) (hT2 z hzc) (norm_nonneg _) hV
      have h'' := hBack2 z hzc
      nlinarith
    apply add_le_add h0
    change d * ‖KAE.qD (KAE.q4 KAF.q3 u (F z))‖ * _ ≤ _
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hA z hzc) (Nat.cast_nonneg _)) h1
      (by positivity) (by positivity)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE KAF KAB
open scoped Topology
theorem qq5095 {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (P G : KAE.q0 n 4 → KAE.q0 n 4) (B : KAE.q0 n 4 → ℝ),
      ContDiff ℝ 3 P → ContDiff ℝ 3 G → ContDiff ℝ 3 B →
      ∀ V : ℝ, 0 ≤ V → ∃ C : ℝ, 0 < C ∧
      ∀ (v : KAE.q0 n 4), ‖v‖ = 1 →
      (∀ z ∈ qf v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      ∀ (u f : KAE.q0 n 4 → ℝ), ContDiff ℝ 3 u →
      (∀ z ∈ qf v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ qf v, ‖KAE.qD (KAE.q4 KAF.q3 u (G z))‖ ≤ V) →
      (∀ z ∈ qf v, ‖qP (fderiv ℝ P (G z))
        (KAE.qD (KAE.q4 KAF.q3 u (G z)))‖ ≤ V) →
      (∀ z ∈ qf v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (qP (fderiv ℝ P (G z))
          (KAE.qD (KAE.q4 KAF.q3 u (G z))) w)) →
      (∀ z ∈ qf v, ∀ w, inner ℝ w
        (qP (fderiv ℝ P (G z))
          (KAE.qD (KAE.q4 KAF.q3 u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ q2C v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ q2C v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ q2C v,
        (fun y => KAB.qa n (KAE.q4 KAF.q3 u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |fderiv ℝ (fun y => u (G y) - B (G y)) x e -
          fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e * inner ℝ v x| ≤
            C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := qq5094 (n := n) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro P G B hP hG hB V hV
  let K := Metric.closedBall (0 : KAE.q0 n 4) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨CT, hCT, hbT⟩ := qI3 hG hP hB (hK.image hG.continuous)
  have hc1 : Continuous (fun z => ‖iteratedFDeriv ℝ 1 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun z => ‖iteratedFDeriv ℝ 2 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let W := max V (max CT (max C1 C2))
  have hVW : V ≤ W := le_max_left _ _
  have hTW : CT ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h1W : C1 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2W : C2 ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv hinv u f hu hDu hD2u hA hAA hlo hhi hf hf1 heq hzero e he hve
  have hTK (z) (hz : z ∈ qf v) := hbT e he (G z) ⟨z, by simpa [K] using hz.1, rfl⟩
  have hG1 (z) (hz : z ∈ qf v) : ‖fderiv ℝ G z‖ ≤ W := by
    have hh := hC1 z (by simpa [K] using hz.1)
    exact (by simpa [norm_iteratedFDeriv_one] using hh : ‖fderiv ℝ G z‖ ≤ C1).trans h1W
  have hG2 (z) (hz : z ∈ qf v) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ W := by
    exact (by simpa using hC2 z (by simpa [K] using hz.1) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ C2).trans h2W
  have hfieldzero (z) (hz : ‖z‖ ≤ 1) (hvz : inner ℝ v z = 0) :
      qh (fun y => u y - B y) (q26 G P e) (G z) = 0 := by
    rw [qnO (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e z ((hinv z ⟨hz, hvz.ge⟩).eq_of_nhds)]
    apply qun
      (((hu.sub hB).comp hG).differentiable (by norm_num) z) hv hvz hve
    have hz2 : z ∈ Metric.ball (0 : KAE.q0 n 4) 2 := by simpa using (show ‖z‖ < 2 by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz2] with y hy hyv
    exact sub_eq_zero.mpr (hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le) hyv)
  have hn := hholder v hv P G (q26 G P e) u B f hu hB
    (qjR hG hP e) (fun _ _ => (hG.of_le (by norm_num)).contDiffAt)
    (fun _ _ => hP.differentiable (by norm_num) _) hinv
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW)
    (fun z hz => (hTK z hz).1.trans hTW) (fun z hz => (hTK z hz).2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.1.trans hTW) (fun z hz => (hTK z hz).2.2.2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.2.2.trans hTW) hG1 hG2
    (fun z hz => (hA z hz).trans hVW) (fun z hz => (hAA z hz).trans hVW)
    hlo hhi hf (fun z hz => (hf1 z hz).trans hVW) heq hfieldzero
  intro z hz hvz r hr hr1 x hx hxv
  have hzc : z ∈ qf v := ⟨by linarith, hvz.ge⟩
  have hxc : x ∈ qf v := by
    refine ⟨?_, hxv⟩
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  simpa only [qnP hG hP (hu.sub hB) e v z (hinv z hzc),
    qnO (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e x ((hinv x hxc).eq_of_nhds)]
    using hn z hz hvz r hr hr1 x hx hxv
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric
theorem qq5096
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : E → ℝ} (hr : ContDiff ℝ 1 r) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ x ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → r x = -c * h →
        closedBall x (κ * h) ⊆ U ∩ {y | r y < 0} := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKδ : IsCompact (cthickening δ K) := hK.cthickening
  have hDr : Continuous (fderiv ℝ r) := (hr.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨D₀, hD₀⟩ := hKδ.exists_bound_of_continuousOn hDr.continuousOn
  let D := max D₀ 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₀D : D₀ ≤ D := by dsimp [D]; linarith [le_max_left D₀ 0]
  let κ := min 1 (min δ (c / (2 * D)))
  have hκ : 0 < κ := lt_min zero_lt_one (lt_min hδ (div_pos hc (by positivity)))
  have hκδ : κ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hκc : κ ≤ c / (2 * D) := (min_le_right _ _).trans (min_le_right _ _)
  have hDκ : D * κ ≤ c / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hκc
    nlinarith
  refine ⟨κ, hκ, min_le_left _ _, ?_⟩
  intro x hx h hh hh1 hrx y hy
  have hradius : κ * h ≤ δ := (mul_le_of_le_one_right hκ.le hh1).trans hκδ
  have hyδ : y ∈ closedBall x δ := closedBall_subset_closedBall hradius hy
  have hsubset : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  refine ⟨hδU (hsubset hyδ), ?_⟩
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ closedBall x δ) => hr.differentiable (by norm_num) z)
    (fun z hz => (hD₀ z (hsubset hz)).trans hD₀D) (convex_closedBall x δ)
    (mem_closedBall_self hδ.le) hyδ
  have hxy : ‖y - x‖ ≤ κ * h := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hybound : r y - r x ≤ D * (κ * h) :=
    (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_left hxy hD.le))
  have hprod := mul_le_mul_of_nonneg_right hDκ hh.le
  rw [hrx] at hybound
  change r y < 0
  nlinarith [mul_pos hc hh]
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]
abbrev qeU (I : Type*) := I ⊕ ((I × I) ⊕ (I × I))
def q5l (b : OrthonormalBasis I ℝ E) : qeU I → E
  | .inl i => b i
  | .inr (.inl p) => b p.2 + b p.1
  | .inr (.inr p) => b p.2 - b p.1
def qc9 (a : I → I → ℝ) (eps : ℝ) : qeU I → ℝ
  | .inl i => a i i - eps * Fintype.card I
  | .inr (.inl p) => (eps + q5h a p.2 p.1) / 4
  | .inr (.inr p) => (eps - q5h a p.2 p.1) / 4
omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem qq5097 (b : OrthonormalBasis I ℝ E) :
    (∑ q, rankOne ℝ (q5l b q) (q5l b q)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, q5l]
  rw [← qZG b]
  simp only [Finset.sum_add_distrib]
  congr 1
  congr 1 <;> exact Finset.sum_comm
omit [FiniteDimensional ℝ E] in
theorem qq5098 (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ q, qc9 a eps q • rankOne ℝ (q5l b q) (q5l b q)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, q5l,
    qc9, Finset.sum_add_distrib] using qq4347 b a ha eps
theorem qq5099 {a : I → I → ℝ} {lam L eps : ℝ}
    (hL : 0 ≤ L) (heps : 0 ≤ eps)
    (hdiag : ∀ i, lam ≤ a i i ∧ a i i ≤ L)
    (hsmall : ∀ i j, |q5h a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    ∀ q, min (lam / 2) (eps / 8) ≤ qc9 a eps q ∧
      qc9 a eps q ≤ L + eps := by
  obtain ⟨hbase, hpair⟩ := qq4348 (fun i ↦ (hdiag i).1) hsmall hsize
  rintro (i | (⟨j, i⟩ | ⟨j, i⟩))
  · change min (lam / 2) (eps / 8) ≤ a i i - eps * Fintype.card I ∧ _
    exact ⟨(min_le_left _ _).trans (hbase i), by
      dsimp only [qc9]
      have hcard : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
      nlinarith [(hdiag i).2]⟩
  · change min (lam / 2) (eps / 8) ≤ (eps + q5h a i j) / 4 ∧ _
    exact ⟨(min_le_right _ _).trans (hpair i j).1, by
      dsimp only [qc9]
      have hab := abs_le.mp (hsmall i j)
      linarith [hab.2]⟩
  · change min (lam / 2) (eps / 8) ≤ (eps - q5h a i j) / 4 ∧ _
    exact ⟨(min_le_right _ _).trans (hpair i j).2, by
      dsimp only [qc9]
      have hab := abs_le.mp (hsmall i j)
      linarith [hab.1]⟩
end KAD
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
theorem qq5100 {lam L : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      bs.Nonempty ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ c : {b // b ∈ bs} → qeU (Fin (Module.finrank ℝ E)) → ℝ,
          (∀ b q, δ ≤ c b q ∧ c b q ≤ C) ∧
          A = ∑ b, ∑ q, c b q •
            rankOne ℝ (q5l b.val q) (q5l b.val q) := by
  classical
  let I := Fin (Module.finrank ℝ E)
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by
    simp only [n, I, Fintype.card_fin]
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  let eps := lam / (2 * n)
  have heps : 0 < eps := div_pos hlam (by positivity)
  have hsize : eps * Fintype.card I = lam / 2 := by
    change (lam / (2 * n)) * n = lam / 2
    field_simp [ne_of_gt hn]
  have hL0 : 0 ≤ L := le_trans hlam.le hL
  obtain ⟨bs, hbs⟩ := qq4354 (E := E) hL0 (half_pos heps)
  obtain ⟨bzero, hbzero, _⟩ := hbs 0 (by intro x y; simp)
    (by intro x; simp) (by intro x; simpa using mul_nonneg hL0 (sq_nonneg ‖x‖))
  let B := {b // b ∈ bs}
  let : Nonempty B := ⟨⟨bzero, hbzero⟩⟩
  let v : B → qeU I → (E →L[ℝ] E) :=
    fun b q ↦ rankOne ℝ (q5l b.val q) (q5l b.val q)
  let P := (1 + 4 * n) • ContinuousLinearMap.id ℝ E
  have hframe : ∀ b, ∑ q, v b q = P := fun b ↦ qq5097 b.val
  let m := min (lam / 2) (eps / 8)
  have hm : 0 < m := lt_min (half_pos hlam) (by positivity)
  have hcap : m ≤ L + eps := by
    have h := min_le_right (lam / 2) (eps / 8)
    dsimp [m]
    linarith
  obtain ⟨δ, hδ, hcomplete⟩ := qZH v P hframe hm hcap
  refine ⟨bs, ⟨bzero, hbzero⟩, δ, L + eps, hδ, by positivity, ?_⟩
  intro A hA hlo hhi
  obtain ⟨b, hb, hnear⟩ := hbs A hA
    (fun x ↦ le_trans (mul_nonneg hlam.le (sq_nonneg _)) (hlo x)) hhi
  let a : I → I → ℝ := fun i j ↦ inner ℝ (b i) (A (b j))
  have ha : ∀ i j, a i j = a j i := by
    intro i j
    dsimp [a]
    calc
      _ = inner ℝ (A (b i)) (b j) := (hA (b i) (b j)).symm
      _ = _ := real_inner_comm _ _
  have hdiag : ∀ i, lam ≤ a i i ∧ a i i ≤ L := by
    intro i
    constructor
    · simpa [a, b.norm_eq_one] using hlo (b i)
    · simpa [a, b.norm_eq_one] using hhi (b i)
  have hsmall : ∀ i j, |q5h a i j| ≤ eps / 2 := by
    intro i j
    by_cases hij : i = j
    · simpa [q5h, hij] using (half_pos heps).le
    · simpa [q5h, hij, a] using (hnear i j hij).le
  have hcoeff := qq5099 hL0 heps.le hdiag hsmall hsize.le
  obtain ⟨c, hc, hsum⟩ := hcomplete ⟨b, hb⟩ (qc9 a eps) hcoeff
  refine ⟨c, hc, ?_⟩
  have hrep : (∑ q, qc9 a eps q • rankOne ℝ
      (q5l b q) (q5l b q)) = A :=
    (qq5098 b a ha eps).trans (qrI b A).symm
  exact (hsum.trans hrep).symm
end KAD
end
end
section
open Set InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB KAD
theorem qq5101
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type*} [Fintype J]
    (v : J → E) (a : J → ℝ) (T : E →L[ℝ] E)
    (hT : T = ∑ j, a j • rankOne ℝ (v j) (v j))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    KAD.q46 (fderiv ℝ (gradient f) x) T =
      ∑ j, a j * qe (qe f (v j)) (v j) x := by
  rw [hT, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, KAD.qmR, smul_eq_mul, q4N hf]
  congr 1
  calc
    inner ℝ (v j) (fderiv ℝ (gradient f) x (v j)) =
        inner ℝ (fderiv ℝ (gradient f) x (v j)) (v j) := real_inner_comm _ _
    _ = _ := KAD.q8Q hf x (v j) (v j)
theorem qq5102 {n : ℕ} {J : Type*} [Fintype J]
    {ψ F : q0 n 4 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x y : q0 n 4)
    (hx : (KAB.q8 (q4 KAF.q3 ψ x)).PosDef)
    (hy : (KAB.q8 (q4 KAF.q3 ψ y)).PosDef)
    (heqx : KAB.qa n (q4 KAF.q3 ψ x) = F x)
    (heqy : KAB.qa n (q4 KAF.q3 ψ y) = F y)
    (v : J → q0 n 4) (a : J → ℝ)
    (hrep : qD (q4 KAF.q3 ψ y) =
      ∑ j, a j • rankOne ℝ (v j) (v j)) :
    Real.log (F x) - Real.log (F y) ≤
      ∑ j, a j *
        (qe (qe ψ (v j)) (v j) x -
         qe (qe ψ (v j)) (v j) y) := by
  let A := q4 KAF.q3 ψ y
  let B := q4 KAF.q3 ψ x
  have hs := qHO A B hy hx
  have hsub : KAB.qr n A (B - A) =
      KAB.qr n A B - KAB.qr n A A :=
    (KAB.qbm n A).map_sub B A
  have hval (z : q0 n 4) :
      KAB.qr n A (q4 KAF.q3 ψ z) / KAB.qa n A =
        ∑ j, a j * qe (qe ψ (v j)) (v j) z := by
    calc
      _ = qmS A (fderiv ℝ (gradient ψ) z) := by
        rw [qmT, qjh hψ]
        rfl
      _ = KAD.q46 (fderiv ℝ (gradient ψ) z) (qD A) :=
        (KAD.qjg _ _ _ (KAD.q8d hψ z)).symm
      _ = _ := qq5101 v a (qD A) hrep hψ z
  rw [hsub, sub_div] at hs
  change Real.log (KAB.qa n (q4 KAF.q3 ψ x)) -
    Real.log (KAB.qa n (q4 KAF.q3 ψ y)) ≤ _ at hs
  rw [hval x, hval y, heqx, heqy, ← Finset.sum_sub_distrib] at hs
  simpa only [mul_sub] using hs
theorem qq5103 {n : ℕ}
    {ψ F : q0 n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (q0 n 4)} (hΩ : IsOpen Ω)
    (hpos : ∀ x ∈ Ω, (KAB.q8 (q4 KAF.q3 ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, KAB.qa n (q4 KAF.q3 ψ x) = F x)
    (v : q0 n 4) {x : q0 n 4} (hx : x ∈ Ω) :
    deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      KAD.qp (fun y ↦ qD (q4 KAF.q3 ψ y))
        (qe (qe ψ v) v) x := by
  have hv3 : ContDiff ℝ 3 (qe ψ v) :=
    q29 hψ (by norm_num) v
  have hvv : ContDiff ℝ 2 (qe (qe ψ v) v) :=
    q29 hv3 (by norm_num) v
  have hF : 0 < F x := by
    rw [← heq x hx]
    exact KAB.q58 _ (hpos x hx)
  rw [qt7 _ hvv, heq x hx]
  apply (le_div_iff₀ hF).mpr
  have h := qCj hψ hΩ hpos heq v hx
  simpa only [mul_comm] using h
end KAE
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]
omit [FiniteDimensional ℝ E] in
theorem qq5104 (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsSymmetric) (u v : E) :
    inner ℝ (u + v) (H (u + v)) - inner ℝ (u - v) (H (u - v)) =
      4 * inner ℝ u (H v) := by
  have hs : inner ℝ v (H u) = inner ℝ u (H v) :=
    (hH v u).symm.trans (real_inner_comm _ _)
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hs]
  ring
omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem qq5105 (b : OrthonormalBasis I ℝ E) (H : E →L[ℝ] E) :
    ‖H‖ ≤ ∑ j, ∑ i, |inner ℝ (b i) (H (b j))| := by
  calc
    ‖H‖ = ‖∑ j, ∑ i, inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ := by
      conv_lhs => rw [qrI b H]
    _ ≤ ∑ j, ‖∑ i, inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ i, ‖inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ :=
      Finset.sum_le_sum (fun _ _ ↦ norm_sum_le _ _)
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, norm_rankOne, b.norm_eq_one, mul_one]
omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem qq5106 (b : OrthonormalBasis I ℝ E)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    ‖H‖ ≤ ∑ q, |inner ℝ (q5l b q) (H (q5l b q))| := by
  have hentry (i j : I) : |inner ℝ (b i) (H (b j))| ≤
      |inner ℝ (b i + b j) (H (b i + b j))| +
        |inner ℝ (b i - b j) (H (b i - b j))| := by
    have hp := qq5104 H hH (b i) (b j)
    have h₁ := neg_abs_le (inner ℝ (b i + b j) (H (b i + b j)))
    have h₂ := le_abs_self (inner ℝ (b i + b j) (H (b i + b j)))
    have h₃ := neg_abs_le (inner ℝ (b i - b j) (H (b i - b j)))
    have h₄ := le_abs_self (inner ℝ (b i - b j) (H (b i - b j)))
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (inner ℝ (b i + b j) (H (b i + b j))),
      abs_nonneg (inner ℝ (b i - b j) (H (b i - b j)))]
  have hsum := (qq5105 b H).trans
    (Finset.sum_le_sum (fun j _ ↦ Finset.sum_le_sum (fun i _ ↦ hentry i j)))
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, q5l]
  simp only [Finset.sum_add_distrib] at hsum
  have hbase : 0 ≤ ∑ i, |inner ℝ (b i) (H (b i))| :=
    Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  linarith
omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem qq5107
    (bs : Finset (OrthonormalBasis I ℝ E)) (hbs : bs.Nonempty)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    ‖H‖ ≤ ∑ j : {b // b ∈ bs} × qeU I,
      |inner ℝ (q5l j.1.val j.2) (H (q5l j.1.val j.2))| := by
  classical
  obtain ⟨b, hb⟩ := hbs
  have hs := Finset.single_le_sum
    (s := (Finset.univ : Finset {b // b ∈ bs}))
    (f := fun b ↦ ∑ q, |inner ℝ (q5l b.val q) (H (q5l b.val q))|)
    (fun b _ ↦ Finset.sum_nonneg (fun q _ ↦ abs_nonneg _))
    (Finset.mem_univ (⟨b, hb⟩ : {b // b ∈ bs}))
  exact (qq5106 b H hH).trans (by
    simpa only [Fintype.sum_prod_type] using hs)
end KAD
end
end
section
open Set Metric BoxIntegral
noncomputable section
namespace KAD
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
theorem qq5108 {lam L δ C F : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C) (hF : 0 ≤ F) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (z : EuclideanSpace ℝ ι) (r K : ℝ), 0 < r → 0 ≤ K →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ j x, x ∈ ball z (16 * (Fintype.card ι : ℝ) * r) →
        -(2 * K * lam * Fintype.card ι) ≤ qp A (w j) x) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r),
        ∀ y ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r),
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * r) ≤ ∑ j, a j * (w j x - w j y)) →
      qaF w z r ≤ θ * qaF w z (16 * (Fintype.card ι : ℝ) * r) +
        (2 * r + K * (16 * (Fintype.card ι : ℝ) * r) ^ 2) := by
  classical
  obtain ⟨θ, hθ, hθ1, hc⟩ := qZJ (ι := ι) (J := J)
    hlam hL hδ hC hF
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro z r K hr hK A w hw hlo hhi hsource hrel
  let d : ℝ := Fintype.card ι
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hrr : r ≤ 16 * d * r := by nlinarith
  let B := qcW z (2 * r) (by positivity)
  have hcenter : q1q B = z := qrL z (by positivity)
  have hrad : 8 * (Fintype.card ι : ℝ) * (2 * r) = 16 * d * r := by dsimp [d]; ring
  have hQ : q15 B ⊆ closedBall z (16 * d * r) := by
    have h := qeq B (by positivity : 0 ≤ 2 * r)
      (qiu z (by positivity))
    rw [hcenter] at h
    apply h.trans (closedBall_subset_closedBall ?_)
    change d * (2 * r) ≤ 16 * d * r
    nlinarith
  have hsmall : closedBall z r ⊆ q15 B := qBN z hr
  have hlevels (j : J) :
      q8g (w j) z (16 * d * r) ≤ q8g (w j) z r ∧
      q8g (w j) z r ≤ q8f (w j) z r ∧
      q8f (w j) z r ≤ q8f (w j) z (16 * d * r) := by
    obtain ⟨hm, hM⟩ := qBM (hw j).continuous z hr.le hrr
    obtain ⟨hl, hu⟩ := qcV (hw j).continuous
      (show z ∈ closedBall z r by simp [hr.le])
    exact ⟨hm, hl.trans hu, hM⟩
  have hout (j : J) (x) (hx : x ∈ closedBall (q1q B)
      (8 * (Fintype.card ι : ℝ) * (2 * r))) :
      q8g (w j) z (16 * d * r) ≤ w j x ∧
        w j x ≤ q8f (w j) z (16 * d * r) := by
    rw [hcenter, hrad] at hx
    exact qcV (hw j).continuous hx
  have hmax (j : J) : ∃ x ∈ q15 B, w j x = q8f (w j) z r := by
    obtain ⟨x, hx, heq⟩ := qrJ (hw j).continuous z hr.le
    exact ⟨x, hsmall hx, heq⟩
  have hmin (j : J) : ∃ x ∈ q15 B, w j x = q8g (w j) z r := by
    obtain ⟨x, hx, heq⟩ := qrK (hw j).continuous z hr.le
    exact ⟨x, hsmall hx, heq⟩
  have hcoupled (x) (hx : x ∈ q15 B) (y) (hy : y ∈ q15 B) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -(F * (2 * r)) ≤ ∑ j, a j * (w j x - w j y) := by
    obtain ⟨a, ha, hxy⟩ := hrel x (hQ hx) y (hQ hy)
    refine ⟨a, ha, ?_⟩
    nlinarith [mul_nonneg hF hr.le]
  have h := hc B (2 * r) K (by positivity) hK (qiu z (by positivity))
    A w (fun j ↦ q8f (w j) z (16 * d * r))
      (fun j ↦ q8g (w j) z (16 * d * r))
      (fun j ↦ q8f (w j) z r) (fun j ↦ q8g (w j) z r) hw
      (by simpa only [hcenter, hrad] using hlo)
      (by simpa only [hcenter, hrad] using hhi) hout
      (by simpa only [hcenter, hrad] using hsource) hlevels hmax hmin hcoupled
  simpa only [qaF, hrad, d] using h
end KAD
end
end
section
open Set Metric
noncomputable section
namespace KAD
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
theorem qq5109 {lam L δ C F K V : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C)
    (hF : 0 ≤ F) (hK : 0 ≤ K) (hV : 0 ≤ V) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (z : EuclideanSpace ℝ ι)
        (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ closedBall z 1, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ closedBall z 1, ∀ v, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ j x, x ∈ ball z 1 → -(2 * K * lam * Fintype.card ι) ≤ qp A (w j) x) →
      (∀ x ∈ closedBall z 1, ∀ y ∈ closedBall z 1,
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * dist x y) ≤ ∑ j, a j * (w j x - w j y)) →
      qaF w z 1 ≤ V →
      ∀ r, 0 < r → r ≤ 1 → qaF w z r ≤ B * r ^ α := by
  let d : ℝ := Fintype.card ι
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hd0 : 0 < d := by linarith
  let ρ := 1 / (16 * d)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_one (by positivity : 0 < 16 * d)).mpr
    linarith
  have hradius (r : ℝ) : 16 * (Fintype.card ι : ℝ) * (ρ * r) = r := by
    dsimp [ρ, d]
    field_simp
  obtain ⟨θ, hθ, hθ1, hstep⟩ := qq5108 (ι := ι) (J := J)
    hlam hL hδ hC (show 0 ≤ 32 * d * F by positivity)
  obtain ⟨α, hα, hα1, hhold⟩ := qBQ hρ hρ1 hθ.le hθ1
  obtain ⟨B, hB, hbound⟩ := hhold V (2 * ρ + K) hV (by positivity)
  refine ⟨α, B, hα, hα1, hB, ?_⟩
  intro z A w hw hlo hhi hsource hrel hstart
  apply hbound (qaF w z) hstart
    (fun r s hr hrs _ ↦ qZK (fun j ↦ (hw j).continuous) z hr.le hrs)
  intro r hr hr1
  have hc : closedBall z r ⊆ closedBall z 1 := closedBall_subset_closedBall hr1
  have hb : ball z r ⊆ ball z 1 := ball_subset_ball hr1
  have hcoupled (x) (hx : x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * (ρ * r)))
      (y) (hy : y ∈ closedBall z (16 * (Fintype.card ι : ℝ) * (ρ * r))) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -((32 * d * F) * (ρ * r)) ≤ ∑ j, a j * (w j x - w j y) := by
    rw [hradius] at hx hy
    obtain ⟨a, ha, hxy⟩ := hrel x (hc hx) y (hc hy)
    have hdist : dist x y ≤ 2 * r := by
      calc
        dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ ≤ r + r := add_le_add hx (by simpa only [mem_closedBall, dist_comm] using hy)
        _ = 2 * r := by ring
    have heq : (32 * d * F) * (ρ * r) = F * (2 * r) := by
      have he := hradius r
      change 16 * d * (ρ * r) = r at he
      nlinarith [congrArg (fun t : ℝ ↦ 2 * F * t) he]
    refine ⟨a, ha, ?_⟩
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hdist hF
    linarith
  have hs := hstep z (ρ * r) K (mul_pos hρ hr) hK A w hw
    (by simpa only [hradius] using fun x hx ↦ hlo x (hc hx))
    (by simpa only [hradius] using fun x hx ↦ hhi x (hc hx))
    (by simpa only [hradius] using fun j x hx ↦ hsource j x (hb hx)) hcoupled
  rw [hradius] at hs
  have herr : 2 * (ρ * r) + K * r ^ 2 ≤ (2 * ρ + K) * r := by
    have hpow : r ^ 2 ≤ r := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpow hK
    nlinarith
  exact hs.trans (add_le_add le_rfl herr)
end KAD
end
end
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB KAD
theorem qJD {n : ℕ} {lam L L₁ L₂ V : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (ψ F : q0 (n + 1) 4 → ℝ) (z : q0 (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z 1, (KAB.q8 (q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ closedBall z 1, KAB.qa (n + 1) (q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ closedBall z 1, ∀ v,
        lam * ‖v‖ ^ 2 ≤ q2j (q4 KAF.q3 ψ x) v ∧
        q2j (q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z 1, ‖fderiv ℝ (gradient ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z 1, ∀ y ∈ closedBall z 1,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z 1, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ 1 → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y‖ ≤ B * r ^ α := by
  classical
  let E := q0 (n + 1) 4
  let I := Fin (Module.finrank ℝ E)
  let : Nonempty I := ⟨⟨0, Module.finrank_pos (R := ℝ) (M := E)⟩⟩
  obtain ⟨bs, hbs, δ, C, hδ, hC, hdecomp⟩ :=
    KAD.qq5100 (E := E) hlam hL
  obtain ⟨b₀, hb₀⟩ := hbs
  let : Nonempty {b // b ∈ bs} := ⟨⟨b₀, hb₀⟩⟩
  let J := {b // b ∈ bs} × KAD.qeU I
  let v : J → E := fun j ↦ KAD.q5l j.1.val j.2
  let D : ℝ := 1 + ∑ j, ‖v j‖ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hvD (j : J) : ‖v j‖ ^ 2 ≤ D := by
    have hs := Finset.single_le_sum (s := (Finset.univ : Finset J))
      (f := fun i ↦ ‖v i‖ ^ 2) (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j)
    dsimp [D]
    linarith
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  have hd : 0 < d := by dsimp [d]; positivity
  let K := L₂ * D / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKscale : 2 * K * lam * d = L₂ * D := by
    dsimp [K]
    field_simp
  obtain ⟨α, B, hα, hα1, hB, hholder⟩ := KAD.qq5109
    (ι := Fin (n + 1) × Fin 4) (J := J) hlam (hlam.trans_le hL) hδ hC hL₁ hK
    (show 0 ≤ 2 * (V * D) * (Fintype.card J : ℝ) by positivity)
  refine ⟨α, B, hα, hα1, hB, ?_⟩
  intro ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let A : E → E →L[ℝ] E := fun x ↦ qD (q4 KAF.q3 ψ x)
  let w : J → E → ℝ := fun j ↦ qe (qe ψ (v j)) (v j)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hw (j : J) : ContDiff ℝ 2 (w j) := by
    have hv3 : ContDiff ℝ 3 (qe ψ (v j)) :=
      q29 hψ (by norm_num) (v j)
    exact q29 hv3 (by norm_num) (v j)
  have hwval (j : J) (x : E) : w j x = inner ℝ (v j) (fderiv ℝ (gradient ψ) x (v j)) := by
    rw [show w j x = qe (qe ψ (v j)) (v j) x from rfl,
      q4N hψ₂]
    exact (KAD.q8Q hψ₂ x (v j) (v j)).symm.trans (real_inner_comm _ _)
  have hlow (x : E) (hx : x ∈ closedBall z 1) (u : E) :
      lam * ‖u‖ ^ 2 ≤ inner ℝ u (A x u) := by
    rw [show A x = qD (q4 KAF.q3 ψ x) from rfl,
      qeE]
    exact (hell x hx u).1
  have hupp (x : E) (hx : x ∈ closedBall z 1) (u : E) :
      inner ℝ u (A x u) ≤ L * ‖u‖ ^ 2 := by
    rw [show A x = qD (q4 KAF.q3 ψ x) from rfl,
      qeE]
    exact (hell x hx u).2
  have hsource (j : J) (x : E) (hx : x ∈ ball z 1) :
      -(2 * K * lam * Fintype.card (Fin (n + 1) × Fin 4)) ≤ KAD.qp A (w j) x := by
    have hpde := qq5103 hψ isOpen_ball
      (fun x hx ↦ hpos x (ball_subset_closedBall hx))
      (fun x hx ↦ heq x (ball_subset_closedBall hx)) (v j) hx
    have hl := hlog₂ x hx (v j)
    have hm := mul_le_mul_of_nonneg_left (hvD j) hL₂
    change -(2 * K * lam * d) ≤ _
    rw [hKscale]
    exact (by linarith : -(L₂ * D) ≤
      deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v j)))) 0).trans hpde
  have hcoupled (x : E) (hx : x ∈ closedBall z 1) (y : E) (hy : y ∈ closedBall z 1) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -(L₁ * dist x y) ≤ ∑ j, a j * (w j x - w j y) := by
    obtain ⟨c, hc, hrep⟩ := hdecomp (A y)
      (qmU _) (hlow y hy) (hupp y hy)
    let a : J → ℝ := fun j ↦ c j.1 j.2
    have hr : qD (q4 KAF.q3 ψ y) =
        ∑ j, a j • rankOne ℝ (v j) (v j) := by
      change qD (q4 KAF.q3 ψ y) =
        ∑ j : {b // b ∈ bs} × KAD.qeU I,
          c j.1 j.2 • rankOne ℝ (KAD.q5l j.1.val j.2) (KAD.q5l j.1.val j.2)
      simpa only [A, Fintype.sum_prod_type] using hrep
    have hxy := qq5102 hψ₂ x y (hpos x hx) (hpos y hy)
      (heq x hx) (heq y hy) v a hr
    exact ⟨a, fun j ↦ hc j.1 j.2, (abs_le.mp (hlog x hx y hy)).1.trans hxy⟩
  have hwbound (j : J) (x : E) (hx : x ∈ closedBall z 1) : |w j x| ≤ V * D := by
    rw [hwval]
    have hvnorm := (fderiv ℝ (gradient ψ) x).le_opNorm (v j)
    have hvx := hnorm x hx
    calc
      _ ≤ ‖v j‖ * ‖fderiv ℝ (gradient ψ) x (v j)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v j‖ * (V * ‖v j‖) := mul_le_mul_of_nonneg_left
        (hvnorm.trans (mul_le_mul_of_nonneg_right hvx (norm_nonneg _))) (norm_nonneg _)
      _ = V * ‖v j‖ ^ 2 := by ring
      _ ≤ V * D := mul_le_mul_of_nonneg_left (hvD j) hV
  have hstart := KAD.qZM (fun j ↦ (hw j).continuous) z
    (by norm_num : (0 : ℝ) ≤ 1) hwbound
  have hosc := hholder z A w hw hlow hupp hsource hcoupled hstart
  intro r hr hr1 x hx y hy
  let H := fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y
  have hH : H.toLinearMap.IsSymmetric := by
    intro u v
    change inner ℝ ((fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y) u) v =
      inner ℝ u ((fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y) v)
    simp only [sub_apply, inner_sub_left, inner_sub_right]
    exact congrArg₂ (fun a b : ℝ ↦ a - b)
      (KAD.q8d hψ₂ x u v) (KAD.q8d hψ₂ y u v)
  have hrecovery := KAD.qq5107 bs ⟨b₀, hb₀⟩ H hH
  have hsum : (∑ j : J, |inner ℝ (v j) (H (v j))|) ≤ KAD.qaF w z r := by
    apply Finset.sum_le_sum
    intro j _
    have he : inner ℝ (v j) (H (v j)) = w j x - w j y := by
      simp only [H, sub_apply, inner_sub_right, hwval]
    rw [he]
    exact KAD.qZL (hw j).continuous hx hy
  exact hrecovery.trans (hsum.trans (hosc r hr hr1))
end KAE
end
end
section
open InnerProductSpace
noncomputable section
namespace KAE
open KAF KAD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def qeV (f : E → ℝ) (z : E) (R : ℝ) (x : E) : ℝ :=
  (R ^ 2)⁻¹ • f (KAD.q1k z R x)
omit [FiniteDimensional ℝ E] in
theorem qvc {f : E → ℝ} {k : WithTop ENat}
    (hf : ContDiff ℝ k f) (z : E) (R : ℝ) :
    ContDiff ℝ k (qeV f z R) :=
  (hf.comp ((KAD.qrB z R).of_le le_top)).const_smul _
theorem qq5110 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (gradient (fun y ↦ c • f y)) x = c • fderiv ℝ (gradient f) x := by
  have hg : gradient (fun y ↦ c • f y) = fun y ↦ c • gradient f y := by
    funext y
    have hd : fderiv ℝ (fun y ↦ c • f y) y = c • fderiv ℝ f y :=
      (((hf.differentiable (by norm_num)) y).hasFDerivAt.const_smul c).fderiv
    change (toDual ℝ E).symm (fderiv ℝ (fun y ↦ c • f y) y) =
      c • (toDual ℝ E).symm (fderiv ℝ f y)
    rw [hd, map_smul]
  rw [hg]
  exact ((KAD.qep hf x).hasFDerivAt.const_smul c).fderiv
theorem qq5111 {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    fderiv ℝ (gradient (qeV f z R)) x =
      fderiv ℝ (gradient f) (KAD.q1k z R x) := by
  unfold qeV
  have hcomp : ContDiff ℝ 2 (fun y ↦ f (KAD.q1k z R y)) :=
    hf.comp ((KAD.qrB z R).of_le le_top)
  rw [qq5110 hcomp,
    KAD.qBr hf, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hR), one_smul]
theorem qvd {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    fderiv ℝ (fderiv ℝ (qeV f z R)) x =
      fderiv ℝ (fderiv ℝ f) (KAD.q1k z R x) := by
  ext u v
  rw [← KAD.q8Q (qvc hf z R),
    qq5111 hf z hR, KAD.q8Q hf]
theorem qJE {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {f : q0 n s → ℝ} (hf : ContDiff ℝ 2 f)
    (z : q0 n s) {R : ℝ} (hR : R ≠ 0) (x : q0 n s) :
    q4 e (qeV f z R) x =
      q4 e f (KAD.q1k z R x) := by
  unfold q4 qT
  rw [qvd hf z hR]
end KAE
end
end
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB KAD
theorem qq5112 {n : ℕ} {lam L L₁ L₂ V R : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hV : 0 ≤ V) (hR : 0 < R) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (ψ F : q0 (n + 1) 4 → ℝ) (z : q0 (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z R, (KAB.q8 (q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ closedBall z R, KAB.qa (n + 1) (q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ closedBall z R, ∀ v,
        lam * ‖v‖ ^ 2 ≤ q2j (q4 KAF.q3 ψ x) v ∧
        q2j (q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z R, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ R → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ B * r ^ α := by
  let E := q0 (n + 1) 4
  obtain ⟨α, C, hα, hα1, hC, hc⟩ := qJD (n := n)
    hlam hL (mul_nonneg hR.le hL₁) (mul_nonneg (sq_nonneg R) hL₂) hV
  refine ⟨α, C / R ^ α, hα, hα1, div_pos hC (Real.rpow_pos_of_pos hR α), ?_⟩
  intro ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let ψ₀ := qeV ψ z R
  let F₀ : E → ℝ := fun x ↦ F (KAD.q1k z R x)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ₀ : ContDiff ℝ 4 ψ₀ := qvc hψ z R
  have himage (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      KAD.q1k z R x ∈ closedBall z R := by
    rw [mem_closedBall, KAD.q9A z x hR.le]
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith
  have himage' (x : E) (hx : x ∈ ball (0 : E) 1) :
      KAD.q1k z R x ∈ ball z R := by
    rw [mem_ball, KAD.q9A z x hR.le]
    have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith
  have hquat (x : E) : q4 KAF.q3 ψ₀ x =
      q4 KAF.q3 ψ (KAD.q1k z R x) :=
    qJE KAF.q3 hψ₂ z hR.ne' x
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ ψ₀) x =
      fderiv ℝ (fderiv ℝ ψ) (KAD.q1k z R x) :=
    qvd hψ₂ z hR.ne' x
  have hdist (x y : E) : dist (KAD.q1k z R x) (KAD.q1k z R y) =
      R * dist x y := by
    rw [show dist x y = ‖x - y‖ from _root_.dist_eq_norm x y]
    simp only [_root_.dist_eq_norm, KAD.q1k, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hline (x v : E) (t : ℝ) : KAD.q1k z R (x + t • v) =
      KAD.q1k z R x + t • (R • v) := by
    simp only [KAD.q1k, smul_add, smul_smul, mul_comm R t, add_assoc]
  have hbase := hc ψ₀ F₀ (0 : E) hψ₀
    (fun x hx ↦ by rw [hquat]; exact hpos _ (himage x hx))
    (fun x hx ↦ by rw [hquat]; exact heq _ (himage x hx))
    (fun x hx v ↦ by rw [hquat]; exact hell _ (himage x hx) v)
    (fun x hx ↦ by
      rw [KAD.q96 (hψ₀.of_le (by norm_num)), hsecond]
      exact hnorm _ (himage x hx))
    (fun x hx y hy ↦ by
      have h := hlog _ (himage x hx) _ (himage y hy)
      rw [hdist] at h
      exact h.trans_eq (by ring))
    (fun x hx v ↦ by
      have h := hlog₂ _ (himage' x hx) (R • v)
      have he : (fun t : ℝ ↦ Real.log (F₀ (x + t • v))) =
          (fun t : ℝ ↦ Real.log (F (KAD.q1k z R x + t • (R • v)))) := by
        funext t
        change Real.log (F (KAD.q1k z R (x + t • v))) = _
        rw [hline]
      rw [he]
      convert (preTransparency := .instances) h using 1 ; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR] ; ring)
  intro r hr hrR x hx y hy
  have hinverse (a : E) (ha : a ∈ closedBall z r) :
      R⁻¹ • (a - z) ∈ closedBall (0 : E) (r / R) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have ha' : ‖a - z‖ ≤ r := by
      have hd : dist a z = ‖a - z‖ := _root_.dist_eq_norm a z
      exact hd ▸ mem_closedBall.mp ha
    calc
      R⁻¹ * ‖a - z‖ = ‖a - z‖ / R := by ring
      _ ≤ r / R := div_le_div_of_nonneg_right ha' hR.le
  have h := hbase (r / R) (div_pos hr hR) ((div_le_one hR).mpr hrR)
    _ (hinverse x hx) _ (hinverse y hy)
  rw [KAD.q9Z (hψ₀.of_le (by norm_num)), hsecond, hsecond,
    KAD.qir z x hR.ne', KAD.qir z y hR.ne',
    Real.div_rpow hr.le hR.le] at h
  exact h.trans_eq (by ring)
end KAE
end
end
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace KAD
open KAE KAF KAB
theorem qq5113 {n : ℕ} {lam L L₁ L₂ V : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ (ψ F : KAE.q0 (n + 1) 4 → ℝ) (z : KAE.q0 (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z R, (KAB.q8 (KAE.q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ closedBall z R, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ closedBall z R, ∀ v,
        lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ x) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z R, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ R → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ C * (r / R) ^ α := by
  let E := KAE.q0 (n + 1) 4
  obtain ⟨α, C, hα, hα1, hC, hc⟩ := KAE.qJD (n := n)
    hlam hL hL₁ hL₂ hV
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro R hR hR1 ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let ψ₀ := KAE.qeV ψ z R
  let F₀ : E → ℝ := fun x ↦ F (q1k z R x)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ₀ : ContDiff ℝ 4 ψ₀ := KAE.qvc hψ z R
  have himage (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      q1k z R x ∈ closedBall z R := by
    rw [mem_closedBall, q9A z x hR.le]
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith
  have himage' (x : E) (hx : x ∈ ball (0 : E) 1) :
      q1k z R x ∈ ball z R := by
    rw [mem_ball, q9A z x hR.le]
    have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith
  have hquat (x : E) : KAE.q4 KAF.q3 ψ₀ x =
      KAE.q4 KAF.q3 ψ (q1k z R x) :=
    KAE.qJE KAF.q3 hψ₂ z hR.ne' x
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ ψ₀) x =
      fderiv ℝ (fderiv ℝ ψ) (q1k z R x) :=
    KAE.qvd hψ₂ z hR.ne' x
  have hdist (x y : E) : dist (q1k z R x) (q1k z R y) =
      R * dist x y := by
    rw [show dist x y = ‖x - y‖ from _root_.dist_eq_norm x y]
    simp only [_root_.dist_eq_norm, q1k, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hline (x v : E) (t : ℝ) : q1k z R (x + t • v) =
      q1k z R x + t • (R • v) := by
    simp only [q1k, smul_add, smul_smul, mul_comm R t, add_assoc]
  have hbase := hc ψ₀ F₀ (0 : E) hψ₀
    (fun x hx ↦ by rw [hquat]; exact hpos _ (himage x hx))
    (fun x hx ↦ by rw [hquat]; exact heq _ (himage x hx))
    (fun x hx v ↦ by rw [hquat]; exact hell _ (himage x hx) v)
    (fun x hx ↦ by
      rw [q96 (hψ₀.of_le (by norm_num)), hsecond]
      exact hnorm _ (himage x hx))
    (fun x hx y hy ↦ by
      have h := hlog _ (himage x hx) _ (himage y hy)
      rw [hdist] at h
      exact h.trans (by nlinarith [mul_nonneg hL₁ (dist_nonneg (x := x) (y := y))]))
    (fun x hx v ↦ by
      have h := hlog₂ _ (himage' x hx) (R • v)
      have he : (fun t : ℝ ↦ Real.log (F₀ (x + t • v))) =
          (fun t : ℝ ↦ Real.log (F (q1k z R x + t • (R • v)))) := by
        funext t
        change Real.log (F (q1k z R (x + t • v))) = _
        rw [hline]
      rw [he]
      apply le_trans _ h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      have hsq : R ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hL₂ (sq_nonneg ‖v‖)])
  intro r hr hrR x hx y hy
  have hinverse (a : E) (ha : a ∈ closedBall z r) :
      R⁻¹ • (a - z) ∈ closedBall (0 : E) (r / R) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have ha' : ‖a - z‖ ≤ r := by
      have hd : dist a z = ‖a - z‖ := _root_.dist_eq_norm a z
      exact hd ▸ mem_closedBall.mp ha
    calc
      R⁻¹ * ‖a - z‖ = ‖a - z‖ / R := by ring
      _ ≤ r / R := div_le_div_of_nonneg_right ha' hR.le
  have h := hbase (r / R) (div_pos hr hR) ((div_le_one hR).mpr hrR)
    _ (hinverse x hx) _ (hinverse y hy)
  rw [q9Z (hψ₀.of_le (by norm_num)), hsecond, hsecond,
    qir z x hR.ne', qir z y hR.ne'] at h
  exact h
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric InnerProductSpace KAE KAF KAB
open scoped Matrix ComplexOrder
local instance qq6489 {n : ℕ} : NormedAddCommGroup
    (KAE.q0 (n + 1) 4 →L[ℝ] KAE.q0 (n + 1) 4 →L[ℝ] ℝ) := inferInstance
theorem qJF {n : ℕ}
    {r : KAE.q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 1 r)
    {K U : Set (KAE.q0 (n + 1) 4)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c)
    {lam L L₁ L₂ V : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ κ β C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ (ψ F : KAE.q0 (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (KAB.q8 (KAE.q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ x) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ x ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → r x = -c * h →
      ∀ y ∈ closedBall x (κ * h), y ∈ U ∩ {y | r y < 0} ∧
        ‖fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ ψ) x‖ ≤
          C * (dist y x / (κ * h)) ^ β := by
  obtain ⟨κ, hκ, hκ1, hball⟩ := qq5096 hr hK hU hKU hc
  obtain ⟨β, C, hβ, hβ1, hC, hholder⟩ :=
    qq5113 hlam hL hL₁ hL₂ hV
  refine ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ x hx h hh hh1 hrx y hy
  have hkh : 0 < κ * h := mul_pos hκ hh
  have hkh1 : κ * h ≤ 1 := (mul_le_of_le_one_left hh.le hκ1).trans hh1
  have hsubset := hball x hx h hh hh1 hrx
  refine ⟨hsubset hy, ?_⟩
  have hb := hholder (κ * h) hkh hkh1 ψ F x hψ
    (fun z hz => hpos z (hsubset hz)) (fun z hz => heq z (hsubset hz))
    (fun z hz => hell z (hsubset hz)) (fun z hz => hnorm z (hsubset hz))
    (fun z hz w hw => hlog z (hsubset hz) w (hsubset hw))
    (fun z hz => hlog₂ z (hsubset (ball_subset_closedBall hz)))
  by_cases hxy : y = x
  · subst y
    simp [hβ.ne']
  · have hd : 0 < dist y x := dist_pos.mpr hxy
    exact hb (dist y x) hd (mem_closedBall.mp hy) y (by simp only [mem_closedBall, le_refl])
      x (mem_closedBall_self hd.le)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq5114 {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z'‖ ≤
      V ^ 2 * ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ +
        (3 * V ^ 3 + V ^ 2) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z' =
      q28 J (A - B) +
        (q28 J B - q28 K B) +
        (q3r u G z - q3r u G z') := by
    rw [qeI hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      qeI hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (q28 J A + q3r u G z) -
      (q28 K B + q3r u G z') = _
    rw [qnM]
    abel
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (qb7 y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖q28 J B - q28 K B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    apply (qum J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := qHT hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hmain : ‖q28 J (A - B)‖ ≤ V ^ 2 * ‖A - B‖ := by
    apply (qjQ J (A - B)).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [hG1 z hz, norm_nonneg J]) (norm_nonneg _)
  have hn := (norm_add_le (q28 J (A - B) +
    (q28 J B - q28 K B)) (q3r u G z - q3r u G z')).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  dsimp [A, B] at *
  nlinarith
theorem qq5115 {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S)
    {h β C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (_ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hd : ‖z - z'‖ ≤ h)
    (hphys : ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      C * (‖z - z'‖ / h) ^ β) :
    ‖fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z'‖ ≤
      (V ^ 2 * C + 3 * V ^ 3 + V ^ 2) * (‖z - z'‖ / h) ^ β := by
  have hratio : 0 ≤ ‖z - z'‖ / h := div_nonneg (norm_nonneg _) hh.le
  have hratio1 : ‖z - z'‖ / h ≤ 1 := (div_le_one hh).2 hd
  have hdp : ‖z - z'‖ ≤ (‖z - z'‖ / h) ^ β := by
    calc
      ‖z - z'‖ ≤ ‖z - z'‖ / h := le_div_self (norm_nonneg _) hh hh1
      _ ≤ (‖z - z'‖ / h) ^ β := Real.self_le_rpow_of_le_one hratio hratio1 hβ1
  have hb := qq5114 hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have h1 := mul_le_mul_of_nonneg_left hphys (sq_nonneg V)
  have h2 := mul_le_mul_of_nonneg_left hdp (show 0 ≤ 3 * V ^ 3 + V ^ 2 by positivity)
  nlinarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq5116 {u B : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S)
    {h β C K : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hd : ‖z - z'‖ ≤ h)
    (hphys : ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      C * (‖z - z'‖ / h) ^ β)
    (hback : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖) :
    ‖fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z'‖ ≤
      (V ^ 2 * C + 3 * V ^ 3 + V ^ 2 + K) * (‖z - z'‖ / h) ^ β := by
  have hpu : ContDiff ℝ 2 (fun y => u (G y)) := hu.comp (hG.of_le (by norm_num))
  have hpB : ContDiff ℝ 2 (fun y => B (G y)) := hB.comp (hG.of_le (by norm_num))
  have hbase := qq5115 hu hG hS hV hu1 hu2 hG1 hG2 hG3
    hz hz' hh hh1 hβ hβ1 hd hphys
  have hdp : ‖z - z'‖ ≤ (‖z - z'‖ / h) ^ β := by
    exact (le_div_self (norm_nonneg _) hh hh1).trans
      (Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hh).2 hd) hβ1)
  have hback' := hback.trans (mul_le_mul_of_nonneg_left hdp hK)
  rw [qgw hpu hpB, qgw hpu hpB]
  have hid :
      (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z) -
      (fderiv ℝ (gradient (fun y => u (G y))) z' - fderiv ℝ (gradient (fun y => B (G y))) z') =
      (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z') -
      (fderiv ℝ (gradient (fun y => B (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z') := by abel
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add hbase hback').trans_eq (by ring))
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric InnerProductSpace KAE KAF KAB
open scoped Matrix ComplexOrder
theorem qq5117 {n : ℕ}
    {r B : KAE.q0 (n + 1) 4 → ℝ}
    {G : KAE.q0 (n + 1) 4 → KAE.q0 (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G)
    {ν : KAE.q0 (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (KAE.q0 (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ qf ν, G x ∈ U)
    {c lam L L₁ L₂ V : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V)
    (hrG : ∀ x ∈ qf ν, r (G x) = -c * inner ℝ ν x)
    (hG1 : ∀ x ∈ qf ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ σ β D : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      ∀ (ψ F : KAE.q0 (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (KAB.q8 (KAE.q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ x) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      ∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
      ∀ y ∈ closedBall x (σ * inner ℝ ν x / 2),
        ‖fderiv ℝ (fderiv ℝ (fun z => ψ (G z) - B (G z))) y -
          fderiv ℝ (fderiv ℝ (fun z => ψ (G z) - B (G z))) x‖ ≤
            D * (‖y - x‖ / inner ℝ ν x) ^ β := by
  have hS : IsCompact (qf ν) := by
    have he : qf ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [qf, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, hdepth⟩ :=
    qJF hr (hS.image hG.continuous) hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hGU x hx) hc hlam hL hL₁ hL₂ hV.le
  obtain ⟨K, hK, hback⟩ := quo
    (B := fun z => B (G z)) (hB.comp hG) hS (q9Y ν)
  let σ := min 1 (κ / (V + 1))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hκ (by linarith))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hVσ : V * σ ≤ κ := by
    have ht := (le_div_iff₀ (show 0 < V + 1 by linarith)).mp (min_le_right 1 (κ / (V + 1)))
    change σ * (V + 1) ≤ κ at ht
    nlinarith
  let C' := C * (V / κ) ^ β
  let D := V ^ 2 * C' + 3 * V ^ 3 + V ^ 2 + K
  have hC' : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos (div_pos hV hκ) _)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨σ, β, D, hσ, hσ1, hβ, hβ1, hD, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 x hx hxν y hy
  let h := inner ℝ ν x
  have hh : 0 < h := hxν
  have hhx : h ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ν x).trans_eq (by rw [hν, one_mul]))
  have hh1 : h ≤ 1 := by linarith
  have hxc : x ∈ qf ν := ⟨by linarith, hxν.le⟩
  have hdist : ‖y - x‖ ≤ σ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hdist_half : ‖y - x‖ ≤ h / 2 := hdist.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hσ1) (by norm_num))
  have hyc : y ∈ qf ν := by
    constructor
    · have hn := norm_add_le (y - x) x
      rw [sub_add_cancel] at hn
      linarith
    · have hi := abs_real_inner_le_norm ν (y - x)
      rw [hν, one_mul, inner_sub_right] at hi
      have hl := (abs_le.mp hi).1
      change -‖y - x‖ ≤ inner ℝ ν y - h at hl
      linarith
  have hGdiff : ‖G y - G x‖ ≤ V * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ qf ν) => hG.differentiable (by norm_num) z)
      hG1 (q9Y ν) hxc hyc
  have hGball : G y ∈ closedBall (G x) (κ * h) := by
    rw [mem_closedBall, _root_.dist_eq_norm]
    have ht := mul_le_mul_of_nonneg_left hdist hV.le
    have ht' := mul_le_mul_of_nonneg_right hVσ hh.le
    nlinarith
  have hb := (hdepth ψ F hψ hpos heq hell hnorm hlog hlog₂ (G x)
    ⟨x, hxc, rfl⟩ h hh hh1 (hrG x hxc) (G y) hGball).2
  have hfrac : dist (G y) (G x) / (κ * h) ≤ (V / κ) * (‖y - x‖ / h) := by
    rw [_root_.dist_eq_norm]
    calc
      ‖G y - G x‖ / (κ * h) ≤ (V * ‖y - x‖) / (κ * h) :=
        div_le_div_of_nonneg_right hGdiff (mul_pos hκ hh).le
      _ = (V / κ) * (‖y - x‖ / h) := by field_simp
  have hpow := Real.rpow_le_rpow (show 0 ≤ dist (G y) (G x) / (κ * h) by positivity) hfrac hβ.le
  rw [Real.mul_rpow (div_pos hV hκ).le (div_nonneg (norm_nonneg _) hh.le)] at hpow
  have hphys : ‖fderiv ℝ (gradient ψ) (G y) - fderiv ℝ (gradient ψ) (G x)‖ ≤
      C' * (‖y - x‖ / h) ^ β := by
    rw [q9Z (hψ.of_le (by norm_num))]
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp [C']; ring))
  have hrem : ContDiff ℝ 2 (fun z => ψ (G z) - B (G z)) :=
    ((hψ.of_le (by norm_num)).comp (hG.of_le (by norm_num))).sub
      ((hB.of_le (by norm_num)).comp (hG.of_le (by norm_num)))
  rw [← q9Z hrem]
  exact qq5116 (hψ.of_le (by norm_num)) (hB.of_le (by norm_num))
    hG (q9Y ν) hV.le hψ1 hψ2 hG1 hG2 hG3 hyc hxc
    hh hh1 hβ.le hβ1.le hK.le (by linarith) hphys (hback y hyc x hxc)
end KAD
end
end
section
noncomputable section
namespace KAD
open InnerProductSpace
open KAE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qq5118 {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (x z e : E) :
    ‖fderiv ℝ (KAE.qe u e) x - fderiv ℝ (KAE.qe u e) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z‖ * ‖e‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : (fderiv ℝ (KAE.qe u e) x -
      fderiv ℝ (KAE.qe u e) z) w =
      (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z) w e := by
    simp only [sub_apply]
    rw [show fderiv ℝ (KAE.qe u e) x w =
      fderiv ℝ (fderiv ℝ u) x w e from KAE.q4N hu w e x,
      show fderiv ℝ (KAE.qe u e) z w =
      fderiv ℝ (fderiv ℝ u) z w e from KAE.q4N hu w e z]
  rw [he]
  exact (ContinuousLinearMap.le_opNorm₂ _ w e).trans_eq (by ring)
theorem qq5119 (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 → ∀ w,
      |inner ℝ (H w) e| ≤ M * ‖w‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 8 * M := by
  have hall (w e : E) (he : inner ℝ ν e = 0) :
      |inner ℝ (H w) e| ≤ (M * ‖w‖) * ‖e‖ := by
    exact qI1 (innerSL ℝ (H w)) ν (hrow · · · w) e he
  have hh := qI0 H hν hH hM hM
    (fun w e _ he => hall w e he)
    (fun e he => by simpa only [hν, mul_one] using hall ν e he)
  nlinarith
theorem qq5120
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) {ν x z : E} (hν : ‖ν‖ = 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 →
      ‖fderiv ℝ (KAE.qe u e) x -
        fderiv ℝ (KAE.qe u e) z‖ ≤ M) :
    let H := fderiv ℝ (gradient u) x - fderiv ℝ (gradient u) z
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 8 * M := by
  dsimp only
  let H := fderiv ℝ (gradient u) x - fderiv ℝ (gradient u) z
  have hH : H.toLinearMap.IsSymmetric :=
    (q8d hu x).sub (q8d hu z)
  apply qq5119 H hν hH hM
  intro e he hνe w
  have hid : inner ℝ (H w) e =
      (fderiv ℝ (KAE.qe u e) x -
        fderiv ℝ (KAE.qe u e) z) w := by
    simp only [H, sub_apply, inner_sub_left, q6w hu.contDiffAt]
    rw [show fderiv ℝ (KAE.qe u e) x w =
      fderiv ℝ (fderiv ℝ u) x w e from KAE.q4N hu w e x,
      show fderiv ℝ (KAE.qe u e) z w =
      fderiv ℝ (fderiv ℝ u) z w e from KAE.q4N hu w e z]
  rw [hid]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right (hrow e he hνe) (norm_nonneg _))
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq5121 {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    {ν z : E} (hν : ‖ν‖ = 1) (hz : ‖z‖ < 1) (hνz : inner ℝ ν z = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ ν y = 0 → u y = 0)
    {h κ A B a b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hexp : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 →
      ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ ν y →
        |fderiv ℝ u y e - fderiv ℝ (fderiv ℝ u) z ν e * inner ℝ ν y| ≤
          A * h ^ a * inner ℝ ν y)
    (hint : ∀ y ∈ Metric.closedBall (z + h • ν) (κ * h / 2),
      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) (z + h • ν)‖ ≤
        B * (‖y - (z + h • ν)‖ / h) ^ b) :
    let H := fderiv ℝ (gradient u) (z + h • ν) - fderiv ℝ (gradient u) z
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤
      8 * ((8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b))) := by
  apply qq5120 (hu.of_le (by norm_num)) hν
    (by positivity)
  intro e he hνe
  have hφ : ContDiff ℝ 2 (KAE.qe u e) :=
    KAE.q29 hu (by norm_num) e
  have hφzero : ∀ᶠ y in 𝓝 z, inner ℝ ν y = 0 → KAE.qe u e y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)]
      with y hy hflat
    change fderiv ℝ u y e = 0
    exact qq4852 (hu.differentiable (by norm_num)) hν
      (by simpa using hy) hflat hνe hzero
  apply qq4971 hν hνz hh hh1 hκ hκ1 hA hB ha hb
    (hφ.differentiable (by norm_num) z) hφzero
    (fun y _ => hφ.differentiable (by norm_num) y)
  · intro y hy hyν
    have hd : fderiv ℝ (KAE.qe u e) z ν =
        fderiv ℝ (fderiv ℝ u) z ν e := KAE.q4N (hu.of_le (by norm_num)) ν e z
    simpa only [KAE.qe, hd] using hexp e he hνe y hy hyν
  · intro y hy
    apply (qq5118 (hu.of_le (by norm_num)) y (z + h • ν) e).trans
    exact (mul_le_mul_of_nonneg_right (hint y hy) (norm_nonneg e)).trans
      (mul_le_of_le_one_right (by positivity) he)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter Metric InnerProductSpace KAE KAF KAB
open scoped Topology Matrix ComplexOrder
theorem qq5122 {n : ℕ}
    {r B : KAE.q0 (n + 1) 4 → ℝ}
    {P G : KAE.q0 (n + 1) 4 → KAE.q0 (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : KAE.q0 (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (KAE.q0 (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ qf ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ qf ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ qf ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hG1 : ∀ x ∈ qf ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : KAE.q0 (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (KAB.q8 (KAE.q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ x) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, ‖KAE.qD (KAE.q4 KAF.q3 ψ (G x))‖ ≤ V) →
      (∀ x ∈ qf ν, ‖qP (fderiv ℝ P (G x))
        (KAE.qD (KAE.q4 KAF.q3 ψ (G x)))‖ ≤ V) →
      (∀ x ∈ qf ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (qP (fderiv ℝ P (G x))
          (KAE.qD (KAE.q4 KAF.q3 ψ (G x))) w)) →
      (∀ x ∈ qf ν, ∀ w, inner ℝ w
        (qP (fderiv ℝ P (G x))
          (KAE.qD (KAE.q4 KAF.q3 ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ q2C ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ q2C ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      let H := fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) (z + h • ν) -
        fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) z
      ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ M * h ^ γ := by
  obtain ⟨a, ha, ha1, hexp⟩ := qq5095 (n := n + 1) hlamp hLp
  obtain ⟨A, hA, hexp⟩ := hexp P G B hP hG hB V hV.le
  obtain ⟨σ, b, D, hσ, hσ1, hb, hb1, hD, hint⟩ :=
    qq5117 hr hB hG hν hU hGU hc hlam hL hL₁ hL₂ hV hrG hG1 hG2 hG3
  let γ := a * b / (1 + b)
  have hγ : 0 < γ := div_pos (mul_pos ha hb) (by linarith)
  have hγ1 : γ < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 + b)).2
    have hm := mul_lt_mul_of_pos_right ha1 hb
    nlinarith
  let A' := A * (4 : ℝ) ^ a
  let M := 8 * (8 * A' / σ ^ (1 + a) + D)
  have hA' : 0 < A' := mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨γ, M, hγ, hγ1, hM, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hAop hAA hloP hhiP hF hF1 hzero z hz hzν h hh hh8
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have heqg (x) (hx : x ∈ q2C ν) :
      (fun y => KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ y)) =ᶠ[𝓝 (G x)] F := by
    have hxc : x ∈ qf ν := ⟨hx.1.le, hx.2.le⟩
    have hrx : r (G x) < 0 := by rw [hrG x hxc]; nlinarith [mul_pos hc hx.2]
    have hopen : IsOpen (U ∩ {y | r y < 0}) := hU.inter (isOpen_lt hr.continuous continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hGU x hxc, hrx⟩] with y hy
    exact heq y hy
  have hex := hexp ν hν hinv ψ F hψ3 hψ1 hψ2 hAop hAA hloP hhiP hF hF1 heqg hzero
  have hi := hint ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2
  have hw : ContDiff ℝ 3 (fun y => ψ (G y) - B (G y)) := (hψ3.comp hG).sub (hB.comp hG)
  let x := z + h • ν
  have hheight : inner ℝ ν x = h := by
    have hvv : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    dsimp [x]
    rw [inner_add_right, hzν, real_inner_smul_right, hvv]
    ring
  have hxnorm : ‖x‖ ≤ 1 / 4 := by
    have ht := norm_add_le z (h • ν)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh] at ht
    exact ht.trans (by linarith)
  have hrem := qq5121 hw hν (by linarith) hzν
    (fun y hy hyv => sub_eq_zero.mpr (hzero y (by linarith) hyv))
    hh (by linarith) hσ hσ1 hA'.le hD.le ha hb
    (fun e he hνe y hy hyν => by
      have he' := hex e he hνe z (by linarith) hzν (4 * h) (by positivity) (by linarith) y
        (by linarith) hyν
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hh.le] at he'
      exact he'.trans_eq (by dsimp [A']; ring))
    (fun y hy => by
      have hy' : y ∈ closedBall x (σ * inner ℝ ν x / 2) := by simpa only [hheight] using hy
      simpa only [hheight] using hi x hxnorm (by rwa [hheight]) y hy')
  dsimp only
  convert (preTransparency := .instances) hrem using 1 ; dsimp [γ, M] ; ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace KAE KAF KAB
open scoped Matrix ComplexOrder
theorem qq5123 {n : ℕ} [Nonempty (Fin n)]
    {u B : KAE.q0 n 4 → ℝ} {G : KAE.q0 n 4 → KAE.q0 n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : KAE.q0 n 4} {V lam α M K D h : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (_ : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : z ∈ qf v) (hz' : z' ∈ qf v)
    (hh : 0 < h) (hh1 : h ≤ 1) (hdist : ‖z - z'‖ ≤ h)
    (hu1 : ∀ y ∈ qf v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ qf v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ qf v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ qf v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ qf v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : KAE.q0 n 4 →L[ℝ] KAE.q0 n 4) (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (KAE.q0 n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (KAE.q0 n 4))
    (hrem : ∃ t : ℝ,
      ‖(fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z') -
          t • rankOne ℝ v v‖ ≤ M * h ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (KAB.q8 (KAE.q4 KAF.q3 u (G z))).PosDef)
    (hpos' : (KAB.q8 (KAE.q4 KAF.q3 u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (KAE.qD (KAE.q4 KAF.q3 u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (KAE.qD (KAE.q4 KAF.q3 u (G z')) w))
    (hA : ‖KAE.qD (KAE.q4 KAF.q3 u (G z))‖ ≤ V)
    (hA' : ‖KAE.qD (KAE.q4 KAF.q3 u (G z'))‖ ≤ V)
    (hlog : |Real.log (KAB.qa n (KAE.q4 KAF.q3 u (G z))) -
      Real.log (KAB.qa n (KAE.q4 KAF.q3 u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (KAE.q0 n 4) * V * R) / (lam / V ^ 2)) + R) *
        h ^ α := by
  have hdist_s : ‖z - z'‖ ≤ h ^ α :=
    hdist.trans (Real.self_le_rpow_of_le_one hh.le hh1 hα)
  have hbackground := hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := hrem
  have hpu : ContDiff ℝ 2 (fun y => u (G y)) := hu.comp (hG.of_le (by norm_num))
  have hpB : ContDiff ℝ 2 (fun y => B (G y)) := hB.comp (hG.of_le (by norm_num))
  have hid : (fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v =
      ((fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z') - t • rankOne ℝ v v) +
      (fderiv ℝ (gradient (fun y => B (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z') := by
    rw [qgw hpu hpB, qgw hpu hpB]
    abel
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (M + K) * h ^ α := by
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add ht hbackground).trans_eq (by ring))
  have herr := qHV hu hG (q9Y v) hV.le
    hu1 hu2 hG1 hG2 hG3 hz hz' Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := qHQ hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hz) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert (preTransparency := .instances) hb using 1 ; ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter Metric InnerProductSpace KAE KAF KAB
open scoped Topology Matrix ComplexOrder
theorem qq5124 {n : ℕ}
    {r B : KAE.q0 (n + 1) 4 → ℝ}
    {P G : KAE.q0 (n + 1) 4 → KAE.q0 (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : KAE.q0 (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (KAE.q0 (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ qf ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ qf ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ qf ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ qf ν, ‖fderiv ℝ P (G x)‖ ≤ V)
    (hG1 : ∀ x ∈ qf ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : KAE.q0 (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (KAB.q8 (KAE.q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ x) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, (KAB.q8 (KAE.q4 KAF.q3 ψ (G x))).PosDef) →
      (∀ x ∈ qf ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (KAE.qD (KAE.q4 KAF.q3 ψ (G x)) w)) →
      (∀ x ∈ qf ν, ‖KAE.qD (KAE.q4 KAF.q3 ψ (G x))‖ ≤ V) →
      (∀ x ∈ qf ν, ‖qP (fderiv ℝ P (G x))
        (KAE.qD (KAE.q4 KAF.q3 ψ (G x)))‖ ≤ V) →
      (∀ x ∈ qf ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (qP (fderiv ℝ P (G x))
          (KAE.qD (KAE.q4 KAF.q3 ψ (G x))) w)) →
      (∀ x ∈ qf ν, ∀ w, inner ℝ w
        (qP (fderiv ℝ P (G x))
          (KAE.qD (KAE.q4 KAF.q3 ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ qf ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ qf ν, F (G x) ≠ 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      ‖fderiv ℝ (gradient ψ) (G (z + h • ν)) - fderiv ℝ (gradient ψ) (G z)‖ ≤ M * h ^ γ := by
  obtain ⟨γ, M, hγ, hγ1, hM, hnon⟩ := qq5122
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hV hlamp hLp hrG hinv hG1 hG2 hG3
  have hS : IsCompact (qf ν) := by
    have he : qf ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [qf, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨K, hK, hback⟩ := quo
    (B := fun y => B (G y)) (hB.comp hG) hS (q9Y ν)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (KAE.q0 (n + 1) 4) * V * R) /
    (lam / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨γ, C, hγ, hγ1, hC, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hAA hloP hhiP hF hFne hF1 hzero z hz hzν h hh hh8
  have hψ2c : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hrem := hnon ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hAop hAA hloP hhiP
    (fun y hy => hF y ⟨hy.1.le, hy.2.le⟩)
    (fun y hy => hF1 y ⟨hy.1.le, hy.2.le⟩) hzero z hz hzν h hh hh8
  let x := z + h • ν
  have hheight : inner ℝ ν x = h := by
    have hvv : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    dsimp [x]
    rw [inner_add_right, hzν, real_inner_smul_right, hvv]
    ring
  have hxnorm : ‖x‖ ≤ 1 / 4 := by
    have ht := norm_add_le z (h • ν)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh] at ht
    exact ht.trans (by linarith)
  have hxc : x ∈ qf ν := ⟨by linarith, by rw [hheight]; exact hh.le⟩
  have hzc : z ∈ qf ν := ⟨by linarith, hzν.ge⟩
  have hxopen : x ∈ q2C ν := ⟨by linarith, by rwa [hheight]⟩
  have hdist : ‖x - z‖ = h := by
    dsimp [x]
    rw [add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh]
  have hpde (y) (hy : y ∈ q2C ν) :
      KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ (G y)) = F (G y) := by
    have hyc : y ∈ qf ν := ⟨hy.1.le, hy.2.le⟩
    apply heq (G y) ⟨hGU y hyc, ?_⟩
    change r (G y) < 0
    rw [hrG y hyc]
    nlinarith [mul_pos hc hy.2]
  have heqz := qI5 hψ2c hFc hG.continuous hν (by linarith) hzν hpde
  have hlogxz : |Real.log (KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ (G x))) -
      Real.log (KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ (G z)))| ≤ V ^ 2 * ‖x - z‖ := by
    rw [hpde x hxopen, heqz]
    have ht := qI4 (q9Y ν) hF
      (fun y _ => hG.differentiable (by norm_num) y) hFne hV.le hV.le hF1 hG1 hxc hzc
    convert (preTransparency := .instances) ht using 1 ; ring
  have hinverses := qjo (hP.differentiable (by norm_num) (G x))
    (hG.differentiable (by norm_num) x) (hinv x hxc)
  have hrank : ∃ t : ℝ,
      ‖(fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) x -
        fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) z) -
          t • rankOne ℝ ν ν‖ ≤ M * h ^ γ := by
    exact ⟨_, hrem⟩
  exact qq5123 hψ2c (hB.of_le (by norm_num)) hG
    hν hV hlam hγ1.le hM.le hK.le (sq_nonneg V) hxc hzc hh (by linarith) hdist.le
    hψ1 hψ2 hG1 hG2 hG3 (fderiv ℝ P (G x)) (hP1 x hxc)
    hinverses.2 hinverses.1 hrank (hback x hxc z hzc) (hposS x hxc) (hposS z hzc)
    (hloS x hxc) (hloS z hzc) (hAop x hxc) (hAop z hzc) hlogxz
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric InnerProductSpace KAE KAF KAB
open scoped Matrix ComplexOrder
theorem qq5125 {n : ℕ}
    {r B : KAE.q0 (n + 1) 4 → ℝ}
    {G : KAE.q0 (n + 1) 4 → KAE.q0 (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (_ : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G)
    {ν : KAE.q0 (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (KAE.q0 (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ qf ν, G x ∈ U)
    {c lam L L₁ L₂ V : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V)
    (hrG : ∀ x ∈ qf ν, r (G x) = -c * inner ℝ ν x)
    (hG1 : ∀ x ∈ qf ν, ‖fderiv ℝ G x‖ ≤ V)
    (_ : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (_ : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ σ β D : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      ∀ (ψ F : KAE.q0 (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (KAB.q8 (KAE.q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ x) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      ∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
      ∀ y ∈ closedBall x (σ * inner ℝ ν x / 2),
        ‖fderiv ℝ (gradient ψ) (G y) -
          fderiv ℝ (gradient ψ) (G x)‖ ≤
            D * (‖y - x‖ / inner ℝ ν x) ^ β := by
  have hS : IsCompact (qf ν) := by
    have he : qf ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [qf, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, hdepth⟩ :=
    qJF hr (hS.image hG.continuous) hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hGU x hx) hc hlam hL hL₁ hL₂ hV.le
  let σ := min 1 (κ / (V + 1))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hκ (by linarith))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hVσ : V * σ ≤ κ := by
    have ht := (le_div_iff₀ (show 0 < V + 1 by linarith)).mp (min_le_right 1 (κ / (V + 1)))
    change σ * (V + 1) ≤ κ at ht
    nlinarith
  let C' := C * (V / κ) ^ β
  let D := C'
  have hC' : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos (div_pos hV hκ) _)
  have hD : 0 < D := hC'
  refine ⟨σ, β, D, hσ, hσ1, hβ, hβ1, hD, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 x hx hxν y hy
  let h := inner ℝ ν x
  have hh : 0 < h := hxν
  have hhx : h ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ν x).trans_eq (by rw [hν, one_mul]))
  have hh1 : h ≤ 1 := by linarith
  have hxc : x ∈ qf ν := ⟨by linarith, hxν.le⟩
  have hdist : ‖y - x‖ ≤ σ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hdist_half : ‖y - x‖ ≤ h / 2 := hdist.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hσ1) (by norm_num))
  have hyc : y ∈ qf ν := by
    constructor
    · have hn := norm_add_le (y - x) x
      rw [sub_add_cancel] at hn
      linarith
    · have hi := abs_real_inner_le_norm ν (y - x)
      rw [hν, one_mul, inner_sub_right] at hi
      have hl := (abs_le.mp hi).1
      change -‖y - x‖ ≤ inner ℝ ν y - h at hl
      linarith
  have hGdiff : ‖G y - G x‖ ≤ V * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ qf ν) => hG.differentiable (by norm_num) z)
      hG1 (q9Y ν) hxc hyc
  have hGball : G y ∈ closedBall (G x) (κ * h) := by
    rw [mem_closedBall, _root_.dist_eq_norm]
    have ht := mul_le_mul_of_nonneg_left hdist hV.le
    have ht' := mul_le_mul_of_nonneg_right hVσ hh.le
    nlinarith
  have hb := (hdepth ψ F hψ hpos heq hell hnorm hlog hlog₂ (G x)
    ⟨x, hxc, rfl⟩ h hh hh1 (hrG x hxc) (G y) hGball).2
  have hfrac : dist (G y) (G x) / (κ * h) ≤ (V / κ) * (‖y - x‖ / h) := by
    rw [_root_.dist_eq_norm]
    calc
      ‖G y - G x‖ / (κ * h) ≤ (V * ‖y - x‖) / (κ * h) :=
        div_le_div_of_nonneg_right hGdiff (mul_pos hκ hh).le
      _ = (V / κ) * (‖y - x‖ / h) := by field_simp
  have hpow := Real.rpow_le_rpow (show 0 ≤ dist (G y) (G x) / (κ * h) by positivity) hfrac hβ.le
  rw [Real.mul_rpow (div_pos hV hκ).le (div_nonneg (norm_nonneg _) hh.le)] at hpow
  have hphys : ‖fderiv ℝ (gradient ψ) (G y) - fderiv ℝ (gradient ψ) (G x)‖ ≤
      C' * (‖y - x‖ / h) ^ β := by
    rw [q9Z (hψ.of_le (by norm_num))]
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp [C']; ring))
  exact hphys
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric
theorem qq5126
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} {f : X → Y} {height : X → ℝ}
    {a b κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hheight_nonneg : ∀ x ∈ K, 0 ≤ height x)
    (hbound : ∀ x ∈ K, ‖f x‖ ≤ V)
    (hboundary : ∀ x ∈ K, ∀ y ∈ K,
      ‖f x - f y‖ ≤ A * (height x + dist x y) ^ a + C * dist x y ^ a)
    (hinterior : ∀ x ∈ K, ∀ y ∈ K, 0 < height x →
      dist x y ≤ κ * height x / 2 →
      ‖f x - f y‖ ≤ B * (dist x y / height x) ^ b) :
    let γ := min a b / 2
    let q := min 1 ((κ / 2) ^ 2)
    let D := A * 2 ^ a + C + B + 2 * V / q ^ γ + 1
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ := by
  let γ := min a b / 2
  let q := min 1 ((κ / 2) ^ 2)
  have hγ : 0 < γ := half_pos (lt_min ha hb)
  have hq : 0 < q := lt_min zero_lt_one (sq_pos_of_pos (half_pos hκ))
  have hqpow : 0 < q ^ γ := Real.rpow_pos_of_pos hq _
  let D := A * 2 ^ a + C + B + 2 * V / q ^ γ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hterm : 0 ≤ 2 * V / q ^ γ := by positivity
  have htermA : 0 ≤ A * 2 ^ a := by positivity
  change ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let d := dist x y
  have hd' : 0 < d := hd
  by_cases hsmall : d < q
  · have hd1 : d ≤ 1 := hsmall.le.trans (min_le_left _ _)
    have hdκ : d ≤ (κ / 2) ^ 2 := hsmall.le.trans (min_le_right _ _)
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
    have hs2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd'.le
    have hs1 : Real.sqrt d ≤ 1 := by nlinarith
    have hds : d ≤ Real.sqrt d := by nlinarith
    have hsκ : Real.sqrt d ≤ κ / 2 := by nlinarith
    have hpowa : d ^ (a / 2) ≤ d ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 hγ.le
        (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hpowb : d ^ (b / 2) ≤ d ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 hγ.le
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have hsa : (Real.sqrt d) ^ a = d ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd'.le]
      congr 1
      ring
    have hsb : (Real.sqrt d) ^ b = d ^ (b / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd'.le]
      congr 1
      ring
    by_cases hheight : height x ≤ Real.sqrt d
    · have hbase : height x + d ≤ 2 * Real.sqrt d := by linarith
      have hpow : (height x + d) ^ a ≤ (2 * Real.sqrt d) ^ a := by
        exact Real.rpow_le_rpow (add_nonneg (hheight_nonneg x hx) hd'.le) hbase ha.le
      have hpa : d ^ a ≤ d ^ (a / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 (half_pos ha).le (by linarith)
      have hrough := hboundary x hx y hy
      have ht : ‖f x - f y‖ ≤ (A * 2 ^ a + C) * d ^ (a / 2) := by
        calc
          ‖f x - f y‖ ≤ A * (height x + d) ^ a + C * d ^ a := hrough
          _ ≤ A * (2 * Real.sqrt d) ^ a + C * d ^ (a / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow hA) (mul_le_mul_of_nonneg_left hpa hC)
          _ = (A * 2 ^ a + C) * d ^ (a / 2) := by
            rw [Real.mul_rpow (by norm_num) hs.le, hsa]
            ring
      calc
        ‖f x - f y‖ ≤ (A * 2 ^ a + C) * d ^ (a / 2) := ht
        _ ≤ (A * 2 ^ a + C) * d ^ γ := mul_le_mul_of_nonneg_left hpowa (by positivity)
        _ ≤ D * d ^ γ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
          dsimp [D]
          linarith
    · have hh : Real.sqrt d < height x := lt_of_not_ge hheight
      have hhpos : 0 < height x := hs.trans hh
      have hclose : d ≤ κ * height x / 2 := by nlinarith
      have hratio : d / height x ≤ Real.sqrt d := by
        apply (div_le_iff₀ hhpos).2
        nlinarith
      have hpow := Real.rpow_le_rpow (div_pos hd' hhpos).le hratio hb.le
      rw [hsb] at hpow
      calc
        ‖f x - f y‖ ≤ B * (d / height x) ^ b := hinterior x hx y hy hhpos hclose
        _ ≤ B * d ^ (b / 2) := mul_le_mul_of_nonneg_left hpow hB
        _ ≤ B * d ^ γ := mul_le_mul_of_nonneg_left hpowb hB
        _ ≤ D * d ^ γ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
          dsimp [D]
          linarith
  · have hlarge : q ≤ d := le_of_not_gt hsmall
    have hpow : q ^ γ ≤ d ^ γ := Real.rpow_le_rpow hq.le hlarge hγ.le
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2 * V := by linarith [hbound x hx, hbound y hy]
      _ = (2 * V / q ^ γ) * q ^ γ := by field_simp
      _ ≤ (2 * V / q ^ γ) * d ^ γ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ D * d ^ γ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
        dsimp [D]
        linarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric
theorem qq5127
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} {height : X → ℝ} {proj : X → X}
    {a b c κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hheight : ∀ x ∈ K, 0 ≤ height x ∧ height x ≤ 1)
    (hheight_lip : ∀ x ∈ K, ∀ y ∈ K, height y ≤ height x + dist x y)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D ∧ ∀ f : X → Y,
      (∀ x ∈ K, ‖f x‖ ≤ V) →
      (∀ x ∈ K, ‖f x - f (proj x)‖ ≤ A * height x ^ a) →
      (∀ x ∈ K, ∀ y ∈ K, ‖f (proj x) - f (proj y)‖ ≤ C * dist x y ^ c) →
      (∀ x ∈ K, ∀ y ∈ K, 0 < height x → dist x y ≤ κ * height x / 2 →
        ‖f x - f y‖ ≤ B * (dist x y / height x) ^ b) →
      ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ := by
  let a₀ := min a c
  let γ := min a₀ b / 2
  let q := min 1 ((κ / 2) ^ 2)
  let D := (2 * A) * 2 ^ a₀ + C + B + 2 * V / q ^ γ + 1
  have ha₀ : 0 < a₀ := lt_min ha hc
  have hγ : 0 < γ := half_pos (lt_min ha₀ hb)
  have hγ1 : γ < 1 := by
    have ht : min a₀ b ≤ b := min_le_right _ _
    dsimp [γ]
    linarith
  have hq : 0 < q := lt_min zero_lt_one (sq_pos_of_pos (half_pos hκ))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro f hbound happ htrace hint
  apply qq5126 ha₀ hb hκ (by positivity) hB hC hV
    (fun x hx => (hheight x hx).1) hbound _ hint
  intro x hx y hy
  have hd : 0 ≤ dist x y := dist_nonneg
  have hd1 := hdiam x hx y hy
  have hp (z : X) (hz : z ∈ K) : height z ^ a ≤ height z ^ a₀ :=
    Real.rpow_le_rpow_of_exponent_ge' (hheight z hz).1 (hheight z hz).2 ha₀.le (min_le_left _ _)
  have hxpow : height x ^ a₀ ≤ (height x + dist x y) ^ a₀ :=
    Real.rpow_le_rpow (hheight x hx).1 (by linarith) ha₀.le
  have hypow : height y ^ a₀ ≤ (height x + dist x y) ^ a₀ :=
    Real.rpow_le_rpow (hheight y hy).1 (hheight_lip x hx y hy) ha₀.le
  have hd_pow : dist x y ^ c ≤ dist x y ^ a₀ :=
    Real.rpow_le_rpow_of_exponent_ge' hd hd1 ha₀.le (min_le_right _ _)
  have hleft := (happ x hx).trans (mul_le_mul_of_nonneg_left ((hp x hx).trans hxpow) hA)
  have hright := (happ y hy).trans (mul_le_mul_of_nonneg_left ((hp y hy).trans hypow) hA)
  have hmiddle := (htrace x hx y hy).trans (mul_le_mul_of_nonneg_left hd_pow hC)
  have htri : ‖f x - f y‖ ≤ ‖f x - f (proj x)‖ +
      ‖f (proj x) - f (proj y)‖ + ‖f (proj y) - f y‖ := by
    have he : f x - f y = (f x - f (proj x)) +
        (f (proj x) - f (proj y)) + (f (proj y) - f y) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev (f (proj y)) (f y)] at htri
  linarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric InnerProductSpace
theorem qq5128
    {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup Y] {ν : E} (hν : ‖ν‖ = 1)
    {a b c κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D ∧ ∀ f : E → Y,
      (∀ x ∈ qf ν, ‖f x‖ ≤ V) →
      (∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 → ∀ h : ℝ,
        0 < h → h ≤ 1 / 8 → ‖f (z + h • ν) - f z‖ ≤ A * h ^ a) →
      (∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 →
        inner ℝ ν z = 0 → inner ℝ ν z' = 0 →
        ‖f z - f z'‖ ≤ C * ‖z - z'‖ ^ c) →
      (∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
        ∀ y ∈ closedBall x (κ * inner ℝ ν x / 2),
        ‖f y - f x‖ ≤ B * (‖y - x‖ / inner ℝ ν x) ^ b) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y → ‖f x - f y‖ ≤ D * ‖x - y‖ ^ γ := by
  let K := {x : E | ‖x‖ ≤ 1 / 8 ∧ 0 ≤ inner ℝ ν x}
  let height := fun x : E => inner ℝ ν x
  let proj := fun x : E => x - height x • ν
  have hheight (x : E) : |height x| ≤ ‖x‖ := by
    simpa [height, hν] using abs_real_inner_le_norm ν x
  have hproj (x : E) : ‖proj x‖ ≤ ‖x‖ := qm3 ν x hν
  have hproj0 (x : E) : inner ℝ ν (proj x) = 0 := by
    simp [proj, height, inner_sub_right, real_inner_smul_right, hν]
  have hhlip (x y : E) : height y ≤ height x + dist x y := by
    have ht := abs_real_inner_le_norm ν (y - x)
    rw [hν, one_mul, inner_sub_right] at ht
    rw [dist_eq_norm, norm_sub_rev x y]
    dsimp [height]
    linarith [(abs_le.mp ht).2]
  have hplip (x y : E) : ‖proj x - proj y‖ ≤ ‖x - y‖ := by
    have he : proj x - proj y = (x - y) - (inner ℝ ν (x - y)) • ν := by
      simp only [proj, height, inner_sub_right, sub_smul]
      abel
    rw [he]
    exact qm3 ν (x - y) hν
  obtain ⟨γ, D, hγ, hγ1, hD, hglue⟩ :=
    qq5127 (Y := Y) (K := K)
      (height := height) (proj := proj) ha hb hb1 hc hκ hA hB hC hV
      (fun x hx => ⟨hx.2, (le_abs_self _).trans ((hheight x).trans (by linarith [hx.1]))⟩)
      (fun x _ y _ => hhlip x y)
      (fun x hx y hy => by
        rw [dist_eq_norm]
        exact (norm_sub_le x y).trans (by linarith [hx.1, hy.1]))
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro f hbound happ htrace hint
  have hresult := hglue f
    (fun x hx => hbound x ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx => ?_)
    (fun x hx y hy => ?_)
    (fun x hx y hy hh hxy => ?_)
  · intro x y hx hy hxν hyν
    simpa only [dist_eq_norm] using hresult x ⟨hx, hxν⟩ y ⟨hy, hyν⟩
  · by_cases hh : height x = 0
    · have he : proj x = x := by simp [proj, hh]
      rw [he, sub_self, norm_zero]
      positivity
    · have hhpos : 0 < height x := lt_of_le_of_ne hx.2 (Ne.symm hh)
      have hh8 : height x ≤ 1 / 8 := (le_abs_self _).trans ((hheight x).trans hx.1)
      have he : proj x + height x • ν = x := sub_add_cancel _ _
      have ht := happ (proj x) ((hproj x).trans hx.1) (hproj0 x) (height x) hhpos hh8
      rwa [he] at ht
  · have ht := htrace (proj x) (proj y) ((hproj x).trans hx.1)
      ((hproj y).trans hy.1) (hproj0 x) (hproj0 y)
    exact ht.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((hplip x y).trans_eq (dist_eq_norm x y).symm) hc.le) hC)
  · rw [norm_sub_rev (f x) (f y)]
    have hyball : y ∈ closedBall x (κ * inner ℝ ν x / 2) := by
      rw [mem_closedBall, dist_comm y x]
      exact hxy
    have ht := hint x (by linarith [hx.1]) hh y hyball
    simpa only [norm_sub_rev y x, dist_eq_norm] using ht
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter Metric InnerProductSpace KAE KAF KAB
open scoped Topology Matrix ComplexOrder
theorem qq5129 {n : ℕ}
    {r B : KAE.q0 (n + 1) 4 → ℝ}
    {P G : KAE.q0 (n + 1) 4 → KAE.q0 (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : KAE.q0 (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (KAE.q0 (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ qf ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ qf ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ qf ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ qf ν, ‖fderiv ℝ P (G x)‖ ≤ V)
    (hG1 : ∀ x ∈ qf ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : KAE.q0 (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (KAB.q8 (KAE.q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ x) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, (KAB.q8 (KAE.q4 KAF.q3 ψ (G x))).PosDef) →
      (∀ x ∈ qf ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (KAE.qD (KAE.q4 KAF.q3 ψ (G x)) w)) →
      (∀ x ∈ qf ν, ‖KAE.qD (KAE.q4 KAF.q3 ψ (G x))‖ ≤ V) →
      (∀ x ∈ qf ν, ‖qP (fderiv ℝ P (G x))
        (KAE.qD (KAE.q4 KAF.q3 ψ (G x)))‖ ≤ V) →
      (∀ x ∈ qf ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (qP (fderiv ℝ P (G x))
          (KAE.qD (KAE.q4 KAF.q3 ψ (G x))) w)) →
      (∀ x ∈ qf ν, ∀ w, inner ℝ w
        (qP (fderiv ℝ P (G x))
          (KAE.qD (KAE.q4 KAF.q3 ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ qf ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ qf ν, F (G x) ≠ 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y →
        ‖fderiv ℝ (gradient ψ) (G x) - fderiv ℝ (gradient ψ) (G y)‖ ≤
          M * ‖x - y‖ ^ γ := by
  obtain ⟨a, A, ha, ha1, hA, happ⟩ := qq5124
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hV hlamp hLp hrG hinv hP1 hG1 hG2 hG3
  obtain ⟨κ, b, Cint, hκ, hκ1, hb, hb1, hCint, hint⟩ :=
    qq5125
      hr hB hG hν hU hGU hc hlam hL hL₁ hL₂ hV hrG hG1 hG2 hG3
  obtain ⟨d, Ctrace, hd, hd1, hCtrace, htrace⟩ :=
    qq4858 hlamp hLp hlam hV P G B hP hG hB
  obtain ⟨γ, D, hγ, hγ1, hD, hglue⟩ :=
    qq5128
      (Y := KAE.q0 (n + 1) 4 →L[ℝ] KAE.q0 (n + 1) 4)
      hν ha hb hb1 hd hκ hA.le hCint.le hCtrace.le hV.le
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hAA hloP hhiP hF hFne hF1 hzero
  have heqg (x) (hx : x ∈ q2C ν) :
      (fun y => KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ y)) =ᶠ[𝓝 (G x)] F := by
    have hxc : x ∈ qf ν := ⟨hx.1.le, hx.2.le⟩
    have hrx : r (G x) < 0 := by rw [hrG x hxc]; nlinarith [mul_pos hc hx.2]
    have hopen : IsOpen (U ∩ {y | r y < 0}) := hU.inter (isOpen_lt hr.continuous continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hGU x hxc, hrx⟩] with y hy
    exact heq y hy
  exact hglue (fun x => fderiv ℝ (gradient ψ) (G x)) hψ2
    (happ ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS
      hAop hAA hloP hhiP hF hFne hF1 hzero)
    (htrace ν hν hinv hP1 hG1 hG2 hG3 ψ F (hψ.of_le (by norm_num)) hFc
      hψ1 hψ2 hposS hAop hAA hloS hloP hhiP hF hFne hF1 heqg hzero)
    (hint ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2)
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter Metric InnerProductSpace KAE KAF KAB
open scoped Topology Matrix ComplexOrder
theorem qq5130 {n : ℕ}
    {r B : KAE.q0 (n + 1) 4 → ℝ}
    {P G : KAE.q0 (n + 1) 4 → KAE.q0 (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : KAE.q0 (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (KAE.q0 (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ qf ν, G x ∈ U)
    {c lam L L₁ L₂ V C0 : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hC0 : 0 < C0)
    (hrG : ∀ x ∈ qf ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ qf ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ qf ν, ‖fderiv ℝ P (G x)‖ ≤ C0)
    (hG1 : ∀ x ∈ qf ν, ‖fderiv ℝ G x‖ ≤ C0)
    (hG2 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ C0)
    (hG3 : ∀ x ∈ qf ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ C0) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : KAE.q0 (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (KAB.q8 (KAE.q4 KAF.q3 ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ x) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ qf ν, (KAB.q8 (KAE.q4 KAF.q3 ψ (G x))).PosDef) →
      (∀ x ∈ qf ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (KAE.qD (KAE.q4 KAF.q3 ψ (G x)) w)) →
      (∀ x ∈ qf ν, ‖KAE.qD (KAE.q4 KAF.q3 ψ (G x))‖ ≤ V) →
      (∀ x ∈ qf ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ qf ν, F (G x) ≠ 0) →
      (∀ x ∈ qf ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y →
        ‖fderiv ℝ (gradient ψ) (G x) - fderiv ℝ (gradient ψ) (G y)‖ ≤
          M * ‖x - y‖ ^ γ := by
  let W := V + C0 + C0 ^ 2 * V + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hCV : 0 ≤ C0 ^ 2 * V := mul_nonneg (sq_nonneg C0) hV.le
  have hVW : V ≤ W := by dsimp [W]; linarith
  have hCW : C0 ≤ W := by dsimp [W]; linarith
  have hC2W : C0 ^ 2 * V ≤ W := by dsimp [W]; linarith
  obtain ⟨γ, D, hγ, hγ1, hD, hholder⟩ := qq5129
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hW
    (div_pos hlam (sq_pos_of_pos hC0)) (mul_pos hV (sq_pos_of_pos hC0))
    hrG hinv (fun x hx => (hP1 x hx).trans hCW)
    (fun x hx => (hG1 x hx).trans hCW)
    (fun x hx => (hG2 x hx).trans hCW)
    (fun x hx => (hG3 x hx).trans hCW)
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hF hFne hF1 hzero
  have hupper (z) (hz : z ∈ qf ν) (w : KAE.q0 (n + 1) 4) :
      inner ℝ w (KAE.qD (KAE.q4 KAF.q3 ψ (G z)) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (KAE.qD (KAE.q4 KAF.q3 ψ (G z))).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hAop z hz) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hb (z) (hz : z ∈ qf ν) := qq4433
    (fderiv ℝ P (G z)) (fderiv ℝ G z) (KAE.qD (KAE.q4 KAF.q3 ψ (G z)))
    hC0 hlam.le hV.le
    (qjo (hP.differentiable (by norm_num) (G z))
      (hG.differentiable (by norm_num) z) (hinv z hz)).1
    (hP1 z hz) (hG1 z hz) (hloS z hz) (hupper z hz)
  have hAA (z) (hz : z ∈ qf ν) :
      ‖qP (fderiv ℝ P (G z))
        (KAE.qD (KAE.q4 KAF.q3 ψ (G z)))‖ ≤ W := by
    apply (qnQ _ _).trans
    apply le_trans _ hC2W
    exact mul_le_mul (by nlinarith [norm_nonneg (fderiv ℝ P (G z)), hP1 z hz])
      (hAop z hz) (norm_nonneg _) (sq_nonneg C0)
  exact hholder ψ F hψ hFc hpos heq hell
    (fun x hx => (hnorm x hx).trans hVW) hlog hlog₂
    (fun x hx => (hψ1 x hx).trans hVW) (fun x hx => (hψ2 x hx).trans hVW) hposS hloS
    (fun x hx => (hAop x hx).trans hVW) hAA (fun x hx w => (hb x hx w).1)
    (fun x hx w => (hb x hx w).2) hF hFne (fun x hx => (hF1 x hx).trans hVW) hzero
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Filter InnerProductSpace KAE KAF KAB
open scoped Topology Matrix ComplexOrder
theorem qq5131 {n : ℕ}
    {r B : KAE.q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r) (hB : ContDiff ℝ 3 B)
    (x : KAE.q0 (n + 1) 4) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0)
    {U : Set (KAE.q0 (n + 1) 4)} (hU : IsOpen U) (hxU : x ∈ U)
    {lam V L₁ L₂ : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hLV : lam ≤ V)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ∃ ρ α C : ℝ, 0 < ρ ∧ 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (u f : KAE.q0 (n + 1) 4 → ℝ), ContDiff ℝ 4 u → Continuous f →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ u y‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ (gradient u) y‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → (KAB.q8 (KAE.q4 KAF.q3 u y)).PosDef) →
      (∀ y ∈ U, r y ≤ 0 → ‖KAE.qD (KAE.q4 KAF.q3 u y)‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (KAE.qD (KAE.q4 KAF.q3 u y) w)) →
      (∀ y ∈ U, r y ≤ 0 → DifferentiableAt ℝ f y) →
      (∀ y ∈ U, r y ≤ 0 → f y ≠ 0) →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ f y‖ / |f y| ≤ V) →
      (∀ y ∈ U, r y < 0 → KAB.qa (n + 1) (KAE.q4 KAF.q3 u y) = f y) →
      (∀ y ∈ U ∩ {z | r z < 0}, ∀ z ∈ U ∩ {z | r z < 0},
        |Real.log (f y) - Real.log (f z)| ≤ L₁ * dist y z) →
      (∀ y ∈ U ∩ {z | r z < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => Real.log (f (y + t • v)))) 0) →
      (∀ y ∈ U, r y = 0 → u y = B y) →
      ∀ y ∈ Metric.closedBall x ρ, r y ≤ 0 →
      ∀ y' ∈ Metric.closedBall x ρ, r y' ≤ 0 →
        ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) y'‖ ≤ C * ‖y - y'‖ ^ α := by
  obtain ⟨v, c, C0, G, P, hv, hc, hC0, hG, hP, hG0, hchart⟩ :=
    qtp hr x hreg hU hxU
  have hC0p : 0 < C0 := lt_of_lt_of_le zero_lt_one hC0
  have hmem (z) (hz : z ∈ qf v) : z ∈ Metric.closedBall (0 : KAE.q0 (n + 1) 4) 2 := by
    have hh : ‖z‖ ≤ 2 := by linarith [hz.1]
    simpa using hh
  have hinv (z) (hz : z ∈ qf v) := (hchart z (hmem z hz)).2.1
  have hrG (z) (hz : z ∈ qf v) : r (G z) = -c * inner ℝ v z := by
    simpa only [hrx, sub_zero] using (hchart z (hmem z hz)).2.2.1
  obtain ⟨α, Cb, hα, hα1, hCb, hholder⟩ := qq5130
    (hr.of_le (by norm_num)) hB hG hP hv hU
    (fun z hz => (hchart z (hmem z hz)).1)
    hc hlam hLV hL₁ hL₂ hV hC0p hrG hinv
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.2.2)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.1)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.1)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.2.1)
  obtain ⟨ρ, Lp, hρ, hLp, hcover, hLip⟩ := qFm hP hG hG0
    ((hchart 0 (by simp)).2.1)
  refine ⟨ρ, α, Cb * Lp ^ α, hρ, hα, hα1, mul_pos hCb (Real.rpow_pos_of_pos hLp _), ?_⟩
  intro u f hu hf hDu hD2u hpos hA hlo hdf hfne hf1 heq hlog hlog₂ hzero
  have hactive (z) (hz : z ∈ qf v) : G z ∈ U ∧ r (G z) ≤ 0 := by
    have hh := hchart z (hmem z hz)
    refine ⟨hh.1, ?_⟩
    have hl := hh.2.2.1
    rw [hrx, sub_zero] at hl
    rw [hl]
    nlinarith [hz.2]
  have hgz (z) (hz : ‖z‖ ≤ 2) (hvz : inner ℝ v z = 0) : u (G z) = B (G z) := by
    have hh := hchart z (by simpa using hz)
    apply hzero (G z) hh.1
    have hl := hh.2.2.1
    simpa [hrx, hvz] using hl
  have hupper (y) (hy : y ∈ U) (hry : r y ≤ 0) (w : KAE.q0 (n + 1) 4) :
      inner ℝ w (KAE.qD (KAE.q4 KAF.q3 u y) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (KAE.qD (KAE.q4 KAF.q3 u y)).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA y hy hry) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hest := hholder u f hu hf
    (fun y hy => hpos y hy.1 hy.2.le)
    (fun y hy => heq y hy.1 hy.2)
    (fun y hy w => by
      rw [← KAE.qeE]
      exact ⟨hlo y hy.1 hy.2.le w, hupper y hy.1 hy.2.le w⟩)
    (fun y hy => by
      simpa only [q96 (hu.of_le (by norm_num))] using hD2u y hy.1 hy.2.le)
    hlog hlog₂
    (fun z hz => hDu _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hD2u _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hpos _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hlo _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hA _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hdf _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hfne _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hf1 _ (hactive z hz).1 (hactive z hz).2) hgz
  intro y hy hry y' hy' hry'
  have hcy := hcover y hy
  have hcy' := hcover y' hy'
  have hflat (a) (ha : a ∈ Metric.closedBall x ρ) (hra : r a ≤ 0) : 0 ≤ inner ℝ v (P a) := by
    have hca := hcover a ha
    have hh := (hchart (P a) (by have := hca.2; simpa using (show ‖P a‖ ≤ 2 by linarith))).2.2.1
    rw [hca.1, hrx, sub_zero] at hh
    nlinarith
  have hh := hest (P y) (P y') hcy.2 hcy'.2 (hflat y hy hry) (hflat y' hy' hry')
  rw [hcy.1, hcy'.1] at hh
  calc
    _ ≤ Cb * ‖P y - P y'‖ ^ α := hh
    _ ≤ Cb * (Lp * ‖y - y'‖) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hLip y hy y' hy') hα.le) hCb.le
    _ = (Cb * Lp ^ α) * ‖y - y'‖ ^ α := by rw [Real.mul_rpow hLp.le (norm_nonneg _)]; ring
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric InnerProductSpace KAE KAF KAB
open scoped Matrix ComplexOrder
theorem qq5132 {n : ℕ}
    {Ω : Set (KAE.q0 (n + 1) 4)} (hΩ : IsOpen Ω)
    (x : KAE.q0 (n + 1) 4) (hx : x ∈ Ω)
    {lam L L₁ L₂ V : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ ρ a C : ℝ, 0 < ρ ∧ 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ ψ F : KAE.q0 (n + 1) 4 → ℝ, ContDiff ℝ 4 ψ →
      (∀ y ∈ Ω, (KAB.q8 (KAE.q4 KAF.q3 ψ y)).PosDef) →
      (∀ y ∈ Ω, KAB.qa (n + 1) (KAE.q4 KAF.q3 ψ y) = F y) →
      (∀ y ∈ Ω, ∀ v, lam * ‖v‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 ψ y) v ∧
        KAE.q2j (KAE.q4 KAF.q3 ψ y) v ≤ L * ‖v‖ ^ 2) →
      (∀ y ∈ Ω, ‖fderiv ℝ (gradient ψ) y‖ ≤ V) →
      (∀ y ∈ Ω, ∀ z ∈ Ω, |Real.log (F y) - Real.log (F z)| ≤ L₁ * dist y z) →
      (∀ y ∈ Ω, ∀ v, -L₂ * ‖v‖ ^ 2 ≤
        deriv (deriv (fun t : ℝ => Real.log (F (y + t • v)))) 0) →
      ∀ y ∈ closedBall x ρ, ∀ z ∈ closedBall x ρ,
        ‖fderiv ℝ (gradient ψ) y - fderiv ℝ (gradient ψ) z‖ ≤ C * dist y z ^ a := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  obtain ⟨a, C, ha, ha1, hC, hholder⟩ := KAE.qq5112
    hlam hL hL₁ hL₂ hV (half_pos hε)
  refine ⟨ε / 8, a, C, by positivity, ha, ha1, hC, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ y hy z hz
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  by_cases hyz : y = z
  · subst z
    simp [Real.zero_rpow ha.ne']
  have hd : 0 < dist y z := dist_pos.mpr hyz
  have hdist : dist y z ≤ ε / 2 := by
    have ht := dist_triangle y x z
    have hy' : dist y x ≤ ε / 8 := hy
    have hz' : dist z x ≤ ε / 8 := hz
    rw [dist_comm x z] at ht
    linarith
  have hsub : closedBall y (ε / 2) ⊆ Ω := by
    intro w hw
    apply hball
    have hw' : dist w y ≤ ε / 2 := hw
    have hy' : dist y x ≤ ε / 8 := hy
    have ht := dist_triangle w y x
    change dist w x < ε
    linarith
  have ht := hholder ψ F y hψ
    (fun w hw => hpos w (hsub hw)) (fun w hw => heq w (hsub hw))
    (fun w hw => hell w (hsub hw))
    (fun w hw => by simpa only [q96 hψ2] using hnorm w (hsub hw))
    (fun w hw v hv => hlog w (hsub hw) v (hsub hv))
    (fun w hw => hlog₂ w (hsub (ball_subset_closedBall hw)))
    (dist y z) hd hdist y (by simp [hd.le]) z (by simp [dist_comm])
  rwa [← q9Z hψ2] at ht
end KAD
end
end
section
noncomputable section
namespace KAD
open Set Metric
theorem qq5133
    {X V P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]
    {K : Set X} (hK : IsCompact K) (F : P → X → V)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ p x, x ∈ K → ‖F p x‖ ≤ M)
    (hlocal : ∀ x ∈ K, ∃ r a C : ℝ,
      0 < r ∧ 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r → ∀ z, z ∈ K → dist z x ≤ r →
        ‖F p y - F p z‖ ≤ C * dist y z ^ a) :
    ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → ∀ z, z ∈ K → ‖F p y - F p z‖ ≤ C * dist y z ^ a := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, by simp⟩
  choose r a C hr ha ha1 hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let α := min (1 / 2 : ℝ) (t.inf' htn a)
  let δ := min (1 : ℝ) (t.inf' htn (fun i => r i / 2))
  let C₀ := t.sup' htn C
  have hα : 0 < α := lt_min (by norm_num) ((Finset.lt_inf'_iff htn).2 (fun i _ => ha i))
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i)))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hterm : 0 ≤ 2 * M / δ ^ α := div_nonneg (by positivity) hδα.le
  refine ⟨α, C₀ + 2 * M / δ ^ α + 1, hα, hα1, by positivity, ?_⟩
  intro p y hy z hz
  have hdist : 0 ≤ dist y z := dist_nonneg
  by_cases hclose : dist y z < δ
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hδi : δ ≤ r i / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    have hzi : dist z (i : X) ≤ r i := by
      have ht' := dist_triangle z y (i : X)
      rw [dist_comm z y] at ht'
      linarith
    have hh := hloc i p y hy (by linarith) z hz hzi
    have hαi : α ≤ a i := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hd1 : dist y z ≤ 1 := hclose.le.trans (min_le_left _ _)
    have hp : dist y z ^ a i ≤ dist y z ^ α := by
      exact Real.rpow_le_rpow_of_exponent_ge' hdist hd1 hα.le hαi
    calc
      ‖F p y - F p z‖ ≤ C i * dist y z ^ a i := hh
      _ ≤ C₀ * dist y z ^ α := mul_le_mul (Finset.le_sup' C hi) hp
        (Real.rpow_nonneg hdist _) hC₀.le
      _ ≤ (C₀ + 2 * M / δ ^ α + 1) * dist y z ^ α := by
        gcongr
        linarith
  · have hfar : δ ≤ dist y z := le_of_not_gt hclose
    have hp : δ ^ α ≤ dist y z ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
    calc
      ‖F p y - F p z‖ ≤ ‖F p y‖ + ‖F p z‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hbound p y hy, hbound p z hz]
      _ = (2 * M / δ ^ α) * δ ^ α := by field_simp
      _ ≤ (2 * M / δ ^ α) * dist y z ^ α := mul_le_mul_of_nonneg_left hp hterm
      _ ≤ (C₀ + 2 * M / δ ^ α + 1) * dist y z ^ α := by
        gcongr
        linarith
end KAD
end
end
section
noncomputable section
namespace KAD
open Set InnerProductSpace KAE KAF KAB
open scoped Topology Matrix ComplexOrder
theorem qq5134 {n : ℕ}
    {P : Type*} {r B : KAE.q0 (n + 1) 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hB : ContDiff ℝ 3 B)
    {U K : Set (KAE.q0 (n + 1) 4)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hKr : ∀ x ∈ K, r x ≤ 0)
    (hreg : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    {lam V L₁ L₂ : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hLV : lam ≤ V)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (u f : P → KAE.q0 (n + 1) 4 → ℝ)
    (hu : ∀ p, ContDiff ℝ 4 (u p)) (hf : ∀ p, Continuous (f p))
    (hDu : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (u p) y‖ ≤ V)
    (hD2u : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (gradient (u p)) y‖ ≤ V)
    (hpos : ∀ p y, y ∈ U → r y ≤ 0 →
      (KAB.q8 (KAE.q4 KAF.q3 (u p) y)).PosDef)
    (hA : ∀ p y, y ∈ U → r y ≤ 0 →
      ‖KAE.qD (KAE.q4 KAF.q3 (u p) y)‖ ≤ V)
    (hlo : ∀ p y, y ∈ U → r y ≤ 0 → ∀ w,
      lam * ‖w‖ ^ 2 ≤ inner ℝ w (KAE.qD (KAE.q4 KAF.q3 (u p) y) w))
    (hdf : ∀ p y, y ∈ U → r y ≤ 0 → DifferentiableAt ℝ (f p) y)
    (hfne : ∀ p y, y ∈ U → r y ≤ 0 → f p y ≠ 0)
    (hf1 : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (f p) y‖ / |f p y| ≤ V)
    (heq : ∀ p y, y ∈ U → r y < 0 →
      KAB.qa (n + 1) (KAE.q4 KAF.q3 (u p) y) = f p y)
    (hlog : ∀ p y, y ∈ U ∩ {z | r z < 0} → ∀ z, z ∈ U ∩ {z | r z < 0} →
      |Real.log (f p y) - Real.log (f p z)| ≤ L₁ * dist y z)
    (hlog₂ : ∀ p y, y ∈ U ∩ {z | r z < 0} → ∀ v,
      -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => Real.log (f p (y + t • v)))) 0)
    (hzero : ∀ p y, y ∈ U → r y = 0 → u p y = B y) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → ∀ z, z ∈ K →
        ‖fderiv ℝ (gradient (u p)) y - fderiv ℝ (gradient (u p)) z‖ ≤
          C * ‖y - z‖ ^ α := by
  have hell (p) (y) (hy : y ∈ U ∩ {z | r z < 0}) (w : KAE.q0 (n + 1) 4) :
      lam * ‖w‖ ^ 2 ≤ KAE.q2j (KAE.q4 KAF.q3 (u p) y) w ∧
      KAE.q2j (KAE.q4 KAF.q3 (u p) y) w ≤ V * ‖w‖ ^ 2 := by
    rw [← KAE.qeE]
    refine ⟨hlo p y hy.1 hy.2.le w, ?_⟩
    apply (real_inner_le_norm _ _).trans
    have hh := (KAE.qD (KAE.q4 KAF.q3 (u p) y)).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA p y hy.1 hy.2.le) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  obtain ⟨α, C, hα, hα1, hC, hh⟩ := qq5133 hK
    (fun p y => fderiv ℝ (gradient (u p)) y) hV.le
    (fun p y hy => hD2u p y (hKU hy) (hKr y hy)) (by
      intro x hx
      by_cases hrx : r x = 0
      · obtain ⟨ρ, α, C, hρ, hα, hα1, hC, hh⟩ :=
          qq5131 hr hB x hrx (hreg x hx hrx)
            hU (hKU hx) hlam hV hLV hL₁ hL₂
        refine ⟨ρ, α, C, hρ, hα, hα1, hC, ?_⟩
        intro p y hy hxy z hz hxz
        simpa only [dist_eq_norm] using hh (u p) (f p) (hu p) (hf p)
          (hDu p) (hD2u p) (hpos p) (hA p) (hlo p) (hdf p) (hfne p) (hf1 p)
          (heq p) (hlog p) (hlog₂ p) (hzero p) y hxy (hKr y hy) z hxz (hKr z hz)
      · have hrx' : r x < 0 := lt_of_le_of_ne (hKr x hx) hrx
        obtain ⟨ρ, α, C, hρ, hα, hα1, hC, hh⟩ :=
          qq5132
            (hU.inter (isOpen_lt hr.continuous continuous_const)) x ⟨hKU hx, hrx'⟩
            hlam hLV hL₁ hL₂ hV.le
        refine ⟨ρ, α, C, hρ, hα, hα1, hC, ?_⟩
        intro p y hy hxy z hz hxz
        exact hh (u p) (f p) (hu p)
          (fun y hy => hpos p y hy.1 hy.2.le)
          (fun y hy => heq p y hy.1 hy.2)
          (hell p) (fun y hy => hD2u p y hy.1 hy.2.le)
          (hlog p) (hlog₂ p) y hxy z hxz)
  exact ⟨α, C, hα, hα1, hC, fun p y hy z hz => by
    simpa only [dist_eq_norm] using hh p y hy z hz⟩
end KAD
end
end
section
open Set Module Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq5135 {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : q0 (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n + 1) (q4 KAF.q3 B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef)
    {K' : Set (q0 (n + 1) 4)} (hK' : IsCompact K')
    (hK'closed : K' ⊆ {x | r x ≤ 0}) :
    ∃ α D : ℝ, 0 < α ∧ α < 1 ∧ 0 < D ∧
      ∀ s : qR e lat r B₀ F₀ F₁, ∀ x ∈ K', ∀ y ∈ K',
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x -
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) y‖ ≤ D * (dist x y) ^ α := by
  obtain ⟨A₀, G, hA₀, hG, hgrad⟩ := qJC e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨M, hM, hhess⟩ := qmY e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨c, C, hc, hC, hell⟩ := qJB e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨m, U₀, L, hm, hU₀, hL, hdata⟩ := qeH e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨L₂, hL₂, hlog₂⟩ := qEY e lat hK
    hr.continuous hrper hbounded hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨R, hR, hRK⟩ := qq4315
    (continuous_id : Continuous (fun x : q0 (n + 1) 4 ↦ x)) hK'
  let U := ball (0 : q0 (n + 1) 4) (R + 1)
  let S := closedBall (0 : q0 (n + 1) 4) (R + 1) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le hr.continuous continuous_const)
  have hKU : K' ⊆ U := by
    intro x hx
    change dist x 0 < R + 1
    rw [dist_zero_right]
    exact lt_of_le_of_lt (show ‖x‖ ≤ R from hRK x hx) (by linarith)
  have hUS : ∀ x ∈ U, r x ≤ 0 → x ∈ S := fun x hx hrx ↦ ⟨ball_subset_closedBall hx, hrx⟩
  obtain ⟨L₁, hL₁, hlog⟩ := qq5091 hS hF₀ hF₁
    (fun x hx ↦ hpos₀ x hx.2) (fun x hx ↦ hpos₁ x hx.2)
  let W := 1 + G + M + C + c + L / m
  have hLm : 0 ≤ L / m := div_nonneg hL.le hm.le
  have hW : 0 < W := by dsimp [W]; linarith
  have hGW : G ≤ W := by dsimp [W]; linarith
  have hMW : M ≤ W := by dsimp [W]; linarith
  have hCW : C ≤ W := by dsimp [W]; linarith
  have hcW : c ≤ W := by dsimp [W]; linarith
  have hLW : L / m ≤ W := by dsimp [W]; linarith
  let ψ := fun s : qR e lat r B₀ F₀ F₁ ↦ fun x ↦ B₀ x + s.u x
  let f := fun s : qR e lat r B₀ F₀ F₁ ↦ q1a F₀ F₁ s.t
  have hψ (s) : ContDiff ℝ 4 (ψ s) := hB₀.add s.smooth
  have hψ₂ (s) : ContDiff ℝ 2 (ψ s) := (hψ s).of_le (by norm_num)
  have hfs (s) : ContDiff ℝ 2 (f s) := q7n hF₀ hF₁ s.t
  have hpc (s) : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 (ψ s) x)).PosDef :=
    qgb (hr.of_le (by norm_num)) hreg (hψ₂ s)
      (hfs s).continuous (fun x hx ↦ q9N (hpos₀ x hx) (hpos₁ x hx) s.parameter)
      s.positive s.equation
  have hsell (s : qR e lat r B₀ F₀ F₁) (x) (hx : r x ≤ 0) :=
    hell s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx
  obtain ⟨α, D, hα, hα1, hD, hholder⟩ := KAD.qq5134
    hr (hB₀.of_le (by norm_num)) (show IsOpen U from isOpen_ball) hK' hKU
    (fun x hx ↦ hK'closed hx) (fun x _ hx ↦ hreg x hx) hc hW hcW hL₁.le hL₂.le ψ f
    hψ (fun s ↦ (hfs s).continuous)
    (fun s x _ hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).2).trans hGW)
    (by
      intro s x _ hx
      rw [KAD.q96 (hψ₂ s)]
      exact (hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx).trans hMW)
    (fun s x _ hx ↦ hpc s x hx)
    (fun s x _ hx ↦ (qq4355 _ hc.le hC.le (hsell s x hx)).trans hCW)
    (by intro s x _ hx w; rw [qeE]; exact (hsell s x hx w).1)
    (fun s x _ _ ↦ (hfs s).differentiable (by norm_num) x)
    (fun s x _ hx ↦ (q9N (hpos₀ x hx) (hpos₁ x hx) s.parameter).ne')
    (by
      intro s x _ hx
      have hd := hdata s.t s.parameter x hx
      have hp := q9N (hpos₀ x hx) (hpos₁ x hx) s.parameter
      change ‖fderiv ℝ (q1a F₀ F₁ s.t) x‖ / |q1a F₀ F₁ s.t x| ≤ W
      rw [abs_of_pos hp]
      exact (div_le_div₀ hL.le hd.2.2 hm hd.1).trans hLW)
    (fun s x _ hx ↦ s.equation x hx)
    (fun s x hx y hy ↦ hlog s.t s.parameter x (hUS x hx.1 hx.2.le) y (hUS y hy.1 hy.2.le))
    (fun s x hx w ↦ hlog₂ s.t s.parameter x hx.2.le w)
    (by intro s x _ hx; change B₀ x + s.u x = B₀ x; rw [s.zero x hx, add_zero])
  refine ⟨α, D, hα, hα1, hD, ?_⟩
  intro s x hx y hy
  have hh := hholder s x hx y hy
  rw [KAD.q9Z (hψ₂ s)] at hh
  simpa only [ψ, dist_eq_norm] using hh
end KAE
end
end
section
open Set Module Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB
theorem qq5136 {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : q0 (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n + 1) (q4 KAF.q3 B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ α D : ℝ, 0 < α ∧ α < 1 ∧ 0 < D ∧
      ∀ s : qR e lat r B₀ F₀ F₁, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x -
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) y‖ ≤ D * (dist x y) ^ α := by
  let S := cthickening 1 (q1S e lat K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (q3Y e lat hK hr.continuous).cthickening.inter_right
      (isClosed_le hr.continuous continuous_const)
  obtain ⟨α, D, hα, hα1, hD, hholder⟩ := qq5135 e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
    hS inter_subset_right
  obtain ⟨M, hM, hhess⟩ := qmY e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  refine ⟨α, D + 2 * M, hα, hα1, by positivity, ?_⟩
  exact qez e lat hrper hbounded
    (fun s : qR e lat r B₀ F₀ F₁ ↦ fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)))
    (fun s ↦ (hBper.add s.periodic).fderiv.fderiv) hα.le hD.le hM.le
    (fun s x hx ↦ hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx)
    hholder
end KAE
end
end
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace KAE
open KAF KAB KAH
theorem qq5137 {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : q0 (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : q0 (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n + 1) (q4 KAF.q3 B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} :
    ∃ α N : ℝ, 0 < α ∧ α < 1 ∧ 0 < N ∧
      ∃ Φ : qR e lat r B₀ F₀ F₁ → KAH.q2 (F := ℝ) hΩK α,
      ∀ s, ‖Φ s‖ ≤ N ∧
        (∀ x : {x | r x ≤ 0}, KAH.q2.value (Φ s) x = B₀ x + s.u x) ∧
        (∀ x : {x | r x ≤ 0}, KAH.q2.qs (Φ s) x =
          fderiv ℝ (fun z ↦ B₀ z + s.u z) x) ∧
        (∀ x : {x | r x ≤ 0}, KAH.q2.qt (Φ s) x =
          fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x) ∧
        q6 e lat (KAH.qc (KAH.q2.value (Φ s))) := by
  obtain ⟨α, H, hα, hα1, hH, hholder⟩ := qq5136 e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨A, B, hA, hB, hgrad⟩ := qJC e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨M, hM, hhess⟩ := qmY e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  let N := 1 + A + B + M + H
  have hN : 0 < N := by dsimp [N]; linarith
  have hAN : A ≤ N := by dsimp [N]; linarith
  have hBN : B ≤ N := by dsimp [N]; linarith
  have hMN : M ≤ N := by dsimp [N]; linarith
  have hHN : H ≤ N := by dsimp [N]; linarith
  obtain ⟨Φ, hΦ⟩ := KAH.qq4356 (isOpen_lt hr.continuous continuous_const)
    hΩK hα.le hN.le (fun s : qR e lat r B₀ F₀ F₁ ↦ fun z ↦ B₀ z + s.u z)
    (fun s ↦ (hB₀.add s.smooth).of_le (by norm_num))
    (fun s x hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).1).trans hAN)
    (fun s x hx ↦ ((hgrad s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).2).trans hBN)
    (fun s x hx ↦ (hhess s.t s.parameter s.u s.smooth s.periodic s.zero s.positive
      s.equation x hx).trans hMN)
    (fun s x hx y hy ↦ (hholder s x hx y hy).trans
      (mul_le_mul_of_nonneg_right hHN (Real.rpow_nonneg dist_nonneg _)))
  refine ⟨α, N, hα, hα1, hN, Φ, ?_⟩
  intro s
  obtain ⟨hn, hv, hD, hD₂⟩ := hΦ s
  refine ⟨hn, hv, hD, hD₂, ?_⟩
  exact KAH.qmV (hrper.comp (fun t ↦ t ≤ 0)) (Φ s)
    (fun z ↦ B₀ z + s.u z) (hBper.add s.periodic) hv
end KAE
end
end
section
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace KAC
open KAE KAF KAH KAB
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6490 : NormedAddCommGroup ((KAE.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6491 : NormedSpace ℝ ((KAE.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6492 : NormedAddCommGroup ((KAE.q0 n 4) →L[ℝ] (KAE.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6493 : NormedSpace ℝ ((KAE.q0 n 4) →L[ℝ] (KAE.q0 n 4) →L[ℝ] ℝ) := inferInstance
structure qY (e : (KAE.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : (KAE.q0 n 4) → ℝ) (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) where
  exponent : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_one : exponent < 1
  normBound : ℝ
  normBound_pos : 0 < normBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  densityBound : ℝ
  densityBound_nonneg : 0 ≤ densityBound
  jets : KAE.qR e lat r B₀ F₀ F₁ → KAH.q2 (F := ℝ) hΩK exponent
  jet_norm : ∀ s, ‖jets s‖ ≤ normBound
  jet_value : ∀ s (x : {x | r x ≤ 0}), KAH.q2.value (jets s) x = B₀ x+s.u x
  jet_first : ∀ s (x : {x | r x ≤ 0}), KAH.q2.qs (jets s) x =
    fderiv ℝ (fun y => B₀ y+s.u y) x
  jet_second : ∀ s (x : {x | r x ≤ 0}), KAH.q2.qt (jets s) x =
    fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x
  coefficient_bounds : ∀ (s : KAE.qR e lat r B₀ F₀ F₁) (x : (KAE.q0 n 4)), r x < 0 → ∀ v : (KAE.q0 n 4),
    lower*‖v‖^2 ≤ inner ℝ v
      (KAE.q1c (KAE.q4 KAF.q3 (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (KAE.q1c (KAE.q4 KAF.q3 (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
  density_norm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 →
    ‖fderiv ℝ (KAE.q1a F₀ F₁ t) x‖ ≤ densityBound
  density_holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖fderiv ℝ (KAE.q1a F₀ F₁ t) x-fderiv ℝ (KAE.q1a F₀ F₁ t) y‖ ≤
      densityBound*dist x y^exponent
theorem qq5138
    (e : KAE.q0 (n+1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : KAE.q0 (n+1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : KAE.q6 e lat r) (hBper : KAE.q6 e lat B₀)
    (hp₀ : KAE.q6 e lat F₀) (hp₁ : KAE.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (KAE.q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n+1) (KAE.q4 KAF.q3 B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (KAB.q8 (KAE.q4 KAF.q3 r x-r₀ •
        (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Quaternion ℝ)))).PosSemidef)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} :
    Nonempty (qY e lat r B₀ F₀ F₁ hΩK) := by
  obtain ⟨α,R,hα,hα1,hR,Φ,hΦ⟩ := KAE.qq5137 (hΩK := hΩK)
    e lat hK hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨c,C,hc,hC,hlog⟩ := KAE.qJB e lat hK
    hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨a,A,L,ha,hA,hL,hden⟩ := KAE.qeH e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨B,hB,hgrad⟩ := qq5088 e lat hK
    hr.continuous hrper hbounded F₀ F₁ hF₀ hF₁ hp₀ hp₁ hα.le hα1.le
  refine ⟨{
    exponent := α, exponent_pos := hα, exponent_lt_one := hα1
    normBound := R, normBound_pos := hR
    lower := a*c, lower_pos := mul_pos ha hc
    upper := A*C, upper_nonneg := (mul_pos hA hC).le
    densityBound := B, densityBound_nonneg := hB.le
    jets := Φ
    jet_norm := fun s => (hΦ s).1
    jet_value := fun s => (hΦ s).2.1
    jet_first := fun s => (hΦ s).2.2.1
    jet_second := fun s => (hΦ s).2.2.2.1
    coefficient_bounds := ?_
    density_norm := fun t ht => (hgrad t ht).1
    density_holder := fun t ht => (hgrad t ht).2 }⟩
  intro s x hx v
  apply KAE.qq4803 _ (s.positive x hx) ha.le hc.le hC.le
  · rw [s.equation x hx]
    exact ⟨(hden s.t s.parameter x hx.le).1,(hden s.t s.parameter x hx.le).2.1⟩
  · exact hlog s.t s.parameter s.u s.smooth s.periodic s.zero s.positive s.equation x hx.le
end KAC
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAE
open KAF KAB
theorem qoC {n : ℕ}
    {B₀ r : q0 n 4 → ℝ} (hB₀ : ContDiff ℝ ∞ B₀) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (q7o B₀ r) := by
  exact (KAB.qhg n ∞).comp
    (KAA.qqM KAF.q3 (hB₀.add hr))
end KAE
end
end
section
noncomputable section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise RealInnerProductSpace
namespace KAE
open KAF KAB
theorem qq5428 {n : ℕ} :
    Function.Surjective (fun v : q0 n 4 => KAF.qZ KAF.q3 v) := by
  intro z
  refine ⟨WithLp.toLp 2 (fun i : Fin n × Fin 4 =>
    ![(z i.1).re, (z i.1).imI, (z i.1).imJ, (z i.1).imK] i.2), ?_⟩
  funext i
  dsimp only
  rw [KAF.qkA]
  ext <;> rfl
theorem qq5429 {n : ℕ} (v : q0 n 4) :
    (qC (1 : Matrix (Fin n) (Fin n) Q) (KAF.qZ KAF.q3 v)).re =
      ‖v‖ ^ 2 := by
  rw [KAB.qfa, Matrix.one_mulVec]
  change (q1o (KAF.qZ KAF.q3 v) (KAF.qZ KAF.q3 v)).re = _
  rw [qs9, real_inner_self_eq_norm_sq]
theorem qq5430
    {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (A : X → Matrix (Fin n) (Fin n) Q) (hA : Continuous A)
    (hpos : ∀ x ∈ K, (KAB.q8 (A x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      (KAB.q8 (A x - c • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef := by
  obtain ⟨c,hc,hlower⟩ := qTq hn hK hne A hA hpos
  refine ⟨c,hc,fun x hx => ?_⟩
  have hH : (A x - c • (1 : Matrix (Fin n) (Fin n) Q)).IsHermitian :=
    (KAB.q51 (hpos x hx).isHermitian).sub
      (by
        change (c • (1 : Matrix (Fin n) (Fin n) Q))ᴴ = c • 1
        rw [KAB.qcm, Matrix.conjTranspose_one])
  apply (KAB.q6j hH).mpr
  intro z
  obtain ⟨v,rfl⟩ := qq5428 z
  have h := hlower x hx v
  rw [qEO, qkZ]
  change 0 ≤ (qC (A x) (KAF.qZ KAF.q3 v)).re -
    c * (qC (1 : Matrix (Fin n) (Fin n) Q) (KAF.qZ KAF.q3 v)).re
  rw [qq5429]
  exact sub_nonneg.mpr h
theorem qq5431
    {n : ℕ} (hn : 1 ≤ n) {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hpos : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 r x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      (KAB.q8 (q4 KAF.q3 r x -
        c • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef := by
  have hcell : (q1S e lat K r).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨q2A e lat x,
      q4F e lat hrp hbounded hx⟩
  obtain ⟨c,hc,hshift⟩ := qq5430 hn
    (q3Y e lat hK hr.continuous) hcell
    (q4 KAF.q3 r) (q7e KAF.q3 hr)
    (fun x hx => hpos x hx.2)
  refine ⟨c,hc,fun x hx => ?_⟩
  have hy := q4F e lat hrp hbounded hx
  have h := hshift (q2A e lat x) hy
  rwa [(hrp.q4 KAF.q3).representative x] at h
end KAE
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace KAE
open KAF KAC KAB
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5432
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hFp : q6 e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (KAB.q8 (q4 KAF.q3 B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → KAB.qa (n+1) (q4 KAF.q3 B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    Nonempty (KAC.qY e lat r B₀ (q7o B₀ r) F hΩK) := by
  have hF₀ := qoC hB₀ hr
  have hp₀ := qth e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < q7o B₀ r x := fun x hx =>
    qmZ (hB₀.of_le (by simp)) (hr.of_le (by simp)) (hbase x hx) (hrpos x hx)
  obtain ⟨r₀,hr₀,hshift⟩ := qq5431 (by omega) e lat hK
    (hr.of_le (by simp)) hrp hbounded hne hrpos
  exact KAC.qq5138 e lat hK
    (hr.of_le (by simp)) (hB₀.of_le (by simp)) (hF₀.of_le (by simp)) (hF.of_le (by simp))
    hrp hBp hp₀ hFp hbounded hne hreg hr₀ hpos₀ hpos hbase hdet hshift
end KAE
end
end

open KAE KAH KAB KAF KAC KAD OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
open Filter Set
open scoped Topology ContDiff ComplexOrder ENNReal
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro m hm
  obtain _ | n := m
  · omega
  dsimp only
  intro P V ι _ _ _ _ _ _ _ e lat K hK r hr hrp hbounded hreg hrpos hx B₀ F hB₀ hF hBp hFp hbase hdet hpos
  letI : FiniteDimensional ℝ P := lat.finiteDimensional_of_finite
  letI : Nonempty {x | r x ≤ 0} := hx
  have hne := Set.nonempty_coe_sort.mp hx
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x h => (show r x < 0 from h).le
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at hrpos hbase hdet
  obtain ⟨d⟩ := qq5432 (hΩK := hΩD) e lat hK hr hB₀ hF
    hrp hBp hFp hbounded hne hreg hrpos hbase hdet hpos
  refine ⟨d.exponent, d.exponent_pos, d.exponent_lt_one, ?_⟩
  apply ((priorConstant (n+1) e lat r B₀ F d.exponent).exists.choose_spec ⊤).mpr
  dsimp only
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1]
  refine ⟨d.normBound, ENNReal.ofReal_lt_top, d.normBound_pos, d.lower, d.upper, d.densityBound,
    d.lower_pos, d.upper_nonneg, d.densityBound_nonneg, d.density_norm, d.density_holder, ?_⟩
  rintro t ht u ⟨hu,hup,hz,hpo,he⟩
  let s : qR e lat r B₀ (q7o B₀ r) F := ⟨t,ht,u,hu,hup,hz,hpo,he⟩
  constructor
  · intro x hx v
    have h := d.coefficient_bounds s x hx v
    rw [q1c, qEF] at h
    exact h
  · let U := d.jets s
    refine ⟨U.val.1,U.val.2.1,U.val.2.2.val.1,U.val.2.2.val.2,d.jet_norm s,
      U.val.2.2.property,?_,d.jet_value s,d.jet_first s,d.jet_second s⟩
    intro x hx
    exact ⟨U.property.1 x.val hx,U.property.2 x.val hx⟩
