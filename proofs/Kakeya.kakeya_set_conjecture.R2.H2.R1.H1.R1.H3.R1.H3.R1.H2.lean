import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1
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
noncomputable section
namespace KAB
open _root_.MeasureTheory Measure
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem q3M {u : E → ℝ} (hu : ContDiff ℝ 1 u) (d : E) :
    Continuous (fun x ↦ fderiv ℝ u x d) :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
end KAB
end
end
section
namespace KAC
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
theorem qp0 (c : ℝ) (q : Quaternion ℝ) :
    q86 (c • q) = (c : ℂ) • q86 q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [q86, q2k, q6W, Matrix.mul_apply,
      Fin.sum_univ_two]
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
end KAC
end
section
namespace KAC
open Matrix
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
end KAC
end
section
namespace KAC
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
end KAC
end
section
namespace KAC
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
end KAC
end
section
namespace KAC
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
end KAC
end
section
namespace KAC
open Matrix
open scoped MatrixOrder ComplexOrder
theorem q51 {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : (q8 A).IsHermitian) : A.IsHermitian := by
  apply qwo
  rw [qdQ]
  exact hA
end KAC
end
section
namespace KAI
open scoped Matrix
noncomputable section
abbrev Q := Quaternion ℝ
def qW {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
  fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
def q3 : Fin 4 → Q := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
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
def q1v {m s : Type*} (e : s → Q) (A : Matrix m m Q) :
    Matrix (m × s) (m × s) ℝ :=
  fun a b => (star (e a.2) * A a.1 b.1 * e b.2).re
end
end KAI
end
section
noncomputable section
namespace KAG
open KAI
open scoped Matrix
abbrev q0 (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)
def qd {m s : ℕ} (i : Fin m × Fin s) : q0 m s :=
  EuclideanSpace.single i 1
def qT {m s : ℕ} (f : q0 m s → ℝ) (x : q0 m s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (qd i)) (qd j)
def q4 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : q0 m s → ℝ) (x : q0 m s) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  KAI.qW e (qT f x)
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
  simp only [q4, qMZ hf hg, KAI.qbk, KAI.q9b]
end KAG
end
end
section
noncomputable section
namespace KAG
open KAI
open scoped Matrix MatrixOrder
def qC {m : ℕ} (A : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : Quaternion ℝ :=
  ∑ i, ∑ j, star (z i) * A i j * z j
end KAG
end
end
section
noncomputable section
namespace KAC
open scoped MatrixOrder ComplexOrder
open Matrix KAG KAI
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
      q2k (KAG.qC A z) 0 0 := by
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
      (KAG.qC A z).re := by
  rw [qNa]
  rfl
theorem qwI {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have h := congrArg Complex.im (hA.star_dotProduct_mulVec_comm v v)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith
theorem qad {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (q8 A).PosDef ↔ ∀ z ≠ 0, 0 < (KAG.qC A z).re := by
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
end KAC
end
end
section
noncomputable section
namespace KAC
open Matrix KAG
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
    KAG.qC A z = star z ⬝ᵥ A *ᵥ z := by
  simp only [KAG.qC, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    mul_assoc]
theorem qNb {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (KAG.qC A z).re) : Function.Injective A.mulVec := by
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
    (hpos : ∀ z ≠ 0, 0 < (KAG.qC A z).re) :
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
end KAC
end
end
section
namespace KAC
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
end KAC
end
section
noncomputable section
namespace KAC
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
end KAC
end
end
section
noncomputable section
namespace KAC
open Matrix KAG KAI
open scoped MatrixOrder ComplexOrder
def qfc (L : Quaternion ℝ →ₗ[ℝ] ℝ) : Quaternion ℝ :=
  ⟨L 1, L ⟨0, 1, 0, 0⟩, L ⟨0, 0, 1, 0⟩, L ⟨0, 0, 0, 1⟩⟩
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
def q18 (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (1 / 2 : ℝ) • (q9e n A + (q9e n A)ᴴ)
end KAC
end
end
section
noncomputable section
namespace KAB
open Matrix KAI KAG KAC
open scoped Matrix.Norms.Elementwise
def qNm {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := fun A ↦ KAI.q1v e A p q
  map_add' A B := by simp [KAI.q1v, mul_add, add_mul]
  map_smul' c A := by simp [KAI.q1v]
def qhd {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (qNm e p q).toContinuousLinearMap
end KAB
end
end
section
noncomputable section
namespace KAI
open scoped Matrix
variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
def qNs (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Matrix m m Q where
  toFun := qW e
  map_add' := qbk e
  map_smul' c A := q9b e A c
end KAI
end
end
section
noncomputable section
namespace KAI
open scoped Matrix Matrix.Norms.Elementwise
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
def q2w (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (qNs e).toContinuousLinearMap
end KAI
end
end
section
noncomputable section
namespace KAC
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
theorem qhh (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ qr n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    q6i n (q3W A) (q3W D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold q6i
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact qx6 k (σ (j, 0)) (σ (j, 1))
theorem qNH (L : Quaternion ℝ →ₗ[ℝ] ℝ) :
    qfc L = L 1 • (1 : Quaternion ℝ) +
      L ⟨0, 1, 0, 0⟩ • (show Quaternion ℝ from ⟨0, 1, 0, 0⟩) +
      L ⟨0, 0, 1, 0⟩ • (show Quaternion ℝ from ⟨0, 0, 1, 0⟩) +
      L ⟨0, 0, 0, 1⟩ • (show Quaternion ℝ from ⟨0, 0, 0, 1⟩) := by
  let i : Quaternion ℝ := ⟨0,1,0,0⟩
  let j : Quaternion ℝ := ⟨0,0,1,0⟩
  let k : Quaternion ℝ := ⟨0,0,0,1⟩
  have hq (q : Quaternion ℝ) : q = q.re • (1 : Quaternion ℝ) + q.imI • i + q.imJ • j + q.imK • k := by
    apply Quaternion.ext <;> simp <;> simp [i,j,k]
  exact hq (qfc L)
theorem qx7 (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (q9e n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [q9e, qNH]
  apply qkz.contDiff.comp
  change ContDiff ℝ k (fun A ↦
    qr n A (single j i 1) • (1 : Quaternion ℝ) +
      qr n A (single j i ⟨0, 1, 0, 0⟩) • (show Quaternion ℝ from ⟨0, 1, 0, 0⟩) +
      qr n A (single j i ⟨0, 0, 1, 0⟩) • (show Quaternion ℝ from ⟨0, 0, 1, 0⟩) +
      qr n A (single j i ⟨0, 0, 0, 1⟩) • (show Quaternion ℝ from ⟨0, 0, 0, 1⟩))
  exact (((qhh n k _).smul contDiff_const).add
    ((qhh n k _).smul contDiff_const) |>.add
    ((qhh n k _).smul contDiff_const)).add
    ((qhh n k _).smul contDiff_const)
theorem qcp (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (q18 n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ k (fun A ↦ (1 / 2 : ℝ) •
    (q9e n A i j + star (q9e n A j i)))
  have h₁ := (contDiff_pi.mp (contDiff_pi.mp (qx7 n k) i)) j
  have h₂ := qkz.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (qx7 n k) j)) i)
  exact (contDiff_const : ContDiff ℝ k (fun _ : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    (1 / 2 : ℝ))).smul (h₁.add h₂)
end KAC
end
end
section
noncomputable section
namespace KAB
open Matrix _root_.MeasureTheory KAI KAG KAC
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem q9g {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : KAG.q0 n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (KAG.q4 e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (KAG.qT ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (KAI.q2w e).contDiff.comp hH
end KAB
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAG
open KAI KAC
section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qe (f : E → F) (v : E) (x : E) : F := fderiv ℝ f x v
theorem q4N {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    qe (qe f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold qe
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp
end Directional
end KAG
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end KAG
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qfh (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := qfg g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne
end KAG
end
end
section
open scoped Matrix
noncomputable section
namespace KAG
abbrev Q := Quaternion ℝ
end KAG
end
end
section
noncomputable section
namespace KAB
open Set Matrix _root_.MeasureTheory KAI KAG KAC
open scoped ContDiff Matrix.Norms.Elementwise
theorem qqM {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : KAG.q0 n s → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (KAG.q4 e ψ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hH : ContDiff ℝ ∞ (KAG.qT ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (KAI.q2w e).contDiff.comp hH
end KAB
end
end
section
noncomputable section
namespace KAB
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
end KAB
end
end
section
open Set Module
open scoped Topology
noncomputable section
namespace KAG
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
end KAG
end
end
section
open Set Module
noncomputable section
namespace KAG
open KAI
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
    q6 e b (KAG.q4 slots f) := by
  intro x l
  unfold KAG.q4 KAG.qT
  rw [hf.fderiv.fderiv x l]
end KAG
end
end
section
open InnerProductSpace
noncomputable section
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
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
end KAE
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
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
theorem q1r (f : q1 X F α) (x : X) : ‖q1.value f x‖ ≤ ‖f‖ :=
  ((q1.value f).norm_coe_le_norm x).trans (q1.qiD f)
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
end KAK
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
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
end KAK
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK.q1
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
end KAK.q1
end
end
section
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI
local instance qq5954 {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm
def qiG {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := KAI.qW e
  map_add' := KAI.qbk e
  map_smul' c A := KAI.q9b e A c
def qd3 {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q where
  toLinearMap := qiG e
  cont := (qiG e).continuous_of_finiteDimensional
end KAG
end
end
section
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAG
open KAI KAC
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
end KAG
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
open KAG
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qc {K : Set E} (f : K →ᵇ F) : E → F := KAG.q5y (fun x ↦ f x)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem q1b {K : Set E} (f : K →ᵇ F) {x : E} (hx : x ∈ K) :
    qc f x = f ⟨x, hx⟩ := KAG.qiJ _ hx
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qCr {K : Set E} :
    qc (0 : K →ᵇ F) = 0 := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAG.q5y, hx]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qfW {K : Set E} (f g : K →ᵇ F) :
    qc (f + g) = qc f + qc g := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAG.q5y, hx]
omit [NormedSpace ℝ E] in
theorem qCs {K : Set E} (c : ℝ) (f : K →ᵇ F) :
    qc (c • f) = c • qc f := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAG.q5y, hx]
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
      (qc q.1) atTop Ω := (KAG.qsd hf').mono hΩK
  have hDlim : TendstoLocallyUniformlyOn (fun k ↦ qc (p k).2)
      (qc q.2) atTop Ω :=
    ((KAG.qsd hD').mono hΩK).tendstoLocallyUniformlyOn
  intro x hx
  have hh := hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hDlim
    (fun k y hy ↦ by
      rw [q1b _ (hΩK hy)]
      exact hp k y hy)
    (fun y hy ↦ hflim.tendsto_at hy) hx
  rwa [q1b _ (hΩK hx)] at hh
end KAK
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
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
  toFun p := (p.2.1, KAK.q1.value p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.prodMk (KAK.q1.q4H.continuous.comp continuous_snd.snd)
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
  KAK.q1.value f.val.2.2
theorem qiL (f : q2 (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (qc (q2.value f)) (q2.qs f ⟨x, hΩK hx⟩) x :=
  f.property.1 x hx
theorem qCx (f : q2 (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (qc (q2.qs f))
      (q2.qt f ⟨x, hΩK hx⟩) x := f.property.2 x hx
theorem q1r (f : q2 (F := F) hΩK α) : ‖q2.value f‖ ≤ ‖f‖ := le_max_left _ _
theorem q74 (f : q2 (F := F) hΩK α) :
    ‖q2.qs f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)
end q2
end KAK
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem q3T {K : Set E} (f : K →ᵇ F) :
    ContinuousOn (qc f) K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (fun x : K ↦ qc f x) = fun x ↦ f x := by
    funext x
    exact q1b f x.property
  change Continuous (fun x : K ↦ qc f x)
  rw [heq]
  exact f.continuous
namespace q2
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem qd4 (f : q2 (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (qc (q2.value f))
      (qc (q2.qs f) x) x := by
  rw [q1b _ (hΩK hx)]
  exact q2.qiL f hx
theorem qd5 (f : q2 (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (qc (q2.qs f))
      (qc (F := E →L[ℝ] E →L[ℝ] F) (q2.qt f) x) x := by
  rw [q1b _ (hΩK hx)]
  exact q2.qCx f hx
theorem q7K (hΩ : IsOpen Ω) (f : q2 (F := F) hΩK α)
    {x : E} (hx : x ∈ Ω) :
    fderiv ℝ (qc (q2.value f)) x = q2.qs f ⟨x, hΩK hx⟩ ∧
    fderiv ℝ (fderiv ℝ (qc (q2.value f))) x =
      q2.qt f ⟨x, hΩK hx⟩ := by
  refine ⟨(q2.qiL f hx).fderiv, ?_⟩
  have heq : fderiv ℝ (qc (q2.value f)) =ᶠ[𝓝 x]
      qc (q2.qs f) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (q2.qd4 f hy).fderiv
  exact heq.fderiv_eq.trans (q2.qCx f hx).fderiv
end q2
end KAK
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK.q1
theorem q4S {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : q1 X F α)
    (hv : ∀ x, ‖q1.value f x‖ ≤ C)
    (hh : ∀ x y, ‖q1.value f x - q1.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = q1.ofBounded hα (q1.value f) hh := q1.q2D rfl
  have hb := q1.q5g hα (q1.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)
end KAK.q1
end
end
section
open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq5970 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq5971 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq5972 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5973 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
def q4H : q2 (F := F) hΩK α →L[ℝ] (K →ᵇ F) where
  toFun := q2.value
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val
def qsg : Submodule ℝ (q2 (F := F) hΩK α) where
  carrier := {f | ∀ x : K, x.val ∉ Ω → q2.value f x = 0}
  zero_mem' := by
    change ∀ x : K, x.val ∉ Ω → q2.value (0 : q2 (F := F) hΩK α) x = 0
    intro x hx
    rfl
  add_mem' := by
    intro f g hf hg x hx
    change q2.value f x + q2.value g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c • q2.value f x = 0
    rw [hf x hx, smul_zero]
theorem qCB :
    IsClosed (q2.qsg (F := F) (hΩK := hΩK) (α := α) : Set (q2 (F := F) hΩK α)) := by
  change IsClosed {f : q2 (F := F) hΩK α | ∀ x : K, x.val ∉ Ω → q2.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  exact isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
    (q2.q4H (F := F) (hΩK := hΩK) (α := α)).continuous) continuous_const
abbrev qq4007 (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(q2.qsg (F := F) (hΩK := hΩK) (α := α))
instance [Fact (IsOpen Ω)] [CompleteSpace F] :
    CompleteSpace (q2.qq4007 (F := F) hΩK α) :=
  (q2.qCB (F := F) (hΩK := hΩK) (α := α)).isComplete.completeSpace_coe
end KAK.q2
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK.q1
variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
local instance qq5974 : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance qq5975 : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
def qsh (a : q1 X (F →L[ℝ] G) α) (f : q1 X F α) : X →ᵇ G :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ q1.value a x (q1.value f x))
    ((q1.value a).continuous.clm_apply (q1.value f).continuous) (‖a‖ * ‖f‖)
    (fun x ↦ ((q1.value a x).le_opNorm (q1.value f x)).trans
      (mul_le_mul (q1.q1r a x) (q1.q1r f x)
        (norm_nonneg _) (norm_nonneg _)))
theorem qCC (a : q1 X (F →L[ℝ] G) α) (f : q1 X F α) (x y : X) :
    ‖q1.qsh a f x - q1.qsh a f y‖ ≤ (2 * ‖a‖ * ‖f‖) * (dist x y) ^ α := by
  have heq : q1.value a x (q1.value f x) - q1.value a y (q1.value f y) =
      (q1.value a x - q1.value a y) (q1.value f x) + q1.value a y (q1.value f x - q1.value f y) := by
    simp only [sub_apply, map_sub]
    abel
  change ‖q1.value a x (q1.value f x) - q1.value a y (q1.value f y)‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖(q1.value a x - q1.value a y) (q1.value f x)‖ +
        ‖q1.value a y (q1.value f x - q1.value f y)‖ := norm_add_le _ _
    _ ≤ ‖q1.value a x - q1.value a y‖ * ‖q1.value f x‖ +
        ‖q1.value a y‖ * ‖q1.value f x - q1.value f y‖ :=
      add_le_add ((q1.value a x - q1.value a y).le_opNorm _) ((q1.value a y).le_opNorm _)
    _ ≤ (‖a‖ * (dist x y) ^ α) * ‖f‖ + ‖a‖ * (‖f‖ * (dist x y) ^ α) := by
      apply add_le_add
      · exact mul_le_mul (q1.norm_sub_le a x y) (q1.q1r f x)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      · exact mul_le_mul (q1.q1r a y) (q1.norm_sub_le f x y)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring
def action (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α) (f : q1 X F α) :
    q1 X G α := q1.ofBounded hα (q1.qsh a f) (q1.qCC a f)
@[simp] theorem qCD (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α)
    (f : q1 X F α) (x : X) : q1.value (q1.action hα a f) x = q1.value a x (q1.value f x) := rfl
theorem q4T (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α)
    (f : q1 X F α) : ‖q1.action hα a f‖ ≤ 2 * ‖a‖ * ‖f‖ := by
  apply q1.q4S hα (by positivity)
  · intro x
    change ‖q1.value a x (q1.value f x)‖ ≤ _
    calc
      _ ≤ ‖q1.value a x‖ * ‖q1.value f x‖ := (q1.value a x).le_opNorm _
      _ ≤ ‖a‖ * ‖f‖ := mul_le_mul (q1.q1r a x) (q1.q1r f x)
        (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg f, mul_nonneg (norm_nonneg a) (norm_nonneg f)]
  · exact q1.qCC a f
def qCE (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α) :
    q1 X F α →ₗ[ℝ] q1 X G α where
  toFun := q1.action hα a
  map_add' f g := by
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change q1.value a x (q1.value f x + q1.value g x) = q1.value a x (q1.value f x) + q1.value a x (q1.value g x)
    exact map_add _ _ _
  map_smul' c f := by
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change q1.value a x (c • q1.value f x) = c • q1.value a x (q1.value f x)
    exact map_smul _ _ _
def qCF (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α) :
    q1 X F α →L[ℝ] q1 X G α :=
  (q1.qCE hα a).mkContinuous (2 * ‖a‖) (q1.q4T hα a)
@[simp] theorem qq5976 (hα : 0 ≤ α) (a : q1 X (F →L[ℝ] G) α)
    (f : q1 X F α) (x : X) : q1.value (q1.qCF hα a f) x = q1.value a x (q1.value f x) := rfl
end KAK.q1
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK.q2
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq5977 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq5978 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq5979 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5980 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq5981 :
    NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance
local instance qq5982 :
    NormedSpace ℝ ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) := inferInstance
def q2w : q2 (F := F) hΩK α →L[ℝ] q1 K (E →L[ℝ] E →L[ℝ] F) α where
  toFun f := f.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.snd.comp continuous_subtype_val
theorem qaJ (f : q2 (F := F) hΩK α) :
    ‖q2.q2w f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)
def qq4008 (hα : 0 ≤ α)
    (a : q1 K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α) :
    q2 (F := F) hΩK α →L[ℝ] q1 K G α :=
  (KAK.q1.qCF hα a).comp q2.q2w
@[simp] theorem qq5983 (hα : 0 ≤ α)
    (a : q1 K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α)
    (f : q2 (F := F) hΩK α) (x : K) :
    KAK.q1.value (q2.qq4008 hα a f) x = KAK.q1.value a x (q2.qt f x) := rfl
end KAK.q2
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK.q1
variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
def map (L : F →L[ℝ] G) (f : q1 X F α) : q1 X G α := by
  refine ⟨(L.compLeftContinuousBounded X f.val.1,
    L.compLeftContinuousBounded (q5U X) f.val.2), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • L (f.val.2 q) =
    L (f.val.1 q.val.1) - L (f.val.1 q.val.2)
  rw [← map_smul, f.property q, map_sub]
@[simp] theorem qCG (L : F →L[ℝ] G) (f : q1 X F α) (x : X) :
    q1.value (q1.map L f) x = L (q1.value f x) := rfl
theorem norm_map_le (L : F →L[ℝ] G) (f : q1 X F α) : ‖q1.map L f‖ ≤ ‖L‖ * ‖f‖ := by
  change max ‖L.compLeftContinuousBounded X f.val.1‖
    ‖L.compLeftContinuousBounded (q5U X) f.val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro x
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (q1.q1r f x) (norm_nonneg L))
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro q
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)) (norm_nonneg L))
def qq4009 (L : F →L[ℝ] G) : q1 X F α →ₗ[ℝ] q1 X G α where
  toFun := q1.map L
  map_add' f g := by
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    exact map_add L _ _
  map_smul' c f := by
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    exact map_smul L _ _
def mapCLM (L : F →L[ℝ] G) : q1 X F α →L[ℝ] q1 X G α :=
  (q1.qq4009 L).mkContinuous ‖L‖ (q1.norm_map_le L)
@[simp] theorem qq5984 (L : F →L[ℝ] G) (f : q1 X F α) (x : X) :
    q1.value (q1.mapCLM L f) x = L (q1.value f x) := rfl
end KAK.q1
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI KAK
def qq4010 {m s : ℕ} :
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) →ₗ[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toFun D := fun i j ↦ D (qd i) (qd j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def qq4011 {m s : ℕ} :
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ where
  toLinearMap := qq4010
  cont := by
    change Continuous (fun D : q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ ↦
      fun i j ↦ D (qd i) (qd j))
    fun_prop
def q1P {m s : ℕ} (e : Fin s → Q) :
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin m) (Fin m) Q :=
  (qd3 e).comp qq4011
end KAG
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
open KAG
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
omit [NormedSpace ℝ E] in
theorem qDE (x : E) :
    Continuous (fun f : K →ᵇ ℝ ↦ qc f x) := by
  by_cases hx : x ∈ K
  · simp only [q1b _ hx]
    exact (BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : K)).continuous
  · have heq : (fun f : K →ᵇ ℝ ↦ qc f x) = fun _ ↦ 0 := by
      funext f
      simp [qc, KAG.q5y, hx]
    rw [heq]
    exact continuous_const
def qsM (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (K →ᵇ ℝ) where
  carrier := {f | KAG.q6 e b (qc f)}
  zero_mem' := by
    change KAG.q6 e b (qc (0 : K →ᵇ ℝ))
    rw [qCr]
    intro x l
    rfl
  add_mem' := by
    intro f g hf hg
    change KAG.q6 e b (qc (f + g))
    rw [qfW]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change KAG.q6 e b (qc (c • f))
    rw [qCs]
    exact hf.smul c
omit [Fintype ι] in
theorem qsN (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (qsM (K := K) e b : Set (K →ᵇ ℝ)) := by
  change IsClosed {f : K →ᵇ ℝ | ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    qc f (e.symm ((e x).1 + (l : P), (e x).2)) = qc f x}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro l
  exact isClosed_eq (qDE _) (qDE x)
def q7N (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (q1 K ℝ α) :=
  (qsM e b).comap KAK.q1.q4H.toLinearMap
omit [Fintype ι] in
theorem qq4175 (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (q7N (K := K) (α := α) e b : Set (q1 K ℝ α)) :=
  (qsN e b).preimage KAK.q1.q4H.continuous
abbrev q2L (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(q7N (K := K) (α := α) e b)
instance (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (q2L (K := K) (α := α) e b) :=
  (qq4175 (K := K) (α := α) e b).isComplete.completeSpace_coe
namespace q2
def q2a (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule ℝ (q2 (F := ℝ) hΩK α) :=
  q2.qsg ⊓ (qsM e b).comap q2.q4H.toLinearMap
omit [Fintype ι] in
theorem qDF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (q2.q2a (hΩK := hΩK) (α := α) e b : Set (q2 (F := ℝ) hΩK α)) :=
  q2.qCB.inter ((qsN e b).preimage q2.q4H.continuous)
abbrev qn (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Type _ :=
  ↥(q2.q2a (hΩK := hΩK) (α := α) e b)
instance [Fact (IsOpen Ω)] (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (q2.qn (hΩK := hΩK) (α := α) e b) :=
  (q2.qDF (hΩK := hΩK) (α := α) e b).isComplete.completeSpace_coe
end q2
end KAK
end
end
section
open Set Metric
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK.q1
variable {X F G : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
theorem qdg {f : F → G} (hf : ContDiff ℝ 1 f)
    (hα : 0 ≤ α) {R : ℝ} (_ : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : q1 X F α, ‖a‖ ≤ R →
      ∃ b : q1 X G α,
        (∀ x, q1.value b x = f (q1.value a x)) ∧ ‖b‖ ≤ C * (1 + ‖a‖) := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let C : ℝ := max M 0 + L
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) L.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro a ha
  have haR (x : X) : q1.value a x ∈ closedBall (0 : F) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (q1.q1r a x).trans ha
  let v : X →ᵇ G := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f (q1.value a x)) (hf.continuous.comp (q1.value a).continuous) (max M 0)
    (fun x ↦ (hM _ (haR x)).trans (le_max_left _ _))
  have hv (x y : X) : ‖v x - v y‖ ≤ ((L : ℝ) * ‖a‖) * (dist x y) ^ α := by
    calc
      ‖v x - v y‖ = dist (f (q1.value a x)) (f (q1.value a y)) := (dist_eq_norm _ _).symm
      _ ≤ L * dist (q1.value a x) (q1.value a y) := hL.dist_le_mul _ (haR x) _ (haR y)
      _ ≤ L * (‖a‖ * (dist x y) ^ α) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (q1.norm_sub_le a x y) L.coe_nonneg
      _ = _ := by ring
  let b : q1 X G α := q1.ofBounded hα v hv
  refine ⟨b, fun _ ↦ rfl, ?_⟩
  apply q1.q4S hα (mul_nonneg hC (by positivity))
  · intro x
    have hx : ‖q1.value b x‖ ≤ max M 0 := (hM _ (haR x)).trans (le_max_left _ _)
    have hMC : max M 0 ≤ C := le_add_of_nonneg_right L.coe_nonneg
    exact hx.trans (hMC.trans (le_mul_of_one_le_right hC (by linarith [norm_nonneg a])))
  · intro x y
    have hLC : (L : ℝ) ≤ C := le_add_of_nonneg_left (le_max_right _ _)
    have hnorm : (L : ℝ) * ‖a‖ ≤ C * (1 + ‖a‖) :=
      (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC)
    exact (hv x y).trans (mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg dist_nonneg _))
end KAK.q1
end
end
section
open Set Module Metric
noncomputable section
namespace KAG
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
end KAG
end
end
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace KAJ
open KAG
variable {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
theorem qsW
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hrp : KAG.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (hu : ∀ j, KAG.q6 e b (u j))
    {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ S : Set E, IsCompact S → ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ S → ‖u j x‖ ≤ C) ∧
      (∀ j x, x ∈ S → ∀ y, y ∈ S → ‖u j x-u j y‖ ≤ C*dist x y^α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, r x ≤ 0 → ‖u j x‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖u j x-u j y‖ ≤ C*dist x y^α) := by
  let S := KAG.q1S e b K r
  have hS : IsCompact S := KAG.q3Y e b hK hr
  obtain ⟨C,hC,hCB,hCH⟩ := hb (cthickening 1 S) hS.cthickening
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  have hB j x (hx : r x ≤ 0) : ‖u j x‖ ≤ C := by
    rw [← (hu j).representative x]
    exact hCB j _ (hsub (KAG.q4F e b hrp hbounded hx))
  have hH := KAG.qez e b hrp hbounded u hu hα hC.le hC.le hB
    (fun j x hx y hy ↦ hCH j x hx.1 y hy.1)
  refine ⟨C+2*C,by positivity,?_,hH⟩
  intro j x hx
  exact (hB j x hx).trans (by linarith)
end KAJ
end
end
section
open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace KAG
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
  obtain ⟨C,hC,hCB,hCH⟩ := KAJ.qsW
    e b hK hr hrp hbounded (fun _ : ℕ ↦ f) (fun _ ↦ hfp) hα (by
      intro S hS
      obtain ⟨M,hM,hMB,hMH⟩ := qdh f hf hS hα hα1
      exact ⟨M,hM,fun _ ↦ hMB,fun _ ↦ hMH⟩)
  exact ⟨C,hC,hCB 0,hCH 0⟩
end KAG
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAG
open KAK
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem q7l
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : q6 e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : KAK.q1 {x | r x ≤ 0} F α,
      ∀ x : {x | r x ≤ 0}, KAK.q1.value T x = f x := by
  obtain ⟨C, _, hn, hh⟩ := qmI e b hK hr hrp hbounded f hf hfp hα hα1
  let f₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) C (fun x => hn x x.property)
  have hholder : ∀ x y, ‖f₀ x-f₀ y‖ ≤ C*dist x y^α :=
    fun x y => hh x x.property y y.property
  exact ⟨KAK.q1.ofBounded hα f₀ hholder, fun _ => rfl⟩
local instance qq5991 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq5992 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq5993 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq5994 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq5995 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq5996 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end KAG
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
open KAG
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] [NormedSpace ℝ F] in
theorem qmM
    (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    (hΩper : KAG.q6 e b (fun x ↦ x ∈ Ω))
    (hKper : KAG.q6 e b (fun x ↦ x ∈ K))
    {f : E → F} (hf : KAG.q6 e b f) (g : K →ᵇ F)
    (heq : EqOn (qc g) f Ω) :
    KAG.q6 e b (qc g) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have hKmap : MapsTo (fun y : E ↦ t + y) K K := by
    intro y hy
    have h := hKper y l
    rw [KAG.q3j] at h
    exact h.mpr hy
  have hΩmap : MapsTo (fun y : E ↦ t + y) Ω Ω := by
    intro y hy
    have h := hΩper y l
    rw [KAG.q3j] at h
    exact h.mpr hy
  have hi : EqOn (fun y : E ↦ qc g (t + y))
      (qc g) Ω := by
    intro y hy
    calc
      qc g (t + y) = f (t + y) := heq (hΩmap hy)
      _ = f y := by simpa only [KAG.q3j] using hf y l
      _ = qc g y := (heq hy).symm
  have hc : ContinuousOn (fun y : E ↦ qc g (t + y)) K :=
    (q3T g).comp
      (continuous_const.add continuous_id).continuousOn hKmap
  have hk := hi.of_subset_closure hc (q3T g) hΩK hKΩ
  rw [KAG.q3j]
  by_cases hx : x ∈ K
  · exact hk hx
  · have htx : t + x ∉ K := by
      have h := hKper x l
      rw [KAG.q3j] at h
      exact fun ht ↦ hx (h.mp ht)
    change qc g (t + x) = qc g x
    simp [qc, KAG.q5y, hx, htx]
namespace q2
local instance qq6005 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6006 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6007 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq6008 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
end q2
end KAK
end
end
section
open InnerProductSpace
noncomputable section
namespace KAE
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
end KAE
end
end
section
open InnerProductSpace
open scoped Matrix
noncomputable section
namespace KAG
open KAI KAC KAE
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
end KAG
end
end
section
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK
open KAG
theorem qmV {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hK : KAG.q6 e b (fun x ↦ x ∈ K))
    (u : q2 (F := F) hΩK α) (f : E → F)
    (hf : KAG.q6 e b f) (hu : ∀ x : K, KAK.q2.value u x = f x) :
    KAG.q6 e b (qc (KAK.q2.value u)) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ K ↔ x ∈ K := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · change qc _ y = qc _ x
    rw [q1b _ (hy.mpr hx), q1b _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ K := fun h ↦ hx (hy.mp h)
    change qc _ y = qc _ x
    simp only [qc, KAG.q5y, dif_neg hx, dif_neg hy']
end KAK
end
end
section
open Set Module
noncomputable section
namespace KAG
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
omit [Fintype ι] in
theorem qtg (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {F₀ F₁ : E → ℝ} (h₀ : q6 e lat F₀) (h₁ : q6 e lat F₁)
    (t : ℝ) : q6 e lat (q1a F₀ F₁ t) := by
  unfold q1a
  exact (h₀.smul (1 - t)).add (h₁.smul t)
end KAG
end
end
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI KAC
def q7o {n : ℕ} (B₀ r : q0 n 4 → ℝ) (x : q0 n 4) : ℝ :=
  KAC.qa n (q4 KAI.q3 (fun y ↦ B₀ y + r y) x)
theorem qmZ {n : ℕ} {B₀ r : q0 n 4 → ℝ}
    (hB : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) {x : q0 n 4}
    (hbase : (KAC.q8 (q4 KAI.q3 B₀ x)).PosSemidef)
    (hconvex : (KAC.q8 (q4 KAI.q3 r x)).PosDef) :
    0 < q7o B₀ r x := by
  apply KAC.q58
  have hadd := q5J KAI.q3 hB hr (1 : ℝ) x
  simp only [one_smul] at hadd
  rw [hadd, KAC.q5Y]
  exact Matrix.PosDef.posSemidef_add hbase hconvex
theorem qth {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {n : ℕ}
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {B₀ r : q0 n 4 → ℝ}
    (hB : q6 e lat B₀) (hr : q6 e lat r) :
    q6 e lat (q7o B₀ r) :=
  ((hB.add hr).q4 KAI.q3).comp (KAC.qa n)
end KAG
end
end
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace KAG
open KAI KAC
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
    (KAC.q8 (q4 KAI.q3 (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    KAC.qa n (q4 KAI.q3 (fun y ↦ B₀ y + u y) x) = q1a F₀ F₁ t x
end KAG
end
end
section
noncomputable section
namespace KAE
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
end KAE
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem qFb
    (P : E → E) (hP : ContDiff ℝ ∞ P) (x : E) (hPx : P x = 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) x) :
    ∃ (G : E → E) (R : ℝ) (V : Set E),
      ContDiff ℝ ∞ G ∧ 0 < R ∧ IsOpen V ∧ Bornology.IsBounded V ∧ x ∈ V ∧ G 0 = x ∧
      MapsTo G (ball 0 R) V ∧ MapsTo P V (ball 0 R) ∧
      (∀ y ∈ ball 0 R, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) := by
  have hd' : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := hd
  let e := hP.contDiffAt.toOpenPartialHomeomorph P hd' (by simp)
  have hex : x ∈ e.source := hP.contDiffAt.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have he0 : (0 : E) ∈ e.target := by
    simpa only [hPx] using hP.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  have ecoe : (e : E → E) = P := rfl
  have heinv : e.symm 0 = x := by
    rw [← hPx]
    exact e.left_inv hex
  have hDP : Continuous (fderiv ℝ P) :=
    (hP.of_le (by simp) : ContDiff ℝ 1 P).continuous_fderiv one_ne_zero
  have hdeq : fderiv ℝ P x = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := hd.fderiv
  have hgoodx : {z : E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P z} ∈ 𝓝 x := by
    change (fderiv ℝ P) ⁻¹' {T : E →L[ℝ] E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T} ∈ 𝓝 x
    apply hDP.continuousAt.preimage_mem_nhds
    rw [hdeq]
    exact (ContinuousLinearEquiv.refl ℝ E).nhds
  have hcont : ContinuousAt e.symm (0 : E) := e.symm.continuousAt he0
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.target ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P (e.symm y) := by
    have hh := hcont.preimage_mem_nhds (by simpa [heinv] using hgoodx)
    exact Filter.Eventually.and (e.open_target.mem_nhds he0) hh
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hF : ContDiffOn ℝ ∞ e.symm (ball 0 ε) := by
    intro y hy
    obtain ⟨hyt, L, hL⟩ := heps hy
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hyt
    · change HasFDerivAt P (L : E →L[ℝ] E) (e.symm y)
      rw [hL]
      exact (hP.differentiable (by simp) _).hasFDerivAt
    · change ContDiffAt ℝ ∞ P (e.symm y)
      exact hP.contDiffAt
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ := KAB.qax
    (isCompact_closedBall (0 : E) (ε / 2)) (isOpen_ball : IsOpen (ball (0 : E) ε))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  let G : E → E := fun y => χ y • e.symm y
  have hG : ContDiff ℝ ∞ G := KAB.qea isOpen_ball hχ hχzero hF
  have hGeq (y) (hy : y ∈ closedBall (0 : E) (ε / 2)) : G y = e.symm y := by
    change χ y • e.symm y = e.symm y
    rw [(hχone y hy).eq_of_nhds, one_smul]
  let V : Set E := e.source ∩ P ⁻¹' ball 0 (ε / 2)
  have hV : IsOpen V := e.open_source.inter (isOpen_ball.preimage hP.continuous)
  have hVimage : V ⊆ G '' closedBall 0 (ε / 2) := by
    intro z hz
    refine ⟨P z, ball_subset_closedBall hz.2, ?_⟩
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
  refine ⟨G, ε / 2, V, hG, by positivity, hV,
    ((isCompact_closedBall (0 : E) (ε / 2)).image hG.continuous).isBounded.subset hVimage,
    ⟨hex, by change P x ∈ ball 0 (ε / 2); rw [hPx]; exact mem_ball_self (by positivity)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGeq _ (mem_closedBall_self (by positivity)), heinv]
  · intro y hy
    have hyε : y ∈ ball (0 : E) ε := ball_subset_ball (by linarith) hy
    have hyt := (heps hyε).1
    rw [hGeq _ (ball_subset_closedBall hy)]
    refine ⟨e.map_target hyt, ?_⟩
    change P (e.symm y) ∈ ball 0 (ε / 2)
    rw [← ecoe, e.right_inv hyt]
    exact hy
  · exact fun z hz => hz.2
  · intro y hy
    rw [hGeq _ (ball_subset_closedBall hy)]
    exact e.right_inv (heps (ball_subset_ball (by linarith) hy)).1
  · intro z hz
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
end KAE
end
end
section
noncomputable section
namespace KAE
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
end KAE
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace KAE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem qq4434 {r : E → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*inner ℝ v z := by
  let g := fderiv ℝ r x
  obtain ⟨v,c₀,hv,hc₀,hnormal⟩ := qFd g hg
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp (KAG.qfh g hg) 1
  let P₀ := q8k r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := qn5 hr x g w
  have hP₀x : P₀ x = 0 := qtl r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ E) x :=
    qtn (hr.differentiable (by simp) x).hasFDerivAt w
  obtain ⟨G₀,R,W,hG₀,hR,hW,hWb,hxW,hG₀0,hG₀W,hP₀W,hPG,hGP⟩ :=
    qFb P₀ hP₀ x hP₀x hdP₀
  have hGU : ∀ᶠ y in 𝓝 (0:E), G₀ y ∈ U :=
    hG₀.continuous.continuousAt.tendsto.eventually (hU.mem_nhds (by simpa only [hG₀0] using hxU))
  have hgood : ∀ᶠ y in 𝓝 (0:E), y ∈ ball 0 R ∧ G₀ y ∈ U :=
    Filter.Eventually.and (ball_mem_nhds (0:E) hR) hGU
  obtain ⟨ε,hε,hεgood⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε/8
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let G : E → E := fun z => G₀ (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • P₀ y
  have hscaled z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) ε := by
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    dsimp only [ρ]
    nlinarith
  have hin z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) R := (hεgood (hscaled z hz)).1
  refine ⟨v,ρ*c₀,G,P,hv,mul_pos hρ hc₀,
    hG₀.comp (contDiff_const.smul contDiff_id),contDiff_const.smul hP₀,?_,?_⟩
  · simpa only [G,smul_zero] using hG₀0
  · intro z hz
    have hz2 : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨(hεgood (hscaled z (by linarith))).2,?_,?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:E) 4 by
        simpa only [mem_ball,dist_zero_right] using (show ‖z‖ < 4 by linarith))] with y hy
      have hyn : ‖y‖ ≤ 4 := (show ‖y‖ < 4 by simpa only [mem_ball,dist_zero_right] using hy).le
      change ρ⁻¹ • P₀ (G₀ (ρ • y)) = y
      rw [hPG _ (hin y hyn),smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    · have he := qtm r x g w hw (G₀ (ρ • z))
      change g (P₀ (G₀ (ρ • z))) = r (G z)-r x at he
      rw [hPG _ (hin z (by linarith)),map_smul,hnormal] at he
      change ρ * (-c₀ * inner ℝ v z) = _ at he
      rw [← he]
      ring
end KAE
end
end
section
noncomputable section
namespace KAE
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
end KAE
end
end
section
noncomputable section
namespace KAE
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
end KAE
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace KAE
theorem qFl {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 4 f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 f x‖ ≤ C := by
  obtain ⟨A,hA,hAjet⟩ := qjn (hf.of_le (by norm_num)) hK
  have hc : Continuous (iteratedFDeriv ℝ 4 f) := continuous_iff_continuousAt.mpr
    (fun x => hf.contDiffAt.continuousAt_iteratedFDeriv (by norm_num))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hAjet x hx
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
    (hB x hx).trans (le_max_right _ _)⟩
theorem qn9 {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 4 G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 P (G z)‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v,c,G₀,P₀,hv,hc,hG₀,hP₀,hGzero,hchart⟩ :=
    qq4434 hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1:ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e-v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ ∞ G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ ∞ P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁,hC₁,hB₁⟩ := qFl (hG.of_le (by simp))
    (isCompact_closedBall (0:E) 2)
  obtain ⟨C₂,hC₂,hB₂⟩ := qFl (hP.of_le (by simp))
    ((isCompact_closedBall (0:E) 2).image hG.continuous)
  refine ⟨c,max C₁ C₂,G,P,hc,hC₁.trans (le_max_left _ _),hG,hP,?_,?_⟩
  · simpa only [G,map_zero] using hGzero
  · intro z hz
    have hzQ : Q z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall,dist_zero_right,Q.norm_map] using hz
    have hch := hchart (Q z) hzQ
    have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
      have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
      filter_upwards [hh] with y hy
      change Q.symm (P₀ (G₀ (Q y))) = y
      change P₀ (G₀ (Q y)) = Q y at hy
      rw [hy,Q.symm_apply_apply]
    have hnormal : inner ℝ v (Q z) = z k := by
      rw [← hQ,Q.inner_map_map]
      change inner ℝ (EuclideanSpace.single k (1:ℝ)) z = z k
      simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hB₁ z hz
    obtain ⟨hP₁,hP₂,hP₃,hP₄⟩ := hB₂ (G z) ⟨z,hz,rfl⟩
    exact ⟨hch.1,hinv,hch.2.2.trans (congrArg (fun t : ℝ => -c*t) hnormal),
      h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
      hP₁.trans (le_max_right _ _),h₄.trans (le_max_left _ _),hP₂.trans (le_max_right _ _),
      hP₃.trans (le_max_right _ _),hP₄.trans (le_max_right _ _)⟩
end KAE
end
end
section
noncomputable section
namespace KAE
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
end KAE
end
end
section
noncomputable section
namespace KAE
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem qbT {P G : E → E} {a : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set E,
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧ MapsTo P V (Metric.ball 0 δ) := by
  have hPa : P a = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
    simpa only [hG0] using
      qtr (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ x in 𝓝 a, ‖P x‖ < δ := by
    have hc : ContinuousAt (fun x => ‖P x‖) a := hP.continuous.continuousAt.norm
    exact hc.tendsto.eventually
      (eventually_lt_nhds (by simpa only [hPa, norm_zero] using hδ))
  have hgood : ∀ᶠ x in 𝓝 a, G (P x) = x ∧ ‖P x‖ < δ := by
    filter_upwards [hleft, hsmall] with x hx hs
    exact ⟨hx, hs⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨hPa, ε / 2, by positivity, Metric.ball a ε,
    Metric.isOpen_ball, Metric.mem_ball_self hε,
    Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro x hx
    exact (heps hx).1
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using (heps hx).2
end KAE
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAG
open KAI
def q9O {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
@[simp] theorem qq6035 {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (x : EuclideanSpace ℝ I) :
    q9O e.symm (q9O e x) = x := by
  have he : q9O e.symm = (q9O e).symm := by
    exact (LinearIsometryEquiv.piLpCongrLeft_symm e).symm
  rw [he, LinearIsometryEquiv.symm_apply_apply]
@[simp] theorem qq4457 {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (i : I) (c : ℝ) :
    q9O e (EuclideanSpace.single i c) = EuclideanSpace.single (e i) c :=
  EuclideanSpace.piLpCongrLeft_single e i c
def q3f {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
def q4V (n : ℕ) :
    q0 n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  q9O finProdFinEquiv
end KAG
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace KAD
open KAK
def qFr (m : ℕ) (α R : ℝ) :
    Submodule ℝ (KAK.q1 (EuclideanSpace ℝ (Fin m)) ℝ α) where
  carrier := {f | ∀ x, x ∉ closedBall 0 R → KAK.q1.value f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]
abbrev q5i (m : ℕ) (α R : ℝ) := ↥(qFr m α R)
instance qq6045 (m : ℕ) (α R : ℝ) :
    NormedAddCommGroup (q5i m α R) := inferInstance
instance qq6046 (m : ℕ) (α R : ℝ) :
    NormedSpace ℝ (q5i m α R) := inferInstance
theorem qq4461 (m : ℕ) (α R : ℝ) :
    IsClosed (qFr m α R : Set (KAK.q1 (EuclideanSpace ℝ (Fin m)) ℝ α)) := by
  change IsClosed {f : KAK.q1 (EuclideanSpace ℝ (Fin m)) ℝ α |
    ∀ x, x ∉ closedBall 0 R → KAK.q1.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _hx
  exact isClosed_eq ((KAK.qeu x).continuous.comp KAK.q1.q4H.continuous) continuous_const
instance (m : ℕ) (α R : ℝ) : CompleteSpace (q5i m α R) :=
  (qq4461 m α R).isComplete.completeSpace_coe
namespace q5i
variable {m : ℕ} {α R : ℝ}
def value (f : q5i m α R) : EuclideanSpace ℝ (Fin m) → ℝ :=
  KAK.q1.value f.val
theorem continuous (f : q5i m α R) : Continuous (q5i.value f) :=
  (KAK.q1.value f.val).continuous
@[simp] theorem qfV (f g : q5i m α R) : q5i.value (f + g) = q5i.value f + q5i.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : q5i m α R) : q5i.value (c • f) = c • q5i.value f := rfl
end q5i
abbrev qaY (m : ℕ) (α : ℝ) :=
  KAK.q2 (F := ℝ) (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl) α
instance qq6047 (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (qaY m α) := inferInstance
instance qq6048 (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (qaY m α) := inferInstance
end KAD
end
end
section
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace KAD
open KAK
abbrev q8l (m : ℕ) :=
  EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ
instance qq6049 (m : ℕ) : NormedAddCommGroup (q8l m) :=
  inferInstanceAs (NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
instance qq6050 (m : ℕ) : NormedSpace ℝ (q8l m) :=
  inferInstanceAs (NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
instance qq6051 (m : ℕ) :
    NormedAddCommGroup (q8l m →L[ℝ] ℝ) := inferInstance
instance qq6052 (m : ℕ) :
    NormedSpace ℝ (q8l m →L[ℝ] ℝ) := inferInstance
end KAD
end
end
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace KAH
variable {m : ℕ}
abbrev q5 (m : ℕ) := Fin (m + 1) → ℝ
abbrev qb (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))
def ql (u : q5 m → ℝ) (x : q5 m) : qb m :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ u x (Pi.single i 1))
@[simp] theorem q8m (u : q5 m → ℝ) (x : q5 m)
    (i : Fin (m + 1)) : ql u x i = fderiv ℝ u x (Pi.single i 1) := rfl
theorem q1L {u : q5 m → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (ql u) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ KAB.q3M hu (Pi.single i 1))
end KAH
end
end
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace KAA
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
open KAH
variable {m : ℕ}
theorem q4W {u : KAH.q5 m → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (KAH.ql u) := by
  have hd : HasCompactSupport (fderiv ℝ u) := hu.fderiv (𝕜 := ℝ)
  let T : (KAH.q5 m →L[ℝ] ℝ) → KAH.qb m :=
    fun L ↦ WithLp.toLp 2 (fun i ↦ L (Pi.single i 1))
  have ht : T 0 = 0 := by ext i; simp [T]
  exact hd.comp_left ht
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace KAA
open KAH
variable {m : ℕ}
abbrev H1Pair (m : ℕ) :=
  Lp ℝ 2 (volume : Measure (KAH.q5 m)) ×
    Lp (KAH.qb m) 2 (volume : Measure (KAH.q5 m))
def q1B (u : KAH.q5 m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : H1Pair m :=
  ⟨(hu.continuous.memLp_of_hasCompactSupport hs).toLp u,
    ((KAH.q1L (hu.of_le (by simp))).memLp_of_hasCompactSupport
      (q4W hs)).toLp (KAH.ql u)⟩
def q7p (Ω : Set (KAH.q5 m)) : Set (H1Pair m) :=
  {p | ∃ (u : KAH.q5 m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u),
    tsupport u ⊆ Ω ∧ q1B u hu hs = p}
def H1Zero (Ω : Set (KAH.q5 m)) : Set (H1Pair m) := closure (q7p Ω)
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace KAA
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X)
def qz (Ω : Set X) (v : X) (u g : X → E) : Prop :=
  ∀ φ : X → E, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, inner ℝ (g x) (φ x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)
omit [BorelSpace X] [SecondCountableTopology X] in
theorem qz.q4x
    {Ω : Set X} {v : X} {u g u' g' : X → E}
    (hg : qz μ Ω v u g)
    (hu : ∀ᵐ x ∂μ, x ∈ Ω → u x = u' x)
    (hh : ∀ᵐ x ∂μ, x ∈ Ω → g x = g' x) :
    qz μ Ω v u' g' := by
  intro φ hφ hs hsub
  have hl : (∫ x, inner ℝ (g x) (φ x) ∂μ) = ∫ x, inner ℝ (g' x) (φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hh] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · simp [image_eq_zero_of_notMem_tsupport hxs]
  have hr : (∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ) =
      ∫ x, inner ℝ (u' x) (fderiv ℝ φ x v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · have hd : fderiv ℝ φ x = 0 := by
        by_contra hd
        exact hxs ((support_fderiv_subset ℝ) hd)
      simp [hd]
  rw [← hl, ← hr]
  exact hg φ hφ hs hsub
variable [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace KAA
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
omit [NormedSpace ℝ X] [SecondCountableTopology X] [CompleteSpace E] in
theorem q7R (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (u : Lp E 2 μ) {φ : X → E} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (u x) (φ x)) μ := by
  have hp : MemLp φ 2 μ := hφ.memLp_of_hasCompactSupport hs
  apply (L2.integrable_inner (𝕜 := ℝ) u (hp.toLp φ)).congr
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx]
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace KAA
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]
omit [SecondCountableTopology X] [CompleteSpace E] in
theorem qz.add_Lp
    {Ω : Set X} {v : X} {u g w z : Lp E 2 μ}
    (hu : qz μ Ω v u g)
    (hw : qz μ Ω v w z) :
    qz μ Ω v (u + w : Lp E 2 μ) (g + z : Lp E 2 μ) := by
  have hraw : qz μ Ω v
      (fun x ↦ u x + w x) (fun x ↦ g x + z x) := by
    intro φ hφ hs hsub
    have hD : Continuous (fun x ↦ fderiv ℝ φ x v) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDs := hs.fderiv_apply ℝ v
    have hi1 := q7R μ g hφ.continuous hs
    have hi2 := q7R μ z hφ.continuous hs
    have hi3 := q7R μ u hD hDs
    have hi4 := q7R μ w hD hDs
    simp_rw [inner_add_left]
    rw [integral_add hi1 hi2, integral_add hi3 hi4, hu φ hφ hs hsub, hw φ hφ hs hsub]
    ring
  apply KAA.qz.q4x μ hraw
  · filter_upwards [Lp.coeFn_add u w] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_add g z] with x hx
    exact fun _ ↦ hx.symm
omit [CompleteSpace E] [IsLocallyFiniteMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
theorem qz.qq4555 (Ω : Set X) (v : X) :
    qz μ Ω v (0 : Lp E 2 μ) (0 : Lp E 2 μ) := by
  have hz : qz μ Ω v (fun _ : X ↦ (0 : E)) (fun _ ↦ 0) := by
    intro φ hφ hs hsub
    simp
  apply KAA.qz.q4x μ hz
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace KAA
open KAH
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def q1m (Ω : Set (KAH.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAH.q5 m)) → Prop
  | 0, _ => True
  | k + 1, u => ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAH.q5 m)),
      qz volume Ω (Pi.single i 1) u g ∧ q1m Ω k g
def q90 (Ω : Set (KAH.q5 m)) : ℕ → H1Pair m → Prop
  | 0, _ => True
  | k + 1, p => ∀ i : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      qz volume Ω (Pi.single i 1) p.1 q.1 ∧
      qz volume Ω (Pi.single i 1) p.2 q.2 ∧ q90 Ω k q
omit [CompleteSpace E] in
theorem q1m.add {Ω : Set (KAH.q5 m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (KAH.q5 m))}
    (hu : q1m Ω k u) (hw : q1m Ω k w) :
    q1m Ω k (u + w) := by
  induction k generalizing u w with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    obtain ⟨z, he, hz⟩ := hw i
    exact ⟨g + z, hd.add_Lp volume he, ih hg hz⟩
omit [CompleteSpace E] in
theorem q1m.zero (Ω : Set (KAH.q5 m)) (k : ℕ) :
    q1m Ω k (0 : Lp E 2 (volume : Measure (KAH.q5 m))) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    intro i
    exact ⟨0, KAA.qz.qq4555 volume Ω (Pi.single i 1), ih⟩
theorem q90.value {Ω : Set (KAH.q5 m)} {k : ℕ} {p : H1Pair m}
    (hp : q90 Ω k p) : q1m Ω k p.1 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, -, hdv, -, hr⟩ := hp i
    exact ⟨q.1, hdv, ih hr⟩
end KAA
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace KAA
open KAH
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q4m (f : KAH.q5 m → E) (i : Fin (m + 1)) : KAH.q5 m → E :=
  fun x ↦ fderiv ℝ f x (Pi.single i 1)
def q6y : List (Fin (m + 1)) →
    (KAH.q5 m → E) → KAH.q5 m → E
  | [], f => f
  | i :: α, f => q4m (q6y α f) i
theorem qjF {f : KAH.q5 m → E}
    (hf : ContDiff ℝ ∞ f) (i : Fin (m + 1)) : ContDiff ℝ ∞ (q4m f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
theorem qnw {f : KAH.q5 m → E}
    (hf : ContDiff ℝ ∞ f) (α : List (Fin (m + 1))) :
    ContDiff ℝ ∞ (q6y α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact qjF ih i
def q3p (f : KAH.q5 m → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ α : List (Fin (m + 1)), ∃ C : ℝ,
    ∀ x, ‖q6y α f x‖ ≤ C
theorem qq4604 {f g : KAH.q5 m → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : List (Fin (m + 1))) :
    q6y α (f + g) =
      q6y α f + q6y α g := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [q6y, ih]
    funext x
    exact congrArg (fun L ↦ L (Pi.single i 1))
      (((qnw hf α).differentiable (by simp) x).hasFDerivAt.add
        ((qnw hg α).differentiable (by simp) x).hasFDerivAt).fderiv
theorem q3p.add {f g : KAH.q5 m → E}
    (hf : q3p f) (hg : q3p g) : q3p (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  obtain ⟨D, hD⟩ := hg.2 α
  refine ⟨C + D, ?_⟩
  intro x
  rw [qq4604 hf.1 hg.1]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace KAA
open KAH
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q7r (K : Set (KAH.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAH.q5 m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAH.q5 m)),
        qz volume univ (Pi.single i 1) u g ∧
          q7r K k g
omit [CompleteSpace E] in
theorem q7r.support {K : Set (KAH.q5 m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (KAH.q5 m))} (hu : q7r K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
omit [CompleteSpace E] in
theorem q7r.add {K : Set (KAH.q5 m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (KAH.q5 m))}
    (hu : q7r K k u) (hv : q7r K k v) :
    q7r K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace KAA
open KAH
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q1X (Ω : Set (KAH.q5 m)) (k : ℕ)
    (u : KAH.q5 m → E) : Prop :=
  ∃ U : Lp E 2 (volume : Measure (KAH.q5 m)),
    (∀ᵐ x ∂volume, x ∈ Ω → u x = U x) ∧ q1m Ω k U
omit [CompleteSpace E] in
theorem q1X.add {Ω : Set (KAH.q5 m)} {k : ℕ}
    {u v : KAH.q5 m → E} (hu : q1X Ω k u)
    (hv : q1X Ω k v) : q1X Ω k (fun x => u x + v x) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨V, hV, hs⟩ := hv
  refine ⟨U + V, ?_, hr.add hs⟩
  filter_upwards [hU, hV, Lp.coeFn_add U V] with x hx hy hz
  exact fun hxs => by rw [hx hxs, hy hxs, hz]; rfl
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace KAA
open KAH
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q7s (Ω K : Set (KAH.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAH.q5 m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAH.q5 m)),
        qz volume Ω (Pi.single i 1) u g ∧
          q7s Ω K k g
omit [CompleteSpace E] in
theorem q7s.support {Ω K : Set (KAH.q5 m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (KAH.q5 m))} (hu : q7s Ω K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
omit [CompleteSpace E] in
theorem q7s.add {Ω K : Set (KAH.q5 m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (KAH.q5 m))}
    (hu : q7s Ω K k u) (hv : q7s Ω K k v) :
    q7s Ω K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩
end KAA
end
end
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace KAA
open KAH
theorem q7t {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E → ℝ) (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    closure {x | r x < 0} = {x | r x ≤ 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : r x < 0) ↦ hx.le) (isClosed_le hr.continuous continuous_const)
  · intro x hx
    by_cases hz : r x = 0
    · obtain ⟨v,hv⟩ := KAG.qfg (fderiv ℝ r x) (hreg x hz)
      have hline : HasDerivAt (fun t : ℝ ↦ x+t • v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      have hr' : DifferentiableAt ℝ r (x+(0 : ℝ) • v) := by
        simpa using hr.differentiable (by norm_num) x
      have hslope : Tendsto (fun t : ℝ ↦ r (x+t • v)/t) (𝓝[>] 0)
          (𝓝 (fderiv ℝ r x v)) := by
        simpa [hz,div_eq_inv_mul] using
          (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      have hpoint : Tendsto (fun t : ℝ ↦ x+t • v) (𝓝[>] 0) (𝓝 x) := by
        simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hpoint
      filter_upwards [hslope.eventually (eventually_lt_nhds hv),self_mem_nhdsWithin] with t ht htp
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    · exact subset_closure (lt_of_le_of_ne hx hz)
variable {m : ℕ}
end KAA
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK
theorem qq4786 {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] (f : X → F) {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ x y, ‖f x - f y‖ ≤ A)
    (hα : ∀ x y, ‖f x - f y‖ ≤ B * (dist x y) ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) := by
  intro x y
  have hd : ((dist x y) ^ (α / 2)) ^ 2 = (dist x y) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    ring
  have hs : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA hB)
  have hsq : ‖f x - f y‖ ^ 2 ≤ A * (B * (dist x y) ^ α) := by
    simpa only [pow_two] using mul_le_mul (h₀ x y) (hα x y) (norm_nonneg _) hA
  have ht : 0 ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have ht2 : (Real.sqrt (A * B) * (dist x y) ^ (α / 2)) ^ 2 =
      A * (B * (dist x y) ^ α) := by rw [mul_pow, hs, hd]; ring
  nlinarith
namespace q1
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}
theorem qHq (f : q1 X F α) :
    ∀ x y, ‖q1.value f x - q1.value f y‖ ≤
      Real.sqrt (2 * ‖q1.value f‖ * ‖f‖) * (dist x y) ^ (α / 2) := by
  apply qq4786 (q1.value f) (by positivity) (norm_nonneg f)
  · intro x y
    have hx := (q1.value f).norm_coe_le_norm x
    have hy := (q1.value f).norm_coe_le_norm y
    exact (_root_.norm_sub_le _ _).trans (by linarith)
  · exact q1.norm_sub_le f
def q2u (hα : 0 ≤ α) (f : q1 X F α) : q1 X F (α / 2) :=
  q1.ofBounded (by positivity) (q1.value f) (q1.qHq f)
@[simp] theorem qu6 (hα : 0 ≤ α) (f : q1 X F α) :
    q1.value (q1.q2u hα f) = q1.value f := rfl
theorem qHr (hα : 0 ≤ α) (f : q1 X F α) :
    ‖q1.q2u hα f‖ ≤ max ‖q1.value f‖ (Real.sqrt (2 * ‖q1.value f‖ * ‖f‖)) :=
  q1.q5g (by positivity) _ (Real.sqrt_nonneg _) (q1.qHq f)
theorem qeP (hα : 0 ≤ α) (f : q1 X F α) :
    ‖q1.q2u hα f‖ ≤ 2 * ‖f‖ := by
  apply (q1.qHr hα f).trans
  apply max_le
  · linarith [q1.qiD f, norm_nonneg f]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [q1.qiD f, norm_nonneg f]
end q1
end KAK
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
def q2u (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    q2 (F := F) hΩK (α / 2) :=
  ⟨(u.val.1, u.val.2.1, KAK.q1.q2u hα u.val.2.2), u.property⟩
@[simp] theorem qu6 (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    q2.value (q2.q2u hα u) = q2.value u := rfl
@[simp] theorem qHu (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    q2.qs (q2.q2u hα u) = q2.qs u := rfl
@[simp] theorem qu7 (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    q2.qt (q2.q2u hα u) = q2.qt u := rfl
theorem qeP (hα : 0 ≤ α) (u : q2 (F := F) hΩK α) :
    ‖q2.q2u hα u‖ ≤ 2 * ‖u‖ := by
  change max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖KAK.q1.q2u hα u.val.2.2‖) ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · exact (q2.q1r u).trans (by linarith [norm_nonneg u])
  · exact (q2.q74 u).trans (by linarith [norm_nonneg u])
  · exact (KAK.q1.qeP hα u.val.2.2).trans
      (mul_le_mul_of_nonneg_left (q2.qaJ u) (by norm_num))
end KAK.q2
end
end
section
noncomputable section
namespace KAE
open KAG InnerProductSpace
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def qh (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)
theorem q3q {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (qh u T) :=
  (hu.fderiv_right hmn).clm_apply hT
theorem qu8 {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    KAG.qe (qh u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold KAG.qe qh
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
  have hfirst : KAG.qe (qh u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (qu8 hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← KAG.q4N hf v w x, hfirst]
  unfold KAG.qe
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
end KAE
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace KAG
open KAI KAC KAE KAK
def qub {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (q0 n 4 →L[ℝ] q0 n 4) →ₗ[ℝ] ℝ :=
  (KAC.qbm n A).comp
    ((qiG KAI.q3).comp qaU)
def q1c {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q0 n 4 →L[ℝ] q0 n 4 :=
  KAE.q6v (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (qub A)
end KAG
end
end
section
open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace KAG
open KAI KAC KAB KAE
def q1d {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  KAI.q1v KAI.q3 (KAC.q18 n A)
end KAG
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace KAG
open KAI KAC KAB KAK
theorem qdB (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (q1d (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (KAB.qhd KAI.q3 p q).contDiff.comp (KAC.qcp n k)
end KAG
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qq4831 {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure S)) (hD : ContinuousOn D (closure S))
    (hd : ∀ y ∈ S, HasFDerivAt f (D y) y) {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt f (D x) (closure S) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hconv hS
    (fun y hy => (hf y hy).mono subset_closure)
  apply ((hD x hx).mono subset_closure).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hd y hy).fderiv.symm
end KAE
namespace KAK.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6120 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6121 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
end KAK.q2
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace KAK.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6122 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6123 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6124 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6125 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem qHI (U : q2 (F := F) hΩK α) :
    ‖q2.qt U‖ ≤ ‖U‖ :=
  (KAK.q1.qiD _).trans ((le_max_right _ _).trans (le_max_right _ _))
set_option maxHeartbeats 2400000 in
theorem qq4832 (U : q2 (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt (fun y => qc (q2.qs U) (G y))
      ((qc (q2.qt U) (G x)).comp (fderiv ℝ G x))
      (closure S) x := by
  apply KAE.qq4831 hS hconv
    ((q3T (q2.qs U)).comp
      hG.continuous.continuousOn hGK)
    (D := fun y => (qc (q2.qt U) (G y)).comp (fderiv ℝ G y))
  · exact ((q3T (q2.qt U)).comp
      hG.continuous.continuousOn hGK).clm_comp (hG.continuous_fderiv one_ne_zero).continuousOn
  · intro y hy
    exact (U.qd5 (hGΩ hy)).comp y
      (hG.differentiable one_ne_zero y).hasFDerivAt
  · exact hx
theorem qHJ (U : q2 (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (_ : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    {x y : E} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    ‖q2.qs U ⟨G x, hGK hx⟩ - q2.qs U ⟨G y, hGK hy⟩‖ ≤
      L * ‖U‖ * ‖x-y‖ := by
  have hb : ∀ z ∈ closure S,
      ‖(qc (q2.qt U) (G z)).comp (fderiv ℝ G z)‖ ≤ L * ‖U‖ := by
    intro z hz
    rw [q1b _ (hGK hz)]
    calc
      _ ≤ ‖q2.qt U ⟨G z, hGK hz⟩‖ * ‖fderiv ℝ G z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖ * L := mul_le_mul
        (((q2.qt U).norm_coe_le_norm _).trans U.qHI)
        (hDG z hz) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hh := hconv.closure.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => U.qq4832 hS hconv hG hGK hGΩ hz) hb hy hx
  simpa only [q1b _ (hGK hx),
    q1b _ (hGK hy)] using hh
end KAK.q2
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace KAE
open KAK KAG
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq6188 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6189 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6190 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6191 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6192 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6193 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem quu {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∃ V : Set (EuclideanSpace ℝ I), IsOpen V ∧ a ∈ V ∧ closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧
      MapsTo P (closedBall a R ∩ {x | r x ≤ 0}) (ball 0 δ ∩ {z | 0 ≤ ℓ z}) := by
  obtain ⟨_, R, hR, V, hV, haV, hRV, hleft, hPV⟩ :=
    qbT hP hG hG0 hinv (lt_min hδ zero_lt_one)
  refine ⟨R, hR, V, hV, haV, hRV, hleft, ?_⟩
  intro x hx
  have hxV := hRV hx.1
  have hsmall := hPV hxV
  have hb : P x ∈ closedBall 0 2 := by
    apply ball_subset_closedBall
    exact ball_subset_ball (by exact (min_le_right δ 1).trans (by norm_num)) hsmall
  have heq : r x = -c*ℓ (P x) := by
    simpa only [hleft x hxV, hra, sub_zero] using hlevel (P x) hb
  refine ⟨ball_subset_ball (min_le_left δ 1) hsmall, ?_⟩
  have hrx : r x ≤ 0 := hx.2
  change 0 ≤ ℓ (P x)
  rw [heq] at hrx
  nlinarith
end KAE
end
end
section
noncomputable section
open Set Metric InnerProductSpace
namespace KAE
open KAK KAD
variable {m : ℕ}
def q3K (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := closedBall x₀ ρ ∩ {x | 0 ≤ x k}
theorem quC (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : IsCompact (q3K k x₀ ρ) :=
  (isCompact_closedBall x₀ ρ).inter_right (isClosed_le continuous_const (by fun_prop))
end KAE
end
end
section
noncomputable section
namespace KAD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance qq6328 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6329 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6330 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6331 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6332 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6333 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
structure q5E (ℓ : E →L[ℝ] ℝ) (α : ℝ) where
  s : E → ℝ
  b : E → ℝ
  D : E → E →L[ℝ] ℝ
  DD : E → E →L[ℝ] E →L[ℝ] ℝ
  DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  M : ℝ
  H : ℝ
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  nonneg_M : 0 ≤ M
  nonneg_H : 0 ≤ H
  nonneg_C0 : 0 ≤ C0
  nonneg_C1 : 0 ≤ C1
  nonneg_C2 : 0 ≤ C2
  nonneg_C3 : 0 ≤ C3
  bounded : ∀ x, |s x| ≤ M
  holder : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α
  error : ∀ x, |s x - b x| ≤ C0 * |ℓ x| ^ α
  deriv_s : ∀ x, ℓ x ≠ 0 → HasFDerivAt s (D x) x
  deriv_D : ∀ x, ℓ x ≠ 0 → HasFDerivAt D (DD x) x
  deriv_DD : ∀ x, ℓ x ≠ 0 → HasFDerivAt DD (DDD x) x
  bound_D : ∀ x, ℓ x ≠ 0 → ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)
  bound_DD : ∀ x, ℓ x ≠ 0 → ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)
  bound_DDD : ∀ x, ℓ x ≠ 0 → ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)
namespace q5E
variable {ℓ : E →L[ℝ] ℝ} {α : ℝ}
def value (a : q5E ℓ α) (x : E) : ℝ := (ℓ x) ^ 2 / 2 * a.s x
end q5E
end KAD
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAE
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem qoe (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) (a : E) (hg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G P : E → E), 0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧
      G 0 = a ∧ ∀ z ∈ closedBall 0 2,
        (fun y => P (G y)) =ᶠ[𝓝 z] id ∧ r (G z)-r a = -c*(e.symm z) k := by
  have hd : fderiv ℝ (r ∘ e) (e.symm a) =
      (fderiv ℝ r a).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h := ((hr.differentiable (by simp) (e (e.symm a))).hasFDerivAt.comp
      (e.symm a) e.toContinuousLinearEquiv.hasFDerivAt).fderiv
    simpa only [e.apply_symm_apply] using h
  have hne : fderiv ℝ (r ∘ e) (e.symm a) ≠ 0 := by
    intro hz
    apply hg
    ext v
    have heq := congrArg (fun L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ => L (e.symm v)) hz
    rw [hd] at heq
    change (fderiv ℝ r a) (e (e.symm v)) = 0 at heq
    change (fderiv ℝ r a) v = 0
    simpa only [e.apply_symm_apply] using heq
  obtain ⟨c, _, G₀, P₀, hc, _, hG₀, hP₀, hGzero, hchart⟩ :=
    qn9 k (hr.comp e.contDiff) (e.symm a) hne
      isOpen_univ (mem_univ _)
  let G : E → E := fun z => e (G₀ (e.symm z))
  let P : E → E := fun z => e (P₀ (e.symm z))
  refine ⟨c, G, P, hc, e.contDiff.comp (hG₀.comp e.symm.contDiff),
    e.contDiff.comp (hP₀.comp e.symm.contDiff), ?_, ?_⟩
  · simp only [G, map_zero, hGzero, e.apply_symm_apply]
  · intro z hz
    have hb : e.symm z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hz
    have hch := hchart (e.symm z) hb
    constructor
    · have h := hch.2.1.comp_tendsto (e.symm.continuous.tendsto z)
      filter_upwards [h] with y hy
      change e (P₀ (e.symm (e (G₀ (e.symm y))))) = y
      change P₀ (G₀ (e.symm y)) = e.symm y at hy
      rw [e.symm_apply_apply, hy, e.apply_symm_apply]
    · simpa only [G, Function.comp_apply, e.apply_symm_apply] using hch.2.2.1
end KAE
end
end
section
noncomputable section
open Set Metric
namespace KAE
variable {m : ℕ}
def qc8 (k : Fin m) : Set (EuclideanSpace ℝ (Fin m)) :=
  ball 0 (1/2) ∩ {x | 0 < x k}
theorem qq5083 (k : Fin m) :
    IsOpen (qc8 k) :=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
theorem qq5084 (k : Fin m) :
    Convex ℝ (qc8 k) := by
  apply (convex_ball (0 : (EuclideanSpace ℝ (Fin m))) (1/2)).inter
  intro x hx y hy a b ha hb hab
  change 0 < a*x k+b*y k
  have hp : 0 < a ∨ 0 < b := by
    rcases eq_or_lt_of_le ha with h | h
    · right
      linarith
    · exact Or.inl h
  rcases hp with hp | hp
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hp hy)
theorem qq5085 (k : Fin m) :
    closure (qc8 k) = q3K k 0 (1/2) := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro x hx
      exact ⟨ball_subset_closedBall hx.1, (show 0 < x k from hx.2).le⟩
    · exact (quC k 0 (1/2)).isClosed
  · intro x hx
    have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have hxk : 0 ≤ x k := hx.2
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t : ℝ := min (ε/2) (1/2)
    have ht : 0 < t := lt_min (by positivity) (by norm_num)
    have ht1 : t ≤ (1/2 : ℝ) := min_le_right _ _
    have hte : t ≤ ε/2 := min_le_left _ _
    have ht0 : 0 ≤ 1-t := by linarith
    let q : (EuclideanSpace ℝ (Fin m)) := (1/4 : ℝ) • EuclideanSpace.single k (1 : ℝ)
    have hq : ‖q‖ = (1/4 : ℝ) := by simp [q, norm_smul]
    have hqk : q k = (1/4 : ℝ) := by simp [q]
    let y : (EuclideanSpace ℝ (Fin m)) := (1-t) • x+t • q
    have hynorm : ‖y‖ < (1/2 : ℝ) := by
      calc
        ‖y‖ ≤ ‖(1-t) • x‖+‖t • q‖ := norm_add_le _ _
        _ = (1-t)*‖x‖+t*(1/4) := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_pos ht, hq]
        _ ≤ (1-t)*(1/2)+t*(1/4) := by gcongr
        _ < 1/2 := by linarith
    have hyk : 0 < y k := by
      change 0 < (1-t)*x k+t*q k
      rw [hqk]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht0 hxk) (mul_pos ht (by norm_num))
    have hdiff : y-x = t • (q-x) := by dsimp only [y]; module
    have hdist : dist x y < ε := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc
        t*‖q-x‖ ≤ t*(‖q‖+‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le
        _ ≤ t*((1/4)+(1/2)) := by rw [hq]; gcongr
        _ < ε := by linarith
    exact ⟨y, ⟨by simpa only [mem_ball, dist_zero_right] using hynorm, hyk⟩, hdist⟩
section Isometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def q57 (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) : Set E :=
  e.symm ⁻¹' qc8 k
theorem qof (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsOpen (q57 e k) :=
  (qq5083 k).preimage e.symm.continuous
theorem qv9 (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    Convex ℝ (q57 e k) := by
  intro x hx y hy a b ha hb hab
  change e.symm (a • x+b • y) ∈ qc8 k
  rw [map_add, map_smul, map_smul]
  exact qq5084 k hx hy ha hb hab
theorem qdK (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    closure (q57 e k) = e.symm ⁻¹' q3K k 0 (1/2) := by
  have h := e.symm.toHomeomorph.preimage_closure (qc8 k)
  change e.symm ⁻¹' closure (qc8 k) =
    closure (e.symm ⁻¹' qc8 k) at h
  rw [q57, ← h, qq5085]
theorem qva (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsCompact (closure (q57 e k)) := by
  rw [qdK]
  have heq : e.symm ⁻¹' q3K k 0 (1/2) =
      e '' q3K k 0 (1/2) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, e.symm_apply_apply] using hy
  rw [heq]
  exact (quC k 0 (1/2)).image e.continuous
end Isometry
end KAE
end
end
section
noncomputable section
open Set Module
namespace KAD
open KAG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qk2 (f g : E → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    fderiv ℝ (KAG.q1a f g t) x = (1-t) • fderiv ℝ f x+t • fderiv ℝ g x := by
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
end KAD
end
end
section
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace KAD
open KAG KAI KAK KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6490 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6491 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6492 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6493 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
structure qY (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ) (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) where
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
  jets : KAG.qR e lat r B₀ F₀ F₁ → KAK.q2 (F := ℝ) hΩK exponent
  jet_norm : ∀ s, ‖jets s‖ ≤ normBound
  jet_value : ∀ s (x : {x | r x ≤ 0}), KAK.q2.value (jets s) x = B₀ x+s.u x
  jet_first : ∀ s (x : {x | r x ≤ 0}), KAK.q2.qs (jets s) x =
    fderiv ℝ (fun y => B₀ y+s.u y) x
  jet_second : ∀ s (x : {x | r x ≤ 0}), KAK.q2.qt (jets s) x =
    fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x
  coefficient_bounds : ∀ (s : KAG.qR e lat r B₀ F₀ F₁) (x : (KAG.q0 n 4)), r x < 0 → ∀ v : (KAG.q0 n 4),
    lower*‖v‖^2 ≤ inner ℝ v
      (KAG.q1c (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (KAG.q1c (KAG.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
  density_norm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 →
    ‖fderiv ℝ (KAG.q1a F₀ F₁ t) x‖ ≤ densityBound
  density_holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖fderiv ℝ (KAG.q1a F₀ F₁ t) x-fderiv ℝ (KAG.q1a F₀ F₁ t) y‖ ≤
      densityBound*dist x y^exponent
end KAD
end
end
section
noncomputable section
namespace KAE
open Set Metric
theorem qog
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r →
        ‖F p y‖ ≤ C * N p ∧
        ∀ z, z ∈ K → dist z x ≤ r →
          ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1, zero_lt_one, by simp, by simp⟩
  choose r C hr hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let δ := t.inf' htn (fun i => r i / 2)
  let C₀ := t.sup' htn C
  have hδ : 0 < δ := (Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hnorm : ∀ p y, y ∈ K → ‖F p y‖ ≤ C₀ * N p := by
    intro p y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    exact (hloc i p y hy (by linarith [hr i])).1.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C hi) (hN p))
  let D := C₀ + 2 * C₀ / δ ^ α + 1
  have hterm : 0 ≤ 2 * C₀ / δ ^ α := by positivity
  have hCD : C₀ ≤ D := by dsimp [D]; linarith
  have hDD : 2 * C₀ / δ ^ α ≤ D := by dsimp [D]; linarith
  refine ⟨D, by dsimp [D]; positivity, ?_, ?_⟩
  · intro p x hx
    exact (hnorm p x hx).trans (mul_le_mul_of_nonneg_right hCD (hN p))
  · intro p x hx y hy
    by_cases hclose : dist x y < δ
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      have hδi : δ ≤ r i / 2 := Finset.inf'_le _ hi
      have hxi' : dist x (i : X) < r i / 2 := hxi
      have hyi : dist y (i : X) ≤ r i := by
        have ht' := dist_triangle y x (i : X)
        rw [dist_comm y x] at ht'
        linarith
      have hh := (hloc i p x hx (by linarith)).2 y hy hyi
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((Finset.le_sup' C hi).trans hCD) (hN p))
          (Real.rpow_nonneg dist_nonneg _))
    · have hfar : δ ≤ dist x y := le_of_not_gt hclose
      have hp : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
      calc
        ‖F p x - F p y‖ ≤ ‖F p x‖ + ‖F p y‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ * N p := by linarith [hnorm p x hx, hnorm p y hy]
        _ = (2 * C₀ / δ ^ α) * N p * δ ^ α := by field_simp
        _ ≤ (2 * C₀ / δ ^ α) * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg hterm (hN p))
        _ ≤ D * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (hN p))
            (Real.rpow_nonneg dist_nonneg _)
end KAE
end
end
section
open Set Metric Module
noncomputable section
namespace KAD
open KAG KAI KAK
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6566 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6567 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6568 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6569 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6570 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6571 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
def qeW
    {e : (KAG.q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK) : Prop :=
    ∃ M > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
            M*dist x y^d.exponent)
theorem qY.qJM
    (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : KAG.q6 e lat r) (hBp : KAG.q6 e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hb : qeW d) :
    ∃ M > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
            M*dist x y^d.exponent) := hb
end KAD
end
end
section
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAD
open KAG KAI KAK KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6618 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6619 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6620 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6621 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6622 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6623 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] (KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qY.qJQ
    (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAD.qeW d)] (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : KAG.q6 e lat r)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    qeW d := htp.out
theorem qY.qJR
    (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (KAG.q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAD.qeW d)] (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : KAG.q6 e lat r) (hBper : KAG.q6 e lat B₀)
    (hp₀ : KAG.q6 e lat F₀) (hp₁ : KAG.q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ s : KAG.qR e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ M*dist x y^d.exponent) := by
  exact d.qJM e lat hK hn hr.continuous hB₀ hF₀ hF₁
    hrper hBper hbounded (d.qJQ e lat hK hn hr hB₀ hF₀ hF₁
      hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁)
end KAD
end
end
section
noncomputable section
open Set Module
namespace KAK.q2
open KAG
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance qq6648 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6649 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
omit [Fintype ι] in
theorem qvi (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : KAG.q6 e b (fun x => x ∈ Ω))
    (hKper : KAG.q6 e b (fun x => x ∈ K))
    (u : q2 (F := F) hΩK α)
    (hu : KAG.q6 e b (qc (q2.value u))) :
    KAG.q6 e b (qc (q2.qs u)) := by
  apply qmM hΩK hKΩ hΩper hKper hu.fderiv
  intro x hx
  rw [q1b _ (hΩK hx)]
  exact (q2.q7K hΩ u hx).1.symm
end KAK.q2
end
end
section
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace KAK.q2
open KAG
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6650 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6651 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem qq5198
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAG.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : q2 (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖qc (q2.qs U) x-qc (q2.qs U) y‖ ≤
          C*‖U.val‖*dist x y^α) :
    ∃ C > 0, ∀ U : {U : q2 (F := ℝ) hΩK α //
      KAG.q6 e b (qc (q2.value U))},
      ∀ x y : {x | r x ≤ 0},
        ‖q2.qs U.val x-q2.qs U.val y‖ ≤ C*‖U.val‖*dist x y^α := by
  let Z := {U : q2 (F := ℝ) hΩK α //
    KAG.q6 e b (qc (q2.value U))}
  let g : Z → E → (E →L[ℝ] ℝ) := fun U => qc (q2.qs U.val)
  have hnorm (U : Z) (x : E) (hx : r x ≤ 0) : ‖g U x‖ ≤ ‖U.val‖ := by
    change ‖qc (q2.qs U.val) x‖ ≤ ‖U.val‖
    rw [q1b (q2.qs U.val) (show x ∈ {x | r x ≤ 0} from hx)]
    exact ((q2.qs U.val).norm_coe_le_norm ⟨x,hx⟩).trans (q2.q74 U.val)
  have hperiod (U : Z) : KAG.q6 e b (g U) := by
    apply q2.qvi (isOpen_lt hr continuous_const) hKΩ
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) < 0) = (r x < 0)
      rw [hrp x l]
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) ≤ 0) = (r x ≤ 0)
      rw [hrp x l]
    · exact U.property
  let S := cthickening 1 (KAG.q1S e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (KAG.q3Y e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ a ∈ S, ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (U : Z) x, x ∈ S → dist x a ≤ ρ →
        ‖g U x‖ ≤ C*‖U.val‖ ∧ ∀ y, y ∈ S → dist y a ≤ ρ →
          ‖g U x-g U y‖ ≤ C*‖U.val‖*dist x y^α := by
    intro a ha
    obtain ⟨ρ,hρ,C,hC,hbound⟩ := hlocal a ha.2
    refine ⟨ρ,max 1 C,hρ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro U x hx hxa
    constructor
    · exact (hnorm U x hx.2).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · intro y hy hya
      exact (hbound U.val x hxa hx.2 y hya hy.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))
  obtain ⟨C,hC,_,hh⟩ := KAE.qog hS g
    (fun U : Z => ‖U.val‖) (fun U => norm_nonneg U.val) hα hloc
  refine ⟨C+2,by linarith,?_⟩
  intro U x y
  have hhglobal := KAG.qez e b hrp hbounded
    (fun _ : Unit => g U) (fun _ => hperiod U) hα.le
    (mul_nonneg hC.le (norm_nonneg U.val)) (norm_nonneg U.val)
    (fun _ => hnorm U) (fun _ x hx y hy => hh U x hx y hy)
  have hb := hhglobal () x x.property y y.property
  change ‖qc (q2.qs U.val) x-
    qc (q2.qs U.val) y‖ ≤ (C*‖U.val‖+2*‖U.val‖)*dist (x : E) y^α at hb
  rw [q1b _ x.property, q1b _ y.property] at hb
  simpa only [Subtype.dist_eq, add_mul, mul_assoc,
    one_mul] using hb
end KAK.q2
end
end
section
noncomputable section
open Set Metric
namespace KAK.q2
open KAG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance qq6654 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6655 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6656 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6657 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qJU
    {Ω K S : Set E} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hconv : Convex ℝ S)
    (hcompact : IsCompact (closure S)) {G P : E → E}
    (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {a : E} {ρ α : ℝ} (hρ : ρ ≤ 1/2) (hα1 : α ≤ 1)
    (hPK : MapsTo P (closedBall a ρ ∩ K) (closure S))
    (hleft : ∀ x ∈ closedBall a ρ ∩ K, G (P x) = x) :
    ∃ C > 0, ∀ U : q2 (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, x ∈ K → ∀ y ∈ closedBall a ρ, y ∈ K →
      ‖qc (q2.qs U) x-qc (q2.qs U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨L₀,hL₀⟩ := hcompact.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  let L := max 1 L₀
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDG (x) (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ L :=
    (hL₀ x hx).trans (le_max_right _ _)
  obtain ⟨M,hM,_,hLip⟩ := KAG.qdh P hP (isCompact_closedBall a ρ)
    (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  refine ⟨L*M, mul_pos hL hM, ?_⟩
  intro U x hx hxK y hy hyK
  have hxP := hPK ⟨hx,hxK⟩
  have hyP := hPK ⟨hy,hyK⟩
  have hh := U.qHJ hS hconv hG hGK hGΩ hL.le hDG hxP hyP
  have hfirst :
      ‖qc (q2.qs U) x-qc (q2.qs U) y‖ ≤
        L*‖U‖*‖P x-P y‖ := by
    rw [q1b _ hxK, q1b _ hyK]
    simpa only [hleft x ⟨hx,hxK⟩, hleft y ⟨hy,hyK⟩] using hh
  have hp : ‖P x-P y‖ ≤ M*dist x y := by
    simpa only [Real.rpow_one] using hLip x hx y hy
  have hdist : dist x y ≤ 1 := by
    have hxy := dist_triangle x a y
    have hxa : dist x a ≤ ρ := hx
    have hay : dist a y ≤ ρ := by simpa only [mem_closedBall, dist_comm] using hy
    linarith
  have hrpow : dist x y ≤ dist x y^α := Real.self_le_rpow_of_le_one dist_nonneg hdist hα1
  calc
    _ ≤ L*‖U‖*(M*dist x y) := hfirst.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ ≤ L*‖U‖*(M*(dist x y^α)) := by gcongr
    _ = _ := by ring
end KAK.q2
end
end
section
noncomputable section
open Set Metric
namespace KAK.q2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance qq6658 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6659 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem qq5202
    {Ω K : Set E} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) {α : ℝ} (hα1 : α ≤ 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ U : q2 (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, x ∈ K → ∀ y ∈ closedBall a ρ, y ∈ K →
      ‖qc (q2.qs U) x-qc (q2.qs U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨r,hr,hrΩ⟩ := Metric.isOpen_iff.mp hΩ a ha
  let ρ := min (r/4) (1/4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρr : ρ ≤ r/4 := min_le_left _ _
  have hρ1 : ρ ≤ 1/4 := min_le_right _ _
  have hclosure : closure (ball a (2*ρ)) = closedBall a (2*ρ) :=
    closure_ball a (by positivity)
  have hsmall : closedBall a (2*ρ) ⊆ Ω := by
    intro x hx
    apply hrΩ
    have hx' : dist x a ≤ 2*ρ := hx
    change dist x a < r
    linarith
  have hGK : MapsTo (id : E → E) (closure (ball a (2*ρ))) K := by
    rw [hclosure]
    exact fun x hx => hΩK (hsmall hx)
  obtain ⟨C,hC,hbound⟩ := q2.qJU hΩK isOpen_ball (convex_ball a (2*ρ))
    (by rw [hclosure]; exact isCompact_closedBall _ _)
    (G := id) (P := id) contDiff_id contDiff_id hGK
    (fun x hx => hsmall (ball_subset_closedBall hx))
    (a := a) (ρ := ρ) (by linarith) hα1
    (by intro x hx; rw [hclosure]; exact closedBall_subset_closedBall (by linarith) hx.1)
    (by intro x hx; rfl)
  exact ⟨ρ,hρ,C,hC,hbound⟩
end KAK.q2
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAK.q2
open KAE
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
local instance qq6660 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq6661 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem qq5203
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ I)) (k : Fin m) {r : (EuclideanSpace ℝ I) → ℝ}
    (hr : ContDiff ℝ ∞ r)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {a : (EuclideanSpace ℝ I)} (ha : r a = 0) (hreg : fderiv ℝ r a ≠ 0)
    {α : ℝ} (hα1 : α ≤ 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ U : q2 (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
      ‖qc (q2.qs U) x-qc (q2.qs U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨c,G,P,hc,hG,hP,hG0,hchart⟩ :=
    KAE.qoe e k hr a hreg
  let S := KAE.q57 e k
  have hclosed (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) :
      e.symm z ∈ KAE.q3K k 0 (1/2) := by
    simpa only [S, KAE.qdK, mem_preimage] using hz
  have hball (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) : z ∈ closedBall 0 2 := by
    have hn : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall, dist_zero_right] using hn.trans (by norm_num)
  have hGK : MapsTo G (closure S) {x | r x ≤ 0} := by
    intro z hz
    have h := (hchart z (hball z hz)).2
    have hp : 0 ≤ e.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [ha, sub_zero] at h
    nlinarith
  have hGΩ : MapsTo G S {x | r x < 0} := by
    intro z hz
    have hp : 0 < e.symm z k := hz.2
    have h := (hchart z (hball z (subset_closure hz))).2
    change r (G z) < 0
    rw [ha, sub_zero] at h
    nlinarith
  obtain ⟨R,hR,V,_,_,hRV,hleft,hPV⟩ := KAE.quu hc
    (hP.of_le (by simp)) (hG.of_le (by simp)) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1
    (fun z hz => (hchart z hz).2) ha (by norm_num : (0 : ℝ) < 1/4)
  let ρ := min R (1/2)
  have hρ : 0 < ρ := lt_min hR (by norm_num)
  have hsmall : closedBall a ρ ⊆ closedBall a R := closedBall_subset_closedBall (min_le_left _ _)
  have hmaps : MapsTo P (closedBall a ρ ∩ {x | r x ≤ 0}) (closure S) := by
    intro x hx
    have hp := hPV ⟨hsmall hx.1,hx.2⟩
    change P x ∈ closure (KAE.q57 e k)
    rw [KAE.qdK]
    change e.symm (P x) ∈ KAE.q3K k 0 (1/2)
    refine ⟨?_,hp.2⟩
    have hn : ‖P x‖ < (1/4 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hp.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans (by norm_num)
  obtain ⟨C,hC,hbound⟩ := q2.qJU hΩK
    (KAE.qof e k) (KAE.qv9 e k)
    (KAE.qva e k)
    (hG.of_le (by simp)) (hP.of_le (by simp)) hGK hGΩ
    (min_le_right R (1/2)) hα1 hmaps
    (fun x hx => hleft x (hRV (hsmall hx.1)))
  exact ⟨ρ,hρ,C,hC,hbound⟩
end KAK.q2
end
end
section
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace KAK.q2
open KAG KAI KAE
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6662 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6663 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qJV
    (hn : 0 < n) {r : (KAG.q0 n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα1 : α ≤ 1) :
    ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : q2 (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖qc (q2.qs U) x-qc (q2.qs U) y‖ ≤
          C*‖U‖*dist x y^α := by
    intro a ha
    rcases lt_or_eq_of_le ha with hneg | hzero
    · exact q2.qq5202 hΩK (isOpen_lt hr.continuous continuous_const) hneg hα1
    · let e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (KAG.q0 n 4) := (KAG.q4V n).symm
      let k : Fin (n*4) := ⟨0,by omega⟩
      exact q2.qq5203 e₀ k hr hΩK hzero (hreg a hzero) hα1
end KAK.q2
end
end
section
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace KAK.q2
open KAG KAI
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6664 : NormedAddCommGroup ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6665 : NormedSpace ℝ ((KAG.q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qq5207
    (hn : 0 < n) (e : (KAG.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (KAG.q0 n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : KAG.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : q2 (F := ℝ) hΩK α,
      KAG.q6 e b (qc (q2.value U)) →
      ∃ W : q1 {x | r x ≤ 0} ((KAG.q0 n 4) →L[ℝ] ℝ) α,
        KAK.q1.value W = q2.qs U ∧ ‖W‖ ≤ C*‖U‖ := by
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r (hr.of_le (by simp)) hreg]
  obtain ⟨C,hC,hbound⟩ := q2.qq5198 e b hK hr.continuous
    hrp hbounded hΩK hKΩ hα (q2.qJV hn hr hreg hΩK hα1)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro U hU
  have hholder := hbound ⟨U,hU⟩
  let W := KAK.q1.ofBounded hα.le (q2.qs U) hholder
  refine ⟨W,rfl,?_⟩
  have hW := KAK.q1.q5g hα.le (q2.qs U)
    (mul_nonneg hC.le (norm_nonneg U)) hholder
  refine hW.trans (max_le ?_ ?_)
  · exact (q2.q74 U).trans
      (le_mul_of_one_le_left (norm_nonneg U) (le_max_left _ _))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U)
end KAK.q2
end
end
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace KAG
open KAI KAK KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6666 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6667 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6668 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6669 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6670 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6671 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qvj {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : KAK.q1 X F α, (∀ x, KAK.q1.value U x=f x) ∧ ‖U‖ ≤ M := by
  let v : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  let U := KAK.q1.ofBounded hα v hh
  refine ⟨U, fun _ => rfl, ?_⟩
  exact (KAK.q1.q5g hα v hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)
theorem _root_.KAD.qY.qq5208
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAD.qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAD.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ R > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ (U1 : KAK.q1 {x | r x ≤ 0} ((q0 n 4) →L[ℝ] ℝ) d.exponent)
        (U2 : KAK.q1 {x | r x ≤ 0} ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) d.exponent)
        (U3 : KAK.q1 {x | r x ≤ 0} ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) d.exponent),
        ‖U1‖ ≤ R ∧ ‖U2‖ ≤ R ∧ ‖U3‖ ≤ R ∧
        (∀ x, KAK.q1.value U1 x = fderiv ℝ (fun y => B₀ y+s.u y) x) ∧
        (∀ x, KAK.q1.value U2 x = fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x) ∧
        (∀ x, KAK.q1.value U3 x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) := by
  obtain ⟨C,hC,hgrad⟩ := KAK.q2.qq5207 (by omega)
    e lat hK hr hrp hbounded hreg hΩK d.exponent_pos d.exponent_lt_one.le
  obtain ⟨M,hM,hthird⟩ := d.qJR e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  have hdN := d.normBound_pos
  let R := 1+C*d.normBound+d.normBound+M
  have hR : 0 < R := by dsimp [R]; positivity
  have h1R : C*d.normBound ≤ R := by
    dsimp [R]
    linarith only [hdN.le,hM.le]
  have h2R : d.normBound ≤ R := by
    dsimp [R]
    linarith only [mul_nonneg hC.le hdN.le,hM.le]
  have h3R : M ≤ R := by
    dsimp [R]
    linarith only [mul_nonneg hC.le hdN.le,hdN.le]
  refine ⟨R,hR,?_⟩
  intro s
  have hjp : q6 e lat (KAK.qc (KAK.q2.value (d.jets s))) :=
    KAK.qmV (hrp.comp (fun t => t ≤ 0)) (d.jets s)
      (fun y => B₀ y+s.u y) (hBp.add s.periodic) (d.jet_value s)
  obtain ⟨U1,hU1,hU1n⟩ := hgrad (d.jets s) hjp
  let U2 := KAK.q2.q2w (d.jets s)
  have hU2n : ‖U2‖ ≤ d.normBound :=
    (KAK.q2.qaJ (d.jets s)).trans (d.jet_norm s)
  let f3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)))
  have hf3 : Continuous f3 := by
    exact ((((hB₀.add s.smooth).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  obtain ⟨U3,eU3,hU3n⟩ := qvj d.exponent_pos.le hM.le
    (fun x : {x | r x ≤ 0} => f3 x) (hf3.comp continuous_subtype_val)
    (fun x => (hthird s).1 x x.property)
    (fun x y => (hthird s).2 x x.property y y.property)
  refine ⟨U1,U2,U3,?_,?_,?_,?_,?_,eU3⟩
  · exact (hU1n.trans (mul_le_mul_of_nonneg_left (d.jet_norm s) hC.le)).trans h1R
  · exact hU2n.trans h2R
  · exact hU3n.trans h3R
  · intro x
    rw [hU1]
    exact d.jet_first s x
  · exact d.jet_second s
end KAG
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAG
open KAI KAC
theorem qoC {n : ℕ}
    {B₀ r : q0 n 4 → ℝ} (hB₀ : ContDiff ℝ ∞ B₀) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (q7o B₀ r) := by
  exact (KAC.qhg n ∞).comp
    (KAB.qqM KAI.q3 (hB₀.add hr))
end KAG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace KAF
open KAK KAD
def qvV {X F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F]
    (α : ℝ) (f : X → F) (x₀ : X) : Prop :=
  ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
    ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α
local instance qq7010 (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq7011 (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq7012 (m : ℕ) : NormedAddCommGroup (KAD.q8l m) := inferInstance
local instance qq7013 (m : ℕ) : NormedSpace ℝ (KAD.q8l m) := inferInstance
local instance qq7014 (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
local instance qq7015 (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
end KAF
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace KAF
open KAD KAK KAG
theorem qvV.congr {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {α : ℝ} {f g : E → F} {x₀ : E}
    (hf : qvV α f x₀) (hfg : f =ᶠ[𝓝 x₀] g) :
    qvV α g x₀ := by
  obtain ⟨r, hr, C, hC, hh⟩ := hf
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp hfg
  refine ⟨min r s, lt_min hr hs, C, hC, ?_⟩
  intro x hx y hy
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  rw [← he (lt_of_lt_of_le hx' (min_le_right _ _)),
    ← he (lt_of_lt_of_le hy' (min_le_right _ _))]
  exact hh x (lt_of_lt_of_le hx' (min_le_left _ _)) y
    (lt_of_lt_of_le hy' (min_le_left _ _))
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAG
open KAI KAF KAE KAC KAB
local instance qq7020 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7021 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7022 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7023 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]
def qa5 (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j *
    (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (fderiv ℝ T x (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
        (fderiv ℝ T x (EuclideanSpace.single i 1)) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
def qcf (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  qa5 A u T x -
    q3f (fun y i j => KAE.qh (fun z => A z i j) T y) u x
end Indexed
def qgO {n : ℕ} (u f : q0 n 4 → ℝ)
    (T : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  KAE.qh f T x +
    qa5 (fun y => q1d (q4 KAI.q3 u y)) u T x
def qdM {n : ℕ} (u f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  KAE.qh (qgO u f T) S x +
    qcf (fun y => q1d (q4 KAI.q3 u y))
      (KAE.qh u T) S x
end KAG
end
end
section
noncomputable section
open scoped BoundedContinuousFunction
namespace KAK.q1
variable {X E F G : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
def pair (a : q1 X E α) (b : q1 X F α) : q1 X (E × F) α :=
  q1.map (ContinuousLinearMap.inl ℝ E F) a + q1.map (ContinuousLinearMap.inr ℝ E F) b
@[simp] theorem qgP (a : q1 X E α) (b : q1 X F α) (x : X) :
    q1.value (q1.pair a b) x = (q1.value a x, q1.value b x) := by
  simp [q1.pair]
theorem qq5448 (hα : 0 ≤ α) (a : q1 X E α) (b : q1 X F α) :
    ‖q1.pair a b‖ ≤ max ‖a‖ ‖b‖ := by
  apply q1.q4S hα (le_trans (norm_nonneg a) (le_max_left _ _))
  · intro x
    rw [q1.qgP, Prod.norm_def]
    exact max_le_max (q1.q1r a x) (q1.q1r b x)
  · intro x y
    rw [q1.qgP, q1.qgP, Prod.norm_def]
    apply max_le
    · exact (q1.norm_sub_le a x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · exact (q1.norm_sub_le b x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
theorem q7x (hα : 0 ≤ α) {a : q1 X E α} {b : q1 X F α}
    {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖q1.pair a b‖ ≤ R :=
  (q1.qq5448 hα a b).trans (max_le ha hb)
local instance qq7024 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq7025 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
theorem qf1 (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R)
    (a : q1 X (E →L[ℝ] F) α) (v : q1 X E α)
    (ha : ‖a‖ ≤ R) (hv : ‖v‖ ≤ R) : ‖q1.action hα a v‖ ≤ 2 * R ^ 2 := by
  calc
    _ ≤ 2 * ‖a‖ * ‖v‖ := q1.q4T hα a v
    _ ≤ 2 * R * R := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
      hv (norm_nonneg _) (by positivity)
    _ = _ := by ring
end KAK.q1
end
end
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace KAG
open KAI KAF KAE KAK
private theorem qq5449
    {V A B C D F G H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : V → A} {b : V → B} {c : V → C} {d : V → D}
    {f : V → F} {g : V → G} {h : V → H}
    {a' : V →L[ℝ] A} {b' : V →L[ℝ] B} {c' : V →L[ℝ] C} {d' : V →L[ℝ] D}
    {f' : V →L[ℝ] F} {g' : V →L[ℝ] G} {h' : V →L[ℝ] H} {x : V}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) (hc : HasFDerivAt c c' x)
    (hd : HasFDerivAt d d' x) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => (((a y, b y), (c y, d y)), ((f y, g y), h y)))
      (((a'.prod b').prod (c'.prod d')).prod ((f'.prod g').prod h')) x :=
  ((ha.prodMk hb).prodMk (hc.prodMk hd)).prodMk ((hf.prodMk hg).prodMk hh)
local instance qq7026 (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq7027 (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq7028 (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    AddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq7029 (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Module ℝ (E →L[ℝ] F) := inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq7030 : AddCommGroup (EuclideanSpace ℝ I) := inferInstance
local instance qq7031 : Module ℝ (EuclideanSpace ℝ I) := inferInstance
local instance qq7032 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7033 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7034 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7035 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7036 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7037 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7038 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7039 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7040 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7041 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7042 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7043 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7044 : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7045 : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7046 : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7047 : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7048 :
    AddCommMonoid ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
local instance qq7049 :
    AddCommMonoid ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance
local instance qq7050 :
    NormedAddCommGroup ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
local instance qq7051 :
    NormedSpace ℝ ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
local instance qq7052 :
    NormedAddCommGroup ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance
local instance qq7053 :
    NormedSpace ℝ ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance
abbrev q4Y (I : Type*) [Fintype I] :=
  ((Matrix I I ℝ × (EuclideanSpace ℝ I →L[ℝ] ℝ)) ×
    ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) × EuclideanSpace ℝ I)) ×
    (((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) ×
      (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)) ×
      (EuclideanSpace ℝ I →L[ℝ] ℝ))
local instance qq7054 : NormedAddCommGroup (q4Y I) := inferInstance
local instance qq7055 : NormedSpace ℝ (q4Y I) := inferInstance
def qf2 (z : q4Y I) : ℝ :=
  z.2.2 z.1.2.2 + ∑ i : I, ∑ j : I, z.1.1.1 i j *
    (z.1.2.1 (EuclideanSpace.single i 1) (z.2.1.1 (EuclideanSpace.single j 1)) +
      z.1.2.1 (EuclideanSpace.single j 1) (z.2.1.1 (EuclideanSpace.single i 1)) +
      z.1.1.2 (z.2.1.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
theorem qKZ (k : WithTop ℕ∞) :
    ContDiff ℝ k (qf2 (I := I)) := by
  unfold qf2
  fun_prop
def qa6 (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ) (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) :
    q4Y I :=
  (((A x, fderiv ℝ u x), (fderiv ℝ (fderiv ℝ u) x, T x)),
    ((fderiv ℝ T x, fderiv ℝ (fderiv ℝ T) x), fderiv ℝ f x))
@[simp] theorem qq7056 (A : (EuclideanSpace ℝ I) → Matrix I I ℝ)
    (u f : (EuclideanSpace ℝ I) → ℝ) (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) :
    qf2 (qa6 A u f T x) =
      KAE.qh f T x + qa5 A u T x := rfl
def qkh (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) : (EuclideanSpace ℝ I) →L[ℝ] q4Y I :=
  (((fderiv ℝ A x).prod (fderiv ℝ (fderiv ℝ u) x)).prod
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).prod (fderiv ℝ T x))).prod
      (((fderiv ℝ (fderiv ℝ T) x).prod (fderiv ℝ (fderiv ℝ (fderiv ℝ T)) x)).prod
        (fderiv ℝ (fderiv ℝ f) x))
omit [DecidableEq I] in
theorem qq5450 (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    HasFDerivAt (qa6 A u f T) (qkh A u f T x) x := by
  have hu1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hu2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu1.fderiv_right (by norm_num)
  have hT1 : ContDiff ℝ 2 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hT2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ T)) := hT1.fderiv_right (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact qq5449 (hA.differentiable one_ne_zero x).hasFDerivAt
    (hu1.differentiable (by norm_num) x).hasFDerivAt
    (hu2.differentiable one_ne_zero x).hasFDerivAt
    (hT.differentiable (by norm_num) x).hasFDerivAt
    (hT1.differentiable (by norm_num) x).hasFDerivAt
    (hT2.differentiable one_ne_zero x).hasFDerivAt
    (hf1.differentiable one_ne_zero x).hasFDerivAt
theorem qq5451 (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    KAE.qh (fun y => KAE.qh f T y + qa5 A u T y) S x =
      fderiv ℝ qf2 (qa6 A u f T x)
        (qkh A u f T x (S x)) := by
  have h := ((qKZ (I := I) 1).differentiable one_ne_zero
    (qa6 A u f T x)).hasFDerivAt.comp x
      (qq5450 A u f T hA hu hf hT x)
  exact congrArg (fun L : (EuclideanSpace ℝ I) →L[ℝ] ℝ => L (S x)) h.fderiv
end KAG
end
end
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace KAG
open KAI KAF KAE KAK KAC KAB
local instance qq7057 (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq7058 (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance qq7059 : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance qq7060 : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance qq7061 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7062 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7063 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7064 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7065 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7066 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7067 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7068 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7069 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7070 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7071 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7072 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7073 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance qq7074 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance qq7075 : NormedAddCommGroup (q4Y I) := by
  unfold q4Y
  infer_instance
local instance qq7076 : NormedSpace ℝ (q4Y I) := by
  unfold q4Y
  infer_instance
local instance qq7077 : NormedAddCommGroup (q4Y I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
local instance qq7078 : NormedSpace ℝ (q4Y I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedSpace
def qL0 (z : q4Y I) (v : (EuclideanSpace ℝ I)) : ℝ :=
  z.1.1.2 (z.2.1.1 v) + z.1.2.1 v z.1.2.2
def qgQ (z : q4Y I) (U : (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ)
    (v w : (EuclideanSpace ℝ I)) : ℝ :=
  U v w z.1.2.2 + z.1.2.1 v (z.2.1.1 w) + z.1.2.1 w (z.2.1.1 v) +
    z.1.1.2 (z.2.1.2 v w)
abbrev SecondFieldRestJet (I : Type*) [Fintype I] :=
  ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ I →L[ℝ] Matrix I I ℝ)) ×
    (EuclideanSpace ℝ I × ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) ×
      (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)))
local instance qq7079 : NormedAddCommGroup (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance qq7080 : NormedSpace ℝ (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
def qgR (z : q4Y I) (q : SecondFieldRestJet I) : ℝ :=
  (∑ i : I, ∑ j : I, z.1.1.1 i j *
    (qgQ z q.1.1 (EuclideanSpace.single i 1)
        (q.2.2.1 (EuclideanSpace.single j 1)) +
      qgQ z q.1.1 (EuclideanSpace.single j 1)
        (q.2.2.1 (EuclideanSpace.single i 1)) +
      qL0 z (q.2.2.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) -
    ∑ i : I, ∑ j : I, (q.1.2 q.2.1) i j *
      qgQ z q.1.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem qq5452 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → q4Y I} {q : V → SecondFieldRestJet I}
    (hz : ContDiff ℝ k z) (hq : ContDiff ℝ k q) :
    ContDiff ℝ k (fun x => qgR (z x) (q x)) := by
  unfold qgR qgQ qL0
  fun_prop
abbrev q81 (I : Type*) [Fintype I] :=
  (q4Y I × q4Y I) × SecondFieldRestJet I
local instance qq7081 : NormedAddCommGroup (q81 I) := inferInstance
local instance qq7082 : NormedSpace ℝ (q81 I) := inferInstance
def qgS (z : q81 I) : ℝ :=
  fderiv ℝ qf2 z.1.1 z.1.2 + qgR z.1.1 z.2
theorem qq5453 (k : WithTop ℕ∞) :
    ContDiff ℝ k (qgS (I := I)) := by
  have hD : ContDiff ℝ k (fderiv ℝ (qf2 (I := I))) :=
    (qKZ (I := I) (k + 1)).fderiv_right (m := k) le_rfl
  unfold qgS
  apply ContDiff.add
  · exact (hD.comp (contDiff_fst.comp contDiff_fst)).clm_apply
      (contDiff_snd.comp contDiff_fst)
  · exact qq5452 (contDiff_fst.comp contDiff_fst) contDiff_snd
def qoE (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u : (EuclideanSpace ℝ I) → ℝ) (S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I))
    (x : (EuclideanSpace ℝ I)) : SecondFieldRestJet I :=
  ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x, fderiv ℝ A x),
    (S x, (fderiv ℝ S x, fderiv ℝ (fderiv ℝ S) x)))
theorem qq5454 (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hT : ContDiff ℝ 2 T) (x : (EuclideanSpace ℝ I)) :
    qgR (qa6 A u f T x) (qoE A u S x) =
      qcf A (KAE.qh u T) S x := by
  have hAe (i j : I) :
      fderiv ℝ (fun y => A y i j) x (S x) = (fderiv ℝ A x (S x)) i j := by
    rw [fderiv_apply ((contDiff_pi.mp hA i).differentiable one_ne_zero x) j,
      fderiv_apply (hA.differentiable one_ne_zero x) i]
    rfl
  unfold qgR qcf qa5
    q3f
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [KAE.qgq hu hT, KAE.qgq hu hT]
    have h1 := KAE.qu8 (hu.of_le (by norm_num))
      (hT.differentiable (by norm_num))
      (fderiv ℝ (fderiv ℝ S) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x
    exact congrArg (fun z => A x i j *
      (qgQ (qa6 A u f T x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) (EuclideanSpace.single i 1)
        (fderiv ℝ S x (EuclideanSpace.single j 1)) +
      qgQ (qa6 A u f T x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) (EuclideanSpace.single j 1)
        (fderiv ℝ S x (EuclideanSpace.single i 1)) + z)) h1.symm
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [KAE.qgq hu hT]
    change (fderiv ℝ A x (S x)) i j * _ = fderiv ℝ (fun y => A y i j) x (S x) * _
    rw [hAe]
    rfl
def qgT (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) : q81 I :=
  ((qa6 A u f T x, qkh A u f T x (S x)),
    qoE A u S x)
theorem qq5455 (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    qgS (qgT A u f T S x) =
      KAE.qh (fun y => KAE.qh f T y + qa5 A u T y) S x +
        qcf A (KAE.qh u T) S x := by
  change fderiv ℝ qf2 (qa6 A u f T x)
    (qkh A u f T x (S x)) +
    qgR (qa6 A u f T x) (qoE A u S x) = _
  rw [← qq5451 A u f T S hA hu hf hT,
    qq5454 A u f T S hA hu (hT.of_le (by norm_num))]
theorem qq5456 {n : ℕ}
    (u f : q0 n 4 → ℝ) (T S : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T)
    (x : q0 n 4) :
    qdM u f T S x = qgS
      (qgT (fun y => q1d (q4 KAI.q3 u y))
        u f T S x) := by
  exact (qq5455 _ u f T S
    ((qdB n 1).comp (KAB.q9g KAI.q3 hu))
    hu hf hT x).symm
end KAG
end
end
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace KAG
open KAK KAK.q1
variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
local instance qq7083 : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance qq7084 : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance qq5457 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq5458 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq5459 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq5460 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq5461 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq5462 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq5463 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq5464 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq5465 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq5466 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq5467 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq5468 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7085 : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance qq7086 : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance qq7087 : NormedAddCommGroup (q4Y I) := by
  unfold q4Y
  infer_instance
local instance qq7088 : NormedSpace ℝ (q4Y I) := by
  unfold q4Y
  infer_instance
local instance qq7089 : NormedAddCommGroup (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance qq7090 : NormedSpace ℝ (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance qq5469 : NormedAddCommGroup (q81 I) := inferInstance
local instance qq5470 : NormedSpace ℝ (q81 I) := inferInstance
local instance qq7091 : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7092 : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7093 : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance qq7094 : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7095 : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance qq7096 : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance qq7097 : ProperSpace (q4Y I) := by
  unfold q4Y
  infer_instance
local instance qq7098 : ProperSpace (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance qq5471 : ProperSpace (q81 I) := inferInstance
def qoF
    (A : KAK.q1 X (Matrix I I ℝ) α) (U1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (T0 : KAK.q1 X (EuclideanSpace ℝ I) α)
    (T1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (T2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) : KAK.q1 X (q4Y I) α :=
  KAK.q1.pair (KAK.q1.pair (KAK.q1.pair A U1) (KAK.q1.pair U2 T0)) (KAK.q1.pair (KAK.q1.pair T1 T2) F1)
omit [DecidableEq I] in
theorem qL1 (hα : 0 ≤ α) {R : ℝ}
    (A : KAK.q1 X (Matrix I I ℝ) α) (U1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (T0 : KAK.q1 X (EuclideanSpace ℝ I) α)
    (T1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (T2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hA : ‖A‖ ≤ R) (hU1 : ‖U1‖ ≤ R) (hU2 : ‖U2‖ ≤ R) (hT0 : ‖T0‖ ≤ R)
    (hT1 : ‖T1‖ ≤ R) (hT2 : ‖T2‖ ≤ R) (hF1 : ‖F1‖ ≤ R) :
    ‖qoF A U1 U2 T0 T1 T2 F1‖ ≤ R :=
  KAK.q1.q7x hα
    (KAK.q1.q7x hα (KAK.q1.q7x hα hA hU1) (KAK.q1.q7x hα hU2 hT0))
    (KAK.q1.q7x hα (KAK.q1.q7x hα hT1 hT2) hF1)
def qoG (hα : 0 ≤ α)
    (A : KAK.q1 X (Matrix I I ℝ) α) (DA : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : KAK.q1 X (EuclideanSpace ℝ I) α) (T1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : KAK.q1 X (EuclideanSpace ℝ I) α) (S1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :
    KAK.q1 X (q81 I) α :=
  KAK.q1.pair (KAK.q1.pair (qoF A U1 U2 T0 T1 T2 F1)
    (qoF (KAK.q1.action hα DA S0) (KAK.q1.action hα U2 S0) (KAK.q1.action hα U3 S0)
      (KAK.q1.action hα T1 S0) (KAK.q1.action hα T2 S0) (KAK.q1.action hα T3 S0) (KAK.q1.action hα F2 S0)))
    (KAK.q1.pair (KAK.q1.pair U3 DA) (KAK.q1.pair S0 (KAK.q1.pair S1 S2)))
omit [DecidableEq I] in
theorem qq5472 (hα : 0 ≤ α) {R : ℝ} (hR : 1 ≤ R)
    (A : KAK.q1 X (Matrix I I ℝ) α) (DA : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : KAK.q1 X (EuclideanSpace ℝ I) α) (T1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : KAK.q1 X (EuclideanSpace ℝ I) α) (S1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hA : ‖A‖ ≤ R) (hDA : ‖DA‖ ≤ R) (hU1 : ‖U1‖ ≤ R) (hU2 : ‖U2‖ ≤ R)
    (hU3 : ‖U3‖ ≤ R) (hT0 : ‖T0‖ ≤ R) (hT1 : ‖T1‖ ≤ R) (hT2 : ‖T2‖ ≤ R)
    (hT3 : ‖T3‖ ≤ R) (hS0 : ‖S0‖ ≤ R) (hS1 : ‖S1‖ ≤ R) (hS2 : ‖S2‖ ≤ R)
    (hF1 : ‖F1‖ ≤ R) (hF2 : ‖F2‖ ≤ R) :
    ‖qoG hα A DA U1 U2 U3 T0 T1 T2 T3 S0 S1 S2 F1 F2‖ ≤ 2 * R ^ 2 := by
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR
  have hRR : R ≤ 2 * R ^ 2 := by nlinarith
  apply KAK.q1.q7x hα
  · apply KAK.q1.q7x hα
    · exact (qL1 hα A U1 U2 T0 T1 T2 F1
        hA hU1 hU2 hT0 hT1 hT2 hF1).trans hRR
    · have h1 := KAK.q1.qf1 hα hR0 DA S0 hDA hS0
      have h2 := KAK.q1.qf1 hα hR0 U2 S0 hU2 hS0
      have h3 := KAK.q1.qf1 hα hR0 U3 S0 hU3 hS0
      have h4 := KAK.q1.qf1 hα hR0 T1 S0 hT1 hS0
      have h5 := KAK.q1.qf1 hα hR0 T2 S0 hT2 hS0
      have h6 := KAK.q1.qf1 hα hR0 T3 S0 hT3 hS0
      have h7 := KAK.q1.qf1 hα hR0 F2 S0 hF2 hS0
      exact qL1 hα (KAK.q1.action hα DA S0) (KAK.q1.action hα U2 S0)
        (KAK.q1.action hα U3 S0) (KAK.q1.action hα T1 S0) (KAK.q1.action hα T2 S0) (KAK.q1.action hα T3 S0)
        (KAK.q1.action hα F2 S0) h1 h2 h3 h4 h5 h6 h7
  · exact (KAK.q1.q7x hα (KAK.q1.q7x hα hU3 hDA)
      (KAK.q1.q7x hα hS0 (KAK.q1.q7x hα hS1 hS2))).trans hRR
theorem qq5473 (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : KAK.q1 X (q81 I) α, ‖J‖ ≤ R →
      ∃ F : KAK.q1 X ℝ α,
        (∀ x, KAK.q1.value F x = qgS (KAK.q1.value J x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := @KAK.q1.qdg X (q81 I) ℝ
    _ qq5469 qq5470 qq5471 _ _ α
    (qgS (I := I)) (qq5453 (I := I) 1) hα R hR
  refine ⟨C * (1 + R), by positivity, ?_⟩
  intro J hJ
  obtain ⟨F, hF, hFn⟩ := hbound J hJ
  exact ⟨F, hF, hFn.trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩
end KAG
end
end
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace KAG
open KAI KAF KAK KAK.q1
variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
local instance acsourceBoundMatrixValueGroup {I : Type} [Fintype I] : NormedAddCommGroup (Matrix I I ℝ) := qq7083
local instance acsourceBoundMatrixValueSpace {I : Type} [Fintype I] : NormedSpace ℝ (Matrix I I ℝ) := qq7084
local instance acsourceBoundScalar1Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5457
local instance acsourceBoundScalar1Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5458
local instance acsourceBoundScalar2Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5459
local instance acsourceBoundScalar2Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5460
local instance acsourceBoundScalar3Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5461
local instance acsourceBoundScalar3Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5462
local instance acsourceBoundVector1Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5463
local instance acsourceBoundVector1Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5464
local instance acsourceBoundVector2Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5465
local instance acsourceBoundVector2Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5466
local instance acsourceBoundVector3Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5467
local instance acsourceBoundVector3Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5468
local instance acsourceBoundMatrixGroup {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) := qq7085
local instance acsourceBoundMatrixSpace {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) := qq7086
local instance acsourceBoundFirstGroup {I : Type} [Fintype I] : NormedAddCommGroup (q4Y I) := qq7087
local instance acsourceBoundFirstSpace {I : Type} [Fintype I] : NormedSpace ℝ (q4Y I) := qq7088
local instance acsourceBoundRestGroup {I : Type} [Fintype I] : NormedAddCommGroup (SecondFieldRestJet I) := qq7089
local instance acsourceBoundRestSpace {I : Type} [Fintype I] : NormedSpace ℝ (SecondFieldRestJet I) := qq7090
local instance acsourceBoundFullGroup {I : Type} [Fintype I] : NormedAddCommGroup (q81 I) := qq5469
local instance acsourceBoundFullSpace {I : Type} [Fintype I] : NormedSpace ℝ (q81 I) := qq5470
omit [DecidableEq I] in
theorem qq5474 (hα : 0 ≤ α)
    (A : KAK.q1 X (Matrix I I ℝ) α) (DA : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : KAK.q1 X (EuclideanSpace ℝ I) α) (T1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : KAK.q1 X (EuclideanSpace ℝ I) α) (S1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : KAK.q1 X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ) (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : X) (y : (EuclideanSpace ℝ I))
    (hA : KAK.q1.value A x = a y) (hDA : KAK.q1.value DA x = fderiv ℝ a y)
    (hU1 : KAK.q1.value U1 x = fderiv ℝ u y) (hU2 : KAK.q1.value U2 x = fderiv ℝ (fderiv ℝ u) y)
    (hU3 : KAK.q1.value U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y)
    (hT0 : KAK.q1.value T0 x = T y) (hT1 : KAK.q1.value T1 x = fderiv ℝ T y)
    (hT2 : KAK.q1.value T2 x = fderiv ℝ (fderiv ℝ T) y)
    (hT3 : KAK.q1.value T3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ T)) y)
    (hS0 : KAK.q1.value S0 x = S y) (hS1 : KAK.q1.value S1 x = fderiv ℝ S y)
    (hS2 : KAK.q1.value S2 x = fderiv ℝ (fderiv ℝ S) y)
    (hF1 : KAK.q1.value F1 x = fderiv ℝ f y) (hF2 : KAK.q1.value F2 x = fderiv ℝ (fderiv ℝ f) y) :
    KAK.q1.value (F := q81 I)
      (qoG (I := I) (X := X) hα A DA U1 U2 U3 T0 T1 T2 T3 S0 S1 S2 F1 F2) x =
      qgT a u f T S y := by
  have he : KAK.q1.value (KAK.q1.action hα DA S0) x = (fderiv ℝ a y) (S y) := by
    change (KAK.q1.value DA x) (KAK.q1.value S0 x) = _
    rw [hDA,hS0]
  simp only [qoG, qoF, KAK.q1.qgP, KAK.q1.qCD,
    he, hA, hDA, hU1, hU2, hU3, hT0, hT1, hT2, hT3, hS0, hS1, hS2, hF1, hF2,
    qgT, qa6, qkh, qoE,
    ContinuousLinearMap.prod_apply]
theorem qq5475 {n : ℕ}
    (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u f : q0 n 4 → ℝ)
        (T S : q0 n 4 → q0 n 4),
        ContDiff ℝ 3 u → ContDiff ℝ 2 f → ContDiff ℝ 3 T →
        ∀ (ι : X → q0 n 4)
          (J : KAK.q1 X (q81 (Fin n × Fin 4)) α), ‖J‖ ≤ R →
          (∀ x, KAK.q1.value J x = qgT
            (fun y => q1d (q4 KAI.q3 u y))
              u f T S (ι x)) →
          ∃ F : KAK.q1 X ℝ α,
            (∀ x, KAK.q1.value F x = qdM u f T S (ι x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := qq5473
    (I := Fin n × Fin 4) (X := X) hα hR
  refine ⟨C, hC, ?_⟩
  intro u f T S hu hf hT ι J hJ hval
  obtain ⟨F, hF, hFn⟩ := hbound J hJ
  refine ⟨F, ?_, hFn⟩
  intro x
  rw [hF x, hval x, ← qq5456 u f T S hu hf hT]
end KAG
end
end
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace KAG
open KAI KAF KAK KAK.q1
local instance qq7099 (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq7100 (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance
variable {n : ℕ}
local instance qq7101 :
    NormedAddCommGroup (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ))
local instance qq7102 :
    NormedSpace ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ))
local instance qq7103 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7104 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7105 : NormedAddCommGroup (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := inferInstance
local instance qq7106 : NormedSpace ℝ (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := inferInstance
local instance qq7107 : NormedAddCommGroup (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := inferInstance
local instance qq7108 : NormedSpace ℝ (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := inferInstance
local instance qq7109 :
    NormedAddCommGroup ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((q0 n 4) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance qq7110 :
    NormedSpace ℝ ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((q0 n 4) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance qq7111 :
    NormedAddCommGroup ((((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance qq7112 :
    NormedSpace ℝ ((((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
def qgU (H : (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ))) : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  q1d (q1P KAI.q3 H)
theorem qoH (k : WithTop ℕ∞) :
    ContDiff ℝ k (qgU (n := n)) :=
  (qdB n k).comp (q1P (m := n) KAI.q3).contDiff
@[simp] theorem qq5476 (u : (q0 n 4) → ℝ) (x : (q0 n 4)) :
    qgU (fderiv ℝ (fderiv ℝ u) x) =
      q1d (q4 KAI.q3 u x) := rfl
def qvW (q : (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) × (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ))) :
    (q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  (fderiv ℝ qgU q.1).comp q.2
theorem qq5477 (k : WithTop ℕ∞) :
    ContDiff ℝ k (qvW (n := n)) := by
  have hd : ContDiff ℝ k (fderiv ℝ (qgU (n := n))) :=
    (qoH ⊤).fderiv_right (by simp)
  exact (hd.comp contDiff_fst).clm_comp contDiff_snd
theorem qq5478 (u : (q0 n 4) → ℝ) (hu : ContDiff ℝ 3 u) (x : (q0 n 4)) :
    qvW
      (fderiv ℝ (fderiv ℝ u) x, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) =
        fderiv ℝ (fun y => q1d (q4 KAI.q3 u y)) x := by
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  exact (((qoH (n := n) 1).differentiable one_ne_zero _).hasFDerivAt.comp x
    (hH.differentiable one_ne_zero x).hasFDerivAt).fderiv.symm
theorem qq5479 {X : Type*} [MetricSpace X]
    {α R : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U2 : KAK.q1 X (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) α) (U3 : KAK.q1 X (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) α),
      ‖U2‖ ≤ R → ‖U3‖ ≤ R →
      ∃ (A : KAK.q1 X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : KAK.q1 X ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, KAK.q1.value A x = qgU (KAK.q1.value U2 x)) ∧
        (∀ x, KAK.q1.value DA x = qvW (KAK.q1.value U2 x, KAK.q1.value U3 x)) ∧
        ‖A‖ ≤ C ∧ ‖DA‖ ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := KAK.q1.qdg (X := X)
    (qoH (n := n) 1) hα hR
  obtain ⟨C2, hC2, h2⟩ := KAK.q1.qdg (X := X)
    (qq5477 (n := n) 1) hα hR
  refine ⟨(C1 + C2) * (1 + R), by positivity, ?_⟩
  intro U2 U3 hU2 hU3
  obtain ⟨A, hA, hAn⟩ := h1 U2 hU2
  obtain ⟨DA, hDA, hDAn⟩ := h2 (KAK.q1.pair U2 U3) (KAK.q1.q7x hα hU2 hU3)
  refine ⟨A, DA, hA, ?_, ?_, ?_⟩
  · intro x
    simpa only [KAK.q1.qgP] using hDA x
  · exact hAn.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  · apply hDAn.trans
    exact mul_le_mul (by linarith) (by linarith [KAK.q1.q7x hα hU2 hU3])
      (by positivity) (by positivity)
end KAG
end
end
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace KAG
open KAI KAF KAK KAK.q1
variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local instance ajcoefficientJetMatrixValueGroup :
    NormedAddCommGroup (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := qq7101
local instance ajcoefficientJetMatrixValueSpace :
    NormedSpace ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := qq7102
local instance ajcoefficientJetFirstGroup : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := qq7103
local instance ajcoefficientJetFirstSpace : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := qq7104
local instance ajcoefficientJetSecondGroup : NormedAddCommGroup (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := qq7105
local instance ajcoefficientJetSecondSpace : NormedSpace ℝ (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := qq7106
local instance ajcoefficientJetThirdGroup : NormedAddCommGroup (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := qq7107
local instance ajcoefficientJetThirdSpace : NormedSpace ℝ (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := qq7108
local instance ajcoefficientJetMatrixGroup :
    NormedAddCommGroup ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := qq7109
local instance ajcoefficientJetMatrixSpace :
    NormedSpace ℝ ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := qq7110
local instance ajcoefficientJetDerivativeGroup :
    NormedAddCommGroup ((((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := qq7111
local instance ajcoefficientJetDerivativeSpace :
    NormedSpace ℝ ((((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := qq7112
theorem qq5480 {R : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : (q0 n 4) → ℝ), ContDiff ℝ 3 u → ∀ (ι : X → (q0 n 4))
      (U2 : KAK.q1 X ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) α)
      (U3 : KAK.q1 X ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) α),
      ‖U2‖ ≤ R → ‖U3‖ ≤ R →
      (∀ x, KAK.q1.value U2 x = fderiv ℝ (fderiv ℝ u) (ι x)) →
      (∀ x, KAK.q1.value U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (ι x)) →
      ∃ (A : KAK.q1 X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : KAK.q1 X ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, KAK.q1.value A x = q1d (q4 KAI.q3 u (ι x))) ∧
        (∀ x, KAK.q1.value DA x = fderiv ℝ
          (fun y => q1d (q4 KAI.q3 u y)) (ι x)) ∧
        ‖A‖ ≤ C ∧ ‖DA‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := qq5479 (n := n) (X := X) hα hR
  refine ⟨C,hC,?_⟩
  intro u hu ι U2 U3 hU2 hU3 eU2 eU3
  obtain ⟨A,DA,eA,eDA,nA,nDA⟩ := hbound U2 U3 hU2 hU3
  refine ⟨A,DA,?_,?_,nA,nDA⟩
  · intro x
    rw [eA x,eU2 x,qq5476]
  · intro x
    rw [eDA x,eU2 x,eU3 x,qq5478 u hu]
end KAG
end
end
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace KAG
open KAI KAF KAK KAK.q1
variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local instance unsourceBoundMatrixValueGroup {I : Type} [Fintype I] : NormedAddCommGroup (Matrix I I ℝ) := qq7083
local instance unsourceBoundMatrixValueSpace {I : Type} [Fintype I] : NormedSpace ℝ (Matrix I I ℝ) := qq7084
local instance unsourceBoundScalar1Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5457
local instance unsourceBoundScalar1Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5458
local instance unsourceBoundScalar2Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5459
local instance unsourceBoundScalar2Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5460
local instance unsourceBoundScalar3Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5461
local instance unsourceBoundScalar3Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := qq5462
local instance unsourceBoundVector1Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5463
local instance unsourceBoundVector1Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5464
local instance unsourceBoundVector2Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5465
local instance unsourceBoundVector2Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5466
local instance unsourceBoundVector3Group {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5467
local instance unsourceBoundVector3Space {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := qq5468
local instance unsourceBoundMatrixGroup {I : Type} [Fintype I] : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) := qq7085
local instance unsourceBoundMatrixSpace {I : Type} [Fintype I] : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) := qq7086
local instance unsourceBoundFirstGroup {I : Type} [Fintype I] : NormedAddCommGroup (q4Y I) := qq7087
local instance unsourceBoundFirstSpace {I : Type} [Fintype I] : NormedSpace ℝ (q4Y I) := qq7088
local instance unsourceBoundRestGroup {I : Type} [Fintype I] : NormedAddCommGroup (SecondFieldRestJet I) := qq7089
local instance unsourceBoundRestSpace {I : Type} [Fintype I] : NormedSpace ℝ (SecondFieldRestJet I) := qq7090
local instance unsourceBoundFullGroup {I : Type} [Fintype I] : NormedAddCommGroup (q81 I) := qq5469
local instance unsourceBoundFullSpace {I : Type} [Fintype I] : NormedSpace ℝ (q81 I) := qq5470
local instance suG1 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := qq5457
local instance suS1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := qq5458
local instance suG2 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := qq5459
local instance suS2 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := qq5460
local instance suG3 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := qq5461
local instance suS3 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := qq5462
local instance suV1 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4)) := qq5463
local instance suW1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4)) := qq5464
local instance suV2 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := qq5465
local instance suW2 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := qq5466
local instance suV3 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := qq5467
local instance suW3 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := qq5468
structure q8s (n : ℕ) (X : Type) [MetricSpace X] (α : ℝ) where
  U1 : KAK.q1 X (q0 n 4 →L[ℝ] ℝ) α
  U2 : KAK.q1 X (q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ) α
  U3 : KAK.q1 X (q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ) α
  T0 : KAK.q1 X (q0 n 4) α
  T1 : KAK.q1 X (q0 n 4 →L[ℝ] q0 n 4) α
  T2 : KAK.q1 X (q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] q0 n 4) α
  T3 : KAK.q1 X (q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] q0 n 4) α
  S0 : KAK.q1 X (q0 n 4) α
  S1 : KAK.q1 X (q0 n 4 →L[ℝ] q0 n 4) α
  S2 : KAK.q1 X (q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] q0 n 4) α
  F1 : KAK.q1 X (q0 n 4 →L[ℝ] ℝ) α
  F2 : KAK.q1 X (q0 n 4 →L[ℝ] q0 n 4 →L[ℝ] ℝ) α
def q8s.Bounded (a : q8s n X α) (R : ℝ) : Prop :=
  ‖a.U1‖ ≤ R ∧ ‖a.U2‖ ≤ R ∧ ‖a.U3‖ ≤ R ∧
  ‖a.T0‖ ≤ R ∧ ‖a.T1‖ ≤ R ∧ ‖a.T2‖ ≤ R ∧ ‖a.T3‖ ≤ R ∧
  ‖a.S0‖ ≤ R ∧ ‖a.S1‖ ≤ R ∧ ‖a.S2‖ ≤ R ∧ ‖a.F1‖ ≤ R ∧ ‖a.F2‖ ≤ R
def q8s.qL2 (a : q8s n X α)
    (u f : (q0 n 4) → ℝ) (T S : (q0 n 4) → (q0 n 4)) (ι : X → (q0 n 4)) : Prop :=
  (∀ x, KAK.q1.value a.U1 x = fderiv ℝ u (ι x)) ∧
  (∀ x, KAK.q1.value a.U2 x = fderiv ℝ (fderiv ℝ u) (ι x)) ∧
  (∀ x, KAK.q1.value a.U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (ι x)) ∧
  (∀ x, KAK.q1.value a.T0 x = T (ι x)) ∧ (∀ x, KAK.q1.value a.T1 x = fderiv ℝ T (ι x)) ∧
  (∀ x, KAK.q1.value a.T2 x = fderiv ℝ (fderiv ℝ T) (ι x)) ∧
  (∀ x, KAK.q1.value a.T3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ T)) (ι x)) ∧
  (∀ x, KAK.q1.value a.S0 x = S (ι x)) ∧ (∀ x, KAK.q1.value a.S1 x = fderiv ℝ S (ι x)) ∧
  (∀ x, KAK.q1.value a.S2 x = fderiv ℝ (fderiv ℝ S) (ι x)) ∧
  (∀ x, KAK.q1.value a.F1 x = fderiv ℝ f (ι x)) ∧
  (∀ x, KAK.q1.value a.F2 x = fderiv ℝ (fderiv ℝ f) (ι x))
theorem q8s.Bounded.mono {a : q8s n X α} {R Q : ℝ}
    (h : a.Bounded R) (hRQ : R ≤ Q) : a.Bounded Q := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact ⟨h1.trans hRQ,h2.trans hRQ,h3.trans hRQ,h4.trans hRQ,h5.trans hRQ,h6.trans hRQ,
    h7.trans hRQ,h8.trans hRQ,h9.trans hRQ,h10.trans hRQ,h11.trans hRQ,h12.trans hRQ⟩
def q8s.jet (a : q8s n X α) (hα : 0 ≤ α)
    (A : KAK.q1 X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : KAK.q1 X ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α) :
    KAK.q1 X (q81 (Fin n × Fin 4)) α :=
  qoG hα A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3 a.S0 a.S1 a.S2 a.F1 a.F2
theorem q8s.qq5481 (a : q8s n X α) (hα : 0 ≤ α)
    {Q : ℝ} (hQ : 1 ≤ Q) (ha : a.Bounded Q)
    (A : KAK.q1 X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : KAK.q1 X ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (hA : ‖A‖ ≤ Q) (hDA : ‖DA‖ ≤ Q) : ‖a.jet hα A DA‖ ≤ 2*Q^2 := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact qq5472 hα hQ A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3
    a.S0 a.S1 a.S2 a.F1 a.F2 hA hDA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
theorem q8s.qq5482 (a : q8s n X α) (hα : 0 ≤ α)
    (u f : (q0 n 4) → ℝ) (T S : (q0 n 4) → (q0 n 4)) (ι : X → (q0 n 4)) (ha : a.qL2 u f T S ι)
    (A : KAK.q1 X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : KAK.q1 X ((q0 n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (eA : ∀ x, KAK.q1.value A x = q1d (q4 KAI.q3 u (ι x)))
    (eDA : ∀ x, KAK.q1.value DA x = fderiv ℝ
      (fun y => q1d (q4 KAI.q3 u y)) (ι x)) (x : X) :
    KAK.q1.value (F := q81 (Fin n × Fin 4)) (a.jet hα A DA) x = qgT
      (fun y => q1d (q4 KAI.q3 u y)) u f T S (ι x) := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact qq5474 hα A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3
    a.S0 a.S1 a.S2 a.F1 a.F2 _ u f T S x (ι x)
    (eA x) (eDA x) (h1 x) (h2 x) (h3 x) (h4 x) (h5 x) (h6 x) (h7 x)
    (h8 x) (h9 x) (h10 x) (h11 x) (h12 x)
theorem qq5483 (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u f : (q0 n 4) → ℝ) (T S : (q0 n 4) → (q0 n 4)),
      ContDiff ℝ 3 u → ContDiff ℝ 2 f → ContDiff ℝ 3 T → ∀ (ι : X → (q0 n 4))
      (a : q8s n X α), a.Bounded R → a.qL2 u f T S ι →
      ∃ F : KAK.q1 X ℝ α,
        (∀ x, KAK.q1.value F x = qdM u f T S (ι x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨B,hB,hcoef⟩ := qq5480 (n := n) (X := X) hα hR
  let Q := 1 + R + B
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  have hRQ : R ≤ Q := by dsimp [Q]; linarith
  have hBQ : B ≤ Q := by dsimp [Q]; linarith
  obtain ⟨C,hC,hsource⟩ := qq5475 (n := n) (X := X)
    hα (show 0 ≤ 2 * Q^2 by positivity)
  refine ⟨C,hC,?_⟩
  intro u f T S hu hf hT ι a ha ea
  obtain ⟨A,DA,eA,eDA,hA,hDA⟩ :=
    hcoef u hu ι a.U2 a.U3 ha.2.1 ha.2.2.1 ea.2.1 ea.2.2.1
  exact hsource u f T S hu hf hT ι (a.jet hα A DA)
    (a.qq5481 hα hQ (ha.mono hRQ) A DA (hA.trans hBQ) (hDA.trans hBQ))
    (a.qq5482 hα u f T S ι ea A DA eA eDA)
end KAG
end
end
section
noncomputable section
open Set Module
namespace KAG
open KAK
variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq7113 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq7114 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq7115 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq7116 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq7117 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq7118 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem qL3
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 4 f) (hfp : q6 e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ R > 0,
      ∃ (V0 : KAK.q1 {x | r x ≤ 0} F α)
        (V1 : KAK.q1 {x | r x ≤ 0} (E →L[ℝ] F) α)
        (V2 : KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] F) α)
        (V3 : KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α),
        ‖V0‖ ≤ R ∧ ‖V1‖ ≤ R ∧ ‖V2‖ ≤ R ∧ ‖V3‖ ≤ R ∧
        (∀ x, KAK.q1.value V0 x = f x) ∧
        (∀ x, KAK.q1.value V1 x = fderiv ℝ f x) ∧
        (∀ x, KAK.q1.value V2 x = fderiv ℝ (fderiv ℝ f) x) ∧
        (∀ x, KAK.q1.value V3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) := by
  have h1 : ContDiff ℝ 3 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  have h3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) := h2.fderiv_right (by norm_num)
  obtain ⟨V0,hV0⟩ := q7l e b hK hr hrp hbounded f
    (hf.of_le (by norm_num)) hfp hα hα1
  obtain ⟨V1,hV1⟩ := q7l e b hK hr hrp hbounded _
    (h1.of_le (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨V2,hV2⟩ := q7l e b hK hr hrp hbounded _
    (h2.of_le (by norm_num)) hfp.fderiv.fderiv hα hα1
  obtain ⟨V3,hV3⟩ := q7l e b hK hr hrp hbounded _ h3
    hfp.fderiv.fderiv.fderiv hα hα1
  refine ⟨1+‖V0‖+‖V1‖+‖V2‖+‖V3‖,by positivity,V0,V1,V2,V3,?_,?_,?_,?_,hV0,hV1,hV2,hV3⟩
  all_goals linarith [norm_nonneg V0,norm_nonneg V1,norm_nonneg V2,norm_nonneg V3]
end KAG
end
end
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction
namespace KAG
open KAK KAK.q1 KAD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance qq7119 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7120 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7121 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7122 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5484 (f g : E → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (q1a f g t)) x =
      (1-t) • fderiv ℝ (fderiv ℝ f) x+t • fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (q1a f g t) =
      fun y => (1-t) • fderiv ℝ f y+t • fderiv ℝ g y :=
    funext (KAD.qk2 f g (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) t)
  rw [heq]
  exact ((((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.const_smul
    (1-t)).add (((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv
theorem qq5485 [ProperSpace E]
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f g : E → ℝ) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hfp : q6 e b f) (hgp : q6 e b g)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ H : KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α,
        (∀ x, KAK.q1.value H x = fderiv ℝ (fderiv ℝ (q1a f g t)) x) ∧ ‖H‖ ≤ C := by
  obtain ⟨H0,hH0⟩ := q7l e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ f)) ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hfp.fderiv.fderiv hα hα1
  obtain ⟨H1,hH1⟩ := q7l e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ g)) ((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hgp.fderiv.fderiv hα hα1
  refine ⟨1+‖H0‖+‖H1‖,by positivity,?_⟩
  intro t ht
  refine ⟨(1-t) • H0+t • H1,?_,?_⟩
  · intro x
    simp only [KAK.q1.qfV,KAK.q1.value_smul,BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.smul_apply,hH0,hH1]
    exact (qq5484 f g (hf.of_le (by norm_num))
      (hg.of_le (by norm_num)) t x).symm
  · exact (KAD.qk3 ht (norm_nonneg H0) (norm_nonneg H1) le_rfl le_rfl).trans
      (by linarith)
end KAG
end
end
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace KAG
open KAI KAK KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance psG1 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance psS1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance psG2 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance psS2 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance psG3 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance psS3 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance psV1 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance psW1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance psV2 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance psW2 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance psV3 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance psW3 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
theorem _root_.KAD.qY.qq5486
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAD.qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAD.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (q0 n 4) → (q0 n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S) :
    ∃ C > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ F : KAK.q1 {x | r x ≤ 0} ℝ d.exponent,
        (∀ x, KAK.q1.value F x = qdM (fun y => B₀ y+s.u y)
          (q1a F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨R0,hR0,hjet⟩ := d.qq5208 hn e lat hK hr hB₀
    (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) hrp hBp hp₀ hp₁
    hbounded hne hreg hpos₀ hpos₁
  obtain ⟨RT,hRT,T0,T1,T2,T3,nT0,nT1,nT2,nT3,eT0,eT1,eT2,eT3⟩ :=
    qL3 e lat hK hr.continuous hrp hbounded T hT hTp
      d.exponent_pos.le d.exponent_lt_one.le
  obtain ⟨RS,hRS,S0,S1,S2,S3,nS0,nS1,nS2,nS3,eS0,eS1,eS2,eS3⟩ :=
    qL3 e lat hK hr.continuous hrp hbounded S hS hSp
      d.exponent_pos.le d.exponent_lt_one.le
  obtain ⟨RF,hRF,hF2⟩ := qq5485 e lat hK hr.continuous hrp hbounded
    F₀ F₁ hF₀ hF₁ hp₀ hp₁ d.exponent_pos.le d.exponent_lt_one.le
  let R := R0+RT+RS+RF+d.densityBound
  have hdB := d.densityBound_nonneg
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h0R : R0 ≤ R := by dsimp [R]; linarith
  have hTR : RT ≤ R := by dsimp [R]; linarith
  have hSR : RS ≤ R := by dsimp [R]; linarith
  have hFR : RF ≤ R := by dsimp [R]; linarith
  have hBR : d.densityBound ≤ R := by dsimp [R]; linarith
  obtain ⟨C,hC,hsource⟩ := qq5483 (n := n)
    (X := {x | r x ≤ 0}) d.exponent_pos.le hR
  refine ⟨C+1,by linarith,?_⟩
  intro s
  obtain ⟨U1,U2,U3,nU1,nU2,nU3,eU1,eU2,eU3⟩ := hjet s
  obtain ⟨H2,eH2,nH2⟩ := hF2 s.t s.parameter
  have hf : ContDiff ℝ 2 (q1a F₀ F₁ s.t) :=
    q7n (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) s.t
  obtain ⟨H1,eH1,nH1⟩ := qvj d.exponent_pos.le hdB
    (fun x : {x | r x ≤ 0} => fderiv ℝ (q1a F₀ F₁ s.t) x)
    ((hf.continuous_fderiv (by norm_num)).comp continuous_subtype_val)
    (fun x => d.density_norm s.t s.parameter x x.property)
    (fun x y => d.density_holder s.t s.parameter x x.property y y.property)
  obtain ⟨F,eF,nF⟩ := hsource (fun y => B₀ y+s.u y) (q1a F₀ F₁ s.t) T S
    ((hB₀.add s.smooth).of_le (by norm_num)) hf (hT.of_le (by norm_num)) Subtype.val
    ⟨U1,U2,U3,T0,T1,T2,T3,S0,S1,S2,H1,H2⟩
    ⟨nU1.trans h0R,nU2.trans h0R,nU3.trans h0R,
      nT0.trans hTR,nT1.trans hTR,nT2.trans hTR,nT3.trans hTR,
      nS0.trans hSR,nS1.trans hSR,nS2.trans hSR,nH1.trans hBR,nH2.trans hFR⟩
    ⟨eU1,eU2,eU3,eT0,eT1,eT2,eT3,eS0,eS1,eS2,eH1,eH2⟩
  exact ⟨F,eF,nF.trans (by linarith)⟩
end KAG
end
end
section
noncomputable section
open Set Module Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAG
open KAI KAF KAE KAC KAK
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem q6.qh {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u : E → ℝ} {T : E → E} (hu : q6 e b u) (hT : q6 e b T) :
    q6 e b (KAE.qh u T) := by
  intro x l
  unfold KAE.qh
  rw [hu.fderiv x l, hT x l]
section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]
  {e : EuclideanSpace ℝ I ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem qL5 {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} (hA : q6 e b A) (hu : q6 e b u) :
    q6 e b (q3f A u) := by
  intro x l
  unfold q3f
  rw [hA x l, hu.fderiv.fderiv x l]
omit [Fintype ι] in
theorem qL6 {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} {T : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hA : q6 e b A) (hu : q6 e b u) (hT : q6 e b T) :
    q6 e b (qa5 A u T) := by
  intro x l
  unfold qa5
  rw [hA x l, hu.fderiv x l, hu.fderiv.fderiv x l, hT.fderiv x l, hT.fderiv.fderiv x l]
omit [Fintype ι] in
theorem qq5488 {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} {T : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hA : q6 e b A) (hu : q6 e b u) (hT : q6 e b T) :
    q6 e b (qcf A u T) := by
  have hd : q6 e b (fun y i j => KAE.qh (fun z => A z i j) T y) := by
    intro x l
    funext i j
    exact ((hA.comp (fun a => a i j)).qh hT) x l
  intro x l
  unfold qcf
  rw [qL6 hA hu hT x l, qL5 hd hu x l]
end Indexed
section Moore
variable {n : ℕ} {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem qq5489 {u f : q0 n 4 → ℝ}
    {T S : q0 n 4 → q0 n 4}
    (hu : q6 e b u) (hf : q6 e b f)
    (hT : q6 e b T) (hS : q6 e b S) :
    q6 e b (qdM u f T S) := by
  have hA := (hu.q4 KAI.q3).comp q1d
  have hfirst : q6 e b (qgO u f T) :=
    (hf.qh hT).add (qL6 hA hu hT)
  exact (hfirst.qh hS).add
    (qq5488 hA (hu.qh hT) hS)
end Moore
end KAG
end
end
section
open Set Module Filter
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace KAG
open KAK
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem qq5490
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set E}
    (hK : q6 e lat (fun x ↦ x ∈ K))
    (f : E → ℝ) (hf : q6 e lat f) (g : K →ᵇ ℝ)
    (hg : ∀ x : K, g x = f x) : q6 e lat (KAK.qc g) := by
  intro x l
  have hm := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · rw [KAK.q1b g (hm.mpr hx), KAK.q1b g hx, hg, hg]
    exact hf x l
  · have hy := mt hm.mp hx
    simp only [KAK.qc, q5y, dif_neg hx, dif_neg hy]
end KAG
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAG
open KAI KAF KAE KAC KAK
local instance qq7123 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7124 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7125 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7126 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
def q82 {n : ℕ} (u B f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  qdM u f T S x -
    q3f (fun y => q1d (q4 KAI.q3 u y))
      (KAE.qh (KAE.qh B T) S) x
variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem qq5494 {n : ℕ}
    {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u B f : q0 n 4 → ℝ} {T S : q0 n 4 → q0 n 4}
    (hu : q6 e b u) (hB : q6 e b B) (hf : q6 e b f)
    (hT : q6 e b T) (hS : q6 e b S) :
    q6 e b (q82 u B f T S) := by
  intro x l
  unfold q82
  rw [qq5489 hu hf hT hS x l,
    qL5 ((hu.q4 KAI.q3).comp q1d)
      ((hB.qh hT).qh hS) x l]
end KAG
end
end
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace KAG
open KAI KAF KAE KAK KAK.q1
variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local instance qq7127 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7128 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7129 : NormedAddCommGroup (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := inferInstance
local instance qq7130 : NormedSpace ℝ (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) := inferInstance
def qvX (p : (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) × (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ))) : ℝ :=
  ∑ i : Fin n × Fin 4, ∑ j : Fin n × Fin 4,
    qgU p.1 i j * p.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem qq5495 (k : WithTop ℕ∞) :
    ContDiff ℝ k (qvX (n := n)) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp
    ((qoH k).comp contDiff_fst) i) j).mul
    ((contDiff_snd.clm_apply contDiff_const).clm_apply contDiff_const)
theorem qq5496 (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U W : KAK.q1 X (((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) α, ‖U‖ ≤ R → ‖W‖ ≤ R →
      ∃ F : KAK.q1 X ℝ α,
        (∀ x, KAK.q1.value F x = qvX (KAK.q1.value U x,KAK.q1.value W x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := KAK.q1.qdg (X := X)
    (qq5495 (n := n) 1) hα hR
  refine ⟨C*(1+R),by positivity,?_⟩
  intro U W hU hW
  have hn := KAK.q1.q7x hα hU hW
  obtain ⟨F,hF,hFn⟩ := hbound (KAK.q1.pair U W) hn
  refine ⟨F,?_,hFn.trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩
  intro x
  simpa only [KAK.q1.qgP] using hF x
theorem qq5497 (u w : (q0 n 4) → ℝ) (x : (q0 n 4)) :
    qvX (fderiv ℝ (fderiv ℝ u) x,fderiv ℝ (fderiv ℝ w) x) =
      q3f
        (fun y => q1d (q4 KAI.q3 u y)) w x := rfl
end KAG
end
end
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace KAG
open KAI KAF KAE KAK KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pbG1 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pbS1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pbG2 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pbS2 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance pbV1 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance pbW1 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance pbV2 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance pbW2 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
theorem _root_.KAD.qY.qq5498
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAD.qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAD.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (q0 n 4) → (q0 n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S) :
    ∃ C > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ F : KAK.q2L (K := {x | r x ≤ 0}) (α := d.exponent) e lat,
        (∀ x, KAK.q1.value F.val x = q82
          (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hsource⟩ := d.qq5486 hn e lat hK hr
    (hB₀.of_le (by norm_num)) hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ T S hT hS hTp hSp
  let w := KAE.qh (KAE.qh B₀ T) S
  have hw : ContDiff ℝ 3 w := KAE.q3q
    (KAE.q3q hB₀ hT (by norm_num)) (hS.of_le (by norm_num)) (by norm_num)
  have hwp : q6 e lat w := (hBp.qh hTp).qh hSp
  obtain ⟨W,eW⟩ := q7l e lat hK hr.continuous hrp hbounded
    (fderiv ℝ (fderiv ℝ w)) ((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hwp.fderiv.fderiv d.exponent_pos.le d.exponent_lt_one.le
  let R := d.normBound+‖W‖
  have hdN := d.normBound_pos
  have hR : 0 ≤ R := add_nonneg hdN.le (norm_nonneg W)
  obtain ⟨B,hB,htrace⟩ := qq5496 (n := n)
    (X := {x | r x ≤ 0}) d.exponent_pos.le hR
  refine ⟨C+B,add_pos_of_pos_of_nonneg hC hB,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hsource s
  let U2 := KAK.q2.q2w (d.jets s)
  have nU2 : ‖U2‖ ≤ R := ((KAK.q2.qaJ (d.jets s)).trans
    (d.jet_norm s)).trans (le_add_of_nonneg_right (norm_nonneg W))
  have nW : ‖W‖ ≤ R := le_add_of_nonneg_left hdN.le
  obtain ⟨G,eG,nG⟩ := htrace U2 W nU2 nW
  have eH : ∀ x : {x | r x ≤ 0}, KAK.q1.value (F-G) x =
      q82 (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x := by
    intro x
    change KAK.q1.value F x - KAK.q1.value G x = _
    rw [eF,eG]
    have hU2 : KAK.q1.value U2 x =
        fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x := d.jet_second s x
    rw [hU2,eW,qq5497]
    rfl
  have hperiodic := qq5494 (hBp.add s.periodic) hBp
    (qtg e lat hp₀ hp₁ s.t) hTp hSp
  have hp : F-G ∈ KAK.q7N (K := {x | r x ≤ 0}) (α := d.exponent) e lat :=
    qq5490 e lat (hrp.comp (fun t => t ≤ 0))
      _ hperiodic (KAK.q1.value (F-G)) eH
  refine ⟨⟨F-G,hp⟩,eH,?_⟩
  exact (norm_sub_le F G).trans (add_le_add nF nG)
end KAG
end
end
section
noncomputable section
open Set Module
namespace KAK
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {K : Set E} {α : ℝ} {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
def q2L.q2u (hα : 0 ≤ α)
    (f : q2L (K := K) (α := α) e lat) :
    q2L (K := K) (α := α/2) e lat :=
  ⟨KAK.q1.q2u hα f.val, f.property⟩
omit [Fintype ι] in
@[simp] theorem q2L.qu6 (hα : 0 ≤ α)
    (f : q2L (K := K) (α := α) e lat) :
    KAK.q1.value (f.q2u hα).val = KAK.q1.value f.val := rfl
omit [Fintype ι] in
theorem q2L.qeP (hα : 0 ≤ α)
    (f : q2L (K := K) (α := α) e lat) :
    ‖f.q2u hα‖ ≤ 2*‖f‖ :=
  KAK.q1.qeP hα f.val
end KAK
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAG
open KAI KAK KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem _root_.KAD.qY.qL8
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAD.qY e lat r B₀ F₀ F₁ hΩK)
    [htp : Fact (KAD.qeW d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (q0 n 4) → (q0 n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S) :
    ∃ C > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ F : KAK.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, KAK.q1.value F.val x = q82
          (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hF⟩ := d.qq5498 hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ T S hT hS hTp hSp
  refine ⟨2*C,by positivity,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hF s
  exact ⟨F.q2u d.exponent_pos.le,eF,
    (F.qeP d.exponent_pos.le).trans (by linarith only [nF])⟩
end KAG
end
end

open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1

open KAG KAK KAC KAI KAD KAE OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
open Filter Set
open scoped Topology ContDiff ComplexOrder ENNReal
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro m hm
  obtain _ | n := m
  · omega
  dsimp only
  intro P V ι _ _ _ _ _ _ _ e lat K hK r hr hrp hbounded hreg hrpos hx B₀ F hB₀ hF hBp hFp hbase hdet hpos α ha ha1 hprior hthird
  letI : FiniteDimensional ℝ P := lat.finiteDimensional_of_finite
  letI : Nonempty {x | r x ≤ 0} := hx
  have hne := Set.nonempty_coe_sort.mp hx
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x h => (show r x < 0 from h).le
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at hrpos hbase hdet
  have hF₀ := qoC hB₀ hr
  have hp₀ := qth e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < q7o B₀ r x := fun x hx =>
    qmZ (hB₀.of_le (by simp)) (hr.of_le (by simp)) (hbase x hx) (hrpos x hx)
  obtain ⟨C,_,hC,l,h,k,hl,hh,hk,hden,hdens,H⟩ :=
    ((priorConstant (n+1) e lat r B₀ F α).exists.choose_spec ⊤).mp hprior
  dsimp only at H hden hdens
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at H hden hdens
  have hj (s : qR e lat r B₀ (q7o B₀ r) F) :
      ∃ U : q2 (F := ℝ) hΩD α, ‖U‖ ≤ C ∧
        (∀ x : {x | r x ≤ 0}, q2.value U x = B₀ x + s.u x) ∧
        (∀ x : {x | r x ≤ 0}, q2.qs U x = fderiv ℝ (B₀+s.u) x) ∧
        (∀ x : {x | r x ≤ 0}, q2.qt U x = fderiv ℝ (fderiv ℝ (B₀+s.u)) x) := by
    obtain ⟨a,b,c,p,hb,hg,hd,h₀,h₁,h₂⟩ :=
      (H s.t s.parameter s.u ⟨s.smooth,s.periodic,s.zero,s.positive,s.equation⟩).2
    let U : q2 (F := ℝ) hΩD α :=
      ⟨(a,b,⟨(c,p),hg⟩),
        (show _ ∧ _ from ⟨fun x hx => (hd ⟨x,hΩD hx⟩ hx).1,fun x hx => (hd ⟨x,hΩD hx⟩ hx).2⟩)⟩
    exact ⟨U,hb,h₀,h₁,h₂⟩
  choose j hj using hj
  let d : KAD.qY e lat r B₀ (q7o B₀ r) F hΩD := {
    exponent := α, exponent_pos := ha, exponent_lt_one := ha1
    normBound := C, normBound_pos := hC
    lower := l, lower_pos := hl
    upper := h, upper_nonneg := hh
    densityBound := k, densityBound_nonneg := hk
    jets := j
    jet_norm := fun s => (hj s).1
    jet_value := fun s => (hj s).2.1
    jet_first := fun s => (hj s).2.2.1
    jet_second := fun s => (hj s).2.2.2
    coefficient_bounds := by
      intro s x hx v
      rw [q1c, qEF]
      exact (H s.t s.parameter s.u ⟨s.smooth,s.periodic,s.zero,s.positive,s.equation⟩).1 x hx v
    density_norm := hden
    density_holder := hdens }
  obtain ⟨R₃,_,hR₃,hb₃⟩ :=
    ((thirdConstant (n+1) e lat r B₀ F α).exists.choose_spec ⊤).mp hthird
  dsimp only at hb₃
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at hb₃
  letI : Fact (qeW d) := ⟨by
    refine ⟨R₃,hR₃,?_⟩
    intro s
    exact hb₃ s.t s.parameter s.u ⟨s.smooth,s.periodic,s.zero,s.positive,s.equation⟩⟩
  intro U W hU hW hUp hWp
  obtain ⟨M,hM,hbound⟩ := d.qL8 (by omega) e lat hK hr
    (hB₀.of_le (by simp)) (hF₀.of_le (by simp)) (hF.of_le (by simp))
    hrp hBp hp₀ hFp hbounded hne hreg hpos₀ hpos U W hU hW hUp hWp
  apply ((forcingConstant (n+1) e lat r B₀ F α U W).exists.choose_spec ⊤).mpr
  refine ⟨M, ENNReal.ofReal_lt_top, hM, ?_⟩
  rintro t ht u ⟨hu,hup,hz,hpo,he⟩
  obtain ⟨f,hf,hf'⟩ := hbound ⟨t,ht,u,hu,hup,hz,hpo,he⟩
  exact ⟨f.val.val.1,f.val.val.2,f.property,f.val.property,hf,hf'⟩
