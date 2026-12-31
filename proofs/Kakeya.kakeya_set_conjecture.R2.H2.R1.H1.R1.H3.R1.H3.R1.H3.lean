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
end KAC
end
section
namespace KAI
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
def q3 : Fin 4 → Q := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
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
def q1v {m s : Type*} (e : s → Q) (A : Matrix m m Q) :
    Matrix (m × s) (m × s) ℝ :=
  fun a b => (star (e a.2) * A a.1 b.1 * e b.2).re
end
end KAI
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAF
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
end KAF
end
end
section
noncomputable section
namespace KAF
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
  KAI.qh8 e _ (qbl hf)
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
end KAF
end
end
section
noncomputable section
namespace KAF
open KAI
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
    KAI.qW e (∑ k ∈ t, A k) = ∑ k ∈ t, KAI.qW e (A k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Matrix.ext
    intro i j
    simp [KAI.qW]
  | @insert k t hk ih => simp [hk, KAI.qbk, ih]
theorem qwF {m : ℕ} (g z : Fin m → Quaternion ℝ) :
    0 ≤ (qC (KAI.outer g) z).re := by
  simpa only [qC, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using KAI.qwB g z
theorem qN3 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ} (hH : H.PosSemidef)
    (z : Fin m → Quaternion ℝ) : 0 ≤ (qC (KAI.qW e H) z).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose]
  have hC : Cᴴ * C = ∑ k, Matrix.of (fun i j ↦ C k i * C k j) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply]
  rw [hC, qN2]
  have hrow (k : Fin m × Fin s) :
      KAI.qW e (Matrix.of (fun i j ↦ C k i * C k j)) =
        KAI.outer (KAI.qZ e (fun i ↦ C k i)) := KAI.qdU e (fun i ↦ C k i)
  simp_rw [hrow]
  rw [qN1]
  have hre : (∑ k, qC (KAI.outer (KAI.qZ e (fun i ↦ C k i))) z).re =
      ∑ k, (qC (KAI.outer (KAI.qZ e (fun i ↦ C k i))) z).re := by
    let F : Fin m × Fin s → Quaternion ℝ := fun k ↦
      qC (KAI.outer (KAI.qZ e (fun i ↦ C k i))) z
    change (∑ k, F k).re = ∑ k, (F k).re
    generalize (Finset.univ : Finset (Fin m × Fin s)) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih => simp [hk, ih]
  rw [hre]
  exact Finset.sum_nonneg fun k _ ↦ qwF _ _
end KAF
end
end
section
noncomputable section
namespace KAC
open scoped MatrixOrder ComplexOrder
open Matrix KAF KAI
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
      q2k (KAF.qC A z) 0 0 := by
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
      (KAF.qC A z).re := by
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
    (q8 A).PosSemidef ↔ ∀ z, 0 ≤ (KAF.qC A z).re := by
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
    (q8 A).PosDef ↔ ∀ z ≠ 0, 0 < (KAF.qC A z).re := by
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
    (q8 (KAI.qW e H)).PosSemidef := by
  apply (q6j (KAI.qh8 e H (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian))).mpr
  exact KAF.qN3 e hH
end KAC
end
end
section
noncomputable section
namespace KAC
open Matrix KAF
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
    KAF.qC A z = star z ⬝ᵥ A *ᵥ z := by
  simp only [KAF.qC, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    mul_assoc]
theorem qNb {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (KAF.qC A z).re) : Function.Injective A.mulVec := by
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
    (hpos : ∀ z ≠ 0, 0 < (KAF.qC A z).re) :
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
end KAC
end
end
section
noncomputable section
namespace KAC
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
theorem qdW {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (q8 A).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (q8 (A + t • 1)).PosDef := by
  rw [q5Y, q49, q5Z]
  exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul ht)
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
end KAC
end
end
section
noncomputable section
namespace KAC
open Matrix KAF KAI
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
theorem qhb (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring
end KAC
end
end
section
noncomputable section
namespace KAB
open Matrix KAI KAF KAC
open scoped Matrix.Norms.Elementwise
theorem qNk (p q r : Quaternion ℝ) :
    (p * (q * r)).re = (r * p * q).re := by
  rw [← mul_assoc, KAC.qhb]
  rw [mul_assoc]
theorem qNl {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    KAC.q1n (A * KAI.qW e H) =
      ∑ p, ∑ q, KAI.q1v e A p q * H q p := by
  simp only [KAC.q1n, Matrix.trace, Matrix.diag, Matrix.mul_apply, KAI.qW,
    Finset.mul_sum, mul_smul_comm, KAC.q8y, Quaternion.re_smul,
    KAI.q1v, Fintype.sum_prod_type, qNk]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ α, ∑ β, H (j, α) (i, β) * (star (e β) * A i j * e α).re) =
        ∑ j, ∑ β, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ β, ∑ j, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re :=
      Finset.sum_comm
    _ = _ := by simp_rw [mul_comm]
theorem qhc {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (hH : H.IsSymm) :
    KAC.q1n (A * KAI.qW e H) =
      ∑ p, ∑ q, KAI.q1v e A p q * H p q := by
  rw [qNl]
  have he (p q : Fin n × Fin s) : H q p = H p q := congrFun (congrFun hH p) q
  simp_rw [he]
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
open KAF
open scoped Matrix Matrix.Norms.Elementwise
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
theorem qkM (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp
end General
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
open Matrix _root_.MeasureTheory KAI KAF KAC
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem q9g {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : KAF.q0 n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (KAF.q4 e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (KAF.qT ψ) := by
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
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
def qM {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : q0 n 4 → ℝ) (x : q0 n 4) : ℝ :=
  KAC.qr n (A x) (q4 KAI.q3 f x)
theorem qcq {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : q0 n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : q0 n 4) :
    qM A (fun y ↦ f y + c • g y) x =
      qM A f x + c * qM A g x := by
  simp only [qM, q5J KAI.q3 hf hg,
    KAC.qdT, KAC.q99]
theorem qpx {n : ℕ}
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : q0 n 4 → ℝ} {x : q0 n 4}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAC.q8 (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 ≤ KAC.qa n (A x)) (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    qM A f x ≤ 0 := by
  have hH := KAC.qpd KAI.q3
    (qpb hf hmax)
  have h := KAC.qwA n (A x) _ C hA hH hAC hCA hdet
  have hn : KAI.qW KAI.q3 (-qT f x) =
      (-1 : ℝ) • q4 KAI.q3 f x := by
    rw [← neg_one_smul ℝ (qT f x), KAI.q9b]
    rfl
  rw [hn, KAC.q99] at h
  unfold qM
  linarith
end KAF
end
end
section
noncomputable section
namespace KAF
open KAI KAC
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
  unfold q4 KAI.qW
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
    Continuous (fun x ↦ KAC.qa n (q4 e f x)) :=
  (KAC.q7z n).comp (q7e e hf)
end KAF
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
theorem qxq {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (c : ℝ) (x : q0 n s) : q4 e (fun _ ↦ c) x = 0 := by
  unfold q4 qT KAI.qW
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
  simp only [qM, qpy KAI.q3 hf, KAC.q99]
end KAF
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAF
open KAI KAC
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
  unfold q4 KAI.qW
  convert (preTransparency := .instances) HasDerivAt.sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.sum (u := Finset.univ)
      (fun β _ ↦ (qO9 hf x v t (i, α) (j, β)).smul_const (e α * star (e β)))) using 1
  funext a
  simp only [Finset.sum_apply]
theorem qOa {n : ℕ} {f : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : q0 n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ KAC.qa n (q4 KAI.q3 f (x + a • v)))
      (qM (q4 KAI.q3 f) (qe f v) (x + t • v)) t :=
  KAC.qbj n _ _ t (qkV KAI.q3 hf x v t)
theorem qff {n : ℕ} {f F : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : q0 n 4} (v : q0 n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ KAC.qa n (q4 KAI.q3 f y)) =ᶠ[𝓝 x] F) :
    qM (q4 KAI.q3 f) (qe f v) x =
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
end KAF
end
end
section
noncomputable section
namespace KAC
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
end KAC
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Filter Set
open scoped Topology
noncomputable section
namespace KAF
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
end KAF
end
end
section
open scoped Matrix
noncomputable section
namespace KAF
abbrev Q := Quaternion ℝ
end KAF
end
end
section
noncomputable section
namespace KAF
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
end KAF
end
end
section
noncomputable section
namespace KAB
open Set Matrix _root_.MeasureTheory KAI KAF KAC
open scoped ContDiff Matrix.Norms.Elementwise
theorem qqM {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : KAF.q0 n s → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (KAF.q4 e ψ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hH : ContDiff ℝ ∞ (KAF.qT ψ) := by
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
open Set Filter
open scoped Topology
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Module
open scoped Topology
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Module
noncomputable section
namespace KAF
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
    q6 e b (KAF.q4 slots f) := by
  intro x l
  unfold KAF.q4 KAF.qT
  rw [hf.fderiv.fderiv x l]
end KAF
end
end
section
open InnerProductSpace
noncomputable section
namespace KAD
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
    KAB.qax hK hU hf (k := (k : ℕ∞))
  refine ⟨fun x => χ x • f x, KAB.qea hU hχ hχzero
    (fun x hx => (show ContDiffAt ℝ k f x from hx).contDiffWithinAt), ?_⟩
  intro x hx
  filter_upwards [hχone x hx] with y hy
  simp only [hy, one_smul]
end KAD
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
theorem q40 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : q0 m s → ℝ} {x : q0 m s}
    (hfg : f =ᶠ[𝓝 x] g) : q4 e f x = q4 e g x := by
  have hD := (hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change KAI.qW e
      (fun i j ↦ fderiv ℝ (fderiv ℝ f) x (qd i) (qd j)) =
    KAI.qW e
      (fun i j ↦ fderiv ℝ (fderiv ℝ g) x (qd i) (qd j))
  rw [hD]
theorem q73 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ g : E → ℝ, ContDiff ℝ k g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, heq⟩ := KAD.qfR
    (K := {x}) isCompact_singleton (fun y hy ↦ by
      have hyx : y = x := mem_singleton_iff.mp hy
      simpa only [hyx] using hf)
  exact ⟨g, hg, heq x (mem_singleton x)⟩
end KAF
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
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
end KAJ
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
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
end KAJ
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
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
end KAJ.q1
end
end
section
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Filter
open scoped Matrix ComplexOrder Topology
noncomputable section
namespace KAF
open KAI KAC
theorem qq4002 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) KAI.Q) (hA : (KAC.q8 A).PosSemidef) :
    KAC.qa n A ^ 2 = (KAC.q8 A).det.re := by
  have hline : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin n) (Fin n) KAI.Q)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hleft : Continuous (fun t : ℝ ↦ KAC.qa n (A + t • 1) ^ 2) :=
    ((KAC.q7z n).comp hline).pow 2
  have hright : Continuous (fun t : ℝ ↦ (KAC.q8 (A + t • 1)).det.re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    simp only [KAC.q5Y, KAC.q49, KAC.q5Z]
    fun_prop
  have hclosed := isClosed_eq hleft hright
  have hsub : Ioi (0 : ℝ) ⊆ {t | KAC.qa n (A + t • 1) ^ 2 = (KAC.q8 (A + t • 1)).det.re} := by
    intro t ht
    exact KAC.qkW _ (KAC.qdW A hA ht)
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
  have heq : KAC.qa n (A + (0 : ℝ) • 1) ^ 2 = (KAC.q8 (A + (0 : ℝ) • 1)).det.re :=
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
    (A : Matrix (Fin n) (Fin n) KAI.Q) (hA : (KAC.q8 A).PosSemidef)
    (hdet : 0 < KAC.qa n A) : (KAC.q8 A).PosDef := by
  apply qq4003 _ hA
  rw [← qq4002 A hA]
  positivity
end KAF
end
end
section
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
open KAF
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qc {K : Set E} (f : K →ᵇ F) : E → F := KAF.q5y (fun x ↦ f x)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem q1b {K : Set E} (f : K →ᵇ F) {x : E} (hx : x ∈ K) :
    qc f x = f ⟨x, hx⟩ := KAF.qiJ _ hx
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qCr {K : Set E} :
    qc (0 : K →ᵇ F) = 0 := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAF.q5y, hx]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qfW {K : Set E} (f g : K →ᵇ F) :
    qc (f + g) = qc f + qc g := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAF.q5y, hx]
omit [NormedSpace ℝ E] in
theorem qCs {K : Set E} (c : ℝ) (f : K →ᵇ F) :
    qc (c • f) = c • qc f := by
  ext x
  by_cases hx : x ∈ K <;> simp [qc, KAF.q5y, hx]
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
      (qc q.1) atTop Ω := (KAF.qsd hf').mono hΩK
  have hDlim : TendstoLocallyUniformlyOn (fun k ↦ qc (p k).2)
      (qc q.2) atTop Ω :=
    ((KAF.qsd hD').mono hΩK).tendstoLocallyUniformlyOn
  intro x hx
  have hh := hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hDlim
    (fun k y hy ↦ by
      rw [q1b _ (hΩK hy)]
      exact hp k y hy)
    (fun y hy ↦ hflim.tendsto_at hy) hx
  rwa [q1b _ (hΩK hx)] at hh
end KAJ
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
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
  toFun p := (p.2.1, KAJ.q1.value p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.prodMk (KAJ.q1.q4H.continuous.comp continuous_snd.snd)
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
  KAJ.q1.value f.val.2.2
theorem qiL (f : q2 (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (qc (q2.value f)) (q2.qs f ⟨x, hΩK hx⟩) x :=
  f.property.1 x hx
theorem qCx (f : q2 (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (qc (q2.qs f))
      (q2.qt f ⟨x, hΩK hx⟩) x := f.property.2 x hx
end q2
end KAJ
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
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
theorem qq4006 {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → F} {G : E → E →L[ℝ] F} {H : E → E →L[ℝ] E →L[ℝ] F}
    (hv : ∀ x ∈ Ω, HasFDerivAt v (G x) x)
    (hG : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hH : ContinuousOn H Ω) : ContDiffOn ℝ 2 v Ω := by
  have hGcont : ContDiffOn ℝ 1 G Ω := by
    change ContDiffOn ℝ (0 + 1) G Ω
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hG x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hH.congr (fun x hx ↦ (hG x hx).fderiv)
  change ContDiffOn ℝ (1 + 1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (hv x hx).differentiableAt.differentiableWithinAt, by simp,
    hGcont.congr (fun x hx ↦ (hv x hx).fderiv)⟩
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
theorem q9D (hΩ : IsOpen Ω) (f : q2 (F := F) hΩK α) :
    ContDiffOn ℝ 2 (qc (q2.value f)) Ω :=
  qq4006 hΩ
    (fun _ hx ↦ q2.qd4 f hx)
    (fun _ hx ↦ q2.qd5 f hx)
    ((q3T (F := E →L[ℝ] E →L[ℝ] F)
      (q2.qt f)).mono hΩK)
end q2
end KAJ
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
theorem q4S {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : q1 X F α)
    (hv : ∀ x, ‖q1.value f x‖ ≤ C)
    (hh : ∀ x y, ‖q1.value f x - q1.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = q1.ofBounded hα (q1.value f) hh := q1.q2D rfl
  have hb := q1.q5g hα (q1.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)
end KAJ.q1
end
end
section
open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ.q2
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
end KAJ.q2
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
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
end KAJ.q1
end
end
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q2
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
def qq4008 (hα : 0 ≤ α)
    (a : q1 K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α) :
    q2 (F := F) hΩK α →L[ℝ] q1 K G α :=
  (KAJ.q1.qCF hα a).comp q2.q2w
@[simp] theorem qq5983 (hα : 0 ≤ α)
    (a : q1 K ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] G) α)
    (f : q2 (F := F) hΩK α) (x : K) :
    KAJ.q1.value (q2.qq4008 hα a f) x = KAJ.q1.value a x (q2.qt f x) := rfl
end KAJ.q2
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ.q1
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
end KAJ.q1
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAI KAJ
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
def qN {m s : ℕ} {Ω K : Set (q0 m s)}
    (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q) :
    KAJ.q2 (F := ℝ) hΩK α →L[ℝ] KAJ.q1 K (Matrix (Fin m) (Fin m) Q) α :=
  (KAJ.q1.mapCLM (q1P e)).comp KAJ.q2.q2w
theorem qiN {m s : ℕ} {Ω K : Set (q0 m s)}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q)
    (f : KAJ.q2 (F := ℝ) hΩK α) {x : q0 m s} (hx : x ∈ Ω) :
    KAJ.q1.value (qN hΩK α e f) ⟨x, hΩK hx⟩ =
      q4 e (KAJ.qc (KAJ.q2.value f)) x := by
  change KAI.qW e (fun i j ↦ KAJ.q2.qt f ⟨x, hΩK hx⟩
    (qd i) (qd j)) = _
  rw [← (KAJ.q2.q7K hΩ f hx).2]
  rfl
end KAF
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
open KAF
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
      simp [qc, KAF.q5y, hx]
    rw [heq]
    exact continuous_const
def qsM (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (K →ᵇ ℝ) where
  carrier := {f | KAF.q6 e b (qc f)}
  zero_mem' := by
    change KAF.q6 e b (qc (0 : K →ᵇ ℝ))
    rw [qCr]
    intro x l
    rfl
  add_mem' := by
    intro f g hf hg
    change KAF.q6 e b (qc (f + g))
    rw [qfW]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change KAF.q6 e b (qc (c • f))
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
  (qsM e b).comap KAJ.q1.q4H.toLinearMap
omit [Fintype ι] in
theorem qq4175 (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (q7N (K := K) (α := α) e b : Set (q1 K ℝ α)) :=
  (qsN e b).preimage KAJ.q1.q4H.continuous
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
end KAJ
end
end
section
open Set Module
noncomputable section
namespace KAF
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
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
end KAF
end
end
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAI KAC
theorem qeD {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} {z : X → Fin n → Q}
    (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ (qC (A x) (z x)).re) := by
  apply Quaternion.continuous_re.comp
  unfold qC
  fun_prop
end KAF
end
end
section
open Set Filter
open scoped Topology ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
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
    (hpos : ∀ x ∈ interior {x | r x ≤ 0}, (KAC.q8 (q4 KAI.q3 ψ x)).PosDef) :
    ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosSemidef := by
  intro x hx
  apply (KAC.q6j (q4r KAI.q3 hψ.contDiffAt)).mpr
  intro z
  have hc : Continuous (fun y ↦ (qC (q4 KAI.q3 ψ y) z).re) :=
    qeD (q7e KAI.q3 hψ) continuous_const
  have hsub : interior {y | r y ≤ 0} ⊆
      {y | 0 ≤ (qC (q4 KAI.q3 ψ y) z).re} := by
    intro y hy
    exact (KAC.q6j (q4r KAI.q3 hψ.contDiffAt)).mp
      (hpos y hy).posSemidef z
  exact closure_minimal hsub (isClosed_le continuous_const hc)
    (qt6 hr hreg hx)
end KAF
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace KAF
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
end KAF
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
open InnerProductSpace
open scoped Matrix
noncomputable section
namespace KAF
open KAI KAC KAD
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
end KAF
end
end
section
open Set
open scoped ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
theorem qgb {n : ℕ}
    {r ψ F : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hF : Continuous F)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → KAC.qa n (q4 KAI.q3 ψ x) = F x) :
    ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef := by
  have hpsd := qED hr hreg hψ
    (fun x hx ↦ hpos x (q8Y hreg hx))
  have hclosed := qdl hr hreg
    (qcr KAI.q3 hψ) hF
    (fun x hx ↦ heq x (q8Y hreg hx))
  intro x hx
  apply qmg _ (hpsd x hx)
  rw [hclosed x hx]
  exact hFpos x hx
end KAF
end
end
section
open Set Module
noncomputable section
namespace KAF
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
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem q9N {F₀ F₁ : E → ℝ} {x : E} {t : ℝ}
    (h₀ : 0 < F₀ x) (h₁ : 0 < F₁ x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < q1a F₀ F₁ t x := by
  dsimp [q1a]
  by_cases h : t = 1
  · simpa [h] using h₁
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) h₀) (mul_nonneg ht.1 h₁.le)
end KAF
end
end
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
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
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAJ.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6036 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6037 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6038 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6039 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem qnb (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (U : q2 (F := F) hΩK α) (g : E → F) (hg : ContDiff ℝ 2 g)
    (heq : ∀ x : K, g x = q2.value U x) :
    (∀ x : K, fderiv ℝ g x = q2.qs U x) ∧
      ∀ x : K, fderiv ℝ (fderiv ℝ g) x = q2.qt U x := by
  have hfirst : EqOn (qc (q2.qs U)) (fderiv ℝ g) Ω := by
    intro x hx
    have he : g =ᶠ[𝓝 x] qc (q2.value U) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [q1b _ (hΩK hy)]
      exact heq ⟨y, hΩK hy⟩
    exact (q2.qd4 U hx).fderiv.symm.trans he.fderiv_eq.symm
  have hg₁ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by norm_num)
  have hfirstK := hfirst.of_subset_closure
    (q3T (q2.qs U)) hg₁.continuous.continuousOn
    hΩK hKΩ
  have hsecond : EqOn
      (qc (F := E →L[ℝ] E →L[ℝ] F) (q2.qt U))
      (fderiv ℝ (fderiv ℝ g)) Ω := by
    intro x hx
    have he : qc (q2.qs U) =ᶠ[𝓝 x] fderiv ℝ g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hfirst hy
    exact (q2.qd5 U hx).fderiv.symm.trans he.fderiv_eq
  have hsecondK := hsecond.of_subset_closure
    (q3T (F := E →L[ℝ] E →L[ℝ] F) (q2.qt U))
    hg₂.continuous.continuousOn hΩK hKΩ
  constructor
  · intro x
    simpa only [q1b _ x.property] using (hfirstK x.property).symm
  · intro x
    simpa only [q1b _ x.property] using (hsecondK x.property).symm
end KAJ.q2
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace KAE
theorem qtv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
end KAE
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace KAE
open KAJ
def qFr (m : ℕ) (α R : ℝ) :
    Submodule ℝ (KAJ.q1 (EuclideanSpace ℝ (Fin m)) ℝ α) where
  carrier := {f | ∀ x, x ∉ closedBall 0 R → KAJ.q1.value f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]
abbrev q5i (m : ℕ) (α R : ℝ) := ↥(qFr m α R)
instance qq6045 (m : ℕ) (α R : ℝ) :
    NormedAddCommGroup (q5i m α R) := inferInstance
instance qq6046 (m : ℕ) (α R : ℝ) :
    NormedSpace ℝ (q5i m α R) := inferInstance
theorem qq4461 (m : ℕ) (α R : ℝ) :
    IsClosed (qFr m α R : Set (KAJ.q1 (EuclideanSpace ℝ (Fin m)) ℝ α)) := by
  change IsClosed {f : KAJ.q1 (EuclideanSpace ℝ (Fin m)) ℝ α |
    ∀ x, x ∉ closedBall 0 R → KAJ.q1.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _hx
  exact isClosed_eq ((KAJ.qeu x).continuous.comp KAJ.q1.q4H.continuous) continuous_const
instance (m : ℕ) (α R : ℝ) : CompleteSpace (q5i m α R) :=
  (qq4461 m α R).isComplete.completeSpace_coe
namespace q5i
variable {m : ℕ} {α R : ℝ}
def value (f : q5i m α R) : EuclideanSpace ℝ (Fin m) → ℝ :=
  KAJ.q1.value f.val
theorem continuous (f : q5i m α R) : Continuous (q5i.value f) :=
  (KAJ.q1.value f.val).continuous
@[simp] theorem qfV (f g : q5i m α R) : q5i.value (f + g) = q5i.value f + q5i.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : q5i m α R) : q5i.value (c • f) = c • q5i.value f := rfl
end q5i
abbrev qaY (m : ℕ) (α : ℝ) :=
  KAJ.q2 (F := ℝ) (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl) α
instance qq6047 (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (qaY m α) := inferInstance
instance qq6048 (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (qaY m α) := inferInstance
end KAE
end
end
section
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace KAE
open KAJ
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
end KAE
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
    · obtain ⟨v,hv⟩ := KAF.qfg (fderiv ℝ r x) (hreg x hz)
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
noncomputable section
namespace KAD
open KAF InnerProductSpace
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def qh (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)
theorem q3q {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (qh u T) :=
  (hu.fderiv_right hmn).clm_apply hT
theorem qu8 {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    KAF.qe (qh u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold KAF.qe qh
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
  have hfirst : KAF.qe (qh u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (qu8 hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← KAF.q4N hf v w x, hfirst]
  unfold KAF.qe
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
end KAD
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace KAF
open KAI KAC KAD KAJ
def qub {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (q0 n 4 →L[ℝ] q0 n 4) →ₗ[ℝ] ℝ :=
  (KAC.qbm n A).comp
    ((qiG KAI.q3).comp qaU)
def q1c {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    q0 n 4 →L[ℝ] q0 n 4 :=
  KAD.q6v (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (qub A)
end KAF
end
end
section
open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace KAF
open KAI KAC KAB KAD
def q1d {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  KAI.q1v KAI.q3 (KAC.q18 n A)
theorem qjP {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) Q)
    {w : q0 n 4 → ℝ} {x : q0 n 4}
    (hw : ContDiffAt ℝ 2 w x) :
    q3f (fun y ↦ q1d (A y)) w x =
      qM A w x := by
  change (∑ p, ∑ q, KAI.q1v KAI.q3 (KAC.q18 n (A x)) p q *
    qT w x p q) = _
  rw [← KAB.qhc _ KAI.q3 _ (qbl hw)]
  exact KAC.q8z n (A x) _ (q4r KAI.q3 hw)
end KAF
end
end
section
open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace KAF
open KAI KAC KAB KAJ
theorem qdB (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (q1d (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (KAB.qhd KAI.q3 p q).contDiff.comp (KAC.qcp n k)
end KAF
end
end
section
noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace KAG
open KAI KAF
local instance qq6098 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6099 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6100 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6101 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6102 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6103 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem q95 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v = fderiv ℝ (fderiv ℝ (KAF.qe u v)) x := by
  ext i j
  have he : KAF.qe (KAF.qe u j) i =
      fun y => fderiv ℝ (fderiv ℝ u) y i j := by
    funext y
    exact KAF.q4N (hu.of_le (by norm_num)) i j y
  have ht := KAF.qpz hu v i j x
  rw [he, KAF.q4N (KAF.q29 hu (by norm_num) v)] at ht
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y i j) x v = _ at ht
  rwa [KAI.qkM hu.contDiffAt v i j] at ht
end KAG
end
end
section
noncomputable section
namespace KAD
open Filter Set InnerProductSpace KAF KAI KAC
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
end KAD
end
end
section
noncomputable section
namespace KAE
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
end KAE
end
end
section
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace KAE
open KAF KAI KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6490 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6491 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6492 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6493 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
structure qY (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : (KAF.q0 n 4) → ℝ) (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) where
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
  jets : KAF.qR e lat r B₀ F₀ F₁ → KAJ.q2 (F := ℝ) hΩK exponent
  jet_norm : ∀ s, ‖jets s‖ ≤ normBound
  jet_value : ∀ s (x : {x | r x ≤ 0}), KAJ.q2.value (jets s) x = B₀ x+s.u x
  jet_first : ∀ s (x : {x | r x ≤ 0}), KAJ.q2.qs (jets s) x =
    fderiv ℝ (fun y => B₀ y+s.u y) x
  jet_second : ∀ s (x : {x | r x ≤ 0}), KAJ.q2.qt (jets s) x =
    fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x
  coefficient_bounds : ∀ (s : KAF.qR e lat r B₀ F₀ F₁) (x : (KAF.q0 n 4)), r x < 0 → ∀ v : (KAF.q0 n 4),
    lower*‖v‖^2 ≤ inner ℝ v
      (KAF.q1c (KAF.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (KAF.q1c (KAF.q4 KAI.q3 (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
  density_norm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 →
    ‖fderiv ℝ (KAF.q1a F₀ F₁ t) x‖ ≤ densityBound
  density_holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖fderiv ℝ (KAF.q1a F₀ F₁ t) x-fderiv ℝ (KAF.q1a F₀ F₁ t) y‖ ≤
      densityBound*dist x y^exponent
end KAE
end
end
section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qK9
    (hn : 1 ≤ n) (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : q6 e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      c ≤ qM (q4 KAI.q3 ψ) r x := by
  by_cases hne : ({x | r x ≤ 0} : Set (q0 n 4)).Nonempty
  · have hp : Continuous (fun x : q0 n 4 ↦
        (q4 KAI.q3 ψ x, q4 KAI.q3 r x)) :=
      (q7e KAI.q3 hψ).prodMk
        (q7e KAI.q3 hr)
    have hc : Continuous (qM (q4 KAI.q3 ψ) r) :=
      (KAC.q9d n).comp
        (f := fun x : q0 n 4 ↦
          (q4 KAI.q3 ψ x, q4 KAI.q3 r x)) hp
    apply qsX e lat hK hr.continuous hrp hbounded hne hc.continuousOn
    · intro x l
      unfold qM
      rw [(hψp.q4 KAI.q3) x l, (hrp.q4 KAI.q3) x l]
    · intro x hx
      apply KAC.qpe _ _ (hψpos x hx) (hrpos x hx).posSemidef
      intro hz
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hh := (hrpos x hx).det_pos
      simp only [hz, KAC.qdV, Matrix.det_zero, lt_self_iff_false] at hh
  · exact ⟨1, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
end KAF
end
end
section
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
theorem qgK {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : q0 n 4 → ℝ} {x : q0 n 4}
    (h : f =ᶠ[𝓝 x] g) : qM A f x = qM A g x := by
  simp only [qM, q40 KAI.q3 h]
theorem qKe {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : q0 n 4 → ℝ} {x : q0 n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (c : ℝ) :
    qM A (fun y ↦ f y + c • g y) x =
      qM A f x + c * qM A g x := by
  obtain ⟨f', hf', hfeq⟩ := q73 hf
  obtain ⟨g', hg', hgeq⟩ := q73 hg
  have heq : (fun y ↦ f' y + c • g' y) =ᶠ[𝓝 x] (fun y ↦ f y + c • g y) := by
    filter_upwards [hfeq, hgeq] with y hfy hgy
    rw [hfy, hgy]
  rw [← qgK A heq, qcq A hf' hg',
    qgK A hfeq, qgK A hgeq]
theorem qq5304 {n : ℕ}
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : q0 n 4 → ℝ} {x : q0 n 4}
    (hA : (KAC.q8 (A x)).PosDef) (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) : qM A f x ≤ 0 := by
  obtain ⟨f', hf', hfeq⟩ := q73 hf
  have hm : IsLocalMax f' x := by
    filter_upwards [hmax, hfeq] with y hy hfy
    rw [hfy, hfeq.self_of_nhds]
    exact hy
  obtain ⟨C, hAC, hCA⟩ := KAC.qae (A x) hA
  have hn := qpx C hA hAC hCA
    (KAC.q58 (A x) hA).le hf' hm
  rwa [qgK A hfeq] at hn
theorem qq5305 {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : q0 n 4 → ℝ} {x : q0 n 4}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    qM A (fun y ↦ c • f y) x = c * qM A f x := by
  obtain ⟨f', hf', hfeq⟩ := q73 hf
  have heq : (fun y ↦ c • f' y) =ᶠ[𝓝 x] (fun y ↦ c • f y) := by
    filter_upwards [hfeq] with y hy
    rw [hy]
  rw [← qgK A heq, qkT A hf',
    qgK A hfeq]
end KAF
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
theorem qq5306 {n : ℕ}
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : q0 n 4 → ℝ} {K : Set (q0 n 4)} {M : ℝ}
    (p : q0 n 4 → q0 n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < qM A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hfc.mono hKD)
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := qie p hr hrep hfp hyneg hmax
    have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
    have hnonpos := qq5304 (hA y hyneg)
      (hf.contDiffAt (hΩ.mem_nhds hyneg)) hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qKf {n : ℕ}
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : q0 n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrper : q6 e lat r) (hfper : q6 e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ qM A f x)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply qq5306 (A := A)
      (q2A e lat)
      (q3Y e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.contDiffOn.const_smul ε))
      (hfc.add (hr.continuous.continuousOn.const_smul ε))
      (fun z hz ↦ q4F e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [qKe A (hf.contDiffAt (hΩ.mem_nhds hz)) hr.contDiffAt]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
theorem qKg {n : ℕ}
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrper : q6 e lat r) (hfper : q6 e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef)
    (hL : ∀ x, r x < 0 → qM A f x = 0)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    (hbd : ∀ x, r x = 0 → f x = 0) : ∀ x, r x ≤ 0 → f x = 0 := by
  have hp := qKf e lat hC hr hf hfc hrper hfper hbounded hA
    (fun x hx ↦ (hL x hx).ge) hrL (fun x hx ↦ (hbd x hx).le)
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hm := qKf (M := 0) e lat hC hr (hf.const_smul (-1 : ℝ))
    (hfc.const_smul (-1 : ℝ)) hrper (hfper.smul (-1)) hbounded hA
    (by
      intro x hx
      rw [qq5305 A (hf.contDiffAt (hΩ.mem_nhds hx)), hL x hx]
      simp)
    hrL (by intro x hx; simp only [hbd x hx, smul_zero, le_refl])
  intro x hx
  have h₁ := hp x hx
  have h₂ := hm x hx
  change -1 * f x ≤ 0 at h₂
  linarith
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF
open KAI KAC
theorem qoC {n : ℕ}
    {B₀ r : q0 n 4 → ℝ} (hB₀ : ContDiff ℝ ∞ B₀) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (q7o B₀ r) := by
  exact (KAC.qhg n ∞).comp
    (KAB.qqM KAI.q3 (hB₀.add hr))
end KAF
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace KAG
open KAJ KAE
def qvV {X F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F]
    (α : ℝ) (f : X → F) (x₀ : X) : Prop :=
  ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
    ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α
local instance qq7010 (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq7011 (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance qq7012 (m : ℕ) : NormedAddCommGroup (KAE.q8l m) := inferInstance
local instance qq7013 (m : ℕ) : NormedSpace ℝ (KAE.q8l m) := inferInstance
local instance qq7014 (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
local instance qq7015 (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
end KAG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace KAG
open KAE KAJ KAF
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
end KAG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAG KAC KAB
local instance qq7016 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7017 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7018 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7019 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
private theorem qKW {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] (a : I → E → ℝ) (v x : E)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    qe (fun y => ∑ i, a i y) v x =
      ∑ i, qe (a i) v x := by
  unfold qe
  have he : (fun y => ∑ i, a i y) = ∑ i, a i := by
    funext y
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [Finset.sum_apply, sum_apply] using
    congrArg (fun L : E →L[ℝ] ℝ => L v) (fderiv_sum (u := Finset.univ) (fun i _ => ha i))
private theorem qq5441 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E → ℝ) (v x : E) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    qe (fun y => a y * b y) v x =
      a x * qe b v x + qe a v x * b x := by
  unfold qe
  change (fderiv ℝ (a * b) x) v = _
  rw [fderiv_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring
theorem qq5442 {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (v x : EuclideanSpace ℝ I) :
    qe (q3f A u) v x =
      q3f A (qe u v) x +
      q3f
        (fun y i j => qe (fun z => A z i j) v y) u x := by
  have hentry (i j : I) : ContDiff ℝ 1 (fun y => A y i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hA i)) j
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hh (i j : I) : ContDiff ℝ 1 (fun y => fderiv ℝ (fderiv ℝ u) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    (hH.clm_apply contDiff_const).clm_apply contDiff_const
  unfold q3f
  rw [qKW _ v x (fun i =>
    (ContDiff.sum (fun j _ => (hentry i j).mul (hh i j))).differentiable one_ne_zero x)]
  simp_rw [qKW _ v x (fun j =>
    ((hentry _ j).mul (hh _ j)).differentiable one_ne_zero x)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [qq5441 _ _ v x ((hentry i j).differentiable one_ne_zero x)
    ((hh i j).differentiable one_ne_zero x)]
  congr 1
  congr 1
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x v = _
  rw [KAI.qkM hu.contDiffAt,
    KAG.q95 u hu]
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAG KAD KAC KAB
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
theorem qKX (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : EuclideanSpace ℝ I) :
    q3f A (KAD.qh u T) x =
      q3f A (qe u (T x)) x +
        qa5 A u T x := by
  unfold q3f qa5
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [KAD.qgq hu hT, ql3 hu]
  ring
def qcf (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  qa5 A u T x -
    q3f (fun y i j => KAD.qh (fun z => A z i j) T y) u x
theorem qq5443 (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u f : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : EuclideanSpace ℝ I) (heq : q3f A u =ᶠ[𝓝 x] f) :
    q3f A (KAD.qh u T) x =
      KAD.qh f T x + qcf A u T x := by
  have hd := congrArg (fun L : EuclideanSpace ℝ I →L[ℝ] ℝ => L (T x))
    (heq.fderiv_eq (𝕜 := ℝ))
  change qe (q3f A u) (T x) x = _ at hd
  rw [qq5442 A u hA hu] at hd
  have hc := qKX A u T hu hT x
  have ht : q3f
      (fun y i j => qe (fun z => A z i j) (T x) y) u x =
      q3f
        (fun y i j => KAD.qh (fun z => A z i j) T y) u x := rfl
  rw [ht] at hd
  unfold qcf
  change _ = KAD.qh f T x at hd
  linarith
end Indexed
def qgO {n : ℕ} (u f : q0 n 4 → ℝ)
    (T : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  KAD.qh f T x +
    qa5 (fun y => q1d (q4 KAI.q3 u y)) u T x
theorem qq5445 {n : ℕ} (u f : q0 n 4 → ℝ)
    (T : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : q0 n 4) (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => KAC.qa n (q4 KAI.q3 u y)) =ᶠ[𝓝 x] f) :
    q3f (fun y => q1d (q4 KAI.q3 u y))
      (KAD.qh u T) x = qgO u f T x := by
  rw [qKX _ u T hu hT x]
  unfold qgO
  congr 1
  rw [qjP _
    (q29 hu (m := 2) (by norm_num) (T x)).contDiffAt]
  exact qff hu (T x) hf heq
def qdM {n : ℕ} (u f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  KAD.qh (qgO u f T) S x +
    qcf (fun y => q1d (q4 KAI.q3 u y))
      (KAD.qh u T) S x
theorem qq5446 {n : ℕ} (u f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 4 u) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hf : ContDiff ℝ 1 f) (x : q0 n 4)
    (heq : (fun y => KAC.qa n (q4 KAI.q3 u y)) =ᶠ[𝓝 x] f) :
    q3f (fun y => q1d (q4 KAI.q3 u y))
      (KAD.qh (KAD.qh u T) S) x = qdM u f T S x := by
  apply qq5443
    (fun y => q1d (q4 KAI.q3 u y)) (KAD.qh u T)
    (qgO u f T) S
    ((qdB n 1).comp
      (KAB.q9g KAI.q3 (hu.of_le (by norm_num))))
    (KAD.q3q hu hT (by norm_num)) hS x
  filter_upwards [heq.eventuallyEq_nhds] with y hy
  exact qq5445 u f T (hu.of_le (by norm_num))
    (hT.of_le (by norm_num)) y (hf.differentiable one_ne_zero y) hy
end KAF
end
end
section
noncomputable section
open Set Module Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAG KAD KAC KAJ
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem q6.qh {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u : E → ℝ} {T : E → E} (hu : q6 e b u) (hT : q6 e b T) :
    q6 e b (KAD.qh u T) := by
  intro x l
  unfold KAD.qh
  rw [hu.fderiv x l, hT x l]
theorem qL4 [CompleteSpace E]
    {r u : E → ℝ} {T : E → E} (hr : ContDiff ℝ 1 r) (hu : Differentiable ℝ u)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (hT : ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0)
    {x : E} (hx : r x = 0) : KAD.qh u T x = 0 := by
  apply qhj (hr.contDiffAt.hasStrictFDerivAt one_ne_zero)
    (hreg x hx) (hu x).hasFDerivAt
  · filter_upwards [] with y hy
    exact hzero y (hy.trans hx)
  · exact hT x hx
theorem qq5487 [CompleteSpace E]
    {r u : E → ℝ} {T S : E → E} (hr : ContDiff ℝ 1 r) (hu : ContDiff ℝ 2 u)
    (hTc : ContDiff ℝ 1 T) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (hT : ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0)
    (hS : ∀ x, r x = 0 → fderiv ℝ r x (S x) = 0)
    {x : E} (hx : r x = 0) :
    KAD.qh (KAD.qh u T) S x = 0 := by
  apply qL4 hr
    ((KAD.q3q hu hTc (by norm_num)).differentiable one_ne_zero) hreg
    (fun y hy => qL4 hr (hu.differentiable (by norm_num))
      hreg hzero hT hy) hS hx
section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]
  {e : EuclideanSpace ℝ I ≃L[ℝ] P × V} {b : Basis ι ℝ P}
end Indexed
section Moore
variable {n : ℕ} {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
end Moore
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAG KAD KAC KAJ
local instance qq7123 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7124 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7125 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7126 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5491 {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u v : EuclideanSpace ℝ I → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ I) :
    q3f A (fun y => u y - v y) x =
      q3f A u x - q3f A v x := by
  unfold q3f
  rw [KAE.qtv u v hu hv x]
  simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]
def q82 {n : ℕ} (u B f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4) (x : q0 n 4) : ℝ :=
  qdM u f T S x -
    q3f (fun y => q1d (q4 KAI.q3 u y))
      (KAD.qh (KAD.qh B T) S) x
theorem qL7 {n : ℕ} (u B f : q0 n 4 → ℝ)
    (T S : q0 n 4 → q0 n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 4 B)
    (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S) (hf : ContDiff ℝ 1 f)
    (x : q0 n 4)
    (heq : (fun y => KAC.qa n (q4 KAI.q3 u y)) =ᶠ[𝓝 x] f) :
    qM (q4 KAI.q3 u)
      (KAD.qh (KAD.qh (fun y => u y - B y) T) S) x =
        q82 u B f T S x := by
  have huT : ContDiff ℝ 3 (KAD.qh u T) := KAD.q3q hu hT (by norm_num)
  have hBT : ContDiff ℝ 3 (KAD.qh B T) := KAD.q3q hB hT (by norm_num)
  have huTS : ContDiff ℝ 2 (KAD.qh (KAD.qh u T) S) :=
    KAD.q3q huT hS (by norm_num)
  have hBTS : ContDiff ℝ 2 (KAD.qh (KAD.qh B T) S) :=
    KAD.q3q hBT hS (by norm_num)
  rw [KAD.qnN (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    KAD.qnN (huT.differentiable (by norm_num)) (hBT.differentiable (by norm_num)),
    ← qjP _ (huTS.sub hBTS).contDiffAt,
    qq5491 _ _ _ huTS hBTS x,
    qq5446 u f T S hu hT hS hf x heq]
  rfl
variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAF
open KAI KAJ KAE
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def BackgroundBound {e : q0 n 4 ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : q0 n 4 → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ T S : q0 n 4 → q0 n 4, ContDiff ℝ 4 T → ContDiff ℝ 4 S →
    q6 e lat T → q6 e lat S →
    ∃ C > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ F : KAJ.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, KAJ.q1.value F.val x = q82
          (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C
theorem _root_.KAE.qY.qL8
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    [hbg : Fact (KAF.BackgroundBound d)]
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
      ∃ F : KAJ.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, KAJ.q1.value F.val x = q82
          (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := hbg.out T S hT hS hTp hSp
end KAF
end
end
section
noncomputable section
open Set Module Filter
open scoped ContDiff Topology
namespace KAF
open KAI KAG KAD KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qR.qq5499
    {e : (q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (q0 n 4) → ℝ}
    (s : qR e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (q0 n 4) → (q0 n 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0) :
    ContDiff ℝ 2 (KAD.qh (KAD.qh s.u T) S) ∧
      q6 e lat (KAD.qh (KAD.qh s.u T) S) ∧
      (∀ x, r x=0 → KAD.qh (KAD.qh s.u T) S x=0) ∧
      (∀ x, r x<0 →
        qM (q4 KAI.q3 (fun y => B₀ y+s.u y))
          (KAD.qh (KAD.qh s.u T) S) x =
        q82 (fun y => B₀ y+s.u y) B₀
          (q1a F₀ F₁ s.t) T S x) := by
  refine ⟨KAD.q3q (KAD.q3q s.smooth hT (by norm_num))
      hS (by norm_num), (s.periodic.qh hTp).qh hSp, ?_, ?_⟩
  · intro x hx
    exact qq5487 hr (s.smooth.of_le (by norm_num))
      (hT.of_le (by norm_num)) hreg s.zero hTtan hStan hx
  · intro x hx
    have he := qL7 (fun y => B₀ y+s.u y) B₀
      (q1a F₀ F₁ s.t) T S (hB₀.add s.smooth) hB₀ hT hS
      ((q7n hF₀ hF₁ s.t).of_le (by norm_num)) x
      (show ∀ᶠ y in 𝓝 x,
        KAC.qa n (q4 KAI.q3 (fun z => B₀ z+s.u z) y) =
          q1a F₀ F₁ s.t y from by
        filter_upwards [(isOpen_lt hr.continuous continuous_const).mem_nhds hx] with y hy
        exact s.equation y hy)
    have hsub : (fun y => B₀ y+s.u y-B₀ y) = s.u := by funext y; ring
    simpa only [hsub] using he
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5514
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (A : q0 n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : KAJ.q2 (F := ℝ) hΩD α)
    (hU : U ∈ KAJ.q2.q2a e lat)
    (w : q0 n 4 → ℝ)
    (hw : ContDiffOn ℝ 2 w {x | r x < 0})
    (hwc : ContinuousOn w {x | r x ≤ 0}) (hwp : q6 e lat w)
    (hwzero : ∀ x, r x = 0 → w x = 0)
    (heq : ∀ x (hx : r x < 0), qM A w x =
      KAC.qr n (A x)
        (KAJ.q1.value (qN hΩD α KAI.q3 U) ⟨x, hΩD hx⟩)) :
    ∀ x : {x | r x ≤ 0}, w x = KAJ.q2.value U x := by
  let v := KAJ.qc (KAJ.q2.value U)
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hv : ContDiffOn ℝ 2 v {x | r x < 0} := KAJ.q2.q9D hΩ U
  have hL (x) (hx : r x < 0) : qM A w x =
      qM A v x := by
    dsimp [v]
    simp only [qM]
    rw [← qiN hΩ hΩD α KAI.q3 U hx]
    exact heq x hx
  have hzero := qKg e lat hC hr
    (hw.add (hv.const_smul (-1 : ℝ)))
    (hwc.add ((KAJ.q3T (KAJ.q2.value U)).const_smul (-1 : ℝ)))
    hrp (hwp.add (hU.2.smul (-1))) hbounded hA
    (by
      intro x hx
      rw [qKe A (hw.contDiffAt (hΩ.mem_nhds hx))
        (hv.contDiffAt (hΩ.mem_nhds hx)), hL x hx]
      ring)
    hrL (by
      intro x hx
      have hb : v x = 0 := by
        dsimp [v]
        rw [KAJ.q1b (KAJ.q2.value U) hx.le]
        exact hU.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false,
          not_false_eq_true])
      simp only [hwzero x hx, hb, smul_zero, add_zero])
  intro x
  have hz := hzero x x.property
  change w x + (-1 : ℝ) * v x = 0 at hz
  dsimp [v] at hz
  rw [KAJ.q1b _ x.property] at hz
  linarith
theorem qq5515
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : q0 n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : KAJ.q2 (F := ℝ) hΩD α)
    (hU : U ∈ KAJ.q2.q2a e lat)
    (w : q0 n 4 → ℝ) (hw : ContDiff ℝ 2 w)
    (hwp : q6 e lat w) (hwzero : ∀ x, r x = 0 → w x = 0)
    (heq : ∀ x (hx : r x < 0), qM A w x =
      KAC.qr n (A x)
        (KAJ.q1.value (qN hΩD α KAI.q3 U) ⟨x, hΩD hx⟩)) :
    (∀ x : {x | r x ≤ 0}, w x = KAJ.q2.value U x) ∧
    (∀ x : {x | r x ≤ 0}, fderiv ℝ w x = KAJ.q2.qs U x) ∧
    (∀ x : {x | r x ≤ 0}, fderiv ℝ (fderiv ℝ w) x = KAJ.q2.qt U x) := by
  have hvalue := qq5514 e lat hC hr hrp hbounded A hA hrL
    U hU w hw.contDiffOn hw.continuous.continuousOn hwp hwzero heq
  exact ⟨hvalue, KAJ.q2.qnb
    (isOpen_lt hr.continuous continuous_const) hclosure U w hw hvalue⟩
end KAF
end
end
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAJ KAC KAE
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance qq7169 : NormedAddCommGroup ((q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7170 : NormedSpace ℝ ((q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7171 : NormedAddCommGroup ((q0 (n+1) 4) →L[ℝ] (q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance qq7172 : NormedSpace ℝ ((q0 (n+1) 4) →L[ℝ] (q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
def qLa
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : qR e lat r B₀ F₀ F₁)
    (f : KAJ.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat),
    ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2), ‖U‖ ≤ C*‖f‖ ∧
      U ∈ KAJ.q2.q2a e lat ∧
      ∀ x : {x | r x ≤ 0},
        KAC.qr (n+1) (q4 KAI.q3 (fun y => B₀ y+s.u y) x)
          (KAJ.q1.value (qN hΩK (d.exponent/2) KAI.q3 U) x) =
            KAJ.q1.value f.val x
theorem qY.qq5518
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    [huni : Fact (∃ C > 0, KAF.qLa e lat d C)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, qLa e lat d C := huni.out
end KAF
end
end
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAJ KAC KAE
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
scoped instance qq7173 : NormedAddCommGroup ((q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
scoped instance qq7174 : NormedSpace ℝ ((q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
scoped instance qq7175 : NormedAddCommGroup ((q0 (n+1) 4) →L[ℝ] (q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
scoped instance qq7176 : NormedSpace ℝ ((q0 (n+1) 4) →L[ℝ] (q0 (n+1) 4) →L[ℝ] ℝ) := inferInstance
def qcg
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : qR e lat r B₀ F₀ F₁)
    (f : KAJ.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat)
    (w : (q0 (n+1) 4) → ℝ), ContDiff ℝ 2 w → q6 e lat w →
    (∀ x, r x = 0 → w x = 0) →
    (∀ x (hx : r x < 0),
      qM (q4 KAI.q3 (fun y => B₀ y+s.u y)) w x =
        KAJ.q1.value f.val ⟨x,hΩK hx⟩) →
    ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2), ‖U‖ ≤ C*‖f‖ ∧
      U ∈ KAJ.q2.q2a e lat ∧
      (∀ x : {x | r x ≤ 0}, w x = KAJ.q2.value U x) ∧
      (∀ x : {x | r x ≤ 0}, fderiv ℝ w x = KAJ.q2.qs U x) ∧
      (∀ x : {x | r x ≤ 0}, fderiv ℝ (fderiv ℝ w) x = KAJ.q2.qt U x)
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem qY.qq5519
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {C : ℝ} (hsolve : qLa e lat d C) :
    qcg e lat d C := by
  intro s f w hw hwp hwzero hwL
  have hψ : ContDiff ℝ 2 (fun y => B₀ y+s.u y) := (hB₀.add s.smooth).of_le (by norm_num)
  have hψpos := qgb
    (hr.of_le (by simp)) hreg hψ (q7n hF₀ hF₁ s.t).continuous
    (fun x hx => q9N (hpos₀ x hx) (hpos₁ x hx) s.parameter)
    s.positive s.equation
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r (hr.of_le (by simp)) hreg]
  obtain ⟨c,hc,hclower⟩ := qK9 (by omega) e lat hK
    (hr.of_le (by simp)) hrper hbounded hψ (hBper.add s.periodic) hrpos hψpos
  obtain ⟨U,hUnorm,hU,hUL⟩ := hsolve s f
  refine ⟨U,hUnorm,hU,?_⟩
  apply qq5515 e lat hK (hr.of_le (by simp)) hrper hbounded
    hclosure (q4 KAI.q3 (fun y => B₀ y+s.u y))
    (fun x hx => hψpos x hx.le) (fun x hx => hc.trans_le (hclower x hx.le))
    U hU w hw hwp hwzero
  intro x hx
  exact (hwL x hx).trans (hUL ⟨x,hΩK hx⟩).symm
theorem qY.qq5520
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    [huni : Fact (∃ C > 0, KAF.qLa e lat d C)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : q6 e lat r) (hBper : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, qcg e lat d C := by
  obtain ⟨C,hC,hsolve⟩ := KAF.qY.qq5518
    e lat hK d hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  exact ⟨C,hC,KAF.qY.qq5519
    e lat hK d hr hB₀ hF₀ hF₁ hrper hBper hbounded hreg hrpos hpos₀ hpos₁ hsolve⟩
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAF
open KAI KAJ KAE KAD
theorem qq5521 {X : Type*} [Norm X] {P : X → Prop}
    {a b : ℝ} (h : ∃ x : X, ‖x‖ ≤ a ∧ P x) (hab : a ≤ b) :
    ∃ x : X, ‖x‖ ≤ b ∧ P x := by
  obtain ⟨x,hx,hP⟩ := h
  exact ⟨x,hx.trans hab,hP⟩
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qcg.qq5522
    {e : (q0 (n+1) 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : KAE.qY e lat r B₀ F₀ F₁ hΩK} {C : ℝ}
    (hsolve : qcg e lat d C)
    (s : qR e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (q0 (n+1) 4) → (q0 (n+1) 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (F : KAJ.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat)
    (hF : ∀ x, KAJ.q1.value F.val x = q82
      (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x) :
    ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2),
      ‖U‖ ≤ C*‖F‖ ∧ U ∈ KAJ.q2.q2a e lat ∧
      (∀ x : {x | r x ≤ 0}, KAD.qh (KAD.qh s.u T) S x = KAJ.q2.value U x) ∧
      (∀ x : {x | r x ≤ 0},
        fderiv ℝ (KAD.qh (KAD.qh s.u T) S) x = KAJ.q2.qs U x) ∧
      (∀ x : {x | r x ≤ 0},
        fderiv ℝ (fderiv ℝ (KAD.qh (KAD.qh s.u T) S)) x =
          KAJ.q2.qt U x) := by
  obtain ⟨hw,hwp,hwzero,heq⟩ := s.qq5499
    hr hreg hB₀ hF₀ hF₁ T S hT hS hTp hSp hTtan hStan
  exact hsolve s F (KAD.qh (KAD.qh s.u T) S)
    hw hwp hwzero (fun x hx => (heq x hx).trans (hF ⟨x,hΩK hx⟩).symm)
theorem qcg.qq5523
    {e : (q0 (n+1) 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : KAE.qY e lat r B₀ F₀ F₁ hΩK} {C B : ℝ}
    (hsolve : qcg e lat d C) (hC : 0 < C) (hB : 0 < B)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (q0 (n+1) 4) → (q0 (n+1) 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (hsource : ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ F : KAJ.q2L (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, KAJ.q1.value F.val x = q82
          (fun y => B₀ y+s.u y) B₀ (q1a F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ B) :
    ∃ M > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ KAJ.q2.q2a e lat ∧
        (∀ x : {x | r x ≤ 0}, KAD.qh (KAD.qh s.u T) S x = KAJ.q2.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (KAD.qh (KAD.qh s.u T) S) x = KAJ.q2.qs U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (KAD.qh (KAD.qh s.u T) S)) x =
            KAJ.q2.qt U x) := by
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hsource s
  exact qq5521
    (KAF.qcg.qq5522
      (n := n) (e := e) (lat := lat) (r := r) (B₀ := B₀) (F₀ := F₀) (F₁ := F₁)
      (hΩK := hΩK) (d := d) (C := C) hsolve s hr hreg hB₀ hF₀ hF₁
      T S hT hS hTp hSp hTtan hStan F eF)
    (mul_le_mul_of_nonneg_left nF hC.le)
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace KAF
open KAI KAJ KAE KAC KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem _root_.KAE.qY.qq5524
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    [hbg : Fact (KAF.BackgroundBound d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (_ : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (q0 (n+1) 4) → (q0 (n+1) 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (hclassical : ∃ C > 0, qcg e lat d C) :
    ∃ M > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ KAJ.q2.q2a e lat ∧
        (∀ x : {x | r x ≤ 0}, KAD.qh (KAD.qh s.u T) S x = KAJ.q2.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (KAD.qh (KAD.qh s.u T) S) x = KAJ.q2.qs U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (KAD.qh (KAD.qh s.u T) S)) x =
            KAJ.q2.qt U x) := by
  obtain ⟨B,hB,hsource⟩ := d.qL8 (by omega) e lat hK hr
    hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded
    (by obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0}); exact ⟨x,x.property⟩)
    hreg hpos₀ hpos₁ T S hT hS hTp hSp
  obtain ⟨C,hC,hsolve⟩ := hclassical
  exact KAF.qcg.qq5523
    (n := n) (e := e) (lat := lat) (r := r) (B₀ := B₀) (F₀ := F₀) (F₁ := F₁)
    (hΩK := hΩK) (d := d) (C := C) (B := B) hsolve hC hB
    (hr.of_le (by simp)) hreg (hB₀.of_le (by norm_num))
    (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) T S
    (hT.of_le (by norm_num)) (hS.of_le (by norm_num)) hTp hSp hTtan hStan hsource
theorem _root_.KAE.qY.qLb
    (e : (q0 (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : KAE.qY e lat r B₀ F₀ F₁ hΩK)
    [huni : Fact (∃ C > 0, KAF.qLa e lat d C)]
    [hbg : Fact (KAF.BackgroundBound d)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : q6 e lat r) (hBp : q6 e lat B₀)
    (hp₀ : q6 e lat F₀) (hp₁ : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (q0 (n+1) 4) → (q0 (n+1) 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : q6 e lat T) (hSp : q6 e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0) :
    ∃ M > 0, ∀ s : qR e lat r B₀ F₀ F₁,
      ∃ U : KAJ.q2 (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ KAJ.q2.q2a e lat ∧
        (∀ x : {x | r x ≤ 0}, KAD.qh (KAD.qh s.u T) S x = KAJ.q2.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (KAD.qh (KAD.qh s.u T) S) x = KAJ.q2.qs U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (KAD.qh (KAD.qh s.u T) S)) x =
            KAJ.q2.qt U x) := by
  apply d.qq5524 (n := n) e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T S hT hS hTp hSp hTtan hStan
  exact KAF.qY.qq5520 (n := n) e lat hK d hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
end KAF
end
end

open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1

open KAF KAJ KAC KAI KAE KAD OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1
open Filter Set
open scoped Topology ContDiff ComplexOrder ENNReal
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro m hm
  obtain _ | n := m
  · omega
  dsimp only
  intro P V ι _ _ _ _ _ _ _ e lat K hK r hr hrp hbounded hreg hrpos hx B₀ F hB₀ hF hBp hFp hbase hdet hpos α ha ha1 hprior huni hforce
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
  let d : KAE.qY e lat r B₀ (q7o B₀ r) F hΩD := {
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
  letI : Fact (BackgroundBound d) := ⟨by
    intro T S hT hS hTp hSp
    obtain ⟨R,_,hR,hb⟩ := ((forcingConstant (n+1) e lat r B₀ F α T S).exists.choose_spec ⊤).mp
      (hforce T S hT hS hTp hSp)
    refine ⟨R,hR,?_⟩
    intro sol
    obtain ⟨f,g,hp,hd,hf,hn⟩ := hb sol.t sol.parameter sol.u
      ⟨sol.smooth,sol.periodic,sol.zero,sol.positive,sol.equation⟩
    exact ⟨⟨⟨(f,g),hd⟩,hp⟩,hf,hn⟩⟩
  obtain ⟨M,hM,hbnd⟩ := huni
  letI : Fact (∃ c > 0, qLa e lat d c) := ⟨by
    refine ⟨M,hM,?_⟩
    intro sol f
    obtain ⟨N,hN,_,solve⟩ :=
      ((linearConstant (n+1) e lat r (B₀+sol.u) (α/2)).exists.choose_spec (ENNReal.ofReal M)).mp
        (hbnd sol.t sol.parameter sol.u sol.smooth sol.periodic sol.zero
          (by simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1]; exact sol.positive) (by simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1]; exact sol.equation))
    dsimp only at solve
    simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1] at solve
    obtain ⟨v,w,u,q,hbound,hper,ht,hhol,hder,he⟩ :=
      solve f.val.val.1 f.val.val.2 f.property f.val.property
    let V₀ : q2 (F := ℝ) hΩD (α/2) :=
      ⟨(v,w,⟨(u,q),hhol⟩),
        (show _ ∧ _ from ⟨fun x hx => (hder ⟨x, hΩD hx⟩ hx).1,
          fun x hx => (hder ⟨x, hΩD hx⟩ hx).2⟩)⟩
    refine ⟨V₀, ?_, (show _ ∧ _ from ⟨ht,hper⟩), he⟩
    exact le_trans (show ‖V₀‖ ≤ N * ‖f‖ from hbound)
      (mul_le_mul_of_nonneg_right ((ENNReal.ofReal_lt_ofReal_iff hM).mp hN).le (norm_nonneg f))⟩
  intro U W hU hW hUp hWp htU htW
  obtain ⟨M,hM,hsol⟩ := d.qLb e lat hK hr (hB₀.of_le (by simp))
    (hF₀.of_le (by simp)) (hF.of_le (by simp)) hrp hBp hp₀ hFp hbounded hreg hrpos hpos₀ hpos
    U W hU hW hUp hWp htU htW
  apply ((tangentConstant (n+1) e lat r B₀ F α U W).exists.choose_spec ⊤).mpr
  dsimp only
  simp only [(quaternionSymbol (n+1)).exists.choose_spec.1, (pfaffianVariation (n+1)).exists.choose_spec.1]
  refine ⟨M, ENNReal.ofReal_lt_top, hM, ?_⟩
  rintro t ht u ⟨hu,hup,hz,hpo,he⟩
  obtain ⟨V,hV,hmem,h₀,h₁,h₂⟩ := hsol ⟨t,ht,u,hu,hup,hz,hpo,he⟩
  refine ⟨V.val.1,V.val.2.1,V.val.2.2.val.1,V.val.2.2.val.2,hV,V.val.2.2.property,?_,
    hmem.1,hmem.2,h₀,h₁,h₂⟩
  intro x hx
  exact ⟨V.property.1 x.val hx,V.property.2 x.val hx⟩
