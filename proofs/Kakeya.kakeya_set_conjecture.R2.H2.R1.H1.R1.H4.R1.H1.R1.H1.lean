import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H4_R1_H1_R1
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
section
open Filter
open scoped Topology
theorem ContinuousLinearMap.IsInvertible.eventually_nhds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace E] {T : E →L[ℝ] F} (h : T.IsInvertible) :
    ∀ᶠ S in 𝓝 T, S.IsInvertible :=
  (show IsOpen {S : E →L[ℝ] F | S.IsInvertible} from ContinuousLinearEquiv.isOpen).eventually_mem h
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
end KAC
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
end KAC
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
open KAI KAC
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
    (∑ i, ((C * KAI.outer g) i i).re) = (qC C g).re := by
  simp only [Matrix.mul_apply, KAI.outer, qC, q8y]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using qhb (C i j * g j) (star (g i))
theorem qzC {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ)
    (hA : (KAC.q8 A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < KAC.qa n A) (hg : g ≠ 0) :
    0 < KAC.qr n A (KAI.outer g) := by
  have hC := KAC.qf8 n A C hA hAC
  have hq := (KAC.qad (KAC.q51 hC.isHermitian)).mp hC g hg
  rw [KAC.qf7 n A (KAI.outer g) C (KAC.q51 hA.isHermitian)
    (KAI.qcn g) hAC hCA, qTj]
  exact mul_pos hdet hq
theorem qTk {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (KAI.qZ (m := Fin n) e))
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAC.q8 A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < KAC.qa n A) (ξ : Fin n × Fin s → ℝ) (hξ : ξ ≠ 0) :
    0 < KAC.qr n A (KAI.qW e (fun i j ↦ ξ i * ξ j)) := by
  rw [KAI.qdU]
  apply qzC A C _ hA hAC hCA hdet
  intro hg
  apply hξ
  apply he
  rw [hg]
  funext a
  simp [KAI.qZ]
theorem qTl {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAC.q8 A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < KAC.qa n A) (ξ : Fin n × Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    0 < KAC.qr n A (KAI.qW KAI.q3 (fun i j ↦ ξ i * ξ j)) :=
  qTk KAI.q3 KAI.qkB A C hA hAC hCA hdet ξ hξ
end KAF
end
end
section
open Set Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
theorem qzE {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    qC C (r • g) = r ^ 2 • qC C g := by
  simp [qC, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]
end KAF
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
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
theorem qBm {n : ℕ}
    {f g r : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : q0 n 4}
    (hrpos : (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (KAC.q8 (q4 KAI.q3 g x - q4 KAI.q3 f x)).PosDef := by
  let F : q0 n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := KAC.qpd KAI.q3
    (qpb hF hmax)
  have hn : KAI.qW KAI.q3 (-qT F x) = -q4 KAI.q3 F x := by
    rw [← neg_one_smul ℝ (qT F x), KAI.q9b]
    simp only [q4, neg_one_smul]
  rw [hn] at hN
  have hHF : q4 KAI.q3 F x =
      q4 KAI.q3 f x + (-1 : ℝ) • q4 KAI.q3 g x +
        ε • q4 KAI.q3 r x := by
    dsimp only [F]
    rw [q5J KAI.q3 (hf.add (hg.const_smul (-1 : ℝ))) hr,
      q5J KAI.q3 hf hg]
  have hgap : q4 KAI.q3 g x - q4 KAI.q3 f x =
      -q4 KAI.q3 F x + ε • q4 KAI.q3 r x := by
    rw [hHF]
    module
  rw [hgap, KAC.q5Y, KAC.q49]
  exact Matrix.PosDef.posSemidef_add hN (hrpos.smul hε)
section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end Lattice
end KAF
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
theorem qq3850 {n : ℕ}
    {f g r : q0 n 4 → ℝ} {x : q0 n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hr : ContDiffAt ℝ 2 r x)
    {ε : ℝ} (hε : 0 < ε)
    (hrpos : (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (KAC.q8 (q4 KAI.q3 g x - q4 KAI.q3 f x)).PosDef := by
  obtain ⟨f', hf', hfeq⟩ := q73 hf
  obtain ⟨g', hg', hgeq⟩ := q73 hg
  obtain ⟨r', hr', hreq⟩ := q73 hr
  have heq : (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) =ᶠ[𝓝 x]
      (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) := by
    filter_upwards [hfeq, hgeq, hreq] with y hfy hgy hry
    rw [hfy, hgy, hry]
  have hm : IsLocalMax (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) x := by
    have heqx : (f' x + (-1 : ℝ) • g' x) + ε • r' x =
        (f x + (-1 : ℝ) • g x) + ε • r x := heq.self_of_nhds
    filter_upwards [hmax, heq] with y hy heqy
    rw [heqy, heqx]
    exact hy
  have hR : (KAC.q8 (q4 KAI.q3 r' x)).PosDef := by
    rwa [q40 KAI.q3 hreq]
  have hh := qBm hf' hg' hr' hε hR hm
  simpa only [q40 KAI.q3 hgeq,
    q40 KAI.q3 hfeq] using hh
end KAF
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
open KAI KAC
theorem qq3911 {n : ℕ} (hn : 1 ≤ n)
    {f g r : q0 n 4 → ℝ} {K : Set (q0 n 4)}
    (p : q0 n 4 → q0 n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      KAC.qa n (q4 KAI.q3 g x) ≤ KAC.qa n (q4 KAI.q3 f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : q0 n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContinuousOn F {x | r x ≤ 0} :=
      (hfc.add (hgc.const_smul (-1 : ℝ))).add (hr.continuous.continuousOn.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hF.mono hKD)
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := qie p hr.continuous hrep hFp hyneg hmax
      have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
      have hgap := qq3850
        (hf.contDiffAt (hΩ.mem_nhds hyneg)) (hg.contDiffAt (hΩ.mem_nhds hyneg))
        hr.contDiffAt hε (hrpos y hyneg) hlocal
      have hne : q4 KAI.q3 g y ≠ q4 KAI.q3 f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, KAC.q8, KAC.q2k] at hr
      have hlt := KAC.qpf
        (q4 KAI.q3 f y) (q4 KAI.q3 g y)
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
theorem qs0 {n : ℕ} (hn : 1 ≤ n)
    (e : q0 n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : q0 n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : q6 e b r) (hfper : q6 e b f)
    (hgper : q6 e b g)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      KAC.qa n (q4 KAI.q3 g x) ≤ KAC.qa n (q4 KAI.q3 f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact qq3911 hn (q2A e b)
    (q3Y e b hC hr.continuous) inter_subset_right hf hg hr hfc hgc
    (fun x hx ↦ q4F e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd
theorem qma {n : ℕ} (hn : 1 ≤ n)
    (e : q0 n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : q0 n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : q6 e b r) (hfper : q6 e b f)
    (hgper : q6 e b g)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 f x)).PosDef)
    (hgpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 g x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      KAC.qa n (q4 KAI.q3 f x) = KAC.qa n (q4 KAI.q3 g x))
    (hbd : ∀ x, r x = 0 → f x = g x) : ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  apply le_antisymm
  · exact qs0 hn e b hC hf hg hr hfc hgc hbounded
      hrper hfper hgper hrpos hfpos (fun z hz ↦ (hdet z hz).ge)
      (fun z hz ↦ (hbd z hz).le) x hx
  · exact qs0 hn e b hC hg hf hr hgc hfc hbounded
      hrper hgper hfper hrpos hgpos (fun z hz ↦ (hdet z hz).le)
      (fun z hz ↦ (hbd z hz).ge) x hx
end Lattice
end KAF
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
namespace KAK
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
  let J := KAK.q1.ofBounded hα B (fun x y ↦ hh x x.property y y.property)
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
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK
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
  have hb₂ : ‖f.val.2.2‖ ≤ C := KAK.q1.q4S hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)
end q2
end KAK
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
theorem map_sum_eq (L : F →L[ℝ] G) (a b c : q1 X F α) (h : a + b = c) :
    q1.mapCLM L a + q1.mapCLM L b = q1.mapCLM L c :=
  (map_add (q1.mapCLM L) a b).symm.trans (congrArg (q1.mapCLM L) h)
@[simp] theorem qq5984 (L : F →L[ℝ] G) (f : q1 X F α) (x : X) :
    q1.value (q1.mapCLM L f) x = L (q1.value f x) := rfl
end KAK.q1
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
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
def qN {m s : ℕ} {Ω K : Set (q0 m s)}
    (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q) :
    KAK.q2 (F := ℝ) hΩK α →L[ℝ] KAK.q1 K (Matrix (Fin m) (Fin m) Q) α :=
  (KAK.q1.mapCLM (q1P e)).comp KAK.q2.q2w
theorem qiN {m s : ℕ} {Ω K : Set (q0 m s)}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q)
    (f : KAK.q2 (F := ℝ) hΩK α) {x : q0 m s} (hx : x ∈ Ω) :
    KAK.q1.value (qN hΩK α e f) ⟨x, hΩK hx⟩ =
      q4 e (KAK.qc (KAK.q2.value f)) x := by
  change KAI.qW e (fun i j ↦ KAK.q2.qt f ⟨x, hΩK hx⟩
    (qd i) (qd j)) = _
  rw [← (KAK.q2.q7K hΩ f hx).2]
  rfl
end KAF
end
end
section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace KAG
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
def q6t (L : T →+ E) (φ : E → ℝ) (x : E) : ℝ :=
  ∑' z, φ (x + L z)
omit [NormedSpace ℝ E] in
theorem qsj (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    LocallyFinite (fun z : T ↦ Function.support (fun x ↦ φ (x + L z))) := by
  obtain ⟨R, hR, hbound⟩ := hφ.isBounded.exists_pos_norm_le
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖+1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hnorm := hbound (y + L z) (subset_tsupport _ hy)
  have hxy : ‖y-x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y-x) x
  have hz : ‖L z‖ ≤ ‖y+L z‖ + ‖y‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (y+L z) y
  change ‖L z‖ ≤ R + (‖x‖+1)
  linarith
omit [NormedSpace ℝ E] in
theorem qmh (L : T →+ E) (φ : E → ℝ) (k : T) (x : E) :
    q6t L φ (x + L k) = q6t L φ x := by
  classical
  simpa only [q6t, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ φ (x + L z))
end KAG
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAM
open KAG
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem qsl (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} {q : ℕ} (hφ : ContDiff ℝ q φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ q (KAG.q6t L φ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U,hU,hfin⟩ := KAG.qsj L hL hc x
  have heq : KAG.q6t L φ =ᶠ[𝓝 x]
      (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y,hne,hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hφ.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq
omit [NormedSpace ℝ E] in
theorem qsm (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hc : HasCompactSupport φ) (x : E) :
    Summable (fun z ↦ φ (x + L z)) := by
  have hf : (Function.support (fun z ↦ φ (x + L z))).Finite :=
    (KAG.qsj L hL hc).point_finite x
  exact summable_of_hasFiniteSupport hf
def qaL (t : ℝ) : ℝ := Real.smoothTransition (2*t-1) / t
theorem qsn : ContDiff ℝ ∞ qaL := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : qaL =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
      simp [qaL,Real.smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith)]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div
      contDiffAt_id ht)
theorem qso {t : ℝ} (ht : 1 ≤ t) : qaL t * t = 1 := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
  simp [qaL,Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith),ht0]
end KAM
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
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
open Set Module Metric
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace KAJ
open KAF
variable {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
theorem qsW
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (hu : ∀ j, KAF.q6 e b (u j))
    {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ S : Set E, IsCompact S → ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ S → ‖u j x‖ ≤ C) ∧
      (∀ j x, x ∈ S → ∀ y, y ∈ S → ‖u j x-u j y‖ ≤ C*dist x y^α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, r x ≤ 0 → ‖u j x‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖u j x-u j y‖ ≤ C*dist x y^α) := by
  let S := KAF.q1S e b K r
  have hS : IsCompact S := KAF.q3Y e b hK hr
  obtain ⟨C,hC,hCB,hCH⟩ := hb (cthickening 1 S) hS.cthickening
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  have hB j x (hx : r x ≤ 0) : ‖u j x‖ ≤ C := by
    rw [← (hu j).representative x]
    exact hCB j _ (hsub (KAF.q4F e b hrp hbounded hx))
  have hH := KAF.qez e b hrp hbounded u hu hα hC.le hC.le hB
    (fun j x hx y hy ↦ hCH j x hx.1 y hy.1)
  refine ⟨C+2*C,by positivity,?_,hH⟩
  intro j x hx
  exact (hB j x hx).trans (by linarith)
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
end KAF
end
end
section
open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Metric Module
noncomputable section
namespace KAE
open KAF KAK
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem qq4283
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ (f : E → F) (T : KAK.q1 {x | r x ≤ 0} F α) (M : ℝ),
      0 ≤ M → KAF.q6 e b f →
      (∀ x ∈ closedBall 0 R, DifferentiableAt ℝ f x) →
      (∀ x ∈ closedBall 0 R, ‖f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 R, ‖fderiv ℝ f x‖ ≤ M) →
      (∀ x, KAK.q1.value T x = f x) → ‖T‖ ≤ 4 * M := by
  let S := KAF.q1S e b K r
  have hS : IsCompact S := KAF.q3Y e b hK hr
  obtain ⟨R₀,hR₀⟩ := hS.cthickening.exists_bound_of_continuousOn
    (f := fun x : E => x) continuous_id.continuousOn
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hball : cthickening 1 S ⊆ closedBall 0 R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using (hR₀ x hx).trans (le_max_left R₀ 1)
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  refine ⟨R,hR,?_⟩
  intro f T M hM hp hd hf hD hT
  have hnorm (x) (hx : r x ≤ 0) : ‖f x‖ ≤ M := by
    rw [← hp.representative x]
    exact hf _ (hball (hsub (KAF.q4F e b hrp hbounded hx)))
  have hlocal : ∀ x ∈ cthickening 1 S, ∀ y ∈ cthickening 1 S,
      ‖f x-f y‖ ≤ (2*M)*dist x y^α := by
    intro x hx y hy
    by_cases hxy : dist x y ≤ 1
    · have h := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        hd hD (hball hy) (hball hx)
      have hm : ‖f x-f y‖ ≤ M*dist x y := by simpa only [dist_eq_norm] using h
      have hpw := Real.self_le_rpow_of_le_one dist_nonneg hxy hα1
      exact hm.trans ((mul_le_mul_of_nonneg_left hpw hM).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hpw : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hxy) hα
      have hn : ‖f x-f y‖ ≤ 2*M := (norm_sub_le _ _).trans
        (by linarith [hf x (hball hx),hf y (hball hy)])
      exact hn.trans (le_mul_of_one_le_right (by positivity) hpw)
  have hholder := KAF.qez e b hrp hbounded
    (fun _ : Unit => f) (fun _ => hp) hα (by positivity : 0 ≤ 2*M) hM
    (fun _ => hnorm) (fun _ x hx y hy => hlocal x hx.1 y hy.1)
  apply KAK.q1.q4S hα (by positivity : 0 ≤ 4*M)
  · intro x
    rw [hT]
    exact (hnorm x x.property).trans (by linarith)
  · intro x y
    rw [hT,hT]
    simpa only [show 2*M+2*M = 4*M by ring,Subtype.dist_eq] using
      hholder () x x.property y y.property
end KAE
end
end
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace KAE
open KAF KAK
variable {E P V F I A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
  [TopologicalSpace A]
def qsY {S : Set E} (f : A → E → F)
    (hf : Continuous (fun z : A × E => f z.1 z.2)) (a : A) : C(S,F) :=
  ⟨fun x => f a x, hf.comp (continuous_const.prodMk continuous_subtype_val)⟩
omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] in
theorem qEc {S : Set E} [CompactSpace S]
    (f : A → E → F) (hf : Continuous (fun z : A × E => f z.1 z.2)) :
    Continuous (qsY (S := S) f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
theorem qEd
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (f : A → E → F) (T : A → KAK.q1 {x | r x ≤ 0} F α)
    (hf : Continuous (fun z : A × E => f z.1 z.2))
    (hD : Continuous (fun z : A × E => fderiv ℝ (f z.1) z.2))
    (hd : ∀ a x, DifferentiableAt ℝ (f a) x)
    (hp : ∀ a, KAF.q6 e b (f a))
    (hT : ∀ a x, KAK.q1.value (T a) x = f a x) : Continuous T := by
  obtain ⟨R,hR,hcontrol⟩ := qq4283
    (F := F) e b hK hr hrp hbounded hα hα1
  let S := closedBall (0 : E) R
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let c := qsY (S := S) f hf
  let d := qsY (S := S) (fun a x => fderiv ℝ (f a) x) hD
  have hc : Continuous c := qEc f hf
  have hdc : Continuous d := qEc _ hD
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hce : ∀ᶠ t in 𝓝 a, dist (c t) (c a) < ε/8 :=
    (Metric.tendsto_nhds.mp (hc.continuousAt (x := a))) (ε/8) (by positivity)
  have hde : ∀ᶠ t in 𝓝 a, dist (d t) (d a) < ε/8 :=
    (Metric.tendsto_nhds.mp (hdc.continuousAt (x := a))) (ε/8) (by positivity)
  filter_upwards [hce,hde] with t ht hdt
  have hB x (hx : x ∈ S) : ‖f t x-f a x‖ ≤ ε/8 := by
    have h := ContinuousMap.norm_coe_le_norm (c t-c a) ⟨x,hx⟩
    exact h.trans (le_of_lt (by simpa only [dist_eq_norm] using ht))
  have hDB x (hx : x ∈ S) : ‖fderiv ℝ (f t) x-fderiv ℝ (f a) x‖ ≤ ε/8 := by
    have h := ContinuousMap.norm_coe_le_norm (d t-d a) ⟨x,hx⟩
    exact h.trans (le_of_lt (by simpa only [dist_eq_norm] using hdt))
  have hnorm := hcontrol (fun x => f t x-f a x) (T t-T a) (ε/8) (by positivity)
    (fun x l => by dsimp only; rw [hp t x l,hp a x l])
    (fun x _ => (hd t x).sub (hd a x)) hB
    (fun x hx => by
      have he : fderiv ℝ (fun x => f t x-f a x) x =
          fderiv ℝ (f t) x-fderiv ℝ (f a) x := by
        simpa only [Pi.sub_apply] using! fderiv_sub (hd t x) (hd a x)
      rw [he]
      exact hDB x hx)
    (fun x => by change KAK.q1.value (T t) x-KAK.q1.value (T a) x = _; rw [hT,hT])
  rw [dist_eq_norm]
  exact hnorm.trans_lt (by linarith)
end KAE
end
end
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace KAK.q1
variable {X F G H : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ}
local instance qq5997 : NormedAddCommGroup (G →L[ℝ] H) := inferInstance
local instance qq5998 : NormedSpace ℝ (G →L[ℝ] H) := inferInstance
def bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : q1 X F α) (g : q1 X G α) : q1 X H α :=
  q1.action hα (q1.map L f) g
@[simp] theorem qEe (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : q1 X F α) (g : q1 X G α) (x : X) :
    q1.value (q1.bilinear hα L f g) x = L (q1.value f x) (q1.value g x) := rfl
theorem qmJ (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : q1 X F α) (g : q1 X G α) :
    ‖q1.bilinear hα L f g‖ ≤ (2 * ‖L‖) * ‖f‖ * ‖g‖ := by
  calc
    _ ≤ 2 * ‖q1.map L f‖ * ‖g‖ := q1.q4T hα _ _
    _ ≤ 2 * (‖L‖ * ‖f‖) * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q1.norm_map_le L f) (by norm_num))
        (norm_nonneg g)
    _ = _ := by ring
def qq4284 (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    q1 X F α →ₗ[ℝ] q1 X G α →ₗ[ℝ] q1 X H α where
  toFun f := q1.qCE hα (q1.map L f)
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change L (q1.value f x + q1.value g x) (q1.value h x) =
      L (q1.value f x) (q1.value h x) + L (q1.value g x) (q1.value h x)
    rw [map_add]
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    apply q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change L (c • q1.value f x) (q1.value h x) = c • L (q1.value f x) (q1.value h x)
    rw [map_smul]
    rfl
def qj7 (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    q1 X F α →L[ℝ] q1 X G α →L[ℝ] q1 X H α :=
  (q1.qq4284 hα L).mkContinuous₂ (2 * ‖L‖) (q1.qmJ hα L)
@[simp] theorem qq5999 (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : q1 X F α) (g : q1 X G α) (x : X) :
    q1.value (q1.qj7 hα L f g) x = L (q1.value f x) (q1.value g x) := rfl
theorem qmK (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : q1 X F α × q1 X G α ↦ q1.bilinear hα L p.1 p.2) :=
  (q1.qj7 hα L).isBoundedBilinearMap.contDiff
end KAK.q1
end
end
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace KAK.q1
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}
def constant (c : F) : q1 X F α := by
  refine ⟨(BoundedContinuousFunction.const X c, 0), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • (0 : F) = c - c
  simp
@[simp] theorem qj8 (c : F) (x : X) :
    q1.value (q1.constant (α := α) c) x = c := rfl
@[simp] theorem qq4285 {ι : Type*} (s : Finset ι) (f : ι → q1 X F α) (x : X) :
    q1.value (∑ i ∈ s, f i) x = ∑ i ∈ s, q1.value (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, q1.qfV, BoundedContinuousFunction.add_apply, ih,
      Finset.sum_insert hi]
section ComplexProducts
variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def qg7 (hα : 0 ≤ α) (l : List ι) (f : ι → q1 X ℂ α) : q1 X ℂ α :=
  l.foldr (fun i g ↦ q1.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) (f i) g) (q1.constant 1)
@[simp] theorem qq4286 (hα : 0 ≤ α) (l : List ι)
    (f : ι → q1 X ℂ α) (x : X) :
    q1.value (q1.qg7 hα l f) x = (l.map (fun i ↦ q1.value (f i) x)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change q1.value (f i) x * q1.value (q1.qg7 hα l f) x = _
    rw [ih]
    rfl
theorem qq4287 (hα : 0 ≤ α) (l : List ι) (n : ℕ∞ω)
    {f : ι → Y → q1 X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ q1.qg7 hα l (fun i ↦ f i y)) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    have hp : ContDiff ℝ n (fun y : Y ↦ (f i y, q1.qg7 hα l (fun j ↦ f j y))) :=
      (hf i).prodMk ih
    change ContDiff ℝ n ((fun p : q1 X ℂ α × q1 X ℂ α ↦
      q1.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) p.1 p.2) ∘
      (fun y : Y ↦ (f i y, q1.qg7 hα l (fun j ↦ f j y))))
    exact (q1.qmK (X := X) hα (ContinuousLinearMap.mul ℝ ℂ) n).comp hp
def qmL (hα : 0 ≤ α) (s : Finset ι) (f : ι → q1 X ℂ α) : q1 X ℂ α :=
  q1.qg7 hα s.toList f
@[simp] theorem qq4288 (hα : 0 ≤ α) (s : Finset ι)
    (f : ι → q1 X ℂ α) (x : X) :
    q1.value (q1.qmL hα s f) x = ∏ i ∈ s, q1.value (f i) x := by
  rw [q1.qmL, q1.qq4286, Finset.prod_map_toList]
theorem qq4289 (hα : 0 ≤ α) (s : Finset ι) (n : ℕ∞ω)
    {f : ι → Y → q1 X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ q1.qmL hα s (fun i ↦ f i y)) :=
  q1.qq4287 hα s.toList n hf
end ComplexProducts
end KAK.q1
end
end
section
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace KAK
open KAC
def qq4290 (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] Quaternion ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (show (Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] Quaternion ℝ) from
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }).continuous_of_finiteDimensional
def qEf (n : ℕ) (i j : Fin n × Fin 2) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℂ :=
  (KAC.qkx i.2 j.2).comp (qq4290 n i.1 j.1)
variable {X : Type*} [MetricSpace X] {α : ℝ}
def qj9 (hα : 0 ≤ α) (n : ℕ)
    (A : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : q1 X ℂ α :=
  KAK.q1.map (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))
    (∑ σ : Equiv.Perm (Fin n × Fin 2),
      KAK.q1.map (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))
        (KAK.q1.qmL hα Finset.univ (fun i : Fin n ↦
          KAK.q1.map (qEf n (σ (i, 0)) (σ (i, 1))) A)))
@[simp] theorem qq4291 (hα : 0 ≤ α) (n : ℕ)
    (A : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    KAK.q1.value (qj9 hα n A) x = KAC.q3G n (KAC.q3W (KAK.q1.value A x)) := by
  simp only [qj9, KAK.q1.qCG, KAK.q1.qq4285,
    KAK.q1.qq4288, ContinuousLinearMap.mul_apply', KAC.q3G]
  rfl
theorem qq4292 (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (qj9 (X := X) hα n) := by
  unfold qj9
  apply (KAK.q1.mapCLM (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))).contDiff.comp
  apply ContDiff.sum
  intro σ hσ
  apply (KAK.q1.mapCLM (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))).contDiff.comp
  exact KAK.q1.qq4289 hα Finset.univ k (fun i ↦
    (KAK.q1.mapCLM (qEf n (σ (i, 0)) (σ (i, 1)))).contDiff)
def q3z (hα : 0 ≤ α) (n : ℕ)
    (A : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : q1 X ℝ α :=
  KAK.q1.map Complex.reCLM (qj9 hα n A)
@[simp] theorem qaS (hα : 0 ≤ α) (n : ℕ)
    (A : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    KAK.q1.value (q3z hα n A) x = KAC.qa n (KAK.q1.value A x) := by
  rw [q3z, KAK.q1.qCG, qq4291]
  rfl
theorem qja (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (q3z (X := X) hα n) :=
  (KAK.q1.mapCLM Complex.reCLM).contDiff.comp (qq4292 hα n k)
end KAK
end
end
section
open scoped Matrix.Norms.Elementwise ContDiff BoundedContinuousFunction
noncomputable section
namespace KAK
open KAC
variable {X : Type*} [MetricSpace X] {α : ℝ}
def qEg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : X) :
    q1 X F α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp KAK.q1.q4H
@[simp] theorem qq4293 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : X) (f : q1 X F α) : qEg x f = KAK.q1.value f x := rfl
theorem qq4294 (hα : 0 ≤ α) (n : ℕ)
    (A D : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    KAK.q1.value (fderiv ℝ (q3z hα n) A D) x =
      KAC.qr n (KAK.q1.value A x) (KAK.q1.value D x) := by
  have hp : HasDerivAt (fun t : ℝ ↦ A + t • D) D 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add A
  have hF := ((qja (X := X) hα n 1).differentiable
    (by norm_num) (A + (0 : ℝ) • D)).hasFDerivAt
  have hc := hF.comp_hasDerivAt 0 hp
  have he := (qEg (α := α) (F := ℝ) x).hasFDerivAt.comp_hasDerivAt 0 hc
  have he' : HasDerivAt (fun t : ℝ ↦ KAC.qa n (KAK.q1.value (A + t • D) x))
      (KAK.q1.value (fderiv ℝ (q3z hα n) A D) x) 0 := by
    simpa only [Function.comp_def, qq4293, qaS,
      zero_smul, add_zero] using he
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ KAK.q1.value (A + t • D) x i j)
        (KAK.q1.value D x i j) 0 := by
    change HasDerivAt (fun t : ℝ ↦ KAK.q1.value A x i j + t • KAK.q1.value D x i j)
      (KAK.q1.value D x i j) 0
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (KAK.q1.value D x i j)).const_add
        (KAK.q1.value A x i j)
  have hr := KAC.qbj n (fun t : ℝ ↦ KAK.q1.value (A + t • D) x)
    (KAK.q1.value D x) 0 hentry
  exact he'.unique (by simpa only [zero_smul, add_zero] using hr)
end KAK
end
end
section
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace KAF
open KAI KAK KAC
variable {m s : ℕ} {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6000 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) :=
  inferInstance
local instance qq6001 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  inferInstance
local instance qq6002 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6003 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6004 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
def q44 (hα : 0 ≤ α) (e : Fin s → Q)
    (f : KAK.q2 (F := ℝ) hΩK α) : KAK.q1 K ℝ α :=
  KAK.q3z hα m (qN hΩK α e f)
theorem qsZ (hα : 0 ≤ α) (e : Fin s → Q) (k : ℕ∞ω) :
    ContDiff ℝ k (q44 (hΩK := hΩK) hα e) :=
  (KAK.qja hα m k).comp (qN hΩK α e).contDiff
theorem qq4295 (hΩ : IsOpen Ω) (hα : 0 ≤ α) (e : Fin s → Q)
    (f : KAK.q2 (F := ℝ) hΩK α) {x : q0 m s} (hx : x ∈ Ω) :
    KAK.q1.value (q44 hα e f) ⟨x, hΩK hx⟩ =
      KAC.qa m (q4 e (KAK.qc (KAK.q2.value f)) x) := by
  rw [q44, KAK.qaS, qiN hΩ hΩK α e f hx]
end KAF
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAK
open KAF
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
    (hΩper : KAF.q6 e b (fun x ↦ x ∈ Ω))
    (hKper : KAF.q6 e b (fun x ↦ x ∈ K))
    {f : E → F} (hf : KAF.q6 e b f) (g : K →ᵇ F)
    (heq : EqOn (qc g) f Ω) :
    KAF.q6 e b (qc g) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have hKmap : MapsTo (fun y : E ↦ t + y) K K := by
    intro y hy
    have h := hKper y l
    rw [KAF.q3j] at h
    exact h.mpr hy
  have hΩmap : MapsTo (fun y : E ↦ t + y) Ω Ω := by
    intro y hy
    have h := hΩper y l
    rw [KAF.q3j] at h
    exact h.mpr hy
  have hi : EqOn (fun y : E ↦ qc g (t + y))
      (qc g) Ω := by
    intro y hy
    calc
      qc g (t + y) = f (t + y) := heq (hΩmap hy)
      _ = f y := by simpa only [KAF.q3j] using hf y l
      _ = qc g y := (heq hy).symm
  have hc : ContinuousOn (fun y : E ↦ qc g (t + y)) K :=
    (q3T g).comp
      (continuous_const.add continuous_id).continuousOn hKmap
  have hk := hi.of_subset_closure hc (q3T g) hΩK hKΩ
  rw [KAF.q3j]
  by_cases hx : x ∈ K
  · exact hk hx
  · have htx : t + x ∉ K := by
      have h := hKper x l
      rw [KAF.q3j] at h
      exact fun ht ↦ hx (h.mp ht)
    change qc g (t + x) = qc g x
    simp [qc, KAF.q5y, hx, htx]
namespace q2
local instance qq6005 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6006 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6007 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq6008 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
omit [Fintype ι] in
theorem qq4296 (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : KAF.q6 e b (fun x ↦ x ∈ Ω))
    (hKper : KAF.q6 e b (fun x ↦ x ∈ K))
    (u : q2 (F := F) hΩK α)
    (hu : KAF.q6 e b (qc (q2.value u))) :
    KAF.q6 e b
      (qc (F := E →L[ℝ] E →L[ℝ] F) (q2.qt u)) := by
  apply qmM hΩK hKΩ hΩper hKper hu.fderiv.fderiv
  intro x hx
  rw [q1b _ (hΩK hx)]
  exact (q2.q7K hΩ u hx).2.symm
end q2
end KAK
end
end
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAI KAK KAC
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : q0 m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem qq4297
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : KAK.q2 (F := ℝ) hΩK α)
    (hf : q6 e b (KAK.qc (KAK.q2.value f))) :
    q6 e b
      (KAK.qc (KAK.q1.value (q44 hα slots f))) := by
  apply KAK.qmM hΩK hKΩ hΩper hKper
    ((hf.q4 slots).comp (KAC.qa m))
  intro x hx
  rw [KAK.q1b _ (hΩK hx)]
  exact qq4295 hΩ hα slots f hx
def q3J
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : KAK.q2 (F := ℝ) hΩK α)
    (hv : q6 e b (KAK.qc (KAK.q2.value v)))
    (u : KAK.q2.qn (hΩK := hΩK) (α := α) e b) :
    KAK.q2L (K := K) (α := α) e b := by
  refine ⟨q44 hα slots (v + u.val), ?_⟩
  apply qq4297 hΩ hKΩ hΩper hKper hα slots
  change q6 e b
    (KAK.qc (KAK.q2.value v + KAK.q2.value u.val))
  rw [KAK.qfW]
  exact hv.add u.property.2
end KAF
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAO
universe u
variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
def qt0 (e : F →ₗᵢ[ℝ] G) :
    (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G) where
  toLinearMap := (ContinuousLinearMap.compL ℝ E F G e.toContinuousLinearMap).toLinearMap
  norm_map' L := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
      intro x
      simpa using L.le_opNorm x
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      simpa using (e.toContinuousLinearMap.comp L).le_opNorm x
@[simp] theorem qq4298 (e : F →ₗᵢ[ℝ] G) (L : E →L[ℝ] F) :
    qt0 e L = e.toContinuousLinearMap.comp L := rfl
theorem qq4299 (e : F →ₗᵢ[ℝ] G) {f : E → F}
    {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) (e.toContinuousLinearMap.comp L) x) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto] at h ⊢
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← map_sub, LinearIsometry.norm_map] using h
theorem qEh [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {D : E →L[ℝ] G} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) D x) :
    ∃ L : E →L[ℝ] F, HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = D := by
  have hclosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hmem (v : E) : D v ∈ e.toLinearMap.range := by
    apply hclosed.mem_of_tendsto (h.lim v tendsto_norm_atTop_atTop)
    exact Filter.Eventually.of_forall fun t : ℝ ↦
      ⟨t • (f (x + t⁻¹ • v) - f x), by simp⟩
  let L : E →L[ℝ] F := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.codRestrict e.toLinearMap.range hmem)
  have heq : e.toContinuousLinearMap.comp L = D := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := e.equivRange.apply_symm_apply ⟨D v, hmem v⟩
    exact congrArg Subtype.val hv
  exact ⟨L, qq4299 e (heq.symm ▸ h), heq⟩
theorem qq4300 [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} (n : ℕ)
    (h : ContDiff ℝ n (fun x ↦ e (f x))) : ContDiff ℝ n f := by
  induction n generalizing F G with
  | zero =>
    exact contDiff_zero.mpr (e.isometry.isEmbedding.continuous_iff.mpr h.continuous)
  | succ n ih =>
    obtain ⟨D, hD, hd⟩ := contDiff_succ_iff_hasFDerivAt.mp h
    choose L hL heq using fun x ↦ qEh e (hd x)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨L, ?_, hL⟩
    apply ih (qt0 e)
    simpa only [qq4298, heq] using hD
theorem qq4301 [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F}
    (h : ContDiff ℝ ∞ (fun x ↦ e (f x))) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty] at h ⊢
  exact fun n ↦ qq4300 e n (h n)
end KAO
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAF
open KAI KAK KAC
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : q0 m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance qq6009 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) :=
  inferInstance
local instance qq6010 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  inferInstance
local instance qq6011 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6012 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6013 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem qEi
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : KAK.q2 (F := ℝ) hΩK α)
    (hv : q6 e b (KAK.qc (KAK.q2.value v))) :
    ContDiff ℝ ∞ (q3J hΩ hKΩ hΩper hKper hα slots v hv) := by
  apply KAO.qq4301
    (KAK.q7N (K := K) (α := α) e b).subtypeₗᵢ
  change ContDiff ℝ ∞ (fun u : KAK.q2.qn
    (hΩK := hΩK) (α := α) e b ↦ q44 hα slots (v + u.val))
  let inclusion : KAK.q2.qn (hΩK := hΩK) (α := α) e b →L[ℝ]
      KAK.q2 (F := ℝ) hΩK α :=
    (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  have hin : ContDiff ℝ ∞ (fun u : KAK.q2.qn
      (hΩK := hΩK) (α := α) e b ↦ v + inclusion u) :=
    contDiff_const.add inclusion.contDiff
  exact (qsZ hα slots ∞).comp hin
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
section ParameterTrick
variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
theorem qq4302
    (Q : P × X → Y) {a : P} {x : X} {q : ℕ∞ω}
    (hQ : ContDiffAt ℝ q Q (a, x)) (hq : q ≠ 0)
    (hderiv : ((fderiv ℝ Q (a, x)).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible)
    (c : P → X) {S : Set X} (hS : S ∈ 𝓝 x)
    (hunique : ∀ᶠ t in 𝓝 a, ∀ y ∈ S, Q (t, y) = Q (a, x) → y = c t) :
    ContDiffAt ℝ q c a := by
  let g : P → X := hQ.implicitFunction hq hderiv
  have hg : ContDiffAt ℝ q g a := hQ.contDiffAt_implicitFunction hq hderiv
  have hga : g a = x := hQ.implicitFunction_apply_self hq hderiv
  have hgS : ∀ᶠ t in 𝓝 a, g t ∈ S := by
    have ht : Tendsto g (𝓝 a) (𝓝 x) := by simpa only [hga] using hg.continuousAt.tendsto
    exact ht hS
  have he : c =ᶠ[𝓝 a] g := by
    filter_upwards [hunique, hgS, hQ.eventually_apply_implicitFunction hq hderiv]
      with t ht hgt hQt
    exact (ht (g t) hgt hQt).symm
  exact hg.congr_of_eventuallyEq he
end ParameterTrick
section Invertibility
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
end Invertibility
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem qt1
    (F : P × E → E) {a : P} {y : E} {q : ℕ∞ω} (hq : q ≠ 0)
    (hbij : ∀ᶠ t in 𝓝 a, Function.Bijective (fun x ↦ F (t, x)))
    (hF : ContDiffAt ℝ q F (a, Function.invFun (fun x ↦ F (a, x)) y))
    (hD : (fderiv ℝ (fun x ↦ F (a, x))
      (Function.invFun (fun x ↦ F (a, x)) y)).IsInvertible) :
    ContDiffAt ℝ q (fun ty : P × E ↦ Function.invFun (fun x ↦ F (ty.1, x)) ty.2) (a, y) := by
  let x := Function.invFun (fun x ↦ F (a, x)) y
  have hx : F (a, x) = y := Function.invFun_eq ((hbij.self_of_nhds).surjective y)
  let Q : (P × E) × E → E := fun p ↦ F (p.1.1, p.2) - p.1.2
  have hQ : ContDiffAt ℝ q Q ((a, y), x) :=
    (hF.comp ((a, y), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hdQ : DifferentiableAt ℝ Q ((a, y), x) := hQ.differentiableAt hq
  have hslice : DifferentiableAt ℝ (fun z ↦ F (a, z)) x :=
    (hF.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt hq
  have hpart : ((fderiv ℝ Q ((a, y), x)).comp
      (ContinuousLinearMap.inr ℝ (P × E) E)) = fderiv ℝ (fun z ↦ F (a, z)) x := by
    have hi : HasFDerivAt (fun z : E ↦ ((a, y), z))
        (ContinuousLinearMap.inr ℝ (P × E) E) x := by
      change HasFDerivAt (fun z : E ↦ ((a, y), z))
        ((0 : E →L[ℝ] P × E).prod (ContinuousLinearMap.id ℝ E)) x
      simpa only [id_eq] using
        (hasFDerivAt_const (a, y) x).prodMk (hasFDerivAt_id x)
    exact ((hdQ.hasFDerivAt.comp x hi).fderiv).symm.trans (hslice.hasFDerivAt.sub_const y).fderiv
  apply qq4302 Q hQ hq (hpart ▸ hD) _
    (S := univ) univ_mem
  have ht : ∀ᶠ p : P × E in 𝓝 (a, y), Function.Bijective (fun z ↦ F (p.1, z)) :=
    (continuous_fst.tendsto (a, y)).eventually hbij
  filter_upwards [ht] with p hp z hz heq
  have he : F (p.1, z) = p.2 := by
    change F (p.1, z) - p.2 = F (a, x) - y at heq
    rw [hx, sub_self] at heq
    exact sub_eq_zero.mp heq
  exact hp.injective (he.trans (Function.invFun_eq (hp.surjective p.2)).symm)
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qt2 {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y ↦ f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hf.hasFDerivAt.comp x hi).fderiv
theorem qdi {f : ℝ × E → F} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ fderiv ℝ (fun y ↦ f (p.1, y)) p.2)
      {p | p.1 ∈ I} := by
  have hopen : IsOpen {p : ℝ × E | p.1 ∈ I} := hI.preimage continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ I} :=
    hf.fderiv_of_isOpen hopen (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact qt2 ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
def q13 (Φ : ℝ × E → E) (t : ℝ) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x
def q45 (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E :=
  fderiv ℝ (q13 Φ p.1) (Φ p)
def q4I (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (q13 Φ p.1)) (Φ p)
theorem qjb {Φ : ℝ × E → E} {I : Set ℝ}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ q13 Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (q45 Φ) {p | p.1 ∈ I} := by
  exact (qdi hI hi).comp (contDiff_fst.prodMk hΦ).contDiffOn
    (fun p hp ↦ hp)
theorem qmN {Φ : ℝ × E → E} {I : Set ℝ}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ q13 Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (q4I Φ) {p | p.1 ∈ I} := by
  exact (qdi hI (qdi hI hi)).comp
    (contDiff_fst.prodMk hΦ).contDiffOn (fun p hp ↦ hp)
omit [NormedSpace ℝ E] in
theorem qdj {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    q13 Φ t (x + v) = q13 Φ t x + v := by
  apply hb.injective
  change Φ (t, q13 Φ t (x + v)) = Φ (t, q13 Φ t x + v)
  rw [hp]
  exact (Function.invFun_eq (hb.surjective (x + v))).trans
    (congrArg (fun y ↦ y + v) (Function.invFun_eq (hb.surjective x))).symm
theorem qeA {f : E → F} (v : E) (w : F)
    (hp : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv ℝ f (x + v) = fderiv ℝ f x := by
  have he : (fun y ↦ f (y + v)) = fun y ↦ f y + w := funext hp
  calc
    _ = fderiv ℝ (fun y ↦ f (y + v)) x := (fderiv_comp_add_right v).symm
    _ = fderiv ℝ (fun y ↦ f y + w) x := by rw [he]
    _ = _ := fderiv_add_const w
theorem qg8 {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    q45 Φ (t, x + v) = q45 Φ (t, x) := by
  change fderiv ℝ (q13 Φ t) (Φ (t, x + v)) = _
  rw [hp]
  exact qeA v v (qdj t hb v hp) _
theorem qjc {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    q4I Φ (t, x + v) = q4I Φ (t, x) := by
  change fderiv ℝ (fderiv ℝ (q13 Φ t)) (Φ (t, x + v)) = _
  rw [hp]
  apply qeA v 0
  intro y
  rw [add_zero]
  exact qeA v v (qdj t hb v hp) y
omit [NormedSpace ℝ E] in
theorem qjd {Φ : ℝ × E → E} (hzero : ∀ x, Φ (0, x) = x) :
    q13 Φ 0 = id := by
  funext x
  change q13 Φ 0 x = x
  have he : Φ (0, q13 Φ 0 x) = x :=
    Function.invFun_eq (show ∃ y, Φ (0, y) = x from ⟨x, hzero x⟩)
  exact (hzero (q13 Φ 0 x)).symm.trans he
theorem qje {Φ : ℝ × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    q45 Φ (0, x) = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (q13 Φ 0) (Φ (0, x)) = _
  rw [qjd hzero, fderiv_id]
theorem qmO {Φ : ℝ × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    q4I Φ (0, x) = 0 := by
  change fderiv ℝ (fderiv ℝ (q13 Φ 0)) (Φ (0, x)) = 0
  rw [qjd hzero]
  have he : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  rw [he, fderiv_const_apply]
end KAF
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAE
variable {Z E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qbQ (f : Z × E → F) (p : Z × E) : Z →L[ℝ] F :=
  fderiv ℝ (fun t => f (t,p.2)) p.1
theorem qEm {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t,x)) :
    HasFDerivAt (fun s => f (s,x))
      ((fderiv ℝ f (t,x)).comp (ContinuousLinearMap.inl ℝ Z E)) t := by
  have hi : HasFDerivAt (fun s : Z => (s,x)) (ContinuousLinearMap.inl ℝ Z E) t := by
    change HasFDerivAt (fun s : Z => (s,x))
      ((ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] E)) t
    simpa only [id_eq] using (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact hf.hasFDerivAt.comp t hi
theorem qEn {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt ℝ f p) :
    qbQ f p =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ Z E) :=
  (qEm hf).fderiv
theorem qq4303 {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun x => f (p.1,x)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun x : E => (p.1,x)) (ContinuousLinearMap.inr ℝ Z E) p.2 := by
    change HasFDerivAt (fun x : E => (p.1,x))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) p.2
    simpa only [id_eq] using (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp p.2 hi).fderiv
theorem qEo {f : Z × E → F} {U : Set Z}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (qbQ f) {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact qEn ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
theorem qq4304 {f : Z × E → F} {U : Set Z}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (fun p : Z × E => fderiv ℝ (fun x => f (p.1,x)) p.2)
      {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact qq4303 ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
theorem qEp {f : Z × E → F} {U : Set Z}
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) {t : Z} (ht : t ∈ U) :
    ContDiff ℝ ∞ (fun x => f (t,x)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ht)
end KAE
end
end
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace KAE
theorem qq4306
    {Z F G I : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → F →L[ℝ] G) (hL : ∀ i, ‖L i‖ ≤ 1)
    (hnorm : ∀ (v : F) (C : ℝ), 0 ≤ C → (∀ i, ‖L i v‖ ≤ C) → ‖v‖ ≤ C)
    {f : Z → F} {g : Z → Z →L[ℝ] F} {U : Set Z} (hU : IsOpen U) {a : Z} (ha : a ∈ U)
    (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ i, HasFDerivAt (fun s => L i (f s)) ((L i).comp (g t)) t) :
    HasFDerivAt f (g a) a := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hclose : ∀ᶠ t in 𝓝 a, ‖g t-g a‖ < ε :=
    by simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hg) ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds ha) hclose)
  filter_upwards [Metric.ball_mem_nhds a hδ] with t ht
  apply hnorm _ _ (mul_nonneg hε.le (norm_nonneg _))
  intro i
  let v : Z → G := fun s => L i (f s) - L i (g a (s-a))
  have hv s (hs : s ∈ ball a δ) :
      HasFDerivAt v ((L i).comp (g s-g a)) s := by
    have hlin : HasFDerivAt (fun s : Z => L i (g a (s-a))) ((L i).comp (g a)) s :=
      ((L i).hasFDerivAt.comp s ((g a).hasFDerivAt.comp s ((hasFDerivAt_id s).sub_const a)))
    simpa only [v,ContinuousLinearMap.comp_sub] using! (hd s (hball hs).1 i).sub hlin
  have hb s (hs : s ∈ ball a δ) : ‖(L i).comp (g s-g a)‖ ≤ ε :=
    ((L i).opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)).trans
      (by simpa using (hball hs).2.le))
  have h := (convex_ball a δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun s hs => (hv s hs).hasFDerivWithinAt) hb (mem_ball_self hδ) ht
  have heq : L i (f t-f a-g a (t-a)) = v t-v a := by
    simp only [v,map_sub,sub_self,sub_zero]
    abel
  rw [heq]
  exact h
end KAE
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAE
open KAK
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}
local instance qq6014 : NormedAddCommGroup (KAK.q1 X F α) := inferInstance
local instance qq6015 : NormedSpace ℝ (KAK.q1 X F α) := inferInstance
def qaT (i : X ⊕ KAK.q5U X) : KAK.q1 X F α →L[ℝ] F :=
  match i with
  | Sum.inl x => (KAK.qeu x).comp KAK.q1.q4H
  | Sum.inr q => (KAK.qeu q).comp
      ((ContinuousLinearMap.snd ℝ (X →ᵇ F) (KAK.q5U X →ᵇ F)).comp
        (KAK.qs7 X F α).subtypeL)
theorem qq4307 (i : X ⊕ KAK.q5U X) (v : KAK.q1 X F α) :
    ‖qaT i v‖ ≤ ‖v‖ := by
  cases i with
  | inl x => exact KAK.q1.q1r v x
  | inr q => exact (v.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
theorem qEq (i : X ⊕ KAK.q5U X) :
    ‖qaT (F := F) (α := α) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [one_mul] using qq4307 i v
theorem qEr (v : KAK.q1 X F α) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ i, ‖qaT i v‖ ≤ C) : ‖v‖ ≤ C := by
  change max ‖v.val.1‖ ‖v.val.2‖ ≤ C
  apply max_le
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun x => hv (Sum.inl x))
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun q => hv (Sum.inr q))
theorem qt4 (v : KAK.q1 X F α) (q : KAK.q5U X) :
    v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
      (KAK.q1.value v q.val.1-KAK.q1.value v q.val.2) := by
  change v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
    (v.val.1 q.val.1-v.val.1 q.val.2)
  rw [← v.property q,smul_smul,inv_mul_cancel₀
    (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne',one_smul]
end KAE
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAE
open KAK
variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance qq6016 : NormedAddCommGroup (KAK.q1 X F α) := inferInstance
local instance qq6017 : NormedSpace ℝ (KAK.q1 X F α) := inferInstance
theorem qq4309
    {f : Z → KAK.q1 X F α} {g : Z → Z →L[ℝ] KAK.q1 X F α}
    {U : Set Z} (hU : IsOpen U) {a : Z} (ha : a ∈ U) (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ x, HasFDerivAt (fun s => KAK.q1.value (f s) x)
      (((KAK.qeu x).comp KAK.q1.q4H).comp (g t)) t) :
    HasFDerivAt f (g a) a := by
  have heval : ∀ t ∈ U, ∀ i : X ⊕ KAK.q5U X,
      HasFDerivAt (fun s => qaT i (f s)) ((qaT i).comp (g t)) t := by
    intro t ht i
    cases i with
    | inl x => exact hd t ht x
    | inr q =>
      have h := ((hd t ht q.val.1).sub (hd t ht q.val.2)).const_smul
        ((dist q.val.1 q.val.2 ^ α)⁻¹)
      have he : (fun s => qaT (Sum.inr q) (f s)) =
          (fun s => (dist q.val.1 q.val.2 ^ α)⁻¹ •
            (KAK.q1.value (f s) q.val.1-KAK.q1.value (f s) q.val.2)) := by
        funext s
        exact qt4 (f s) q
      rw [he]
      convert (preTransparency := .instances) h using 1
      ext z
      exact qt4 (g t z) q
  exact qq4306 (f := f) (g := g)
    (qaT (X := X) (F := F) (α := α))
    qEq qEr hU ha hg heval
end KAE
end
end
section
open scoped BoundedContinuousFunction
noncomputable section
namespace KAE
open KAK
variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance qq6018 : NormedAddCommGroup (Z →L[ℝ] F) := inferInstance
local instance qq6019 : NormedSpace ℝ (Z →L[ℝ] F) := inferInstance
local instance qq6020 : NormedAddCommGroup (KAK.q1 X F α) := inferInstance
local instance qq6021 : NormedSpace ℝ (KAK.q1 X F α) := inferInstance
local instance qq6022 : NormedAddCommGroup (Z →L[ℝ] KAK.q1 X F α) := inferInstance
local instance qq6023 : NormedSpace ℝ (Z →L[ℝ] KAK.q1 X F α) := inferInstance
def qEs (A : KAK.q1 X (Z →L[ℝ] F) α) : Z →ₗ[ℝ] KAK.q1 X F α where
  toFun z := KAK.q1.map (ContinuousLinearMap.apply ℝ F z) A
  map_add' z w := by
    apply KAK.q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    exact (KAK.q1.value A x).map_add z w
  map_smul' c z := by
    apply KAK.q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    exact (KAK.q1.value A x).map_smul c z
theorem qEt (A : KAK.q1 X (Z →L[ℝ] F) α) (z : Z) :
    ‖qEs A z‖ ≤ ‖A‖*‖z‖ := by
  apply (KAK.q1.norm_map_le _ A).trans
  rw [mul_comm ‖A‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg A)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z)
  intro L
  simpa only [ContinuousLinearMap.apply_apply,mul_comm] using L.le_opNorm z
def qg9 (A : KAK.q1 X (Z →L[ℝ] F) α) : Z →L[ℝ] KAK.q1 X F α :=
  (qEs A).mkContinuous ‖A‖ (qEt A)
@[simp] theorem qq6024 (A : KAK.q1 X (Z →L[ℝ] F) α) (z : Z) (x : X) :
    KAK.q1.value (qg9 A z) x = KAK.q1.value A x z := rfl
def qq4310 :
    KAK.q1 X (Z →L[ℝ] F) α →ₗ[ℝ] (Z →L[ℝ] KAK.q1 X F α) where
  toFun := qg9
  map_add' A B := by
    ext z : 1
    apply KAK.q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  map_smul' c A := by
    ext z : 1
    apply KAK.q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    rfl
theorem qq4311 (A : KAK.q1 X (Z →L[ℝ] F) α) :
    ‖qg9 A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (qEt A)
def qEu :
    KAK.q1 X (Z →L[ℝ] F) α →L[ℝ] (Z →L[ℝ] KAK.q1 X F α) :=
  qq4310.mkContinuous 1 (by
    intro A
    rw [one_mul]
    exact qq4311 A)
end KAE
end
end
section
open Set Filter Metric Module
open scoped Topology ContDiff
noncomputable section
namespace KAE
open KAF KAK
variable {Z E P V F ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem qEv
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {U : Set Z} (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x))) :
    ∃ T : Z → KAK.q1 {x | r x ≤ 0} F α,
      ∀ t ∈ U, ∀ x, KAK.q1.value (T t) x = f (t,x) := by
  classical
  have he t (ht : t ∈ U) := KAF.q7l e b hK hr hrp hbounded
    (fun x => f (t,x)) ((qEp hf ht).of_le (by simp))
    (hp t ht) hα hα1
  let T (t : Z) : KAK.q1 {x | r x ≤ 0} F α :=
    if ht : t ∈ U then (he t ht).choose else 0
  refine ⟨T,?_⟩
  intro t ht x
  simpa only [T,dif_pos ht] using (he t ht).choose_spec x
theorem qEw
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    (T : Z → KAK.q1 {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, KAK.q1.value (T t) x = f (t,x)) : ContinuousOn T U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply qEd e b hK hr hrp hbounded hα hα1
    (fun t : U => fun x => f (t,x)) (fun t : U => T t)
  · exact hf.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · exact (qq4304 hU hf).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · intro t x
    exact (qEp hf t.property).differentiable (by simp) x
  · intro t
    exact hp t t.property
  · intro t x
    exact hT t t.property x
omit [ProperSpace E] [Fintype ι] in
theorem qEx
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {U : Set Z} (hU : IsOpen U)
    {f : Z × E → F} (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    {t : Z} (ht : t ∈ U) :
    KAF.q6 e b (fun x => qbQ f (t,x)) := by
  intro x l
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hp s hs x l
theorem qq4312
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    (T : Z → KAK.q1 {x | r x ≤ 0} F α)
    (S : Z → KAK.q1 {x | r x ≤ 0} (Z →L[ℝ] F) α)
    (hT : ∀ t ∈ U, ∀ x, KAK.q1.value (T t) x = f (t,x))
    (hS : ∀ t ∈ U, ∀ x, KAK.q1.value (S t) x = qbQ f (t,x))
    {a : Z} (ha : a ∈ U) : HasFDerivAt T (qg9 (S a)) a := by
  have hpD : ∀ t ∈ U, KAF.q6 e b (fun x => qbQ f (t,x)) :=
    fun t ht => qEx e b hU hp ht
  have hcS := qEw e b hK hr hrp hbounded hα hα1 hU
    (qbQ f) (qEo hU hf) hpD S hS
  apply qq4309 hU ha
    (qEu.continuous.continuousAt.comp (hcS.continuousAt (hU.mem_nhds ha)))
  intro t ht x
  have hdiff : DifferentiableAt ℝ f (t,(x : E)) :=
    ((hf (t,x) ht).contDiffAt ((hU.preimage continuous_fst).mem_nhds ht)).differentiableAt (by simp)
  have hd := qEm hdiff
  rw [← qEn hdiff,← hS t ht x] at hd
  have hd' : HasFDerivAt (fun s => KAK.q1.value (T s) x) (KAK.q1.value (S t) x) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with s hs
    exact hT s hs x
  convert (preTransparency := .instances) hd' using 1
  ext z
  rfl
end KAE
end
end
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace KAE
open KAF KAK
universe u
variable {Z : Type} {E P V : Type*} {F : Type u} {ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
local instance qq6025 : NormedAddCommGroup (Z →L[ℝ] F) := inferInstance
local instance qq6026 : NormedSpace ℝ (Z →L[ℝ] F) := inferInstance
local instance qq6027 {S : Set E} {a : ℝ} :
    NormedAddCommGroup (KAK.q1 S F a) := inferInstance
local instance qq6028 {S : Set E} {a : ℝ} :
    NormedSpace ℝ (KAK.q1 S F a) := inferInstance
local instance qq6029 {S : Set E} {a : ℝ} :
    NormedAddCommGroup (Z →L[ℝ] KAK.q1 S F a) := inferInstance
local instance qq6030 {S : Set E} {a : ℝ} :
    NormedSpace ℝ (Z →L[ℝ] KAK.q1 S F a) := inferInstance
theorem qq4313
    (q : ℕ) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    (T : Z → KAK.q1 {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, KAK.q1.value (T t) x = f (t,x)) :
    ContDiffOn ℝ q T U := by
  induction q generalizing F with
  | zero =>
      exact contDiffOn_zero.mpr (qEw
        e b hK hr hrp hbounded hα hα1 hU f hf hp T hT)
  | succ q ih =>
      have hfD := qEo hU hf
      have hpD : ∀ t ∈ U, KAF.q6 e b (fun x => qbQ f (t,x)) :=
        fun t ht => qEx e b hU hp ht
      obtain ⟨S,hS⟩ := qEv e b hK hr hrp hbounded hα hα1
        (qbQ f) hfD hpD
      have hd t (ht : t ∈ U) : HasFDerivAt T (qg9 (S t)) t :=
        qq4312 e b hK hr hrp hbounded hα hα1 hU
          f hf hp T S hT hS ht
      have hs := ih (qbQ f) hfD hpD S hS
      have hg : ContDiffOn ℝ q (fun t => qg9 (S t)) U :=
        by
          let L : KAK.q1 {x | r x ≤ 0} (Z →L[ℝ] F) α →L[ℝ]
              (Z →L[ℝ] KAK.q1 {x | r x ≤ 0} F α) := qEu
          have hL : ContDiff ℝ q L := L.contDiff
          simpa only [Function.comp_def] using! hL.comp_contDiffOn hs
      rw [show (↑(q+1) : ℕ∞ω) = (q : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
      exact hg.congr (fun t ht => (hd t ht).fderiv)
theorem qq4314
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    (T : Z → KAK.q1 {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, KAK.q1.value (T t) x = f (t,x)) :
    ContDiffOn ℝ ∞ T U := by
  rw [contDiffOn_infty]
  intro q
  exact qq4313 q e b hK hr hrp hbounded hα hα1 hU f hf hp T hT
theorem qmP
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x))) :
    ∃ T : Z → KAK.q1 {x | r x ≤ 0} F α, ContDiffOn ℝ ∞ T U ∧
      ∀ t ∈ U, ∀ x, KAK.q1.value (T t) x = f (t,x) := by
  obtain ⟨T,hT⟩ := qEv e b hK hr hrp hbounded hα hα1 f hf hp
  exact ⟨T,qq4314 e b hK hr hrp hbounded hα hα1 hU f hf hp T hT,hT⟩
end KAE
end
end
section
open Set Module
noncomputable section
namespace KAE
open KAF KAK
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {α : ℝ} {r : E → ℝ}
omit [Fintype ι] in
theorem q7m
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (T : KAK.q1 {x | r x ≤ 0} F α)
    (hT : KAF.q6 e b (KAK.qc (KAK.q1.value T)))
    (x y : {x | r x ≤ 0}) (l : Submodule.span ℤ (Set.range b))
    (hy : (y : E) = e.symm ((e (x:E)).1+(l:P),(e (x:E)).2)) :
    KAK.q1.value T y = KAK.q1.value T x := by
  have h := hT x l
  rw [← hy,KAK.q1b _ y.property,KAK.q1b _ x.property] at h
  exact h
omit [Fintype ι] in
theorem qmQ
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : KAF.q6 e b r)
    (T : KAK.q1 {x | r x ≤ 0} F α)
    (hT : ∀ (x y : {x | r x ≤ 0}) (l : Submodule.span ℤ (Set.range b)),
      (y : E) = e.symm ((e (x:E)).1+(l:P),(e (x:E)).2) →
      KAK.q1.value T y = KAK.q1.value T x) :
    KAF.q6 e b (KAK.qc (KAK.q1.value T)) := by
  intro x l
  by_cases hx : r x ≤ 0
  · have hy : r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0 := by rw [hr x l]; exact hx
    rw [KAK.q1b (KAK.q1.value T)
      (show e.symm ((e x).1+(l:P),(e x).2) ∈ {x | r x ≤ 0} from hy),
      KAK.q1b (KAK.q1.value T) (show x ∈ {x | r x ≤ 0} from hx)]
    exact hT ⟨x,hx⟩ ⟨_,hy⟩ l rfl
  · have hy : ¬ r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0 := by rw [hr x l]; exact hx
    simp only [KAK.qc,KAF.q5y,Set.mem_ofPred_eq,dif_neg hx,dif_neg hy]
omit [Fintype ι] in
theorem qdk
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : KAF.q6 e b r)
    (T : KAK.q1 {x | r x ≤ 0} F α) (f : E → F) (hf : KAF.q6 e b f)
    (hT : ∀ x, KAK.q1.value T x = f x) :
    KAF.q6 e b (KAK.qc (KAK.q1.value T)) := by
  apply qmQ e b hr T
  intro x y l hy
  rw [hT,hT,hy]
  exact hf x l
end KAE
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAE
open KAF KAK
variable {Z : Type} {E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
structure q1l (r : E → ℝ) (α : ℝ) (U : Set Z)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  jacobian : Z → KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : Z → KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : Z → KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : Z → KAK.q1 {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_periodic : ∀ z ∈ U, KAF.q6 e b (KAK.qc (KAK.q1.value (jacobian z)))
  curvature_periodic : ∀ z ∈ U, KAF.q6 e b (KAK.qc (KAK.q1.value (curvature z)))
  background_periodic : ∀ z ∈ U, KAF.q6 e b (KAK.qc (KAK.q1.value (background z)))
  source_periodic : ∀ z ∈ U, KAF.q6 e b (KAK.qc (KAK.q1.value (source z)))
theorem qEy
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (J : Z × E → E →L[ℝ] E) (T : Z × E → E →L[ℝ] E →L[ℝ] E)
    (B : Z × E → E →L[ℝ] E →L[ℝ] ℝ) (f : Z × E → ℝ)
    (hJ : ContDiffOn ℝ ∞ J {p | p.1 ∈ U}) (hT : ContDiffOn ℝ ∞ T {p | p.1 ∈ U})
    (hB : ContDiffOn ℝ ∞ B {p | p.1 ∈ U}) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hpJ : ∀ z ∈ U, KAF.q6 e b (fun x => J (z,x)))
    (hpT : ∀ z ∈ U, KAF.q6 e b (fun x => T (z,x)))
    (hpB : ∀ z ∈ U, KAF.q6 e b (fun x => B (z,x)))
    (hpf : ∀ z ∈ U, KAF.q6 e b (fun x => f (z,x))) :
    ∃ C : q1l r α U e b,
      (∀ z ∈ U, ∀ x, KAK.q1.value (C.jacobian z) x = J (z,x)) ∧
      (∀ z ∈ U, ∀ x, KAK.q1.value (C.curvature z) x = T (z,x)) ∧
      (∀ z ∈ U, ∀ x, KAK.q1.value (C.background z) x = B (z,x)) ∧
      (∀ z ∈ U, ∀ x, KAK.q1.value (C.source z) x = f (z,x)) := by
  obtain ⟨Jh,hJs,hJv⟩ := qmP e b hK hr hrp hbounded hα hα1 hU J hJ hpJ
  obtain ⟨Th,hTs,hTv⟩ := qmP e b hK hr hrp hbounded hα hα1 hU T hT hpT
  obtain ⟨Bh,hBs,hBv⟩ := qmP e b hK hr hrp hbounded hα hα1 hU B hB hpB
  obtain ⟨fh,hfs,hfv⟩ := qmP e b hK hr hrp hbounded hα hα1 hU f hf hpf
  refine ⟨⟨Jh,Th,Bh,fh,hJs,hTs,hBs,hfs,?_,?_,?_,?_⟩,hJv,hTv,hBv,hfv⟩
  · exact fun z hz => qdk e b hrp (Jh z) _ (hpJ z hz) (hJv z hz)
  · exact fun z hz => qdk e b hrp (Th z) _ (hpT z hz) (hTv z hz)
  · exact fun z hz => qdk e b hrp (Bh z) _ (hpB z hz) (hBv z hz)
  · exact fun z hz => qdk e b hrp (fh z) _ (hpf z hz) (hfv z hz)
end KAE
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
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace KAK
open KAF
theorem qmV {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hK : KAF.q6 e b (fun x ↦ x ∈ K))
    (u : q2 (F := F) hΩK α) (f : E → F)
    (hf : KAF.q6 e b f) (hu : ∀ x : K, KAK.q2.value u x = f x) :
    KAF.q6 e b (qc (KAK.q2.value u)) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ K ↔ x ∈ K := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · change qc _ y = qc _ x
    rw [q1b _ (hy.mpr hx), q1b _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ K := fun h ↦ hx (hy.mp h)
    change qc _ y = qc _ x
    simp only [qc, KAF.q5y, dif_neg hx, dif_neg hy']
end KAK
end
end
section
open Set Module
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace KAF
open KAK
variable {E P V ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6031 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6032 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6033 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6034 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qji
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : q6 e b u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : KAK.q2 (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, KAK.q2.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, KAK.q2.qs v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, KAK.q2.qt v x = fderiv ℝ (fderiv ℝ u) x) ∧
      q6 e b (KAK.qc (KAK.q2.value v)) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  obtain ⟨M₀,hM₀,hm₀⟩ := q78 e b hK hr hrp hbounded hu.continuous.continuousOn hup
  obtain ⟨M₁,hM₁,hm₁⟩ := q78 e b hK hr hrp hbounded hD.continuous.continuousOn hup.fderiv
  obtain ⟨M₂,hM₂,hm₂,hh⟩ := qmI e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ u)) hD₂ hup.fderiv.fderiv hα hα1
  let v := KAK.q2.qbL (isOpen_lt hr continuous_const) hΩD hα u
    (hu.of_le (by norm_num)) hm₀ hm₁ hm₂ hh
  have hv (x : {x | r x ≤ 0}) : KAK.q2.value v x = u x := rfl
  refine ⟨v,M₀+M₁+M₂,by positivity,?_,hv,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  · apply KAK.q2.q4S hα (by positivity)
    · intro x
      exact (hm₀ x x.property).trans (by linarith)
    · intro x
      exact (hm₁ x x.property).trans (by linarith)
    · intro x
      exact (hm₂ x x.property).trans (by linarith)
    · intro x y
      exact (hh x x.property y y.property).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · exact KAK.qmV (hrp.comp (fun t ↦ t ≤ 0)) v u hup hv
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def q3b (ℓ : E → ℝ) (f g : E → F) (x : E) : F :=
  if 0 ≤ ℓ x then f x else g x
end KAE
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAN
open KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qq4414 (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f : E → F)
    (hp : ContinuousOn f {x | 0 ≤ ℓ x}) (hm : ContinuousOn f {x | ℓ x ≤ 0}) :
    Continuous f := by
  have hu : {x | 0 ≤ ℓ x} ∪ {x | ℓ x ≤ 0} = univ := by
    ext x
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  have h := (continuousOn_union_iff_of_isClosed
    (isClosed_le continuous_const hℓ) (isClosed_le hℓ continuous_const)).mpr ⟨hp, hm⟩
  simpa only [hu, continuousOn_univ] using h
theorem qq4415 (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (f : E → F) (D : E → E →L[ℝ] F)
    (hp : ∀ x, 0 ≤ ℓ x → HasFDerivWithinAt f (D x) {y | 0 ≤ ℓ y} x)
    (hm : ∀ x, ℓ x ≤ 0 → HasFDerivWithinAt f (D x) {y | ℓ y ≤ 0} x)
    (x : E) : HasFDerivAt f (D x) x := by
  have hpos : HasFDerivWithinAt f (D x) {y | 0 ≤ ℓ y} x := by
    by_cases hx : 0 ≤ ℓ x
    · exact hp x hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa only [(isClosed_le continuous_const hℓ).closure_eq, Set.mem_ofPred_eq] using hx
  have hneg : HasFDerivWithinAt f (D x) {y | ℓ y ≤ 0} x := by
    by_cases hx : ℓ x ≤ 0
    · exact hm x hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa only [(isClosed_le hℓ continuous_const).closure_eq, Set.mem_ofPred_eq] using hx
  have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = univ := by
    ext y
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  simpa only [hu, hasFDerivWithinAt_univ] using hpos.union hneg
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qq4416 (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (f g : E → F) (hf : ContinuousOn f {x | 0 ≤ ℓ x})
    (hg : ContinuousOn g {x | ℓ x ≤ 0})
    (heq : ∀ x, ℓ x = 0 → f x = g x) : Continuous (KAE.q3b ℓ f g) := by
  apply qq4414 ℓ hℓ
  · apply hf.congr
    intro x hx
    exact if_pos hx
  · apply hg.congr
    intro x hx
    by_cases hp : 0 ≤ ℓ x
    · exact (if_pos hp).trans (heq x (le_antisymm hx hp))
    · exact if_neg hp
theorem qF4 (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    {N : ℕ} (f g : E → F) (p q : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x})
    (hq : HasFTaylorSeriesUpToOn N g q {x | ℓ x ≤ 0})
    (heq : ∀ m ≤ N, ∀ x, ℓ x = 0 → p x m = q x m) :
    HasFTaylorSeriesUpTo N (KAE.q3b ℓ f g)
      (fun x m => KAE.q3b ℓ (fun y => p y m) (fun y => q y m) x) := by
  constructor
  · intro x
    by_cases hx : 0 ≤ ℓ x
    · simpa only [KAE.q3b, if_pos hx] using hp.zero_eq x hx
    · simpa only [KAE.q3b, if_neg hx] using hq.zero_eq x (le_of_not_ge hx)
  · intro m hm
    have hmN : m < N := by exact_mod_cast hm
    apply qq4415 ℓ hℓ
    · intro x hx
      simp only [KAE.q3b, if_pos hx]
      apply (hp.fderivWithin m hm x hx).congr'
      · intro y hy
        exact if_pos hy
      · exact hx
    · intro x hx
      have hd : KAE.q3b ℓ (fun y => p y m.succ) (fun y => q y m.succ) x = q x m.succ := by
        by_cases hp0 : 0 ≤ ℓ x
        · exact (if_pos hp0).trans (heq _ (by omega) x (le_antisymm hx hp0))
        · exact if_neg hp0
      rw [hd]
      apply (hq.fderivWithin m hm x hx).congr'
      · intro y hy
        by_cases hp0 : 0 ≤ ℓ y
        · exact (if_pos hp0).trans (heq m (by omega) y (le_antisymm hy hp0))
        · exact if_neg hp0
      · exact hx
  · intro m hm
    apply qq4416 ℓ hℓ _ _ (hp.cont m hm) (hq.cont m hm)
    exact heq m (by exact_mod_cast hm)
end KAN
end
end
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace KAL
def q56 {N : ℕ} (j : Fin N) : ℝ := -((j.val : ℝ)+1)
def qaW (N : ℕ) (j : Fin N) : ℝ :=
  (Lagrange.basis Finset.univ q56 j).eval 1
theorem qn1 {N : ℕ} (j : Fin N) : q56 j<0 := by
  dsimp [q56]
  linarith [Nat.cast_nonneg (α:=ℝ) j.val]
theorem qq4417 (N : ℕ) : Function.Injective (@q56 N) := by
  intro i j hij
  apply Fin.ext
  dsimp [q56] at hij
  have hc : (i.val:ℝ)=j.val := by linarith
  exact_mod_cast hc
theorem qF5 {N r : ℕ} (hr : r<N) :
    ∑ j : Fin N, qaW N j * q56 j ^ r = 1 := by
  have hinj : Set.InjOn (@q56 N) (Finset.univ : Finset (Fin N)) :=
    (qq4417 N).injOn
  have hdeg : ((X : ℝ[X])^r).degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Polynomial.degree_X_pow]
    simpa using hr
  have he := congrArg (Polynomial.eval (1:ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Polynomial.eval_pow,Polynomial.eval_X,one_pow,Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  simp only [qaW]
  ring
end KAL
end
end
section
noncomputable section
open Set
open scoped BigOperators
namespace KAN
open KAL
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qF6 {q : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F)
    (t v : Fin q → E) (s : Finset (Fin q)) (a : ℝ) :
    A (s.piecewise (fun i => a • v i) t) = a ^ s.card • A (s.piecewise v t) := by
  classical
  have he : s.piecewise (fun i => a • v i) t =
      s.piecewise (fun i => a • s.piecewise v t i) (s.piecewise v t) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [he, A.map_piecewise_smul]
  simp
theorem qq4418 {N q : ℕ} (hq : q < N)
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F) (t v : Fin q → E) :
    (∑ j : Fin N, KAL.qaW N j •
      A (fun i => t i + KAL.q56 j • v i)) = A (fun i => t i + v i) := by
  classical
  have hexpand (a : ℝ) : A (fun i => t i + a • v i) =
      ∑ s : Finset (Fin q), a ^ s.card • A (s.piecewise v t) := by
    have he : (fun i => t i + a • v i) = (fun i => a • v i) + t := by
      funext i
      simp only [Pi.add_apply, add_comm]
    rw [he, A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact qF6 A t v s a
  simp_rw [hexpand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hm (s : Finset (Fin q)) :
      (∑ j : Fin N, KAL.qaW N j * KAL.q56 j ^ s.card) = 1 := by
    apply KAL.qF5
    have hcard : s.card ≤ q := by simpa using s.card_le_univ
    omega
  simp_rw [← Finset.sum_smul, hm, one_smul]
  have he : (fun i => t i + v i) = v + t := by funext i; simp only [Pi.add_apply, add_comm]
  rw [he, A.map_add_univ]
theorem qq4419 {N q : ℕ} (hq : q < N)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (T R : E →L[ℝ] E) (hTR : T + R = ContinuousLinearMap.id ℝ E) :
    (∑ j : Fin N, KAL.qaW N j •
      A.compContinuousLinearMap (fun _ => T + KAL.q56 j • R)) = A := by
  classical
  ext v
  simp only [sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (∑ j : Fin N, KAL.qaW N j •
    A (fun i => T (v i) + KAL.q56 j • R (v i))) = A v
  calc
    _ = A (fun i => T (v i) + R (v i)) :=
      qq4418 hq A.toMultilinearMap (fun i => T (v i)) (fun i => R (v i))
    _ = A v := by
      congr 1
      funext i
      exact congrArg (fun L : E →L[ℝ] E => L (v i)) hTR
end KAN
end
end
section
noncomputable section
open Set
namespace KAN
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q3B (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν) + a • ℓ.smulRight ν
theorem qtj (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) (x : E) :
    q3B ℓ ν a x = x - ℓ x • ν + a • (ℓ x • ν) := rfl
theorem qF7 (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (a : ℝ) (x : E) : ℓ (q3B ℓ ν a x) = a * ℓ x := by
  simp only [qtj, map_add, map_sub, map_smul, hν, smul_eq_mul, mul_one]
  ring
theorem qF8 (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ)
    {x : E} (hx : ℓ x = 0) : q3B ℓ ν a x = x := by
  simp only [qtj, hx, zero_smul, sub_zero, smul_zero, add_zero]
theorem qq4420 (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {a : ℝ} (ha : a ≤ 0) :
    MapsTo (q3B ℓ ν a) {x | ℓ x ≤ 0} {x | 0 ≤ ℓ x} := by
  intro x hx
  change 0 ≤ ℓ (q3B ℓ ν a x)
  rw [qF7 ℓ ν hν]
  exact mul_nonneg_of_nonpos_of_nonpos ha hx
theorem qq4421 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N q : ℕ} (hq : q < N) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F) :
    (∑ j : Fin N, KAL.qaW N j •
      A.compContinuousLinearMap (fun _ => q3B ℓ ν (KAL.q56 j))) = A :=
  qq4419 hq A _ _ (sub_add_cancel _ _)
end KAN
end
end
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace KAN
open KAL KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem taylor_zero (N : ℕ) (s : Set E) :
    HasFTaylorSeriesUpToOn N (fun _ : E => (0 : F))
      (fun _ : E => (0 : FormalMultilinearSeries ℝ E F)) s := by
  constructor
  · intro x hx
    rfl
  · intro m hm x hx
    convert (preTransparency := .instances) (hasFDerivAt_const (𝕜 := ℝ)
      (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) x).hasFDerivWithinAt using 1
    ext v w
    rfl
  · intro m hm
    exact continuousOn_const
theorem qq4422 {N : ℕ} {s : Set E} {f : E → F}
    {p : E → FormalMultilinearSeries ℝ E F}
    (hp : HasFTaylorSeriesUpToOn N f p s) (c : ℝ) :
    HasFTaylorSeriesUpToOn N (fun x => c • f x) (fun x m => c • p x m) s := by
  constructor
  · intro x hx
    change c • (p x 0).curry0 = c • f x
    rw [hp.zero_eq x hx]
  · intro m hm x hx
    convert (preTransparency := .instances) (hp.fderivWithin m hm x hx).const_smul c using 1
    ext v w
    rfl
  · intro m hm
    exact (hp.cont m hm).const_smul c
theorem qq4423 {N : ℕ} {s : Set E} {ι : Type*} (t : Finset ι)
    (f : ι → E → F) (p : ι → E → FormalMultilinearSeries ℝ E F)
    (hp : ∀ i ∈ t, HasFTaylorSeriesUpToOn N (f i) (p i) s) :
    HasFTaylorSeriesUpToOn N (fun x => ∑ i ∈ t, f i x)
      (fun x m => ∑ i ∈ t, p i x m) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine (taylor_zero (F := F) N s).congr_series ?_ |>.congr ?_
    · intro m hm x hx
      simp
    · intro x hx
      simp
  | @insert i t hi ih =>
    have hh := (hp i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))
    refine (hh.congr ?_).congr_series ?_
    · intro x hx
      simp only [Finset.sum_insert hi, Pi.add_apply]
    · intro m hm x hx
      simp [Finset.sum_insert hi]
      rfl
def qn2 (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑ j : Fin N, KAL.qaW N j • f (q3B ℓ ν (KAL.q56 j) x)
def qtk (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (p : E → FormalMultilinearSeries ℝ E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m => ∑ j : Fin N, KAL.qaW N j •
    (p (q3B ℓ ν (KAL.q56 j) x) m).compContinuousLinearMap
      (fun _ => q3B ℓ ν (KAL.q56 j))
theorem qq4424 {N m : ℕ} (hm : m < N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (p : E → FormalMultilinearSeries ℝ E F)
    {x : E} (hx : ℓ x = 0) : qtk N ℓ ν p x m = p x m := by
  unfold qtk
  simp_rw [qF8 ℓ ν _ hx]
  exact qq4421 hm ℓ ν (p x m)
theorem qq4425 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    HasFTaylorSeriesUpToOn N (qn2 (N+1) ℓ ν f)
      (qtk (N+1) ℓ ν p) {x | ℓ x ≤ 0} := by
  apply qq4423
  intro j hj
  apply qq4422
  apply (hp.compContinuousLinearMap (q3B ℓ ν (KAL.q56 j))).mono
  exact qq4420 ℓ ν hν (KAL.qn1 j).le
theorem qq4426 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (KAE.q3b ℓ f (qn2 (N+1) ℓ ν f)) := by
  apply HasFTaylorSeriesUpTo.contDiff
  apply qF4 ℓ ℓ.continuous f _ p _ hp
    (qq4425 ℓ ν hν f p hp)
  intro m hm x hx
  exact (qq4424 (by omega) ℓ ν p hx).symm
end KAN
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace KAN
open KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qn3 (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) :
    UniqueDiffOn ℝ {x | 0 ≤ ℓ x} := by
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge
      (show IsLinearMap ℝ (fun x => ℓ x) from ⟨ℓ.map_add, ℓ.map_smul⟩) 0
  · refine ⟨ν, ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hopen : IsOpen {x : E | (0 : ℝ) < ℓ x} :=
      isOpen_lt continuous_const ℓ.continuous
    have hmem : ν ∈ {x : E | (0 : ℝ) < ℓ x} := by
      simpa only [Set.mem_ofPred_eq, hν] using (zero_lt_one : (0 : ℝ) < 1)
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    intro x hx
    change 0 ≤ ℓ x
    exact le_of_lt hx
theorem qq4427 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (KAE.q3b ℓ f (qn2 (N+1) ℓ ν f)) ∧
      EqOn (KAE.q3b ℓ f (qn2 (N+1) ℓ ν f)) f {x | 0 ≤ ℓ x} := by
  refine ⟨qq4426 ℓ ν hν f _
    (hf.ftaylorSeriesWithin (qn3 ℓ ν hν)), ?_⟩
  intro x hx
  exact if_pos hx
theorem qF9 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ∃ g : E → F, ContDiff ℝ N g ∧ EqOn g f {x | 0 ≤ ℓ x} :=
  ⟨_, qq4427 ℓ ν hν f hf⟩
end KAN
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAN
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qFa {N : ℕ} {s U : Set E} (hU : IsOpen U)
    (f : E → F) (hf : ContDiffOn ℝ N f (s ∩ U))
    (η : E → ℝ) (hη : ContDiff ℝ N η) (hsupport : tsupport η ⊆ U) :
    ContDiffOn ℝ N (fun x => η x • f x) s := by
  intro x hx
  by_cases hxU : x ∈ U
  · have hfx : ContDiffWithinAt ℝ N f s x :=
      (contDiffWithinAt_inter (hU.mem_nhds hxU)).mp (hf x ⟨hx, hxU⟩)
    exact hη.contDiffAt.contDiffWithinAt.smul hfx
  · have hnot : x ∉ tsupport η := fun h => hxU (hsupport h)
    have he : (fun y => η y • f y) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
theorem qq4428 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {U : Set E} (hU : IsOpen U) (f : E → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ U))
    (η : E → ℝ) (hη : ContDiff ℝ N η) (hsupport : tsupport η ⊆ U) :
    ∃ g : E → F, ContDiff ℝ N g ∧
      ∀ x, 0 ≤ ℓ x → η x = 1 → g x = f x := by
  obtain ⟨g, hg, heq⟩ := qF9 ℓ ν hν
    (fun x => η x • f x) (qFa hU f hf η hη hsupport)
  refine ⟨g, hg, ?_⟩
  intro x hx hηx
  simpa only [hηx, one_smul] using heq hx
end KAN
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace KAN
variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qn4
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball 0 R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/2)) := by
  let b : ContDiffBump (0 : (EuclideanSpace ℝ (Fin m))) := ⟨R/2, 3*R/4, by positivity, by linarith⟩
  have hb : tsupport (b : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ ball 0 R := by
    have hs : tsupport (b : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ closedBall 0 (3*R/4) := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      change b x ≠ 0 at hx
      by_contra hn
      have hdist : 3*R/4 ≤ dist x 0 := (lt_of_not_ge hn).le
      exact hx (b.zero_of_le_dist hdist)
    exact hs.trans (closedBall_subset_ball (by linarith))
  obtain ⟨g, hg, heq⟩ := qq4428 ℓ ν hν
    isOpen_ball f hf b b.contDiff hb
  refine ⟨g, hg, ?_⟩
  intro x hx
  exact heq x hx.1 (b.one_of_mem_closedBall hx.2)
end KAN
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
  have hsurj := KAF.qfh (fderiv ℝ r x) hg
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
open Set Filter Metric
open scoped Topology ContDiff
namespace KAD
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
end KAD
end
end
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace KAD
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
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp (KAF.qfh g hg) 1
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
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace KAD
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
end KAD
end
end
section
noncomputable section
namespace KAD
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
end KAD
end
end
section
open Set Filter Metric
open scoped Topology ContDiff Manifold
noncomputable section
namespace KAM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem qtt {C : Set E} (hC : IsCompact C) :
    ∃ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀x, 0 ≤ ρ x) ∧ ∀x ∈ C, ρ x = 1 := by
  obtain ⟨R,hR,hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball,dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨ρ,hρ1,hρ0,hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,E)) hC.isClosed hsub (n := (⊤ : ℕ∞))
  refine ⟨ρ,?_,?_,fun x ↦ (hρ x).1,fun x hx ↦ hρ1.self_of_nhdsSet x hx⟩
  · exact contMDiff_iff_contDiff.mp ρ.contMDiff
  · exact HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hρ0
end KAM
end
end
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace KAM
open KAF
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def q4J (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun l := e.symm ((l : P),0)
  map_zero' := by simp
  map_add' l m := by
    change e.symm ((l : P) + (m : P),0) = _
    rw [← map_add]
    simp
omit [FiniteDimensional ℝ E] in
theorem qeJ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (R : ℝ) :
    {z | ‖q4J e b z‖ ≤ R}.Finite := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := (0 : P)) (r := ‖e.toContinuousLinearMap‖ * R))
  have hsub : (fun z : Submodule.span ℤ (Set.range b) ↦ (z : P)) ''
      {z | ‖q4J e b z‖ ≤ R} ⊆
      Metric.closedBall (0 : P) (‖e.toContinuousLinearMap‖ * R) ∩ Submodule.span ℤ (Set.range b) := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨?_,z.property⟩
    simp only [Metric.mem_closedBall,dist_zero_right]
    have h0 : ‖(z : P)‖ ≤ ‖e (q4J e b z)‖ := by
      simp [q4J]
    exact h0.trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  exact (hf.subset hsub).of_finite_image Subtype.val_injective.injOn
end KAM
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAI KAE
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
def q4V (n : ℕ) :
    q0 n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  q9O finProdFinEquiv
end KAF
end
end
section
open Set Module
open scoped Topology ContDiff
noncomputable section
namespace KAF
variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qna (L : E ≃L[ℝ] F) {r : F → ℝ}
    (hr : Differentiable ℝ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∀ x, (r ∘ L) x = 0 → fderiv ℝ (r ∘ L) x ≠ 0 := by
  intro x hx hz
  apply hreg (L x) hx
  have hcomp : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap := by
    rw [fderiv_comp x (hr (L x)) L.differentiableAt, L.fderiv]
  rw [hcomp] at hz
  ext v
  have hv := congrArg (fun A : E →L[ℝ] ℝ => A (L.symm v)) hz
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    L.apply_symm_apply, zero_apply] using hv
end KAF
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
local instance qq6041 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6042 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6043 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance qq6044 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
theorem q2D (hKΩ : K ⊆ closure Ω) :
    Function.Injective (q2.value (F := F) (hΩK := hΩK) (α := α)) := by
  intro f g hfg
  have hG : EqOn (qc (q2.qs f))
      (qc (q2.qs g)) Ω := by
    intro x hx
    rw [← (q2.qd4 f hx).fderiv,
      ← (q2.qd4 g hx).fderiv, hfg]
  have hGK := hG.of_subset_closure
    (q3T (q2.qs f))
    (q3T (q2.qs g)) hΩK hKΩ
  have hGval : q2.qs f = q2.qs g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [q1b _ x.property] using hGK x.property
  have hH : EqOn (qc (F := E →L[ℝ] E →L[ℝ] F) (q2.qt f))
      (qc (F := E →L[ℝ] E →L[ℝ] F) (q2.qt g)) Ω := by
    intro x hx
    rw [← (q2.qd5 f hx).fderiv,
      ← (q2.qd5 g hx).fderiv, hGval]
  have hHK := hH.of_subset_closure
    (q3T (F := E →L[ℝ] E →L[ℝ] F) (q2.qt f))
    (q3T (F := E →L[ℝ] E →L[ℝ] F) (q2.qt g)) hΩK hKΩ
  have hHval : q2.qt f = q2.qt g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [q1b _ x.property] using hHK x.property
  apply Subtype.ext
  apply Prod.ext hfg
  apply Prod.ext hGval
  exact KAK.q1.q2D hHval
end KAK.q2
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace KAE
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
end KAE
end
end
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace KAG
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
end KAG
end
end
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace KAA
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
open KAG
variable {m : ℕ}
theorem q4W {u : KAG.q5 m → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (KAG.ql u) := by
  have hd : HasCompactSupport (fderiv ℝ u) := hu.fderiv (𝕜 := ℝ)
  let T : (KAG.q5 m →L[ℝ] ℝ) → KAG.qb m :=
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
open KAG
variable {m : ℕ}
abbrev H1Pair (m : ℕ) :=
  Lp ℝ 2 (volume : Measure (KAG.q5 m)) ×
    Lp (KAG.qb m) 2 (volume : Measure (KAG.q5 m))
def q1B (u : KAG.q5 m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : H1Pair m :=
  ⟨(hu.continuous.memLp_of_hasCompactSupport hs).toLp u,
    ((KAG.q1L (hu.of_le (by simp))).memLp_of_hasCompactSupport
      (q4W hs)).toLp (KAG.ql u)⟩
def q7p (Ω : Set (KAG.q5 m)) : Set (H1Pair m) :=
  {p | ∃ (u : KAG.q5 m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u),
    tsupport u ⊆ Ω ∧ q1B u hu hs = p}
def H1Zero (Ω : Set (KAG.q5 m)) : Set (H1Pair m) := closure (q7p Ω)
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
omit [BorelSpace X] [SecondCountableTopology X] in
theorem qz.mono {Ω Ω' : Set X} {v : X} {u g : X → E}
    (hg : qz μ Ω v u g) (hsub : Ω' ⊆ Ω) :
    qz μ Ω' v u g :=
  fun φ hφ hs hφsub ↦ hg φ hφ hs (hφsub.trans hsub)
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
omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [CompleteSpace F] in
theorem qFM (A : X → E →L[ℝ] F) (φ : X → E) :
    tsupport (fun x ↦ A x (φ x)) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hnot
  apply hx
  change A x (φ x) = 0
  rw [image_eq_zero_of_notMem_tsupport hnot, map_zero]
omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [CompleteSpace F] in
theorem qbW (A : X → E →L[ℝ] F) {φ : X → E}
    (hs : HasCompactSupport φ) : HasCompactSupport (fun x ↦ A x (φ x)) :=
  hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (qFM A φ)
omit [NormedSpace ℝ X] [SecondCountableTopology X] [CompleteSpace E] in
theorem q7R (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (u : Lp E 2 μ) {φ : X → E} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (u x) (φ x)) μ := by
  have hp : MemLp φ 2 μ := hφ.memLp_of_hasCompactSupport hs
  apply (L2.integrable_inner (𝕜 := ℝ) u (hp.toLp φ)).congr
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx]
omit [SecondCountableTopology X] in
theorem qz.qjx
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (u g : Lp E 2 μ) (hg : qz μ Ω v u g) :
    qz μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs hsub
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := qbW _ hs
  have hBsub : tsupport B ⊆ Ω := (qFM _ φ).trans hsub
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := qbW _ hs
  have hDs : HasCompactSupport D :=
    qbW _ (hs.fderiv_apply ℝ v)
  have hder (x : X) : fderiv ℝ B x v = C x + D x := by
    have ha := adj.hasFDerivAt.comp x (hA.differentiable one_ne_zero x).hasFDerivAt
    have hb := (ha.clm_apply (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simpa [B, C, D, ContinuousLinearMap.comp_apply, add_comm] using congrArg (fun L ↦ L v) hb
  have hbint := q7R μ g hB.continuous hBs
  have hcint := q7R μ u hC hCs
  have hdint := q7R μ u hD hDs
  have he := hg B hB hBs hBsub
  simp_rw [hder, inner_add_right] at he
  rw [integral_add hcint hdint] at he
  have hleft (x : X) :
      inner ℝ (A x (g x) + fderiv ℝ A x v (u x)) (φ x) =
        inner ℝ (g x) (B x) + inner ℝ (u x) (C x) := by
    rw [inner_add_left]
    exact congrArg₂ (· + ·)
      ((A x).adjoint_inner_right (g x) (φ x)).symm
      ((fderiv ℝ A x v).adjoint_inner_right (u x) (φ x)).symm
  have hright (x : X) : inner ℝ (A x (u x)) (fderiv ℝ φ x v) =
      inner ℝ (u x) (D x) := by
    exact ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith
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
theorem qz.neg_Lp
    {Ω : Set X} {v : X} {u g : Lp E 2 μ}
    (hu : qz μ Ω v u g) :
    qz μ Ω v (-u : Lp E 2 μ) (-g : Lp E 2 μ) := by
  have hraw : qz μ Ω v
      (fun x ↦ -u x) (fun x ↦ -g x) := by
    intro φ hφ hs hsub
    simp_rw [inner_neg_left, integral_neg]
    rw [hu φ hφ hs hsub]
  apply KAA.qz.q4x μ hraw
  · filter_upwards [Lp.coeFn_neg u] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_neg g] with x hx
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
omit [SecondCountableTopology X] in
theorem qz.map_Lp
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set X} {v : X} {u g : Lp E 2 μ}
    (hu : qz μ Ω v u g) (L : E →L[ℝ] F) :
    qz μ Ω v (L.compLp u) (L.compLp g) := by
  have hr := hu.qjx μ (fun _ ↦ L) contDiff_const u g
  have hc (x : X) : fderiv ℝ (fun _ : X ↦ L) x = 0 :=
    (hasFDerivAt_const (c := L) x).fderiv
  have hr' : qz μ Ω v (fun x ↦ L (u x)) (fun x ↦ L (g x)) := by
    simpa only [hc, zero_apply, add_zero] using hr
  apply KAA.qz.q4x μ hr'
  · filter_upwards [L.coeFn_compLp u] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [L.coeFn_compLp g] with x hx
    exact fun _ ↦ hx.symm
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace KAA
open KAG
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def q1m (Ω : Set (KAG.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAG.q5 m)) → Prop
  | 0, _ => True
  | k + 1, u => ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAG.q5 m)),
      qz volume Ω (Pi.single i 1) u g ∧ q1m Ω k g
def q90 (Ω : Set (KAG.q5 m)) : ℕ → H1Pair m → Prop
  | 0, _ => True
  | k + 1, p => ∀ i : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      qz volume Ω (Pi.single i 1) p.1 q.1 ∧
      qz volume Ω (Pi.single i 1) p.2 q.2 ∧ q90 Ω k q
omit [CompleteSpace E] in
theorem q1m.add {Ω : Set (KAG.q5 m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (KAG.q5 m))}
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
theorem q1m.neg {Ω : Set (KAG.q5 m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (KAG.q5 m))}
    (hu : q1m Ω k u) : q1m Ω k (-u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨-g, hd.neg_Lp volume, ih hg⟩
omit [CompleteSpace E] in
theorem q1m.sub {Ω : Set (KAG.q5 m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (KAG.q5 m))}
    (hu : q1m Ω k u) (hw : q1m Ω k w) :
    q1m Ω k (u - w) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg
omit [CompleteSpace E] in
theorem q1m.zero (Ω : Set (KAG.q5 m)) (k : ℕ) :
    q1m Ω k (0 : Lp E 2 (volume : Measure (KAG.q5 m))) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    intro i
    exact ⟨0, KAA.qz.qq4555 volume Ω (Pi.single i 1), ih⟩
theorem q1m.map
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set (KAG.q5 m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (KAG.q5 m))}
    (hu : q1m Ω k u) (L : E →L[ℝ] F) :
    q1m Ω k (L.compLp u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨L.compLp g, hd.map_Lp volume L, ih hg⟩
theorem q90.value {Ω : Set (KAG.q5 m)} {k : ℕ} {p : H1Pair m}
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
open KAG
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def q4m (f : KAG.q5 m → E) (i : Fin (m + 1)) : KAG.q5 m → E :=
  fun x ↦ fderiv ℝ f x (Pi.single i 1)
def q6y : List (Fin (m + 1)) →
    (KAG.q5 m → E) → KAG.q5 m → E
  | [], f => f
  | i :: α, f => q4m (q6y α f) i
theorem qjF {f : KAG.q5 m → E}
    (hf : ContDiff ℝ ∞ f) (i : Fin (m + 1)) : ContDiff ℝ ∞ (q4m f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
theorem qnw {f : KAG.q5 m → E}
    (hf : ContDiff ℝ ∞ f) (α : List (Fin (m + 1))) :
    ContDiff ℝ ∞ (q6y α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact qjF ih i
def q3p (f : KAG.q5 m → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ α : List (Fin (m + 1)), ∃ C : ℝ,
    ∀ x, ‖q6y α f x‖ ≤ C
theorem qq4604 {f g : KAG.q5 m → E}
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
theorem q3p.add {f g : KAG.q5 m → E}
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
open KAG
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q7r (K : Set (KAG.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAG.q5 m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAG.q5 m)),
        qz volume univ (Pi.single i 1) u g ∧
          q7r K k g
omit [CompleteSpace E] in
theorem q7r.support {K : Set (KAG.q5 m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (KAG.q5 m))} (hu : q7r K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
omit [CompleteSpace E] in
theorem q7r.add {K : Set (KAG.q5 m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (KAG.q5 m))}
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
open Set
open scoped ContDiff
namespace KAA
open KAG
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qq4739 (L : E →L[ℝ] F)
    {f : KAG.q5 m → E} (hf : ContDiff ℝ ∞ f)
    (α : List (Fin (m + 1))) :
    q6y α (fun x => L (f x)) =
      fun x => L (q6y α f x) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [q6y, ih]
    funext x
    have hd := L.hasFDerivAt.comp x
      ((qnw hf α).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun T => T (Pi.single i 1)) hd.fderiv
theorem q3p.map (L : E →L[ℝ] F) {f : KAG.q5 m → E}
    (hf : q3p f) : q3p (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp hf.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  refine ⟨‖L‖ * C, ?_⟩
  intro x
  rw [qq4739 L hf.1]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L))
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace KAA
open KAG
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q1X (Ω : Set (KAG.q5 m)) (k : ℕ)
    (u : KAG.q5 m → E) : Prop :=
  ∃ U : Lp E 2 (volume : Measure (KAG.q5 m)),
    (∀ᵐ x ∂volume, x ∈ Ω → u x = U x) ∧ q1m Ω k U
omit [CompleteSpace E] in
theorem q1X.add {Ω : Set (KAG.q5 m)} {k : ℕ}
    {u v : KAG.q5 m → E} (hu : q1X Ω k u)
    (hv : q1X Ω k v) : q1X Ω k (fun x => u x + v x) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨V, hV, hs⟩ := hv
  refine ⟨U + V, ?_, hr.add hs⟩
  filter_upwards [hU, hV, Lp.coeFn_add U V] with x hx hy hz
  exact fun hxs => by rw [hx hxs, hy hxs, hz]; rfl
omit [CompleteSpace E] in
theorem q1X.neg {Ω : Set (KAG.q5 m)} {k : ℕ}
    {u : KAG.q5 m → E} (hu : q1X Ω k u) :
    q1X Ω k (fun x => -u x) := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨-U, ?_, hr.neg⟩
  filter_upwards [hU, Lp.coeFn_neg U] with x hx hy
  exact fun hxs => by rw [hx hxs, hy]; rfl
omit [CompleteSpace E] in
theorem q1X.sub {Ω : Set (KAG.q5 m)} {k : ℕ}
    {u v : KAG.q5 m → E} (hu : q1X Ω k u)
    (hv : q1X Ω k v) : q1X Ω k (fun x => u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg
theorem q1X.map {Ω : Set (KAG.q5 m)} {k : ℕ}
    {u : KAG.q5 m → E} (hu : q1X Ω k u) (L : E →L[ℝ] F) :
    q1X Ω k (fun x => L (u x)) := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨L.compLp U, ?_, hr.map L⟩
  filter_upwards [hU, L.coeFn_compLp U] with x hx hy
  exact fun hxs => (congrArg L (hx hxs)).trans hy.symm
end KAA
end
end
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace KAA
open KAG
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
def q7s (Ω K : Set (KAG.q5 m)) :
    ℕ → Lp E 2 (volume : Measure (KAG.q5 m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (KAG.q5 m)),
        qz volume Ω (Pi.single i 1) u g ∧
          q7s Ω K k g
omit [CompleteSpace E] in
theorem q7s.support {Ω K : Set (KAG.q5 m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (KAG.q5 m))} (hu : q7s Ω K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
omit [CompleteSpace E] in
theorem q7s.add {Ω K : Set (KAG.q5 m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (KAG.q5 m))}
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
open KAG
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
open Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAK.q2
end KAK.q2
namespace KAF
open KAI KAK KAC
theorem q7u {n s : ℕ}
    {Ω K : Set (KAF.q0 n s)} {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → KAF.Q)
    (g : q2 (F := ℝ) hΩK α) (f : KAF.q0 n s → ℝ) (x : K)
    (h : KAK.q2.qt g x = fderiv ℝ (fderiv ℝ f) x) :
    KAK.q1.value (KAF.qN hΩK α slots g) x = KAF.q4 slots f x := by
  change KAI.qW slots (fun i j ↦ KAK.q2.qt g x
    (KAF.qd i) (KAF.qd j)) = _
  rw [h]
  rfl
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAD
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
end KAD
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
  apply KAD.qq4831 hS hconv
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
namespace KAD
open Set InnerProductSpace KAF KAI KAC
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
end KAD
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace KAD
open KAK KAF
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
end KAD
end
end
section
noncomputable section
open Set Metric InnerProductSpace
namespace KAD
open KAK KAE
variable {m : ℕ}
def q3K (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := closedBall x₀ ρ ∩ {x | 0 ≤ x k}
theorem quC (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : IsCompact (q3K k x₀ ρ) :=
  (isCompact_closedBall x₀ ρ).inter_right (isClosed_le continuous_const (by fun_prop))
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
open Set Filter Metric
open scoped Topology ContDiff
namespace KAD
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
end KAD
end
end
section
noncomputable section
open Set Metric
namespace KAD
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
end KAD
end
end
section
noncomputable section
namespace KAD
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
end KAD
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAF
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance qq6596 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6597 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6598 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6599 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6600 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6601 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6602 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6603 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem hasFDerivWithinAt_closure_of_continuous_trace
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    {x : E} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt f (G x) (closure Ω) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hc hΩ
    (fun y hy => (hf y hy).mono subset_closure)
  have he : G =ᶠ[𝓝[Ω] x] fderiv ℝ f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv.symm
  exact ((hG x hx).mono subset_closure).congr' he
theorem qb9 (n : ℕ) {S : Set E}
    {f : E → F} {G : E → E →L[ℝ] F}
    (hG : ContDiffOn ℝ n G S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (G x) S x) :
    ContDiffOn ℝ (n+1) f S := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := (n : ℕ∞ω)) (by simp)).mpr
  intro x hx
  rw [insert_eq_of_mem hx]
  exact ⟨S, self_mem_nhdsWithin, by simp, G, hd, hG⟩
end KAF
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace KAF
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivWithinAt_of_chart_trace
    {Ω D S K : Set E} (hS : IsOpen S) (hc : Convex ℝ S)
    {G P : E → E} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGD : MapsTo G (closure S) D) (hGΩ : MapsTo G S Ω)
    (hPK : MapsTo P K (closure S))
    {a : E} (hPa : P a ∈ closure S) (hK : K ∈ 𝓝[D] a)
    (hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f D) (hA : ContinuousOn A D)
    (hd : ∀ x ∈ Ω, HasFDerivAt f (A x) x) :
    HasFDerivWithinAt f (A a) D a := by
  let B := fun z => (A (G z)).comp (fderiv ℝ G z)
  have hfG : ContinuousOn (fun z => f (G z)) (closure S) :=
    hf.comp hG.continuous.continuousOn hGD
  have hB : ContinuousOn B (closure S) :=
    (hA.comp hG.continuous.continuousOn hGD).clm_comp
      (hG.continuous_fderiv (by norm_num)).continuousOn
  have hdG : ∀ z ∈ S, HasFDerivAt (fun y => f (G y)) (B z) z := by
    intro z hz
    exact (hd (G z) (hGΩ hz)).comp z
      ((hG.differentiable (by norm_num) z).hasFDerivAt)
  have hclosed := hasFDerivWithinAt_closure_of_continuous_trace hS hc hfG hB hdG hPa
  have hcomposed := hclosed.comp a
    ((hP.differentiable (by norm_num) a).hasFDerivAt.hasFDerivWithinAt) hPK
  have hGP : G (P a) = a := hinv.eq_of_nhds
  have hlinear : (fderiv ℝ G (P a)).comp (fderiv ℝ P a) =
      ContinuousLinearMap.id ℝ E := by
    have hh := hinv.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (G ∘ P) a = fderiv ℝ id a at hh
    rw [((hG.differentiable (by norm_num) (P a)).hasFDerivAt.comp a
      ((hP.differentiable (by norm_num) a).hasFDerivAt)).fderiv, fderiv_id] at hh
    exact hh
  have hder : (B (P a)).comp (fderiv ℝ P a) = A a := by
    dsimp [B]
    rw [ContinuousLinearMap.comp_assoc, hlinear, ContinuousLinearMap.comp_id, hGP]
  rw [hder] at hcomposed
  have he : (fun x => f (G (P x))) =ᶠ[𝓝 a] f := hinv.fun_comp f
  exact (hcomposed.congr_of_eventuallyEq
    (he.symm.filter_mono nhdsWithin_le_nhds) he.symm.eq_of_nhds).mono_of_mem_nhdsWithin hK
end KAF
end
end
section
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace KAF
open KAD
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_open (v : E) : IsOpen (KAD.q2C v) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (innerSL ℝ v).continuous)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_convex (v : E) : Convex ℝ (KAD.q2C v) := by
  have he : KAD.q2C v = Metric.ball 0 1 ∩ (innerSL ℝ v) ⁻¹' Ioi 0 := by
    ext x
    simp [KAD.q2C, Metric.mem_ball, dist_zero_right]
  rw [he]
  exact (convex_ball _ _).inter ((convex_Ioi 0).linear_preimage (innerSL ℝ v).toLinearMap)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem closure_openHalfBall_subset (v : E) :
    closure (KAD.q2C v) ⊆ KAD.qf v := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (innerSL ℝ v).continuous)
omit [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem mem_closure_openHalfBall {v z : E} (hv : ‖v‖ = 1)
    (hn : ‖z‖ < 1) (hi : 0 ≤ inner ℝ v z) : z ∈ closure (KAD.q2C v) := by
  rcases hi.eq_or_lt with he | hp
  · exact KAD.qq4857 hv hn he.symm
  · exact subset_closure ⟨hn, hp⟩
omit [Nontrivial E] in
theorem hasFDerivWithinAt_regular_sublevel_of_continuous_trace
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0})
    (hA : ContinuousOn A {x | r x ≤ 0})
    (hd : ∀ x, r x < 0 → HasFDerivAt f (A x) x)
    {a : E} (ha : r a ≤ 0) :
    HasFDerivWithinAt f (A a) {x | r x ≤ 0} a := by
  by_cases hzero : r a = 0
  · obtain ⟨v, c, C, G, P, hv, hc, _, hG, hP, hG0, hchart⟩ :=
      KAD.qtp hr a (hreg a hzero) isOpen_univ (mem_univ a)
    have hz : (0 : E) ∈ Metric.closedBall 0 2 := by simp
    obtain ⟨hPa, R, hR, V, hV, haV, _, hGP, hPV⟩ :=
      KAD.qbT hP hG hG0 (hchart 0 hz).2.1
        (by norm_num : (0 : ℝ) < 1/2)
    have hball (z : E) (hz : ‖z‖ ≤ 1) : z ∈ Metric.closedBall 0 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hz.trans (by norm_num : (1 : ℝ) ≤ 2))
    have hlevel (z : E) (hz : ‖z‖ ≤ 1) : r (G z) = -c * inner ℝ v z := by
      simpa only [hzero, sub_zero] using (hchart z (hball z hz)).2.2.1
    have hGD : MapsTo G (closure (KAD.q2C v)) {x | r x ≤ 0} := by
      intro z hz
      have hh := closure_openHalfBall_subset v hz
      change r (G z) ≤ 0
      rw [hlevel z hh.1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hh.2
    have hGΩ : MapsTo G (KAD.q2C v) {x | r x < 0} := by
      intro z hz
      change r (G z) < 0
      rw [hlevel z hz.1.le]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz.2
    have hPK : MapsTo P (V ∩ {x | r x ≤ 0}) (closure (KAD.q2C v)) := by
      intro y hy
      have hn : ‖P y‖ < 1/2 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hPV hy.1
      have hn1 : ‖P y‖ < 1 := hn.trans (by norm_num)
      apply mem_closure_openHalfBall hv hn1
      have hval := hlevel (P y) hn1.le
      rw [hGP y hy.1] at hval
      have hnonpos : r y ≤ 0 := hy.2
      nlinarith
    have hK : V ∩ {x | r x ≤ 0} ∈ 𝓝[{x | r x ≤ 0}] a :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds haV)) self_mem_nhdsWithin
    have hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
      filter_upwards [hV.mem_nhds haV] with x hx
      exact hGP x hx
    have hPclosure : P a ∈ closure (KAD.q2C v) := by
      rw [hPa]
      exact mem_closure_openHalfBall hv (by simp) (by simp)
    exact hasFDerivWithinAt_of_chart_trace (openHalfBall_open v) (openHalfBall_convex v)
      (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGD hGΩ hPK hPclosure hK hinv hf hA hd
  · exact (hd a (lt_of_le_of_ne ha hzero)).hasFDerivWithinAt
end KAF
end
end
section
noncomputable section
open Set Module
namespace KAK.q2
open KAF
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
    (hΩper : KAF.q6 e b (fun x => x ∈ Ω))
    (hKper : KAF.q6 e b (fun x => x ∈ K))
    (u : q2 (F := F) hΩK α)
    (hu : KAF.q6 e b (qc (q2.value u))) :
    KAF.q6 e b (qc (q2.qs u)) := by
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
open KAF
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6652 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6653 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem qq5199
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : q2 (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖qc (q2.qs U) x-qc (q2.qs U) y‖ ≤
          C*‖U‖*dist x y^α) :
    ∃ C > 0, ∀ U : q2.qn (hΩK := hΩK) (α := α) e b,
      ∀ x y : {x | r x ≤ 0},
        ‖q2.qs U.val x-q2.qs U.val y‖ ≤ C*‖U‖*dist x y^α := by
  let Z := q2.qn (hΩK := hΩK) (α := α) e b
  let g : Z → E → (E →L[ℝ] ℝ) := fun U => qc (q2.qs U.val)
  have hnorm (U : Z) (x : E) (hx : r x ≤ 0) : ‖g U x‖ ≤ ‖U‖ := by
    change ‖qc (q2.qs U.val) x‖ ≤ ‖U‖
    rw [q1b (q2.qs U.val) (show x ∈ {x | r x ≤ 0} from hx)]
    exact ((q2.qs U.val).norm_coe_le_norm ⟨x,hx⟩).trans (q2.q74 U.val)
  have hperiod (U : Z) : KAF.q6 e b (g U) := by
    apply q2.qvi (isOpen_lt hr continuous_const) hKΩ
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) < 0) = (r x < 0)
      rw [hrp x l]
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) ≤ 0) = (r x ≤ 0)
      rw [hrp x l]
    · exact U.property.2
  let S := cthickening 1 (KAF.q1S e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (KAF.q3Y e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ a ∈ S, ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (U : Z) x, x ∈ S → dist x a ≤ ρ →
        ‖g U x‖ ≤ C*‖U‖ ∧ ∀ y, y ∈ S → dist y a ≤ ρ →
          ‖g U x-g U y‖ ≤ C*‖U‖*dist x y^α := by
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
  obtain ⟨C,hC,_,hh⟩ := KAD.qog hS g
    (fun U : Z => ‖U‖) (fun U => norm_nonneg U) hα hloc
  refine ⟨C+2,by linarith,?_⟩
  intro U x y
  have hhglobal := KAF.qez e b hrp hbounded
    (fun _ : Unit => g U) (fun _ => hperiod U) hα.le
    (mul_nonneg hC.le (norm_nonneg U)) (norm_nonneg U)
    (fun _ => hnorm U) (fun _ x hx y hy => hh U x hx y hy)
  have hb := hhglobal () x x.property y y.property
  change ‖qc (q2.qs U.val) x-
    qc (q2.qs U.val) y‖ ≤ (C*‖U‖+2*‖U‖)*dist (x : E) y^α at hb
  rw [q1b _ x.property, q1b _ y.property] at hb
  simpa only [Subtype.dist_eq, add_mul, mul_assoc,
    one_mul] using hb
omit [ProperSpace E] [Fintype ι] in
theorem qq5200
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {Ω D : Set E} (hΩD : Ω ⊆ D) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hbound : ∀ U : q2.qn (hΩK := hΩD) (α := α) e b,
      ∀ x y : D,
      ‖q2.qs U.val x-q2.qs U.val y‖ ≤ C*‖U‖*dist x y^α) :
    ∃ L : q2.qn (hΩK := hΩD) (α := α) e b →L[ℝ]
        q1 D (E →L[ℝ] ℝ) α,
      ∀ U, KAK.q1.value (L U) = q2.qs U.val := by
  let Z := q2.qn (hΩK := hΩD) (α := α) e b
  let T (U : Z) : q1 D (E →L[ℝ] ℝ) α :=
    KAK.q1.ofBounded hα (q2.qs U.val) (hbound U)
  have hT (U : Z) : KAK.q1.value (T U) = q2.qs U.val := rfl
  let L₀ : Z →ₗ[ℝ] q1 D (E →L[ℝ] ℝ) α := {
    toFun := T
    map_add' := by
      intro U W
      apply KAK.q1.q2D
      rfl
    map_smul' := by
      intro c U
      apply KAK.q1.q2D
      rfl }
  have hn (U : Z) : ‖L₀ U‖ ≤ max 1 C*‖U‖ := by
    have ht := KAK.q1.q5g hα (q2.qs U.val)
      (mul_nonneg hC.le (norm_nonneg U)) (hbound U)
    refine ht.trans (max_le ?_ ?_)
    · exact (q2.q74 U.val).trans
        (le_mul_of_one_le_left (norm_nonneg U) (le_max_left _ _))
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U)
  exact ⟨L₀.mkContinuous (max 1 C) hn,hT⟩
theorem qq5201
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : q2 (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖qc (q2.qs U) x-qc (q2.qs U) y‖ ≤
          C*‖U‖*dist x y^α) :
    ∃ L : q2.qn (hΩK := hΩK) (α := α) e b →L[ℝ]
        q1 {x | r x ≤ 0} (E →L[ℝ] ℝ) α,
      ∀ U, KAK.q1.value (L U) = q2.qs U.val := by
  obtain ⟨C,hC,hbound⟩ := q2.qq5199 e b hK hr
    hrp hbounded hΩK hKΩ hα hlocal
  exact q2.qq5200 e b hΩK hα.le hC hbound
end KAK.q2
end
end
section
noncomputable section
open Set Metric
namespace KAK.q2
open KAF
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
  obtain ⟨M,hM,_,hLip⟩ := KAF.qdh P hP (isCompact_closedBall a ρ)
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
open KAD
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
    KAD.qoe e k hr a hreg
  let S := KAD.q57 e k
  have hclosed (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) :
      e.symm z ∈ KAD.q3K k 0 (1/2) := by
    simpa only [S, KAD.qdK, mem_preimage] using hz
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
  obtain ⟨R,hR,V,_,_,hRV,hleft,hPV⟩ := KAD.quu hc
    (hP.of_le (by simp)) (hG.of_le (by simp)) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1
    (fun z hz => (hchart z hz).2) ha (by norm_num : (0 : ℝ) < 1/4)
  let ρ := min R (1/2)
  have hρ : 0 < ρ := lt_min hR (by norm_num)
  have hsmall : closedBall a ρ ⊆ closedBall a R := closedBall_subset_closedBall (min_le_left _ _)
  have hmaps : MapsTo P (closedBall a ρ ∩ {x | r x ≤ 0}) (closure S) := by
    intro x hx
    have hp := hPV ⟨hsmall hx.1,hx.2⟩
    change P x ∈ closure (KAD.q57 e k)
    rw [KAD.qdK]
    change e.symm (P x) ∈ KAD.q3K k 0 (1/2)
    refine ⟨?_,hp.2⟩
    have hn : ‖P x‖ < (1/4 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hp.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans (by norm_num)
  obtain ⟨C,hC,hbound⟩ := q2.qJU hΩK
    (KAD.qof e k) (KAD.qv9 e k)
    (KAD.qva e k)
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
open KAF KAI KAD
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6662 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6663 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qJV
    (hn : 0 < n) {r : (KAF.q0 n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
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
    · let e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (KAF.q0 n 4) := (KAF.q4V n).symm
      let k : Fin (n*4) := ⟨0,by omega⟩
      exact q2.qq5203 e₀ k hr hΩK hzero (hreg a hzero) hα1
theorem qq5206
    (hn : 0 < n) (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (KAF.q0 n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ L : q2.qn (hΩK := hΩK) (α := α) e b →L[ℝ]
        q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α,
      ∀ U, KAK.q1.value (L U) = q2.qs U.val := by
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r (hr.of_le (by simp)) hreg]
  exact q2.qq5201 e b hK hr.continuous
    hrp hbounded hΩK hKΩ hα (q2.qJV hn hr hreg hΩK hα1)
end KAK.q2
end
end
section
open Set Metric
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAI KAC KAK
theorem qvl {Z P : Type*} [TopologicalSpace Z]
    [TopologicalSpace P] [CompactSpace P] (q : Z → P → ℝ)
    (hq : Continuous (fun p : Z × P ↦ q p.1 p.2)) :
    IsOpen {z | ∀ p, 0 < q z p} := by
  classical
  have hc : IsClosed (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  have he : {z | ∀ p, 0 < q z p} =
      (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0})ᶜ := by
    ext z
    change (∀ p, 0 < q z p) ↔ ¬ z ∈ Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}
    constructor
    · intro hz ⟨⟨z', p⟩, hp, heq⟩
      change z' = z at heq
      subst z'
      exact (not_le_of_gt (hz p)) hp
    · intro hz p
      apply lt_of_not_ge
      intro hp
      exact hz ⟨(z, p), hp, rfl⟩
  rw [he]
  exact hc.isOpen_compl
theorem qba {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : A.IsHermitian) :
    (KAC.q8 A).PosDef ↔
      ∀ z ∈ sphere (0 : Fin n → Q) 1, 0 < (qC A z).re := by
  rw [KAC.qad hA]
  constructor
  · intro h z hz
    apply h z
    intro hzero
    simp [hzero] at hz
  · intro h z hz
    let u : Fin n → Q := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
    have hzu : ‖z‖ • u = z := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
    have hpos : 0 < (qC A u).re := h u (by simpa [mem_sphere, dist_zero_right] using hu)
    have hs := congrArg (fun q : Q ↦ q.re) (qzE A ‖z‖ u)
    rw [hzu] at hs
    change (qC A z).re = ‖z‖ ^ 2 * (qC A u).re at hs
    rw [hs]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hpos
end KAF
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAI KAK KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def qgI
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) : Prop :=
  ∀ f : KAK.q2L (K := D) (α := α) e lat,
    ∃ w : KAK.q2 (F := ℝ) hΩD α, w ∈ KAK.q2.q2a e lat ∧
      ∀ x, KAC.qr n (A x)
        (KAK.q1.value (qN hΩD α KAI.q3 w) x) = KAK.q1.value f.val x
omit [Fintype ι] in
theorem qgI.congr
    {e : q0 n 4 ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {Ω D : Set (q0 n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    {A B : D → Matrix (Fin n) (Fin n) Q}
    (h : qgI e lat hΩD α A) (hAB : ∀ x, B x = A x) :
    qgI e lat hΩD α B := by
  have he : B = A := funext hAB
  rwa [he]
omit [Fintype ι] in
theorem qq5300
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (q0 n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (A : D → Matrix (Fin n) (Fin n) Q)
    (h : ∃ C : ℝ, 0 < C ∧
      ∀ f : KAK.q2L (K := D) (α := α) e lat,
      ∃ w : KAK.q2 (F := ℝ) hΩD α, ‖w‖ ≤ C * ‖f‖ ∧
        w ∈ KAK.q2.q2a e lat ∧
        ∀ x, KAC.qr n (A x)
          (KAK.q1.value (qN hΩD α KAI.q3 w) x) = KAK.q1.value f.val x) :
    qgI e lat hΩD α A := by
  obtain ⟨C, hC, h⟩ := h
  intro f
  obtain ⟨w, hwC, hw, hwe⟩ := h f
  exact ⟨w, hw, hwe⟩
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
end KAF
end
end
section
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace KAF
open KAI KAK KAC
variable {m s : ℕ} {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6725 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6726 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6727 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6728 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6729 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem qq5302
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : KAK.q2 (F := ℝ) hΩK α) :
    fderiv ℝ (q44 hα slots) f =
      (fderiv ℝ (KAK.q3z hα m) (qN hΩK α slots f)).comp
        (qN hΩK α slots) := by
  let J := qN hΩK α slots
  have hF := ((KAK.qja (X := K) hα m 1).differentiable
    (by norm_num) (J f)).hasFDerivAt
  have hchain : HasFDerivAt (q44 hα slots)
      ((fderiv ℝ (KAK.q3z hα m) (J f)).comp J) f :=
    hF.comp f J.hasFDerivAt
  exact hchain.fderiv
theorem qKc
    (hα : 0 ≤ α) (slots : Fin s → Q) (f w : KAK.q2 (F := ℝ) hΩK α) (x : K) :
    KAK.q1.value (fderiv ℝ (q44 hα slots) f w) x =
      KAC.qr m
        (KAK.q1.value (qN hΩK α slots f) x)
        (KAK.q1.value (qN hΩK α slots w) x) := by
  rw [qq5302, ContinuousLinearMap.comp_apply]
  exact KAK.qq4294 hα m
    (qN hΩK α slots f) (qN hΩK α slots w) x
end KAF
end
end
section
noncomputable section
namespace KAF
theorem qq5303
    {X Y E G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : X →L[ℝ] E) (j : Y →L[ℝ] G)
    (F : X → Y) (H : E → G) (v : E) (u w : X)
    (hF : DifferentiableAt ℝ F u) (hH : DifferentiableAt ℝ H (v + i u))
    (heq : ∀ z, j (F z) = H (v + i z)) :
    j (fderiv ℝ F u w) = fderiv ℝ H (v + i u) (i w) := by
  have hleft : HasFDerivAt (fun z ↦ j (F z)) (j.comp (fderiv ℝ F u)) u :=
    j.hasFDerivAt.comp u hF.hasFDerivAt
  have hin : HasFDerivAt (fun z ↦ v + i z) i u := i.hasFDerivAt.const_add v
  have hright : HasFDerivAt (fun z ↦ j (F z))
      ((fderiv ℝ H (v + i u)).comp i) u := by
    simp_rw [heq]
    exact hH.hasFDerivAt.comp u hin
  exact congrArg (fun T : X →L[ℝ] G ↦ T w) (hleft.unique hright)
end KAF
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAI KAK KAC
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : q0 m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance qq6730 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6731 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6732 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6733 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6734 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem qgJ
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : KAK.q2 (F := ℝ) hΩK α)
    (hv : q6 e b (KAK.qc (KAK.q2.value v)))
    (u w : KAK.q2.qn (hΩK := hΩK) (α := α) e b) :
    (fderiv ℝ (q3J hΩ hKΩ hΩper hKper hα slots v hv) u w).val =
      fderiv ℝ (q44 hα slots) (v + u.val) w.val := by
  let X := KAK.q2.qn (hΩK := hΩK) (α := α) e b
  let Y := KAK.q2L (K := K) (α := α) e b
  let iX : X →L[ℝ] KAK.q2 (F := ℝ) hΩK α :=
    (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  let iY : Y →L[ℝ] KAK.q1 K ℝ α := (KAK.q7N (K := K) (α := α) e b).subtypeL
  let F : X → Y := q3J hΩ hKΩ hΩper hKper hα slots v hv
  have hF : DifferentiableAt ℝ F u :=
    (qEi hΩ hKΩ hΩper hKper hα slots v hv).differentiable
      (by simp) u
  have hout : DifferentiableAt ℝ (q44 hα slots) (v + u.val) :=
    (qsZ hα slots 1).differentiable (by norm_num) _
  exact qq5303 iX iY F (q44 hα slots)
    v u w hF hout (fun _ ↦ rfl)
omit [Fintype ι] in
theorem qKd
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : KAK.q2 (F := ℝ) hΩK α)
    (hv : q6 e b (KAK.qc (KAK.q2.value v)))
    (u w : KAK.q2.qn (hΩK := hΩK) (α := α) e b) (x : K) :
    KAK.q1.value
      (fderiv ℝ (q3J hΩ hKΩ hΩper hKper hα slots v hv) u w).val x =
      KAC.qr m
        (KAK.q1.value (qN hΩK α slots (v + u.val)) x)
        (KAK.q1.value (qN hΩK α slots w.val) x) := by
  rw [qgJ]
  exact qKc hα slots (v + u.val) w.val x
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
open Set Module
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAI KAK KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5307
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : q0 n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (u : KAK.q2 (F := ℝ) hΩK α)
    (hu : u ∈ KAK.q2.q2a e lat)
    (hLu : ∀ x : {x | r x ≤ 0}, KAC.qr n (A x)
      (KAK.q1.value (qN hΩK α KAI.q3 u) x) = 0) :
    u = 0 := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hL (x) (hx : r x < 0) :
      qM A (KAK.qc (KAK.q2.value u)) x = 0 := by
    unfold qM
    rw [← qiN hΩ hΩK α KAI.q3 u hx]
    exact hLu ⟨x, hΩK hx⟩
  have hb (x) (hx : r x = 0) : KAK.qc (KAK.q2.value u) x = 0 := by
    rw [KAK.q1b (KAK.q2.value u) hx.le]
    exact hu.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false, not_false_eq_true])
  have hz := qKg e lat hC hr
    (KAK.q2.q9D hΩ u) (KAK.q3T _) hrper hu.2
    hbounded hA hL hrL hb
  apply KAK.q2.q2D hclosure
  apply BoundedContinuousFunction.ext
  intro x
  change KAK.q2.value u x = 0
  have h := hz x x.property
  simpa only [KAK.q1b _ x.property] using h
end KAF
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAI KAK KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6735 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6736 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6737 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6738 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6739 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem qq5308
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : q0 n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < qM A r x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (L : KAK.q2.qn (hΩK := hΩK) (α := α) e lat →L[ℝ] Z)
    (hL : ∀ w, L w = 0 → ∀ x : {x | r x ≤ 0},
      KAC.qr n (A x)
        (KAK.q1.value (qN hΩK α KAI.q3 w.val) x) = 0) :
    Function.Injective L := by
  have hker (w) (hw : L w = 0) : w = 0 := by
    apply Subtype.ext
    exact qq5307 e lat hC hr hrper hbounded hclosure
      A hA hrL w.val w.property (hL w hw)
  intro w z hwz
  apply sub_eq_zero.mp
  apply hker (w - z)
  rw [map_sub, hwz, sub_self]
theorem qq5309
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩper : q6 e lat (fun x ↦ r x < 0))
    (hKper : q6 e lat (fun x ↦ r x ≤ 0))
    (hα : 0 ≤ α) (v : KAK.q2 (F := ℝ) hΩK α)
    (hv : q6 e lat (KAK.qc (KAK.q2.value v)))
    (u : KAK.q2.qn (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (KAC.q8
      (KAK.q1.value (qN hΩK α KAI.q3 (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hbarrier : ∀ x (hx : r x < 0), 0 < KAC.qr n
      (KAK.q1.value (qN hΩK α KAI.q3 (v + u.val)) ⟨x, hΩK hx⟩)
      (q4 KAI.q3 r x)) :
    Function.Injective (fderiv ℝ (q3J
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα KAI.q3 v hv) u) := by
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  let F := q3J hΩ hclosure hΩper hKper hα KAI.q3 v hv
  let A : q0 n 4 → Matrix (Fin n) (Fin n) Q :=
    KAK.qc (KAK.q1.value (qN hΩK α KAI.q3 (v + u.val)))
  have hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef := by
    intro x hx
    dsimp [A]
    rw [KAK.q1b _ (hΩK hx)]
    exact hpos x hx
  have hrL : ∀ x, r x < 0 → 0 < qM A r x := by
    intro x hx
    change 0 < KAC.qr n (A x) (q4 KAI.q3 r x)
    dsimp [A]
    rw [KAK.q1b _ (hΩK hx)]
    exact hbarrier x hx
  change Function.Injective (fderiv ℝ F u)
  refine qq5308 e lat hC hr hrper hbounded hclosure
    A hA hrL (hΩK := hΩK) (α := α) (fderiv ℝ F u) ?_
  intro w hw x
  dsimp [A]
  rw [KAK.q1b _ x.property]
  have heq := qKd
    hΩ hclosure hΩper hKper hα KAI.q3 v hv u w x
  have heq0 : KAK.q1.value (fderiv ℝ F u w).val x = 0 := by
    rw [hw]
    rfl
  exact heq.symm.trans heq0
end KAF
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAI KAK KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5310
    (hn : 1 ≤ n)
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩper : q6 e lat (fun x ↦ r x < 0))
    (hKper : q6 e lat (fun x ↦ r x ≤ 0))
    (hα : 0 ≤ α) (v : KAK.q2 (F := ℝ) hΩK α)
    (hv : q6 e lat (KAK.qc (KAK.q2.value v)))
    (u : KAK.q2.qn (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (KAC.q8
      (KAK.q1.value (qN hΩK α KAI.q3 (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef) :
    Function.Injective (fderiv ℝ (q3J
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα KAI.q3 v hv) u) := by
  apply qq5309
    e lat hC hr hrper hbounded hclosure hΩper hKper hα v hv u hpos
  intro x hx
  apply KAC.qpe _ _ (hpos x hx) (hrpos x hx).posSemidef
  intro he
  have hd := (hrpos x hx).diag_pos (i := (⟨0, hn⟩, 0))
  rw [he, KAC.qdV] at hd
  exact (lt_irrefl 0) (by simp at hd)
end KAF
end
end
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAI KAK KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6740 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6741 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6742 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : Module ℝ (KAK.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6743 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩD α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6744 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩD α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem qq5311
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (q0 n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : q6 e lat (fun x ↦ x ∈ Ω))
    (hDp : q6 e lat (fun x ↦ x ∈ D))
    (hα : 0 ≤ α) (v : KAK.q2 (F := ℝ) hΩD α)
    (hv : q6 e lat (KAK.qc (KAK.q2.value v)))
    (u : KAK.q2.qn (hΩK := hΩD) (α := α) e lat)
    (hsolve : qgI e lat hΩD α
      (fun x ↦ KAK.q1.value (qN hΩD α KAI.q3 (v + u.val)) x)) :
    Function.Surjective (fderiv ℝ
      (q3J hΩ hclosure hΩp hDp hα KAI.q3 v hv) u) := by
  intro f
  obtain ⟨w, hw, hwe⟩ := hsolve f
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply KAK.q1.q2D
  ext x
  rw [qKd]
  exact hwe x
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
end KAF
end
end
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAI KAK KAC
open Filter
open scoped Topology ENNReal
def LinearControl {m : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) : Prop :=
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let T := fun f : E → ℝ => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  let M := fun (f : E → ℝ) x => KAC.q8
    (KAF.q4 KAI.q3 f x)
  let d := fun (f : E → ℝ) x => KAC.qa m
    (KAF.q4 KAI.q3 f x)
  ∀ α : ℝ, 0 < α → α < 1 → ∀ ψ : E → ℝ, ContDiff ℝ 3 ψ → T ψ →
    (∀ x, r x ≤ 0 → (M ψ x).PosDef) → (linearConstant m L b r ψ α).exists.choose < ⊤
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 2400000 in
theorem qq5315
    (hn : 1 ≤ n) (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : q0 n 4 → ℝ} [hlin : Fact (LinearControl e lat r)] (hr : ContDiff ℝ ∞ r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : q0 n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : q6 e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : KAK.q2L (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : KAK.q2 (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ KAK.q2.q2a e lat ∧
        ∀ x : {x | r x ≤ 0}, KAC.qr n (q4 KAI.q3 ψ x)
          (KAK.q1.value (qN hΩD α KAI.q3 v) x) =
            KAK.q1.value f.val x := by
  have hsol := hlin.out
  obtain ⟨C,_,hC,solve⟩ := ((linearConstant n e lat r ψ α).exists.choose_spec ⊤).mp
    (hsol α hα hα1 ψ hψ hψp hψpos)
  dsimp only at solve
  simp only [(quaternionSymbol n).exists.choose_spec.1, (pfaffianVariation n).exists.choose_spec.1] at solve
  refine ⟨C, hC, ?_⟩
  intro f
  obtain ⟨v,w,u,d,hbound,hper,ht,hhol,hder,he⟩ :=
    solve f.val.val.1 f.val.val.2 f.property f.val.property
  let V₀ : q2 (F := ℝ) hΩD α :=
    ⟨(v,w,⟨(u,d),hhol⟩),
      (show _ ∧ _ from ⟨fun x hx => (hder ⟨x, hΩD hx⟩ hx).1,
        fun x hx => (hder ⟨x, hΩD hx⟩ hx).2⟩)⟩
  exact ⟨V₀, hbound, (show _ ∧ _ from ⟨ht,hper⟩), he⟩
omit [FiniteDimensional ℝ P] in
theorem qok
    (hn : 1 ≤ n) (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : q0 n 4 → ℝ} [hlin : Fact (LinearControl e lat r)] (hr : ContDiff ℝ ∞ r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : q0 n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : q6 e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef)
    (v : KAK.q2 (F := ℝ) hΩD α)
    (hv : q6 e lat (KAK.qc (KAK.q2.value v)))
    (u : KAK.q2.qn (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      KAK.q1.value (qN hΩD α KAI.q3 (v + u.val)) x =
        q4 KAI.q3 ψ x) :
    ∃ L : KAK.q2.qn (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
        KAK.q2L (K := {x | r x ≤ 0}) (α := α) e lat,
      fderiv ℝ (q3J
        (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAI.q3 v hv) u =
          L.toContinuousLinearMap := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr.continuous continuous_const⟩
  let X := KAK.q2.qn (hΩK := hΩD) (α := α) e lat
  let Y := KAK.q2L (K := {x | r x ≤ 0}) (α := α) e lat
  let T : X →L[ℝ] Y := fderiv ℝ (q3J
    (isOpen_lt hr.continuous continuous_const) hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAI.q3 v hv) u
  have hbij : Function.Bijective T := by
    refine ⟨?_, ?_⟩
    apply qq5310 hn e lat hK
      (hr.of_le (by simp)) hrp hbounded hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le v hv u
    · intro x hx
      rw [hH]
      exact hψpos x hx.le
    · intro x hx
      exact hrpos x hx.le
    apply qq5311
      e lat (isOpen_lt hr.continuous continuous_const) hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le v hv u
    exact (qq5300 e lat _
      (qq5315 (hΩD := hΩD)
        hn e lat hK hr hrp hbounded hreg hrpos hα hα1 ψ hψ hψp hψpos)).congr hH
  let L : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective
    (E := X) (F := Y) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) T
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rfl
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qvr [CompleteSpace E] [Nontrivial E]
    (g : E → E) {K : NNReal} (hg : LipschitzWith K g) (hK : K < 1) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + g x := by
  have happ : ApproximatesLinearOn (fun x : E ↦ x + g x)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ K := by
    intro x hx y hy
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply, id_eq,
      show x + g x - (y + g y) - (x-y) = g x - g y by abel] using hg.norm_sub_le x y
  have hsmall : Subsingleton E ∨ K <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    simpa using hK
  exact ⟨happ.toHomeomorph (fun x : E ↦ x + g x) hsmall, fun _ ↦ rfl⟩
def q5o (η : E → ℝ) (v : E) (t : ℝ) (x : E) : E := x + (t * η x) • v
theorem qKj {η : E → ℝ} (v : E) (t : ℝ) {x : E} (hx : η x = 0) :
    q5o η v t x = x := by simp [q5o, hx]
theorem qq5329 (η : E → ℝ) (v : E) (t : ℝ)
    (ℓ : E →L[ℝ] ℝ) (hv : ℓ v = 0) (x : E) :
    ℓ (q5o η v t x) = ℓ x := by simp [q5o, hv]
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem qom {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) : MapsTo F S S := by
  intro x hx
  by_contra hn
  have he : F (F x) = F x := hoff (F x) hn
  have hxF : F x = x := hi he
  exact hn (hxF.symm ▸ hx)
theorem qq5331 {η : E → ℝ} (v : E) (t : ℝ) {S : Set E}
    (hs : Function.support η ⊆ S) (hi : Function.Injective (q5o η v t)) :
    MapsTo (q5o η v t) S S := by
  apply qom hi
  intro x hx
  apply qKj
  by_contra hn
  exact hx (hs hn)
def q97 (G P : E → E) (ρ η : E → ℝ) (v : E)
    (t : ℝ) (x : E) : E :=
  ρ x • (G (q5o η v t (P x)) - G (P x))
theorem qvs (G P : E → E) (ρ η : E → ℝ) (v : E)
    (t : ℝ) {x : E} (hx : ρ x = 0) : q97 G P ρ η v t x = 0 := by
  simp [q97, hx]
theorem qKk
    (G P : E → E) (ρ η r : E → ℝ) (v : E) (t : ℝ)
    {U W : Set E} (hρ : Function.support ρ ⊆ U) (hη : Function.support η ⊆ W)
    (hP : MapsTo P U W) (hGP : ∀ x ∈ U, G (P x) = x)
    (hplateau : ∀ x ∈ U, η (P x) ≠ 0 → ρ x = 1)
    (hi : Function.Injective (q5o η v t))
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) (hlevel : ∀ z ∈ W, r (G z) = c + ℓ z)
    (hv : ℓ v = 0) (x : E) :
    r (x + q97 G P ρ η v t x) = r x := by
  by_cases hρx : ρ x = 0
  · simp [qvs G P ρ η v t hρx]
  by_cases hηx : η (P x) = 0
  · simp [q97, qKj v t hηx]
  have hx : x ∈ U := hρ hρx
  have hz : P x ∈ W := hP hx
  have hs : q5o η v t (P x) ∈ W := qq5331 v t hη hi hz
  rw [q97, hplateau x hx hηx, one_smul, hGP x hx, add_sub_cancel]
  rw [hlevel _ hs, qq5329 η v t ℓ hv]
  rw [← hlevel _ hz, hGP x hx]
end KAF
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAM
variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]
def q5F (L : T →+ E) (f : E → F) (x : E) : F :=
  ∑' z, f (x + L z)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem qKm (L : T →+ E) (f : E → F) (k : T) (x : E) :
    q5F L f (x + L k) = q5F L f x := by
  classical
  simpa only [q5F, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ f (x + L z))
omit [NormedSpace ℝ E] in
theorem qk7 (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : T, z ≠ 0 → d ≤ ‖L z‖ := by
  classical
  have hfinite (s : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, z ≠ 0 → d ≤ ‖L z‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hs⟩ := ih
      by_cases haz : a = 0
      · refine ⟨d, hd, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hn haz).elim
        · exact hs z hz hn
      · have hna : 0 < ‖L a‖ := norm_pos_iff.mpr (by
          intro h
          exact haz (hLi (h.trans (map_zero L).symm)))
        refine ⟨min d ‖L a‖, lt_min hd hna, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs z hz hn)
  obtain ⟨d, hd, hs⟩ := hfinite (hL 1).toFinset
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro z hz
  by_cases hn : ‖L z‖ ≤ 1
  · exact (min_le_left _ _).trans (hs z ((hL 1).mem_toFinset.mpr hn) hz)
  · exact (min_le_right _ _).trans (le_of_not_ge hn)
end KAM
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
open KAM
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qon (L : T →+ E)
    {d R : ℝ} (hgap : ∀ z : T, z ≠ 0 → d ≤ ‖L z‖) (hR : 2 * R < d) (a : E) :
    ∀ x z w, x + L z ∈ closedBall a R → x + L w ∈ closedBall a R → z = w := by
  intro x z w hz hw
  by_contra hne
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hne
  have hl := hgap (z - w) hzw
  have ht := dist_triangle (x + L z) a (x + L w)
  have he : dist (x + L z) (x + L w) = ‖L (z-w)‖ := by
    simp only [dist_eq_norm, map_sub]
    congr 1
    abel
  rw [he, dist_comm a] at ht
  have hz' : dist (x + L z) a ≤ R := hz
  have hw' : dist (x + L w) a ≤ R := hw
  linarith
theorem qKn {G : E → E} (hG : Continuous G)
    {a : E} (hG0 : G 0 = a) {R : ℝ} (hR : 0 < R) :
    ∃ ρ η : E → ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧
      (∀ x, R ≤ dist x a → ρ x = 0) ∧
      Function.support η ⊆ ball 0 1 ∧
      (∀ z, η z ≠ 0 → ρ (G z) = 1) ∧
      (ρ =ᶠ[𝓝 a] fun _ ↦ 1) ∧ (η =ᶠ[𝓝 (0 : E)] fun _ ↦ 1) := by
  let ρ : ContDiffBump a := ⟨R/2, R, by positivity, by linarith⟩
  have hpre : G ⁻¹' ball a (R/2) ∈ 𝓝 (0 : E) :=
    hG.continuousAt.preimage_mem_nhds (by rw [hG0]; exact ball_mem_nhds a (by positivity))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hpre
  let s : ℝ := min (ε/2) (1/2)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
  have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let η : ContDiffBump (0 : E) := ⟨s/2, s, by positivity, by linarith⟩
  refine ⟨ρ, η, ρ.contDiff, η.contDiff, η.hasCompactSupport, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ρ.zero_of_le_dist hx
  · intro z hz
    have hdist : dist z 0 < s := by
      by_contra hn
      exact hz (η.zero_of_le_dist (le_of_not_gt hn))
    exact hdist.trans hs1
  · intro z hz
    have hdist : dist z 0 < s := by
      by_contra hn
      exact hz (η.zero_of_le_dist (le_of_not_gt hn))
    have him : G z ∈ ball a (R/2) := hb (hdist.trans hsε)
    exact ρ.one_of_mem_closedBall (ball_subset_closedBall him)
  · filter_upwards [ball_mem_nhds a (show 0 < R/2 by positivity)] with x hx
    exact ρ.one_of_mem_closedBall (ball_subset_closedBall hx)
  · filter_upwards [ball_mem_nhds (0 : E) (show 0 < s/2 by positivity)] with x hx
    exact η.one_of_mem_closedBall (ball_subset_closedBall hx)
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
open KAM
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
def q4g (L : T →+ E) (h : E → E) (x : E) : E :=
  x + KAM.q5F L h x
omit [NormedSpace ℝ E] in
theorem qop (L : T →+ E) (h : E → E) (z : T) (x : E) :
    q4g L h (x + L z) = q4g L h x + L z := by
  simp only [q4g, KAM.qKm]
  abel
omit [NormedSpace ℝ E] in
theorem qdL (L : T →+ E) (h : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (x : E) (z : T) (hz : x + L z ∈ K) :
    q4g L h x = x + h (x + L z) := by
  classical
  unfold q4g KAM.q5F
  congr 1
  apply tsum_eq_single z
  intro w hw
  apply hs
  intro hh
  exact hw (hdis x w z hh hz)
omit [NormedSpace ℝ E] in
theorem qk8 (L : T →+ E) (h : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (x : E) (hx : ∀ z, x + L z ∉ K) :
    q4g L h x = x := by
  have he : (fun z ↦ h (x + L z)) = 0 := funext (fun z ↦ hs _ (hx z))
  rw [q4g, KAM.q5F, he]
  change x + (∑' _ : T, (0 : E)) = x
  rw [tsum_zero, add_zero]
omit [NormedSpace ℝ E] in
theorem qoq (L : T →+ E) (h g : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (gs : ∀ x ∉ K, g x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hinv : Function.LeftInverse (fun x ↦ x + g x) (fun x ↦ x + h x)) :
    Function.LeftInverse (q4g L g) (q4g L h) := by
  classical
  intro x
  by_cases hx : ∃ z, x + L z ∈ K
  · obtain ⟨z, hz⟩ := hx
    have hm : MapsTo (fun x ↦ x + h x) K K :=
      qom hinv.injective (fun x hx ↦ by simp [hs x hx])
    have he : q4g L h x + L z = (x + L z) + h (x + L z) := by
      rw [qdL L h hs hdis x z hz]
      abel
    rw [qdL L g gs hdis _ z (he.symm ▸ hm hz), he,
      qdL L h hs hdis x z hz]
    have hh := hinv (x + L z)
    dsimp at hh
    have : h (x + L z) + g (x + L z + h (x + L z)) = 0 := by
      apply add_left_cancel (a := x + L z)
      simpa only [add_assoc, add_zero] using hh
    simpa only [add_assoc, add_zero] using congrArg (fun y ↦ x + y) this
  · have ho : ∀ z, x + L z ∉ K := by simpa only [not_exists] using hx
    rw [qk8 L h hs x ho, qk8 L g gs x ho]
omit [NormedSpace ℝ E] in
theorem qKo (L : T →+ E) (h g : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (gs : ∀ x ∉ K, g x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hl : Function.LeftInverse (fun x ↦ x + g x) (fun x ↦ x + h x))
    (hr : Function.LeftInverse (fun x ↦ x + h x) (fun x ↦ x + g x)) :
    Function.Bijective (q4g L h) :=
  ⟨(qoq L h g hs gs hdis hl).injective,
    (qoq L g h gs hs hdis hr).surjective⟩
omit [NormedSpace ℝ E] in
theorem qKp (L : T →+ E) (h : E → E) (r : E → ℝ)
    {K : Set E} (hs : ∀ x ∉ K, h x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hr : ∀ x z, r (x + L z) = r x)
    (hl : ∀ x, r (x + h x) = r x) (x : E) :
    r (q4g L h x) = r x := by
  classical
  by_cases hx : ∃ z, x + L z ∈ K
  · obtain ⟨z, hz⟩ := hx
    rw [qdL L h hs hdis x z hz]
    calc
      r (x + h (x + L z)) = r (x + h (x + L z) + L z) := (hr _ z).symm
      _ = r ((x + L z) + h (x + L z)) := by congr 1; abel
      _ = r (x + L z) := hl _
      _ = r x := hr x z
  · rw [qk8 L h hs x (by simpa only [not_exists] using hx)]
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace KAF
open KAK
variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance qq6768 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6769 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6770 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6771 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem qor {f : E → F} {x : E} (v : E)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hp.comp_hasDerivAt 0 hl).deriv
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6772 : NormedAddCommGroup (KAK.q2 (F := F) hΩK α) := inferInstance
local instance qq6773 : NormedSpace ℝ (KAK.q2 (F := F) hΩK α) := inferInstance
def qgL (x : K) : KAK.q2 (F := F) hΩK α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).comp
    (KAK.q2.q4H (F := F) (hΩK := hΩK) (α := α))
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def q1Q (f : E → ℝ) (v : E) (x : E) : ℝ := fderiv ℝ f x v
theorem qgM {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (q1Q f v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (q1Q f v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [he]
  rfl
def qkc (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x - (fderiv ℝ (fderiv ℝ f) x ν ν) • ℓ.smulRight ℓ
theorem qq5349 (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → ℝ) (x v w : E) :
    qkc ℓ ν f x v w =
      fderiv ℝ (fderiv ℝ f) x (v - ℓ v • ν) w +
        ℓ v * fderiv ℝ (fderiv ℝ f) x ν (w - ℓ w • ν) := by
  simp only [qkc, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul]
  ring
end KAF
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAF
open KAK
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance qq6778 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6779 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6780 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6781 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [Nontrivial E] in
theorem qos
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : KAK.q2 (F := F) hΩD α) {x : E} (hx : r x ≤ 0) :
    HasFDerivWithinAt (KAK.qc (KAK.q2.value U))
      (KAK.qc (KAK.q2.qs U) x) {x | r x ≤ 0} x ∧
    HasFDerivWithinAt (KAK.qc (KAK.q2.qs U))
      (KAK.qc (KAK.q2.qt U) x) {x | r x ≤ 0} x := by
  constructor
  · exact hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg
      (KAK.q3T (KAK.q2.value U))
      (KAK.q3T (KAK.q2.qs U))
      (fun y hy => KAK.q2.qd4 U hy) hx
  · exact hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg
      (KAK.q3T (KAK.q2.qs U))
      (KAK.q3T (KAK.q2.qt U))
      (fun y hy => KAK.q2.qd5 U hy) hx
omit [Nontrivial E] in
theorem qKt
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : KAK.q2 (F := F) hΩD α) :
    ContDiffOn ℝ 2 (KAK.qc (KAK.q2.value U)) {x | r x ≤ 0} := by
  have hfirst : ContDiffOn ℝ 1 (KAK.qc (KAK.q2.qs U))
      {x | r x ≤ 0} :=
    qb9 0
      (contDiffOn_zero.mpr (KAK.q3T (KAK.q2.qt U)))
      (fun x hx => (qos hr hreg U hx).2)
  exact qb9 1 hfirst
    (fun x hx => (qos hr hreg U hx).1)
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
open KAK
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
local instance qq6782 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6783 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6784 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6785 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6786 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6787 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩD α) := inferInstance
omit [Nontrivial E] in
theorem qvB
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    (W : KAK.q2 (F := ℝ) hΩD α) {f : V → ℝ}
    (he : ∀ z (hz : z ∈ S), KAK.q2.value W ⟨G z,hGS hz⟩ = f z) :
    ContDiffOn ℝ 2 f S := by
  apply ((qKt hr hreg W).comp hG hGS).congr
  intro z hz
  rw [Function.comp_apply,KAK.q1b _ (hGS hz)]
  exact (he z hz).symm
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
theorem qq5356 (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  have he (t : ℝ) : L t = t * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul t (1 : ℝ)
  have hi : Function.Injective L := by
    intro a b hab
    rw [he a, he b] at hab
    exact mul_right_cancel₀ hL hab
  have hs : Function.Surjective L := by
    intro y
    refine ⟨y / L 1, ?_⟩
    rw [he, div_mul_cancel₀ _ hL]
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩
variable {E Z H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance qq6788 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance qq6789 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance qq6790 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance qq6791 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
theorem qq5357 {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : P × X → Y} {p : P} {x : X} (hQ : DifferentiableAt ℝ Q (p,x)) :
    fderiv ℝ (fun y ↦ Q (p,y)) x =
      (fderiv ℝ Q (p,x)).comp (ContinuousLinearMap.inr ℝ P X) := by
  have hi : HasFDerivAt (fun y : X ↦ (p,y)) (ContinuousLinearMap.inr ℝ P X) x := by
    change HasFDerivAt (fun y : X ↦ (p,y))
      ((0 : X →L[ℝ] P).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  exact (hQ.hasFDerivAt.comp x hi).fderiv
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {E Z H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
theorem qq5358
    (Q : Z × ℝ → ℝ) (b : E → Z) (u : E → ℝ) {S : Set E} {x : E} {q : ℕ∞ω}
    (hQ : ContDiffAt ℝ q Q (b x,u x)) (hq : q ≠ 0)
    (hD : ((fderiv ℝ Q (b x,u x)).comp (ContinuousLinearMap.inr ℝ Z ℝ)).IsInvertible)
    (hb : ContDiffWithinAt ℝ q b S x) (hu : ContinuousWithinAt u S x)
    (he : ∀ᶠ y in 𝓝[S] x, Q (b y,u y) = Q (b x,u x)) :
    ContDiffWithinAt ℝ q u S x := by
  let g : Z → ℝ := hQ.implicitFunction hq hD
  have hg : ContDiffAt ℝ q g (b x) := hQ.contDiffAt_implicitFunction hq hD
  have ht : Tendsto (fun y ↦ (b y,u y)) (𝓝[S] x) (𝓝 (b x,u x)) :=
    hb.continuousWithinAt.prodMk hu
  have hiff := ht.eventually (hQ.eventually_apply_eq_iff_implicitFunction hq hD)
  have heq : u =ᶠ[𝓝[S] x] (fun y ↦ g (b y)) := by
    filter_upwards [he,hiff] with y hy hiy
    exact (hiy.mp hy).symm
  apply (hg.comp_contDiffWithinAt x hb).congr_of_eventuallyEq heq
  exact (hQ.implicitFunction_apply_self hq hD).symm
theorem qq5359
    (F : Z × H → ℝ) (b : E → Z) (R : E → H) (N : H) (u : E → ℝ)
    {S : Set E} {x : E} {k : ℕ} (hk : 1 ≤ k)
    (hF : ContDiffAt ℝ k F (b x,R x + u x • N))
    (hb : ContDiffWithinAt ℝ k b S x) (hR : ContDiffWithinAt ℝ k R S x)
    (hu : ContinuousWithinAt u S x)
    (he : ∀ᶠ y in 𝓝[S] x, F (b y,R y + u y • N) = F (b x,R x + u x • N))
    (hell : fderiv ℝ F (b x,R x + u x • N) (0,N) ≠ 0) :
    ContDiffWithinAt ℝ k u S x := by
  let Q : (Z × H) × ℝ → ℝ := fun p ↦ F (p.1.1,p.1.2 + p.2 • N)
  have hQ : ContDiffAt ℝ k Q ((b x,R x),u x) := hF.comp ((b x,R x),u x)
    ((contDiffAt_fst.fst).prodMk
      (contDiffAt_fst.snd.add (contDiffAt_snd.smul contDiffAt_const)))
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hs : HasDerivAt (fun t : ℝ ↦ F (b x,R x + t • N))
      (fderiv ℝ F (b x,R x + u x • N) (0,N)) (u x) := by
    apply (hF.differentiableAt hk').hasFDerivAt.comp_hasDerivAt
    simpa only [one_smul,zero_add,Pi.add_apply,id_eq] using
      (hasDerivAt_const (u x) (b x)).prodMk
        ((hasDerivAt_const (u x) (R x)).add ((hasDerivAt_id (u x)).smul_const N))
  have hD : ((fderiv ℝ Q ((b x,R x),u x)).comp
      (ContinuousLinearMap.inr ℝ (Z × H) ℝ)).IsInvertible := by
    rw [← qq5357 (hQ.differentiableAt hk')]
    apply qq5356
    change fderiv ℝ (fun t : ℝ ↦ F (b x,R x + t • N)) (u x) 1 ≠ 0
    rw [hs.hasFDerivAt.fderiv]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hell
  exact qq5358 Q (fun y ↦ (b y,R y)) u
    hQ hk' hD (hb.prodMk hR) hu he
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance qq6792 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance qq6793 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance qq6794 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance qq6795 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem qvE {S : Set E} (hS : UniqueDiffOn ℝ S)
    {f : E → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1) f S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    ContDiffOn ℝ k (fderiv ℝ f) S := by
  apply (hf.fderivWithin hS (by simp)).congr
  intro x hx
  exact (fderivWithin_eq_fderiv (hS x hx) (hd x hx)).symm
theorem qq5360
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} {k : ℕ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ (k+1) (q1Q f v) S) :
    ContDiffOn ℝ k (qkc ℓ ν f) S := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hv : ℓ (v - ℓ v • ν) = 0 := by simp [hν]
  have hw : ℓ (w - ℓ w • ν) = 0 := by simp [hν]
  have hd (a : E) (x : E) (hx : x ∈ S) :
      DifferentiableAt ℝ (q1Q f a) x :=
    ((hf x hx).fderiv_right (m := 1) (by norm_num) |>.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have ha : ContDiffOn ℝ k (fun y ↦ fderiv ℝ (q1Q f (v - ℓ v • ν)) y w) S :=
    (qvE hS (ht _ hv) (hd _)).clm_apply contDiffOn_const
  have hb : ContDiffOn ℝ k (fun y ↦ fderiv ℝ (q1Q f (w - ℓ w • ν)) y ν) S :=
    (qvE hS (ht _ hw) (hd _)).clm_apply contDiffOn_const
  apply (ha.add (contDiffOn_const.mul hb)).congr
  intro y hy
  rw [qq5349, qgM (hf y hy),
    qgM (hf y hy),
    ((hf y hy).isSymmSndFDerivAt (by norm_num)).eq (v - ℓ v • ν) w]
theorem qkd
    (F : (E × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) → ℝ)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k+1) f S) (hf2 : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ (k+1) (q1Q f v) S)
    (hF : ∀ x ∈ S, ContDiffAt ℝ k F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x))
    (he : ∀ x ∈ S, F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x)
      (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ (k+2) f S := by
  let R := qkc ℓ ν f
  let u : E → ℝ := fun y ↦ fderiv ℝ (fderiv ℝ f) y ν ν
  have hsplit (y : E) : R y + u y • ℓ.smulRight ℓ = fderiv ℝ (fderiv ℝ f) y := by
    dsimp [R,u,qkc]
    exact sub_add_cancel _ _
  have hR : ContDiffOn ℝ k R S := qq5360 ℓ ν hν hS hf2 ht
  have hD : ContDiffOn ℝ k (fderiv ℝ f) S := qvE hS hf
    (fun x hx ↦ (hf2 x hx).differentiableAt (by norm_num))
  have hu : ContDiffOn ℝ k u S := by
    intro x hx
    apply qq5359 F (fun y ↦ (y,fderiv ℝ f y)) R (ℓ.smulRight ℓ) u hk
    · simpa only [hsplit] using hF x hx
    · exact contDiffWithinAt_id.prodMk (hD x hx)
    · exact hR x hx
    · exact ((((hf2 x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).clm_apply
          continuousAt_const |>.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [hsplit,he y hy,he x hx]
    · simpa only [hsplit] using hell x hx
  have hH : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ f)) S :=
    (hR.add (hu.smul contDiffOn_const)).congr (fun y _ ↦ (hsplit y).symm)
  have hD' : ContDiffOn ℝ (k+1) (fderiv ℝ f) S :=
    qb9 k hH (fun x hx ↦
      ((hf2 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num) |>.hasFDerivAt.hasFDerivWithinAt)
  exact qb9 (k+1) hD' (fun x hx ↦
    (hf2 x hx).differentiableAt (by norm_num) |>.hasFDerivAt.hasFDerivWithinAt)
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance qq6796 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance qq6797 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance qq6798 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance qq6799 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance qq6800 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance qq6801 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
abbrev q2H (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ)
def q24 (f : E → ℝ) (x : E) : q2H E :=
  ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x)
theorem qKu {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (q1Q f v) x = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  rw [qgM hf, (hf.isSymmSndFDerivAt (by norm_num)).eq]
theorem qq5361 {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (v : E) :
    fderiv ℝ (fderiv ℝ (q1Q f v)) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v := by
  have he : fderiv ℝ (q1Q f v) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ f) y v := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact qKu (hy.of_le (by norm_num)) v
  rw [he.fderiv_eq]
  have hH := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder := ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp x hH.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y v) x = _ at hder
  rw [hder]
  ext w z
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L z)
    (((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num)).eq w v)
theorem qvF {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ (k+2) f) :
    ContDiff ℝ k (q24 f) := by
  exact (contDiff_id.prodMk (hf.fderiv_right (m := k) (by exact_mod_cast (by omega : k+1 ≤ k+2)))).prodMk
    ((hf.fderiv_right (m := k+1) (by norm_cast)).fderiv_right (m := k) (by norm_cast))
theorem qq5362 {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (v : E) :
    fderiv ℝ (q24 f) x v =
      ((v,fderiv ℝ (q1Q f v) x),
        fderiv ℝ (fderiv ℝ (q1Q f v)) x) := by
  have hD := (hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hH := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := (((hasFDerivAt_id x).prodMk hD.hasFDerivAt).prodMk hH.hasFDerivAt).fderiv
  simp only [id_eq] at he
  change fderiv ℝ (fun y ↦ ((y,fderiv ℝ f y),fderiv ℝ (fderiv ℝ f) y)) x v = _
  rw [he, qKu (hf.of_le (by norm_num)), qq5361 hf]
  rfl
def qa4 (F : q2H E → ℝ) (f : E → ℝ) (v : E)
    (p : q2H E) : ℝ :=
  fderiv ℝ F (q24 f p.1.1) ((v,p.1.2),p.2)
theorem qKv {F : q2H E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f) (v : E) :
    ContDiff ℝ 1 (qa4 F f v) := by
  have hJ : ContDiff ℝ 1 (q24 f) := qvF hf
  exact ((hF.fderiv_right (m := 1) (by norm_num)).comp
    (hJ.comp contDiff_fst.fst)).clm_apply
      ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)
theorem qKw {F : q2H E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f)
    {S : Set E} (hS : UniqueDiffOn ℝ S)
    (he : ∀ x ∈ S, F (q24 f x) = 0)
    (v : E) {x : E} (hx : x ∈ S) :
    qa4 F f v (q24 (q1Q f v) x) = 0 := by
  have hJ : DifferentiableAt ℝ (q24 f) x :=
    (qvF (k := 1) hf).differentiable (by norm_num) x
  have hd := (hF.differentiable (by norm_num) (q24 f x)).hasFDerivAt.comp x hJ.hasFDerivAt
  have hz : HasFDerivWithinAt (fun y ↦ F (q24 f y)) 0 S x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).hasFDerivWithinAt.congr' he hx
  have hdw : HasFDerivWithinAt (fun y ↦ F (q24 f y))
      ((fderiv ℝ F (q24 f x)).comp (fderiv ℝ (q24 f) x)) S x :=
    hd.hasFDerivWithinAt
  have heD := (hdw.fderivWithin (hS x hx)).symm.trans (hz.fderivWithin (hS x hx))
  have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) heD
  change fderiv ℝ F (q24 f x) (fderiv ℝ (q24 f) x v) = 0 at heval
  rw [qq5362 hf.contDiffAt] at heval
  exact heval
theorem qKx {F : q2H E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f)
    (v : E) (p : q2H E) (N : E →L[ℝ] E →L[ℝ] ℝ) :
    fderiv ℝ (qa4 F f v) p (0,N) =
      fderiv ℝ F (q24 f p.1.1) (0,N) := by
  have hd := (qKv hF hf v).differentiable (by norm_num) p
  rw [← qor (0,N) hd]
  have he : (fun t : ℝ ↦ qa4 F f v (p + t • (0,N))) =
      fun t ↦ qa4 F f v p +
        t * fderiv ℝ F (q24 f p.1.1) (0,N) := by
    funext t
    have hpath : p + t • (0,N) = ((p.1.1,p.1.2),p.2 + t • N) := by
      change (p.1 + t • 0,p.2 + t • N) = _
      simp
    rw [hpath]
    dsimp only [qa4]
    have hp : ((v,p.1.2),p.2 + t • N) = ((v,p.1.2),p.2) + t • (0,N) := by simp
    rw [hp, map_add, map_smul, smul_eq_mul]
  rw [he]
  simpa only [one_mul,id_eq] using (((hasDerivAt_id (0 : ℝ)).mul_const
    (fderiv ℝ F (q24 f p.1.1) (0,N))).const_add
      (qa4 F f v p)).deriv
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
theorem qot {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f g : E → F} (he : EqOn g f S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) (hg : ∀ x ∈ S, DifferentiableAt ℝ g x) :
    EqOn (fderiv ℝ g) (fderiv ℝ f) S := by
  intro x hx
  rw [← fderivWithin_eq_fderiv (hS x hx) (hg x hx),
    fderivWithin_congr' he hx, fderivWithin_eq_fderiv (hS x hx) (hf x hx)]
variable {m : ℕ}
local instance qq6806 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq6807 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq6808 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq6809 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
end KAF
end
end
section
noncomputable section
open scoped ContDiff
namespace KAE
open KAK
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : ℝ}
local instance qq6810 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6811 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6812 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance qq6813 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance qq6814 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6815 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6816 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance qq6817 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
def q7Z (hα : 0 ≤ α)
    (J : KAK.q1 X (E →L[ℝ] E) α) (T : KAK.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (p : KAK.q1 X (E →L[ℝ] ℝ) α) (B : KAK.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α) : KAK.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α :=
  KAK.q1.bilinear hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
    (KAK.q1.map (ContinuousLinearMap.compL ℝ E E ℝ).flip J)
    (KAK.q1.bilinear hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) B J) +
  KAK.q1.bilinear hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ))
    (KAK.q1.map (ContinuousLinearMap.compL ℝ E E ℝ) p) T
@[simp] theorem qke (hα : 0 ≤ α)
    (J : KAK.q1 X (E →L[ℝ] E) α) (T : KAK.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (p : KAK.q1 X (E →L[ℝ] ℝ) α) (B : KAK.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α) (x : X) (v w : E) :
    KAK.q1.value (q7Z hα J T p B) x v w =
      KAK.q1.value B x (KAK.q1.value J x v) (KAK.q1.value J x w) +
        KAK.q1.value p x (KAK.q1.value T x v w) := rfl
theorem qvG (hα : 0 ≤ α)
    (p : KAK.q1 X (E →L[ℝ] ℝ) α) (B : KAK.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    q7Z hα (KAK.q1.constant (ContinuousLinearMap.id ℝ E))
      (KAK.q1.constant 0) p B = B := by
  apply KAK.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  ext v w
  simp only [qke,KAK.q1.qj8,
    ContinuousLinearMap.id_apply,zero_apply,map_zero,add_zero]
theorem qvH
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {J : Y → KAK.q1 X (E →L[ℝ] E) α} {T : Y → KAK.q1 X (E →L[ℝ] E →L[ℝ] E) α}
    {p : Y → KAK.q1 X (E →L[ℝ] ℝ) α} {B : Y → KAK.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α}
    (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => q7Z hα (J y) (T y) (p y) (B y)) S := by
  have hright := (KAK.q1.qmK (X := X) hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) q).comp_contDiffOn (hB.prodMk hJ)
  have hleft := (KAK.q1.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ).flip).contDiff.comp_contDiffOn hJ
  have hprincipal := (KAK.q1.qmK (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) q).comp_contDiffOn (hleft.prodMk hright)
  have hpost := (KAK.q1.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ)).contDiff.comp_contDiffOn hp
  have hcurvature := (KAK.q1.qmK (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)) q).comp_contDiffOn (hpost.prodMk hT)
  exact hprincipal.add hcurvature
end KAE
end
end
section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAK KAF KAI KAC
theorem qkf
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => f y+g y)) x =
      fderiv ℝ (fderiv ℝ f) x+fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y+g y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y+fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hfy hgy
    simpa only [Pi.add_apply] using! fderiv_add
      (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  exact he.fderiv_eq.trans
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.add
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local instance qq6818 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6819 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6820 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6821 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6822 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6823 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6824 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6825 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
def q80 (hα : 0 ≤ α)
    (B₀ : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (J : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α) (T : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (p : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] ℝ) α) (B : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) :
    KAK.q1 X ℝ α :=
  KAK.q3z hα n (KAK.q1.map (KAF.q1P KAI.q3)
    (B₀+q7Z hα J T p B))
theorem qKy
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {B₀ : Y → KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α}
    {J : Y → KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α} {T : Y → KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α}
    {p : Y → KAK.q1 X ((KAF.q0 n 4) →L[ℝ] ℝ) α} {B : Y → KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α}
    (hB₀ : ContDiffOn ℝ q B₀ S) (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => q80 hα (B₀ y) (J y) (T y) (p y) (B y)) S := by
  let L : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α →L[ℝ]
      KAK.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    KAK.q1.mapCLM (KAF.q1P KAI.q3)
  have hH := hB₀.add (qvH hα hJ hT hp hB)
  have hQ := L.contDiff.comp_contDiffOn hH
  exact (KAK.qja (X := X) hα n q).comp_contDiffOn hQ
end KAE
end
end
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI KAC
variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local instance qq6826 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6827 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6828 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6829 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6830 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6831 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6832 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6833 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
def qq5365
    (B₀ : (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) (J : (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) (T : (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4))
    (p : (KAF.q0 n 4) →L[ℝ] ℝ) (B : (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) : ℝ :=
  KAC.qa n (KAI.qW KAI.q3 (fun i j =>
    B₀ (KAF.qd i) (KAF.qd j) +
      (B (J (KAF.qd i)) (J (KAF.qd j)) +
        p (T (KAF.qd i) (KAF.qd j)))))
set_option maxHeartbeats 2400000 in
theorem qKz (hα : 0 ≤ α)
    (B₀ : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (J : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α) (T : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (p : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] ℝ) α) (B : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) (x : X) :
    KAK.q1.value (q80 hα B₀ J T p B) x =
      qq5365 (KAK.q1.value B₀ x) (KAK.q1.value J x) (KAK.q1.value T x)
        (KAK.q1.value p x) (KAK.q1.value B x) := by
  rw [q80,KAK.qaS]
  rfl
theorem qKA
    {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {r : (KAF.q0 n 4) → ℝ} (hr : KAF.q6 e b r)
    (hα : 0 ≤ α)
    (B₀ : KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (J : KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (T : KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (p : KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (B : KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (hB₀ : KAF.q6 e b (KAK.qc (KAK.q1.value B₀)))
    (hJ : KAF.q6 e b (KAK.qc (KAK.q1.value J)))
    (hT : KAF.q6 e b (KAK.qc (KAK.q1.value T)))
    (hp : KAF.q6 e b (KAK.qc (KAK.q1.value p)))
    (hB : KAF.q6 e b (KAK.qc (KAK.q1.value B))) :
    KAF.q6 e b (KAK.qc
      (KAK.q1.value (q80 hα B₀ J T p B))) := by
  apply qmQ e b hr
  intro x y l hy
  rw [qKz,qKz,
    q7m e b B₀ hB₀ x y l hy,
    q7m e b J hJ x y l hy,
    q7m e b T hT x y l hy,
    q7m e b p hp x y l hy,
    q7m e b B hB x y l hy]
end KAE
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAC
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance qq6834 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance qq6835 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance qq6836 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance qq6837 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
def q2T (Bg : ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) (J : (q0 n 4) →L[ℝ] E) (T : ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] E))
    (p : E →L[ℝ] ℝ) (B : (E →L[ℝ] E →L[ℝ] ℝ)) : Matrix (Fin n) (Fin n) Q :=
  KAI.qW KAI.q3 (fun i j ↦
    Bg (qd i) (qd j) +
      (B (J (qd i)) (J (qd j)) +
        p (T (qd i) (qd j))))
def qcc (Bg : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) (J : E → (q0 n 4) →L[ℝ] E)
    (T : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] E)) (load : E → ℝ) (p : q2H E) : ℝ :=
  KAC.qa n (q2T (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2) - load p.1.1
theorem qKB {k : ℕ∞ω}
    {Bg : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)} {J : E → (q0 n 4) →L[ℝ] E} {T : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] E)} {load : E → ℝ}
    (hBg : ContDiff ℝ k Bg) (hJ : ContDiff ℝ k J) (hT : ContDiff ℝ k T)
    (hl : ContDiff ℝ k load) : ContDiff ℝ k (qcc Bg J T load) := by
  let M : q2H E → Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun p i j ↦
    Bg p.1.1 (qd i) (qd j) +
      (p.2 (J p.1.1 (qd i)) (J p.1.1 (qd j)) +
        p.1.2 (T p.1.1 (qd i) (qd j)))
  have hM : ContDiff ℝ k M := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hx : ContDiff ℝ k (fun p : q2H E ↦ p.1.1) := contDiff_fst.fst
    have hBg' := hBg.comp hx
    have hJ' := hJ.comp hx
    have hT' := hT.comp hx
    exact ((hBg'.clm_apply contDiff_const).clm_apply contDiff_const).add
      (((contDiff_snd.clm_apply (hJ'.clm_apply contDiff_const)).clm_apply
        (hJ'.clm_apply contDiff_const)).add
          (contDiff_fst.snd.clm_apply ((hT'.clm_apply contDiff_const).clm_apply contDiff_const)))
  exact ((KAC.qhg n k).comp ((qd3 KAI.q3).contDiff.comp hM)).sub
    (hl.comp contDiff_fst.fst)
theorem qq5366 (Bg : ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) (J : (q0 n 4) →L[ℝ] E) (T : ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] E))
    (p : E →L[ℝ] ℝ) (B : (E →L[ℝ] E →L[ℝ] ℝ)) (ℓ : E →L[ℝ] ℝ) (t : ℝ) :
    q2T Bg J T p (B + t • ℓ.smulRight ℓ) =
      q2T Bg J T p B + t • KAI.qW KAI.q3
        (fun i j ↦ ℓ (J (qd i)) * ℓ (J (qd j))) := by
  let A : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun i j ↦
    Bg (qd i) (qd j) +
      (B (J (qd i)) (J (qd j)) +
        p (T (qd i) (qd j)))
  let D : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun i j ↦
    ℓ (J (qd i)) * ℓ (J (qd j))
  have he : (fun i j ↦ Bg (qd i) (qd j) +
      ((B + t • ℓ.smulRight ℓ) (J (qd i)) (J (qd j)) +
        p (T (qd i) (qd j))) :
      Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) = A + t • D := by
    ext i j
    change Bg (qd i) (qd j) +
      ((B + t • ℓ.smulRight ℓ) (J (qd i)) (J (qd j)) +
        p (T (qd i) (qd j))) = A i j + t * D i j
    dsimp only [A,D]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    ring
  have hh := congrArg (qd3 KAI.q3) he
  rw [map_add,map_smul] at hh
  exact hh
theorem qq5367
    {Bg : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)} {J : E → (q0 n 4) →L[ℝ] E} {T : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] E)} {load : E → ℝ}
    (p : q2H E) (ℓ : E →L[ℝ] ℝ)
    (hd : DifferentiableAt ℝ (qcc Bg J T load) p) :
    fderiv ℝ (qcc Bg J T load) p (0,ℓ.smulRight ℓ) =
      KAC.qr n (q2T (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2)
        (KAI.qW KAI.q3
          (fun i j ↦ ℓ (J p.1.1 (qd i)) * ℓ (J p.1.1 (qd j)))) := by
  let A := q2T (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2
  let D := KAI.qW KAI.q3
    (fun i j ↦ ℓ (J p.1.1 (qd i)) * ℓ (J p.1.1 (qd j)))
  rw [← qor (0,ℓ.smulRight ℓ) hd]
  have he : (fun t : ℝ ↦ qcc Bg J T load (p + t • (0,ℓ.smulRight ℓ))) =
      fun t ↦ KAC.qa n (A + t • D) - load p.1.1 := by
    funext t
    have hpath : p + t • (0,ℓ.smulRight ℓ) = ((p.1.1,p.1.2),p.2 + t • ℓ.smulRight ℓ) := by
      change (p.1 + t • 0,p.2 + t • ℓ.smulRight ℓ) = _
      simp
    rw [hpath]
    exact congrArg (fun A ↦ KAC.qa n A - load p.1.1)
      (qq5366 _ _ _ _ _ _ _)
  rw [he]
  have hentry (i j : Fin n) : HasDerivAt (fun t : ℝ ↦ (A + t • D) i j) (D i j) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (D i j)).const_add (A i j)
  have hdet := KAC.qbj n (fun t : ℝ ↦ A + t • D) D 0 hentry
  simpa only [zero_smul,add_zero] using (hdet.sub_const (load p.1.1)).deriv
theorem qq5368 (L : (q0 n 4) →L[ℝ] ℝ) (hL : L ≠ 0) :
    (fun i : Fin n × Fin 4 ↦ L (qd i)) ≠ 0 := by
  intro he
  apply hL
  ext x
  have hx : (∑ i, x i • qd i) = x := by
    simpa [qd] using (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ).sum_repr x
  rw [← hx, map_sum]
  simp only [map_smul, zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi := congrFun he i
  simp only [Pi.zero_apply,hi,smul_zero]
theorem qvI
    {Bg : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)} {J : E → (q0 n 4) →L[ℝ] E} {T : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] E)} {load : E → ℝ}
    (p : q2H E) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hJ : Function.Surjective (J p.1.1))
    (hA : (KAC.q8 (q2T (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2)).PosDef)
    (hd : DifferentiableAt ℝ (qcc Bg J T load) p) :
    0 < fderiv ℝ (qcc Bg J T load) p (0,ℓ.smulRight ℓ) := by
  rw [qq5367 p ℓ hd]
  let A := q2T (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2
  obtain ⟨C,hAC,hCA⟩ := KAC.qae A hA
  apply qTl A C hA hAC hCA (KAC.q58 A hA)
  apply qq5368 (ℓ.comp (J p.1.1))
  intro hz
  apply hℓ
  ext y
  obtain ⟨x,rfl⟩ := hJ y
  exact congrArg (fun L : (q0 n 4) →L[ℝ] ℝ ↦ L x) hz
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAC
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance qq6838 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance qq6839 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance qq6840 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance qq6841 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem qKC
    {u₀ : (q0 n 4) → ℝ} {u : E → ℝ} {P : (q0 n 4) → E} {x : (q0 n 4)}
    (h₀ : ContDiffAt ℝ 2 u₀ x) (hu : ContDiffAt ℝ 2 u (P x))
    (hP : ContDiffAt ℝ 2 P x) :
    q2T (fderiv ℝ (fderiv ℝ u₀) x) (fderiv ℝ P x)
      (fderiv ℝ (fderiv ℝ P) x) (fderiv ℝ u (P x)) (fderiv ℝ (fderiv ℝ u) (P x)) =
    q4 KAI.q3 (fun y ↦ u₀ y + u (P y)) x := by
  unfold q2T q4 qT
  congr 1
  funext i j
  have hadd := KAE.qkf h₀ (hu.comp x hP)
  simp only [Function.comp_def] at hadd
  rw [hadd]
  simp only [add_apply]
  congr 1
  exact (KAD.q8Z hu hP (qd i) (qd j)).symm
theorem qKD
    {G : E → (q0 n 4)} {P : (q0 n 4) → E} {x : E}
    (hG : DifferentiableAt ℝ G x) (hP : DifferentiableAt ℝ P (G x))
    (hi : (fun y ↦ P (G y)) =ᶠ[𝓝 x] id) :
    Function.Surjective (fderiv ℝ P (G x)) := by
  have he : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hP hG]
    simpa only [Function.comp_def,fderiv_id] using hi.fderiv_eq (𝕜 := ℝ)
  intro y
  refine ⟨fderiv ℝ G x y,?_⟩
  exact congrArg (fun L : E →L[ℝ] E ↦ L y) he
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAF
variable {E F : Type*} [TopologicalSpace E]
theorem qou
    {f g : ℝ × E → F} {x : E} (h : f =ᶠ[𝓝 (0, x)] g) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      (fun t : ℝ ↦ f (t, y)) =ᶠ[𝓝 0] fun t ↦ g (t, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  refine ⟨O, hO, hxO, ?_⟩
  intro y hy
  filter_upwards [hU] with t ht
  exact hUV ⟨ht, hOV hy⟩
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
open KAK
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem qov
    {Φ : ℝ × E → E} {G : V → E} {S : Set V} (hGS : MapsTo G S K)
    {ψ B : E → ℝ} {U : ℝ → KAK.q2 (F := ℝ) hΩK α}
    {a v : V}
    (hvalue : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : K,
      KAK.q2.value (U t) x = ψ (Φ (t,x)) - B (Φ (t,x)))
    (hflow : (fun p : ℝ × V ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      (fun p ↦ G (p.2 + p.1 • v))) :
    ∃ O : Set V, IsOpen O ∧ a ∈ O ∧ ∀ z (hz : z ∈ S ∩ O),
      (fun t ↦ KAK.q2.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
        fun t ↦ ψ (G (z + t • v)) - B (G (z + t • v)) := by
  obtain ⟨O,hO,ha,hgerm⟩ := qou hflow
  refine ⟨O,hO,ha,?_⟩
  intro z hz
  filter_upwards [hvalue,hgerm z hz.2] with t ht htz
  rw [ht ⟨G z,hGS hz.1⟩]
  change ψ (Φ (t,G z)) - B (Φ (t,G z)) = _
  rw [htz]
end KAF
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAE
open KAF KAK
variable {E P V I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]
structure q20 (r : E → ℝ) (α : ℝ) (U : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) where
  jacobian : ℝ → KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : ℝ → KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : ℝ → KAK.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : ℝ → KAK.q1 {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_value : ∀ t ∈ U, ∀ x, KAK.q1.value (jacobian t) x = KAF.q45 Φ (t,x)
  curvature_value : ∀ t ∈ U, ∀ x, KAK.q1.value (curvature t) x = KAF.q4I Φ (t,x)
  background_value : ∀ t ∈ U, ∀ x, KAK.q1.value (background t) x =
    fderiv ℝ (fderiv ℝ B₀) (Φ (t,x))
  source_value : ∀ t ∈ U, ∀ x, KAK.q1.value (source t) x = f (Φ (t,x))
omit [ProperSpace E] [Fintype I] in
theorem qf0 {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {g : E → F} (hg : KAF.q6 e b g)
    (φ : E → E) (hφ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      φ (x+e.symm ((l:P),0)) = φ x+e.symm ((l:P),0)) :
    KAF.q6 e b (g ∘ φ) := by
  intro x l
  change g (φ (e.symm ((e x).1+(l:P),(e x).2))) = g (φ x)
  rw [KAF.q3j,add_comm (e.symm ((l:P),0)) x,hφ l]
  have h := hg (φ x) l
  simpa only [KAF.q3j,add_comm (e.symm ((l:P),0)) (φ x)] using h
end KAE
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAE
open KAF KAK
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
structure q3L (r : E → ℝ) (α : ℝ) (I : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  fields : q20 r α I Φ B₀ f
  background_periodic : ∀ t ∈ I, KAF.q6 e b
    (KAK.qc (KAK.q1.value (fields.background t)))
  jacobian_periodic : ∀ t ∈ I, KAF.q6 e b
    (KAK.qc (KAK.q1.value (fields.jacobian t)))
  curvature_periodic : ∀ t ∈ I, KAF.q6 e b
    (KAK.qc (KAK.q1.value (fields.curvature t)))
  source_periodic : ∀ t ∈ I, KAF.q6 e b
    (KAK.qc (KAK.q1.value (fields.source t)))
end KAE
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAF
open KAK KAI KAC
variable {m s : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : q0 m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance qq6872 : NormedAddCommGroup (q0 m s →L[ℝ] ℝ) := inferInstance
local instance qq6873 : NormedSpace ℝ (q0 m s →L[ℝ] ℝ) := inferInstance
local instance qq6874 : NormedAddCommGroup
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) := inferInstance
local instance qq6875 : NormedSpace ℝ
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) := inferInstance
local instance qq6876 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6877 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6878 : AddZeroClass (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6879 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6880 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq6881 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem qKH
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (B g : (KAK.q2 (F := ℝ) hΩK α))
    (hB : q6 e b (KAK.qc (KAK.q2.value B)))
    (hg : q6 e b (KAK.qc (KAK.q2.value g)))
    (u : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (he : g = B + u.val) :
    fderiv ℝ (q3J hΩ hKΩ hΩper hKper hα slots g hg) 0 =
      fderiv ℝ (q3J hΩ hKΩ hΩper hKper hα slots B hB) u := by
  ext w : 1
  apply Subtype.ext
  have hleft := qgJ hΩ hKΩ hΩper hKper hα slots g hg (0 : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) w
  have hright := qgJ hΩ hKΩ hΩper hKper hα slots B hB u w
  have heq : g + (0 : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)).val = B + u.val := by simpa only [ZeroMemClass.coe_zero,add_zero] using he
  exact hleft.trans ((congrArg
    (fun z : (KAK.q2 (F := ℝ) hΩK α) ↦ fderiv ℝ (q44 hα slots) z w.val) heq).trans hright.symm)
end KAF
end
end
section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI KAC
variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4} {B₀ f : KAF.q0 n 4 → ℝ}
local instance qq6882 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6883 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6884 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6885 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6886 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6887 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6888 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6889 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
def q20.q4o (C : q20 r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (p : ℝ × Z) : KAK.q1 {x | r x ≤ 0} ℝ α :=
  q80 hα (C.background p.1) (C.jacobian p.1)
    (C.curvature p.1) (D₁ p.2) (D₂ p.2) - C.source p.1
theorem q20.qvL
    (C : q20 r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) :
    ContDiffOn ℝ ∞ (C.q4o hα D₁ D₂) {p | p.1 ∈ I} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.background p.1) {p | p.1 ∈ I} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.jacobian p.1) {p | p.1 ∈ I} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.curvature p.1) {p | p.1 ∈ I} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.source p.1) {p | p.1 ∈ I} :=
    C.source_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₁ p.2) {p | p.1 ∈ I} :=
    (D₁.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₂ p.2) {p | p.1 ∈ I} :=
    (D₂.contDiff.comp contDiff_snd).contDiffOn
  exact (qKy hα hB₀ hJ hT hp hB).sub hF
end KAE
end
end
section
noncomputable section
namespace KAE
variable {X Y W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem qq5389
    (L : X →L[ℝ] Y) (F : Y → W) (a : Y) (c : W) (x : X)
    (hF : DifferentiableAt ℝ F (a+L x)) :
    HasFDerivAt (fun y => F (a+L y)-c) ((fderiv ℝ F (a+L x)).comp L) x :=
  (hF.hasFDerivAt.comp x (L.hasFDerivAt.const_add a)).sub_const c
end KAE
end
end
section
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAK
variable {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {α : ℝ}
local instance qq6890 : NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
local instance qq6891 : NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
local instance qq6892 : NormedAddCommGroup (KAK.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) := inferInstance
local instance qq6893 : NormedSpace ℝ (KAK.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) := inferInstance
local instance qq6894 : NormedAddCommGroup (KAK.q1 X ℝ α) := inferInstance
local instance qq6895 : NormedSpace ℝ (KAK.q1 X ℝ α) := inferInstance
theorem qKI (hα : 0 ≤ α) (a : (KAK.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) :
    DifferentiableAt ℝ (KAK.q3z hα n) a :=
  (KAK.qja hα n 1).differentiable (by norm_num) a
theorem qKJ (hα : 0 ≤ α)
    (L : Y →L[ℝ] (KAK.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (a : (KAK.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (c : KAK.q1 X ℝ α) (y : Y) :
    HasFDerivAt (fun z => KAK.q3z hα n (a+L z)-c)
      ((fderiv ℝ (KAK.q3z hα n) (a+L y)).comp L) y :=
  qq5389 L (KAK.q3z hα n) a c y
    (qKI hα (a+L y))
theorem qq5390 (hα : 0 ≤ α)
    (L : Y →L[ℝ] (KAK.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (y : Y) :
    HasFDerivAt (fun z => KAK.q3z hα n (L z))
      ((fderiv ℝ (KAK.q3z hα n) (L y)).comp L) y :=
  (qKI hα (L y)).hasFDerivAt.comp y L.hasFDerivAt
end KAE
end
end
section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI KAC
variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4} {B₀ f : KAF.q0 n 4 → ℝ}
local instance qq6904 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6905 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6906 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6907 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6908 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6909 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6910 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6911 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
def q20.q3s (C : q20 r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (p : ℝ × Z) : KAK.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
  KAK.q1.map (KAF.q1P KAI.q3)
    (C.background p.1+q7Z hα (C.jacobian p.1)
      (C.curvature p.1) (D₁ p.2) (D₂ p.2))
theorem q20.qoz
    (C : q20 r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    {t : ℝ} (ht : t ∈ I) (v : Z) (u : (KAF.q0 n 4) → ℝ) (x : {x | r x ≤ 0})
    (hbij : Function.Bijective (fun y => Φ (t,y)))
    (hB₀ : ContDiffAt ℝ 2 B₀ (Φ (t,x))) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 (KAF.q13 Φ t) (Φ (t,x)))
    (hD₁ : KAK.q1.value (D₁ v) x = fderiv ℝ u x)
    (hD₂ : KAK.q1.value (D₂ v) x = fderiv ℝ (fderiv ℝ u) x) :
    KAK.q1.value (C.q3s hα D₁ D₂ (t,v)) x =
      KAF.q4 KAI.q3 (fun y => B₀ y+u (KAF.q13 Φ t y)) (Φ (t,x)) := by
  have hinv : KAF.q13 Φ t (Φ (t,x)) = x := Function.leftInverse_invFun hbij.injective x
  have hu' : ContDiffAt ℝ 2 u (KAF.q13 Φ t (Φ (t,x))) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun y => B₀ y+u (KAF.q13 Φ t y))) (Φ (t,x)) =
      fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)) +
        fderiv ℝ (fderiv ℝ (fun y => u (KAF.q13 Φ t y))) (Φ (t,x)) := by
    simpa only [Function.comp_def] using! qkf hB₀ (hu'.comp _ hi)
  change KAI.qW KAI.q3 (fun i j =>
    (KAK.q1.value (C.background t) x +
      KAK.q1.value (q7Z hα (C.jacobian t)
        (C.curvature t) (D₁ v) (D₂ v)) x) (KAF.qd i) (KAF.qd j)) = _
  unfold KAF.q4 KAF.qT
  congr 1
  funext i j
  rw [hadd]
  simp only [add_apply,qke,
    C.background_value t ht x,C.jacobian_value t ht x,C.curvature_value t ht x,hD₁,hD₂,
    KAF.q45,KAF.q4I]
  congr 1
  simpa only [hinv] using! (KAD.q8Z hu' hi
    (KAF.qd i) (KAF.qd j)).symm
end KAE
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAE
open KAF KAK KAI
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6912 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6913 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6914 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6915 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
structure q1f {r : (KAF.q0 n 4) → ℝ} (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (α : ℝ) (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  first : KAK.q2.qn (hΩK := hΩK) (α := α) e b →L[ℝ]
    KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α
  second : KAK.q2.qn (hΩK := hΩK) (α := α) e b →L[ℝ]
    KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α
  first_value : ∀ U, KAK.q1.value (first U) = KAK.q2.qs U.val
  second_value : ∀ U, KAK.q1.value (second U) = KAK.q2.qt U.val
  first_periodic : ∀ U, KAF.q6 e b (KAK.qc (KAK.q1.value (first U)))
  second_periodic : ∀ U, KAF.q6 e b (KAK.qc (KAK.q1.value (second U)))
theorem qvN
    (hn : 0 < n) (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (KAF.q0 n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : KAF.q6 e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    Nonempty (q1f hΩK α e b) := by
  obtain ⟨D₁,hD₁⟩ := KAK.q2.qq5206 hn e b hK hr hrp hbounded hreg hΩK hα hα1
  let D₂ := KAK.q2.q2w.comp (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  have hD₂ U : KAK.q1.value (D₂ U) = KAK.q2.qt U.val := rfl
  have hopen : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r (hr.of_le (by simp)) hreg]
  have hpΩ : KAF.q6 e b (fun x => x ∈ {x | r x < 0}) := by
    intro x l
    change (r (e.symm ((e x).1+(l:P),(e x).2)) < 0) = (r x < 0)
    rw [hrp x l]
  have hpK : KAF.q6 e b (fun x => x ∈ {x | r x ≤ 0}) := by
    intro x l
    change (r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0) = (r x ≤ 0)
    rw [hrp x l]
  refine ⟨⟨D₁,D₂,hD₁,hD₂,?_,?_⟩⟩
  · intro U
    rw [hD₁]
    exact KAK.q2.qvi hopen hKΩ hpΩ hpK U.val U.property.2
  · intro U
    rw [hD₂]
    exact KAK.q2.qq4296 hopen hKΩ hpΩ hpK U.val U.property.2
end KAE
end
end
section
open Set Metric Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAE
open KAF KAK KAI KAC
variable {n : ℕ} {Z P V ι : Type*} [TopologicalSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ}
theorem qq5396
    {S : Set (KAF.q0 n 4)} (hS : IsCompact S) (hSD : S ⊆ {x | r x ≤ 0}) :
    IsOpen {A : KAK.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α |
      ∀ x : S, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
        0 < (KAF.qC (KAK.q1.value A ⟨x,hSD x.property⟩) z).re} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (sphere (0 : Fin n → Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q : KAK.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α →
      (S × sphere (0 : Fin n → Quaternion ℝ) 1) → ℝ :=
    fun A p => (KAF.qC (KAK.q1.value A ⟨p.1,hSD p.1.property⟩) p.2).re
  have hq : Continuous (fun p :
      KAK.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α ×
        (S × sphere (0 : Fin n → Quaternion ℝ) 1) => q p.1 p.2) := by
    apply KAF.qeD
    · exact continuous_eval.comp
        ((KAK.q1.q4H.continuous.comp continuous_fst).prodMk (by fun_prop))
    · fun_prop
  have he : {A : KAK.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α |
      ∀ x : S, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
        0 < (KAF.qC (KAK.q1.value A ⟨x,hSD x.property⟩) z).re} =
      {A | ∀ p, 0 < q A p} := by
    ext A
    exact ⟨fun h p => h p.1 p.2 p.2.property,fun h x z hz => h (x,⟨z,hz⟩)⟩
  rw [he]
  exact KAF.qvl q hq
theorem qKN
    (e : KAF.q0 n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (A : Z → KAK.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)
    {p₀ : Z} (hA : ContinuousAt A p₀)
    (hper : ∀ᶠ p in 𝓝 p₀, KAF.q6 e b (KAK.qc (KAK.q1.value (A p))))
    (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (KAF.qC (KAK.q1.value (A p₀) x) z).re) :
    ∀ᶠ p in 𝓝 p₀, ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (KAF.qC (KAK.q1.value (A p) x) z).re := by
  have ho := qq5396
    (α := α) (KAF.q3Y e b hK hr) inter_subset_right
  have hn := hA.tendsto (ho.mem_nhds (fun x => hpos ⟨x,x.property.2⟩))
  filter_upwards [hn,hper] with p hp hpp x z hz
  let y := KAF.q2A e b x
  have hy : y ∈ KAF.q1S e b K r :=
    KAF.q4F e b hrp hbounded x.property
  have he := hpp.representative x
  change KAK.qc (KAK.q1.value (A p)) y =
    KAK.qc (KAK.q1.value (A p)) (x : KAF.q0 n 4) at he
  rw [KAK.q1b _ hy.2,KAK.q1b _ x.property] at he
  rw [← he]
  exact hp ⟨y,hy⟩ z hz
end KAE
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAO
universe u
variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem qq5397
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {S : Set E} (hS : IsOpen S) (n : ℕ)
    (h : ContDiffOn ℝ n (fun x => e (f x)) S) : ContDiffOn ℝ n f S := by
  induction n generalizing F G with
  | zero =>
      change ContDiffOn ℝ 0 f S
      rw [contDiffOn_zero,continuousOn_iff_continuous_domRestrict]
      apply e.isometry.isEmbedding.continuous_iff.mpr
      exact continuousOn_iff_continuous_domRestrict.mp h.continuousOn
  | succ n ih =>
      have hd x (hx : x ∈ S) : ∃ L : E →L[ℝ] F,
          HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = fderiv ℝ (fun y => e (f y)) x :=
        qEh e
          (((h x hx).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      classical
      let L (x : E) : E →L[ℝ] F := if hx : x ∈ S then (hd x hx).choose else 0
      have hL x (hx : x ∈ S) : HasFDerivAt f (L x) x ∧
          e.toContinuousLinearMap.comp (L x) = fderiv ℝ (fun y => e (f y)) x := by
        simpa only [L,dif_pos hx] using (hd x hx).choose_spec
      have hD : ContDiffOn ℝ n (fderiv ℝ (fun y => e (f y))) S :=
        h.fderiv_of_isOpen hS (by simp)
      have hLC : ContDiffOn ℝ n L S := ih (qt0 e) (hD.congr
        (fun x hx => (hL x hx).2))
      rw [show (↑(n+1) : ℕ∞ω) = (n : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn]
      exact ⟨by simp, L,hLC,fun x hx => (hL x hx).1.hasFDerivWithinAt⟩
theorem qKO
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {S : Set E} (hS : IsOpen S)
    (h : ContDiffOn ℝ ∞ (fun x => e (f x)) S) : ContDiffOn ℝ ∞ f S := by
  rw [contDiffOn_infty] at h ⊢
  exact fun n => qq5397 e hS n (h n)
end KAO
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAE
open KAF KAK KAI
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
theorem q3L.qvP
    (C : q3L r α I Φ B₀ f e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    {t : ℝ} (ht : t ∈ I) (v : KAK.q2.qn (hΩK := hΩK) (α := α) e b) :
    C.fields.q4o hα J.first J.second (t,v) ∈ KAK.q7N e b := by
  have hmain : q80 hα (C.fields.background t)
      (C.fields.jacobian t) (C.fields.curvature t) (J.first v) (J.second v) ∈
      KAK.q7N e b :=
    qKA e b hr hα _ _ _ _ _
      (C.background_periodic t ht) (C.jacobian_periodic t ht)
      (C.curvature_periodic t ht) (J.first_periodic v) (J.second_periodic v)
  exact (KAK.q7N e b).sub_mem hmain (C.source_periodic t ht)
def q3L.q21
    (C : q3L r α I Φ B₀ f e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (p : ℝ × KAK.q2.qn (hΩK := hΩK) (α := α) e b) :
    KAK.q2L (K := {x | r x ≤ 0}) (α := α) e b := by
  classical
  exact if ht : p.1 ∈ I then
    ⟨C.fields.q4o hα J.first J.second p,C.qvP J hr hα ht p.2⟩
  else 0
theorem q3L.qbc
    (C : q3L r α I Φ B₀ f e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (p : ℝ × KAK.q2.qn (hΩK := hΩK) (α := α) e b)
    (hp : p.1 ∈ I) :
    (C.q21 J hr hα p).val = C.fields.q4o hα J.first J.second p := by
  simp only [q3L.q21,dif_pos hp]
theorem q3L.qgN
    (C : q3L r α I Φ B₀ f e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (hI : IsOpen I) :
    ContDiffOn ℝ ∞ (C.q21 J hr hα) {p | p.1 ∈ I} := by
  apply KAO.qKO
    (KAK.q7N (K := {x | r x ≤ 0}) (α := α) e b).subtypeₗᵢ
    (hI.preimage continuous_fst)
  exact (C.fields.qvL hα J.first J.second).congr
    (fun p hp => C.qbc J hr hα p hp)
end KAE
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAE
open KAF KAK
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : E → ℝ} {α : ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
def q4X (B₀ : E → ℝ) (Ψ : E → E)
    (v : KAK.q2.qn (hΩK := hΩK) (α := α) e b) (x : E) : ℝ :=
  B₀ x + KAK.qc (KAK.q2.value v.val) (Ψ x)
omit [ProperSpace E] [Fintype ι] in
theorem qvQ {B₀ : E → ℝ} {Ψ : E → E}
    (hr : Continuous r) (hB : ContDiff ℝ 2 B₀) (hΨ : ContDiff ℝ 2 Ψ)
    (hmap : MapsTo Ψ {x | r x < 0} {x | r x < 0})
    (v : KAK.q2.qn (hΩK := hΩK) (α := α) e b) :
    ContDiffOn ℝ 2 (q4X B₀ Ψ v) {x | r x < 0} :=
  hB.contDiffOn.add ((KAK.q2.q9D
    (isOpen_lt hr continuous_const) v.val).comp hΨ.contDiffOn hmap)
omit [ProperSpace E] [Fintype ι] in
theorem qq5400 {B₀ : E → ℝ} {Ψ : E → E}
    (hB : Continuous B₀) (hΨ : Continuous Ψ)
    (hmap : MapsTo Ψ {x | r x ≤ 0} {x | r x ≤ 0})
    (v : KAK.q2.qn (hΩK := hΩK) (α := α) e b) :
    ContinuousOn (q4X B₀ Ψ v) {x | r x ≤ 0} :=
  hB.continuousOn.add ((KAK.q3T _).comp hΨ.continuousOn hmap)
omit [ProperSpace E] [Fintype ι] in
theorem qq5401 {B₀ : E → ℝ} {Ψ : E → E}
    (hmap : MapsTo Ψ {x | r x = 0} {x | r x = 0})
    (v : KAK.q2.qn (hΩK := hΩK) (α := α) e b)
    {x : E} (hx : r x = 0) : q4X B₀ Ψ v x = B₀ x := by
  have hΨx : r (Ψ x) = 0 := hmap hx
  unfold q4X
  rw [KAK.q1b (KAK.q2.value v.val)
    (show Ψ x ∈ {x | r x ≤ 0} from hΨx.le)]
  have hz := v.property.1 (⟨Ψ x,hΨx.le⟩ : {x | r x ≤ 0})
    (show Ψ x ∉ {x | r x < 0} by simp only [Set.mem_ofPred_eq,hΨx,lt_self_iff_false,not_false_eq_true])
  rw [hz,add_zero]
omit [ProperSpace E] [Fintype ι] in
theorem qKP {B₀ : E → ℝ} {Ψ : E → E}
    (hB : KAF.q6 e b B₀)
    (hΨ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : KAK.q2.qn (hΩK := hΩK) (α := α) e b) :
    KAF.q6 e b (q4X B₀ Ψ v) :=
  hB.add (qf0 e b v.property.2 Ψ hΨ)
omit [ProperSpace E] [Fintype ι] in
theorem qq5402 {B₀ : E → ℝ} {Φ Ψ : E → E}
    (hinv : Function.LeftInverse Ψ Φ)
    (v : KAK.q2.qn (hΩK := hΩK) (α := α) e b)
    (x : {x | r x ≤ 0}) :
    q4X B₀ Ψ v (Φ x) - B₀ (Φ x) = KAK.q2.value v.val x := by
  simp only [q4X,hinv x,KAK.q1b _ x.property,add_sub_cancel_left]
end KAE
end
end
section
open Set Metric Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
theorem qbd {t : ℝ}
    (hb : Function.Bijective (fun x => Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0) (y : (KAF.q0 n 4)) :
    r (KAF.q13 Φ t y) < 0 ↔ r y < 0 := by
  simpa only [KAF.q13, Function.invFun_eq (hb.surjective y)] using
    (hdom (KAF.q13 Φ t y)).symm
theorem qoB {t : ℝ}
    (hb : Function.Bijective (fun x => Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0) (y : (KAF.q0 n 4)) :
    r (KAF.q13 Φ t y) ≤ 0 ↔ r y ≤ 0 := by
  simpa only [KAF.q13, Function.invFun_eq (hb.surjective y)] using
    (hdom (KAF.q13 Φ t y)).symm
theorem qKR
    (hn : 1 ≤ n) (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {ψ : (KAF.q0 n 4) → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (KAF.q4 KAI.q3 r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : KAF.q6 e b B₀)
    (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0}) (hψc : ContinuousOn ψ {x | r x ≤ 0})
    (hψp : KAF.q6 e b ψ)
    (hψpos : ∀ x, r x < 0 → (KAC.q8 (KAF.q4 KAI.q3 ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    {F Ψ : (KAF.q0 n 4) → (KAF.q0 n 4)} (hΨ : ContDiff ℝ 2 Ψ) (hleft : Function.LeftInverse Ψ F)
    (hFclosed : MapsTo F {x | r x ≤ 0} {x | r x ≤ 0})
    (hΨdom : MapsTo Ψ {x | r x < 0} {x | r x < 0})
    (hΨclosed : MapsTo Ψ {x | r x ≤ 0} {x | r x ≤ 0})
    (hΨbd : MapsTo Ψ {x | r x = 0} {x | r x = 0})
    (hΨp : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : KAK.q2.qn (hΩK := hΩK) (α := α) e b)
    (hvpos : ∀ x, r x < 0 →
      (KAC.q8 (KAF.q4 KAI.q3 (q4X B₀ Ψ v) x)).PosDef)
    (hvdet : ∀ x, r x < 0 → KAC.qa n (KAF.q4 KAI.q3 (q4X B₀ Ψ v) x) =
      KAC.qa n (KAF.q4 KAI.q3 ψ x)) :
    ∀ x : {x | r x ≤ 0}, KAK.q2.value v.val x = ψ (F x)-B₀ (F x) := by
  have heq := KAF.qma hn e b hK
    (qvQ hr.continuous hB hΨ hΨdom v) hψ hr
    (qq5400 hB.continuous hΨ.continuous hΨclosed v) hψc hbounded
    hrp (qKP hBp hΨp v) hψp hrpos hvpos hψpos hvdet
    (fun x hx => (qq5401 hΨbd v hx).trans (hψbd x hx).symm)
  intro x
  rw [← qq5402 hleft v x,heq (F x) (hFclosed x.property)]
end KAE
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq6920 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6921 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6922 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6923 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6924 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6925 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6926 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6927 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq6928 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq6929 : AddZeroClass (KAK.q2 (F := ℝ) hΩK α) := inferInstance
theorem qKS (hα : 0 ≤ α) (g : (KAK.q2 (F := ℝ) hΩK α)) :
    fderiv ℝ (KAF.q44 hα KAI.q3) g =
      (fderiv ℝ (KAK.q3z hα n) (KAF.qN hΩK α KAI.q3 g)).comp
        (KAF.qN hΩK α KAI.q3) := by
  exact (qq5390 hα (KAF.qN hΩK α KAI.q3) g).fderiv
omit [Fintype ι] in
theorem q1f.qq5406 (J : q1f hΩK α e b) :
    KAK.q2.q2w.comp
      (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL = J.second := by
  ext v : 1
  exact (KAK.q1.q2D (J.second_value v)).symm
omit [Fintype ι] in
theorem q1f.qKT (J : q1f hΩK α e b) :
    (KAF.qN hΩK α KAI.q3).comp
        (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL =
      (KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second := by
  have hh := congrArg
    (fun L => (KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp L)
    J.qq5406
  simpa only [KAF.qN,ContinuousLinearMap.comp_assoc] using! hh
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem q20.qvR
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (g : (KAK.q2 (F := ℝ) hΩK α)) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0 + J.second v₀ = KAK.q2.q2w g) :
    (KAK.q1.mapCLM (KAF.q1P KAI.q3)) (C.background 0) +
      ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second) v₀ =
        KAF.qN hΩK α KAI.q3 g := by
  exact (KAK.q1.map_sum_eq (X := ↥{x | r x ≤ 0}) (α := α) (F := KAF.q0 n 4 →L[ℝ] KAF.q0 n 4 →L[ℝ] ℝ) (G := Matrix (Fin n) (Fin n) (Quaternion ℝ)) (KAF.q1P (m := n) KAI.q3)) (C.background 0) (J.second v₀) (KAK.q2.q2w g) hbase
end KAE
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace KAF
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
section Jets
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance qq6964 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6965 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6966 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6967 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem qKU
    {Ω D : Set E} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D) (hDΩ : D ⊆ closure Ω)
    {f g : E → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (he : EqOn f g D) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) D ∧
      EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) D := by
  have hlocal (x : E) (hx : x ∈ Ω) : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he (hΩD hy)
  have hfirst : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun x hx ↦ (hlocal x hx).fderiv_eq
  have hsecond : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) Ω :=
    fun x hx ↦ (hlocal x hx).fderiv.fderiv_eq
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hf2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hf1.fderiv_right (by norm_num)
  have hg2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hg1.fderiv_right (by norm_num)
  exact ⟨hfirst.of_subset_closure hf1.continuous.continuousOn hg1.continuous.continuousOn hΩD hDΩ,
    hsecond.of_subset_closure hf2.continuous.continuousOn hg2.continuous.continuousOn hΩD hDΩ⟩
end Jets
end KAF
end
end
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF
open KAK KAI KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
  {r : q0 n 4 → ℝ} {α : ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7335 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7336 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7337 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7338 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7339 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7340 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7341 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7342 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq7343 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq7344 : AddZeroClass (KAK.q2 (F := ℝ) hΩK α) := inferInstance
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem qq5574
    {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 < α) (hα1 : α < 1)
    (B₀ ψ : (q0 n 4) → ℝ) (hB₀ : ContDiff ℝ 3 B₀) (hψ : ContDiff ℝ 3 ψ)
    (hB₀p : q6 e b B₀) (hψp : q6 e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x) :
    ∃ (B : (KAK.q2 (F := ℝ) hΩK α)) (u : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (_ : q6 e b (KAK.qc (KAK.q2.value B))),
      (∀ x : {x | r x ≤ 0}, KAK.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x) ∧
      (∀ x : {x | r x ≤ 0}, KAK.q2.qt (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨B,_,_,_,hBv,_,hB₂,hBp⟩ := qji e b hK hr.continuous
    hrp hbounded (hΩD := hΩK) B₀ hB₀ hB₀p hα.le hα1.le
  obtain ⟨g,_,_,_,hgv,_,hg₂,hgp⟩ := qji e b hK hr.continuous
    hrp hbounded (hΩD := hΩK) ψ hψ hψp hα.le hα1.le
  have humem : g-B ∈ KAK.q2.q2a e b := by
    constructor
    · intro x hx
      change KAK.q2.value g x - KAK.q2.value B x = 0
      rw [hgv,hBv,hψbd x (le_antisymm x.property (not_lt.mp hx)),sub_self]
    · change q6 e b (KAK.qc (KAK.q2.value g-KAK.q2.value B))
      have hext : KAK.qc (KAK.q2.value g-KAK.q2.value B) =
          fun x ↦ KAK.qc (KAK.q2.value g) x -
            KAK.qc (KAK.q2.value B) x := by
        funext x
        by_cases hx : r x ≤ 0 <;> simp [KAK.qc,q5y,hx]
      rw [hext]
      intro x l
      dsimp only
      rw [hgp x l,hBp x l]
  let u : (KAK.q2.qn (hΩK := hΩK) (α := α) e b) := ⟨g-B,humem⟩
  have hfull : B+u.val = g := by
    change B+(g-B)=g
    abel
  have hjet (x : {x | r x ≤ 0}) : KAK.q2.qt (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x := by
    rw [hfull]
    exact hg₂ x
  exact ⟨B,u,hBp,hB₂,hjet⟩
omit [FiniteDimensional ℝ P] in
theorem qq5575 [hlin : Fact (LinearControl e b r)]
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : (q0 n 4) → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : q6 e b ψ)
    (hpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (B : (KAK.q2 (F := ℝ) hΩK α)) (u : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (hBp : q6 e b (KAK.qc (KAK.q2.value B)))
    (hjet : ∀ x : {x | r x ≤ 0}, KAK.q2.qt (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x) :
    (fderiv ℝ (q3J (isOpen_lt hr.continuous continuous_const)
      hclosure (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAI.q3 B hBp) u).IsInvertible := by
  have hH (x : {x | r x ≤ 0}) :
      KAK.q1.value (qN hΩK α KAI.q3 (B+u.val)) x =
      q4 KAI.q3 ψ x :=
    q7u KAI.q3 (B+u.val) ψ x (hjet x)
  obtain ⟨L,hL⟩ := qok
    hn e b hK hr hrp hbounded hreg hrpos hclosure hα hα1 ψ hψ hψp hpos B hBp u hH
  rw [hL]
  exact ⟨L,rfl⟩
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace Z] [CompleteSpace E] in
theorem qvt {h : Z × E → E} (hh : Differentiable ℝ h) (t : Z) (x : E) :
    fderiv ℝ (fun y ↦ h (t, y)) x =
      (fderiv ℝ h (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hh (t, x)).hasFDerivAt.comp x hi).fderiv
omit [CompleteSpace Z] [CompleteSpace E] in
theorem qvu
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Z), ∀ x, ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < ε := by
  let D : Z × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ Z E)
  have hD : Continuous D :=
    (hh.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice (t : Z) (x : E) : fderiv ℝ (fun y ↦ h (t, y)) x = D (t, x) :=
    ParameterDeformation.qvt (hh.differentiable (by simp)) t x
  have hDzero (x : E) : D (0, x) = 0 := by
    rw [← hslice]
    have he : (fun y ↦ h (0, y)) = fun _ ↦ (0 : E) := funext hzero
    rw [he]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  have hk : ∀ᶠ t in 𝓝 (0 : Z), ∀ x ∈ K, ‖D (t, x)‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact hD.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hDzero] using hε)
  filter_upwards [hk] with t ht x
  by_cases hx : x ∈ K
  · simpa only [hslice] using ht x hx
  · have he : (fun y ↦ h (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hs t y hy
    rw [he.fderiv_eq, (hasFDerivAt_const (0 : E) x).fderiv, norm_zero]
    exact hε
theorem qoo [Nontrivial E]
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ x + h (t, x))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (fun x ↦ x + h (p.1, x)) p.2)
        {p | ‖p.1‖ < d} := by
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  let c : NNReal := ⟨min (1/2) ε, lt_min (by norm_num) hε |>.le⟩
  have hc : 0 < (c : ℝ) := lt_min (by norm_num) hε
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (ParameterDeformation.qvu hh hK hs hzero hc)
  have hsmall (t : Z) (ht : ‖t‖ < d) (x : E) :
      ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < (c : ℝ) := by
    apply hb
    simpa only [mem_ball, dist_zero_right] using ht
  have hbij (t : Z) (ht : ‖t‖ < d) : Function.Bijective (fun x ↦ x + h (t, x)) := by
    have hl : LipschitzWith c (fun x ↦ h (t, x)) := by
      apply lipschitzWith_of_nnnorm_fderiv_le
        ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      intro x
      exact (hsmall t ht x).le
    have hc1 : c < 1 := by
      change min (1/2 : ℝ) ε < 1
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨H, hH⟩ := qvr _ hl hc1
    have he : (fun x ↦ x + h (t, x)) = H := funext (fun x ↦ (hH x).symm)
    rw [he]
    exact H.bijective
  refine ⟨d, hd, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply qt1 (fun p : Z × E ↦ p.2 + h p) (by simp)
  · have hopen : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add hh).contDiffAt
  · let x := Function.invFun (fun x ↦ x + h (p.1, x)) p.2
    change (fderiv ℝ (fun y ↦ y + h (p.1, y)) x).IsInvertible
    have hsmooth : Differentiable ℝ (fun y ↦ h (p.1, y)) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hder : fderiv ℝ (fun y ↦ y + h (p.1, y)) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y ↦ h (p.1, y)) x :=
      ((hasFDerivAt_id x).add (hsmooth x).hasFDerivAt).fderiv
    rw [hder]
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hsmall p.1 hp _).trans_le (min_le_right _ _)
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
open KAM
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
omit [NormedSpace ℝ E] in
theorem qvv (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) :
    LocallyFinite (fun z : T ↦ {x | x + L z ∈ K}) := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) hy
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith
theorem qk9
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    (p : Z × E) {q : ℕ∞ω} (hh : ∀ z, ContDiffAt ℝ q h (p.1, p.2 + L z)) :
    ContDiffAt ℝ q (fun a : Z × E ↦ KAM.q5F L (fun x ↦ h (a.1, x)) a.2) p := by
  classical
  obtain ⟨U, hU, hfin⟩ := ParameterDeformation.qvv L hL hK p.2
  have heq : (fun a : Z × E ↦ KAM.q5F L (fun x ↦ h (a.1, x)) a.2) =ᶠ[𝓝 p]
      (fun a ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hU] with a ha
    apply tsum_eq_sum
    intro z hz
    apply hs
    intro hmem
    exact hz (hfin.mem_toFinset.mpr ⟨a.2, hmem, ha⟩)
  have hf : ContDiffAt ℝ q (fun a : Z × E ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) p := by
    apply ContDiffAt.sum
    intro z hz
    exact (hh z).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  exact hf.congr_of_eventuallyEq heq
theorem qvw
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    {I : Set Z} (hI : IsOpen I) {q : ℕ∞ω}
    (hh : ContDiffOn ℝ q h {p | p.1 ∈ I}) :
    ContDiffOn ℝ q (fun a : Z × E ↦ KAM.q5F L (fun x ↦ h (a.1, x)) a.2)
      {p | p.1 ∈ I} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply ParameterDeformation.qk9 L hL hK h hs p
  intro z
  exact (hh (p.1, p.2 + L z) hp).contDiffAt
    ((hI.preimage continuous_fst).mem_nhds hp)
theorem qka
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) {q : ℕ∞ω}
    (hh : ContDiff ℝ q h) :
    ContDiff ℝ q (fun a : Z × E ↦ KAM.q5F L (fun x ↦ h (a.1, x)) a.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact ParameterDeformation.qk9 L hL hK h hs p (fun _ ↦ hh.contDiffAt)
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
open KAM
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [AddCommGroup T]
theorem qkb
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (h : Z × E → E) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (q4g L (fun x ↦ h (t, x)))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (q4g L (fun x ↦ h (p.1, x))) p.2)
        {p | ‖p.1‖ < d} := by
  classical
  obtain ⟨d, hd, hbij, hInv⟩ := ParameterDeformation.qoo hh hK hs hzero
  let g : Z × E → E := fun p ↦
    if ‖p.1‖ < d then Function.invFun (fun x ↦ x + h (p.1, x)) p.2 - p.2 else 0
  have hfg (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + g (t, x)) + h (t, x + g (t, x)) = x := by
    have he := Function.invFun_eq ((hbij t ht).surjective x)
    simpa only [g, if_pos ht, add_sub_cancel] using he
  have hgf (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + h (t, x)) + g (t, x + h (t, x)) = x := by
    apply (hbij t ht).injective
    exact hfg t ht (x + h (t, x))
  have gs : ∀ t x, x ∉ K → g (t, x) = 0 := by
    intro t x hx
    by_cases ht : ‖t‖ < d
    · have he : x + g (t, x) = x := by
        apply (hbij t ht).injective
        dsimp only
        rw [hfg t ht, hs t x hx, add_zero]
      exact (add_eq_left.mp he)
    · simp [g, ht]
  have hI : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
  have hg : ContDiffOn ℝ ∞ g {p | ‖p.1‖ < d} := by
    apply (hInv.sub contDiffOn_snd).congr
    intro p hp
    change ‖p.1‖ < d at hp
    simp [g, hp]
  have hperbij (t : Z) (ht : ‖t‖ < d) :
      Function.Bijective (q4g L (fun x ↦ h (t, x))) :=
    qKo L _ _ (hs t) (gs t) hdis (hgf t ht) (hfg t ht)
  refine ⟨d, hd, hperbij, ?_⟩
  have hpG : ContDiffOn ℝ ∞
      (fun p : Z × E ↦ q4g L (fun x ↦ g (p.1, x)) p.2)
      {p | ‖p.1‖ < d} := by
    exact contDiffOn_snd.add (ParameterDeformation.qvw L hL hK g gs hI hg)
  apply hpG.congr
  intro p hp
  apply (hperbij p.1 hp).injective
  rw [Function.invFun_eq ((hperbij p.1 hp).surjective p.2)]
  exact (qoq L _ _ (gs p.1) (hs p.1) hdis (hfg p.1 hp) p.2).symm
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
open KAM KAD
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
theorem qvx
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : E) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] E) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : Z × E ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : E))]
        (fun p ↦ G (p.2 + A p.1))) := by
  classical
  obtain ⟨hPa, R₀, hR₀, U, hU, haU, hRU, hGP, hPU⟩ :=
    KAD.qbT (hP.of_le (by simp)) (hG.of_le (by simp))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨gap, hgap, hgapL⟩ := KAM.qk7 L hLi hL
  let R : ℝ := min R₀ (gap/4)
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hRg : 2 * R < gap := by
    have : R ≤ gap/4 := min_le_right _ _
    linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    qon L hgapL hRg a
  obtain ⟨ρ, η, hρ, hη, hηc, hρoff, hηW, hplateau, hρone, hηone⟩ :=
    qKn hG.continuous hG0 hR
  have hρU : Function.support ρ ⊆ U := by
    intro x hx
    have hdist : dist x a < R := by
      by_contra hn
      exact hx (hρoff x (le_of_not_gt hn))
    exact hRU (hdist.le.trans hRR)
  let h : Z × E → E := fun p ↦ q97 G P ρ η (A p.1) 1 p.2
  have hh : ContDiff ℝ ∞ h := by
    simp only [h, q97, q5o, one_mul]
    fun_prop
  have hs : ∀ t x, x ∉ K → h (t, x) = 0 := by
    intro t x hx
    exact qvs G P ρ η (A t) 1
      (hρoff x (le_of_not_ge hx))
  have hz : ∀ x, h (0, x) = 0 := by
    intro x
    simp only [h, q97, q5o, map_zero, smul_zero,
      add_zero, sub_self]
  obtain ⟨d₀, hd₀, hb, hInv⟩ := ParameterDeformation.qkb L hL hK hdis h hh hs hz
  let s : Z × E → E := fun p ↦ η p.2 • A p.1
  have hsmooth : ContDiff ℝ ∞ s :=
    (hη.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hsoff : ∀ t x, x ∉ tsupport η → s (t, x) = 0 := by
    intro t x hx
    simp only [s, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hszero : ∀ x, s (0, x) = 0 := by
    intro x
    simp only [s, map_zero, smul_zero]
  obtain ⟨d₁, hd₁, hsb, _⟩ :=
    ParameterDeformation.qoo hsmooth hηc hsoff hszero
  let d : ℝ := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  let Φ : Z × E → E := fun p ↦ q4g L (fun x ↦ h (p.1, x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.qka L hL hK h hs hh)
  refine ⟨Φ, d, hd, hΦ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change x + (∑' z, h (0, x + L z)) = x
    simp only [hz, tsum_zero, add_zero]
  · intro t ht
    exact hb t (ht.trans_le (min_le_left _ _))
  · apply hInv.mono
    intro p hp
    change ‖p.1‖ < d₀
    exact (show ‖p.1‖ < d from hp).trans_le (min_le_left _ _)
  · intro t x z
    exact qop L _ z x
  · intro t ht x
    apply qKp L _ r (hs t) hdis hrp
    intro y
    apply qKk G P ρ η r (A t) 1 hρU hηW hPU hGP
    · intro z hz hne
      rw [← hGP z hz]
      exact hplateau (P z) hne
    · change Function.Injective (fun x ↦ x + (1 * η x) • A t)
      simp only [one_mul]
      exact (hsb t (ht.trans_le (min_le_right _ _))).injective
    · exact hlevel
    · exact hA t
  · have hρG : (fun z ↦ ρ (G z)) =ᶠ[𝓝 (0 : E)] fun _ ↦ 1 := by
      exact hρone.comp_tendsto (by simpa only [hG0] using hG.continuous.tendsto (0 : E))
    have hGK : ∀ᶠ z in 𝓝 (0 : E), G z ∈ K := by
      have hbK : K ∈ 𝓝 a := closedBall_mem_nhds a hR
      exact (show Tendsto G (𝓝 (0 : E)) (𝓝 a) by
        simpa only [hG0] using hG.continuous.tendsto (0 : E)).eventually hbK
    filter_upwards [(continuous_snd.tendsto (0, (0 : E))).eventually hinv,
      (continuous_snd.tendsto (0, (0 : E))).eventually hρG,
      (continuous_snd.tendsto (0, (0 : E))).eventually hηone,
      (continuous_snd.tendsto (0, (0 : E))).eventually hGK] with p hpg hrho heta hgk
    change q4g L (fun x ↦ h (p.1, x)) (G p.2) = _
    have he := qdL L (fun x ↦ h (p.1, x)) (hs p.1) hdis
      (G p.2) 0 (by simpa only [map_zero, add_zero] using hgk)
    simp only [map_zero, add_zero] at he
    rw [he]
    change G p.2 + ρ (G p.2) • (G (q5o η (A p.1) 1 (P (G p.2))) - G (P (G p.2))) = _
    change P (G p.2) = p.2 at hpg
    rw [hrho, one_smul, hpg]
    simp only [q5o, heta, one_mul, one_smul, add_sub_cancel]
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
open KAM
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem qvy {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) (x : E) : F x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hn
    exact hn (by simpa only [hoff x hn] using hx)
  · intro hx
    exact qom hi hoff hx
theorem qvz
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : IsOpen S) (hSp : ∀ x z, x + L z ∈ S ↔ x ∈ S)
    {a : E} (ha : a ∈ S) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, x ∉ S → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, Φ (t,x) ∈ S ↔ x ∈ S) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  classical
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp hS a ha
  obtain ⟨gap,hgap,hgapL⟩ := KAM.qk7 L hLi hL
  let R : ℝ := min (ε/2) (gap/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRg : 2 * R < gap := by have := min_le_right (ε/2) (gap/4); dsimp [R]; linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hKS : K ⊆ S := by
    intro x hx
    exact hεS (lt_of_le_of_lt hx hRε)
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    qon L hgapL hRg a
  let b : ContDiffBump a := ⟨R/2,R,by positivity,by linarith⟩
  let h : Z × E → E := fun p ↦ b p.2 • A p.1
  have hh : ContDiff ℝ ∞ h := (b.contDiff.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hs (t : Z) (x : E) (hx : x ∉ K) : h (t,x) = 0 := by
    have hxb : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
    simp only [h,hxb,zero_smul]
  have hz (x : E) : h (0,x) = 0 := by simp [h]
  obtain ⟨d,hd,hbij,hi⟩ := ParameterDeformation.qkb L hL hK hdis h hh hs hz
  let Φ : Z × E → E := fun p ↦ q4g L (fun x ↦ h (p.1,x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.qka L hL hK h hs hh)
  have hoff (t : Z) (x : E) (hx : x ∉ S) : Φ (t,x) = x := by
    apply qk8 L _ (hs t) x
    intro z hz
    exact hx ((hSp x z).mp (hKS hz))
  refine ⟨Φ,d,hd,hΦ,?_,hbij,hi,?_,hoff,?_,?_⟩
  · intro x
    change x + (∑' z, h (0,x + L z)) = x
    simp only [hz,tsum_zero,add_zero]
  · intro t x z
    exact qop L _ z x
  · intro t ht x
    exact ParameterDeformation.qvy (hbij t ht).injective (hoff t) x
  · have hb : closedBall a (R/2) ∈ 𝓝 a := closedBall_mem_nhds a (by positivity)
    filter_upwards [(continuous_snd.tendsto ((0 : Z),a)).eventually hb] with p hp
    have hpK : p.2 ∈ K := le_trans hp (by linarith)
    have he := qdL L (fun x ↦ h (p.1,x)) (hs p.1) hdis p.2 0
      (by simpa only [map_zero,add_zero] using hpK)
    change q4g L (fun x ↦ h (p.1,x)) p.2 = _
    rw [he]
    simp only [map_zero,add_zero,h,b.one_of_mem_closedBall hp,one_smul]
theorem qvA
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hr : Continuous r) (hrp : ∀ x z, r (x + L z) = r x)
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, 0 ≤ r x → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x,
        (r (Φ (t,x)) < 0 ↔ r x < 0) ∧ (r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.qvz L hLi hL {x | r x < 0}
      (isOpen_lt hr continuous_const) (by intro x z; simp only [Set.mem_ofPred_eq,hrp x z]) ha A
  refine ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,?_,?_,hgerm⟩
  · intro t x hx
    exact hoff t x (not_lt.mpr hx)
  · intro t ht x
    have hlt : r (Φ (t,x)) < 0 ↔ r x < 0 := hdom t ht x
    refine ⟨hlt,?_⟩
    by_cases hx : r x < 0
    · exact ⟨fun _ ↦ hx.le,fun _ ↦ (hlt.mpr hx).le⟩
    · rw [hoff t x hx]
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {X E T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
theorem qvJ
    (e : X ≃ₗᵢ[ℝ] E) (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G : X → E} {P : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : Z × X ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : X))]
        (fun p ↦ G (p.2 + A p.1))) := by
  let G' : E → E := G ∘ e.symm
  let P' : E → E := e ∘ P
  let ℓ' : E →L[ℝ] ℝ := ℓ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG' : ContDiff ℝ ∞ G' := hG.comp e.symm.toContinuousLinearEquiv.contDiff
  have hP' : ContDiff ℝ ∞ P' := e.toContinuousLinearEquiv.contDiff.comp hP
  have hzero : G' 0 = a := by simpa [G'] using hG0
  have hinv' : (fun z ↦ P' (G' z)) =ᶠ[𝓝 (0 : E)] id := by
    have ht : Tendsto e.symm (𝓝 (0 : E)) (𝓝 (0 : X)) := by
      simpa only [map_zero] using e.symm.continuous.tendsto (0 : E)
    filter_upwards [ht.eventually hinv] with z hz
    change e (P (G (e.symm z))) = z
    change P (G (e.symm z)) = e.symm z at hz
    rw [hz,e.apply_symm_apply]
  have hlevel' (z : E) (hz : z ∈ ball (0 : E) 1) : r (G' z) = c + ℓ' z := by
    apply hlevel
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hz
  let A' : Z →L[ℝ] E := e.toContinuousLinearEquiv.toContinuousLinearMap.comp A
  have hA' : ∀ t, ℓ' (A' t) = 0 := by
    intro t
    simpa [ℓ', A'] using hA t
  obtain ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,hgerm⟩ :=
    ParameterDeformation.qvx L hLi hL r hrp hG' hP' hzero hinv' ℓ' c hlevel' A' hA'
  refine ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,?_⟩
  have ht : Tendsto (fun p : Z × X ↦ (p.1,e p.2))
      (𝓝 (0,(0 : X))) (𝓝 (0,(0 : E))) := by
    simpa only [Function.comp_apply,map_zero] using
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).tendsto ((0 : Z),(0 : X))
  filter_upwards [ht.eventually hgerm] with p hp
  simpa only [G',A',ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,Function.comp_apply,e.symm_apply_apply,map_add] using hp
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qt2 {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y ↦ f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hf.hasFDerivAt.comp x hi).fderiv
theorem qdi {f : Z × E → F} {I : Set Z}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (fun p : Z × E ↦ fderiv ℝ (fun y ↦ f (p.1, y)) p.2)
      {p | p.1 ∈ I} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ I} := hI.preimage continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ I} :=
    hf.fderiv_of_isOpen hopen (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact ParameterDeformation.qt2 ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
def q13 (Φ : Z × E → E) (t : Z) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x
def q45 (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E :=
  fderiv ℝ (ParameterDeformation.q13 Φ p.1) (Φ p)
def q4I (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (ParameterDeformation.q13 Φ p.1)) (Φ p)
theorem qjb {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.q13 Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.q45 Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.qdi hI hi).comp (contDiff_fst.prodMk hΦ).contDiffOn
    (fun p hp ↦ hp)
theorem qmN {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.q13 Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.q4I Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.qdi hI (ParameterDeformation.qdi hI hi)).comp
    (contDiff_fst.prodMk hΦ).contDiffOn (fun p hp ↦ hp)
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem qdj {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.q13 Φ t (x + v) = ParameterDeformation.q13 Φ t x + v := by
  apply hb.injective
  change Φ (t, ParameterDeformation.q13 Φ t (x + v)) = Φ (t, ParameterDeformation.q13 Φ t x + v)
  rw [hp]
  exact (Function.invFun_eq (hb.surjective (x + v))).trans
    (congrArg (fun y ↦ y + v) (Function.invFun_eq (hb.surjective x))).symm
theorem qeA {f : E → F} (v : E) (w : F)
    (hp : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv ℝ f (x + v) = fderiv ℝ f x := by
  have he : (fun y ↦ f (y + v)) = fun y ↦ f y + w := funext hp
  calc
    _ = fderiv ℝ (fun y ↦ f (y + v)) x := (fderiv_comp_add_right v).symm
    _ = fderiv ℝ (fun y ↦ f y + w) x := by rw [he]
    _ = _ := fderiv_add_const w
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem qg8 {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.q45 Φ (t, x + v) = ParameterDeformation.q45 Φ (t, x) := by
  change fderiv ℝ (ParameterDeformation.q13 Φ t) (Φ (t, x + v)) = _
  rw [hp]
  exact ParameterDeformation.qeA v v (ParameterDeformation.qdj t hb v hp) _
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem qjc {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.q4I Φ (t, x + v) = ParameterDeformation.q4I Φ (t, x) := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.q13 Φ t)) (Φ (t, x + v)) = _
  rw [hp]
  apply ParameterDeformation.qeA v 0
  intro y
  rw [add_zero]
  exact ParameterDeformation.qeA v v (ParameterDeformation.qdj t hb v hp) y
omit [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem qjd {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) :
    ParameterDeformation.q13 Φ 0 = id := by
  funext x
  change ParameterDeformation.q13 Φ 0 x = x
  have he : Φ (0, ParameterDeformation.q13 Φ 0 x) = x :=
    Function.invFun_eq (show ∃ y, Φ (0, y) = x from ⟨x, hzero x⟩)
  exact (hzero (ParameterDeformation.q13 Φ 0 x)).symm.trans he
omit [NormedSpace ℝ Z] in
theorem qje {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.q45 Φ (0, x) = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (ParameterDeformation.q13 Φ 0) (Φ (0, x)) = _
  rw [ParameterDeformation.qjd hzero, fderiv_id]
omit [NormedSpace ℝ Z] in
theorem qmO {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.q4I Φ (0, x) = 0 := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.q13 Φ 0)) (Φ (0, x)) = 0
  rw [ParameterDeformation.qjd hzero]
  have he : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  rw [he, fderiv_const_apply]
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
open KAK KAM
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6866 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6867 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6868 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6869 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6870 {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (KAK.q2 (F := ℝ) h α) := inferInstance
local instance qq6871 {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (KAK.q2 (F := ℝ) h α) := inferInstance
structure q2U (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) where
  map : Z × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : Z, ‖t‖ < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : Z × E ↦ ParameterDeformation.q13 map p.1 p.2) {p | ‖p.1‖ < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0
def qa7
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : ParameterDeformation.q2U (Z := Z) e b r,
    ∃ U : Z → KAK.q2 (F := ℝ) hΩD α, ContDiffAt ℝ ∞ U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        KAK.q2.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))
omit [Fintype ι] in
theorem qkg (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Function.Injective (KAM.q4J e b) := by
  intro z w h
  apply Subtype.ext
  have he := congrArg (fun x : E ↦ (e x).1) h
  simpa only [KAM.q4J,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply] using he
omit [Fintype ι] in
theorem qce {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → F}
    (hf : q6 e b f) (x : E) (z : Submodule.span ℤ (Set.range b)) :
    f (x + KAM.q4J e b z) = f x := by
  have hshift : x + KAM.q4J e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (q3j e x (z : P)).symm
  rw [hshift,hf x z]
section Geometry
variable [FiniteDimensional ℝ E] [Nontrivial E]
theorem qow
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hr : Continuous r) (hrp : q6 e b r)
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ D : ParameterDeformation.q2U (Z := Z) e b r,
      D.map =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.qvA (KAM.q4J e b)
      (ParameterDeformation.qkg e b) (KAM.qeJ e b)
      r hr (ParameterDeformation.qce e b hrp) ha A
  exact ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),
    (fun t ht x ↦ (hdom t ht x).1),(fun t ht x ↦ (hdom t ht x).2)⟩,hgerm⟩
theorem qox
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hrp : q6 e b r)
    {G : X → E} {P' : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ D : ParameterDeformation.q2U (Z := Z) e b r,
      (fun p : Z × X ↦ D.map (p.1,G p.2)) =ᶠ[𝓝 (0,(0 : X))]
        (fun p ↦ G (p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hlevel',hgerm⟩ :=
    ParameterDeformation.qvJ j (KAM.q4J e b)
      (ParameterDeformation.qkg e b) (KAM.qeJ e b)
      r (ParameterDeformation.qce e b hrp) hG hP hG0 hinv ℓ c hlevel A hA
  refine ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),?_,?_⟩,hgerm⟩
  · intro t ht x
    rw [hlevel' t ht x]
  · intro t ht x
    rw [hlevel' t ht x]
end Geometry
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAF.ParameterDeformation
open KAK KAE
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [CompleteSpace Z] in
theorem q2U.qq5576
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}
    (D : ParameterDeformation.q2U (Z := Z) e b r) {K : Set V} (hK : IsCompact K)
    (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B f : E → ℝ) (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    (hBp : q6 e b (fderiv ℝ (fderiv ℝ B))) (hfp : q6 e b f) :
    ∃ C : KAE.q1l r α {t : Z | ‖t‖ < D.radius} e b,
      (∀ t, ‖t‖ < D.radius → ∀ x, KAK.q1.value (C.jacobian t) x =
        ParameterDeformation.q45 D.map (t,x)) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, KAK.q1.value (C.curvature t) x =
        ParameterDeformation.q4I D.map (t,x)) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, KAK.q1.value (C.background t) x =
        fderiv ℝ (fderiv ℝ B) (D.map (t,x))) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, KAK.q1.value (C.source t) x = f (D.map (t,x))) := by
  have hI : IsOpen {t : Z | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  have hJ := ParameterDeformation.qjb hI D.smooth D.inverse_smooth
  have hT := ParameterDeformation.qmN hI D.smooth D.inverse_smooth
  have hpJ (t : Z) (ht : ‖t‖ < D.radius) :
      q6 e b (fun x ↦ ParameterDeformation.q45 D.map (t,x)) := by
    intro x l
    rw [q3j,add_comm (e.symm ((l:P),0)) x]
    exact ParameterDeformation.qg8 t (D.bijective t ht) _ (D.equivariant t l) x
  have hpT (t : Z) (ht : ‖t‖ < D.radius) :
      q6 e b (fun x ↦ ParameterDeformation.q4I D.map (t,x)) := by
    intro x l
    rw [q3j,add_comm (e.symm ((l:P),0)) x]
    exact ParameterDeformation.qjc t (D.bijective t ht) _ (D.equivariant t l) x
  have hBB : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ (fderiv ℝ B) (D.map p)) :=
    ((hB.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp D.smooth
  exact KAE.qEy e b hK hr hrp hbounded hα hα1 hI
    (ParameterDeformation.q45 D.map) (ParameterDeformation.q4I D.map)
    (fun p ↦ fderiv ℝ (fderiv ℝ B) (D.map p)) (fun p ↦ f (D.map p))
    hJ hT hBB.contDiffOn (hf.comp D.smooth).contDiffOn hpJ hpT
    (fun t _ ↦ KAE.qf0 e b hBp _ (D.equivariant t))
    (fun t _ ↦ KAE.qf0 e b hfp _ (D.equivariant t))
end KAF.ParameterDeformation
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7351 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7352 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7353 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7354 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7355 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7356 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7357 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7358 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
def q1l.q4o (C : q1l r α U e b)
    (J : q1f hΩK α e b) (hα : 0 ≤ α) (p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    KAK.q1 {x | r x ≤ 0} ℝ α :=
  q80 hα (C.background p.1) (C.jacobian p.1)
    (C.curvature p.1) (J.first p.2) (J.second p.2) - C.source p.1
omit [Fintype ι] in
theorem q1l.qvL
    (C : q1l r α U e b) (J : q1f hΩK α e b) (hα : 0 ≤ α) :
    ContDiffOn ℝ ∞ (C.q4o J hα) {p | p.1 ∈ U} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.background p.1) {p | p.1 ∈ U} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.jacobian p.1) {p | p.1 ∈ U} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.curvature p.1) {p | p.1 ∈ U} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hF : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.source p.1) {p | p.1 ∈ U} :=
    C.source_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => J.first p.2) {p | p.1 ∈ U} :=
    (J.first.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => J.second p.2) {p | p.1 ∈ U} :=
    (J.second.contDiff.comp contDiff_snd).contDiffOn
  exact (qKy hα hB₀ hJ hT hp hB).sub hF
theorem q1l.qvP
    (C : q1l r α U e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) {z : Z} (hz : z ∈ U) (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    C.q4o J hα (z,v) ∈ KAK.q7N e b := by
  have hmain := qKA e b hr hα
    (C.background z) (C.jacobian z) (C.curvature z) (J.first v) (J.second v)
    (C.background_periodic z hz) (C.jacobian_periodic z hz)
    (C.curvature_periodic z hz) (J.first_periodic v) (J.second_periodic v)
  exact (KAK.q7N e b).sub_mem hmain (C.source_periodic z hz)
def q1l.q21 (C : q1l r α U e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) : KAK.q2L (K := {x | r x ≤ 0}) (α := α) e b := by
  classical
  exact if hz : p.1 ∈ U then
    ⟨C.q4o J hα p,C.qvP J hr hα hz p.2⟩ else 0
theorem q1l.qbc (C : q1l r α U e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (hp : p.1 ∈ U) :
    (C.q21 J hr hα p).val = C.q4o J hα p := by
  simp only [q1l.q21,dif_pos hp]
theorem q1l.qgN (C : q1l r α U e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (hU : IsOpen U) : ContDiffOn ℝ ∞ (C.q21 J hr hα) {p | p.1 ∈ U} := by
  apply KAO.qKO
    (KAK.q7N (K := {x | r x ≤ 0}) (α := α) e b).subtypeₗᵢ (hU.preimage continuous_fst)
  exact (C.qvL J hα).congr
    (fun p hp => C.qbc J hr hα p hp)
end KAE
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7359 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7360 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7361 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7362 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7363 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7364 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7365 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7366 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
def q1l.q3s (C : q1l r α U e b)
    (J : q1f hΩK α e b) (hα : 0 ≤ α) (p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    KAK.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
  KAK.q1.map (KAF.q1P KAI.q3)
    (C.background p.1 + q7Z hα (C.jacobian p.1)
      (C.curvature p.1) (J.first p.2) (J.second p.2))
omit [Fintype ι] in
theorem q1l.qvM
    (C : q1l r α U e b) (J : q1f hΩK α e b) (hα : 0 ≤ α) :
    ContDiffOn ℝ ∞ (C.q3s J hα) {p | p.1 ∈ U} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.background p.1) {p | p.1 ∈ U} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.jacobian p.1) {p | p.1 ∈ U} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.curvature p.1) {p | p.1 ∈ U} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => J.first p.2) {p | p.1 ∈ U} :=
    (J.first.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => J.second p.2) {p | p.1 ∈ U} :=
    (J.second.contDiff.comp contDiff_snd).contDiffOn
  let L : KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α →L[ℝ]
      KAK.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    KAK.q1.mapCLM (KAF.q1P KAI.q3)
  exact L.contDiff.comp_contDiffOn (hB₀.add (qvH hα hJ hT hp hB))
omit [Fintype ι] in
theorem q1l.qvO
    (C : q1l r α U e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) {z : Z} (hz : z ∈ U) (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    KAF.q6 e b (KAK.qc (KAK.q1.value (C.q3s J hα (z,v)))) := by
  apply qmQ e b hr
  intro x y l hy
  have hBg := q7m e b (C.background z) (C.background_periodic z hz) x y l hy
  have hJ := q7m e b (C.jacobian z) (C.jacobian_periodic z hz) x y l hy
  have hT := q7m e b (C.curvature z) (C.curvature_periodic z hz) x y l hy
  have hp := q7m e b (J.first v) (J.first_periodic v) x y l hy
  have hB := q7m e b (J.second v) (J.second_periodic v) x y l hy
  change KAI.qW KAI.q3 (fun i j =>
    (KAK.q1.value (C.background z) y +
      KAK.q1.value (q7Z hα (C.jacobian z)
        (C.curvature z) (J.first v) (J.second v)) y) (KAF.qd i) (KAF.qd j)) =
    KAI.qW KAI.q3 (fun i j =>
    (KAK.q1.value (C.background z) x +
      KAK.q1.value (q7Z hα (C.jacobian z)
        (C.curvature z) (J.first v) (J.second v)) x) (KAF.qd i) (KAF.qd j))
  congr 1
  funext i j
  simp only [add_apply,qke,hBg,hJ,hT,hp,hB]
end KAE
end
end
section
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace KAE
open KAF KAK KAI KAC
variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local instance qq7367 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7368 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7369 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7370 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7371 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7372 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7373 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7374 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
theorem qq5577 (hα : 0 ≤ α)
    (B₀ : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (J : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α) (T : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (p : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] ℝ) α) (B : KAK.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (u₀ u : (KAF.q0 n 4) → ℝ) (Ψ : (KAF.q0 n 4) → (KAF.q0 n 4)) (x : X) (y z : (KAF.q0 n 4))
    (hu₀ : ContDiffAt ℝ 2 u₀ z) (hu : ContDiffAt ℝ 2 u y)
    (hΨ : ContDiffAt ℝ 2 Ψ z) (hinv : Ψ z = y)
    (hB₀ : KAK.q1.value B₀ x = fderiv ℝ (fderiv ℝ u₀) z)
    (hJ : KAK.q1.value J x = fderiv ℝ Ψ z)
    (hT : KAK.q1.value T x = fderiv ℝ (fderiv ℝ Ψ) z)
    (hp : KAK.q1.value p x = fderiv ℝ u y)
    (hB : KAK.q1.value B x = fderiv ℝ (fderiv ℝ u) y) :
    KAK.q1.value (KAK.q1.map (KAF.q1P KAI.q3)
      (B₀ + q7Z hα J T p B)) x =
      KAF.q4 KAI.q3 (fun z => u₀ z+u (Ψ z)) z := by
  change KAI.qW KAI.q3 (fun i j =>
    (KAK.q1.value B₀ x + KAK.q1.value (q7Z hα J T p B) x)
      (KAF.qd i) (KAF.qd j)) = _
  unfold KAF.q4 KAF.qT
  congr 1
  funext i j
  have hu' : ContDiffAt ℝ 2 u (Ψ z) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun z => u₀ z+u (Ψ z))) z =
      fderiv ℝ (fderiv ℝ u₀) z+fderiv ℝ (fderiv ℝ (fun z => u (Ψ z))) z := by
    simpa only [Function.comp_def] using! qkf hu₀ (hu'.comp z hΨ)
  rw [hadd]
  simp only [add_apply,qke,hB₀,hJ,hT,hp,hB]
  congr 1
  simpa only [hinv] using! (KAD.q8Z hu' hΨ
    (KAF.qd i) (KAF.qd j)).symm
end KAE
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI KAC
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7375 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7376 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7377 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7378 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7379 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7380 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7381 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7382 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
omit [Fintype ι] in
theorem q1l.qoz
    (C : q1l r α U e b) (J : q1f hΩK α e b) (hα : 0 ≤ α)
    (z : Z) (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (B₀ u : (KAF.q0 n 4) → ℝ) (Ψ : (KAF.q0 n 4) → (KAF.q0 n 4)) (x : {x | r x ≤ 0}) (y : (KAF.q0 n 4))
    (hB₀ : ContDiffAt ℝ 2 B₀ y) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : KAK.q1.value (C.background z) x = fderiv ℝ (fderiv ℝ B₀) y)
    (hJ : KAK.q1.value (C.jacobian z) x = fderiv ℝ Ψ y)
    (hK : KAK.q1.value (C.curvature z) x = fderiv ℝ (fderiv ℝ Ψ) y)
    (hD₁ : KAK.q1.value (J.first v) x = fderiv ℝ u x)
    (hD₂ : KAK.q1.value (J.second v) x = fderiv ℝ (fderiv ℝ u) x) :
    KAK.q1.value (C.q3s J hα (z,v)) x =
      KAF.q4 KAI.q3 (fun y => B₀ y + u (Ψ y)) y := by
  exact qq5577 hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v) B₀ u Ψ x x y
    hB₀ hu hi hinv hBg hJ hK hD₁ hD₂
end KAE
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAE
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
theorem qLm
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X)
    (hQ : ContDiffAt ℝ ∞ Q (z₀,v₀)) (hzero : Q (z₀,v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀,v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → X, ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ Q (z,v z) = 0 := by
  let v := hQ.implicitFunction (by simp) hder
  have hv : ContDiffAt ℝ ∞ v z₀ := hQ.contDiffAt_implicitFunction (by simp) hder
  have hv0 : v z₀ = v₀ := hQ.implicitFunction_apply_self (by simp) hder
  have hp : Tendsto (fun z => (z,v z)) (𝓝 z₀) (𝓝 (z₀,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hp hN,hQ.eventually_apply_implicitFunction (by simp) hder] with z hz he
  exact ⟨hz,he.trans hzero⟩
end KAE
end
end
section
open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7383 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7384 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7385 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7386 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
def q1l.q4h (C : q1l r α U e b)
    (J : q1f hΩK α e b) (hα : 0 ≤ α) (p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) : Prop :=
  ∀ x : {x | r x ≤ 0}, ∀ q ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
    0 < (KAF.qC (KAK.q1.value (C.q3s J hα p) x) q).re
omit [CompleteSpace Z] in
theorem q1l.qoA
    (C : q1l r α U e b) (J : q1f hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b))
    (hpos : C.q4h J hα (z₀,v₀)) :
    ∀ᶠ p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) in 𝓝 (z₀,v₀), p.1 ∈ U ∧ C.q4h J hα p := by
  have hopen : IsOpen {p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) | p.1 ∈ U} := hU.preimage continuous_fst
  have hA : ContinuousAt (C.q3s J hα) (z₀,v₀) :=
    ((C.qvM J hα (z₀,v₀) hz₀).contDiffAt
      (hopen.mem_nhds hz₀)).continuousAt
  have hnear : ∀ᶠ p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) in 𝓝 (z₀,v₀), p.1 ∈ U := hopen.mem_nhds hz₀
  have hp := qKN e b hK hr hrp hbounded
    (C.q3s J hα) hA
    (hnear.mono (fun p hp => C.qvO J hrp hα hp p.2)) hpos
  exact hnear.and hp
theorem q1l.qq5578
    (C : q1l r α U e b) (J : q1f hΩK α e b)
    (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b))
    (hzero : C.q21 J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.q21 J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (KAK.q2.qn (hΩK := hΩK) (α := α) e b))).IsInvertible)
    {N : Set (Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b))} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → (KAK.q2.qn (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ C.q21 J hrp hα (z,v z) = 0 := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr continuous_const⟩
  have hopen : IsOpen {p : Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b) | p.1 ∈ U} := hU.preimage continuous_fst
  have hQ := (C.qgN J hrp hα hU (z₀,v₀) hz₀).contDiffAt
    (hopen.mem_nhds hz₀)
  exact qLm (C.q21 J hrp hα) z₀ v₀ hQ hzero hder hN
theorem q1l.qq5579
    (C : q1l r α U e b) (J : q1f hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b))
    (hzero : C.q21 J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.q21 J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (KAK.q2.qn (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.q4h J hα (z₀,v₀)) :
    ∃ v : Z → (KAK.q2.qn (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ C.q21 J hrp hα (z,v z) = 0 ∧
        C.q4h J hα (z,v z) := by
  let N : Set (Z × (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) := {p | p.1 ∈ U ∧ C.q4h J hα p}
  have hN : N ∈ 𝓝 (z₀,v₀) := C.qoA J hK hr hrp hbounded hα hU hz₀ v₀ hpos
  obtain ⟨v,hv,hv0,hev⟩ := C.qq5578 J hr hrp hα hU hz₀ v₀ hzero hder hN
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hev] with z hz
  exact ⟨hz.1.1,hz.2,hz.1.2⟩
end KAE
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF.ParameterDeformation
open KAK KAE KAI KAC
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × q0 n 4 → q0 n 4}
  {B₀ f : q0 n 4 → ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem qbd {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0) (y : (q0 n 4)) :
    r (ParameterDeformation.q13 Φ t y) < 0 ↔ r y < 0 := by
  simpa only [ParameterDeformation.q13, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.q13 Φ t y)).symm
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem qoB {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0) (y : (q0 n 4)) :
    r (ParameterDeformation.q13 Φ t y) ≤ 0 ↔ r y ≤ 0 := by
  simpa only [ParameterDeformation.q13, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.q13 Φ t y)).symm
theorem qvZ
    (hi : ContDiffOn ℝ ∞ (fun p : Z × (q0 n 4) ↦ ParameterDeformation.q13 Φ p.1 p.2) {p | p.1 ∈ U})
    {t : Z} (ht : t ∈ U) : ContDiff ℝ ∞ (ParameterDeformation.q13 Φ t) := by
  apply contDiffOn_univ.mp
  exact hi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ ↦ ht)
local instance qq7387 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7388 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7389 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7390 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
omit [Fintype ι] in
theorem qLn
    (C : KAE.q1l r α U e b) (J : KAE.q1f hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.q13 Φ t))
    (hJ : ∀ x, KAK.q1.value (C.jacobian t) x = ParameterDeformation.q45 Φ (t,x))
    (hT : ∀ x, KAK.q1.value (C.curvature t) x = ParameterDeformation.q4I Φ (t,x))
    (hBg : ∀ x, KAK.q1.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) {x : (q0 n 4)} (hx : r x < 0) :
    KAK.q1.value (C.q3s J hα (t,v)) ⟨x,hx.le⟩ =
      q4 KAI.q3 (KAE.q4X B₀ (ParameterDeformation.q13 Φ t) v) (Φ (t,x)) := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.qoz J hα t v B₀
    (KAK.qc (KAK.q2.value v.val)) (ParameterDeformation.q13 Φ t) ⟨x,hx.le⟩ (Φ (t,x))
    hB.contDiffAt ((KAK.q2.q9D hΩ v.val).contDiffAt (hΩ.mem_nhds hx))
    hi.contDiffAt (Function.leftInverse_invFun hbij.injective x) (hBg _)
    (hJ _) (hT _)
  · rw [J.first_value]
    exact (KAK.q2.q7K hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (KAK.q2.q7K hΩ v.val hx).2.symm
theorem qq5580
    (C : KAE.q1l r α U e b) (J : KAE.q1f hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hrp : q6 e b r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (ht : t ∈ U) (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.q13 Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hJ : ∀ x, KAK.q1.value (C.jacobian t) x = ParameterDeformation.q45 Φ (t,x))
    (hT : ∀ x, KAK.q1.value (C.curvature t) x = ParameterDeformation.q4I Φ (t,x))
    (hBg : ∀ x, KAK.q1.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (hF : ∀ x, KAK.q1.value (C.source t) x = f (Φ (t,x)))
    (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (hzero : C.q21 J hrp hα (t,v) = 0) :
    ∀ y, r y < 0 → KAC.qa n
      (q4 KAI.q3 (KAE.q4X B₀ (ParameterDeformation.q13 Φ t) v) y) = f y := by
  intro y hy
  let x := ParameterDeformation.q13 Φ t y
  have hx : r x < 0 := (ParameterDeformation.qbd hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hfield := ParameterDeformation.qLn C J hα hr hB hbij hi hJ hT hBg v hx
  have hz : C.q4o J hα (t,v) = 0 := by
    rw [← C.qbc J hrp hα (t,v) ht,hzero]
    rfl
  have hv := congrArg (fun A ↦ KAK.q1.value A (⟨x,hx.le⟩ : {x | r x ≤ 0})) hz
  change KAK.q1.value (KAE.q80 hα (C.background t)
    (C.jacobian t) (C.curvature t) (J.first v) (J.second v)) ⟨x,hx.le⟩ -
      KAK.q1.value (C.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [KAE.q80,KAK.qaS] at hv
  change KAC.qa n (KAK.q1.value (C.q3s J hα (t,v))
    ⟨x,hx.le⟩) - KAK.q1.value (C.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [hfield,hF,hxy] at hv
  exact sub_eq_zero.mp hv
omit [Fintype ι] in
theorem qq5581
    (C : KAE.q1l r α U e b) (J : KAE.q1f hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.q13 Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hJ : ∀ x, KAK.q1.value (C.jacobian t) x = ParameterDeformation.q45 Φ (t,x))
    (hT : ∀ x, KAK.q1.value (C.curvature t) x = ParameterDeformation.q4I Φ (t,x))
    (hBg : ∀ x, KAK.q1.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (hpos : C.q4h J hα (t,v)) :
    ∀ y, r y < 0 → (KAC.q8
      (q4 KAI.q3 (KAE.q4X B₀ (ParameterDeformation.q13 Φ t) v) y)).PosDef := by
  intro y hy
  let x := ParameterDeformation.q13 Φ t y
  have hx : r x < 0 := (ParameterDeformation.qbd hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hc := KAE.qvQ hr hB hi
    (fun y hy ↦ (ParameterDeformation.qbd hbij hdom y).mpr hy) v
  have hherm := q4r KAI.q3
    (hc.contDiffAt ((isOpen_lt hr continuous_const).mem_nhds hy))
  apply (qba _ hherm).mpr
  intro z hz
  have hh := ParameterDeformation.qLn C J hα hr hB hbij hi hJ hT hBg v hx
  rw [hxy] at hh
  rw [← hh]
  exact hpos ⟨x,hx.le⟩ z hz
end KAF.ParameterDeformation
end
end
section
noncomputable section
open Set Metric Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF.ParameterDeformation
open KAK KAE KAI KAC
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × q0 n 4 → q0 n 4}
  {B₀ f : q0 n 4 → ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
theorem qq5582
    (hn : 1 ≤ n) (C : KAE.q1l r α U e b)
    (J : KAE.q1f hΩK α e b) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ 2 r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : q6 e b B₀)
    (ψ : (q0 n 4) → ℝ) (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0})
    (hψc : ContinuousOn ψ {x | r x ≤ 0}) (hψp : q6 e b ψ)
    (hψpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψeq : ∀ x, r x < 0 → KAC.qa n (q4 KAI.q3 ψ x) = f x)
    (hbij : ∀ t ∈ U, Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiffOn ℝ ∞ (fun p : Z × (q0 n 4) ↦ ParameterDeformation.q13 Φ p.1 p.2) {p | p.1 ∈ U})
    (hper : ∀ t ∈ U, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hdom : ∀ t ∈ U, ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hclosed : ∀ t ∈ U, ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)
    (hJ : ∀ t ∈ U, ∀ x, KAK.q1.value (C.jacobian t) x = ParameterDeformation.q45 Φ (t,x))
    (hT : ∀ t ∈ U, ∀ x, KAK.q1.value (C.curvature t) x = ParameterDeformation.q4I Φ (t,x))
    (hBg : ∀ t ∈ U, ∀ x, KAK.q1.value (C.background t) x =
      fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (hF : ∀ t ∈ U, ∀ x, KAK.q1.value (C.source t) x = f (Φ (t,x)))
    (hα : 0 ≤ α) (hU : IsOpen U) (h0 : (0 : Z) ∈ U) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b))
    (hzero : C.q21 J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.q21 J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (KAK.q2.qn (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.q4h J hα (0,v₀)) :
    ∃ v : Z → (KAK.q2.qn (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        KAK.q2.value (v t).val x = ψ (Φ (t,x))-B₀ (Φ (t,x)) := by
  obtain ⟨v,hv,hv0,he⟩ := C.qq5579 J hK hr.continuous hrp
    hbounded hα hU h0 v₀ hzero hder hpos
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [he] with t ht
  have hit : ContDiff ℝ 2 (ParameterDeformation.q13 Φ t) :=
    (ParameterDeformation.qvZ hi ht.1).of_le (by simp)
  have hipt := ParameterDeformation.qbd (hbij t ht.1) (hdom t ht.1)
  have hipc := ParameterDeformation.qoB (hbij t ht.1) (hclosed t ht.1)
  have hiv : Function.LeftInverse (ParameterDeformation.q13 Φ t) (fun x ↦ Φ (t,x)) :=
    Function.leftInverse_invFun (hbij t ht.1).injective
  apply KAE.qKR hn e b hK hr hrp hbounded hrpos hB hBp
    hψ hψc hψp hψpos hψbd hit hiv
    (fun x hx ↦ (hclosed t ht.1 x).mpr hx)
    (fun x hx ↦ (hipt x).mpr hx) (fun x hx ↦ (hipc x).mpr hx)
    (fun x hx ↦ le_antisymm ((hipc x).mpr hx.le)
      (not_lt.mp (fun h ↦ (ne_of_lt ((hipt x).mp h)) hx)))
    (fun l x ↦ ParameterDeformation.qdj t (hbij t ht.1) _ (hper t ht.1 l) x) (v t)
  · exact ParameterDeformation.qq5581 C J hα hr.continuous hB (hbij t ht.1) hit
      (hdom t ht.1) (hJ t ht.1) (hT t ht.1) (hBg t ht.1) (v t) ht.2.2
  · intro y hy
    exact (ParameterDeformation.qq5580 C J hα hr.continuous hrp hB ht.1 (hbij t ht.1) hit
      (hdom t ht.1) (hJ t ht.1) (hT t ht.1) (hBg t ht.1) (hF t ht.1) (v t) ht.2.1 y hy).trans
      (hψeq y hy).symm
end KAF.ParameterDeformation
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance jzDualGroup : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance jzDualSpace : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance jzSecondGroup : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance jzSecondSpace : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7391 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7392 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7393 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq7394 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
theorem qLo
    {Y : Type*} [MetricSpace Y] (hα : 0 ≤ α)
    (J : KAK.q1 Y ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (T : KAK.q1 Y ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (p : KAK.q1 Y ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (B : KAK.q1 Y ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (hJ : J = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hT : T = KAK.q1.constant 0) :
    q7Z hα J T p B = B := by
  rw [hJ,hT,qvG]
omit [Fintype ι] in
theorem q1l.qq5583
    (C : q1l r α U e b) (J : q1f hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hK : C.curvature z₀ = KAK.q1.constant 0) (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    C.q3s J hα (z₀,v) =
      KAK.q1.map (KAF.q1P KAI.q3) (C.background z₀ + J.second v) := by
  exact congrArg (fun H => KAK.q1.map (KAF.q1P KAI.q3)
    (C.background z₀ + H))
    (qLo hα _ _ (J.first v) (J.second v) hJ hK)
omit [Fintype ι] in
set_option maxHeartbeats 1200000 in
theorem q1l.qq5584
    (C : q1l r α U e b) (J : q1f hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hK : C.curvature z₀ = KAK.q1.constant 0) (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    C.q4o J hα (z₀,v) =
      KAK.q3z hα n (KAK.q1.map (KAF.q1P KAI.q3)
        (C.background z₀ + J.second v)) - C.source z₀ := by
  exact congrArg (fun H => KAK.q3z hα n
    (KAK.q1.map (KAF.q1P KAI.q3) (C.background z₀ + H)) - C.source z₀)
    (qLo hα _ _ (J.first v) (J.second v) hJ hK)
omit [Fintype ι] in
set_option maxHeartbeats 1200000 in
theorem q1l.qq5585
    (C : q1l r α U e b) (J : q1f hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hK : C.curvature z₀ = KAK.q1.constant 0) (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    C.q4o J hα (z₀,v) =
      KAK.q3z hα n
        ((KAK.q1.mapCLM (KAF.q1P KAI.q3)) (C.background z₀) +
          ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second) v) -
        C.source z₀ := by
  exact (C.qq5584 J hα z₀ hJ hK v).trans
    (congrArg (fun H => KAK.q3z hα n H - C.source z₀)
      ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).map_add _ _))
omit [Fintype ι] in
set_option maxHeartbeats 1200000 in
theorem q1l.qq5586
    (C : q1l r α U e b) (J : q1f hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hK : C.curvature z₀ = KAK.q1.constant 0) (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    HasFDerivAt (fun w => C.q4o J hα (z₀,w))
      ((fderiv ℝ (KAK.q3z hα n)
        ((KAK.q1.mapCLM (KAF.q1P KAI.q3)) (C.background z₀) +
          ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second) v)).comp
        ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second)) v := by
  exact (qKJ hα
    ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second)
    ((KAK.q1.mapCLM (KAF.q1P KAI.q3)) (C.background z₀))
    (C.source z₀) v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun w => C.qq5585 J hα z₀ hJ hK w))
end KAE
end
end
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF.ParameterDeformation
open KAK KAE KAI KAC
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × q0 n 4 → q0 n 4}
  {B₀ : q0 n 4 → ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7395 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7396 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7397 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7398 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7399 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance qq7400 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance qq7401 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance qq7402 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (q0 n 4)) := inferInstance
local instance qq7403 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7404 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7405 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7406 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq7407 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq7408 : AddZeroClass (KAK.q2 (F := ℝ) hΩK α) := inferInstance
omit [Fintype ι] in
theorem qq5587
    (C : KAE.q1l r α U e b) (hΦ : ∀ x, Φ (0,x) = x)
    (hJ : ∀ x, KAK.q1.value (C.jacobian 0) x = ParameterDeformation.q45 Φ (0,x)) :
    C.jacobian 0 = KAK.q1.constant (ContinuousLinearMap.id ℝ (q0 n 4)) := by
  apply KAK.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  rw [hJ,KAK.q1.qj8,ParameterDeformation.qje hΦ]
omit [Fintype ι] in
theorem qq5588
    (C : KAE.q1l r α U e b) (hΦ : ∀ x, Φ (0,x) = x)
    (hT : ∀ x, KAK.q1.value (C.curvature 0) x = ParameterDeformation.q4I Φ (0,x)) :
    C.curvature 0 = KAK.q1.constant 0 := by
  apply KAK.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  rw [hT,KAK.q1.qj8,ParameterDeformation.qmO hΦ]
omit [Fintype ι] in
theorem qq5589
    (C : KAE.q1l r α U e b) (J : KAE.q1f hΩK α e b)
    (hΦ : ∀ x, Φ (0,x) = x) (B : (KAK.q2 (F := ℝ) hΩK α))
    (hB : ∀ x : {x | r x ≤ 0}, KAK.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x)
    (hBg : ∀ x, KAK.q1.value (C.background 0) x = fderiv ℝ (fderiv ℝ B₀) (Φ (0,x)))
    (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) : C.background 0 + J.second v = KAK.q2.q2w (B+v.val) := by
  have hb : C.background 0 = B.val.2.2 := by
    apply KAK.q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    rw [hBg,hΦ]
    exact (hB x).symm
  have hv : J.second v = v.val.val.2.2 :=
    KAK.q1.q2D (J.second_value v)
  change C.background 0 + J.second v = B.val.2.2 + v.val.val.2.2
  exact congrArg₂ (· + ·) hb hv
end KAF.ParameterDeformation
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7409 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7410 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7411 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7412 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq7413 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq7414 : AddZeroClass (KAK.q2 (F := ℝ) hΩK α) := inferInstance
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem q1f.qvR
    (J : q1f hΩK α e b)
    (B : KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (g : (KAK.q2 (F := ℝ) hΩK α)) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (hbase : B + J.second v₀ = KAK.q2.q2w g) :
    (KAK.q1.mapCLM (KAF.q1P KAI.q3)) B +
      ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second) v₀ =
        KAF.qN hΩK α KAI.q3 g := by
  exact (KAK.q1.map_sum_eq (X := ↥{x | r x ≤ 0}) (α := α) (F := KAF.q0 n 4 →L[ℝ] KAF.q0 n 4 →L[ℝ] ℝ) (G := Matrix (Fin n) (Fin n) (Quaternion ℝ)) (KAF.q1P (m := n) KAI.q3)) B (J.second v₀) (KAK.q2.q2w g) hbase
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem q1f.qq5590
    (J : q1f hΩK α e b) (hα : 0 ≤ α)
    (B : KAK.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (g : (KAK.q2 (F := ℝ) hΩK α)) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (hbase : B + J.second v₀ = KAK.q2.q2w g) :
    (fderiv ℝ (KAK.q3z hα n)
      ((KAK.q1.mapCLM (KAF.q1P KAI.q3)) B +
        ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second) v₀)).comp
      ((KAK.q1.mapCLM (KAF.q1P KAI.q3)).comp J.second) =
      ((fderiv ℝ (KAF.q44 hα KAI.q3) g).comp
        (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL) := by
  let pin := (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  have hb := congrArg (fderiv ℝ (KAK.q3z hα n))
    (J.qvR B g v₀ hbase)
  have hm := congrArg (fun T => T.comp pin)
    (qKS hα g)
  have hh := congrArg₂ (fun F L => F.comp L) hb J.qKT.symm
  exact hh.trans ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans hm.symm)
end KAE
end
end
section
noncomputable section
namespace KAE
variable {Z X Y W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem qq5591
    (L : Y →L[ℝ] W) (Q : Z × X → Y) (F : X → W) (M : X →L[ℝ] W)
    (z : Z) (x : X)
    (hQ : DifferentiableAt ℝ Q (z,x)) (hF : HasFDerivAt F M x)
    (he : ∀ y, L (Q (z,y)) = F y) :
    L.comp ((fderiv ℝ Q (z,x)).comp (ContinuousLinearMap.inr ℝ Z X)) = M := by
  have hi : HasFDerivAt (fun y : X => (z,y)) (ContinuousLinearMap.inr ℝ Z X) x := by
    change HasFDerivAt (fun y : X => (z,y))
      ((0 : X →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  have hs := hQ.hasFDerivAt.comp x hi
  have hl := L.hasFDerivAt.comp x hs
  have hfun : (fun y : X => L (Q (z,y))) = F := funext he
  change HasFDerivAt (fun y : X => L (Q (z,y))) _ x at hl
  rw [hfun] at hl
  exact hl.unique hF
end KAE
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAE
open KAF KAK KAI
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7415 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7416 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7417 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7418 : AddZeroClass (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7419 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq7420 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem q1l.qq5592
    (C : q1l r α U e b) (J : q1f hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hK : C.curvature z₀ = KAK.q1.constant 0) (g : (KAK.q2 (F := ℝ) hΩK α)) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.background z₀ + J.second v₀ = KAK.q2.q2w g) :
    HasFDerivAt (fun v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.q4o J hα (z₀,v))
      ((fderiv ℝ (KAF.q44 hα KAI.q3) g).comp
        (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL) v₀ := by
  exact (C.qq5586 J hα z₀ hJ hK v₀).congr_fderiv
    (J.qq5590 hα (C.background z₀) g v₀ hbase)
theorem q1l.qq5593
    (C : q1l r α U e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hK : C.curvature z₀ = KAK.q1.constant 0) (g : (KAK.q2 (F := ℝ) hΩK α)) (v₀ w : (KAK.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.background z₀ + J.second v₀ = KAK.q2.q2w g) :
    (((fderiv ℝ (C.q21 J hr hα) (z₀,v₀)).comp
        (ContinuousLinearMap.inr ℝ Z (KAK.q2.qn (hΩK := hΩK) (α := α) e b))) w).val =
      fderiv ℝ (KAF.q44 hα KAI.q3) g w.val := by
  have hQ : DifferentiableAt ℝ (C.q21 J hr hα) (z₀,v₀) :=
    ((C.qgN J hr hα hU (z₀,v₀) hz₀).contDiffAt
      ((hU.preimage continuous_fst).mem_nhds hz₀)).differentiableAt (by simp)
  have he := qq5591
    (KAK.q7N (K := {x | r x ≤ 0}) (α := α) e b).subtypeL
    (C.q21 J hr hα) (fun v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b) => C.q4o J hα (z₀,v))
    _ z₀ v₀ hQ (C.qq5592 J hα z₀ hJ hK g v₀ hbase)
    (fun v => C.qbc J hr hα (z₀,v) hz₀)
  exact congrArg (fun L => L w) he
theorem q1l.qq5594
    (C : q1l r α U e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hK : C.curvature z₀ = KAK.q1.constant 0)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : KAF.q6 e b (fun x => r x < 0))
    (hKper : KAF.q6 e b (fun x => r x ≤ 0))
    (g : (KAK.q2 (F := ℝ) hΩK α)) (hg : KAF.q6 e b (KAK.qc (KAK.q2.value g)))
    (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (hbase : C.background z₀ + J.second v₀ = KAK.q2.q2w g) :
    (fderiv ℝ (C.q21 J hr hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) =
        fderiv ℝ (KAF.q3J hΩ hclosure hΩper hKper hα KAI.q3 g hg) 0 := by
  ext w : 1
  apply Subtype.ext
  have hleft := C.qq5593 J hr hα hU z₀ hz₀ hJ hK g v₀ w hbase
  have hright := KAF.qgJ
    hΩ hclosure hΩper hKper hα KAI.q3 g hg (0 : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) w
  have heq : g + (0 : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)).val = g := by simp only [ZeroMemClass.coe_zero,add_zero]
  exact hleft.trans ((congrArg
    (fun z : (KAK.q2 (F := ℝ) hΩK α) => fderiv ℝ (KAF.q44 hα KAI.q3) z w.val) heq).symm.trans
      hright.symm)
theorem q1l.qLp
    (C : q1l r α U e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)))
    (hK : C.curvature z₀ = KAK.q1.constant 0)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : KAF.q6 e b (fun x => r x < 0))
    (hKper : KAF.q6 e b (fun x => r x ≤ 0))
    (g : (KAK.q2 (F := ℝ) hΩK α)) (hg : KAF.q6 e b (KAK.qc (KAK.q2.value g)))
    (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (hbase : C.background z₀ + J.second v₀ = KAK.q2.q2w g)
    (hinv : (fderiv ℝ (KAF.q3J hΩ hclosure hΩper hKper hα KAI.q3 g hg) 0).IsInvertible) :
    ((fderiv ℝ (C.q21 J hr hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (KAK.q2.qn (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  rw [C.qq5594 J hr hα hU z₀ hz₀ hJ hK hΩ hclosure hΩper hKper g hg v₀ hbase]
  exact hinv
end KAE
end
end
section
noncomputable section
namespace KAH
open Set Module KAI KAF KAC
open KAE KAK
open scoped ContDiff Matrix.Norms.Elementwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : KAF.q0 m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {r : KAF.q0 m 4 → ℝ} {α : ℝ} {U : Set Z}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance jqDualGroup : NormedAddCommGroup ((KAF.q0 m 4) →L[ℝ] ℝ) := inferInstance
local instance jqDualSpace : NormedSpace ℝ ((KAF.q0 m 4) →L[ℝ] ℝ) := inferInstance
local instance jqSecondGroup : NormedAddCommGroup ((KAF.q0 m 4) →L[ℝ] (KAF.q0 m 4) →L[ℝ] ℝ) := inferInstance
local instance jqSecondSpace : NormedSpace ℝ ((KAF.q0 m 4) →L[ℝ] (KAF.q0 m 4) →L[ℝ] ℝ) := inferInstance
local instance qq7421 : NormedAddCommGroup ((KAF.q0 m 4) →L[ℝ] (KAF.q0 m 4)) := inferInstance
local instance qq7422 : NormedSpace ℝ ((KAF.q0 m 4) →L[ℝ] (KAF.q0 m 4)) := inferInstance
local instance qq7423 : NormedAddCommGroup ((KAF.q0 m 4) →L[ℝ] (KAF.q0 m 4) →L[ℝ] (KAF.q0 m 4)) := inferInstance
local instance qq7424 : NormedSpace ℝ ((KAF.q0 m 4) →L[ℝ] (KAF.q0 m 4) →L[ℝ] (KAF.q0 m 4)) := inferInstance
omit [CompleteSpace Z] [Fintype ι] in
theorem qLq (C : KAE.q1l r α U e b)
    (J : KAE.q1f hΩK α e b) (hα : 0 ≤ α) (z₀ : Z) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (g : (KAK.q2 (F := ℝ) hΩK α))
    (hj : C.jacobian z₀ = KAK.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 m 4)))
    (hk : C.curvature z₀ = KAK.q1.constant 0)
    (hbase : C.background z₀ + J.second v₀ = KAK.q2.q2w g) :
    C.q3s J hα (z₀,v₀) = KAF.qN hΩK α KAI.q3 g := by
  exact (C.qq5583 J hα z₀ hj hk v₀).trans
    (congrArg (KAK.q1.map (KAF.q1P KAI.q3)) hbase)
omit [CompleteSpace Z] [Fintype ι] in
theorem qq5596 (C : KAE.q1l r α U e b)
    (J : KAE.q1f hΩK α e b) (hα : 0 ≤ α) (z : Z) (v : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) :
    C.q4o J hα (z,v) = KAK.q3z hα m (C.q3s J hα (z,v)) - C.source z := rfl
omit [CompleteSpace Z] in
theorem qLr (C : KAE.q1l r α U e b)
    (J : KAE.q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (KAK.q2.qn (hΩK := hΩK) (α := α) e b))
    (heq : ∀ x : {x | r x ≤ 0}, KAC.qa m (KAK.q1.value (C.q3s J hα (z₀,v₀)) x) =
      KAK.q1.value (C.source z₀) x) :
    C.q21 J hr hα (z₀,v₀) = 0 := by
  apply Subtype.ext
  rw [C.qbc J hr hα (z₀,v₀) hz₀,qq5596]
  apply KAK.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  change KAK.q1.value (KAK.q3z hα m (C.q3s J hα (z₀,v₀))) x -
    KAK.q1.value (C.source z₀) x = 0
  rw [KAK.qaS,heq x,sub_self]
end KAH
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF.ParameterDeformation
open KAK KAE KAI KAC
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : q0 n 4 → ℝ} {α : ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq7425 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7426 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7427 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7428 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq7429 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7430 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7431 : Module ℝ (KAK.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq7432 : IsBoundedSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq7433 : ContinuousSMul ℝ (KAK.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq7434 : AddZeroClass (KAK.q2 (F := ℝ) hΩK α) := inferInstance
theorem qq5597
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (B₀ f : (q0 n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hB₀p : q6 e b B₀) (hfp : q6 e b f)
    (B : (KAK.q2 (F := ℝ) hΩK α)) (hBp : q6 e b (KAK.qc (KAK.q2.value B)))
    (hB₂ : ∀ x : {x | r x ≤ 0}, KAK.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (KAK.q2.qn (hΩK := hΩK) (α := α) e b)) (ψ : (q0 n 4) → ℝ) (hψ : ContDiff ℝ 2 ψ) (hψp : q6 e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψ₂ : ∀ x : {x | r x ≤ 0}, KAK.q2.qt (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x)
    (hpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → KAC.qa n (q4 KAI.q3 ψ x) = f x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hinv : (fderiv ℝ (q3J hΩ hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAI.q3 B hBp) u).IsInvertible) :
    ParameterDeformation.qa7 (Z := Z) e b r ψ B₀ hΩK α := by
  obtain ⟨J⟩ := KAE.qvN (by omega) e b hK hr hrp hbounded hreg hΩK hα hα1
  have hgp : q6 e b (KAK.qc (KAK.q2.value (B+u.val))) := by
    change q6 e b (KAK.qc (KAK.q2.value B+KAK.q2.value u.val))
    rw [KAK.qfW]
    exact hBp.add u.property.2
  have hH (x : {x | r x ≤ 0}) :
      KAK.q1.value (qN hΩK α KAI.q3 (B+u.val)) x =
        q4 KAI.q3 ψ x :=
    q7u KAI.q3 (B+u.val) ψ x (hψ₂ x)
  intro D
  obtain ⟨C,hCJ,hCT,hCB,hCF⟩ := D.qq5576 hK hr.continuous hrp hbounded
    hα.le hα1 B₀ f hB₀ hf hB₀p.fderiv.fderiv hfp
  have hI : IsOpen {t : Z | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : Z) ∈ {t | ‖t‖ < D.radius} := by simpa using D.radius_pos
  have hj := ParameterDeformation.qq5587 C D.at_zero (hCJ 0 h0)
  have hk := ParameterDeformation.qq5588 C D.at_zero (hCT 0 h0)
  have hbase := ParameterDeformation.qq5589 C J D.at_zero B hB₂ (hCB 0 h0) u
  have hh := KAH.qLq C J hα.le 0 u (B+u.val) hj hk hbase
  have hzero : C.q21 J hrp hα.le (0,u) = 0 := by
    apply KAH.qLr C J hrp hα.le h0 u
    intro x
    rw [hh,hH x,hCF 0 h0,D.at_zero]
    exact heq x x.property
  have hshift := qKH hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAI.q3
    B (B+u.val) hBp hgp u rfl
  have hder := C.qLp J hrp hα.le hI 0 h0 hj hk hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) (B+u.val) hgp u hbase
    (by rw [hshift]; exact hinv)
  have hpositive : C.q4h J hα.le (0,u) := by
    intro x z hz
    rw [hh,hH x]
    exact (qba _
      (q4r KAI.q3 hψ.contDiffAt)).mp (hpos x x.property) z hz
  obtain ⟨v,hv,hv0,hvalue⟩ := ParameterDeformation.qq5582 hn C J hK
    (hr.of_le (by simp)) hrp hbounded hrpos (hB₀.of_le (by simp)) hB₀p
    ψ hψ.contDiffOn hψ.continuous.continuousOn hψp (fun x hx ↦ hpos x hx.le) hψbd
    (fun x hx ↦ heq x hx.le) D.bijective D.inverse_smooth
    (fun t ht l x ↦ D.equivariant t l x) D.open_domain D.closed_domain
    hCJ hCT hCB hCF hα.le hI h0 u hzero hder hpositive
  let inc : (KAK.q2.qn (hΩK := hΩK) (α := α) e b) →L[ℝ] (KAK.q2 (F := ℝ) hΩK α) := (KAK.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  refine ⟨fun t ↦ inc (v t),?_,hvalue⟩
  exact inc.contDiff.contDiffAt.comp 0 hv
end KAF.ParameterDeformation
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF.ParameterDeformation
open KAK
variable {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem qLs (L : X →L[ℝ] Y) {U : Z → X} {t : Z}
    (hU : ContDiffAt ℝ ∞ U t) (N : ℕ) (v : Fin N → Z) :
    iteratedFDeriv ℝ N (fun s ↦ L (U s)) t v =
      L (iteratedFDeriv ℝ N U t v) := by
  exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) Y ↦ A v)
    (L.iteratedFDeriv_comp_left hU (i := N) (by simp))
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
local instance qq7435 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7436 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7437 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7438 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7439 : NormedAddCommGroup (KAK.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq7440 : NormedSpace ℝ (KAK.q2 (F := ℝ) hΩD α) := inferInstance
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem qq5598 {U : Z → KAK.q2 (F := ℝ) hΩD α}
    {t : Z} (hU : ContDiffAt ℝ ∞ U t) (N : ℕ) (v : Fin N → Z)
    (x : {x | r x ≤ 0}) :
    KAK.q2.value (iteratedFDeriv ℝ N U t v) x =
      iteratedFDeriv ℝ N (fun s ↦ KAK.q2.value (U s) x) t v := by
  exact (ParameterDeformation.qLs (qgL x) hU N v).symm
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem qq5599
    {U : Z → KAK.q2 (F := ℝ) hΩD α} (hU : ContDiffAt ℝ ∞ U 0)
    {S : Set V} (G : V → E) (hG : MapsTo G S {x | r x ≤ 0})
    (f : V → ℝ) (A : Z →L[ℝ] V)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ KAK.q2.value (U t) ⟨G z,hG hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z+A t))
    (N : ℕ) (v : Fin N → Z) :
    ∃ W : KAK.q2 (F := ℝ) hΩD α, ∀ z (hz : z ∈ S),
      KAK.q2.value W ⟨G z,hG hz⟩ =
        iteratedFDeriv ℝ N (fun t : Z ↦ f (z+A t)) 0 v := by
  refine ⟨iteratedFDeriv ℝ N U 0 v,?_⟩
  intro z hz
  rw [ParameterDeformation.qq5598 hU]
  exact congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) ℝ ↦ B v)
    (((he z hz).iteratedFDeriv ℝ N).eq_of_nhds)
omit [Nontrivial E] in
theorem qq5600
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : Z → KAK.q2 (F := ℝ) hΩD α} (hU : ContDiffAt ℝ ∞ U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S)
    (hGS : MapsTo G S {x | r x ≤ 0}) {f : V → ℝ} (A : Z →L[ℝ] V)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ KAK.q2.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z+A t))
    (N : ℕ) (v : Fin N → Z) :
    ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ N (fun t : Z ↦ f (z+A t)) 0 v) S := by
  obtain ⟨W,hW⟩ := ParameterDeformation.qq5599 hU G hGS f A he N v
  exact qvB hr hreg hG hGS W hW
end KAF.ParameterDeformation
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace KAF
namespace ParameterDeformation
variable {Z E F : Type*} [TopologicalSpace Z] [Zero Z] [TopologicalSpace E]
theorem qou
    {f g : Z × E → F} {x : E} (h : f =ᶠ[𝓝 (0, x)] g) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      (fun t : Z ↦ f (t, y)) =ᶠ[𝓝 0] fun t ↦ g (t, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  refine ⟨O, hO, hxO, ?_⟩
  intro y hy
  filter_upwards [hU] with t ht
  exact hUV ⟨ht, hOV hy⟩
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
namespace ParameterDeformation
open KAK
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem qov
    {Φ : Z × E → E} {G : V → E} {S : Set V} (hGS : MapsTo G S K)
    {ψ B : E → ℝ} {U : Z → KAK.q2 (F := ℝ) hΩK α}
    {a : V} (A : Z →L[ℝ] V)
    (hvalue : ∀ᶠ t in 𝓝 (0 : Z), ∀ x : K,
      KAK.q2.value (U t) x = ψ (Φ (t,x)) - B (Φ (t,x)))
    (hflow : (fun p : Z × V ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      (fun p ↦ G (p.2 + A p.1))) :
    ∃ O : Set V, IsOpen O ∧ a ∈ O ∧ ∀ z (hz : z ∈ S ∩ O),
      (fun t ↦ KAK.q2.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
        fun t ↦ ψ (G (z + A t)) - B (G (z + A t)) := by
  obtain ⟨O,hO,ha,hgerm⟩ := ParameterDeformation.qou hflow
  refine ⟨O,hO,ha,?_⟩
  intro z hz
  filter_upwards [hvalue,hgerm z hz.2] with t ht htz
  rw [ht ⟨G z,hGS hz.1⟩]
  change ψ (Φ (t,G z)) - B (Φ (t,G z)) = _
  rw [htz]
end ParameterDeformation
end KAF
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace KAF.ParameterDeformation
open KAK
variable {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq7441 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7442 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7443 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7444 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7445 {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (KAK.q2 (F := ℝ) h α) := inferInstance
local instance qq7446 {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (KAK.q2 (F := ℝ) h α) := inferInstance
theorem qa7.qq5601
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ParameterDeformation.qa7 (Z := Z) e b r ψ B hΩD α)
    (hr : ContDiff ℝ 3 r) (hrp : q6 e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c+ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0)
    {S : Set X} (hGS : MapsTo G S {x | r x ≤ 0}) :
    ∃ O : Set X, IsOpen O ∧ (0 : X) ∈ O ∧
      ∀ (N : ℕ) (v : Fin N → Z), ContDiffOn ℝ 2
        (fun z ↦ iteratedFDeriv ℝ N
          (fun t : Z ↦ ψ (G (z+A t))-B (G (z+A t))) 0 v) (S ∩ O) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.qox j e b r hrp hG hP rfl
    hinv ℓ c hlevel A hA
  obtain ⟨U,hU,he⟩ := hc D
  obtain ⟨O,hO,hzero,hgerm⟩ := ParameterDeformation.qov hGS A he hD
  refine ⟨O,hO,hzero,?_⟩
  intro N v
  exact ParameterDeformation.qq5600 (S := S ∩ O) (G := G)
    (f := fun z ↦ ψ (G z)-B (G z)) hr hreg hU
    (hG.of_le (by simp)).contDiffOn (fun z hz ↦ hGS hz.1) A hgerm N v
theorem qa7.qq5602
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ParameterDeformation.qa7 (Z := E) e b r ψ B hΩD α)
    (hr : Continuous r) (hrp : q6 e b r)
    (hB : ContDiff ℝ ∞ B) {a : E} (ha : r a < 0) :
    ContDiffAt ℝ ∞ ψ a := by
  obtain ⟨D,hD⟩ := ParameterDeformation.qow e b r hr hrp ha
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨U,hU,hvalue⟩ := hc D
  have hgerm : (fun t : E ↦ KAK.q2.value (U t) ⟨a,ha.le⟩) =ᶠ[𝓝 0]
      (fun t ↦ ψ (a+t)-B (a+t)) := by
    have ht : Tendsto (fun t : E ↦ (t,a)) (𝓝 0) (𝓝 (0,a)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hvalue,ht.eventually hD] with t hv hd
    rw [hv ⟨a,ha.le⟩]
    change ψ (D.map (t,a))-B (D.map (t,a)) = _
    rw [hd]
    rfl
  let L : KAK.q2 (F := ℝ) hΩD α →L[ℝ] ℝ := qgL ⟨a,ha.le⟩
  have hs : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)-B (a+t)) 0 :=
    (L.contDiff.contDiffAt.comp 0 hU).congr_of_eventuallyEq hgerm.symm
  have hsum : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)) 0 := by
    have hb : ContDiffAt ℝ ∞ (fun t : E ↦ B (a+t)) 0 :=
      hB.contDiffAt.comp 0 (contDiffAt_const.add contDiffAt_id)
    simpa only [sub_add_cancel] using hs.add hb
  have hsuma : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)) (a-a) := by
    simpa only [sub_self] using hsum
  have ht : ContDiffAt ℝ ∞ (fun x : E ↦ x-a) a := contDiffAt_id.sub contDiffAt_const
  convert (preTransparency := .instances) hsuma.comp a (f := fun x : E ↦ x-a) ht using 1
  ext x
  congr 1
  simp only [← add_sub_assoc, add_sub_cancel_left]
end KAF.ParameterDeformation
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance qq7447 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq7448 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq7449 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq7450 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
def qki (f : E → ℝ) : List E → E → ℝ
  | [] => f
  | v :: vs => qki (q1Q f v) vs
omit [FiniteDimensional ℝ E] in
theorem qq5603 {k : ℕ}
    {F : q2H E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ (k+1) F) (hf : ContDiff ℝ (k+2) f) (v : E) :
    ContDiff ℝ k (qa4 F f v) := by
  exact ((hF.fderiv_right (m := k) (by norm_cast)).comp
    ((qvF hf).comp contDiff_fst.fst)).clm_apply
      ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)
theorem qq5604 (k : ℕ)
    (F : q2H E → ℝ) (hF : ContDiff ℝ (k+1) F)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ}
    (hf : ContDiff ℝ (k+2) f)
    (ht : ∀ vs : List E, vs.length = k+1 → (∀ v ∈ vs, ℓ v = 0) →
      ContDiffOn ℝ 2 (qki f vs) S)
    (he : ∀ x ∈ S, F (q24 f x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F (q24 f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ (k+3) f S := by
  induction k generalizing F f with
  | zero =>
      apply qkd F ℓ ν hν hS
        (k := 1) (by norm_num) hf.contDiffOn (fun x hx ↦ hf.contDiffAt)
      · intro v hv
        exact ht [v] rfl (by simpa using hv)
      · exact fun x hx ↦ hF.contDiffAt
      · exact he
      · exact hell
  | succ k ih =>
      have hf3 : ContDiff ℝ 3 f := hf.of_le (by exact_mod_cast (by omega : 3 ≤ k+1+2))
      have hF2 : ContDiff ℝ 2 F := hF.of_le (by exact_mod_cast (by omega : 2 ≤ k+1+1))
      have ht' (v : E) (hv : ℓ v = 0) :
          ContDiffOn ℝ (k+3) (q1Q f v) S := by
        have hg : ContDiff ℝ (k+2) (q1Q f v) :=
          (hf.fderiv_right (m := k+2) (by norm_cast)).clm_apply contDiff_const
        have hG : ContDiff ℝ (k+1) (qa4 F f v) :=
          qq5603 hF hf v
        apply ih (qa4 F f v) hG hg
        · intro vs hlen hvs
          exact ht (v::vs) (by simp only [List.length_cons,hlen])
            (by intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hv; exact hvs w hw)
        · exact fun x hx ↦ qKw hF2 hf3 hS he v hx
        · intro x hx
          rw [qKx hF2 hf3]
          exact hell x hx
      apply qkd F ℓ ν hν hS
        (k := k+2) (by omega) hf.contDiffOn (fun x hx ↦ hf3.contDiffAt.of_le (by norm_num))
      · exact ht'
      · exact fun x hx ↦ hF.contDiffAt
      · exact he
      · exact hell
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def qch : (vs : List E) → Fin vs.length → E
  | [] => Fin.elim0
  | v :: vs => Fin.snoc (qch vs) v
omit [FiniteDimensional ℝ E] in
theorem qq5605 (vs : List E)
    {f : E → ℝ} (hf : ContDiff ℝ vs.length f) (x : E) :
    qki f vs x =
      iteratedFDeriv ℝ vs.length f x (qch vs) := by
  induction vs generalizing f with
  | nil =>
      exact (iteratedFDeriv_zero_apply _).symm
  | cons v vs ih =>
      have hd : ContDiff ℝ vs.length (fderiv ℝ f) :=
        hf.fderiv_right (m := vs.length)
          (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; exact le_rfl)
      have hg : ContDiff ℝ vs.length (q1Q f v) :=
        hd.clm_apply contDiff_const
      rw [qki, ih hg]
      change iteratedFDeriv ℝ vs.length (q1Q f v) x (qch vs) =
        iteratedFDeriv ℝ (vs.length+1) f x (Fin.snoc (qch vs) v)
      rw [iteratedFDeriv_succ_apply_right]
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact congrArg
        (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin vs.length ↦ E) ℝ ↦
          B (qch vs))
        ((ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
          hd.contDiffAt (i := vs.length) le_rfl)
omit [FiniteDimensional ℝ E] in
theorem qq5606 {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {f : E → ℝ} (hf : ContDiff ℝ N f)
    (A : Z →L[ℝ] E) (x : E) (v : Fin N → Z) :
    iteratedFDeriv ℝ N (fun t : Z ↦ f (x+A t)) 0 v =
      iteratedFDeriv ℝ N f x (fun i ↦ A (v i)) := by
  have hs : ContDiff ℝ N (fun y : E ↦ f (x+y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have he := A.iteratedFDeriv_comp_right hs (0 : Z) (i := N) le_rfl
  have hev := congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) ℝ ↦ B v) he
  simpa only [Function.comp_def, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left, add_zero] using hev
end KAF
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem qq5607 (vs : List E) (i : Fin vs.length) :
    qch vs i ∈ vs := by
  induction vs with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [qch, Fin.snoc_last, List.mem_cons, true_or]
      · simpa only [qch, Fin.snoc_castSucc] using List.mem_cons_of_mem v (ih j)
omit [FiniteDimensional ℝ E] in
theorem qq5608
    (ℓ : E →L[ℝ] ℝ) {S : Set E} {f : E → ℝ} (vs : List E)
    (hf : ContDiff ℝ vs.length f) (hvs : ∀ v ∈ vs, ℓ v = 0)
    (ht : ∀ v : Fin vs.length → ℓ.ker,
      ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ vs.length
        (fun t : ℓ.ker ↦ f (z+(t:E))) 0 v) S) :
    ContDiffOn ℝ 2 (qki f vs) S := by
  let v : Fin vs.length → ℓ.ker := fun i ↦
    ⟨qch vs i, hvs _ (qq5607 vs i)⟩
  apply (ht v).congr
  intro z hz
  have he := qq5606 hf ℓ.ker.subtypeL z v
  exact (qq5605 vs hf z).trans he.symm
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace KAF
variable {m N : ℕ}
theorem qq5609
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {a : (EuclideanSpace ℝ (Fin m))} (ha : ℓ a = 0) {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball a R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall a (R/2)) := by
  have hs : ContDiffOn ℝ N (fun z : (EuclideanSpace ℝ (Fin m)) ↦ f (a+z)) ({x | 0 ≤ ℓ x} ∩ ball 0 R) := by
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    constructor
    · simpa only [Set.mem_ofPred_eq, map_add, ha, zero_add, id_eq] using hz.1
    · simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, id_eq] using hz.2
  obtain ⟨g,hg,he⟩ := KAN.qn4 ℓ ν hν hR _ hs
  refine ⟨fun x ↦ g (x-a), hg.comp (contDiff_id.sub contDiff_const), ?_⟩
  intro x hx
  have hsub : x-a ∈ {z | 0 ≤ ℓ z} ∩ closedBall 0 (R/2) := by
    constructor
    · simpa only [Set.mem_ofPred_eq, map_sub, ha, sub_zero] using hx.1
    · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hx.2
  change g (x-a) = f x
  rw [he hsub]
  simp only [← add_sub_assoc, add_sub_cancel_left]
theorem qq5610
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) {a : (EuclideanSpace ℝ (Fin m))} {R : ℝ} {f g : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (he : EqOn g f ({x | 0 ≤ ℓ x} ∩ ball a R))
    {x : (EuclideanSpace ℝ (Fin m))} (hx : x ∈ {x | 0 ≤ ℓ x} ∩ ball a R)
    (N : ℕ) (v : Fin N → ℓ.ker) :
    iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ g (x+(t:(EuclideanSpace ℝ (Fin m))))) 0 v =
      iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (x+(t:(EuclideanSpace ℝ (Fin m))))) 0 v := by
  have hgerm : (fun t : ℓ.ker ↦ g (x+(t:(EuclideanSpace ℝ (Fin m))))) =ᶠ[𝓝 0]
      (fun t : ℓ.ker ↦ f (x+(t:(EuclideanSpace ℝ (Fin m))))) := by
    have hc : Continuous (fun t : ℓ.ker ↦ x+(t:(EuclideanSpace ℝ (Fin m)))) :=
      continuous_const.add continuous_subtype_val
    have hb : ∀ᶠ t : ℓ.ker in 𝓝 0, x+(t:(EuclideanSpace ℝ (Fin m))) ∈ ball a R := by
      apply hc.continuousAt.eventually_mem
      simpa only [ZeroMemClass.coe_zero, add_zero] using isOpen_ball.mem_nhds hx.2
    filter_upwards [hb] with t ht
    apply he
    refine ⟨?_,ht⟩
    change 0 ≤ ℓ (x+(t:(EuclideanSpace ℝ (Fin m))))
    rw [map_add, show ℓ (t:(EuclideanSpace ℝ (Fin m))) = 0 from t.property, add_zero]
    exact hx.1
  exact congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ ℓ.ker) ℝ ↦ B v)
    ((hgerm.iteratedFDeriv ℝ N).eq_of_nhds)
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
variable {m : ℕ}
local instance qq7451 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7452 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7453 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7454 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem qq5611 (k : ℕ)
    (F : q2H (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ (k+1) F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {a : (EuclideanSpace ℝ (Fin m))} (ha : a ∈ O) (hℓa : ℓ a = 0)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hh : ContDiffOn ℝ (k+2) f ({x | 0 ≤ ℓ x} ∩ O))
    (ht : ∀ v : Fin (k+1) → ℓ.ker, ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ (k+1) (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), F (q24 f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ F (q24 f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffWithinAt ℝ (k+3) f ({x | 0 ≤ ℓ x} ∩ O) a := by
  obtain ⟨R,hR,hRO⟩ := Metric.isOpen_iff.mp hO a ha
  have hRS : {x | 0 ≤ ℓ x} ∩ ball a R ⊆ {x | 0 ≤ ℓ x} ∩ O :=
    fun x hx ↦ ⟨hx.1,hRO hx.2⟩
  obtain ⟨g,hg,hgf⟩ := qq5609 ℓ ν hν hℓa hR f (hh.mono hRS)
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball a (R/2)
  have hTS : T ⊆ {x | 0 ≤ ℓ x} ∩ O := fun x hx ↦
    hRS ⟨hx.1,ball_subset_ball (by linarith) hx.2⟩
  have hT : UniqueDiffOn ℝ T :=
    (KAN.qn3 ℓ ν hν).inter isOpen_ball
  have h0 : EqOn g f T := fun x hx ↦ hgf ⟨hx.1,ball_subset_closedBall hx.2⟩
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by exact_mod_cast (by omega : 2 ≤ k+2))
  have h1 : EqOn (fderiv ℝ g) (fderiv ℝ f) T := qot hT h0
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ hg2.differentiable (by norm_num) x)
  have h2 : EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ f)) T :=
    qot hT h1
      (fun x _ ↦ (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _ ↦ (hg2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
  have hjet (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ T) : q24 g x = q24 f x := by
    simp only [q24,h1 hx,h2 hx]
  have htensor (v : Fin (k+1) → ℓ.ker) : ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ (k+1) (fun t : ℓ.ker ↦ g (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v) T := by
    apply ((ht v).mono hTS).congr
    intro z hz
    exact qq5610 ℓ h0 hz (k+1) v
  have hgup : ContDiffOn ℝ (k+3) g T := by
    apply qq5604 k F hF ℓ ν hν hT hg
    · intro vs hlen hvs
      apply qq5608 ℓ vs
        (hg.of_le (by rw [hlen]; exact_mod_cast (by omega : k+1 ≤ k+2))) hvs
      intro v
      have hall : ∀ (N : ℕ), N = k+1 → ∀ w : Fin N → ℓ.ker,
          ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ N
            (fun t : ℓ.ker ↦ g (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 w) T := by
        intro N hN
        subst N
        exact htensor
      exact hall vs.length hlen v
    · exact fun x hx ↦ by rw [hjet x hx]; exact he x (hTS hx)
    · exact fun x hx ↦ by rw [hjet x hx]; exact hell x (hTS hx)
  have haT : a ∈ T := ⟨by simp only [Set.mem_ofPred_eq,hℓa,le_refl],mem_ball_self (half_pos hR)⟩
  have hfup : ContDiffWithinAt ℝ (k+3) f T a :=
    (hgup a haT).congr (fun x hx ↦ (h0 hx).symm) (h0 haT).symm
  apply hfup.mono_of_mem_nhdsWithin
  have hhalf : {x | 0 ≤ ℓ x} ∈ 𝓝[{x | 0 ≤ ℓ x} ∩ O] a :=
    Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left
  exact Filter.inter_mem hhalf (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hR)))
end KAF
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace KAF
variable {m : ℕ}
local instance qq7455 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7456 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7457 : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance qq7458 : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem qLt
    (F : q2H (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ ∞ F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), F (q24 f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ F (q24 f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  have hall : ∀ k : ℕ, ContDiffOn ℝ (k+2) f ({x | 0 ≤ ℓ x} ∩ O) := by
    intro k
    induction k with
    | zero => exact hf.contDiffOn
    | succ k ih =>
        intro x hx
        by_cases hx0 : ℓ x = 0
        · have h := qq5611 k F (hF.of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞)+1 ≤ ⊤ from le_top)))
            ℓ ν hν hO hx.2 hx0 hf ih (ht (k+1)) he hell
          convert (preTransparency := .instances) h using 1 ; norm_num [Nat.succ_eq_add_one, add_assoc]
        · have hpos : 0 < ℓ x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          exact ((hi x hx.2 hpos).of_le (WithTop.coe_le_coe.mpr (show ((k+1:ℕ) : ℕ∞)+2 ≤ ⊤ from le_top))).contDiffWithinAt
  rw [contDiffOn_infty]
  intro N
  exact (hall N).of_le (by exact_mod_cast (by omega : N ≤ N+2))
end KAF
end
end
section
noncomputable section
open Polynomial
open scoped BigOperators
namespace KAM
def q83 (n : ℕ) (j : Fin (n+1)) : ℝ := -((j.val : ℝ)+1)
def qf3 (n : ℕ) (j : Fin (n+1)) : ℝ :=
  (Lagrange.basis Finset.univ (q83 n) j).coeff n
theorem qLu (n : ℕ) (j : Fin (n+1)) : q83 n j < 0 := by
  dsimp [q83]
  linarith [Nat.cast_nonneg (α := ℝ) j.val]
theorem qq5612 (n : ℕ) (j : Fin (n+1)) : 1 ≤ |q83 n j| := by
  rw [abs_of_neg (qLu n j)]
  dsimp [q83]
  linarith [Nat.cast_nonneg (α := ℝ) j.val]
theorem qq5613 (n : ℕ) : Function.Injective (q83 n) := by
  intro i j hij
  apply Fin.ext
  dsimp [q83] at hij
  have h : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast h
theorem qq5614 (n q : ℕ) (hq : q ≤ n) :
    (∑ j : Fin (n+1), qf3 n j * q83 n j ^ q) =
      if q=n then 1 else 0 := by
  have hinj : Set.InjOn (q83 n) (Finset.univ : Finset (Fin (n+1))) :=
    (qq5613 n).injOn
  have hdeg : ((X : ℝ[X])^q).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Polynomial.degree_X_pow]
    simpa using (show (q : WithBot ℕ) < n+1 by exact_mod_cast (Nat.lt_succ_of_le hq))
  have he := congrArg (fun p : ℝ[X] => p.coeff n) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_pow, Polynomial.eval_X] at he
  simpa [qf3, Polynomial.coeff_X_pow, eq_comm, mul_comm] using he.symm
def qdN (n : ℕ) (R : ℝ) (j : Fin (n+1)) : ℝ := R*q83 n j
def qf4 (n : ℕ) (c R : ℝ) (j : Fin (n+1)) : ℝ :=
  c / R^n * qf3 n j
theorem qq5615 (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : R ≠ 0) :
    (∑ j : Fin (n+1), qf4 n c R j * qdN n R j ^ q) =
      if q=n then c else 0 := by
  simp only [qf4, qdN, mul_pow]
  have he : (∑ j : Fin (n+1), c/R^n*qf3 n j*(R^q*q83 n j^q)) =
      (c/R^n*R^q) * ∑ j : Fin (n+1), qf3 n j*q83 n j^q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,qq5614 n q hq]
  by_cases hqn : q=n
  · simp only [hqn,ite_true,mul_one]
    field_simp
  · simp [hqn]
theorem qq5616 (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : 0 < R) :
    (∑ j : Fin (n+1), |qf4 n c R j| * |qdN n R j| ^ q) =
      (|c| * ∑ j : Fin (n+1), |qf3 n j| * |q83 n j| ^ q) /
        R^(n-q) := by
  simp only [qf4, qdN, abs_mul, abs_div, abs_pow,
    abs_of_pos hR]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hn : R^n = R^q * R^(n-q) := by rw [← pow_add, Nat.add_sub_of_le hq]
  rw [hn]
  field_simp
  simp only [mul_pow]
  ring
theorem qw0 (n : ℕ) (c ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ q : ℕ, q < n →
      (∑ j : Fin (n+1), |qf4 n c R j| *
        |qdN n R j| ^ q) ≤ ε := by
  open Filter in
  have he : ∀ q : Fin n, ∀ᶠ R : ℝ in atTop,
      (∑ j : Fin (n+1), |qf4 n c R j| *
        |qdN n R j| ^ (q:ℕ)) ≤ ε := by
    intro q
    have ht : Tendsto (fun R : ℝ =>
        (|c| * ∑ j : Fin (n+1), |qf3 n j| *
          |q83 n j|^(q:ℕ)) / R^(n-(q:ℕ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℝ)] with R he hR
    rw [qq5616 n q q.isLt.le c R hR]
    exact he.le
  open Filter in
  obtain ⟨R, hR, h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Filter.eventually_all.2 he)).exists
  exact ⟨R,hR,fun q hq => h ⟨q,hq⟩⟩
end KAM
end
end
section
noncomputable section
open scoped BigOperators
open Filter
namespace KAM
def qoK (n : ℕ) (c : ℝ) : ℝ :=
  (qw0 n c ((1/2:ℝ)^n) (by positivity)).choose
theorem qLv (n : ℕ) (c : ℝ) : 1 ≤ qoK n c :=
  (qw0 n c ((1/2:ℝ)^n) (by positivity)).choose_spec.1
def qoL (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  qf4 n c (qoK n c) j
def qkj (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  qdN n (qoK n c) j
def qkk (n : ℕ) (c : ℝ) (q : ℕ) : ℝ :=
  ∑ j : Fin (n+1), qoL n c j * qkj n c j ^ q
theorem qLw (n : ℕ) (c : ℝ) (q : ℕ) (hq : q ≤ n) :
    qkk n c q = if q=n then c else 0 :=
  qq5615 n q hq c (qoK n c)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (qLv n c)))
theorem qq5617 (n : ℕ) (c : ℝ) (q : ℕ) (hq : q < n) :
    (∑ j : Fin (n+1), |qoL n c j| * |qkj n c j| ^ q) ≤ (1/2:ℝ)^n :=
  (qw0 n c ((1/2:ℝ)^n) (by positivity)).choose_spec.2 q hq
def q84 : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, q => q84 n q - qkk n (q84 n n) q
theorem qq5618 (n q : ℕ) (hq : q < n) : q84 n q = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [q84]
    rw [qLw n _ q (by omega)]
    by_cases h : q=n
    · simp [h]
    · rw [if_neg h, ih (by omega), sub_zero]
def q4Z (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  qoL i.1 (q84 i.1 i.1) i.2
def q2N (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  qkj i.1 (q84 i.1 i.1) i.2
theorem qw1 (i : Σ n : ℕ, Fin (n+1)) : q2N i ≤ -1 := by
  have hR := qLv i.1 (q84 i.1 i.1)
  have hd := qq5612 i.1 i.2
  rw [abs_of_neg (qLu i.1 i.2)] at hd
  dsimp [q2N,qkj,qdN]
  nlinarith
theorem qq5619 (q : ℕ) :
    Summable (fun n : ℕ => ∑ j : Fin (n+1),
      |qoL n (q84 n n) j| * |qkj n (q84 n n) j|^q) := by
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖ < 1 by norm_num))
  filter_upwards [eventually_gt_atTop q] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
  exact qq5617 n _ q hn
theorem qw2 (q : ℕ) :
    Summable (fun i : Σ n : ℕ, Fin (n+1) => |q4Z i| * |q2N i|^q) := by
  apply (summable_sigma_of_nonneg (fun i => by positivity)).2
  constructor
  · intro n
    exact Summable.of_finite
  · simpa only [tsum_fintype,q4Z,q2N] using qq5619 q
theorem qq5620 (N q : ℕ) :
    (∑ n ∈ Finset.range N, qkk n (q84 n n) q) = 1-q84 N q := by
  induction N with
  | zero => simp [q84]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [q84]
    ring
theorem qw3 (q : ℕ) :
    Summable (fun i : Σ n : ℕ, Fin (n+1) => q4Z i * q2N i^q) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs,abs_mul,abs_pow] using qw2 q
theorem qq5621 (q : ℕ) :
    (∑' i : Σ n : ℕ, Fin (n+1), q4Z i * q2N i^q) = 1 := by
  rw [(qw3 q).tsum_sigma]
  have he : (fun n : ℕ => ∑' j : Fin (n+1), q4Z ⟨n,j⟩ * q2N ⟨n,j⟩^q) =
      fun n => qkk n (q84 n n) q := by
    funext n
    simp only [tsum_fintype,q4Z,q2N,qkk]
  rw [he, tsum_eq_sum (s := Finset.range (q+1))]
  · rw [qq5620, qq5618 (q+1) q (by omega),sub_zero]
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [qLw n _ q (by omega), if_neg (by omega)]
end KAM
end
end
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace KAM
open KAN
abbrev qa8 := Σ n : ℕ, Fin (n+1)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
def q8t (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑' i : qa8, q4Z i • f (KAN.q3B ℓ ν (q2N i) x)
theorem qLx (ℓ : E →L[ℝ] ℝ) (ν : E) (i : qa8) :
    ‖KAN.q3B ℓ ν (q2N i)‖ ≤
      (‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖) * |q2N i| := by
  have hi : 1 ≤ |q2N i| := by
    rw [abs_of_nonpos ((qw1 i).trans (by norm_num))]
    linarith [qw1 i]
  calc
    _ ≤ ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ +
      ‖q2N i • ℓ.smulRight ν‖ := norm_add_le _ _
    _ = ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ +
      |q2N i| * ‖ℓ.smulRight ν‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν)]
theorem qq5622 (ℓ : E →L[ℝ] ℝ) (ν : E) (q : ℕ)
    (A : qa8 → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ i, ‖A i‖ ≤ B) :
    Summable (fun i => q4Z i • (A i).compContinuousLinearMap
      (fun _ => KAN.q3B ℓ ν (q2N i))) := by
  let C := ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply Summable.of_norm_bounded ((qw2 q).mul_left (B*C^q))
  intro i
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |q4Z i| * (‖A i‖ * ‖KAN.q3B ℓ ν (q2N i)‖^q) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using (A i).norm_compContinuousLinearMap_le
        (fun _ : Fin q => KAN.q3B ℓ ν (q2N i))
    _ ≤ |q4Z i| * (B * (C * |q2N i|)^q) := by
      gcongr
      · exact hA i
      · exact qLx ℓ ν i
    _ = _ := by rw [mul_pow]; ring
omit [CompleteSpace F] in
theorem qq5623 {q : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F) (t v : Fin q → E) :
    (∑' i : qa8, q4Z i •
      A (fun j => t j + q2N i • v j)) = A (fun j => t j + v j) := by
  classical
  have hexpand (a : ℝ) : A (fun i => t i + a • v i) =
      ∑ s : Finset (Fin q), a ^ s.card • A (s.piecewise v t) := by
    have he : (fun i => t i + a • v i) = (fun i => a • v i) + t := by
      funext i
      simp only [Pi.add_apply, add_comm]
    rw [he,A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact KAN.qF6 A t v s a
  simp_rw [hexpand,Finset.smul_sum,smul_smul]
  rw [Summable.tsum_finsetSum]
  · simp_rw [(qw3 _).tsum_smul_const, qq5621, one_smul]
    have he : (fun i => t i+v i) = v+t := by funext i; simp [add_comm]
    rw [he,A.map_add_univ]
  · intro s _
    exact (qw3 s.card).smul_const _
theorem qq5624 {q : ℕ} (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F) :
    (∑' i : qa8, q4Z i • A.compContinuousLinearMap
      (fun _ => KAN.q3B ℓ ν (q2N i))) = A := by
  ext v
  rw [ContinuousMultilinearMap.tsum_eval
    (qq5622 ℓ ν q (fun _ => A) ‖A‖ (norm_nonneg _) (fun _ => le_rfl))]
  simp only [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,KAN.qtj]
  have h := qq5623 A.toMultilinearMap
    (fun i => v i - ℓ (v i) • ν) (fun i => ℓ (v i) • ν)
  have heval (w : Fin q → E) : A.toMultilinearMap w = A w := rfl
  simpa only [heval,sub_add_cancel] using h
end KAM
end
end
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace KAM
open KAN KAE
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem qLy {N q : ℕ} (hq : q ≤ N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (i : qa8) (x : E) :
    iteratedFDeriv ℝ q (fun y => q4Z i • f (KAN.q3B ℓ ν (q2N i) y)) x =
      q4Z i • (iteratedFDeriv ℝ q f (KAN.q3B ℓ ν (q2N i) x)).compContinuousLinearMap
        (fun _ => KAN.q3B ℓ ν (q2N i)) := by
  have hc : ContDiff ℝ q (fun y => f (KAN.q3B ℓ ν (q2N i) y)) :=
    (hf.of_le (by exact_mod_cast hq)).comp (KAN.q3B ℓ ν (q2N i)).contDiff
  rw [iteratedFDeriv_const_smul_apply' (a := q4Z i) hc.contDiffAt]
  exact congrArg (fun A => q4Z i • A)
    ((KAN.q3B ℓ ν (q2N i)).iteratedFDeriv_comp_right hf x (by exact_mod_cast hq))
omit [CompleteSpace F] in
theorem qq5625 {N q : ℕ} (hq : q ≤ N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B)
    (i : qa8) (x : E) :
    ‖iteratedFDeriv ℝ q (fun y => q4Z i • f (KAN.q3B ℓ ν (q2N i) y)) x‖ ≤
      (B*(‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖)^q) *
        (|q4Z i| * |q2N i|^q) := by
  rw [qLy hq ℓ ν hf i x,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |q4Z i| * (‖iteratedFDeriv ℝ q f (KAN.q3B ℓ ν (q2N i) x)‖ *
        ‖KAN.q3B ℓ ν (q2N i)‖^q) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using (iteratedFDeriv ℝ q f (KAN.q3B ℓ ν (q2N i) x)).norm_compContinuousLinearMap_le
        (fun _ : Fin q => KAN.q3B ℓ ν (q2N i))
    _ ≤ |q4Z i| * (B *
        ((‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖) * |q2N i|)^q) := by
      gcongr
      · exact hb _
      · exact qLx ℓ ν i
    _ = _ := by rw [mul_pow]; ring
theorem qq5626 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℕ → ℝ) (hB : ∀ q ≤ N, 0 ≤ B q)
    (hb : ∀ q ≤ N, ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B q) :
    ContDiff ℝ N (q8t ℓ ν f) ∧
      ∀ q ≤ N, ∀ x,
        iteratedFDeriv ℝ q (q8t ℓ ν f) x =
          ∑' i : qa8, q4Z i •
            (iteratedFDeriv ℝ q f (KAN.q3B ℓ ν (q2N i) x)).compContinuousLinearMap
              (fun _ => KAN.q3B ℓ ν (q2N i)) := by
  let v (q : ℕ) (i : qa8) :=
    (B q*(‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖)^q) *
      (|q4Z i| * |q2N i|^q)
  have hv (q : ℕ) (_ : (q : ℕ∞) ≤ N) : Summable (v q) :=
    (qw2 q).mul_left _
  have hs (i : qa8) : ContDiff ℝ N
      (fun y => q4Z i • f (KAN.q3B ℓ ν (q2N i) y)) :=
    (hf.comp (KAN.q3B ℓ ν (q2N i)).contDiff).const_smul _
  have hd (q : ℕ) (i : qa8) (x : E) (hq : (q : ℕ∞) ≤ N) :
      ‖iteratedFDeriv ℝ q (fun y => q4Z i • f (KAN.q3B ℓ ν (q2N i) y)) x‖ ≤ v q i := by
    have hqn : q ≤ N := by exact_mod_cast hq
    exact qq5625 hqn ℓ ν hf (B q) (hB q hqn) (hb q hqn) i x
  constructor
  · exact contDiff_tsum (N := (N : ℕ∞)) hs hv hd
  · intro q hq x
    unfold q8t
    rw [iteratedFDeriv_tsum_apply (N := (N : ℕ∞)) hs hv hd (by exact_mod_cast hq)]
    apply tsum_congr
    intro i
    exact qLy hq ℓ ν hf i x
theorem qq5627 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℕ → ℝ) (hB : ∀ q ≤ N, 0 ≤ B q)
    (hb : ∀ q ≤ N, ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B q) :
    ContDiff ℝ N (KAE.q3b ℓ f (q8t ℓ ν f)) := by
  obtain ⟨hs,hjet⟩ := qq5626 ℓ ν hf B hB hb
  apply HasFTaylorSeriesUpTo.contDiff
  apply KAN.qF4 ℓ ℓ.continuous f (q8t ℓ ν f)
    (ftaylorSeries ℝ f) (ftaylorSeries ℝ (q8t ℓ ν f))
    (hf.ftaylorSeries.hasFTaylorSeriesUpToOn _) (hs.ftaylorSeries.hasFTaylorSeriesUpToOn _)
  intro q hq x hx
  change iteratedFDeriv ℝ q f x = iteratedFDeriv ℝ q (q8t ℓ ν f) x
  rw [hjet q hq x]
  simp_rw [KAN.qF8 ℓ ν _ hx]
  exact (qq5624 ℓ ν (iteratedFDeriv ℝ q f x)).symm
theorem qq5628 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (hc : HasCompactSupport f) : ContDiff ℝ N (KAE.q3b ℓ f (q8t ℓ ν f)) := by
  have hb (q : ℕ) (hq : q ≤ N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hf.continuous_iteratedFDeriv (by exact_mod_cast hq)).bounded_above_of_compact_support
      (hc.iteratedFDeriv q)
    exact ⟨max 0 B,le_max_left _ _,fun x => (hB x).trans (le_max_right _ _)⟩
  choose B hB0 hB using hb
  let C (q : ℕ) := if hq : q ≤ N then B q hq else 0
  apply qq5627 ℓ ν hf C
  · intro q hq
    simpa only [C,dif_pos hq] using hB0 q hq
  · intro q hq x
    simpa only [C,dif_pos hq] using hB q hq x
end KAM
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace KAM
open KAN KAE
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem qq5629 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) (hc : HasCompactSupport f) :
    ∃ g : E → F, ContDiff ℝ N g ∧ HasCompactSupport g ∧ EqOn g f {x | 0 ≤ ℓ x} := by
  obtain ⟨g,hg,heq⟩ := KAN.qF9 ℓ ν hν f hf
  obtain ⟨R,hR,hbound⟩ := hc.isBounded.exists_pos_norm_le
  let θ : ContDiffBump (0:E) := ⟨R,R+1,hR,by linarith⟩
  refine ⟨fun x => θ x • g x, θ.contDiff.smul hg, θ.hasCompactSupport.smul_right, ?_⟩
  intro x hx
  dsimp only
  rw [heq hx]
  by_cases hfx : f x = 0
  · simp [hfx]
  · rw [θ.one_of_mem_closedBall]
    · simp
    · change dist x 0 ≤ R
      rw [dist_zero_right]
      exact hbound x (subset_tsupport _ (Function.mem_support.mpr hfx))
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem qq5630 (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f g : E → F) (heq : EqOn f g {x | 0 ≤ ℓ x}) :
    KAE.q3b ℓ f (q8t ℓ ν f) = KAE.q3b ℓ g (q8t ℓ ν g) := by
  funext x
  by_cases hx : 0 ≤ ℓ x
  · simp only [KAE.q3b,if_pos hx,heq hx]
  · simp only [KAE.q3b,if_neg hx,q8t]
    apply tsum_congr
    intro i
    rw [heq]
    rw [Set.mem_ofPred_eq,KAN.qF7 ℓ ν hν]
    exact mul_nonneg_of_nonpos_of_nonpos ((qw1 i).trans (by norm_num))
      (le_of_not_ge hx)
omit [FiniteDimensional ℝ E] in
theorem qq5631
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ∀ N : ℕ, ∃ g : E → F,
      ContDiff ℝ N g ∧ HasCompactSupport g ∧ EqOn g f {x | 0 ≤ ℓ x}) :
    ContDiff ℝ ∞ (KAE.q3b ℓ f (q8t ℓ ν f)) := by
  rw [contDiff_infty]
  intro N
  obtain ⟨g,hg,hgc,hgf⟩ := hf N
  rw [qq5630 ℓ ν hν f g hgf.symm]
  exact qq5628 ℓ ν hg hgc
theorem qq5632
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f {x | 0 ≤ ℓ x}) (hc : HasCompactSupport f) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f {x | 0 ≤ ℓ x} := by
  refine ⟨KAE.q3b ℓ f (q8t ℓ ν f), ?_, ?_⟩
  · apply qq5631 ℓ ν hν f
    intro N
    exact qq5629 ℓ ν hν f
      (hf.of_le (by exact_mod_cast (show (N:ℕ∞) ≤ ⊤ from le_top))) hc
  · intro x hx
    exact if_pos hx
theorem qLz
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (R : ℝ) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R ∩ {x | 0 ≤ ℓ x})) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      EqOn g f (ball 0 (R/4) ∩ {x | 0 ≤ ℓ x}) := by
  let η : ContDiffBump (0:E) := ⟨R/4,R/2,by positivity,by linarith⟩
  have hs : tsupport (η : E → ℝ) ⊆ ball 0 R := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [η]; linarith)
  have hlocal : ContDiffOn ℝ ∞ (fun x => η x • f x) {x | 0 ≤ ℓ x} := by
    rw [contDiffOn_infty]
    intro N
    have hfn : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball 0 R) := by
      simpa only [inter_comm] using
        (hf.of_le (show (N:ℕ∞ω) ≤ ∞ by exact_mod_cast (show (N:ℕ∞) ≤ ⊤ from le_top)))
    exact KAN.qFa isOpen_ball f hfn (η : E → ℝ) η.contDiff hs
  obtain ⟨g,hg,heq⟩ := qq5632 ℓ ν hν
    (fun x => η x • f x) hlocal η.hasCompactSupport.smul_right
  refine ⟨g,hg,?_⟩
  intro x hx
  rw [heq hx.2]
  dsimp only
  rw [η.one_of_mem_closedBall (ball_subset_closedBall hx.1),one_smul]
end KAM
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAI KAC
variable {m n : ℕ}
local instance qq7459 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance qq7460 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance qq7461 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance qq7462 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem qq5633
    {ψ B : (q0 n 4) → ℝ} {G : (EuclideanSpace ℝ (Fin m)) → (q0 n 4)} {P : (q0 n 4) → (EuclideanSpace ℝ (Fin m))} {x : (EuclideanSpace ℝ (Fin m))}
    (hψ : ContDiffAt ℝ 2 ψ (G x)) (hB : ContDiffAt ℝ 2 B (G x))
    (hG : ContDiffAt ℝ 2 G x) (hP : ContDiffAt ℝ 2 P (G x))
    (hPG : P (G x) = x) (hGP : (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id) :
    q2T (fderiv ℝ (fderiv ℝ B) (G x))
      (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x))
      (fderiv ℝ (fun z ↦ ψ (G z) - B (G z)) x)
      (fderiv ℝ (fderiv ℝ (fun z ↦ ψ (G z) - B (G z))) x) =
      q4 KAI.q3 ψ (G x) := by
  have hf : ContDiffAt ℝ 2 (fun z ↦ ψ (G z) - B (G z)) (P (G x)) := by
    rw [hPG]
    exact (hψ.comp x hG).sub (hB.comp x hG)
  have hm := qKC hB hf hP
  rw [hPG] at hm
  refine hm.trans (q40 KAI.q3 ?_)
  filter_upwards [hGP] with y hy
  simp only [hy,id_eq]
  ring
theorem qq5634
    (Bg : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) (J : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (T : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (load : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (honto : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), Function.Surjective (J x))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      (KAC.q8 (q2T (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      KAC.qa n (q2T (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x)) = load x) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  have hF := qKB hBg hJ hT hl
  apply qLt
    (qcc Bg J T load) hF ℓ ν hν hO hf hi ht
  · intro x hx
    exact sub_eq_zero.mpr (he x hx)
  · intro x hx
    have hℓ : ℓ ≠ 0 := by
      intro hz
      simp [hz] at hν
    exact (qvI (q24 f x) ℓ hℓ (honto x hx)
      (hpos x hx) (hF.differentiable (by simp) _)).ne'
theorem qq5635
    {ψ B : (q0 n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (q0 n 4)) (P : (q0 n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ ψ (G x))
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N
        (fun t : ℓ.ker ↦ ψ (G (z+(t:(EuclideanSpace ℝ (Fin m))))) - B (G (z+(t:(EuclideanSpace ℝ (Fin m)))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      (KAC.q8 (q4 KAI.q3 ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      KAC.qa n (q4 KAI.q3 ψ (G x)) = load (G x)) :
    ContDiffOn ℝ ∞ (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ O) := by
  let f : (EuclideanSpace ℝ (Fin m)) → ℝ := fun z ↦ ψ (G z) - B (G z)
  let Bg : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ := fun x ↦ fderiv ℝ (fderiv ℝ B) (G x)
  let J : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ P (G x)
  let T : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ (fderiv ℝ P) (G x)
  have hBg : ContDiff ℝ ∞ Bg :=
    ((hB.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hG
  have hJ : ContDiff ℝ ∞ J := (hP.fderiv_right (m := ∞) (by simp)).comp hG
  have hT : ContDiff ℝ ∞ T :=
    ((hP.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hG
  have hm (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ ℓ x} ∩ O)) :
      q2T (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x) = q4 KAI.q3 ψ (G x) :=
    qq5633 hψ.contDiffAt
      (hB.contDiffAt.of_le (by simp)) (hG.contDiffAt.of_le (by simp))
      (hP.contDiffAt.of_le (by simp)) (hPG x hx).eq_of_nhds (hGP x hx)
  have hf : ContDiff ℝ 2 f :=
    (hψ.comp (hG.of_le (by simp))).sub ((hB.comp hG).of_le (by simp))
  have hs : ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
    apply qq5634 Bg J T (load ∘ G) hBg hJ hT (hl.comp hG)
      ℓ ν hν hO hf
    · intro x hx hp
      exact ((hi x hx hp).comp x hG.contDiffAt).sub (hB.comp hG).contDiffAt
    · exact ht
    · intro x hx
      exact qKD (hG.differentiable (by simp) x)
        (hP.differentiable (by simp) (G x)) (hPG x hx)
    · intro x hx
      rw [hm x hx]
      exact hpos x hx
    · intro x hx
      rw [hm x hx]
      exact he x hx
  have heq : (ψ ∘ G) = fun z ↦ f z + B (G z) := by
    funext z
    simp [f]
  rw [heq]
  exact hs.add (hB.comp hG).contDiffOn
end KAF
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF.ParameterDeformation
open KAK KAI KAC
variable {m n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qa7.qq5636
    [Nontrivial (q0 n 4)] (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (q0 n 4))
    {e : (q0 n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (q0 n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    (hc : ParameterDeformation.qa7 (Z := ℓ.ker) e b r ψ B hΩD α)
    (hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x)
    (hr : ContDiff ℝ 3 r) (hrp : q6 e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (q0 n 4)) (P' : (q0 n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P' y)) =ᶠ[𝓝 (G x)] id)
    (c : ℝ) (hcpos : 0 < c)
    (hlevel : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1, r (G z) = -c * ℓ z)
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (KAC.q8 (q4 KAI.q3 ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      KAC.qa n (q4 KAI.q3 ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  have hzero : (0 : (EuclideanSpace ℝ (Fin m))) ∈ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    simp only [mem_inter_iff,Set.mem_ofPred_eq,map_zero,le_refl,true_and,mem_ball,dist_self]
    exact hR
  obtain ⟨O,hO,hzeroO,ht⟩ := hc.qq5601 hr hrp hreg
    j G P' hG hP (hPG 0 hzero) ((-c) • ℓ) 0 (by
      intro z hz
      simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel z hz)
    ℓ.ker.subtypeL (by
      intro t
      change (-c) * ℓ (t : (EuclideanSpace ℝ (Fin m))) = 0
      rw [show ℓ (t : (EuclideanSpace ℝ (Fin m))) = 0 from t.property,mul_zero]) hGS
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO 0 hzeroO
  let R₀ := min R ε
  have hR₀ : 0 < R₀ := lt_min hR hε
  have hsmall : {x | 0 ≤ ℓ x} ∩ ball 0 R₀ ⊆ {x | 0 ≤ ℓ x} ∩ ball 0 R :=
    fun x hx ↦ ⟨hx.1,ball_subset_ball (min_le_left _ _) hx.2⟩
  have hsmallO : {x | 0 ≤ ℓ x} ∩ ball 0 R₀ ⊆
      ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O :=
    fun x hx ↦ ⟨hsmall hx,hεO (ball_subset_ball (min_le_right _ _) hx.2)⟩
  have hs : ContDiffOn ℝ ∞ (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ ball 0 R₀) := by
    apply qq5635 hψ hB G P' hG hP load hl ℓ ν hν isOpen_ball
      (fun x hx ↦ hPG x (hsmall hx)) (fun x hx ↦ hGP x (hsmall hx))
    · intro x hx hp
      apply hi (G x)
      rw [hlevel x (ball_subset_ball ((min_le_left _ _).trans hR1) hx)]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hcpos) hp
    · intro N v
      exact (ht N v).mono hsmallO
    · exact fun x hx ↦ hpos x (hsmall hx)
    · exact fun x hx ↦ he x (hsmall hx)
  obtain ⟨g,hg,hgeq⟩ := KAM.qLz
    ℓ ν hν (ψ ∘ G) R₀ hR₀ (by simpa only [inter_comm] using hs)
  refine ⟨R₀/8,by positivity,?_,g,hg,?_⟩
  · have hle : R₀ ≤ R := min_le_left _ _
    linarith
  · intro x hx
    exact hgeq ⟨closedBall_subset_ball (by linarith : R₀/8 < R₀/4) hx.2,hx.1⟩
end KAF.ParameterDeformation
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF.ParameterDeformation
open KAK KAI KAC KAD
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5637
    [Nontrivial (q0 n 4)] (hn : 1 ≤ n)
    {e : (q0 n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (q0 n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ∀ k : Fin (n*4), ParameterDeformation.qa7
      (Z := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin (n*4))) →L[ℝ] ℝ).ker) e b r ψ B hΩD α)
    (hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → KAC.qa n (q4 KAI.q3 ψ x) = load x)
    {a : (q0 n 4)} (ha : r a = 0) :
    ∃ O : Set (q0 n 4), IsOpen O ∧ a ∈ O ∧ ∃ g : (q0 n 4) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ O, r x ≤ 0 → g x = ψ x := by
  let j : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (q0 n 4) := (q4V n).symm
  let r' : (EuclideanSpace ℝ (Fin (n*4))) → ℝ := r ∘ j
  let a' : (EuclideanSpace ℝ (Fin (n*4))) := j.symm a
  let k : Fin (n*4) := ⟨0,by omega⟩
  have hr' : ContDiff ℝ ∞ r' := hr.comp j.toContinuousLinearEquiv.contDiff
  have ha' : r' a' = 0 := by simpa [r',a'] using ha
  have hreg' := qna j.toContinuousLinearEquiv
    (hr.differentiable (by simp)) hreg
  obtain ⟨c,C,G₀,P₀,hcpos,hC,hG₀,hP₀,hGzero,hchart⟩ :=
    KAD.qn9 k hr' a' (hreg' a' ha') isOpen_univ (mem_univ a')
  have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
  obtain ⟨hPa,RV,hRV,W,hW,haW,hballW,hGP₀,hPW⟩ :=
    KAD.qbT (hP₀.of_le (by simp)) (hG₀.of_le (by simp))
      hGzero hinv (show (0 : ℝ) < 1 by norm_num)
  have hpre : IsOpen (G₀ ⁻¹' W) := hW.preimage hG₀.continuous
  have hzero : (0 : (EuclideanSpace ℝ (Fin (n*4)))) ∈ G₀ ⁻¹' W := by simpa only [mem_preimage,hGzero] using haW
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let R : ℝ := min 1 ε
  have hR : 0 < R := lt_min zero_lt_one hε
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRε : R ≤ ε := min_le_right _ _
  let G : (EuclideanSpace ℝ (Fin (n*4))) → (q0 n 4) := j ∘ G₀
  let P' : (q0 n 4) → (EuclideanSpace ℝ (Fin (n*4))) := P₀ ∘ j.symm
  have hG : ContDiff ℝ ∞ G := j.toContinuousLinearEquiv.contDiff.comp hG₀
  have hP : ContDiff ℝ ∞ P' := hP₀.comp j.symm.toContinuousLinearEquiv.contDiff
  have hG0 : G 0 = a := by simp [G,hGzero,a']
  have hlevel (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ball 0 1) : r (G z) = -c * z k := by
    have hb : z ∈ closedBall 0 2 := ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
    have hh := (hchart z hb).2.2.1
    simpa only [ha',sub_zero,r',G,Function.comp_apply] using hh
  have hside (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) : r (G z) ≤ 0 := by
    rw [hlevel z (ball_subset_ball hR1 hz.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hz.1
  have hPG (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ P' (G y)) =ᶠ[𝓝 z] id := by
    have hb : z ∈ closedBall 0 2 :=
      ball_subset_closedBall (ball_subset_ball (hR1.trans (by norm_num)) hz.2)
    simpa only [G,P',Function.comp_apply,j.symm_apply_apply] using (hchart z hb).2.1
  have hGP (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ G (P' y)) =ᶠ[𝓝 (G z)] id := by
    have hzW : G₀ z ∈ W := hεW (ball_subset_ball hRε hz.2)
    have hw : G z ∈ j.symm ⁻¹' W := by simpa [G] using hzW
    filter_upwards [(hW.preimage j.symm.continuous).mem_nhds hw] with y hy
    change j (G₀ (P₀ (j.symm y))) = y
    rw [hGP₀ _ hy,j.apply_symm_apply]
  obtain ⟨ρ,hρ,hρR,g,hg,hgeq⟩ := (hc k).qq5636 j
    (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp) hi
    (hr.of_le (by simp)) hrp hreg hψ hB G P' hG hP load hl hR hR1
    hside hPG hGP c hcpos hlevel (fun z hz ↦ hpos _ (hside z hz)) (fun z hz ↦ he _ (hside z hz))
  let O : Set (q0 n 4) := (j.symm ⁻¹' W) ∩ P' ⁻¹' ball 0 ρ
  have hO : IsOpen O := (hW.preimage j.symm.continuous).inter (isOpen_ball.preimage hP.continuous)
  have haO : a ∈ O := by
    refine ⟨haW,?_⟩
    change dist (P₀ (j.symm a)) 0 < ρ
    rw [show P₀ (j.symm a) = 0 from hPa,dist_self]
    exact hρ
  refine ⟨O,hO,haO,fun x ↦ g (P' x),hg.comp hP,?_⟩
  intro x hx hxr
  have hGPx : G (P' x) = x := by
    change j (G₀ (P₀ (j.symm x))) = x
    rw [hGP₀ _ hx.1,j.apply_symm_apply]
  have hPx1 : P' x ∈ ball 0 1 := ball_subset_ball (hρR.trans hR1) hx.2
  have hsign : 0 ≤ (P' x) k := by
    have hh := hlevel (P' x) hPx1
    rw [hGPx] at hh
    nlinarith
  exact (hgeq ⟨hsign,ball_subset_closedBall hx.2⟩).trans (congrArg ψ hGPx)
end KAF.ParameterDeformation
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace KAM
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qq5638 {K : Set E} (hK : IsClosed K)
    (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ ∞ g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i hi ↦
      (hg i).contDiffAt ((hU i).mem_nhds (hρ i hi)))
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]
end KAM
end
end
section
open Set Filter Module
open scoped Topology ContDiff Manifold
noncomputable section
namespace KAM
open KAF KAG
section Periodic
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem qLA (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (KAG.q6t L φ) := by
  rw [contDiff_infty]
  intro q
  exact qsl L hL (hφ.of_le (by simp)) hc
theorem qq5639
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : ∀ x ∈ K, ∀ z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀ x ∈ K, ∀ z, u (x + L z) = u x)
    (hg : ContDiff ℝ ∞ g) (hgu : ∀ x ∈ K, g x = u x)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x ∈ K, ∃ z, ρ (x + L z) = 1) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x z, f (x + L z) = f x) ∧ ∀ x ∈ K, f x = u x := by
  let D := KAG.q6t L ρ
  let B := KAG.q6t L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ ∞ D := qLA L hL hρ hρc
  have hBc : ContDiff ℝ ∞ B :=
    qLA L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ qaL (D x) * B x,
    (qsn.comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,KAG.qmh]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (qsm L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑' z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change qaL (D x) * B x = u x
    rw [hB,← mul_assoc,qso hD1,one_mul]
theorem qq5640 [FiniteDimensional ℝ E]
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀ x ∈ K, ∀ z, x + L z ∈ K)
    (hcover : ∀ x ∈ K, ∃ z, x + L z ∈ C)
    (u : E → ℝ) (huper : ∀ x ∈ K, ∀ z, u (x + L z) = u x)
    (hl : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ K ∩ U, g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x z, g (x + L z) = g x) ∧ ∀ x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := qq5638 hK u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := qtt hC
  apply qq5639 L hL hKper u g ρ huper hg hgu
    hρ hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩
end Periodic
section Lattice
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qLB
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : KAF.q6 e b (fun x ↦ x ∈ K))
    (hrep : ∀ x ∈ K, KAF.q2A e b x ∈ C)
    (u : E → ℝ) (huper : KAF.q6 e b u)
    (hl : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ K ∩ U, g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ KAF.q6 e b g ∧ ∀ x ∈ K, g x = u x := by
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + q4J e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (KAF.q3j e x (z : P)).symm
  have hcover : ∀ x ∈ K, ∃ z, x + q4J e b z ∈ C := by
    intro x hx
    refine ⟨-ZSpan.floor b (e x).1,?_⟩
    rw [hshift]
    simpa only [KAF.q2A,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
      using hrep x hx
  obtain ⟨g,hg,hgp,hgK⟩ := qq5640
    (q4J e b) (qeJ e b) hK hC
    (fun x hx z ↦ by rw [hshift]; exact Eq.mpr (hKper x z) hx)
    hcover u (fun x _ z ↦ by rw [hshift]; exact huper x z) hl
  refine ⟨g,hg,?_,hgK⟩
  intro x z
  rw [← hshift]
  exact hgp x z
theorem qq5641
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (u : E → ℝ) (huper : KAF.q6 e b u)
    (hl : ∀ x, r x ≤ 0 → ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, r y ≤ 0 → g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ KAF.q6 e b g ∧
      ∀ x, r x ≤ 0 → g x = u x := by
  apply qLB e b
    (isClosed_le hr continuous_const) (KAF.q3Y e b hC hr)
    (hrper.comp (fun t ↦ t ≤ 0))
    (fun x hx ↦ KAF.q4F e b hrper hbounded hx) u huper
  intro x hx
  obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
  exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩
end Lattice
end KAM
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace KAF
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5642
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (f : E → ℝ) (hfp : q6 e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ ∞ f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ q6 e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  apply KAM.qq5641
    e b hC hr hrp hbounded f hfp
  intro x hx
  by_cases hi : r x < 0
  · refine ⟨{x | r x < 0},isOpen_lt hr continuous_const,hi,f,?_,?_⟩
    · intro y hy
      exact (hint y hy).contDiffWithinAt
    · intro y hy hyr
      rfl
  · exact hbd x (le_antisymm hx (le_of_not_gt hi))
theorem qq5643
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : ContDiff ℝ 1 r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hfp : q6 e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ ∞ f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ q6 e b g ∧
      (∀ x, r x ≤ 0 → g x = f x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ f x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x) := by
  obtain ⟨g,hg,hgp,hge⟩ := qq5642
    e b hC hr.continuous hrp hbounded f hfp hint hbd
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r hr hreg]
  have hjet := qKU
    (isOpen_lt hr.continuous continuous_const)
    (show {x | r x < 0} ⊆ {x | r x ≤ 0} by
      intro x hx
      change r x < 0 at hx
      change r x ≤ 0
      exact hx.le)
    hclosure (hg.of_le (by simp)) hf (fun x hx => hge x hx)
  exact ⟨g,hg,hgp,hge,fun x hx => hjet.1 hx,fun x hx => hjet.2 hx⟩
end KAF
end
end
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF.ParameterDeformation
open KAK KAI KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5644
    [Nontrivial (q0 n 4)] (hn : 1 ≤ n)
    {e : (q0 n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {K : Set V} (hK : IsCompact K)
    {r ψ B : (q0 n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hci : ParameterDeformation.qa7 (Z := (q0 n 4)) e b r ψ B hΩD α)
    (hct : ∀ k : Fin (n*4), ParameterDeformation.qa7
      (Z := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin (n*4))) →L[ℝ] ℝ).ker) e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hψp : q6 e b ψ) (hB : ContDiff ℝ ∞ B)
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → KAC.qa n (q4 KAI.q3 ψ x) = load x) :
    ∃ g : (q0 n 4) → ℝ, ContDiff ℝ ∞ g ∧ q6 e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  have hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x :=
    fun x hx ↦ hci.qq5602 hr.continuous hrp hB hx
  apply qq5643 e b hK (hr.of_le (by simp))
    hrp hbounded hreg ψ hψ hψp hi
  intro a ha
  obtain ⟨O,hO,haO,g,hg,heq⟩ := ParameterDeformation.qq5637
    hn hct hi hr hrp hreg hψ hB load hl hpos he ha
  exact ⟨O,hO,haO,g,hg.contDiffOn,heq⟩
end KAF.ParameterDeformation
end
end
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF
open KAK KAI KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem qq5645 [Nontrivial (q0 n 4)]
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : (q0 n 4) → ℝ} [hlin : Fact (LinearControl e b r)] (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 r x)).PosDef)
    (B₀ f ψ : (q0 n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ 3 ψ)
    (hB₀p : q6 e b B₀) (hfp : q6 e b f)
    (hψp : q6 e b ψ) (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAI.q3 ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → KAC.qa n (q4 KAI.q3 ψ x) = f x) :
    ∃ g : (q0 n 4) → ℝ, ContDiff ℝ ∞ g ∧ q6 e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  classical
  by_cases hne : Nonempty {x | r x ≤ 0}
  · let := hne
    let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} :=
      fun x (hx : r x < 0) ↦ (show r x ≤ 0 from hx.le)
    have hα : (0 : ℝ) < 1/2 := by norm_num
    have hα1 : (1/2 : ℝ) < 1 := by norm_num
    have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
      rw [KAA.q7t r (hr.of_le (by simp)) hreg]
    obtain ⟨B,u,hBp,hB₂,hψ₂⟩ := qq5574 (hΩK := hΩD)
      hK hr hrp hbounded hα hα1 B₀ ψ (hB₀.of_le (by simp)) hψ hB₀p hψp hψbd
    have hinv := qq5575 hn hK hr hrp hbounded hreg hrpos
      hα hα1 ψ hψ hψp hpos hclosure B u hBp hψ₂
    have hfamily (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] :
        KAF.ParameterDeformation.qa7 (Z := Z) e b r ψ B₀ hΩD (1/2) := by
      exact KAF.ParameterDeformation.qq5597
        hn hK hr hrp hbounded hreg (fun x hx ↦ hrpos x hx.le) hα hα1.le
        B₀ f hB₀ hf hB₀p hfp B hBp hB₂ u ψ (hψ.of_le (by norm_num)) hψp hψbd
        hψ₂ hpos heq (isOpen_lt hr.continuous continuous_const) hclosure hinv
    exact KAF.ParameterDeformation.qq5644
      hn hK (hfamily (q0 n 4)) (fun k ↦ hfamily (EuclideanSpace.proj k).ker)
      hr hrp hbounded hreg (hψ.of_le (by norm_num)) hψp hB₀ f hf hpos heq
  · refine ⟨fun _ ↦ 0,contDiff_const,(fun _ _ ↦ rfl),?_,?_,?_⟩ <;>
      intro x hx <;> exact False.elim (hne ⟨⟨x,hx⟩⟩)
end KAF
end
end

open KAF KAI KAC
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro m hm
  letI : NeZero m := ⟨by omega⟩
  dsimp only
  intro P V ι _ _ _ _ _ _ _ e b K hK r hr hrp hbounded hreg hrpos hx hlin hC4 B F hB hF hBp hFp hbase hdet hpos
  letI : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  letI : Fact (LinearControl e b r) := ⟨by
    intro α ha hb ψ hψ hψp hψpos
    apply hlin α ha hb ψ hψ hψp
    simp only [(quaternionSymbol m).exists.choose_spec.1]
    exact hψpos⟩
  obtain ⟨ψ,hψ,hψp,hψbd,hψpos,hψeq⟩ := hC4 B F hB hF hBp hFp hbase hdet hpos
  simp only [(quaternionSymbol m).exists.choose_spec.1, (pfaffianVariation m).exists.choose_spec.1] at hrpos hψpos hψeq ⊢
  obtain ⟨g,hg,hgp,hgv,_,hgDD⟩ :=
    qq5645 hm e b hK hr hrp hbounded hreg hrpos
      B F ψ hB hF (hψ.of_le (by norm_num)) hBp hFp hψp hψbd hψpos hψeq
  have hH (x : q0 m 4) (hx : r x ≤ 0) :
      q4 q3 g x = q4 q3 ψ x := by
    unfold q4 qT
    rw [hgDD x hx]
  refine ⟨g,hg,hgp,fun x hx => (hgv x hx.le).trans (hψbd x hx),?_,?_⟩
  · intro x hx'
    exact (show (q8 (q4 q3 g x)).PosDef by
      rw [hH x hx']; exact hψpos x hx')
  · intro x hx'
    exact (show qa m (q4 q3 g x) = F x by
      rw [hH x hx']; exact hψeq x hx')
