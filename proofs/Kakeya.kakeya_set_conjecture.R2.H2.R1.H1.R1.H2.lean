import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1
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
namespace KAH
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
end KAH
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
open KAH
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
  KAH.qW e (qT f x)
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
  simp only [q4, qMZ hf hg, KAH.qbk, KAH.q9b]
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
  KAH.qh8 e _ (qbl hf)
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
open KAH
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
    KAH.qW e (∑ k ∈ t, A k) = ∑ k ∈ t, KAH.qW e (A k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Matrix.ext
    intro i j
    simp [KAH.qW]
  | @insert k t hk ih => simp [hk, KAH.qbk, ih]
theorem qwF {m : ℕ} (g z : Fin m → Quaternion ℝ) :
    0 ≤ (qC (KAH.outer g) z).re := by
  simpa only [qC, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using KAH.qwB g z
theorem qN3 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ} (hH : H.PosSemidef)
    (z : Fin m → Quaternion ℝ) : 0 ≤ (qC (KAH.qW e H) z).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose]
  have hC : Cᴴ * C = ∑ k, Matrix.of (fun i j ↦ C k i * C k j) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply]
  rw [hC, qN2]
  have hrow (k : Fin m × Fin s) :
      KAH.qW e (Matrix.of (fun i j ↦ C k i * C k j)) =
        KAH.outer (KAH.qZ e (fun i ↦ C k i)) := KAH.qdU e (fun i ↦ C k i)
  simp_rw [hrow]
  rw [qN1]
  have hre : (∑ k, qC (KAH.outer (KAH.qZ e (fun i ↦ C k i))) z).re =
      ∑ k, (qC (KAH.outer (KAH.qZ e (fun i ↦ C k i))) z).re := by
    let F : Fin m × Fin s → Quaternion ℝ := fun k ↦
      qC (KAH.outer (KAH.qZ e (fun i ↦ C k i))) z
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
open Matrix KAF KAH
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
    (q8 (KAH.qW e H)).PosSemidef := by
  apply (q6j (KAH.qh8 e H (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian))).mpr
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
end KAC
end
end
section
noncomputable section
namespace KAH
open scoped Matrix
variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
def qNs (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Matrix m m Q where
  toFun := qW e
  map_add' := qbk e
  map_smul' c A := q9b e A c
end KAH
end
end
section
noncomputable section
namespace KAH
open scoped Matrix Matrix.Norms.Elementwise
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
def q2w (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (qNs e).toContinuousLinearMap
end KAH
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
open KAH KAC
def qM {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : q0 n 4 → ℝ) (x : q0 n 4) : ℝ :=
  KAC.qr n (A x) (q4 KAH.q3 f x)
theorem qcq {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : q0 n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : q0 n 4) :
    qM A (fun y ↦ f y + c • g y) x =
      qM A f x + c * qM A g x := by
  simp only [qM, q5J KAH.q3 hf hg,
    KAC.qdT, KAC.q99]
theorem qpx {n : ℕ}
    {A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : q0 n 4 → ℝ} {x : q0 n 4}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAC.q8 (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 ≤ KAC.qa n (A x)) (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    qM A f x ≤ 0 := by
  have hH := KAC.qpd KAH.q3
    (qpb hf hmax)
  have h := KAC.qwA n (A x) _ C hA hH hAC hCA hdet
  have hn : KAH.qW KAH.q3 (-qT f x) =
      (-1 : ℝ) • q4 KAH.q3 f x := by
    rw [← neg_one_smul ℝ (qT f x), KAH.q9b]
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
open KAH KAC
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
  unfold q4 KAH.qW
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
open KAH KAC
theorem qxq {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (c : ℝ) (x : q0 n s) : q4 e (fun _ ↦ c) x = 0 := by
  unfold q4 qT KAH.qW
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
  simp only [qM, qpy KAH.q3 hf, KAC.q99]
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
open KAH KAC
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
    (∑ i, ((C * KAH.outer g) i i).re) = (qC C g).re := by
  simp only [Matrix.mul_apply, KAH.outer, qC, q8y]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using qhb (C i j * g j) (star (g i))
theorem qzC {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ)
    (hA : (KAC.q8 A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < KAC.qa n A) (hg : g ≠ 0) :
    0 < KAC.qr n A (KAH.outer g) := by
  have hC := KAC.qf8 n A C hA hAC
  have hq := (KAC.qad (KAC.q51 hC.isHermitian)).mp hC g hg
  rw [KAC.qf7 n A (KAH.outer g) C (KAC.q51 hA.isHermitian)
    (KAH.qcn g) hAC hCA, qTj]
  exact mul_pos hdet hq
theorem qTk {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (KAH.qZ (m := Fin n) e))
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAC.q8 A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < KAC.qa n A) (ξ : Fin n × Fin s → ℝ) (hξ : ξ ≠ 0) :
    0 < KAC.qr n A (KAH.qW e (fun i j ↦ ξ i * ξ j)) := by
  rw [KAH.qdU]
  apply qzC A C _ hA hAC hCA hdet
  intro hg
  apply hξ
  apply he
  rw [hg]
  funext a
  simp [KAH.qZ]
theorem qTl {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (KAC.q8 A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < KAC.qa n A) (ξ : Fin n × Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    0 < KAC.qr n A (KAH.qW KAH.q3 (fun i j ↦ ξ i * ξ j)) :=
  qTk KAH.q3 KAH.qkB A C hA hAC hCA hdet ξ hξ
end KAF
end
end
section
open Set Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace KAF
open KAH KAC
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
open KAH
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
open KAH KAC
theorem qBm {n : ℕ}
    {f g r : q0 n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : q0 n 4}
    (hrpos : (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (KAC.q8 (q4 KAH.q3 g x - q4 KAH.q3 f x)).PosDef := by
  let F : q0 n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := KAC.qpd KAH.q3
    (qpb hF hmax)
  have hn : KAH.qW KAH.q3 (-qT F x) = -q4 KAH.q3 F x := by
    rw [← neg_one_smul ℝ (qT F x), KAH.q9b]
    simp only [q4, neg_one_smul]
  rw [hn] at hN
  have hHF : q4 KAH.q3 F x =
      q4 KAH.q3 f x + (-1 : ℝ) • q4 KAH.q3 g x +
        ε • q4 KAH.q3 r x := by
    dsimp only [F]
    rw [q5J KAH.q3 (hf.add (hg.const_smul (-1 : ℝ))) hr,
      q5J KAH.q3 hf hg]
  have hgap : q4 KAH.q3 g x - q4 KAH.q3 f x =
      -q4 KAH.q3 F x + ε • q4 KAH.q3 r x := by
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
namespace KAE
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
def qf (v : E) : Set E := {x | ‖x‖ ≤ 1 ∧ 0 ≤ inner ℝ v x}
def q2C (v : E) : Set E := {x | ‖x‖ < 1 ∧ 0 < inner ℝ v x}
end KAE
end
end
section
noncomputable section
namespace KAE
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
end KAE
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
open KAH KAC
theorem q40 {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : q0 m s → ℝ} {x : q0 m s}
    (hfg : f =ᶠ[𝓝 x] g) : q4 e f x = q4 e g x := by
  have hD := (hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change KAH.qW e
      (fun i j ↦ fderiv ℝ (fderiv ℝ f) x (qd i) (qd j)) =
    KAH.qW e
      (fun i j ↦ fderiv ℝ (fderiv ℝ g) x (qd i) (qd j))
  rw [hD]
theorem q73 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ g : E → ℝ, ContDiff ℝ k g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, heq⟩ := KAE.qfR
    (K := {x}) isCompact_singleton (fun y hy ↦ by
      have hyx : y = x := mem_singleton_iff.mp hy
      simpa only [hyx] using hf)
  exact ⟨g, hg, heq x (mem_singleton x)⟩
theorem qq3850 {n : ℕ}
    {f g r : q0 n 4 → ℝ} {x : q0 n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hr : ContDiffAt ℝ 2 r x)
    {ε : ℝ} (hε : 0 < ε)
    (hrpos : (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (KAC.q8 (q4 KAH.q3 g x - q4 KAH.q3 f x)).PosDef := by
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
  have hR : (KAC.q8 (q4 KAH.q3 r' x)).PosDef := by
    rwa [q40 KAH.q3 hreq]
  have hh := qBm hf' hg' hr' hε hR hm
  simpa only [q40 KAH.q3 hgeq,
    q40 KAH.q3 hfeq] using hh
end KAF
end
end
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace KAF
open KAH KAC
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
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      KAC.qa n (q4 KAH.q3 g x) ≤ KAC.qa n (q4 KAH.q3 f x))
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
      have hne : q4 KAH.q3 g y ≠ q4 KAH.q3 f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, KAC.q8, KAC.q2k] at hr
      have hlt := KAC.qpf
        (q4 KAH.q3 f y) (q4 KAH.q3 g y)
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
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      KAC.qa n (q4 KAH.q3 g x) ≤ KAC.qa n (q4 KAH.q3 f x))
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
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 f x)).PosDef)
    (hgpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 g x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      KAC.qa n (q4 KAH.q3 f x) = KAC.qa n (q4 KAH.q3 g x))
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
open KAH
local instance qq5954 {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm
def qiG {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := KAH.qW e
  map_add' := KAH.qbk e
  map_smul' c A := KAH.q9b e A c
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
open KAH KAC
theorem qq4002 {n : ℕ}
    (A : Matrix (Fin n) (Fin n) KAH.Q) (hA : (KAC.q8 A).PosSemidef) :
    KAC.qa n A ^ 2 = (KAC.q8 A).det.re := by
  have hline : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin n) (Fin n) KAH.Q)) :=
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
    (A : Matrix (Fin n) (Fin n) KAH.Q) (hA : (KAC.q8 A).PosSemidef)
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
open KAH KAC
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
theorem q74 (f : q2 (F := F) hΩK α) :
    ‖q2.qs f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)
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
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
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
  let J := KAJ.q1.ofBounded hα B (fun x y ↦ hh x x.property y y.property)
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
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ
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
  have hb₂ : ‖f.val.2.2‖ ≤ C := KAJ.q1.q4S hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)
end q2
end KAJ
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
theorem map_sum_eq (L : F →L[ℝ] G) (a b c : q1 X F α) (h : a + b = c) :
    q1.mapCLM L a + q1.mapCLM L b = q1.mapCLM L c :=
  (map_add (q1.mapCLM L) a b).symm.trans (congrArg (q1.mapCLM L) h)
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
open KAH KAJ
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
  change KAH.qW e (fun i j ↦ KAJ.q2.qt f ⟨x, hΩK hx⟩
    (qd i) (qd j)) = _
  rw [← (KAJ.q2.q7K hΩ f hx).2]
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
namespace KAI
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
end KAI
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
  obtain ⟨C,hC,hCB,hCH⟩ := KAI.qsW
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
open KAJ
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
    ∃ T : KAJ.q1 {x | r x ≤ 0} F α,
      ∀ x : {x | r x ≤ 0}, KAJ.q1.value T x = f x := by
  obtain ⟨C, _, hn, hh⟩ := qmI e b hK hr hrp hbounded f hf hfp hα hα1
  let f₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) C (fun x => hn x x.property)
  have hholder : ∀ x y, ‖f₀ x-f₀ y‖ ≤ C*dist x y^α :=
    fun x y => hh x x.property y y.property
  exact ⟨KAJ.q1.ofBounded hα f₀ hholder, fun _ => rfl⟩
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
namespace KAD
open KAF KAJ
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
    ∃ R : ℝ, 0 < R ∧ ∀ (f : E → F) (T : KAJ.q1 {x | r x ≤ 0} F α) (M : ℝ),
      0 ≤ M → KAF.q6 e b f →
      (∀ x ∈ closedBall 0 R, DifferentiableAt ℝ f x) →
      (∀ x ∈ closedBall 0 R, ‖f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 R, ‖fderiv ℝ f x‖ ≤ M) →
      (∀ x, KAJ.q1.value T x = f x) → ‖T‖ ≤ 4 * M := by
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
  apply KAJ.q1.q4S hα (by positivity : 0 ≤ 4*M)
  · intro x
    rw [hT]
    exact (hnorm x x.property).trans (by linarith)
  · intro x y
    rw [hT,hT]
    simpa only [show 2*M+2*M = 4*M by ring,Subtype.dist_eq] using
      hholder () x x.property y y.property
end KAD
end
end
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace KAD
open KAF KAJ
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
    (f : A → E → F) (T : A → KAJ.q1 {x | r x ≤ 0} F α)
    (hf : Continuous (fun z : A × E => f z.1 z.2))
    (hD : Continuous (fun z : A × E => fderiv ℝ (f z.1) z.2))
    (hd : ∀ a x, DifferentiableAt ℝ (f a) x)
    (hp : ∀ a, KAF.q6 e b (f a))
    (hT : ∀ a x, KAJ.q1.value (T a) x = f a x) : Continuous T := by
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
    (fun x => by change KAJ.q1.value (T t) x-KAJ.q1.value (T a) x = _; rw [hT,hT])
  rw [dist_eq_norm]
  exact hnorm.trans_lt (by linarith)
end KAD
end
end
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace KAJ.q1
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
end KAJ.q1
end
end
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace KAJ.q1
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
end KAJ.q1
end
end
section
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace KAJ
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
  KAJ.q1.map (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))
    (∑ σ : Equiv.Perm (Fin n × Fin 2),
      KAJ.q1.map (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))
        (KAJ.q1.qmL hα Finset.univ (fun i : Fin n ↦
          KAJ.q1.map (qEf n (σ (i, 0)) (σ (i, 1))) A)))
@[simp] theorem qq4291 (hα : 0 ≤ α) (n : ℕ)
    (A : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    KAJ.q1.value (qj9 hα n A) x = KAC.q3G n (KAC.q3W (KAJ.q1.value A x)) := by
  simp only [qj9, KAJ.q1.qCG, KAJ.q1.qq4285,
    KAJ.q1.qq4288, ContinuousLinearMap.mul_apply', KAC.q3G]
  rfl
theorem qq4292 (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (qj9 (X := X) hα n) := by
  unfold qj9
  apply (KAJ.q1.mapCLM (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))).contDiff.comp
  apply ContDiff.sum
  intro σ hσ
  apply (KAJ.q1.mapCLM (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))).contDiff.comp
  exact KAJ.q1.qq4289 hα Finset.univ k (fun i ↦
    (KAJ.q1.mapCLM (qEf n (σ (i, 0)) (σ (i, 1)))).contDiff)
def q3z (hα : 0 ≤ α) (n : ℕ)
    (A : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : q1 X ℝ α :=
  KAJ.q1.map Complex.reCLM (qj9 hα n A)
@[simp] theorem qaS (hα : 0 ≤ α) (n : ℕ)
    (A : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    KAJ.q1.value (q3z hα n A) x = KAC.qa n (KAJ.q1.value A x) := by
  rw [q3z, KAJ.q1.qCG, qq4291]
  rfl
theorem qja (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (q3z (X := X) hα n) :=
  (KAJ.q1.mapCLM Complex.reCLM).contDiff.comp (qq4292 hα n k)
end KAJ
end
end
section
open scoped Matrix.Norms.Elementwise ContDiff BoundedContinuousFunction
noncomputable section
namespace KAJ
open KAC
variable {X : Type*} [MetricSpace X] {α : ℝ}
def qEg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : X) :
    q1 X F α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp KAJ.q1.q4H
@[simp] theorem qq4293 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : X) (f : q1 X F α) : qEg x f = KAJ.q1.value f x := rfl
theorem qq4294 (hα : 0 ≤ α) (n : ℕ)
    (A D : q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    KAJ.q1.value (fderiv ℝ (q3z hα n) A D) x =
      KAC.qr n (KAJ.q1.value A x) (KAJ.q1.value D x) := by
  have hp : HasDerivAt (fun t : ℝ ↦ A + t • D) D 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add A
  have hF := ((qja (X := X) hα n 1).differentiable
    (by norm_num) (A + (0 : ℝ) • D)).hasFDerivAt
  have hc := hF.comp_hasDerivAt 0 hp
  have he := (qEg (α := α) (F := ℝ) x).hasFDerivAt.comp_hasDerivAt 0 hc
  have he' : HasDerivAt (fun t : ℝ ↦ KAC.qa n (KAJ.q1.value (A + t • D) x))
      (KAJ.q1.value (fderiv ℝ (q3z hα n) A D) x) 0 := by
    simpa only [Function.comp_def, qq4293, qaS,
      zero_smul, add_zero] using he
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ KAJ.q1.value (A + t • D) x i j)
        (KAJ.q1.value D x i j) 0 := by
    change HasDerivAt (fun t : ℝ ↦ KAJ.q1.value A x i j + t • KAJ.q1.value D x i j)
      (KAJ.q1.value D x i j) 0
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (KAJ.q1.value D x i j)).const_add
        (KAJ.q1.value A x i j)
  have hr := KAC.qbj n (fun t : ℝ ↦ KAJ.q1.value (A + t • D) x)
    (KAJ.q1.value D x) 0 hentry
  exact he'.unique (by simpa only [zero_smul, add_zero] using hr)
end KAJ
end
end
section
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace KAF
open KAH KAJ KAC
variable {m s : ℕ} {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6000 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) :=
  inferInstance
local instance qq6001 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  inferInstance
local instance qq6002 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6003 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6004 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
def q44 (hα : 0 ≤ α) (e : Fin s → Q)
    (f : KAJ.q2 (F := ℝ) hΩK α) : KAJ.q1 K ℝ α :=
  KAJ.q3z hα m (qN hΩK α e f)
theorem qsZ (hα : 0 ≤ α) (e : Fin s → Q) (k : ℕ∞ω) :
    ContDiff ℝ k (q44 (hΩK := hΩK) hα e) :=
  (KAJ.qja hα m k).comp (qN hΩK α e).contDiff
theorem qq4295 (hΩ : IsOpen Ω) (hα : 0 ≤ α) (e : Fin s → Q)
    (f : KAJ.q2 (F := ℝ) hΩK α) {x : q0 m s} (hx : x ∈ Ω) :
    KAJ.q1.value (q44 hα e f) ⟨x, hΩK hx⟩ =
      KAC.qa m (q4 e (KAJ.qc (KAJ.q2.value f)) x) := by
  rw [q44, KAJ.qaS, qiN hΩ hΩK α e f hx]
end KAF
end
end
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ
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
end KAJ
end
end
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAH KAJ KAC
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
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : KAJ.q2 (F := ℝ) hΩK α)
    (hf : q6 e b (KAJ.qc (KAJ.q2.value f))) :
    q6 e b
      (KAJ.qc (KAJ.q1.value (q44 hα slots f))) := by
  apply KAJ.qmM hΩK hKΩ hΩper hKper
    ((hf.q4 slots).comp (KAC.qa m))
  intro x hx
  rw [KAJ.q1b _ (hΩK hx)]
  exact qq4295 hΩ hα slots f hx
def q3J
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : KAJ.q2 (F := ℝ) hΩK α)
    (hv : q6 e b (KAJ.qc (KAJ.q2.value v)))
    (u : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) :
    KAJ.q2L (K := K) (α := α) e b := by
  refine ⟨q44 hα slots (v + u.val), ?_⟩
  apply qq4297 hΩ hKΩ hΩper hKper hα slots
  change q6 e b
    (KAJ.qc (KAJ.q2.value v + KAJ.q2.value u.val))
  rw [KAJ.qfW]
  exact hv.add u.property.2
end KAF
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAN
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
end KAN
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAF
open KAH KAJ KAC
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : q0 m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance qq6009 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) :=
  inferInstance
local instance qq6010 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  inferInstance
local instance qq6011 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6012 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6013 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem qEi
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : KAJ.q2 (F := ℝ) hΩK α)
    (hv : q6 e b (KAJ.qc (KAJ.q2.value v))) :
    ContDiff ℝ ∞ (q3J hΩ hKΩ hΩper hKper hα slots v hv) := by
  apply KAN.qq4301
    (KAJ.q7N (K := K) (α := α) e b).subtypeₗᵢ
  change ContDiff ℝ ∞ (fun u : KAJ.q2.qn
    (hΩK := hΩK) (α := α) e b ↦ q44 hα slots (v + u.val))
  let inclusion : KAJ.q2.qn (hΩK := hΩK) (α := α) e b →L[ℝ]
      KAJ.q2 (F := ℝ) hΩK α :=
    (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  have hin : ContDiff ℝ ∞ (fun u : KAJ.q2.qn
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
namespace KAD
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def qbP (f : ℝ × E → F) (p : ℝ × E) : F :=
  deriv (fun t => f (t,p.2)) p.1
theorem qEj {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun s => f (s,x)) (fderiv ℝ f (t,x) (1,0)) t := by
  simpa only [Function.comp_def] using!
    hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
theorem qEk {f : ℝ × E → F} {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) :
    qbP f p = fderiv ℝ f p (1,0) :=
  (qEj hf).deriv
theorem qEl {f : ℝ × E → F} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (qbP f) {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : ℝ × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ U} :=
    hf.fderiv_of_isOpen hopen (by simp)
  apply (hD.clm_apply contDiffOn_const).congr
  intro p hp
  exact qEk ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
theorem qt3 {f : ℝ × E → F} {U : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) {t : ℝ} (ht : t ∈ U) :
    ContDiff ℝ ∞ (fun x => f (t,x)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ht)
end KAD
end
end
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace KAD
theorem qq4305
    {F G I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → F →L[ℝ] G) (hL : ∀ i, ‖L i‖ ≤ 1)
    (hnorm : ∀ (v : F) (C : ℝ), 0 ≤ C → (∀ i, ‖L i v‖ ≤ C) → ‖v‖ ≤ C)
    {f g : ℝ → F} {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ i, HasDerivAt (fun s => L i (f s)) (L i (g t)) t) :
    HasDerivAt f (g a) a := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hclose : ∀ᶠ t in 𝓝 a, ‖g t-g a‖ < ε :=
    by simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hg) ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds ha) hclose)
  filter_upwards [Metric.ball_mem_nhds a hδ] with t ht
  apply hnorm _ _ (mul_nonneg hε.le (norm_nonneg _))
  intro i
  let v : ℝ → G := fun s => L i (f s) - (s-a) • L i (g a)
  have hv s (hs : s ∈ ball a δ) : HasDerivAt v (L i (g s-g a)) s := by
    have hlin : HasDerivAt (fun s : ℝ => (s-a) • L i (g a)) (L i (g a)) s := by
      simpa using ((hasDerivAt_id s).sub_const a).smul_const (L i (g a))
    simpa only [v,map_sub,Pi.sub_apply] using! (hd s (hball hs).1 i).sub hlin
  have hb s (hs : s ∈ ball a δ) : ‖L i (g s-g a)‖ ≤ ε :=
    ((L i).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)).trans
      (by simpa using (hball hs).2.le))
  have h := (convex_ball a δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hv s hs).hasDerivWithinAt) hb (mem_ball_self hδ) ht
  have heq : L i (f t-f a-(t-a) • g a) = v t-v a := by
    simp only [v,map_sub,map_smul,sub_self,zero_smul,sub_zero]
    abel
  rw [heq]
  exact h
end KAD
end
end
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAD
open KAJ
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}
local instance qq6014 : NormedAddCommGroup (KAJ.q1 X F α) := inferInstance
local instance qq6015 : NormedSpace ℝ (KAJ.q1 X F α) := inferInstance
def qaT (i : X ⊕ KAJ.q5U X) : KAJ.q1 X F α →L[ℝ] F :=
  match i with
  | Sum.inl x => (KAJ.qeu x).comp KAJ.q1.q4H
  | Sum.inr q => (KAJ.qeu q).comp
      ((ContinuousLinearMap.snd ℝ (X →ᵇ F) (KAJ.q5U X →ᵇ F)).comp
        (KAJ.qs7 X F α).subtypeL)
theorem qq4307 (i : X ⊕ KAJ.q5U X) (v : KAJ.q1 X F α) :
    ‖qaT i v‖ ≤ ‖v‖ := by
  cases i with
  | inl x => exact KAJ.q1.q1r v x
  | inr q => exact (v.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
theorem qEq (i : X ⊕ KAJ.q5U X) :
    ‖qaT (F := F) (α := α) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [one_mul] using qq4307 i v
theorem qEr (v : KAJ.q1 X F α) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ i, ‖qaT i v‖ ≤ C) : ‖v‖ ≤ C := by
  change max ‖v.val.1‖ ‖v.val.2‖ ≤ C
  apply max_le
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun x => hv (Sum.inl x))
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun q => hv (Sum.inr q))
theorem qt4 (v : KAJ.q1 X F α) (q : KAJ.q5U X) :
    v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
      (KAJ.q1.value v q.val.1-KAJ.q1.value v q.val.2) := by
  change v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
    (v.val.1 q.val.1-v.val.1 q.val.2)
  rw [← v.property q,smul_smul,inv_mul_cancel₀
    (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne',one_smul]
theorem qq4308
    {f g : ℝ → KAJ.q1 X F α} {U : Set ℝ} (hU : IsOpen U)
    {a : ℝ} (ha : a ∈ U) (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ x, HasDerivAt (fun s => KAJ.q1.value (f s) x)
      (KAJ.q1.value (g t) x) t) : HasDerivAt f (g a) a := by
  have heval : ∀ t ∈ U, ∀ i : X ⊕ KAJ.q5U X,
      HasDerivAt (fun s => qaT i (f s)) (qaT i (g t)) t := by
    intro t ht i
    cases i with
    | inl x => exact hd t ht x
    | inr q =>
        have h := ((hd t ht q.val.1).sub (hd t ht q.val.2)).const_smul
          ((dist q.val.1 q.val.2 ^ α)⁻¹)
        change HasDerivAt (fun s => (f s).val.2 q) ((g t).val.2 q) t
        simpa only [qt4,Pi.sub_apply,Pi.smul_apply] using! h
  exact qq4305 (f := f) (g := g)
    (qaT (X := X) (F := F) (α := α))
    qEq qEr hU ha hg heval
end KAD
end
end
section
open Set Module
noncomputable section
namespace KAD
open KAF KAJ
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {α : ℝ} {r : E → ℝ}
omit [Fintype ι] in
theorem q7m
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (T : KAJ.q1 {x | r x ≤ 0} F α)
    (hT : KAF.q6 e b (KAJ.qc (KAJ.q1.value T)))
    (x y : {x | r x ≤ 0}) (l : Submodule.span ℤ (Set.range b))
    (hy : (y : E) = e.symm ((e (x:E)).1+(l:P),(e (x:E)).2)) :
    KAJ.q1.value T y = KAJ.q1.value T x := by
  have h := hT x l
  rw [← hy,KAJ.q1b _ y.property,KAJ.q1b _ x.property] at h
  exact h
omit [Fintype ι] in
theorem qmQ
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : KAF.q6 e b r)
    (T : KAJ.q1 {x | r x ≤ 0} F α)
    (hT : ∀ (x y : {x | r x ≤ 0}) (l : Submodule.span ℤ (Set.range b)),
      (y : E) = e.symm ((e (x:E)).1+(l:P),(e (x:E)).2) →
      KAJ.q1.value T y = KAJ.q1.value T x) :
    KAF.q6 e b (KAJ.qc (KAJ.q1.value T)) := by
  intro x l
  by_cases hx : r x ≤ 0
  · have hy : r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0 := by rw [hr x l]; exact hx
    rw [KAJ.q1b (KAJ.q1.value T)
      (show e.symm ((e x).1+(l:P),(e x).2) ∈ {x | r x ≤ 0} from hy),
      KAJ.q1b (KAJ.q1.value T) (show x ∈ {x | r x ≤ 0} from hx)]
    exact hT ⟨x,hx⟩ ⟨_,hy⟩ l rfl
  · have hy : ¬ r (e.symm ((e x).1+(l:P),(e x).2)) ≤ 0 := by rw [hr x l]; exact hx
    simp only [KAJ.qc,KAF.q5y,Set.mem_ofPred_eq,dif_neg hx,dif_neg hy]
omit [Fintype ι] in
theorem qdk
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : KAF.q6 e b r)
    (T : KAJ.q1 {x | r x ≤ 0} F α) (f : E → F) (hf : KAF.q6 e b f)
    (hT : ∀ x, KAJ.q1.value T x = f x) :
    KAF.q6 e b (KAJ.qc (KAJ.q1.value T)) := by
  apply qmQ e b hr T
  intro x y l hy
  rw [hT,hT,hy]
  exact hf x l
end KAD
end
end
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAH KAC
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
open KAH KAC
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
    (hpos : ∀ x ∈ interior {x | r x ≤ 0}, (KAC.q8 (q4 KAH.q3 ψ x)).PosDef) :
    ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosSemidef := by
  intro x hx
  apply (KAC.q6j (q4r KAH.q3 hψ.contDiffAt)).mpr
  intro z
  have hc : Continuous (fun y ↦ (qC (q4 KAH.q3 ψ y) z).re) :=
    qeD (q7e KAH.q3 hψ) continuous_const
  have hsub : interior {y | r y ≤ 0} ⊆
      {y | 0 ≤ (qC (q4 KAH.q3 ψ y) z).re} := by
    intro y hy
    exact (KAC.q6j (q4r KAH.q3 hψ.contDiffAt)).mp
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
open Set
open scoped ComplexOrder
noncomputable section
namespace KAF
open KAH KAC
theorem qgb {n : ℕ}
    {r ψ F : q0 n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hF : Continuous F)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → KAC.qa n (q4 KAH.q3 ψ x) = F x) :
    ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef := by
  have hpsd := qED hr hreg hψ
    (fun x hx ↦ hpos x (q8Y hreg hx))
  have hclosed := qdl hr hreg
    (qcr KAH.q3 hψ) hF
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
open scoped BoundedContinuousFunction
noncomputable section
namespace KAJ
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
    (hf : KAF.q6 e b f) (hu : ∀ x : K, KAJ.q2.value u x = f x) :
    KAF.q6 e b (qc (KAJ.q2.value u)) := by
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
end KAJ
end
end
section
open Set Module
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace KAF
open KAJ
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
    ∃ v : KAJ.q2 (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qs v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qt v x = fderiv ℝ (fderiv ℝ u) x) ∧
      q6 e b (KAJ.qc (KAJ.q2.value v)) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  obtain ⟨M₀,hM₀,hm₀⟩ := q78 e b hK hr hrp hbounded hu.continuous.continuousOn hup
  obtain ⟨M₁,hM₁,hm₁⟩ := q78 e b hK hr hrp hbounded hD.continuous.continuousOn hup.fderiv
  obtain ⟨M₂,hM₂,hm₂,hh⟩ := qmI e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ u)) hD₂ hup.fderiv.fderiv hα hα1
  let v := KAJ.q2.qbL (isOpen_lt hr continuous_const) hΩD hα u
    (hu.of_le (by norm_num)) hm₀ hm₁ hm₂ hh
  have hv (x : {x | r x ≤ 0}) : KAJ.q2.value v x = u x := rfl
  refine ⟨v,M₀+M₁+M₂,by positivity,?_,hv,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  · apply KAJ.q2.q4S hα (by positivity)
    · intro x
      exact (hm₀ x x.property).trans (by linarith)
    · intro x
      exact (hm₁ x x.property).trans (by linarith)
    · intro x
      exact (hm₂ x x.property).trans (by linarith)
    · intro x y
      exact (hh x x.property y y.property).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · exact KAJ.qmV (hrp.comp (fun t ↦ t ≤ 0)) v u hup hv
theorem qt8
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : q6 e b u)
    (hu0 : ∀ x, r x = 0 → u x = 0)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : KAJ.q2 (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qs v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qt v x = fderiv ℝ (fderiv ℝ u) x) ∧
      v ∈ KAJ.q2.q2a e b := by
  obtain ⟨v,C,hC,hv,hv₀,hv₁,hv₂,hvp⟩ := qji e b hK hr hrp hbounded
    (hΩD := hΩD) u hu hup hα hα1
  refine ⟨v,C,hC,hv,hv₀,hv₁,hv₂,?_,hvp⟩
  intro x hx
  rw [hv₀]
  exact hu0 x (le_antisymm x.property (not_lt.mp hx))
end KAF
end
end
section
open Filter
open scoped Topology
noncomputable section
namespace KAF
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
end KAF
end
end
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace KAF
open KAH KAC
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
    (KAC.q8 (q4 KAH.q3 (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    KAC.qa n (q4 KAH.q3 (fun y ↦ B₀ y + u y) x) = q1a F₀ F₁ t x
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology
namespace KAF
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def q79
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : q0 n 4 → ℝ) (t : ℝ) : Prop :=
  ∃ s : qR e lat r B₀ F₀ F₁, s.t = t
open scoped ComplexOrder Matrix.Norms.Elementwise
open KAH KAC
theorem q79.qq4404
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : q0 n 4 → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hB₀ : ContDiff ℝ 4 B₀) (hB₀p : q6 e lat B₀)
    (ψ : q0 n 4 → ℝ) (hψ : ContDiff ℝ 4 ψ)
    (hψp : q6 e lat ψ) (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef)
    (hψeq : ∀ x, r x ≤ 0 → KAC.qa n (q4 KAH.q3 ψ x) =
      q1a F₀ F₁ t x) :
    q79 e lat r B₀ F₀ F₁ t := by
  have hfun : (fun x => B₀ x+(ψ x-B₀ x)) = ψ := by funext x; ring
  refine ⟨{
    t := t
    parameter := ht
    u := fun x => ψ x-B₀ x
    smooth := hψ.sub hB₀
    periodic := by
      intro x l
      change ψ (e.symm ((e x).1+(l:P),(e x).2)) -
        B₀ (e.symm ((e x).1+(l:P),(e x).2)) = ψ x-B₀ x
      rw [hψp x l,hB₀p x l]
    zero := fun x hx => sub_eq_zero.mpr (hψbd x hx)
    positive := ?_
    equation := ?_
  },rfl⟩
  · intro x hx
    rw [hfun]
    exact hψpos x hx.le
  · intro x hx
    rw [hfun]
    exact hψeq x hx.le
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
def q3b (ℓ : E → ℝ) (f g : E → F) (x : E) : F :=
  if 0 ≤ ℓ x then f x else g x
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAL
open KAD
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
    (heq : ∀ x, ℓ x = 0 → f x = g x) : Continuous (KAD.q3b ℓ f g) := by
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
    HasFTaylorSeriesUpTo N (KAD.q3b ℓ f g)
      (fun x m => KAD.q3b ℓ (fun y => p y m) (fun y => q y m) x) := by
  constructor
  · intro x
    by_cases hx : 0 ≤ ℓ x
    · simpa only [KAD.q3b, if_pos hx] using hp.zero_eq x hx
    · simpa only [KAD.q3b, if_neg hx] using hq.zero_eq x (le_of_not_ge hx)
  · intro m hm
    have hmN : m < N := by exact_mod_cast hm
    apply qq4415 ℓ hℓ
    · intro x hx
      simp only [KAD.q3b, if_pos hx]
      apply (hp.fderivWithin m hm x hx).congr'
      · intro y hy
        exact if_pos hy
      · exact hx
    · intro x hx
      have hd : KAD.q3b ℓ (fun y => p y m.succ) (fun y => q y m.succ) x = q x m.succ := by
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
end KAL
end
end
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace KAK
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
end KAK
end
end
section
noncomputable section
open Set
open scoped BigOperators
namespace KAL
open KAK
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
    (∑ j : Fin N, KAK.qaW N j •
      A (fun i => t i + KAK.q56 j • v i)) = A (fun i => t i + v i) := by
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
      (∑ j : Fin N, KAK.qaW N j * KAK.q56 j ^ s.card) = 1 := by
    apply KAK.qF5
    have hcard : s.card ≤ q := by simpa using s.card_le_univ
    omega
  simp_rw [← Finset.sum_smul, hm, one_smul]
  have he : (fun i => t i + v i) = v + t := by funext i; simp only [Pi.add_apply, add_comm]
  rw [he, A.map_add_univ]
theorem qq4419 {N q : ℕ} (hq : q < N)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (T R : E →L[ℝ] E) (hTR : T + R = ContinuousLinearMap.id ℝ E) :
    (∑ j : Fin N, KAK.qaW N j •
      A.compContinuousLinearMap (fun _ => T + KAK.q56 j • R)) = A := by
  classical
  ext v
  simp only [sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (∑ j : Fin N, KAK.qaW N j •
    A (fun i => T (v i) + KAK.q56 j • R (v i))) = A v
  calc
    _ = A (fun i => T (v i) + R (v i)) :=
      qq4418 hq A.toMultilinearMap (fun i => T (v i)) (fun i => R (v i))
    _ = A v := by
      congr 1
      funext i
      exact congrArg (fun L : E →L[ℝ] E => L (v i)) hTR
end KAL
end
end
section
noncomputable section
open Set
namespace KAL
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
    (∑ j : Fin N, KAK.qaW N j •
      A.compContinuousLinearMap (fun _ => q3B ℓ ν (KAK.q56 j))) = A :=
  qq4419 hq A _ _ (sub_add_cancel _ _)
end KAL
end
end
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace KAL
open KAK KAD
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
  ∑ j : Fin N, KAK.qaW N j • f (q3B ℓ ν (KAK.q56 j) x)
def qtk (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (p : E → FormalMultilinearSeries ℝ E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m => ∑ j : Fin N, KAK.qaW N j •
    (p (q3B ℓ ν (KAK.q56 j) x) m).compContinuousLinearMap
      (fun _ => q3B ℓ ν (KAK.q56 j))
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
  apply (hp.compContinuousLinearMap (q3B ℓ ν (KAK.q56 j))).mono
  exact qq4420 ℓ ν hν (KAK.qn1 j).le
theorem qq4426 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (KAD.q3b ℓ f (qn2 (N+1) ℓ ν f)) := by
  apply HasFTaylorSeriesUpTo.contDiff
  apply qF4 ℓ ℓ.continuous f _ p _ hp
    (qq4425 ℓ ν hν f p hp)
  intro m hm x hx
  exact (qq4424 (by omega) ℓ ν p hx).symm
end KAL
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace KAL
open KAD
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
    ContDiff ℝ N (KAD.q3b ℓ f (qn2 (N+1) ℓ ν f)) ∧
      EqOn (KAD.q3b ℓ f (qn2 (N+1) ℓ ν f)) f {x | 0 ≤ ℓ x} := by
  refine ⟨qq4426 ℓ ν hν f _
    (hf.ftaylorSeriesWithin (qn3 ℓ ν hν)), ?_⟩
  intro x hx
  exact if_pos hx
theorem qF9 {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ∃ g : E → F, ContDiff ℝ N g ∧ EqOn g f {x | 0 ≤ ℓ x} :=
  ⟨_, qq4427 ℓ ν hν f hf⟩
end KAL
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAL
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
end KAL
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace KAL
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
theorem qq4429
    (k : Fin m) {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ x k} ∩ ball 0 R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ x k} ∩ closedBall 0 (R/2)) := by
  exact qn4 (EuclideanSpace.proj k)
    (EuclideanSpace.single k 1) (by simp) hR f hf
end KAL
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace KAL
variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qq4430
    (k : Fin m) (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0})
    (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ N G) (hP : ContDiff ℝ N P)
    {a : (EuclideanSpace ℝ (Fin m))} (hPa : P a = 0) {U V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (h0U : 0 ∈ U) (hV : IsOpen V) (haV : a ∈ V)
    (hGP : ∀ x ∈ V, G (P x) = x)
    (hside : ∀ z ∈ U, r (G z) ≤ 0 ↔ 0 ≤ z k) :
    ∃ W : Set (EuclideanSpace ℝ (Fin m)), IsOpen W ∧ a ∈ W ∧
      ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧ ∀ x ∈ W, r x ≤ 0 → g x = f x := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  have hfg : ContDiffOn ℝ N (fun z => f (G z))
      ({z | 0 ≤ z k} ∩ ball 0 R) := by
    exact hf.comp hG.contDiffOn (fun z hz => (hside z (hRU hz.2)).mpr hz.1)
  obtain ⟨g, hg, hgeq⟩ := qq4429 k hR
    (fun z => f (G z)) hfg
  refine ⟨V ∩ P ⁻¹' ball 0 (R/2), hV.inter (isOpen_ball.preimage hP.continuous),
    ⟨haV, ?_⟩, fun x => g (P x), hg.comp hP, ?_⟩
  · simpa only [mem_preimage, hPa, mem_ball, dist_self] using (show 0 < R/2 by positivity)
  · intro x hx hxr
    have hxU : P x ∈ U := hRU (ball_subset_ball (by linarith) hx.2)
    have hpos : 0 ≤ P x k := (hside (P x) hxU).mp (by simpa only [hGP x hx.1] using hxr)
    exact (hgeq ⟨hpos, ball_subset_closedBall hx.2⟩).trans (congrArg f (hGP x hx.1))
end KAL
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
end KAE
end
end
section
noncomputable section
namespace KAE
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
end KAE
end
end
section
noncomputable section
namespace KAE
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
open Set Filter
open scoped Topology ContDiff Manifold
noncomputable section
namespace KAM
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qq4451 {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i _ ↦ (hg i).contDiffAt)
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
theorem qts {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ q g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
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
noncomputable section
open Set Metric
open scoped ContDiff
namespace KAL
open KAE
variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem qFn (hm : 0 < m)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : (EuclideanSpace ℝ (Fin m)) → F) (hf : ContDiffOn ℝ N f {x | r x ≤ 0})
    (a : (EuclideanSpace ℝ (Fin m))) (ha : r a ≤ 0) :
    ∃ W : Set (EuclideanSpace ℝ (Fin m)), IsOpen W ∧ a ∈ W ∧
      ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiffOn ℝ N g W ∧ ∀ x ∈ W, r x ≤ 0 → g x = f x := by
  by_cases hlt : r a < 0
  · refine ⟨{x | r x < 0}, isOpen_lt hr.continuous continuous_const, hlt,
      f, hf.mono (fun x hx => (show r x ≤ 0 from le_of_lt hx)), ?_⟩
    intro x hx hxr
    rfl
  · have hra : r a = 0 := le_antisymm ha (le_of_not_gt hlt)
    let k : Fin m := ⟨0, hm⟩
    obtain ⟨c, C, G, P, hc, hC, hG, hP, hG0, hchart⟩ :=
      KAE.qn9 k hr a (hreg a hra) isOpen_univ (mem_univ a)
    have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
    obtain ⟨hPa, R, hR, V, hV, haV, hRV, hGP, hPV⟩ :=
      KAE.qbT (hP.of_le (by simp)) (hG.of_le (by simp))
        hG0 hinv (show (0 : ℝ) < 1 by norm_num)
    have hside : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 2, r (G z) ≤ 0 ↔ 0 ≤ z k := by
      intro z hz
      have he := (hchart z (ball_subset_closedBall hz)).2.2.1
      rw [hra, sub_zero] at he
      rw [he]
      constructor <;> intro h <;> nlinarith
    obtain ⟨W, hW, haW, g, hg, hgf⟩ := qq4430 k r f hf
      G P (hG.of_le (by simp)) (hP.of_le (by simp)) hPa isOpen_ball
      (mem_ball_self (by norm_num)) hV haV hGP hside
    exact ⟨W, hW, haW, g, hg.contDiffOn, hgf⟩
end KAL
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAM
open KAG
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem qFo
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {q : ℕ} {K : Set E} (hK : ∀x ∈ K, ∀z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hg : ContDiff ℝ q g) (hgu : ∀x ∈ K, g x = u x)
    (hρ : ContDiff ℝ q ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀x, 0 ≤ ρ x) (hρ1 : ∀x ∈ K, ∃z, ρ (x + L z) = 1) :
    ∃f : E → ℝ, ContDiff ℝ q f ∧
      (∀x z, f (x + L z) = f x) ∧ ∀x ∈ K, f x = u x := by
  let D := KAG.q6t L ρ
  let B := KAG.q6t L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ q D := qsl L hL hρ hρc
  have hBc : ContDiff ℝ q B :=
    qsl L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ qaL (D x) * B x,
    ((qsn.of_le (WithTop.coe_le_coe.mpr (show (q : ℕ∞) ≤ ⊤ from le_top))).comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,KAG.qmh]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (qsm L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑'z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change qaL (D x) * B x = u x
    rw [hB,← mul_assoc,qso hD1,one_mul]
end KAM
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
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAM
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]
theorem qq4453
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀x ∈ K, ∀z, x + L z ∈ K)
    (hcover : ∀x ∈ K, ∃z, x + L z ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧
      (∀x z, g (x + L z) = g x) ∧ ∀x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := qq4451 hK q u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := qtt hC
  apply qFo L hL hKper u g ρ huper hg hgu
    (hρ.of_le (by simp)) hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩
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
theorem qq4455
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : KAF.q6 e b (fun x ↦ x ∈ K))
    (hrep : ∀x ∈ K, KAF.q2A e b x ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : KAF.q6 e b u)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ KAF.q6 e b g ∧ ∀x ∈ K, g x = u x := by
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + q4J e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using
      (KAF.q3j e x (z : P)).symm
  have hcover : ∀x ∈ K, ∃z, x + q4J e b z ∈ C := by
    intro x hx
    refine ⟨-ZSpan.floor b (e x).1,?_⟩
    rw [hshift]
    simpa only [KAF.q2A,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
      using hrep x hx
  obtain ⟨g,hg,hgp,hgK⟩ := qq4453
    (q4J e b) (qeJ e b) hK hC
    (fun x hx z ↦ by rw [hshift]; exact Eq.mpr (hKper x z) hx)
    hcover q u (fun x _ z ↦ by rw [hshift]; exact huper x z) hl
  refine ⟨g,hg,?_,hgK⟩
  intro x z
  rw [← hshift]
  exact hgp x z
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
theorem qq4456
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : KAF.q6 e b r)
    (hbounded : ∀x, r x ≤ 0 → (e x).2 ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : KAF.q6 e b u)
    (hl : ∀x, r x ≤ 0 → ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ U, r y ≤ 0 → g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ KAF.q6 e b g ∧
      ∀x, r x ≤ 0 → g x = u x := by
  apply qq4455 e b
    (isClosed_le hr continuous_const) (KAF.q3Y e b hC hr)
    (hrper.comp (fun t ↦ t ≤ 0))
    (fun x hx ↦ KAF.q4F e b hrper hbounded hx) q u huper
  intro x hx
  obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
  exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩
theorem qFp
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : KAF.q6 e b r)
    (hbounded : ∀x, r x ≤ 0 → (e x).2 ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : KAF.q6 e b u)
    (hl : ∀x, r x ≤ 0 → ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiffOn ℝ q g U ∧ ∀y ∈ U, r y ≤ 0 → g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ KAF.q6 e b g ∧
      ∀x, r x ≤ 0 → g x = u x := by
  obtain ⟨g,hg,hgu⟩ := qts
    (isClosed_le hr continuous_const) q u (by
      intro x hx
      obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
      exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩)
  apply qq4456 e b hC hr hrper hbounded q u huper
  intro x hx
  exact ⟨univ,isOpen_univ,mem_univ x,g,hg,fun y _ hy ↦ hgu y hy⟩
end KAM
end
end
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAH KAD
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
omit [Fintype ι] in
theorem q6.qjq {W : Type*}
    {e : F ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : F → W}
    (hf : q6 e b f) (L : E ≃L[ℝ] F) :
    q6 (L.trans e) b (f ∘ L) := by
  intro x l
  simpa [Function.comp_def] using hf (L x) l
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
theorem qFq
    (L : E ≃L[ℝ] F) (e : F ≃L[ℝ] P × V)
    {K : Set V} {r : F → ℝ}
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K) :
    ∀ x, (r ∘ L) x ≤ 0 → ((L.trans e) x).2 ∈ K := by
  intro x hx
  exact hbound (L x) hx
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAM
open KAF KAL
variable {m N : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq4459 (hm : 0 < m)
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    (r : EuclideanSpace ℝ (Fin m) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfp : KAF.q6 e b f)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ N g ∧ KAF.q6 e b g ∧ ∀ x, r x ≤ 0 → g x = f x := by
  apply qFp e b hC hr.continuous
    hrp hbounded N f hfp
  exact KAL.qFn hm r hr hreg f hf
theorem qtu
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : 0 < m) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : E → ℝ) (hfp : KAF.q6 e b f)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : E → ℝ, ContDiff ℝ N g ∧ KAF.q6 e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  obtain ⟨g, hg, hgp, hgf⟩ := qq4459 hm
    (L.trans e) b hC (r ∘ L) (hr.comp L.contDiff) (hrp.qjq L)
    (KAF.qFq L e hbounded)
    (KAF.qna L (hr.differentiable (by simp)) hreg)
    (f ∘ L) (hfp.qjq L) (hf.comp L.contDiff.contDiffOn (fun _ hx => hx))
  refine ⟨g ∘ L.symm, hg.comp L.symm.contDiff, ?_, ?_⟩
  · have he : L.symm.trans (L.trans e) = e := by
      apply ContinuousLinearEquiv.ext
      funext x
      change e (L (L.symm x)) = e x
      rw [L.apply_symm_apply]
    have hp := hgp.qjq L.symm
    rw [he] at hp
    exact hp
  · intro x hx
    have hx' : (r ∘ L) (L.symm x) ≤ 0 := by
      simpa only [Function.comp_apply, L.apply_symm_apply] using hx
    simpa only [Function.comp_apply, L.apply_symm_apply] using hgf (L.symm x) hx'
end KAM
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
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace KAJ.q2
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
  exact KAJ.q1.q2D hHval
end KAJ.q2
end
end
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace KAD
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
end KAD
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
theorem q1X.zero (Ω : Set (KAG.q5 m)) (k : ℕ) :
    q1X Ω k (fun _ => (0 : E)) := by
  refine ⟨0, ?_, KAA.q1m.zero Ω k⟩
  filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := (volume : Measure (KAG.q5 m)))] with x hx
  exact fun _ => hx.symm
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
namespace KAJ.q2
end KAJ.q2
namespace KAF
open KAH KAJ KAC
theorem q7u {n s : ℕ}
    {Ω K : Set (KAF.q0 n s)} {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → KAF.Q)
    (g : q2 (F := ℝ) hΩK α) (f : KAF.q0 n s → ℝ) (x : K)
    (h : KAJ.q2.qt g x = fderiv ℝ (fderiv ℝ f) x) :
    KAJ.q1.value (KAF.qN hΩK α slots g) x = KAF.q4 slots f x := by
  change KAH.qW slots (fun i j ↦ KAJ.q2.qt g x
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
namespace KAJ.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6120 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6121 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
end KAJ.q2
end
end
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace KAJ.q2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6122 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6123 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6124 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6125 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem qHI (U : q2 (F := F) hΩK α) :
    ‖q2.qt U‖ ≤ ‖U‖ :=
  (KAJ.q1.qiD _).trans ((le_max_right _ _).trans (le_max_right _ _))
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
end KAJ.q2
end
end
section
noncomputable section
namespace KAE
open Set InnerProductSpace KAF KAH KAC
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
end KAE
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace KAE
open KAJ KAF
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
open KAJ KAD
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
open KAE
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_open (v : E) : IsOpen (KAE.q2C v) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (innerSL ℝ v).continuous)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_convex (v : E) : Convex ℝ (KAE.q2C v) := by
  have he : KAE.q2C v = Metric.ball 0 1 ∩ (innerSL ℝ v) ⁻¹' Ioi 0 := by
    ext x
    simp [KAE.q2C, Metric.mem_ball, dist_zero_right]
  rw [he]
  exact (convex_ball _ _).inter ((convex_Ioi 0).linear_preimage (innerSL ℝ v).toLinearMap)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem closure_openHalfBall_subset (v : E) :
    closure (KAE.q2C v) ⊆ KAE.qf v := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (innerSL ℝ v).continuous)
omit [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem mem_closure_openHalfBall {v z : E} (hv : ‖v‖ = 1)
    (hn : ‖z‖ < 1) (hi : 0 ≤ inner ℝ v z) : z ∈ closure (KAE.q2C v) := by
  rcases hi.eq_or_lt with he | hp
  · exact KAE.qq4857 hv hn he.symm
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
      KAE.qtp hr a (hreg a hzero) isOpen_univ (mem_univ a)
    have hz : (0 : E) ∈ Metric.closedBall 0 2 := by simp
    obtain ⟨hPa, R, hR, V, hV, haV, _, hGP, hPV⟩ :=
      KAE.qbT hP hG hG0 (hchart 0 hz).2.1
        (by norm_num : (0 : ℝ) < 1/2)
    have hball (z : E) (hz : ‖z‖ ≤ 1) : z ∈ Metric.closedBall 0 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hz.trans (by norm_num : (1 : ℝ) ≤ 2))
    have hlevel (z : E) (hz : ‖z‖ ≤ 1) : r (G z) = -c * inner ℝ v z := by
      simpa only [hzero, sub_zero] using (hchart z (hball z hz)).2.2.1
    have hGD : MapsTo G (closure (KAE.q2C v)) {x | r x ≤ 0} := by
      intro z hz
      have hh := closure_openHalfBall_subset v hz
      change r (G z) ≤ 0
      rw [hlevel z hh.1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hh.2
    have hGΩ : MapsTo G (KAE.q2C v) {x | r x < 0} := by
      intro z hz
      change r (G z) < 0
      rw [hlevel z hz.1.le]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz.2
    have hPK : MapsTo P (V ∩ {x | r x ≤ 0}) (closure (KAE.q2C v)) := by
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
    have hPclosure : P a ∈ closure (KAE.q2C v) := by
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
namespace KAJ.q2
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
end KAJ.q2
end
end
section
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace KAJ.q2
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
  obtain ⟨C,hC,_,hh⟩ := KAE.qog hS g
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
      ∀ U, KAJ.q1.value (L U) = q2.qs U.val := by
  let Z := q2.qn (hΩK := hΩD) (α := α) e b
  let T (U : Z) : q1 D (E →L[ℝ] ℝ) α :=
    KAJ.q1.ofBounded hα (q2.qs U.val) (hbound U)
  have hT (U : Z) : KAJ.q1.value (T U) = q2.qs U.val := rfl
  let L₀ : Z →ₗ[ℝ] q1 D (E →L[ℝ] ℝ) α := {
    toFun := T
    map_add' := by
      intro U W
      apply KAJ.q1.q2D
      rfl
    map_smul' := by
      intro c U
      apply KAJ.q1.q2D
      rfl }
  have hn (U : Z) : ‖L₀ U‖ ≤ max 1 C*‖U‖ := by
    have ht := KAJ.q1.q5g hα (q2.qs U.val)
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
      ∀ U, KAJ.q1.value (L U) = q2.qs U.val := by
  obtain ⟨C,hC,hbound⟩ := q2.qq5199 e b hK hr
    hrp hbounded hΩK hKΩ hα hlocal
  exact q2.qq5200 e b hΩK hα.le hC hbound
end KAJ.q2
end
end
section
noncomputable section
open Set Metric
namespace KAJ.q2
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
end KAJ.q2
end
end
section
noncomputable section
open Set Metric
namespace KAJ.q2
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
end KAJ.q2
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAJ.q2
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
end KAJ.q2
end
end
section
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace KAJ.q2
open KAF KAH KAE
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
      ∀ U, KAJ.q1.value (L U) = q2.qs U.val := by
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r (hr.of_le (by simp)) hreg]
  exact q2.qq5201 e b hK hr.continuous
    hrp hbounded hΩK hKΩ hα (q2.qJV hn hr hreg hΩK hα1)
end KAJ.q2
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace KAF
open KAJ KAH KAC
section General
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem qq5213 {F : X → Y} (hF : ContDiff ℝ 2 F) :
    IsOpen {x | (fderiv ℝ F x).IsInvertible} := by
  exact ContinuousLinearEquiv.isOpen.preimage
    (hF.fderiv_right (m := 0) (by norm_num)).continuous
theorem qq5214 {F : X → Y} (hF : ContDiff ℝ 2 F)
    {x : X} (hx : (fderiv ℝ F x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ F y).IsInvertible :=
  (qq5213 hF).eventually_mem hx
theorem qq5215 {F : X → Y} (hF : ContDiff ℝ 2 F)
    {x : X} (hx : (fderiv ℝ F x).IsInvertible) {G : Y → X}
    (hG : ContinuousAt G (F x)) (hGx : G (F x) = x)
    (hr : ∀ᶠ y in 𝓝 (F x), F (G y) = y) :
    ∀ᶠ y in 𝓝 (F x), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible := by
  have ht : Tendsto G (𝓝 (F x)) (𝓝 x) := by
    simpa only [ContinuousAt,hGx] using hG
  exact hr.and (ht.eventually (qq5214 hF hx))
theorem qq5216
    {F : X → Y} (hF : ContDiff ℝ ∞ F) (x : X) (L : X ≃L[ℝ] Y)
    (hL : fderiv ℝ F x = L.toContinuousLinearMap) :
    ∃ G : Y → X, ContDiffAt ℝ ∞ G (F x) ∧ G (F x) = x ∧
      (∀ᶠ y in 𝓝 (F x), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible) ∧
      (∀ᶠ z in 𝓝 x, G (F z) = z) := by
  have hd : HasFDerivAt F L.toContinuousLinearMap x := by
    rw [← hL]
    exact (hF.differentiable (by simp) x).hasFDerivAt
  have hs := hF.contDiffAt.hasStrictFDerivAt' hd (by simp)
  let G := hF.contDiffAt.localInverse hd (by simp)
  have hG : ContDiffAt ℝ ∞ G (F x) := hF.contDiffAt.to_localInverse hd (by simp)
  have hGx : G (F x) = x := hF.contDiffAt.localInverse_apply_image hd (by simp)
  have hi : (fderiv ℝ F x).IsInvertible := by
    rw [hL]
    exact ⟨L,rfl⟩
  exact ⟨G,hG,hGx,qq5215 (hF.of_le (by simp))
    hi hG.continuousAt hGx hs.eventually_right_inverse,hs.eventually_left_inverse⟩
end General
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : q0 m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance qq6680 : NormedAddCommGroup (q0 m s →L[ℝ] ℝ) := inferInstance
local instance qq6681 : NormedSpace ℝ (q0 m s →L[ℝ] ℝ) := inferInstance
local instance qq6682 : NormedAddCommGroup
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) := inferInstance
local instance qq6683 : NormedSpace ℝ
    (q0 m s →L[ℝ] q0 m s →L[ℝ] ℝ) := inferInstance
local instance qq6684 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6685 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
end KAF
end
end
section
open Set
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAH KAJ
theorem qJX {n s : ℕ}
    {Ω K : Set (q0 n s)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (e : Fin s → Q)
    (f : KAJ.q2 (F := ℝ) hΩK α) (x : K) :
    (KAJ.q1.value (qN hΩK α e f) x).IsHermitian := by
  let a := KAJ.q1.value (qN hΩK α e f)
  have hc := KAJ.q3T a
  have hstar : Continuous (fun A : Matrix (Fin n) (Fin n) Q ↦ Aᴴ) := by fun_prop
  have hi : EqOn (fun y ↦ (KAJ.qc a y)ᴴ) (KAJ.qc a) Ω := by
    intro y hy
    change (KAJ.qc a y)ᴴ = KAJ.qc a y
    rw [KAJ.q1b a (hΩK hy)]
    have hH := q4r e
      ((KAJ.q2.q9D hΩ f).contDiffAt (hΩ.mem_nhds hy))
    simpa only [a, qiN hΩ hΩK α e f hy, Matrix.IsHermitian] using hH
  have hk := hi.of_subset_closure (hstar.comp_continuousOn hc) hc hΩK hKΩ
  change (a x)ᴴ = a x
  simpa only [KAJ.q1b a x.property] using hk x.property
end KAF
end
end
section
open Set Metric
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAH KAC KAJ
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
theorem qq5217 {n : ℕ}
    {Ω K S : Set (q0 n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (hS : IsCompact S) (hSK : S ⊆ K) :
    IsOpen {f : KAJ.q2 (F := ℝ) hΩK α | ∀ x : S,
      (KAC.q8 (KAJ.q1.value (qN hΩK α KAH.q3 f)
        ⟨x, hSK x.property⟩)).PosDef} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (sphere (0 : Fin n → Q) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let J := (KAJ.q1.q4H (X := K) (F := Matrix (Fin n) (Fin n) Q) (α := α)).comp
    (qN hΩK α KAH.q3)
  let q : KAJ.q2 (F := ℝ) hΩK α → (S × sphere (0 : Fin n → Q) 1) → ℝ :=
    fun f p ↦ (qC (J f ⟨p.1, hSK p.1.property⟩) p.2).re
  have hq : Continuous (fun p : KAJ.q2 (F := ℝ) hΩK α ×
      (S × sphere (0 : Fin n → Q) 1) ↦ q p.1 p.2) := by
    have hJ : Continuous (fun p : KAJ.q2 (F := ℝ) hΩK α ×
        (S × sphere (0 : Fin n → Q) 1) ↦ J p.1 ⟨p.2.1, hSK p.2.1.property⟩) :=
      continuous_eval.comp ((J.continuous.comp continuous_fst).prodMk (by fun_prop))
    exact qeD hJ (by fun_prop)
  have hopen := qvl q hq
  have he : {f : KAJ.q2 (F := ℝ) hΩK α | ∀ x : S,
      (KAC.q8 (KAJ.q1.value (qN hΩK α KAH.q3 f)
        ⟨x, hSK x.property⟩)).PosDef} = {f | ∀ p, 0 < q f p} := by
    ext f
    constructor
    · intro hf p
      exact (qba _
        (qJX hΩ hKΩ KAH.q3 f _)).mp (hf p.1)
          p.2 p.2.property
    · intro hf x
      apply (qba _
        (qJX hΩ hKΩ KAH.q3 f _)).mpr
      intro z hz
      exact hf (x, ⟨z, hz⟩)
  rw [he]
  exact hopen
end KAF
end
end
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAF
open KAH KAJ
theorem qq5218 {n s : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {Ω K : Set (q0 n s)} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : q0 n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (slots : Fin s → Q) (f : KAJ.q2 (F := ℝ) hΩK α)
    (hf : q6 e b (KAJ.qc (KAJ.q2.value f))) :
    q6 e b
      (KAJ.qc (KAJ.q1.value (qN hΩK α slots f))) := by
  apply KAJ.qmM hΩK hKΩ hΩper hKper (hf.q4 slots)
  intro x hx
  rw [KAJ.q1b _ (hΩK hx)]
  exact qiN hΩ hΩK α slots f hx
end KAF
end
end
section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAH KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω : Set (q0 n 4)} {r : q0 n 4 → ℝ}
  {hΩK : Ω ⊆ {x | r x ≤ 0}} {α : ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P} {C : Set V}
theorem qq5219
    (hΩ : IsOpen Ω) (hKΩ : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hrper : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (f : KAJ.q2 (F := ℝ) hΩK α)
    (hf : q6 e b (KAJ.qc (KAJ.q2.value f))) :
    (∀ x : {x | r x ≤ 0},
      (KAC.q8 (KAJ.q1.value (qN hΩK α KAH.q3 f) x)).PosDef) ↔
    (∀ x : q1S e b C r,
      (KAC.q8 (KAJ.q1.value (qN hΩK α KAH.q3 f)
        ⟨x, x.property.2⟩)).PosDef) := by
  constructor
  · exact fun h x ↦ h ⟨x, x.property.2⟩
  · intro h x
    let y := q2A e b x
    have hy : y ∈ q1S e b C r :=
      q4F e b hrper hbounded x.property
    have heq := (qq5218 hΩ hKΩ hΩper
      (hrper.comp (fun t ↦ t ≤ 0)) KAH.q3 f hf).representative x
    change KAJ.qc _ y =
      KAJ.qc _ (x : q0 n 4) at heq
    rw [KAJ.q1b _ hy.2, KAJ.q1b _ x.property] at heq
    rw [← heq]
    exact h ⟨y, hy⟩
end KAF
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAH KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def qgI
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) : Prop :=
  ∀ f : KAJ.q2L (K := D) (α := α) e lat,
    ∃ w : KAJ.q2 (F := ℝ) hΩD α, w ∈ KAJ.q2.q2a e lat ∧
      ∀ x, KAC.qr n (A x)
        (KAJ.q1.value (qN hΩD α KAH.q3 w) x) = KAJ.q1.value f.val x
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
      ∀ f : KAJ.q2L (K := D) (α := α) e lat,
      ∃ w : KAJ.q2 (F := ℝ) hΩD α, ‖w‖ ≤ C * ‖f‖ ∧
        w ∈ KAJ.q2.q2a e lat ∧
        ∀ x, KAC.qr n (A x)
          (KAJ.q1.value (qN hΩD α KAH.q3 w) x) = KAJ.q1.value f.val x) :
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
open KAH KAJ KAC
variable {m s : ℕ} {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6725 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6726 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6727 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6728 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6729 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem qq5302
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : KAJ.q2 (F := ℝ) hΩK α) :
    fderiv ℝ (q44 hα slots) f =
      (fderiv ℝ (KAJ.q3z hα m) (qN hΩK α slots f)).comp
        (qN hΩK α slots) := by
  let J := qN hΩK α slots
  have hF := ((KAJ.qja (X := K) hα m 1).differentiable
    (by norm_num) (J f)).hasFDerivAt
  have hchain : HasFDerivAt (q44 hα slots)
      ((fderiv ℝ (KAJ.q3z hα m) (J f)).comp J) f :=
    hF.comp f J.hasFDerivAt
  exact hchain.fderiv
theorem qKc
    (hα : 0 ≤ α) (slots : Fin s → Q) (f w : KAJ.q2 (F := ℝ) hΩK α) (x : K) :
    KAJ.q1.value (fderiv ℝ (q44 hα slots) f w) x =
      KAC.qr m
        (KAJ.q1.value (qN hΩK α slots f) x)
        (KAJ.q1.value (qN hΩK α slots w) x) := by
  rw [qq5302, ContinuousLinearMap.comp_apply]
  exact KAJ.qq4294 hα m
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
open KAH KAJ KAC
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (q0 m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : q0 m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance qq6730 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6731 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6732 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6733 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6734 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem qgJ
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : KAJ.q2 (F := ℝ) hΩK α)
    (hv : q6 e b (KAJ.qc (KAJ.q2.value v)))
    (u w : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) :
    (fderiv ℝ (q3J hΩ hKΩ hΩper hKper hα slots v hv) u w).val =
      fderiv ℝ (q44 hα slots) (v + u.val) w.val := by
  let X := KAJ.q2.qn (hΩK := hΩK) (α := α) e b
  let Y := KAJ.q2L (K := K) (α := α) e b
  let iX : X →L[ℝ] KAJ.q2 (F := ℝ) hΩK α :=
    (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  let iY : Y →L[ℝ] KAJ.q1 K ℝ α := (KAJ.q7N (K := K) (α := α) e b).subtypeL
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
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : KAJ.q2 (F := ℝ) hΩK α)
    (hv : q6 e b (KAJ.qc (KAJ.q2.value v)))
    (u w : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) (x : K) :
    KAJ.q1.value
      (fderiv ℝ (q3J hΩ hKΩ hΩper hKper hα slots v hv) u w).val x =
      KAC.qr m
        (KAJ.q1.value (qN hΩK α slots (v + u.val)) x)
        (KAJ.q1.value (qN hΩK α slots w.val) x) := by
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
open KAH KAC
theorem qgK {n : ℕ}
    (A : q0 n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : q0 n 4 → ℝ} {x : q0 n 4}
    (h : f =ᶠ[𝓝 x] g) : qM A f x = qM A g x := by
  simp only [qM, q40 KAH.q3 h]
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
open KAH KAC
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
open KAH KAJ KAC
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
    (u : KAJ.q2 (F := ℝ) hΩK α)
    (hu : u ∈ KAJ.q2.q2a e lat)
    (hLu : ∀ x : {x | r x ≤ 0}, KAC.qr n (A x)
      (KAJ.q1.value (qN hΩK α KAH.q3 u) x) = 0) :
    u = 0 := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hL (x) (hx : r x < 0) :
      qM A (KAJ.qc (KAJ.q2.value u)) x = 0 := by
    unfold qM
    rw [← qiN hΩ hΩK α KAH.q3 u hx]
    exact hLu ⟨x, hΩK hx⟩
  have hb (x) (hx : r x = 0) : KAJ.qc (KAJ.q2.value u) x = 0 := by
    rw [KAJ.q1b (KAJ.q2.value u) hx.le]
    exact hu.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false, not_false_eq_true])
  have hz := qKg e lat hC hr
    (KAJ.q2.q9D hΩ u) (KAJ.q3T _) hrper hu.2
    hbounded hA hL hrL hb
  apply KAJ.q2.q2D hclosure
  apply BoundedContinuousFunction.ext
  intro x
  change KAJ.q2.value u x = 0
  have h := hz x x.property
  simpa only [KAJ.q1b _ x.property] using h
end KAF
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAF
open KAH KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6735 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6736 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6737 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6738 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6739 {Ω K : Set (q0 n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) :=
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
    (L : KAJ.q2.qn (hΩK := hΩK) (α := α) e lat →L[ℝ] Z)
    (hL : ∀ w, L w = 0 → ∀ x : {x | r x ≤ 0},
      KAC.qr n (A x)
        (KAJ.q1.value (qN hΩK α KAH.q3 w.val) x) = 0) :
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
    (hα : 0 ≤ α) (v : KAJ.q2 (F := ℝ) hΩK α)
    (hv : q6 e lat (KAJ.qc (KAJ.q2.value v)))
    (u : KAJ.q2.qn (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (KAC.q8
      (KAJ.q1.value (qN hΩK α KAH.q3 (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hbarrier : ∀ x (hx : r x < 0), 0 < KAC.qr n
      (KAJ.q1.value (qN hΩK α KAH.q3 (v + u.val)) ⟨x, hΩK hx⟩)
      (q4 KAH.q3 r x)) :
    Function.Injective (fderiv ℝ (q3J
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα KAH.q3 v hv) u) := by
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  let F := q3J hΩ hclosure hΩper hKper hα KAH.q3 v hv
  let A : q0 n 4 → Matrix (Fin n) (Fin n) Q :=
    KAJ.qc (KAJ.q1.value (qN hΩK α KAH.q3 (v + u.val)))
  have hA : ∀ x, r x < 0 → (KAC.q8 (A x)).PosDef := by
    intro x hx
    dsimp [A]
    rw [KAJ.q1b _ (hΩK hx)]
    exact hpos x hx
  have hrL : ∀ x, r x < 0 → 0 < qM A r x := by
    intro x hx
    change 0 < KAC.qr n (A x) (q4 KAH.q3 r x)
    dsimp [A]
    rw [KAJ.q1b _ (hΩK hx)]
    exact hbarrier x hx
  change Function.Injective (fderiv ℝ F u)
  refine qq5308 e lat hC hr hrper hbounded hclosure
    A hA hrL (hΩK := hΩK) (α := α) (fderiv ℝ F u) ?_
  intro w hw x
  dsimp [A]
  rw [KAJ.q1b _ x.property]
  have heq := qKd
    hΩ hclosure hΩper hKper hα KAH.q3 v hv u w x
  have heq0 : KAJ.q1.value (fderiv ℝ F u w).val x = 0 := by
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
open KAH KAJ KAC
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
    (hα : 0 ≤ α) (v : KAJ.q2 (F := ℝ) hΩK α)
    (hv : q6 e lat (KAJ.qc (KAJ.q2.value v)))
    (u : KAJ.q2.qn (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (KAC.q8
      (KAJ.q1.value (qN hΩK α KAH.q3 (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef) :
    Function.Injective (fderiv ℝ (q3J
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα KAH.q3 v hv) u) := by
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
open KAH KAJ KAC
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6740 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6741 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6742 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : Module ℝ (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6743 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩD α) :=
  NormedSpace.toIsBoundedSMul
local instance qq6744 {Ω D : Set (q0 n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩD α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem qq5311
    (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (q0 n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : q6 e lat (fun x ↦ x ∈ Ω))
    (hDp : q6 e lat (fun x ↦ x ∈ D))
    (hα : 0 ≤ α) (v : KAJ.q2 (F := ℝ) hΩD α)
    (hv : q6 e lat (KAJ.qc (KAJ.q2.value v)))
    (u : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat)
    (hsolve : qgI e lat hΩD α
      (fun x ↦ KAJ.q1.value (qN hΩD α KAH.q3 (v + u.val)) x)) :
    Function.Surjective (fderiv ℝ
      (q3J hΩ hclosure hΩp hDp hα KAH.q3 v hv) u) := by
  intro f
  obtain ⟨w, hw, hwe⟩ := hsolve f
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply KAJ.q1.q2D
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
open KAH KAJ KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
open Filter
open scoped Topology
def LinearControl {m : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin m × Fin 4) ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P)
    (r : EuclideanSpace ℝ (Fin m × Fin 4) → ℝ) : Prop :=
  let E := EuclideanSpace ℝ (Fin m × Fin 4)
  let T := fun f : E → ℝ => ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (L.symm ((L x).1 + (l:P),(L x).2)) = f x
  let M := fun (f : E → ℝ) x => KAC.q8
    (KAF.q4 KAH.q3 f x)
  let d := fun (f : E → ℝ) x => KAC.qa m
    (KAF.q4 KAH.q3 f x)
  ∀ α : ℝ, 0 < α → α < 1 → ∀ ψ : E → ℝ, ContDiff ℝ 3 ψ → T ψ →
    (∀ x, r x ≤ 0 → (M ψ x).PosDef) → (linearConstant m L b r ψ α).exists.choose < ⊤
omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 2400000 in
theorem qq5315
    (hn : 1 ≤ n) (e : q0 n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : q0 n 4 → ℝ} [hlin : Fact (LinearControl e lat r)] (hr : ContDiff ℝ ∞ r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : q0 n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : q6 e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : KAJ.q2L (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : KAJ.q2 (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ KAJ.q2.q2a e lat ∧
        ∀ x : {x | r x ≤ 0}, KAC.qr n (q4 KAH.q3 ψ x)
          (KAJ.q1.value (qN hΩD α KAH.q3 v) x) =
            KAJ.q1.value f.val x := by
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
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : q0 n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : q6 e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef)
    (v : KAJ.q2 (F := ℝ) hΩD α)
    (hv : q6 e lat (KAJ.qc (KAJ.q2.value v)))
    (u : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      KAJ.q1.value (qN hΩD α KAH.q3 (v + u.val)) x =
        q4 KAH.q3 ψ x) :
    ∃ L : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
        KAJ.q2L (K := {x | r x ≤ 0}) (α := α) e lat,
      fderiv ℝ (q3J
        (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAH.q3 v hv) u =
          L.toContinuousLinearMap := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr.continuous continuous_const⟩
  let X := KAJ.q2.qn (hΩK := hΩD) (α := α) e lat
  let Y := KAJ.q2L (K := {x | r x ≤ 0}) (α := α) e lat
  let T : X →L[ℝ] Y := fderiv ℝ (q3J
    (isOpen_lt hr.continuous continuous_const) hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAH.q3 v hv) u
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
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAH KAJ KAC
theorem qq5316
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} (hF : ContDiff ℝ ∞ F) (u : X) (L : X ≃L[ℝ] Y)
    (hL : fderiv ℝ F u = L.toContinuousLinearMap)
    {O : Set X} (hO : IsOpen O) (hu : u ∈ O) :
    ∀ᶠ f in 𝓝 (F u), ∃ w ∈ O, F w = f ∧ (fderiv ℝ F w).IsInvertible := by
  obtain ⟨G,hG,hGu,hbranch,_⟩ := qq5216 hF u L hL
  have hGt : Tendsto G (𝓝 (F u)) (𝓝 u) := by
    simpa only [ContinuousAt,hGu] using hG.continuousAt
  filter_upwards [hbranch,hGt.eventually (hO.mem_nhds hu)] with f hf hp
  exact ⟨G f,hp,hf⟩
private theorem qq5317 (X : Type*) [NormedAddCommGroup X] :
    ContinuousAdd X := inferInstance
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6745 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6746 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6747 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6748 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6749 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6750 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6751 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6752 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
local instance qq6753 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
local instance qq6754 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousAdd (KAJ.q2 (F := ℝ) hΩD α) := qq5317 _
def qq5318
    {Ω D : Set (q0 n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : q6 e lat (fun x => x ∈ Ω))
    (hDp : q6 e lat (fun x => x ∈ D))
    (hα : 0 ≤ α) (v : KAJ.q2 (F := ℝ) hΩD α)
    (hvp : q6 e lat (KAJ.qc (KAJ.q2.value v)))
    (u : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat) : Prop :=
  let F := q3J hΩ hclosure hΩp hDp hα KAH.q3 v hvp
  ∀ᶠ f in 𝓝 (F u), ∃ w : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat,
    (∀ x : D, (KAC.q8 (KAJ.q1.value
      (qN hΩD α KAH.q3 (v+w.val)) x)).PosDef) ∧
    F w = f ∧ (fderiv ℝ F w).IsInvertible
theorem qq5319
    {Ω : Set (q0 n 4)} {r : (q0 n 4) → ℝ} {hΩD : Ω ⊆ {x | r x ≤ 0}} {α : ℝ}
    (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V}
    (hΩ : IsOpen Ω) (hclosure : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩp : q6 e lat (fun x => x ∈ Ω))
    (hr : Continuous r) (hrp : q6 e lat r)
    (hK : IsCompact K) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (v : KAJ.q2 (F := ℝ) hΩD α)
    (hvp : q6 e lat (KAJ.qc (KAJ.q2.value v)))
    (u : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat)
    (hpos : ∀ x : {x | r x ≤ 0}, (KAC.q8 (KAJ.q1.value
      (qN hΩD α KAH.q3 (v+u.val)) x)).PosDef)
    (L : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
      KAJ.q2L (K := {x | r x ≤ 0}) (α := α) e lat)
    (hL : fderiv ℝ (q3J hΩ hclosure hΩp
      (hrp.comp (fun t => t ≤ 0)) hα KAH.q3 v hvp) u = L.toContinuousLinearMap) :
    qq5318 e lat hΩ hclosure hΩp
      (hrp.comp (fun t => t ≤ 0)) hα v hvp u := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  let F := q3J hΩ hclosure hΩp
    (hrp.comp (fun t => t ≤ 0)) hα KAH.q3 v hvp
  let O : Set (KAJ.q2.qn (hΩK := hΩD) (α := α) e lat) :=
    {w | ∀ x : q1S e lat K r, (KAC.q8 (KAJ.q1.value
      (qN hΩD α KAH.q3 (v+w.val)) ⟨x,x.property.2⟩)).PosDef}
  have hO : IsOpen O := (qq5217
    (hΩK := hΩD) (α := α) hΩ hclosure
    (q3Y e lat hK hr) inter_subset_right).preimage
      (continuous_const.add continuous_subtype_val)
  have huO : u ∈ O := fun x => hpos ⟨x,x.property.2⟩
  have hF : ContDiff ℝ ∞ F := qEi
    hΩ hclosure hΩp (hrp.comp (fun t => t ≤ 0)) hα KAH.q3 v hvp
  have he := qq5316 hF u L hL hO huO
  filter_upwards [he] with f hf
  obtain ⟨w,hp,hf⟩ := hf
  refine ⟨w,?_,hf⟩
  apply (qq5219 hΩ hclosure hΩp hrp hbounded (v+w.val) ?_).mpr hp
  change q6 e lat
    (KAJ.qc (KAJ.q2.value v+KAJ.q2.value w.val))
  rw [KAJ.qfW]
  exact hvp.add w.property.2
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF
open KAH KAJ KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6755 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6756 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6757 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6758 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qR.qjj
    {e : (q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (q0 n 4) → ℝ}
    (s : qR e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 2 B₀) (hF₀ : Continuous F₀) (hF₁ : Continuous F₁) :
    ∀ x, r x ≤ 0 → KAC.qa n
      (q4 KAH.q3 (fun y => B₀ y+s.u y) x) = q1a F₀ F₁ s.t x := by
  apply qdl hr hreg
    (qcr KAH.q3 (hB₀.add (s.smooth.of_le (by norm_num))))
    ((continuous_const.mul hF₀).add (continuous_const.mul hF₁))
  intro x hx
  exact s.equation x (q8Y hreg hx)
theorem qR.qgc
    {e : (q0 n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (q0 n 4) → ℝ}
    (s : qR e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 2 B₀) (hF₀ : Continuous F₀) (hF₁ : Continuous F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∀ x, r x ≤ 0 →
      (KAC.q8 (q4 KAH.q3 (fun y => B₀ y+s.u y) x)).PosDef :=
  qgb hr hreg
    (hB₀.add (s.smooth.of_le (by norm_num)))
    ((continuous_const.mul hF₀).add (continuous_const.mul hF₁))
    (fun x hx => q9N (hpos₀ x hx) (hpos₁ x hx) s.parameter) s.positive s.equation
def qq5320
    (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (B : KAJ.q2 (F := ℝ) hΩD α) (s : qR e lat r B₀ F₀ F₁)
    (u : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat) : Prop :=
  ∀ x : {x | r x ≤ 0}, KAJ.q1.value
    (qN hΩD α KAH.q3 (B+u.val)) x =
      q4 KAH.q3 (fun y => B₀ y+s.u y) x
theorem qR.qq5321
    (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : Continuous r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hB₀ : ContDiff ℝ 2 B₀) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B : KAJ.q2 (F := ℝ) hΩD α)
    (hB₂ : ∀ x : {x | r x ≤ 0}, KAJ.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x)
    (s : qR e lat r B₀ F₀ F₁) :
    ∃ u : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat,
      qq5320 e lat B s u := by
  obtain ⟨U,_,_,_,_,_,hU₂,hU⟩ := qt8 e lat hK hr hrp hbounded
    s.u (s.smooth.of_le (by norm_num)) s.periodic s.zero hα hα1
  refine ⟨⟨U,hU⟩,?_⟩
  intro x
  apply q7u KAH.q3 (B+U) _ x
  change KAJ.q2.qt B x+KAJ.q2.qt U x = _
  rw [hB₂,hU₂]
  exact (qgd hB₀ (s.smooth.of_le (by norm_num)) x).symm
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology
namespace KAF
open KAJ
private theorem qq5322 (X : Type*) [NormedAddCommGroup X] :
    ContinuousAdd X := inferInstance
private theorem qq5323 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ContinuousSMul ℝ X := inferInstance
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6759 {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} :
    ContinuousAdd (KAJ.q2L (K := D) (α := α) e lat) :=
  qq5322 (KAJ.q2L (K := D) (α := α) e lat)
local instance qq6760 {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} :
    ContinuousSMul ℝ (KAJ.q2L (K := D) (α := α) e lat) :=
  qq5323 (KAJ.q2L (K := D) (α := α) e lat)
theorem qKh
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfp : q6 e lat f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : KAJ.q2L (K := {x | r x ≤ 0}) (α := α) e lat,
      ∀ x : {x | r x ≤ 0}, KAJ.q1.value T.val x = f x := by
  obtain ⟨T,hT⟩ := q7l e lat hK hr hrp hbounded f hf hfp hα hα1
  refine ⟨⟨T,?_⟩,hT⟩
  intro x l
  let y := e.symm ((e x).1+(l : P),(e x).2)
  have hy : r y = r x := hrp x l
  by_cases hx : r x ≤ 0
  · have hy' : r y ≤ 0 := hy ▸ hx
    change KAJ.qc (KAJ.q1.value T) y = KAJ.qc (KAJ.q1.value T) x
    rw [KAJ.q1b (KAJ.q1.value T)
      (show y ∈ {x | r x ≤ 0} from hy'),KAJ.q1b (KAJ.q1.value T)
      (show x ∈ {x | r x ≤ 0} from hx),hT,hT]
    exact hfp x l
  · have hy' : ¬ r y ≤ 0 := hy ▸ hx
    change KAJ.qc _ y = KAJ.qc _ x
    simp only [KAJ.qc,q5y,Set.mem_ofPred_eq,dif_neg hx,dif_neg hy']
def qol {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : KAJ.q2L (K := D) (α := α) e lat) (t : ℝ) :
    KAJ.q2L (K := D) (α := α) e lat :=
  (1-t) • F₀+t • F₁
omit [ProperSpace E] [Fintype ι] in
theorem qq5324 {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : KAJ.q2L (K := D) (α := α) e lat) :
    Continuous (qol F₀ F₁) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
omit [ProperSpace E] [Fintype ι] in
theorem qKi {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : KAJ.q2L (K := D) (α := α) e lat)
    {f₀ f₁ : E → ℝ} (h₀ : ∀ x : D, KAJ.q1.value F₀.val x = f₀ x)
    (h₁ : ∀ x : D, KAJ.q1.value F₁.val x = f₁ x) (t : ℝ) (x : D) :
    KAJ.q1.value (qol F₀ F₁ t).val x = q1a f₀ f₁ t x := by
  change (1-t)*KAJ.q1.value F₀.val x+t*KAJ.q1.value F₁.val x = _
  rw [h₀,h₁]
  rfl
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF
open KAH KAJ KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6761 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6762 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6763 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6764 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6765 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6766 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6767 {Ω D : Set (q0 n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
def qq5325
    (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r : (q0 n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hrp : q6 e lat r) (hα : 0 ≤ α)
    (B : KAJ.q2 (F := ℝ) hΩD α)
    (hBp : q6 e lat (KAJ.qc (KAJ.q2.value B)))
    (F₀ F₁ : (q0 n 4) → ℝ) (t : ℝ)
    (u : KAJ.q2.qn (hΩK := hΩD) (α := α) e lat) : Prop :=
  (∀ x : {x | r x ≤ 0}, (KAC.q8 (KAJ.q1.value
    (qN hΩD α KAH.q3 (B+u.val)) x)).PosDef) ∧
  (∀ x : {x | r x ≤ 0}, KAC.qa n (KAJ.q1.value
    (qN hΩD α KAH.q3 (B+u.val)) x) = q1a F₀ F₁ t x) ∧
  (fderiv ℝ (q3J hΩ hclosure
    (hrp.comp (fun t => t < 0)) (hrp.comp (fun t => t ≤ 0)) hα KAH.q3 B hBp) u).IsInvertible
theorem qR.qq5326
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} [hlin : Fact (LinearControl e lat r)] {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 1 F₀) (hF₁ : ContDiff ℝ 1 F₁)
    (hrp : q6 e lat r) (hB₀p : q6 e lat B₀)
    (hF₀p : q6 e lat F₀) (hF₁p : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hα : 0 < α) (hα1 : α < 1) (B : KAJ.q2 (F := ℝ) hΩD α)
    (hBp : q6 e lat (KAJ.qc (KAJ.q2.value B)))
    (hB₂ : ∀ x : {x | r x ≤ 0}, KAJ.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x)
    (s : qR e lat r B₀ F₀ F₁) :
    ∀ᶠ t in 𝓝 s.t, ∃ u, qq5325 e lat hΩ hclosure hrp hα.le B hBp F₀ F₁ t u := by
  obtain ⟨u,hu⟩ := s.qq5321 e lat hK hr.continuous hrp hbounded
    (hB₀.of_le (by norm_num)) hα.le hα1.le B hB₂
  have hψ : ContDiff ℝ 3 (fun y => B₀ y+s.u y) := (hB₀.add s.smooth).of_le (by norm_num)
  have hp := s.qgc (hr.of_le (by simp)) hreg (hB₀.of_le (by norm_num))
    hF₀.continuous hF₁.continuous hpos₀ hpos₁
  obtain ⟨L,hL⟩ := qok
    (hΩD := hΩD) hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1
    (fun y => B₀ y+s.u y) hψ (hB₀p.add s.periodic) hp B hBp u hu
  have hpu : ∀ x : {x | r x ≤ 0}, (KAC.q8 (KAJ.q1.value
      (qN hΩD α KAH.q3 (B+u.val)) x)).PosDef := by
    intro x
    rw [hu x]
    exact hp x x.property
  have he := qq5319
    e lat hΩ hclosure (hrp.comp (fun t => t < 0)) hr.continuous hrp hK hbounded hα.le B hBp u hpu L hL
  obtain ⟨f₀,hf₀⟩ := qKh e lat hK hr.continuous hrp hbounded F₀ hF₀ hF₀p hα.le hα1.le
  obtain ⟨f₁,hf₁⟩ := qKh e lat hK hr.continuous hrp hbounded F₁ hF₁ hF₁p hα.le hα1.le
  let F := q3J hΩ hclosure (hrp.comp (fun t => t < 0))
    (hrp.comp (fun t => t ≤ 0)) hα.le KAH.q3 B hBp
  have hFu : F u = qol f₀ f₁ s.t := by
    apply Subtype.ext
    apply KAJ.q1.q2D
    apply BoundedContinuousFunction.ext
    intro x
    change KAJ.q1.value (q44 hα.le KAH.q3 (B+u.val)) x = _
    rw [q44,KAJ.qaS,hu x,qKi f₀ f₁ hf₀ hf₁]
    exact s.qjj (hr.of_le (by simp)) hreg (hB₀.of_le (by norm_num))
      hF₀.continuous hF₁.continuous x x.property
  have ht : Tendsto (qol f₀ f₁) (𝓝 s.t) (𝓝 (F u)) := by
    rw [hFu]
    exact (qq5324 f₀ f₁).tendsto s.t
  filter_upwards [ht.eventually he] with t ht
  obtain ⟨w,hwp,hwF,hwi⟩ := ht
  refine ⟨w,hwp,?_,hwi⟩
  intro x
  have hx := congrArg (fun f => KAJ.q1.value f.val x) hwF
  change KAJ.q1.value (q44 hα.le KAH.q3 (B+w.val)) x = _ at hx
  rw [q44,KAJ.qaS] at hx
  exact hx.trans (qKi f₀ f₁ hf₀ hf₁ t x)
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
theorem qq5327 {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (v : E) :
    ContDiff ℝ ∞ (fun tx : ℝ × E ↦ q5o η v tx.1 tx.2) := by
  exact contDiff_snd.add ((contDiff_fst.mul (hη.comp contDiff_snd)).smul contDiff_const)
theorem qq5328 (η : E → ℝ) (v x : E) : q5o η v 0 x = x := by
  simp [q5o]
theorem qKj {η : E → ℝ} (v : E) (t : ℝ) {x : E} (hx : η x = 0) :
    q5o η v t x = x := by simp [q5o, hx]
theorem qq5329 (η : E → ℝ) (v : E) (t : ℝ)
    (ℓ : E →L[ℝ] ℝ) (hv : ℓ v = 0) (x : E) :
    ℓ (q5o η v t x) = ℓ x := by simp [q5o, hv]
theorem qq5330 {η : E → ℝ} {K : NNReal}
    (hη : LipschitzWith K η) (v : E) (t : ℝ) :
    LipschitzWith (‖t‖₊ * K * ‖v‖₊) (fun x ↦ (t * η x) • v) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul]
  change |t| * |η x - η y| * ‖v‖ ≤ (|t| * (K : ℝ) * ‖v‖) * ‖x-y‖
  calc
    _ ≤ |t| * ((K : ℝ) * ‖x-y‖) * ‖v‖ := by
      gcongr
      simpa only [Real.norm_eq_abs] using hη.norm_sub_le x y
    _ = _ := by ring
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
theorem qq5332 {G P : E → E} {ρ η : E → ℝ}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hρ : ContDiff ℝ ∞ ρ) (hη : ContDiff ℝ ∞ η) (v : E) :
    ContDiff ℝ ∞ (fun p : ℝ × E ↦ q97 G P ρ η v p.1 p.2) := by
  exact (hρ.comp contDiff_snd).smul
    ((hG.comp ((qq5327 hη v).comp
      (contDiff_fst.prodMk (hP.comp contDiff_snd)))).sub (hG.comp (hP.comp contDiff_snd)))
theorem qq5333 (G P : E → E) (ρ η : E → ℝ) (v x : E) :
    q97 G P ρ η v 0 x = 0 := by
  simp [q97, qq5328]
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem qq5337 (M : ℝ) (hM : 0 ≤ M) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d → ∀ B : E →L[ℝ] E,
      ‖B‖ ≤ M → (ContinuousLinearMap.id ℝ E + t • B).IsInvertible := by
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  refine ⟨ε / (M + 1), div_pos hε (by positivity), ?_⟩
  intro t ht B hB
  apply hball
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc
    |t| * ‖B‖ ≤ |t| * M := mul_le_mul_of_nonneg_left hB (abs_nonneg t)
    _ ≤ |t| * (M + 1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp ht
omit [CompleteSpace E] in
theorem qq5338 {g : E → E} (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ y + t • g y) x =
      ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x := by
  exact ((hasFDerivAt_id x).add ((hg x).hasFDerivAt.const_smul t)).fderiv
theorem qq5339 [Nontrivial E]
    {g : E → E} {K : NNReal} (hg : ContDiff ℝ ∞ g) (hK : LipschitzWith K g) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ x + t • g x)) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (fun x ↦ x + p.1 • g x) p.2)
        {p | |p.1| < d} := by
  obtain ⟨d, hd, hderiv⟩ := qq5337 (E := E) (K : ℝ) K.coe_nonneg
  let a : ℝ := min d ((K + 1 : ℝ)⁻¹)
  have ha : 0 < a := lt_min hd (inv_pos.mpr (by positivity))
  have hbij (t : ℝ) (ht : |t| < a) : Function.Bijective (fun x ↦ x + t • g x) := by
    have hc : ‖t‖₊ * K < 1 := by
      change |t| * (K : ℝ) < 1
      have hta : |t| < (K + 1 : ℝ)⁻¹ := lt_of_lt_of_le ht (min_le_right _ _)
      calc
        |t| * (K : ℝ) ≤ |t| * (K + 1 : ℝ) := by gcongr; linarith
        _ < 1 := (lt_div_iff₀ (by positivity : 0 < (K : ℝ) + 1)).mp (by simpa only [one_div] using hta)
    have hl : LipschitzWith (‖t‖₊ * K) (fun x ↦ t • g x) := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro x y
      rw [← smul_sub, norm_smul]
      change ‖t‖ * ‖g x - g y‖ ≤ (‖t‖ * (K : ℝ)) * ‖x-y‖
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK.norm_sub_le x y) (norm_nonneg t)
    obtain ⟨H, hH⟩ := qvr
      (fun x ↦ t • g x) hl hc
    have heq : (fun x ↦ x + t • g x) = H := funext (fun x ↦ (hH x).symm)
    rw [heq]
    exact H.bijective
  refine ⟨a, ha, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply qt1 (fun p : ℝ × E ↦ p.2 + p.1 • g p.2) (by simp)
  · have hopen : IsOpen {t : ℝ | |t| < a} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add (contDiff_fst.smul (hg.comp contDiff_snd))).contDiffAt
  · rw [qq5338 (hg.differentiable (by simp))]
    exact hderiv p.1 (lt_of_lt_of_le hp (min_le_left _ _)) _
      (norm_fderiv_le_of_lipschitz ℝ hK)
theorem qq5340 [Nontrivial E]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (v : E) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (q5o η v t)) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (q5o η v p.1) p.2)
        {p | |p.1| < d} := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hη (by simp)
  have hl : LipschitzWith (K * ‖v‖₊) (fun x ↦ η x • v) := by
    simpa using qq5330 hK v 1
  have he (t : ℝ) : q5o η v t = fun x ↦ x + t • (η x • v) := by
    funext x
    simp only [q5o, mul_smul]
  simp_rw [he]
  exact qq5339 (g := fun x ↦ η x • v)
    (hη.smul contDiff_const) hl
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem qvt {h : ℝ × E → E} (hh : Differentiable ℝ h) (t : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ h (t, y)) x =
      (fderiv ℝ h (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hh (t, x)).hasFDerivAt.comp x hi).fderiv
omit [CompleteSpace E] in
theorem qvu
    {h : ℝ × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < ε := by
  let D : ℝ × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hD : Continuous D :=
    (hh.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice (t : ℝ) (x : E) : fderiv ℝ (fun y ↦ h (t, y)) x = D (t, x) :=
    qvt (hh.differentiable (by simp)) t x
  have hDzero (x : E) : D (0, x) = 0 := by
    rw [← hslice]
    have he : (fun y ↦ h (0, y)) = fun _ ↦ (0 : E) := funext hzero
    rw [he]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  have hk : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖D (t, x)‖ < ε := by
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
    {h : ℝ × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ x + h (t, x))) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (fun x ↦ x + h (p.1, x)) p.2)
        {p | |p.1| < d} := by
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  let c : NNReal := ⟨min (1/2) ε, lt_min (by norm_num) hε |>.le⟩
  have hc : 0 < (c : ℝ) := lt_min (by norm_num) hε
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (qvu hh hK hs hzero hc)
  have hsmall (t : ℝ) (ht : |t| < d) (x : E) :
      ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < (c : ℝ) := by
    apply hb
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  have hbij (t : ℝ) (ht : |t| < d) : Function.Bijective (fun x ↦ x + h (t, x)) := by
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
  apply qt1 (fun p : ℝ × E ↦ p.2 + h p) (by simp)
  · have hopen : IsOpen {t : ℝ | |t| < d} := isOpen_lt continuous_abs continuous_const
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
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
open KAM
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
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    (p : ℝ × E) {q : ℕ∞ω} (hh : ∀ z, ContDiffAt ℝ q h (p.1, p.2 + L z)) :
    ContDiffAt ℝ q (fun a : ℝ × E ↦ KAM.q5F L (fun x ↦ h (a.1, x)) a.2) p := by
  classical
  obtain ⟨U, hU, hfin⟩ := qvv L hL hK p.2
  have heq : (fun a : ℝ × E ↦ KAM.q5F L (fun x ↦ h (a.1, x)) a.2) =ᶠ[𝓝 p]
      (fun a ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hU] with a ha
    apply tsum_eq_sum
    intro z hz
    apply hs
    intro hmem
    exact hz (hfin.mem_toFinset.mpr ⟨a.2, hmem, ha⟩)
  have hf : ContDiffAt ℝ q (fun a : ℝ × E ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) p := by
    apply ContDiffAt.sum
    intro z hz
    exact (hh z).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  exact hf.congr_of_eventuallyEq heq
theorem qvw
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    {I : Set ℝ} (hI : IsOpen I) {q : ℕ∞ω}
    (hh : ContDiffOn ℝ q h {p | p.1 ∈ I}) :
    ContDiffOn ℝ q (fun a : ℝ × E ↦ KAM.q5F L (fun x ↦ h (a.1, x)) a.2)
      {p | p.1 ∈ I} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply qk9 L hL hK h hs p
  intro z
  exact (hh (p.1, p.2 + L z) hp).contDiffAt
    ((hI.preimage continuous_fst).mem_nhds hp)
theorem qka
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) {q : ℕ∞ω}
    (hh : ContDiff ℝ q h) :
    ContDiff ℝ q (fun a : ℝ × E ↦ KAM.q5F L (fun x ↦ h (a.1, x)) a.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact qk9 L hL hK h hs p (fun _ ↦ hh.contDiffAt)
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
open KAM
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [AddCommGroup T]
theorem qkb
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (h : ℝ × E → E) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (q4g L (fun x ↦ h (t, x)))) ∧
      ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ Function.invFun (q4g L (fun x ↦ h (p.1, x))) p.2)
        {p | |p.1| < d} := by
  classical
  obtain ⟨d, hd, hbij, hInv⟩ := qoo hh hK hs hzero
  let g : ℝ × E → E := fun p ↦
    if |p.1| < d then Function.invFun (fun x ↦ x + h (p.1, x)) p.2 - p.2 else 0
  have hfg (t : ℝ) (ht : |t| < d) (x : E) :
      (x + g (t, x)) + h (t, x + g (t, x)) = x := by
    have he := Function.invFun_eq ((hbij t ht).surjective x)
    simpa only [g, if_pos ht, add_sub_cancel] using he
  have hgf (t : ℝ) (ht : |t| < d) (x : E) :
      (x + h (t, x)) + g (t, x + h (t, x)) = x := by
    apply (hbij t ht).injective
    exact hfg t ht (x + h (t, x))
  have gs : ∀ t x, x ∉ K → g (t, x) = 0 := by
    intro t x hx
    by_cases ht : |t| < d
    · have he : x + g (t, x) = x := by
        apply (hbij t ht).injective
        dsimp only
        rw [hfg t ht, hs t x hx, add_zero]
      exact (add_eq_left.mp he)
    · simp [g, ht]
  have hI : IsOpen {t : ℝ | |t| < d} := isOpen_lt continuous_abs continuous_const
  have hg : ContDiffOn ℝ ∞ g {p | |p.1| < d} := by
    apply (hInv.sub contDiffOn_snd).congr
    intro p hp
    change |p.1| < d at hp
    simp [g, hp]
  have hperbij (t : ℝ) (ht : |t| < d) :
      Function.Bijective (q4g L (fun x ↦ h (t, x))) :=
    qKo L _ _ (hs t) (gs t) hdis (hgf t ht) (hfg t ht)
  refine ⟨d, hd, hperbij, ?_⟩
  have hpG : ContDiffOn ℝ ∞
      (fun p : ℝ × E ↦ q4g L (fun x ↦ g (p.1, x)) p.2)
      {p | |p.1| < d} := by
    exact contDiffOn_snd.add (qvw L hL hK g gs hI hg)
  apply hpG.congr
  intro p hp
  apply (hperbij p.1 hp).injective
  rw [Function.invFun_eq ((hperbij p.1 hp).surjective p.2)]
  exact (qoq L _ _ (gs p.1) (hs p.1) hdis (hfg p.1 hp) p.2).symm
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
open KAM KAE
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
    (v : E) (hv : ℓ v = 0) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : ℝ, |t| < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : ℝ × E ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : E))]
        (fun p ↦ G (p.2 + p.1 • v))) := by
  classical
  obtain ⟨hPa, R₀, hR₀, U, hU, haU, hRU, hGP, hPU⟩ :=
    KAE.qbT (hP.of_le (by simp)) (hG.of_le (by simp))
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
  let h : ℝ × E → E := fun p ↦ q97 G P ρ η v p.1 p.2
  have hh : ContDiff ℝ ∞ h := qq5332 hG hP hρ hη v
  have hs : ∀ t x, x ∉ K → h (t, x) = 0 := by
    intro t x hx
    exact qvs G P ρ η v t
      (hρoff x (le_of_not_ge hx))
  have hz : ∀ x, h (0, x) = 0 := qq5333 G P ρ η v
  obtain ⟨d₀, hd₀, hb, hInv⟩ := qkb L hL hK hdis h hh hs hz
  obtain ⟨d₁, hd₁, hsb, _⟩ := qq5340 hη hηc v
  let d : ℝ := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  let Φ : ℝ × E → E := fun p ↦ q4g L (fun x ↦ h (p.1, x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (qka L hL hK h hs hh)
  refine ⟨Φ, d, hd, hΦ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change x + (∑' z, h (0, x + L z)) = x
    simp only [hz, tsum_zero, add_zero]
  · intro t ht
    exact hb t (ht.trans_le (min_le_left _ _))
  · apply hInv.mono
    intro p hp
    change |p.1| < d₀
    exact (show |p.1| < d from hp).trans_le (min_le_left _ _)
  · intro t x z
    exact qop L _ z x
  · intro t ht x
    apply qKp L _ r (hs t) hdis hrp
    intro y
    apply qKk G P ρ η r v t hρU hηW hPU hGP
    · intro z hz hne
      rw [← hGP z hz]
      exact hplateau (P z) hne
    · exact (hsb t (ht.trans_le (min_le_right _ _))).injective
    · exact hlevel
    · exact hv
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
    change G p.2 + ρ (G p.2) • (G (q5o η v p.1 (P (G p.2))) - G (P (G p.2))) = _
    change P (G p.2) = p.2 at hpg
    rw [hrho, one_smul, hpg]
    simp only [q5o, heta, mul_one, add_sub_cancel]
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
open KAM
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
    {a : E} (ha : a ∈ S) (v : E) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, x ∉ S → Φ (t,x) = x) ∧
      (∀ t : ℝ, |t| < d → ∀ x, Φ (t,x) ∈ S ↔ x ∈ S) ∧
      ((fun p : ℝ × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v)) := by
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
  let h : ℝ × E → E := fun p ↦ p.1 • (b p.2 • v)
  have hh : ContDiff ℝ ∞ h := contDiff_fst.smul ((b.contDiff.comp contDiff_snd).smul contDiff_const)
  have hs (t : ℝ) (x : E) (hx : x ∉ K) : h (t,x) = 0 := by
    have hxb : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
    simp only [h,hxb,zero_smul,smul_zero]
  have hz (x : E) : h (0,x) = 0 := by simp [h]
  obtain ⟨d,hd,hbij,hi⟩ := qkb L hL hK hdis h hh hs hz
  let Φ : ℝ × E → E := fun p ↦ q4g L (fun x ↦ h (p.1,x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (qka L hL hK h hs hh)
  have hoff (t : ℝ) (x : E) (hx : x ∉ S) : Φ (t,x) = x := by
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
    exact qvy (hbij t ht).injective (hoff t) x
  · have hb : closedBall a (R/2) ∈ 𝓝 a := closedBall_mem_nhds a (by positivity)
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ),a)).eventually hb] with p hp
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
    {a : E} (ha : r a < 0) (v : E) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, 0 ≤ r x → Φ (t,x) = x) ∧
      (∀ t : ℝ, |t| < d → ∀ x,
        (r (Φ (t,x)) < 0 ↔ r x < 0) ∧ (r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)) ∧
      ((fun p : ℝ × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    qvz L hLi hL {x | r x < 0}
      (isOpen_lt hr continuous_const) (by intro x z; simp only [Set.mem_ofPred_eq,hrp x z]) ha v
  refine ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,?_,?_,hgerm⟩
  · intro t x hx
    exact hoff t x (not_lt.mpr hx)
  · intro t ht x
    have hlt : r (Φ (t,x)) < 0 ↔ r x < 0 := hdom t ht x
    refine ⟨hlt,?_⟩
    by_cases hx : r x < 0
    · exact ⟨fun _ ↦ hx.le,fun _ ↦ (hlt.mpr hx).le⟩
    · rw [hoff t x hx]
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace KAF
open KAJ
variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance qq6768 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance qq6769 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance qq6770 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance qq6771 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem qKq (L : X →L[ℝ] Y) {u : ℝ → X} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ L (u s)) t = L (deriv u t) :=
  (L.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv
theorem qq5341 (L : X →L[ℝ] Y) {u : ℝ → X} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) :
    deriv (deriv (fun s ↦ L (u s))) t = L (deriv (deriv u) t) := by
  have he : deriv (fun s ↦ L (u s)) =ᶠ[𝓝 t] fun s ↦ L (deriv u s) := by
    filter_upwards [hu.eventually (by norm_num)] with s hs
    exact qKq L (hs.differentiableAt (by norm_num))
  rw [he.deriv_eq]
  exact qKq L ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
theorem qor {f : E → F} {x : E} (v : E)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hp.comp_hasDerivAt 0 hl).deriv
theorem qq5342 {f : E → F} {x : E} (v : E)
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  have hcont : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ ↦ x + t • v) from by fun_prop).tendsto 0
  have he : deriv (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ f (x + t • v) v := by
    filter_upwards [hcont.eventually (hf.eventually (by norm_num))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  rw [he.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hd.hasFDerivAt
  rw [qor v hv.differentiableAt, hv.fderiv]
  rfl
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6772 : NormedAddCommGroup (KAJ.q2 (F := F) hΩK α) := inferInstance
local instance qq6773 : NormedSpace ℝ (KAJ.q2 (F := F) hΩK α) := inferInstance
def qgL (x : K) : KAJ.q2 (F := F) hΩK α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).comp
    (KAJ.q2.q4H (F := F) (hΩK := hΩK) (α := α))
theorem qq5343 {U : ℝ → KAJ.q2 (F := F) hΩK α} {t : ℝ}
    (hU : DifferentiableAt ℝ U t) (x : K) :
    KAJ.q2.value (deriv U t) x = deriv (fun s ↦ KAJ.q2.value (U s) x) t := by
  let L : KAJ.q2 (F := F) hΩK α →L[ℝ] F :=
    qgL (F := F) (hΩK := hΩK) (α := α) x
  have hd : HasDerivAt (fun s ↦ L (U s)) (L (deriv U t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hU.hasDerivAt
  exact hd.deriv.symm
theorem qq5344 {U : ℝ → KAJ.q2 (F := F) hΩK α} {t : ℝ}
    (hU : ContDiffAt ℝ 2 U t) (x : K) :
    KAJ.q2.value (deriv (deriv U) t) x =
      deriv (deriv (fun s ↦ KAJ.q2.value (U s) x)) t := by
  let L : KAJ.q2 (F := F) hΩK α →L[ℝ] F :=
    qgL (F := F) (hΩK := hΩK) (α := α) x
  exact (qq5341 (X := KAJ.q2 (F := F) hΩK α) (Y := F) L hU).symm
theorem qKr
    {U : ℝ → KAJ.q2 (F := F) hΩK α} (hU : ContDiffAt ℝ 2 U 0)
    (x : K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → F} {z : V} (v : V) (hf : ContDiffAt ℝ 2 f z)
    (he : (fun t ↦ KAJ.q2.value (U t) x) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    KAJ.q2.value (deriv (deriv U) 0) x = fderiv ℝ (fderiv ℝ f) z v v := by
  rw [qq5344 hU x, he.deriv.deriv_eq]
  exact qq5342 v hf
theorem qq5345
    {U : ℝ → KAJ.q2 (F := F) hΩK α} (hU : DifferentiableAt ℝ U 0)
    (x : K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → F} {z : V} (v : V) (hf : DifferentiableAt ℝ f z)
    (he : (fun t ↦ KAJ.q2.value (U t) x) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    KAJ.q2.value (deriv U 0) x = fderiv ℝ f z v := by
  rw [qq5343 hU x, he.deriv_eq]
  exact qor v hf
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
open KAJ
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6774 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6775 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6776 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6777 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5346
    {U : ℝ → KAJ.q2 (F := ℝ) hΩK α} (hU : ContDiffAt ℝ 2 U 0)
    {S : Set V} (G : V → E) (hG : MapsTo G S K) (f : V → ℝ) (v : V)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ KAJ.q2.value (U t) ⟨G z, hG hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ∃ W : KAJ.q2 (F := ℝ) hΩK α, ∀ z (hz : z ∈ S),
      KAJ.q2.value W ⟨G z, hG hz⟩ = fderiv ℝ (fderiv ℝ f) z v v := by
  refine ⟨deriv (deriv U) 0, ?_⟩
  intro z hz
  exact qKr hU _ v (hf z hz) (he z hz)
theorem qq5347
    (hΩ : IsOpen Ω) {O : Set V} (_ : IsOpen O)
    {G : V → E} (hG : ContDiffOn ℝ 2 G O) (hGO : MapsTo G O Ω)
    {f : V → ℝ} (v w : V) (W : KAJ.q2 (F := ℝ) hΩK α)
    (he : ∀ z (hz : z ∈ O), KAJ.q2.value W ⟨G z, hΩK (hGO hz)⟩ =
      fderiv ℝ (fderiv ℝ f) z v w) :
    ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v w) O := by
  apply ((KAJ.q2.q9D hΩ W).comp hG hGO).congr
  intro z hz
  rw [Function.comp_apply, KAJ.q1b _ (hΩK (hGO hz))]
  exact (he z hz).symm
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
theorem qKs {f : E → F} {x : E} {k : ℕ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hD : ContDiffAt ℝ k (fderiv ℝ f) x) : ContDiffAt ℝ (k+1) f x := by
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  exact ⟨fderiv ℝ f, ⟨{y | DifferentiableAt ℝ f y}, hf, fun y hy ↦ hy.hasFDerivAt⟩, hD⟩
theorem qq5348 {f : E → F} {x : E} {k : ℕ}
    (hf : ContDiffAt ℝ 2 f x)
    (hD : ContDiffAt ℝ k (fderiv ℝ (fderiv ℝ f)) x) :
    ContDiffAt ℝ (k+2) f x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hD1 : ContDiffAt ℝ (k+1) (fderiv ℝ f) x := qKs
    ((hd.eventually (by norm_num)).mono (fun y hy ↦ hy.differentiableAt (by norm_num))) hD
  exact qKs
    ((hf.eventually (by norm_num)).mono (fun y hy ↦ hy.differentiableAt (by norm_num))) hD1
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
open KAJ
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
    (U : KAJ.q2 (F := F) hΩD α) {x : E} (hx : r x ≤ 0) :
    HasFDerivWithinAt (KAJ.qc (KAJ.q2.value U))
      (KAJ.qc (KAJ.q2.qs U) x) {x | r x ≤ 0} x ∧
    HasFDerivWithinAt (KAJ.qc (KAJ.q2.qs U))
      (KAJ.qc (KAJ.q2.qt U) x) {x | r x ≤ 0} x := by
  constructor
  · exact hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg
      (KAJ.q3T (KAJ.q2.value U))
      (KAJ.q3T (KAJ.q2.qs U))
      (fun y hy => KAJ.q2.qd4 U hy) hx
  · exact hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg
      (KAJ.q3T (KAJ.q2.qs U))
      (KAJ.q3T (KAJ.q2.qt U))
      (fun y hy => KAJ.q2.qd5 U hy) hx
omit [Nontrivial E] in
theorem qKt
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : KAJ.q2 (F := F) hΩD α) :
    ContDiffOn ℝ 2 (KAJ.qc (KAJ.q2.value U)) {x | r x ≤ 0} := by
  have hfirst : ContDiffOn ℝ 1 (KAJ.qc (KAJ.q2.qs U))
      {x | r x ≤ 0} :=
    qb9 0
      (contDiffOn_zero.mpr (KAJ.q3T (KAJ.q2.qt U)))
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
open KAJ
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
local instance qq6782 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6783 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6784 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6785 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6786 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6787 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
omit [Nontrivial E] in
theorem qvB
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    (W : KAJ.q2 (F := ℝ) hΩD α) {f : V → ℝ}
    (he : ∀ z (hz : z ∈ S), KAJ.q2.value W ⟨G z,hGS hz⟩ = f z) :
    ContDiffOn ℝ 2 f S := by
  apply ((qKt hr hreg W).comp hG hGS).congr
  intro z hz
  rw [Function.comp_apply,KAJ.q1b _ (hGS hz)]
  exact (he z hz).symm
omit [Nontrivial E] in
theorem qq5350
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : ℝ → KAJ.q2 (F := ℝ) hΩD α} (hU : DifferentiableAt ℝ U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (v : V) (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ KAJ.q2.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ContDiffOn ℝ 2 (q1Q f v) S := by
  apply qvB hr hreg hG hGS (deriv U 0)
  intro z hz
  exact qq5345 hU _ v (hf z hz) (he z hz)
omit [Nontrivial E] in
theorem qq5351
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : ℝ → KAJ.q2 (F := ℝ) hΩD α} (hU : ContDiffAt ℝ 2 U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (v : V) (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ KAJ.q2.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v) S := by
  apply qvB hr hreg hG hGS (deriv (deriv U) 0)
  intro z hz
  exact qKr hU _ v (hf z hz) (he z hz)
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qvC {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {x : E} {q : ℕ∞ω} (f : ι → E → F)
    (h : ∀ i, ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ q (f i) (S ∩ O)) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ i, ContDiffOn ℝ q (f i) (S ∩ O) := by
  classical
  choose O hO hx hf using h
  refine ⟨⋂ i, O i, isOpen_iInter_of_finite hO, by simpa using hx, ?_⟩
  intro i
  exact (hf i).mono (fun y hy ↦ ⟨hy.1,mem_iInter.mp hy.2 i⟩)
theorem qvD {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) (v : ℓ.ker) :
    (∑ i, b.repr v i • (b i : E)) = v := by
  have h := congrArg ℓ.ker.subtype (b.sum_repr v)
  simpa only [map_sum,map_smul,Submodule.subtype_apply] using h
theorem qq5352 {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    (f : E → ℝ) (hb : ∀ i, ContDiffOn ℝ q (q1Q f (b i)) S) :
    ∀ v, ℓ v = 0 → ContDiffOn ℝ q (q1Q f v) S := by
  classical
  intro v hv
  let w : ℓ.ker := ⟨v,hv⟩
  have he : q1Q f v = fun x ↦ ∑ i, b.repr w i * q1Q f (b i) x := by
    funext x
    change fderiv ℝ f x (w : E) = _
    rw [← qvD ℓ b w, map_sum]
    simp only [map_smul,smul_eq_mul,q1Q]
  rw [he]
  exact ContDiffOn.sum (fun i _ ↦ contDiffOn_const.mul (hb i))
theorem qq5353 {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ i j, ContDiffOn ℝ q (fun x ↦ B x (b i) (b j)) S) :
    ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 → ContDiffOn ℝ q (fun x ↦ B x v w) S := by
  classical
  intro v hv w hw
  let v' : ℓ.ker := ⟨v,hv⟩
  let w' : ℓ.ker := ⟨w,hw⟩
  have he : (fun x ↦ B x v w) = fun x ↦
      ∑ i, ∑ j, b.repr v' i * (b.repr w' j * B x (b i) (b j)) := by
    funext x
    change B x (v' : E) (w' : E) = _
    conv_lhs => rw [← qvD ℓ b v', ← qvD ℓ b w']
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [he]
  exact ContDiffOn.sum (fun i _ ↦ ContDiffOn.sum (fun j _ ↦
    contDiffOn_const.mul (contDiffOn_const.mul (hb i j))))
theorem qq5354
    {S : Set E} {q : ℕ∞ω} {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (v w : E)
    (hv : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) S)
    (hw : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x w w) S)
    (hs : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (v+w) (v+w)) S) :
    ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x v w) S := by
  have hc : ContDiffOn ℝ q (fun x ↦ (1/2 : ℝ) *
      ((fderiv ℝ (fderiv ℝ f) x (v+w) (v+w) - fderiv ℝ (fderiv ℝ f) x v v) -
        fderiv ℝ (fderiv ℝ f) x w w)) S := contDiffOn_const.mul ((hs.sub hv).sub hw)
  apply hc.congr
  intro x hx
  have hsym := ((hf x hx).isSymmSndFDerivAt (by norm_num)).eq v w
  simp only [map_add,add_apply]
  linarith
theorem qq5355 {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hd : ∀ i, ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b i)) S)
    (hs : ∀ i j, ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x
      ((b i : E) + b j) ((b i : E) + b j)) S) :
    ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ q (q1Q (q1Q f v) w) S := by
  have hb (i j : ι) : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b j)) S :=
    qq5354 hf (b i) (b j) (hd i) (hd j) (hs i j)
  intro v hv w hw
  apply (qq5353 ℓ b (fderiv ℝ (fderiv ℝ f)) hb w hw v hv).congr
  intro x hx
  exact qgM (hf x hx) v w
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
open Set Filter
open scoped Topology ContDiff
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance qq6802 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance qq6803 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance qq6804 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance qq6805 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
theorem qq5363
    (F : q2H E → ℝ) (hF : ContDiff ℝ 2 F)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (ht : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (q1Q (q1Q f v) w) S)
    (he : ∀ x ∈ S, F (q24 f x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F (q24 f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ 4 f S := by
  have ht3 (v : E) (hv : ℓ v = 0) : ContDiffOn ℝ 3 (q1Q f v) S := by
    have hg : ContDiff ℝ 2 (q1Q f v) :=
      (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    apply qkd
      (qa4 F f v) ℓ ν hν hS (k := 1) (by norm_num)
      hg.contDiffOn (fun x _ ↦ hg.contDiffAt) (ht v hv)
    · intro x hx
      exact (qKv hF hf v).contDiffAt
    · exact fun x hx ↦ qKw hF hf hS he v hx
    · intro x hx
      rw [qKx hF hf]
      exact hell x hx
  exact qkd F ℓ ν hν hS
    (k := 2) (by norm_num) hf.contDiffOn (fun x _ ↦ hf.contDiffAt.of_le (by norm_num))
    ht3 (fun x _ ↦ hF.contDiffAt) he hell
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
theorem qq5364
    (F : q2H (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ 2 F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (q1Q f v) ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (q1Q (q1Q f v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), F (q24 f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      fderiv ℝ F (q24 f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball 0 R
  have hS : UniqueDiffOn ℝ S :=
    (KAL.qn3 ℓ ν hν).inter isOpen_ball
  have hf3 : ContDiffOn ℝ 3 f S :=
    qkd F ℓ ν hν hS (k := 1) (by norm_num)
      hf.contDiffOn (fun x _ ↦ hf.contDiffAt) ht
      (fun x _ ↦ (hF.of_le (by norm_num)).contDiffAt) he hell
  obtain ⟨g,hg,hgf⟩ := KAL.qn4 ℓ ν hν hR f hf3
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball 0 (R/2)
  have hT : UniqueDiffOn ℝ T :=
    (KAL.qn3 ℓ ν hν).inter isOpen_ball
  have hTS : T ⊆ S := fun x hx ↦ ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have he0 : EqOn g f T := fun x hx ↦ hgf ⟨hx.1,ball_subset_closedBall hx.2⟩
  have he1 : EqOn (fderiv ℝ g) (fderiv ℝ f) T := qot hT he0
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ hg.differentiable (by norm_num) x)
  have he2 : EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ f)) T :=
    qot hT he1
      (fun x _ ↦ (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _ ↦ (hg.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) x)
  have hjet (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ T) : q24 g x = q24 f x := by
    simp only [q24,he1 hx,he2 hx]
  have ht2 (v : (EuclideanSpace ℝ (Fin m))) (hv : ℓ v = 0) (w : (EuclideanSpace ℝ (Fin m))) (hw : ℓ w = 0) :
      ContDiffOn ℝ 2 (q1Q (q1Q g v) w) T := by
    apply ((htt v hv w hw).mono hTS).congr
    intro x hx
    change fderiv ℝ (q1Q g v) x w = fderiv ℝ (q1Q f v) x w
    rw [qgM (hg.contDiffAt.of_le (by norm_num)),
      qgM hf.contDiffAt,he2 hx]
  have hg4 : ContDiffOn ℝ 4 g T := qq5363 F hF ℓ ν hν hT hg ht2
    (fun x hx ↦ by rw [hjet x hx]; exact he x (hTS hx))
    (fun x hx ↦ by rw [hjet x hx]; exact hell x (hTS hx))
  obtain ⟨u,hu,hug⟩ := KAL.qn4 ℓ ν hν
    (half_pos hR) g hg4
  refine ⟨u,hu,?_⟩
  intro x hx
  have hhalf : R/2/2 = R/4 := by ring
  rw [hug ⟨hx.1,by simpa only [hhalf] using hx.2⟩]
  exact hgf ⟨hx.1,closedBall_subset_closedBall (by linarith) hx.2⟩
end KAF
end
end
section
noncomputable section
open scoped ContDiff
namespace KAD
open KAJ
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
    (J : KAJ.q1 X (E →L[ℝ] E) α) (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (p : KAJ.q1 X (E →L[ℝ] ℝ) α) (B : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α) : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α :=
  KAJ.q1.bilinear hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
    (KAJ.q1.map (ContinuousLinearMap.compL ℝ E E ℝ).flip J)
    (KAJ.q1.bilinear hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) B J) +
  KAJ.q1.bilinear hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ))
    (KAJ.q1.map (ContinuousLinearMap.compL ℝ E E ℝ) p) T
@[simp] theorem qke (hα : 0 ≤ α)
    (J : KAJ.q1 X (E →L[ℝ] E) α) (T : KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α)
    (p : KAJ.q1 X (E →L[ℝ] ℝ) α) (B : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α) (x : X) (v w : E) :
    KAJ.q1.value (q7Z hα J T p B) x v w =
      KAJ.q1.value B x (KAJ.q1.value J x v) (KAJ.q1.value J x w) +
        KAJ.q1.value p x (KAJ.q1.value T x v w) := rfl
theorem qvG (hα : 0 ≤ α)
    (p : KAJ.q1 X (E →L[ℝ] ℝ) α) (B : KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    q7Z hα (KAJ.q1.constant (ContinuousLinearMap.id ℝ E))
      (KAJ.q1.constant 0) p B = B := by
  apply KAJ.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  ext v w
  simp only [qke,KAJ.q1.qj8,
    ContinuousLinearMap.id_apply,zero_apply,map_zero,add_zero]
theorem qvH
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {J : Y → KAJ.q1 X (E →L[ℝ] E) α} {T : Y → KAJ.q1 X (E →L[ℝ] E →L[ℝ] E) α}
    {p : Y → KAJ.q1 X (E →L[ℝ] ℝ) α} {B : Y → KAJ.q1 X (E →L[ℝ] E →L[ℝ] ℝ) α}
    (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => q7Z hα (J y) (T y) (p y) (B y)) S := by
  have hright := (KAJ.q1.qmK (X := X) hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) q).comp_contDiffOn (hB.prodMk hJ)
  have hleft := (KAJ.q1.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ).flip).contDiff.comp_contDiffOn hJ
  have hprincipal := (KAJ.q1.qmK (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) q).comp_contDiffOn (hleft.prodMk hright)
  have hpost := (KAJ.q1.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ)).contDiff.comp_contDiffOn hp
  have hcurvature := (KAJ.q1.qmK (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)) q).comp_contDiffOn (hpost.prodMk hT)
  exact hprincipal.add hcurvature
end KAD
end
end
section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAJ KAF KAH KAC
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
    (B₀ : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (J : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α) (T : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (p : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] ℝ) α) (B : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) :
    KAJ.q1 X ℝ α :=
  KAJ.q3z hα n (KAJ.q1.map (KAF.q1P KAH.q3)
    (B₀+q7Z hα J T p B))
theorem qKy
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {B₀ : Y → KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α}
    {J : Y → KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α} {T : Y → KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α}
    {p : Y → KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] ℝ) α} {B : Y → KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α}
    (hB₀ : ContDiffOn ℝ q B₀ S) (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => q80 hα (B₀ y) (J y) (T y) (p y) (B y)) S := by
  let L : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α →L[ℝ]
      KAJ.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    KAJ.q1.mapCLM (KAF.q1P KAH.q3)
  have hH := hB₀.add (qvH hα hJ hT hp hB)
  have hQ := L.contDiff.comp_contDiffOn hH
  exact (KAJ.qja (X := X) hα n q).comp_contDiffOn hQ
end KAD
end
end
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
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
  KAC.qa n (KAH.qW KAH.q3 (fun i j =>
    B₀ (KAF.qd i) (KAF.qd j) +
      (B (J (KAF.qd i)) (J (KAF.qd j)) +
        p (T (KAF.qd i) (KAF.qd j)))))
set_option maxHeartbeats 2400000 in
theorem qKz (hα : 0 ≤ α)
    (B₀ : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (J : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α) (T : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (p : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] ℝ) α) (B : KAJ.q1 X ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) (x : X) :
    KAJ.q1.value (q80 hα B₀ J T p B) x =
      qq5365 (KAJ.q1.value B₀ x) (KAJ.q1.value J x) (KAJ.q1.value T x)
        (KAJ.q1.value p x) (KAJ.q1.value B x) := by
  rw [q80,KAJ.qaS]
  rfl
theorem qKA
    {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {r : (KAF.q0 n 4) → ℝ} (hr : KAF.q6 e b r)
    (hα : 0 ≤ α)
    (B₀ : KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (J : KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (T : KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) α)
    (p : KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (B : KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (hB₀ : KAF.q6 e b (KAJ.qc (KAJ.q1.value B₀)))
    (hJ : KAF.q6 e b (KAJ.qc (KAJ.q1.value J)))
    (hT : KAF.q6 e b (KAJ.qc (KAJ.q1.value T)))
    (hp : KAF.q6 e b (KAJ.qc (KAJ.q1.value p)))
    (hB : KAF.q6 e b (KAJ.qc (KAJ.q1.value B))) :
    KAF.q6 e b (KAJ.qc
      (KAJ.q1.value (q80 hα B₀ J T p B))) := by
  apply qmQ e b hr
  intro x y l hy
  rw [qKz,qKz,
    q7m e b B₀ hB₀ x y l hy,
    q7m e b J hJ x y l hy,
    q7m e b T hT x y l hy,
    q7m e b p hp x y l hy,
    q7m e b B hB x y l hy]
end KAD
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAH KAC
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
  KAH.qW KAH.q3 (fun i j ↦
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
  exact ((KAC.qhg n k).comp ((qd3 KAH.q3).contDiff.comp hM)).sub
    (hl.comp contDiff_fst.fst)
theorem qq5366 (Bg : ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)) (J : (q0 n 4) →L[ℝ] E) (T : ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] E))
    (p : E →L[ℝ] ℝ) (B : (E →L[ℝ] E →L[ℝ] ℝ)) (ℓ : E →L[ℝ] ℝ) (t : ℝ) :
    q2T Bg J T p (B + t • ℓ.smulRight ℓ) =
      q2T Bg J T p B + t • KAH.qW KAH.q3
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
  have hh := congrArg (qd3 KAH.q3) he
  rw [map_add,map_smul] at hh
  exact hh
theorem qq5367
    {Bg : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ)} {J : E → (q0 n 4) →L[ℝ] E} {T : E → ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] E)} {load : E → ℝ}
    (p : q2H E) (ℓ : E →L[ℝ] ℝ)
    (hd : DifferentiableAt ℝ (qcc Bg J T load) p) :
    fderiv ℝ (qcc Bg J T load) p (0,ℓ.smulRight ℓ) =
      KAC.qr n (q2T (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2)
        (KAH.qW KAH.q3
          (fun i j ↦ ℓ (J p.1.1 (qd i)) * ℓ (J p.1.1 (qd j)))) := by
  let A := q2T (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2
  let D := KAH.qW KAH.q3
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
open KAH KAC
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
    q4 KAH.q3 (fun y ↦ u₀ y + u (P y)) x := by
  unfold q2T q4 qT
  congr 1
  funext i j
  have hadd := KAD.qkf h₀ (hu.comp x hP)
  simp only [Function.comp_def] at hadd
  rw [hadd]
  simp only [add_apply]
  congr 1
  exact (KAE.q8Z hu hP (qd i) (qd j)).symm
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
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAH KAC
variable {m n : ℕ}
local instance qq6842 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance qq6843 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance qq6844 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance qq6845 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem qq5369
    (Bg : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) (J : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (T : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (load : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hBg : ContDiff ℝ 2 Bg) (hJ : ContDiff ℝ 2 J) (hT : ContDiff ℝ 2 T)
    (hl : ContDiff ℝ 2 load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (q1Q f v) ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (q1Q (q1Q f v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (honto : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), Function.Surjective (J x))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (KAC.q8 (q2T (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      KAC.qa n (q2T (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x)) = load x) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  have hF := qKB hBg hJ hT hl
  apply qq5364 (qcc Bg J T load) hF ℓ ν hν hR hf ht htt
  · intro x hx
    exact sub_eq_zero.mpr (he x hx)
  · intro x hx
    have hℓ : ℓ ≠ 0 := by
      intro hz
      simp [hz] at hν
    exact (qvI (q24 f x) ℓ hℓ (honto x hx)
      (hpos x hx) (hF.differentiable (by norm_num) _)).ne'
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAH KAC
variable {m n : ℕ}
local instance qq6846 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance qq6847 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance qq6848 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance qq6849 (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem qq5370
    {ψ : (q0 n 4) → ℝ} {G : (EuclideanSpace ℝ (Fin m)) → (q0 n 4)} {P : (q0 n 4) → (EuclideanSpace ℝ (Fin m))} {x : (EuclideanSpace ℝ (Fin m))}
    (hψ : ContDiffAt ℝ 2 ψ (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id) :
    q2T 0 (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x))
      (fderiv ℝ (ψ ∘ G) x) (fderiv ℝ (fderiv ℝ (ψ ∘ G)) x) =
        q4 KAH.q3 ψ (G x) := by
  have hf : ContDiffAt ℝ 2 (ψ ∘ G) (P (G x)) := by
    rw [hPG]
    exact hψ.comp x hG
  have hmat := qKC
    (u₀ := fun _ : (q0 n 4) ↦ (0 : ℝ)) contDiffAt_const hf hP
  have hz : fderiv ℝ (fderiv ℝ (fun _ : (q0 n 4) ↦ (0 : ℝ))) (G x) = 0 := by
    simp
  rw [hz,hPG] at hmat
  refine hmat.trans (q40 KAH.q3 ?_)
  filter_upwards [hGP] with y hy
  change 0 + ψ (G (P y)) = ψ y
  simp only [zero_add,hy,id_eq]
set_option maxHeartbeats 2400000 in
theorem qq5371
    {ψ : (q0 n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (G : (EuclideanSpace ℝ (Fin m)) → (q0 n 4)) (P : (q0 n 4) → (EuclideanSpace ℝ (Fin m)))
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (q1Q (ψ ∘ G) v)
      ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (q1Q (q1Q (ψ ∘ G) v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (KAC.q8 (q4 KAH.q3 ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      KAC.qa n (q4 KAH.q3 ψ (G x)) = load (G x)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  let J : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ P (G x)
  let T : (EuclideanSpace ℝ (Fin m)) → (q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ (fderiv ℝ P) (G x)
  have hJ : ContDiff ℝ 2 J := (hP.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) + 1 ≤ ⊤ from le_top))).comp (hG.of_le (by simp))
  have hT : ContDiff ℝ 2 T := ((hP.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := 2) (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) + 1 ≤ ⊤ from le_top))).comp (hG.of_le (by simp))
  have hm (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R)) :
      q2T 0 (J x) (T x) (fderiv ℝ (ψ ∘ G) x)
        (fderiv ℝ (fderiv ℝ (ψ ∘ G)) x) = q4 KAH.q3 ψ (G x) :=
    qq5370 hψ.contDiffAt (hG.contDiffAt.of_le (by simp))
      (hP.contDiffAt.of_le (by simp)) (hPG x hx).eq_of_nhds (hGP x hx)
  apply qq5369 (fun _ ↦ 0) J T (load ∘ G)
    contDiff_const hJ hT ((hl.of_le (by simp)).comp (hG.of_le (by simp)))
    ℓ ν hν hR (hψ.comp (hG.of_le (by simp))) ht htt
  · intro x hx
    exact qKD (hG.differentiable (by simp) x)
      (hP.differentiable (by simp) (G x)) (hPG x hx)
  · intro x hx
    rw [hm x hx]
    exact hpos x hx
  · intro x hx
    rw [hm x hx]
    exact he x hx
end KAF
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem qq5372
    {ι : Type*} [Fintype ι] (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker)
    {S : Set E} {a : E} {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ContDiffOn ℝ 2 (q1Q f v) (S ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) (S ∩ O)) :
    ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      (∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (q1Q f v) (S ∩ O)) ∧
      (∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
        ContDiffOn ℝ 2 (q1Q (q1Q f v) w) (S ∩ O)) := by
  classical
  obtain ⟨O₁,hO₁,ha₁,h₁⟩ := qvC
    (S := S) (x := a) (fun i : ι ↦ q1Q f (b i)) (by
      intro i
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal (b i) (b i).property
      exact ⟨O,hO,ha,hfirst⟩)
  obtain ⟨O₂,hO₂,ha₂,h₂⟩ := qvC
    (S := S) (x := a) (fun i : ι ↦ fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b i)) (by
      intro i
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal (b i) (b i).property
      exact ⟨O,hO,ha,hsecond⟩)
  obtain ⟨O₃,hO₃,ha₃,h₃⟩ := qvC
    (S := S) (x := a) (fun ij : ι × ι ↦ fun x ↦
      fderiv ℝ (fderiv ℝ f) x ((b ij.1 : E) + b ij.2) ((b ij.1 : E) + b ij.2)) (by
      intro ij
      have hz : ℓ ((b ij.1 : E) + b ij.2) = 0 := by
        have hleft : ℓ (b ij.1) = 0 := (b ij.1).property
        have hright : ℓ (b ij.2) = 0 := (b ij.2).property
        rw [map_add,hleft,hright,add_zero]
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal _ hz
      exact ⟨O,hO,ha,hsecond⟩)
  refine ⟨O₁ ∩ O₂ ∩ O₃,(hO₁.inter hO₂).inter hO₃,⟨⟨ha₁,ha₂⟩,ha₃⟩,?_,?_⟩
  · apply qq5352 ℓ b f
    intro i
    exact (h₁ i).mono (fun x hx ↦ ⟨hx.1,hx.2.1.1⟩)
  · apply qq5355 ℓ b
      (fun x hx ↦ hf x hx.1)
    · intro i
      exact (h₂ i).mono (fun x hx ↦ ⟨hx.1,hx.2.1.2⟩)
    · intro i j
      exact (h₃ (i,j)).mono (fun x hx ↦ ⟨hx.1,hx.2.2⟩)
theorem qq5373
    {ι : Type*} [Fintype ι] (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker)
    {R : ℝ} (hR : 0 < R) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set E, IsOpen O ∧ (0 : E) ∈ O ∧
      ContDiffOn ℝ 2 (q1Q f v) (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧
      (∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (q1Q f v)
        ({x | 0 ≤ ℓ x} ∩ ball 0 ρ)) ∧
      (∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
        ContDiffOn ℝ 2 (q1Q (q1Q f v) w)
          ({x | 0 ≤ ℓ x} ∩ ball 0 ρ)) := by
  obtain ⟨O,hO,hzero,hfirst,hsecond⟩ := qq5372
    ℓ b (fun _ _ ↦ hf.contDiffAt) hlocal
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO 0 hzero
  let ρ := min R ε
  have hρ : 0 < ρ := lt_min hR hε
  have hsub : ({x | 0 ≤ ℓ x} ∩ ball 0 ρ) ⊆ ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O := by
    intro x hx
    exact ⟨⟨hx.1,lt_of_lt_of_le hx.2 (min_le_left R ε)⟩,
      hball (lt_of_lt_of_le hx.2 (min_le_right R ε))⟩
  exact ⟨ρ,hρ,min_le_left _ _,fun v hv ↦ (hfirst v hv).mono hsub,
    fun v hv w hw ↦ (hsecond v hv w hw).mono hsub⟩
section Physical
open KAH KAC
variable {m n : ℕ}
theorem qq5374
    {ψ : (q0 n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (G : (EuclideanSpace ℝ (Fin m)) → (q0 n 4)) (P : (q0 n 4) → (EuclideanSpace ℝ (Fin m)))
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ (0 : (EuclideanSpace ℝ (Fin m))) ∈ O ∧
      ContDiffOn ℝ 2 (q1Q (ψ ∘ G) v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ (ψ ∘ G)) x v v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (KAC.q8 (q4 KAH.q3 ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      KAC.qa n (q4 KAH.q3 ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  obtain ⟨ρ,hρ,hρR,hfirst,hsecond⟩ := qq5373 ℓ
    (Module.finBasis ℝ ℓ.ker) hR (hψ.comp (hG.of_le (by simp))) hlocal
  have hsub : ({x | 0 ≤ ℓ x} ∩ ball 0 ρ) ⊆ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    intro x hx
    exact ⟨hx.1,lt_of_lt_of_le hx.2 hρR⟩
  obtain ⟨g,hg,heq⟩ := qq5371 hψ G P hG hP load hl
    ℓ ν hν hρ (fun x hx ↦ hPG x (hsub hx)) (fun x hx ↦ hGP x (hsub hx))
    hfirst hsecond (fun x hx ↦ hpos x (hsub hx)) (fun x hx ↦ he x (hsub hx))
  exact ⟨ρ/4,by positivity,(by linarith),g,hg,heq⟩
end Physical
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
open KAJ
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
local instance qq6850 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance qq6851 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
local instance qq6852 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance qq6853 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance qq6854 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
local instance qq6855 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩD α) := inferInstance
omit [Nontrivial E] in
theorem qq5375
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z) (ℓ : V →L[ℝ] ℝ)
    (hcurves : ∀ v, ℓ v = 0 → ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧
      ∃ U : ℝ → KAJ.q2 (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
        ∀ z (hz : z ∈ S ∩ O),
          (fun t ↦ KAJ.q2.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
            fun t ↦ f (z + t • v)) :
    ∀ v, ℓ v = 0 → ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧
      ContDiffOn ℝ 2 (q1Q f v) (S ∩ O) ∧
      ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v) (S ∩ O) := by
  intro v hv
  obtain ⟨O,hO,hzero,U,hU,he⟩ := hcurves v hv
  refine ⟨O,hO,hzero,?_,?_⟩
  · exact qq5350 hr hreg
      (hU.differentiableAt (by norm_num)) (hG.mono inter_subset_left)
      (fun z hz ↦ hGS hz.1) v (fun z hz ↦ (hf z hz.1).differentiableAt (by norm_num)) he
  · exact qq5351 hr hreg hU
      (hG.mono inter_subset_left) (fun z hz ↦ hGS hz.1) v (fun z hz ↦ hf z hz.1) he
theorem qq5376
    {S : Set V} {f b : V → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hb : ContDiff ℝ 4 b) (v : V)
    (ht : ContDiffOn ℝ 2 (q1Q f v) S)
    (htt : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) S) :
    ContDiffOn ℝ 2 (q1Q (fun x ↦ f x + b x) v) S ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ (fun y ↦ f y + b y)) x v v) S := by
  have hb1 : ContDiff ℝ 2 (q1Q b v) :=
    (hb.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hb2 : ContDiff ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ b) x v v) :=
    (((hb.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiff_const).clm_apply contDiff_const
  constructor
  · apply (ht.add hb1.contDiffOn).congr
    intro x hx
    simp only [q1Q]
    change fderiv ℝ (f + b) x v = _
    rw [fderiv_add ((hf x hx).differentiableAt (by norm_num))
      (hb.differentiable (by norm_num) x)]
    rfl
  · apply (htt.add hb2.contDiffOn).congr
    intro x hx
    rw [KAD.qkf (hf x hx) (hb.contDiffAt.of_le (by norm_num))]
    rfl
end KAF
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KAF
open KAJ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance qq6856 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6857 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6858 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6859 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5377
    {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ 2 f a)
    (hd : ∀ v : E, ContDiffAt ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) a) :
    ContDiffAt ℝ 4 f a := by
  have hm (v w : E) : ContDiffAt ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v w) a := by
    have hc : ContDiffAt ℝ 2 (fun x ↦ (1/2 : ℝ) *
        ((fderiv ℝ (fderiv ℝ f) x (v+w) (v+w) - fderiv ℝ (fderiv ℝ f) x v v) -
          fderiv ℝ (fderiv ℝ f) x w w)) a :=
      contDiffAt_const.mul (((hd (v+w)).sub (hd v)).sub (hd w))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hf.eventually (by norm_num)] with x hx
    have hs := (hx.isSymmSndFDerivAt (by norm_num)).eq v w
    simp only [map_add,add_apply]
    linarith
  have hD : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) a := by
    rw [← contDiffWithinAt_univ]
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    apply contDiffWithinAt_clm_apply.mpr
    intro w
    exact (hm v w).contDiffWithinAt
  exact qq5348 (k := 2) hf hD
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance qq6860 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6861 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
theorem qq5378
    (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcurves : ∀ v : E, ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ U : ℝ → KAJ.q2 (F := ℝ) hΩK α, ContDiffAt ℝ 2 U 0 ∧
        ∀ x (hx : x ∈ Ω ∩ O),
          (fun t ↦ KAJ.q2.value (U t) ⟨x,hΩK hx.1⟩) =ᶠ[𝓝 0]
            fun t ↦ f (x + t • v)) :
    ContDiffAt ℝ 4 f a := by
  apply qq5377 hf.contDiffAt
  intro v
  obtain ⟨O,hO,haO,U,hU,he⟩ := hcurves v
  obtain ⟨W,hW⟩ := qq5346 hU id
    (fun x hx ↦ hΩK hx.1) f v (fun _ _ ↦ hf.contDiffAt) he
  have hd := qq5347 hΩ (hΩ.inter hO)
    (G := id) contDiffOn_id (fun x hx ↦ hx.1) v v W hW
  exact (hd a ⟨ha,haO⟩).contDiffAt ((hΩ.inter hO).mem_nhds ⟨ha,haO⟩)
theorem qq5379
    (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {ψ B : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ 4 B)
    (hcurves : ∀ v : E, ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ U : ℝ → KAJ.q2 (F := ℝ) hΩK α, ContDiffAt ℝ 2 U 0 ∧
        ∀ x (hx : x ∈ Ω ∩ O),
          (fun t ↦ KAJ.q2.value (U t) ⟨x,hΩK hx.1⟩) =ᶠ[𝓝 0]
            fun t ↦ ψ (x + t • v) - B (x + t • v)) :
    ContDiffAt ℝ 4 ψ a := by
  have hf := qq5378 hΩ ha
    (hψ.sub (hB.of_le (by norm_num))) hcurves
  have hs := hf.add hB.contDiffAt
  simpa only [sub_add_cancel] using hs
end KAF
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace KAF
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
    (v : X) (hv : ℓ v = 0) :
    ∃ Φ : ℝ × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : ℝ, |t| < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | |p.1| < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : ℝ, |t| < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : ℝ × X ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : X))]
        (fun p ↦ G (p.2 + p.1 • v))) := by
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
  have hv' : ℓ' (e v) = 0 := by simpa [ℓ'] using hv
  obtain ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,hgerm⟩ :=
    qvx L hLi hL r hrp hG' hP' hzero hinv' ℓ' c hlevel' (e v) hv'
  refine ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,?_⟩
  have ht : Tendsto (fun p : ℝ × X ↦ (p.1,e p.2))
      (𝓝 (0,(0 : X))) (𝓝 (0,(0 : E))) := by
    simpa only [Function.comp_apply,map_zero] using
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).tendsto ((0 : ℝ),(0 : X))
  filter_upwards [ht.eventually hgerm] with p hp
  simpa only [G',Function.comp_apply,e.symm_apply_apply,map_add,map_smul] using hp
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
open KAJ
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem qov
    {Φ : ℝ × E → E} {G : V → E} {S : Set V} (hGS : MapsTo G S K)
    {ψ B : E → ℝ} {U : ℝ → KAJ.q2 (F := ℝ) hΩK α}
    {a v : V}
    (hvalue : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : K,
      KAJ.q2.value (U t) x = ψ (Φ (t,x)) - B (Φ (t,x)))
    (hflow : (fun p : ℝ × V ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      (fun p ↦ G (p.2 + p.1 • v))) :
    ∃ O : Set V, IsOpen O ∧ a ∈ O ∧ ∀ z (hz : z ∈ S ∩ O),
      (fun t ↦ KAJ.q2.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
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
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAJ KAH KAC
variable {m n : ℕ}
local instance qq6862 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6863 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6864 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6865 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem qq5380
    [Nontrivial (q0 n 4)] {r : (q0 n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {ψ B₀ : (q0 n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB₀ : ContDiff ℝ ∞ B₀)
    (G : (EuclideanSpace ℝ (Fin m)) → (q0 n 4)) (P : (q0 n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hcurves : ∀ v, ℓ v = 0 → ∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ (0 : (EuclideanSpace ℝ (Fin m))) ∈ O ∧
      ∃ U : ℝ → KAJ.q2 (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
        ∀ z (hz : z ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O),
          (fun t ↦ KAJ.q2.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
            fun t ↦ ψ (G (z + t • v)) - B₀ (G (z + t • v)))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (KAC.q8 (q4 KAH.q3 ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      KAC.qa n (q4 KAH.q3 ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  let f : (EuclideanSpace ℝ (Fin m)) → ℝ := fun x ↦ ψ (G x) - B₀ (G x)
  let b : (EuclideanSpace ℝ (Fin m)) → ℝ := B₀ ∘ G
  have hf : ContDiff ℝ 2 f := (hψ.sub (hB₀.of_le (by simp))).comp (hG.of_le (by simp))
  have hb : ContDiff ℝ 4 b := (hB₀.of_le (by simp)).comp (hG.of_le (by simp))
  have hsum : (fun x ↦ f x + b x) = ψ ∘ G := by
    funext x
    dsimp [f,b]
    ring
  have hlocal := qq5375 hr hreg
    (hG.of_le (by simp)).contDiffOn hGS (fun _ _ ↦ hf.contDiffAt) ℓ hcurves
  apply qq5374 hψ G P hG hP load hl ℓ ν hν hR hPG hGP
    _ hpos he
  intro v hv
  obtain ⟨O,hO,hzero,ht,htt⟩ := hlocal v hv
  refine ⟨O,hO,hzero,?_⟩
  have hadd := qq5376 (fun _ _ ↦ hf.contDiffAt) hb v ht htt
  simpa only [hsum] using hadd
end KAF
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace KAF
open KAJ KAM
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6866 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance qq6867 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance qq6868 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6869 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance qq6870 {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (KAJ.q2 (F := ℝ) h α) := inferInstance
local instance qq6871 {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (KAJ.q2 (F := ℝ) h α) := inferInstance
structure q2U (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) where
  map : ℝ × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : ℝ, |t| < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : ℝ × E ↦ q13 map p.1 p.2) {p | |p.1| < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : ℝ, |t| < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : ℝ, |t| < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0
def qcd
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : q2U e b r,
    ∃ U : ℝ → KAJ.q2 (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        KAJ.q2.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))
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
    {a : E} (ha : r a < 0) (v : E) :
    ∃ D : q2U e b r,
      D.map =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + p.1 • v) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    qvA (KAM.q4J e b)
      (qkg e b) (KAM.qeJ e b)
      r hr (qce e b hrp) ha v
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
    (v : X) (hv : ℓ v = 0) :
    ∃ D : q2U e b r,
      (fun p : ℝ × X ↦ D.map (p.1,G p.2)) =ᶠ[𝓝 (0,(0 : X))]
        (fun p ↦ G (p.2 + p.1 • v)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hlevel',hgerm⟩ :=
    qvJ j (KAM.q4J e b)
      (qkg e b) (KAM.qeJ e b)
      r (qce e b hrp) hG hP hG0 hinv ℓ c hlevel v hv
  refine ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),?_,?_⟩,hgerm⟩
  · intro t ht x
    rw [hlevel' t ht x]
  · intro t ht x
    rw [hlevel' t ht x]
theorem qcd.qq5381
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : qcd e b r ψ B hΩD α)
    (hr : Continuous r) (hrp : q6 e b r)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ 4 B) {a : E} (ha : r a < 0) :
    ContDiffAt ℝ 4 ψ a := by
  apply qq5379 (hΩK := hΩD) (α := α)
    (isOpen_lt hr continuous_const) ha hψ hB
  intro v
  obtain ⟨D,hD⟩ := qow e b r hr hrp ha v
  obtain ⟨U,hU,he⟩ := hc D
  obtain ⟨O,hO,haO,hgerm⟩ := qov
    (G := id) (S := {x | r x < 0}) (fun x hx ↦ hΩD hx) he hD
  exact ⟨O,hO,haO,U,hU,hgerm⟩
end Geometry
end KAF
end
end
section
open Set Filter Metric Module
open scoped Topology ContDiff
noncomputable section
namespace KAD
open KAF KAJ
variable {E P V F I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
theorem qKE
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {U : Set ℝ} (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x))) :
    ∃ T : ℝ → KAJ.q1 {x | r x ≤ 0} F α,
      ∀ t ∈ U, ∀ x, KAJ.q1.value (T t) x = f (t,x) := by
  classical
  have he t (ht : t ∈ U) := KAF.q7l e b hK hr hrp hbounded
    (fun x => f (t,x)) ((qt3 hf ht).of_le (by simp))
    (hp t ht) hα hα1
  let T (t : ℝ) : KAJ.q1 {x | r x ≤ 0} F α :=
    if ht : t ∈ U then (he t ht).choose else 0
  refine ⟨T,?_⟩
  intro t ht x
  simpa only [T,dif_pos ht] using (he t ht).choose_spec x
theorem qKF
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    (T : ℝ → KAJ.q1 {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, KAJ.q1.value (T t) x = f (t,x)) : ContinuousOn T U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply qEd e b hK hr hrp hbounded hα hα1
    (fun t : U => fun x => f (t,x)) (fun t : U => T t)
  · exact hf.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · exact (KAF.qdi hU hf).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · intro t x
    exact (qt3 hf t.property).differentiable (by simp) x
  · intro t
    exact hp t t.property
  · intro t x
    exact hT t t.property x
omit [ProperSpace E] [Fintype I] in
theorem qKG
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ × E → F} (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    {t : ℝ} (ht : t ∈ U) :
    KAF.q6 e b (fun x => qbP f (t,x)) := by
  intro x l
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hp s hs x l
end KAD
end
end
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace KAD
open KAF KAJ
variable {E P V F I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
theorem qq5382
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    (T S : ℝ → KAJ.q1 {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, KAJ.q1.value (T t) x = f (t,x))
    (hS : ∀ t ∈ U, ∀ x, KAJ.q1.value (S t) x = qbP f (t,x))
    {a : ℝ} (ha : a ∈ U) : HasDerivAt T (S a) a := by
  have hpD : ∀ t ∈ U, KAF.q6 e b (fun x => qbP f (t,x)) :=
    fun t ht => qKG e b hU hp ht
  have hcS := qKF e b hK hr hrp hbounded hα hα1 hU
    (qbP f) (qEl hU hf) hpD S hS
  apply qq4308 hU ha (hcS.continuousAt (hU.mem_nhds ha))
  intro t ht x
  have hdiff : DifferentiableAt ℝ f (t,(x : E)) :=
    ((hf (t,x) ht).contDiffAt ((hU.preimage continuous_fst).mem_nhds ht)).differentiableAt (by simp)
  have hd := qEj hdiff
  rw [← qEk hdiff,← hS t ht x] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hT s hs x
theorem qq5383
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x)))
    (T : ℝ → KAJ.q1 {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, KAJ.q1.value (T t) x = f (t,x)) :
    ContDiffOn ℝ ∞ T U := by
  rw [contDiffOn_infty]
  intro q
  induction q generalizing f T with
  | zero =>
      exact contDiffOn_zero.mpr (qKF
        e b hK hr hrp hbounded hα hα1 hU f hf hp T hT)
  | succ q ih =>
      have hfD := qEl hU hf
      have hpD : ∀ t ∈ U, KAF.q6 e b (fun x => qbP f (t,x)) :=
        fun t ht => qKG e b hU hp ht
      obtain ⟨S,hS⟩ := qKE e b hK hr hrp hbounded hα hα1
        (qbP f) hfD hpD
      have hd t (ht : t ∈ U) : HasDerivAt T (S t) t :=
        qq5382 e b hK hr hrp hbounded hα hα1 hU
          f hf hp T S hT hS ht
      rw [show (↑(q+1) : ℕ∞ω) = (q : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_deriv_of_isOpen hU]
      refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,?_,?_⟩
      · intro hq
        exact (by simp at hq)
      · exact (ih (qbP f) hfD hpD S hS).congr
          (fun t ht => (hd t ht).deriv)
theorem qoy
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, KAF.q6 e b (fun x => f (t,x))) :
    ∃ T : ℝ → KAJ.q1 {x | r x ≤ 0} F α, ContDiffOn ℝ ∞ T U ∧
      ∀ t ∈ U, ∀ x, KAJ.q1.value (T t) x = f (t,x) := by
  obtain ⟨T,hT⟩ := qKE e b hK hr hrp hbounded hα hα1 f hf hp
  exact ⟨T,qq5383 e b hK hr hrp hbounded hα hα1 hU f hf hp T hT,hT⟩
end KAD
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAD
open KAF KAJ
variable {E P V I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]
structure q20 (r : E → ℝ) (α : ℝ) (U : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) where
  jacobian : ℝ → KAJ.q1 {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : ℝ → KAJ.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : ℝ → KAJ.q1 {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : ℝ → KAJ.q1 {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_value : ∀ t ∈ U, ∀ x, KAJ.q1.value (jacobian t) x = KAF.q45 Φ (t,x)
  curvature_value : ∀ t ∈ U, ∀ x, KAJ.q1.value (curvature t) x = KAF.q4I Φ (t,x)
  background_value : ∀ t ∈ U, ∀ x, KAJ.q1.value (background t) x =
    fderiv ℝ (fderiv ℝ B₀) (Φ (t,x))
  source_value : ∀ t ∈ U, ∀ x, KAJ.q1.value (source t) x = f (Φ (t,x))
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
theorem qq5384
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (Φ : ℝ × E → E) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : ℝ × E => KAF.q13 Φ p.1 p.2) {p | p.1 ∈ U})
    (hbij : ∀ t ∈ U, Function.Bijective (fun x => Φ (t,x)))
    (hper : ∀ t ∈ U, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (B₀ f : E → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hpB : KAF.q6 e b (fderiv ℝ (fderiv ℝ B₀))) (hpf : KAF.q6 e b f) :
    Nonempty (q20 r α U Φ B₀ f) := by
  have hJ := KAF.qjb hU hΦ hi
  have hT := KAF.qmN hU hΦ hi
  have hpJ t (ht : t ∈ U) : KAF.q6 e b (fun x => KAF.q45 Φ (t,x)) := by
    intro x l
    rw [KAF.q3j,add_comm (e.symm ((l:P),0)) x]
    exact KAF.qg8 t (hbij t ht) _ (hper t ht l) x
  have hpT t (ht : t ∈ U) : KAF.q6 e b (fun x => KAF.q4I Φ (t,x)) := by
    intro x l
    rw [KAF.q3j,add_comm (e.symm ((l:P),0)) x]
    exact KAF.qjc t (hbij t ht) _ (hper t ht l) x
  have hBB : ContDiff ℝ ∞ (fun p => fderiv ℝ (fderiv ℝ B₀) (Φ p)) :=
    ((hB₀.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hΦ
  obtain ⟨J,hJs,hJv⟩ := qoy e b hK hr hrp hbounded hα hα1 hU
    (KAF.q45 Φ) hJ hpJ
  obtain ⟨T,hTs,hTv⟩ := qoy e b hK hr hrp hbounded hα hα1 hU
    (KAF.q4I Φ) hT hpT
  obtain ⟨B,hBs,hBv⟩ := qoy e b hK hr hrp hbounded hα hα1 hU
    (fun p => fderiv ℝ (fderiv ℝ B₀) (Φ p)) hBB.contDiffOn
    (fun t ht => qf0 e b hpB _ (hper t ht))
  obtain ⟨F,hFs,hFv⟩ := qoy e b hK hr hrp hbounded hα hα1 hU
    (fun p => f (Φ p)) (hf.comp hΦ).contDiffOn
    (fun t ht => qf0 e b hpf _ (hper t ht))
  exact ⟨⟨J,T,B,F,hJs,hTs,hBs,hFs,hJv,hTv,hBv,hFv⟩⟩
end KAD
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAD
open KAF KAJ
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
structure q3L (r : E → ℝ) (α : ℝ) (I : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  fields : q20 r α I Φ B₀ f
  background_periodic : ∀ t ∈ I, KAF.q6 e b
    (KAJ.qc (KAJ.q1.value (fields.background t)))
  jacobian_periodic : ∀ t ∈ I, KAF.q6 e b
    (KAJ.qc (KAJ.q1.value (fields.jacobian t)))
  curvature_periodic : ∀ t ∈ I, KAF.q6 e b
    (KAJ.qc (KAJ.q1.value (fields.curvature t)))
  source_periodic : ∀ t ∈ I, KAF.q6 e b
    (KAJ.qc (KAJ.q1.value (fields.source t)))
def q20.qq5385
    {r : E → ℝ} {α : ℝ} {I : Set ℝ} {Φ : ℝ × E → E} {B₀ f : E → ℝ}
    (C : q20 r α I Φ B₀ f)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : KAF.q6 e b r)
    (hbij : ∀ t ∈ I, Function.Bijective (fun x => Φ (t,x)))
    (hper : ∀ t ∈ I, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hpB : KAF.q6 e b (fderiv ℝ (fderiv ℝ B₀))) (hpf : KAF.q6 e b f) :
    q3L r α I Φ B₀ f e b where
  fields := C
  background_periodic t ht := qdk e b hr (C.background t)
    (fun x => fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (qf0 e b hpB _ (hper t ht)) (C.background_value t ht)
  jacobian_periodic t ht := by
    apply qdk e b hr (C.jacobian t) (fun x => KAF.q45 Φ (t,x))
    · intro x l
      rw [KAF.q3j,add_comm (e.symm ((l:P),0)) x]
      exact KAF.qg8 t (hbij t ht) _ (hper t ht l) x
    · exact C.jacobian_value t ht
  curvature_periodic t ht := by
    apply qdk e b hr (C.curvature t) (fun x => KAF.q4I Φ (t,x))
    · intro x l
      rw [KAF.q3j,add_comm (e.symm ((l:P),0)) x]
      exact KAF.qjc t (hbij t ht) _ (hper t ht l) x
    · exact C.curvature_value t ht
  source_periodic t ht := qdk e b hr (C.source t)
    (fun x => f (Φ (t,x))) (qf0 e b hpf _ (hper t ht))
    (C.source_value t ht)
end KAD
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAF
open KAJ KAD
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem q2U.qq5386
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}
    (D : q2U e b r) {K : Set V} (hK : IsCompact K)
    (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B f : E → ℝ) (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    (hBp : q6 e b (fderiv ℝ (fderiv ℝ B))) (hfp : q6 e b f) :
    Nonempty (KAD.q3L r α {t | |t| < D.radius} D.map B f e b) := by
  have hI : IsOpen {t : ℝ | |t| < D.radius} := isOpen_lt continuous_abs continuous_const
  obtain ⟨C⟩ := KAD.qq5384 e b hK hr hrp hbounded hα hα1 hI
    D.map D.smooth D.inverse_smooth D.bijective (fun t ht l x ↦ D.equivariant t l x)
    B f hB hf hBp hfp
  exact ⟨C.qq5385 e b hrp D.bijective (fun t ht l x ↦ D.equivariant t l x) hBp hfp⟩
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace KAF
open KAJ
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
def qvK
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : q2U e b r,
    ∃ U : ℝ → KAJ.q2 (F := ℝ) hΩD α, ContDiffAt ℝ ∞ U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        KAJ.q2.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))
omit [Fintype ι] in
theorem qvK.to_two
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (h : qvK e b r ψ B hΩD α) :
    qcd e b r ψ B hΩD α := by
  intro D
  obtain ⟨U,hU,he⟩ := h D
  exact ⟨U,hU.of_le (by simp),he⟩
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAF
open KAJ KAH KAC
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
local instance qq6876 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6877 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6878 : AddZeroClass (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6879 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6880 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq6881 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem qKH
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : q6 e b (fun x ↦ x ∈ Ω))
    (hKper : q6 e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (B g : (KAJ.q2 (F := ℝ) hΩK α))
    (hB : q6 e b (KAJ.qc (KAJ.q2.value B)))
    (hg : q6 e b (KAJ.qc (KAJ.q2.value g)))
    (u : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) (he : g = B + u.val) :
    fderiv ℝ (q3J hΩ hKΩ hΩper hKper hα slots g hg) 0 =
      fderiv ℝ (q3J hΩ hKΩ hΩper hKper hα slots B hB) u := by
  ext w : 1
  apply Subtype.ext
  have hleft := qgJ hΩ hKΩ hΩper hKper hα slots g hg (0 : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) w
  have hright := qgJ hΩ hKΩ hΩper hKper hα slots B hB u w
  have heq : g + (0 : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)).val = B + u.val := by simpa only [ZeroMemClass.coe_zero,add_zero] using he
  exact hleft.trans ((congrArg
    (fun z : (KAJ.q2 (F := ℝ) hΩK α) ↦ fderiv ℝ (q44 hα slots) z w.val) heq).trans hright.symm)
end KAF
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAD
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
theorem qq5387
    (Q : ℝ × X → Y) (v₀ : X)
    (hQ : ContDiffAt ℝ ∞ Q (0,v₀)) (hzero : Q (0,v₀) = 0)
    (hder : ((fderiv ℝ Q (0,v₀)).comp (ContinuousLinearMap.inr ℝ ℝ X)).IsInvertible)
    {N : Set (ℝ × X)} (hN : N ∈ 𝓝 (0,v₀)) :
    ∃ v : ℝ → X, ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, (t,v t) ∈ N ∧ Q (t,v t) = 0 := by
  let v := hQ.implicitFunction (by simp) hder
  have hv : ContDiffAt ℝ ∞ v 0 := hQ.contDiffAt_implicitFunction (by simp) hder
  have hv0 : v 0 = v₀ := hQ.implicitFunction_apply_self (by simp) hder
  have hp : Tendsto (fun t => (t,v t)) (𝓝 0) (𝓝 (0,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hp hN,hQ.eventually_apply_implicitFunction (by simp) hder] with t ht he
  exact ⟨ht,he.trans hzero⟩
end KAD
end
end
section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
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
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (p : ℝ × Z) : KAJ.q1 {x | r x ≤ 0} ℝ α :=
  q80 hα (C.background p.1) (C.jacobian p.1)
    (C.curvature p.1) (D₁ p.2) (D₂ p.2) - C.source p.1
theorem q20.qvL
    (C : q20 r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) :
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
end KAD
end
end
section
noncomputable section
namespace KAD
variable {X Y W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem qq5388
    (L : Y →L[ℝ] W) (Q : ℝ × X → Y) (F : X → W) (M : X →L[ℝ] W) (x : X)
    (hQ : DifferentiableAt ℝ Q (0,x)) (hF : HasFDerivAt F M x)
    (he : ∀ y, L (Q (0,y)) = F y) :
    L.comp ((fderiv ℝ Q (0,x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) = M := by
  have hi : HasFDerivAt (fun y : X => ((0:ℝ),y)) (ContinuousLinearMap.inr ℝ ℝ X) x := by
    change HasFDerivAt (fun y : X => ((0:ℝ),y))
      ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id x)
  have hs := hQ.hasFDerivAt.comp x hi
  have hl := L.hasFDerivAt.comp x hs
  have hfun : (fun y : X => L (Q (0,y))) = F := funext he
  change HasFDerivAt (fun y : X => L (Q (0,y))) _ x at hl
  rw [hfun] at hl
  exact hl.unique hF
theorem qq5389
    (L : X →L[ℝ] Y) (F : Y → W) (a : Y) (c : W) (x : X)
    (hF : DifferentiableAt ℝ F (a+L x)) :
    HasFDerivAt (fun y => F (a+L y)-c) ((fderiv ℝ F (a+L x)).comp L) x :=
  (hF.hasFDerivAt.comp x (L.hasFDerivAt.const_add a)).sub_const c
end KAD
end
end
section
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAJ
variable {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {α : ℝ}
local instance qq6890 : NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
local instance qq6891 : NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
local instance qq6892 : NormedAddCommGroup (KAJ.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) := inferInstance
local instance qq6893 : NormedSpace ℝ (KAJ.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) := inferInstance
local instance qq6894 : NormedAddCommGroup (KAJ.q1 X ℝ α) := inferInstance
local instance qq6895 : NormedSpace ℝ (KAJ.q1 X ℝ α) := inferInstance
theorem qKI (hα : 0 ≤ α) (a : (KAJ.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) :
    DifferentiableAt ℝ (KAJ.q3z hα n) a :=
  (KAJ.qja hα n 1).differentiable (by norm_num) a
theorem qKJ (hα : 0 ≤ α)
    (L : Y →L[ℝ] (KAJ.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (a : (KAJ.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (c : KAJ.q1 X ℝ α) (y : Y) :
    HasFDerivAt (fun z => KAJ.q3z hα n (a+L z)-c)
      ((fderiv ℝ (KAJ.q3z hα n) (a+L y)).comp L) y :=
  qq5389 L (KAJ.q3z hα n) a c y
    (qKI hα (a+L y))
theorem qq5390 (hα : 0 ≤ α)
    (L : Y →L[ℝ] (KAJ.q1 X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (y : Y) :
    HasFDerivAt (fun z => KAJ.q3z hα n (L z))
      ((fderiv ℝ (KAJ.q3z hα n) (L y)).comp L) y :=
  (qKI hα (L y)).hasFDerivAt.comp y L.hasFDerivAt
end KAD
end
end
section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4} {B₀ f : KAF.q0 n 4 → ℝ}
local instance qq6896 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6897 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6898 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6899 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6900 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6901 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6902 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6903 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
theorem q20.qq5391
    (C : q20 r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (B : KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (hB : ∀ x, KAJ.q1.value B x = fderiv ℝ (fderiv ℝ B₀) x) :
    C.background 0 = B := by
  apply KAJ.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  rw [C.background_value 0 hI,hΦ]
  exact (hB x).symm
theorem q20.qKK
    (C : q20 r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) :
    C.jacobian 0 = KAJ.q1.constant (ContinuousLinearMap.id ℝ (KAF.q0 n 4)) := by
  apply KAJ.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  rw [C.jacobian_value 0 hI,KAJ.q1.qj8,KAF.qje hΦ]
theorem q20.qKL
    (C : q20 r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) :
    C.curvature 0 = KAJ.q1.constant 0 := by
  apply KAJ.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  rw [C.curvature_value 0 hI,KAJ.q1.qj8,KAF.qmO hΦ]
theorem q20.qKM
    (C : q20 r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) (v : Z) :
    C.q4o hα D₁ D₂ (0,v) =
      KAJ.q3z hα n (KAJ.q1.map (KAF.q1P KAH.q3)
        (C.background 0 + D₂ v)) - C.source 0 := by
  unfold q20.q4o q80
  rw [C.qKK hI hΦ,C.qKL hI hΦ,qvG]
theorem q20.qq5392
    (C : q20 r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) (v : Z) :
    C.q4o hα D₁ D₂ (0,v) =
      KAJ.q3z hα n
        ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)) (C.background 0) +
          ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp D₂) v) - C.source 0 := by
  rw [C.qKM hI hΦ hα D₁ D₂ v]
  congr 2
  exact (KAJ.q1.mapCLM (KAF.q1P KAH.q3)).map_add _ _
theorem q20.qq5393
    (C : q20 r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) (v : Z) :
    HasFDerivAt (fun w => C.q4o hα D₁ D₂ (0,w))
      ((fderiv ℝ (KAJ.q3z hα n)
        ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)) (C.background 0) +
          ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp D₂) v)).comp
        ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp D₂)) v := by
  have he : (fun w => C.q4o hα D₁ D₂ (0,w)) =
      (fun w => KAJ.q3z hα n
        ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)) (C.background 0) +
          ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp D₂) w) - C.source 0) :=
    funext (fun w => C.qq5392 hI hΦ hα D₁ D₂ w)
  rw [he]
  exact qKJ hα _ _ (C.source 0) v
theorem q20.qq5394
    (C : q20 r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) (v : Z)
    (B : KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (hbase : C.background 0 + D₂ v = B)
    (heq : ∀ x, KAC.qa n (KAJ.q1.value
      (KAJ.q1.map (KAF.q1P KAH.q3) B) x) = f x) :
    C.q4o hα D₁ D₂ (0,v) = 0 := by
  rw [C.qKM hI hΦ hα D₁ D₂ v,hbase]
  apply KAJ.q1.q2D
  apply BoundedContinuousFunction.ext
  intro x
  change KAJ.q1.value (KAJ.q3z hα n
    (KAJ.q1.map (KAF.q1P KAH.q3) B)) x -
      KAJ.q1.value (C.source 0) x = 0
  rw [KAJ.qaS,heq x,C.source_value 0 hI,hΦ,sub_self]
end KAD
end
end
section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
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
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    (p : ℝ × Z) : KAJ.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
  KAJ.q1.map (KAF.q1P KAH.q3)
    (C.background p.1+q7Z hα (C.jacobian p.1)
      (C.curvature p.1) (D₁ p.2) (D₂ p.2))
theorem q20.qq5395
    (C : q20 r α I Φ B₀ f) (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) (v : Z) :
    C.q3s hα D₁ D₂ (0,v) =
      KAJ.q1.map (KAF.q1P KAH.q3) (C.background 0+D₂ v) := by
  unfold q20.q3s
  rw [C.qKK h0 hΦ,C.qKL h0 hΦ,qvG]
theorem q20.qvM
    (C : q20 r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α) :
    ContDiffOn ℝ ∞ (C.q3s hα D₁ D₂) {p | p.1 ∈ I} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.background p.1) {p | p.1 ∈ I} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.jacobian p.1) {p | p.1 ∈ I} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.curvature p.1) {p | p.1 ∈ I} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₁ p.2) {p | p.1 ∈ I} :=
    (D₁.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₂ p.2) {p | p.1 ∈ I} :=
    (D₂.contDiff.comp contDiff_snd).contDiffOn
  let L : KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α →L[ℝ]
      KAJ.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    KAJ.q1.mapCLM (KAF.q1P KAH.q3)
  exact L.contDiff.comp_contDiffOn (hB₀.add (qvH hα hJ hT hp hB))
theorem q20.qoz
    (C : q20 r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α)
    {t : ℝ} (ht : t ∈ I) (v : Z) (u : (KAF.q0 n 4) → ℝ) (x : {x | r x ≤ 0})
    (hbij : Function.Bijective (fun y => Φ (t,y)))
    (hB₀ : ContDiffAt ℝ 2 B₀ (Φ (t,x))) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 (KAF.q13 Φ t) (Φ (t,x)))
    (hD₁ : KAJ.q1.value (D₁ v) x = fderiv ℝ u x)
    (hD₂ : KAJ.q1.value (D₂ v) x = fderiv ℝ (fderiv ℝ u) x) :
    KAJ.q1.value (C.q3s hα D₁ D₂ (t,v)) x =
      KAF.q4 KAH.q3 (fun y => B₀ y+u (KAF.q13 Φ t y)) (Φ (t,x)) := by
  have hinv : KAF.q13 Φ t (Φ (t,x)) = x := Function.leftInverse_invFun hbij.injective x
  have hu' : ContDiffAt ℝ 2 u (KAF.q13 Φ t (Φ (t,x))) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun y => B₀ y+u (KAF.q13 Φ t y))) (Φ (t,x)) =
      fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)) +
        fderiv ℝ (fderiv ℝ (fun y => u (KAF.q13 Φ t y))) (Φ (t,x)) := by
    simpa only [Function.comp_def] using! qkf hB₀ (hu'.comp _ hi)
  change KAH.qW KAH.q3 (fun i j =>
    (KAJ.q1.value (C.background t) x +
      KAJ.q1.value (q7Z hα (C.jacobian t)
        (C.curvature t) (D₁ v) (D₂ v)) x) (KAF.qd i) (KAF.qd j)) = _
  unfold KAF.q4 KAF.qT
  congr 1
  funext i j
  rw [hadd]
  simp only [add_apply,qke,
    C.background_value t ht x,C.jacobian_value t ht x,C.curvature_value t ht x,hD₁,hD₂,
    KAF.q45,KAF.q4I]
  congr 1
  simpa only [hinv] using! (KAE.q8Z hu' hi
    (KAF.qd i) (KAF.qd j)).symm
end KAD
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAD
open KAF KAJ KAH
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance qq6912 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6913 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6914 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6915 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
structure q1f {r : (KAF.q0 n 4) → ℝ} (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (α : ℝ) (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  first : KAJ.q2.qn (hΩK := hΩK) (α := α) e b →L[ℝ]
    KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] ℝ) α
  second : KAJ.q2.qn (hΩK := hΩK) (α := α) e b →L[ℝ]
    KAJ.q1 {x | r x ≤ 0} ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) α
  first_value : ∀ U, KAJ.q1.value (first U) = KAJ.q2.qs U.val
  second_value : ∀ U, KAJ.q1.value (second U) = KAJ.q2.qt U.val
  first_periodic : ∀ U, KAF.q6 e b (KAJ.qc (KAJ.q1.value (first U)))
  second_periodic : ∀ U, KAF.q6 e b (KAJ.qc (KAJ.q1.value (second U)))
theorem qvN
    (hn : 0 < n) (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (KAF.q0 n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : KAF.q6 e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    Nonempty (q1f hΩK α e b) := by
  obtain ⟨D₁,hD₁⟩ := KAJ.q2.qq5206 hn e b hK hr hrp hbounded hreg hΩK hα hα1
  let D₂ := KAJ.q2.q2w.comp (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  have hD₂ U : KAJ.q1.value (D₂ U) = KAJ.q2.qt U.val := rfl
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
    exact KAJ.q2.qvi hopen hKΩ hpΩ hpK U.val U.property.2
  · intro U
    rw [hD₂]
    exact KAJ.q2.qq4296 hopen hKΩ hpΩ hpK U.val U.property.2
end KAD
end
end
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
omit [Fintype ι] in
theorem q3L.qvO
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) {t : ℝ} (ht : t ∈ I)
    (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) :
    KAF.q6 e b (KAJ.qc
      (KAJ.q1.value (C.fields.q3s hα J.first J.second (t,v)))) := by
  apply qmQ e b hr
  intro x y l hy
  have hBg := q7m e b (C.fields.background t)
    (C.background_periodic t ht) x y l hy
  have hJ := q7m e b (C.fields.jacobian t)
    (C.jacobian_periodic t ht) x y l hy
  have hT := q7m e b (C.fields.curvature t)
    (C.curvature_periodic t ht) x y l hy
  have hp := q7m e b (J.first v) (J.first_periodic v) x y l hy
  have hB := q7m e b (J.second v) (J.second_periodic v) x y l hy
  change KAH.qW KAH.q3 (fun i j =>
    (KAJ.q1.value (C.fields.background t) y +
      KAJ.q1.value (q7Z hα (C.fields.jacobian t)
        (C.fields.curvature t) (J.first v) (J.second v)) y) (KAF.qd i) (KAF.qd j)) =
    KAH.qW KAH.q3 (fun i j =>
    (KAJ.q1.value (C.fields.background t) x +
      KAJ.q1.value (q7Z hα (C.fields.jacobian t)
        (C.fields.curvature t) (J.first v) (J.second v)) x) (KAF.qd i) (KAF.qd j))
  congr 1
  funext i j
  simp only [add_apply,qke,hBg,hJ,hT,hp,hB]
end KAD
end
end
section
open Set Metric Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
variable {n : ℕ} {Z P V ι : Type*} [TopologicalSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ}
theorem qq5396
    {S : Set (KAF.q0 n 4)} (hS : IsCompact S) (hSD : S ⊆ {x | r x ≤ 0}) :
    IsOpen {A : KAJ.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α |
      ∀ x : S, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
        0 < (KAF.qC (KAJ.q1.value A ⟨x,hSD x.property⟩) z).re} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (sphere (0 : Fin n → Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q : KAJ.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α →
      (S × sphere (0 : Fin n → Quaternion ℝ) 1) → ℝ :=
    fun A p => (KAF.qC (KAJ.q1.value A ⟨p.1,hSD p.1.property⟩) p.2).re
  have hq : Continuous (fun p :
      KAJ.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α ×
        (S × sphere (0 : Fin n → Quaternion ℝ) 1) => q p.1 p.2) := by
    apply KAF.qeD
    · exact continuous_eval.comp
        ((KAJ.q1.q4H.continuous.comp continuous_fst).prodMk (by fun_prop))
    · fun_prop
  have he : {A : KAJ.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α |
      ∀ x : S, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
        0 < (KAF.qC (KAJ.q1.value A ⟨x,hSD x.property⟩) z).re} =
      {A | ∀ p, 0 < q A p} := by
    ext A
    exact ⟨fun h p => h p.1 p.2 p.2.property,fun h x z hz => h (x,⟨z,hz⟩)⟩
  rw [he]
  exact KAF.qvl q hq
theorem qKN
    (e : KAF.q0 n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (A : Z → KAJ.q1 {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)
    {p₀ : Z} (hA : ContinuousAt A p₀)
    (hper : ∀ᶠ p in 𝓝 p₀, KAF.q6 e b (KAJ.qc (KAJ.q1.value (A p))))
    (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (KAF.qC (KAJ.q1.value (A p₀) x) z).re) :
    ∀ᶠ p in 𝓝 p₀, ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (KAF.qC (KAJ.q1.value (A p) x) z).re := by
  have ho := qq5396
    (α := α) (KAF.q3Y e b hK hr) inter_subset_right
  have hn := hA.tendsto (ho.mem_nhds (fun x => hpos ⟨x,x.property.2⟩))
  filter_upwards [hn,hper] with p hp hpp x z hz
  let y := KAF.q2A e b x
  have hy : y ∈ KAF.q1S e b K r :=
    KAF.q4F e b hrp hbounded x.property
  have he := hpp.representative x
  change KAJ.qc (KAJ.q1.value (A p)) y =
    KAJ.qc (KAJ.q1.value (A p)) (x : KAF.q0 n 4) at he
  rw [KAJ.q1b _ hy.2,KAJ.q1b _ x.property] at he
  rw [← he]
  exact hp ⟨y,hy⟩ z hz
end KAD
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace KAN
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
end KAN
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAD
open KAF KAJ KAH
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
    {t : ℝ} (ht : t ∈ I) (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) :
    C.fields.q4o hα J.first J.second (t,v) ∈ KAJ.q7N e b := by
  have hmain : q80 hα (C.fields.background t)
      (C.fields.jacobian t) (C.fields.curvature t) (J.first v) (J.second v) ∈
      KAJ.q7N e b :=
    qKA e b hr hα _ _ _ _ _
      (C.background_periodic t ht) (C.jacobian_periodic t ht)
      (C.curvature_periodic t ht) (J.first_periodic v) (J.second_periodic v)
  exact (KAJ.q7N e b).sub_mem hmain (C.source_periodic t ht)
def q3L.q21
    (C : q3L r α I Φ B₀ f e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (p : ℝ × KAJ.q2.qn (hΩK := hΩK) (α := α) e b) :
    KAJ.q2L (K := {x | r x ≤ 0}) (α := α) e b := by
  classical
  exact if ht : p.1 ∈ I then
    ⟨C.fields.q4o hα J.first J.second p,C.qvP J hr hα ht p.2⟩
  else 0
theorem q3L.qbc
    (C : q3L r α I Φ B₀ f e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (p : ℝ × KAJ.q2.qn (hΩK := hΩK) (α := α) e b)
    (hp : p.1 ∈ I) :
    (C.q21 J hr hα p).val = C.fields.q4o hα J.first J.second p := by
  simp only [q3L.q21,dif_pos hp]
theorem q3L.qgN
    (C : q3L r α I Φ B₀ f e b)
    (J : q1f hΩK α e b) (hr : KAF.q6 e b r) (hα : 0 ≤ α)
    (hI : IsOpen I) :
    ContDiffOn ℝ ∞ (C.q21 J hr hα) {p | p.1 ∈ I} := by
  apply KAN.qKO
    (KAJ.q7N (K := {x | r x ≤ 0}) (α := α) e b).subtypeₗᵢ
    (hI.preimage continuous_fst)
  exact (C.fields.qvL hα J.first J.second).congr
    (fun p hp => C.qbc J hr hα p hp)
end KAD
end
end
section
open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq6916 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6917 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6918 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6919 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
def q20.q4h (C : q20 r α I Φ B₀ f)
    (J : q1f hΩK α e b) (hα : 0 ≤ α) (p : ℝ × (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) : Prop :=
  ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
    0 < (KAF.qC (KAJ.q1.value (C.q3s hα J.first J.second p) x) z).re
theorem q3L.qoA
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I) (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hpos : C.fields.q4h J hα (0,v₀)) :
    ∀ᶠ p : ℝ × (KAJ.q2.qn (hΩK := hΩK) (α := α) e b) in 𝓝 (0,v₀), p.1 ∈ I ∧ C.fields.q4h J hα p := by
  have hopen : IsOpen {p : ℝ × (KAJ.q2.qn (hΩK := hΩK) (α := α) e b) | p.1 ∈ I} := hI.preimage continuous_fst
  have hA : ContinuousAt (C.fields.q3s hα J.first J.second) (0,v₀) :=
    ((C.fields.qvM hα J.first J.second (0,v₀) h0).contDiffAt
      (hopen.mem_nhds h0)).continuousAt
  have hnear : ∀ᶠ p : ℝ × (KAJ.q2.qn (hΩK := hΩK) (α := α) e b) in 𝓝 (0,v₀), p.1 ∈ I := hopen.mem_nhds h0
  have hp := qKN e b hK hr hrp hbounded
    (C.fields.q3s hα J.first J.second) hA
    (hnear.mono (fun p hp => C.qvO J hrp hα hp p.2)) hpos
  exact hnear.and hp
theorem q3L.qq5398
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I) (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hzero : C.q21 J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.q21 J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))).IsInvertible)
    {N : Set (ℝ × (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))} (hN : N ∈ 𝓝 (0,v₀)) :
    ∃ v : ℝ → (KAJ.q2.qn (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, (t,v t) ∈ N ∧ C.q21 J hrp hα (t,v t) = 0 := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr continuous_const⟩
  have hopen : IsOpen {p : ℝ × (KAJ.q2.qn (hΩK := hΩK) (α := α) e b) | p.1 ∈ I} := hI.preimage continuous_fst
  have hQ := (C.qgN J hrp hα hI (0,v₀) h0).contDiffAt
    (hopen.mem_nhds h0)
  exact qq5387 (C.q21 J hrp hα) v₀ hQ hzero hder hN
theorem q3L.qq5399
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I) (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hzero : C.q21 J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.q21 J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.fields.q4h J hα (0,v₀)) :
    ∃ v : ℝ → (KAJ.q2.qn (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, t ∈ I ∧ C.q21 J hrp hα (t,v t) = 0 ∧
        C.fields.q4h J hα (t,v t) := by
  let N : Set (ℝ × (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) := {p | p.1 ∈ I ∧ C.fields.q4h J hα p}
  have hN : N ∈ 𝓝 (0,v₀) := C.qoA J hK hr hrp hbounded hα hI h0 v₀ hpos
  obtain ⟨v,hv,hv0,hev⟩ := C.qq5398 J hr hrp hα hI h0 v₀ hzero hder hN
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hev] with t ht
  exact ⟨ht.1.1,ht.2,ht.1.2⟩
end KAD
end
end
section
open Set Module
open scoped ContDiff
noncomputable section
namespace KAD
open KAF KAJ
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : E → ℝ} {α : ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
def q4X (B₀ : E → ℝ) (Ψ : E → E)
    (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) (x : E) : ℝ :=
  B₀ x + KAJ.qc (KAJ.q2.value v.val) (Ψ x)
omit [ProperSpace E] [Fintype ι] in
theorem qvQ {B₀ : E → ℝ} {Ψ : E → E}
    (hr : Continuous r) (hB : ContDiff ℝ 2 B₀) (hΨ : ContDiff ℝ 2 Ψ)
    (hmap : MapsTo Ψ {x | r x < 0} {x | r x < 0})
    (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) :
    ContDiffOn ℝ 2 (q4X B₀ Ψ v) {x | r x < 0} :=
  hB.contDiffOn.add ((KAJ.q2.q9D
    (isOpen_lt hr continuous_const) v.val).comp hΨ.contDiffOn hmap)
omit [ProperSpace E] [Fintype ι] in
theorem qq5400 {B₀ : E → ℝ} {Ψ : E → E}
    (hB : Continuous B₀) (hΨ : Continuous Ψ)
    (hmap : MapsTo Ψ {x | r x ≤ 0} {x | r x ≤ 0})
    (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) :
    ContinuousOn (q4X B₀ Ψ v) {x | r x ≤ 0} :=
  hB.continuousOn.add ((KAJ.q3T _).comp hΨ.continuousOn hmap)
omit [ProperSpace E] [Fintype ι] in
theorem qq5401 {B₀ : E → ℝ} {Ψ : E → E}
    (hmap : MapsTo Ψ {x | r x = 0} {x | r x = 0})
    (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b)
    {x : E} (hx : r x = 0) : q4X B₀ Ψ v x = B₀ x := by
  have hΨx : r (Ψ x) = 0 := hmap hx
  unfold q4X
  rw [KAJ.q1b (KAJ.q2.value v.val)
    (show Ψ x ∈ {x | r x ≤ 0} from hΨx.le)]
  have hz := v.property.1 (⟨Ψ x,hΨx.le⟩ : {x | r x ≤ 0})
    (show Ψ x ∉ {x | r x < 0} by simp only [Set.mem_ofPred_eq,hΨx,lt_self_iff_false,not_false_eq_true])
  rw [hz,add_zero]
omit [ProperSpace E] [Fintype ι] in
theorem qKP {B₀ : E → ℝ} {Ψ : E → E}
    (hB : KAF.q6 e b B₀)
    (hΨ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b) :
    KAF.q6 e b (q4X B₀ Ψ v) :=
  hB.add (qf0 e b v.property.2 Ψ hΨ)
omit [ProperSpace E] [Fintype ι] in
theorem qq5402 {B₀ : E → ℝ} {Φ Ψ : E → E}
    (hinv : Function.LeftInverse Ψ Φ)
    (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b)
    (x : {x | r x ≤ 0}) :
    q4X B₀ Ψ v (Φ x) - B₀ (Φ x) = KAJ.q2.value v.val x := by
  simp only [q4X,hinv x,KAJ.q1b _ x.property,add_sub_cancel_left]
end KAD
end
end
section
open Set Metric Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
omit [Fintype ι] in
theorem q20.qKQ
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : ℝ} (ht : t ∈ I) (hbij : Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiff ℝ 2 (KAF.q13 Φ t)) (v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    {x : (KAF.q0 n 4)} (hx : r x < 0) :
    KAJ.q1.value (C.q3s hα J.first J.second (t,v)) ⟨x,hx.le⟩ =
      KAF.q4 KAH.q3 (q4X B₀ (KAF.q13 Φ t) v) (Φ (t,x)) := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.qoz hα J.first J.second ht v
    (KAJ.qc (KAJ.q2.value v.val)) ⟨x,hx.le⟩ hbij hB.contDiffAt
    ((KAJ.q2.q9D hΩ v.val).contDiffAt (hΩ.mem_nhds hx)) hi.contDiffAt
  · rw [J.first_value]
    exact (KAJ.q2.q7K hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (KAJ.q2.q7K hΩ v.val hx).2.symm
end KAD
end
end
section
open Set Metric Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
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
theorem q3L.qq5403
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hrp : KAF.q6 e b r) (hB : ContDiff ℝ 2 B₀)
    {t : ℝ} (ht : t ∈ I) (hbij : Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiff ℝ 2 (KAF.q13 Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) (hzero : C.q21 J hrp hα (t,v) = 0) :
    ∀ y, r y < 0 → KAC.qa n
      (KAF.q4 KAH.q3 (q4X B₀ (KAF.q13 Φ t) v) y) = f y := by
  intro y hy
  let x := KAF.q13 Φ t y
  have hx : r x < 0 := (qbd hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hfield := C.fields.qKQ J hα hr hB ht hbij hi v hx
  have hz : C.fields.q4o hα J.first J.second (t,v) = 0 := by
    rw [← C.qbc J hrp hα (t,v) ht,hzero]
    rfl
  have hv := congrArg (fun A => KAJ.q1.value A (⟨x,hx.le⟩ : {x | r x ≤ 0})) hz
  change KAJ.q1.value (q80 hα (C.fields.background t)
    (C.fields.jacobian t) (C.fields.curvature t) (J.first v) (J.second v)) ⟨x,hx.le⟩ -
      KAJ.q1.value (C.fields.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [q80,KAJ.qaS] at hv
  change KAC.qa n (KAJ.q1.value (C.fields.q3s hα J.first J.second (t,v))
    ⟨x,hx.le⟩) - KAJ.q1.value (C.fields.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [hfield,C.fields.source_value t ht,hxy] at hv
  exact sub_eq_zero.mp hv
omit [Fintype ι] in
theorem q20.qq5404
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : ℝ} (ht : t ∈ I) (hbij : Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiff ℝ 2 (KAF.q13 Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (KAF.qC (KAJ.q1.value (C.q3s hα J.first J.second (t,v)) x) z).re) :
    ∀ y, r y < 0 → (KAC.q8
      (KAF.q4 KAH.q3 (q4X B₀ (KAF.q13 Φ t) v) y)).PosDef := by
  intro y hy
  let x := KAF.q13 Φ t y
  have hx : r x < 0 := (qbd hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hc := qvQ hr hB hi
    (fun y hy => (qbd hbij hdom y).mpr hy) v
  have hherm := KAF.q4r KAH.q3
    (hc.contDiffAt ((isOpen_lt hr continuous_const).mem_nhds hy))
  apply (KAF.qba _ hherm).mpr
  intro z hz
  have hh := C.qKQ J hα hr hB ht hbij hi v hx
  rw [hxy] at hh
  rw [← hh]
  exact hpos ⟨x,hx.le⟩ z hz
theorem qKR
    (hn : 1 ≤ n) (e : (KAF.q0 n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {ψ : (KAF.q0 n 4) → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (KAF.q4 KAH.q3 r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : KAF.q6 e b B₀)
    (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0}) (hψc : ContinuousOn ψ {x | r x ≤ 0})
    (hψp : KAF.q6 e b ψ)
    (hψpos : ∀ x, r x < 0 → (KAC.q8 (KAF.q4 KAH.q3 ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    {F Ψ : (KAF.q0 n 4) → (KAF.q0 n 4)} (hΨ : ContDiff ℝ 2 Ψ) (hleft : Function.LeftInverse Ψ F)
    (hFclosed : MapsTo F {x | r x ≤ 0} {x | r x ≤ 0})
    (hΨdom : MapsTo Ψ {x | r x < 0} {x | r x < 0})
    (hΨclosed : MapsTo Ψ {x | r x ≤ 0} {x | r x ≤ 0})
    (hΨbd : MapsTo Ψ {x | r x = 0} {x | r x = 0})
    (hΨp : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : KAJ.q2.qn (hΩK := hΩK) (α := α) e b)
    (hvpos : ∀ x, r x < 0 →
      (KAC.q8 (KAF.q4 KAH.q3 (q4X B₀ Ψ v) x)).PosDef)
    (hvdet : ∀ x, r x < 0 → KAC.qa n (KAF.q4 KAH.q3 (q4X B₀ Ψ v) x) =
      KAC.qa n (KAF.q4 KAH.q3 ψ x)) :
    ∀ x : {x | r x ≤ 0}, KAJ.q2.value v.val x = ψ (F x)-B₀ (F x) := by
  have heq := KAF.qma hn e b hK
    (qvQ hr.continuous hB hΨ hΨdom v) hψ hr
    (qq5400 hB.continuous hΨ.continuous hΨclosed v) hψc hbounded
    hrp (qKP hBp hΨp v) hψp hrpos hvpos hψpos hvdet
    (fun x hx => (qq5401 hΨbd v hx).trans (hψbd x hx).symm)
  intro x
  rw [← qq5402 hleft v x,heq (F x) (hFclosed x.property)]
end KAD
end
end
section
open Set Metric Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
theorem q3L.qq5405
    (hn : 1 ≤ n) (C : q3L r α I Φ B₀ f e b)
    (J : q1f hΩK α e b) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ 2 r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (KAF.q4 KAH.q3 r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : KAF.q6 e b B₀)
    (ψ : (KAF.q0 n 4) → ℝ) (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0})
    (hψc : ContinuousOn ψ {x | r x ≤ 0}) (hψp : KAF.q6 e b ψ)
    (hψpos : ∀ x, r x < 0 → (KAC.q8 (KAF.q4 KAH.q3 ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψeq : ∀ x, r x < 0 → KAC.qa n (KAF.q4 KAH.q3 ψ x) = f x)
    (hbij : ∀ t ∈ I, Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiffOn ℝ ∞ (fun p : ℝ × (KAF.q0 n 4) => KAF.q13 Φ p.1 p.2) {p | p.1 ∈ I})
    (hper : ∀ t ∈ I, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hdom : ∀ t ∈ I, ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hclosed : ∀ t ∈ I, ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)
    (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I) (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hzero : C.q21 J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.q21 J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (KAF.qC (KAJ.q1.value (C.fields.q3s hα J.first J.second (0,v₀)) x) z).re) :
    ∃ v : ℝ → (KAJ.q2.qn (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        KAJ.q2.value (v t).val x = ψ (Φ (t,x))-B₀ (Φ (t,x)) := by
  obtain ⟨v,hv,hv0,he⟩ := C.qq5399 J hK hr.continuous hrp
    hbounded hα hI h0 v₀ hzero hder hpos
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [he] with t ht
  have hit : ContDiff ℝ 2 (KAF.q13 Φ t) :=
    (qt3 hi ht.1).of_le (by simp)
  have hipt := qbd (hbij t ht.1) (hdom t ht.1)
  have hipc := qoB (hbij t ht.1) (hclosed t ht.1)
  have hiv : Function.LeftInverse (KAF.q13 Φ t) (fun x => Φ (t,x)) :=
    Function.leftInverse_invFun (hbij t ht.1).injective
  apply qKR hn e b hK hr hrp hbounded hrpos hB hBp
    hψ hψc hψp hψpos hψbd hit hiv
    (fun x hx => (hclosed t ht.1 x).mpr hx)
    (fun x hx => (hipt x).mpr hx) (fun x hx => (hipc x).mpr hx)
    (fun x hx => le_antisymm ((hipc x).mpr hx.le)
      (not_lt.mp (fun h => (ne_of_lt ((hipt x).mp h)) hx)))
    (fun l x => KAF.qdj t (hbij t ht.1) _ (hper t ht.1 l) x) (v t)
  · exact C.fields.qq5404 J hα hr.continuous hB ht.1 (hbij t ht.1) hit
      (hdom t ht.1) (v t) ht.2.2
  · intro y hy
    exact (C.qq5403 J hα hr.continuous hrp hB ht.1 (hbij t ht.1) hit
      (hdom t ht.1) (v t) ht.2.1 y hy).trans (hψeq y hy).symm
end KAD
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH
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
local instance qq6924 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6925 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6926 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6927 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq6928 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq6929 : AddZeroClass (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
theorem qKS (hα : 0 ≤ α) (g : (KAJ.q2 (F := ℝ) hΩK α)) :
    fderiv ℝ (KAF.q44 hα KAH.q3) g =
      (fderiv ℝ (KAJ.q3z hα n) (KAF.qN hΩK α KAH.q3 g)).comp
        (KAF.qN hΩK α KAH.q3) := by
  exact (qq5390 hα (KAF.qN hΩK α KAH.q3) g).fderiv
omit [Fintype ι] in
theorem q1f.qq5406 (J : q1f hΩK α e b) :
    KAJ.q2.q2w.comp
      (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL = J.second := by
  ext v : 1
  exact (KAJ.q1.q2D (J.second_value v)).symm
omit [Fintype ι] in
theorem q1f.qKT (J : q1f hΩK α e b) :
    (KAF.qN hΩK α KAH.q3).comp
        (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL =
      (KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp J.second := by
  have hh := congrArg
    (fun L => (KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp L)
    J.qq5406
  simpa only [KAF.qN,ContinuousLinearMap.comp_assoc] using! hh
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem q20.qvR
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (g : (KAJ.q2 (F := ℝ) hΩK α)) (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0 + J.second v₀ = KAJ.q2.q2w g) :
    (KAJ.q1.mapCLM (KAF.q1P KAH.q3)) (C.background 0) +
      ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp J.second) v₀ =
        KAF.qN hΩK α KAH.q3 g := by
  exact (KAJ.q1.map_sum_eq (X := ↥{x | r x ≤ 0}) (α := α) (F := KAF.q0 n 4 →L[ℝ] KAF.q0 n 4 →L[ℝ] ℝ) (G := Matrix (Fin n) (Fin n) (Quaternion ℝ)) (KAF.q1P (m := n) KAH.q3)) (C.background 0) (J.second v₀) (KAJ.q2.q2w g) hbase
omit [Fintype ι] in
set_option maxHeartbeats 2400000 in
theorem q20.qq5407
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (hα : 0 ≤ α) (g : (KAJ.q2 (F := ℝ) hΩK α)) (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0 + J.second v₀ = KAJ.q2.q2w g) :
    (fderiv ℝ (KAJ.q3z hα n)
      ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)) (C.background 0) +
        ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp J.second) v₀)).comp
      ((KAJ.q1.mapCLM (KAF.q1P KAH.q3)).comp J.second) =
      ((fderiv ℝ (KAF.q44 hα KAH.q3) g).comp
        (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL) := by
  let pin := (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  have hb := congrArg (fderiv ℝ (KAJ.q3z hα n))
    (C.qvR J g v₀ hbase)
  have hm := congrArg (fun T => T.comp pin)
    (qKS hα g)
  have hh := congrArg₂ (fun F L => F.comp L) hb J.qKT.symm
  exact hh.trans ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans hm.symm)
omit [Fintype ι] in
theorem q20.qq5408
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α)
    (g : (KAJ.q2 (F := ℝ) hΩK α)) (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0 + J.second v₀ = KAJ.q2.q2w g) :
    HasFDerivAt (fun v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b) => C.q4o hα J.first J.second (0,v))
      ((fderiv ℝ (KAF.q44 hα KAH.q3) g).comp
        (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL) v₀ := by
  exact (C.qq5393 hI hΦ hα J.first J.second v₀).congr_fderiv
    (C.qq5407 J hα g v₀ hbase)
theorem q3L.qq5409
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x) (g : (KAJ.q2 (F := ℝ) hΩK α)) (v₀ w : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.fields.background 0 + J.second v₀ = KAJ.q2.q2w g) :
    (((fderiv ℝ (C.q21 J hr hα) (0,v₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))) w).val =
      fderiv ℝ (KAF.q44 hα KAH.q3) g w.val := by
  have hQ : DifferentiableAt ℝ (C.q21 J hr hα) (0,v₀) :=
    ((C.qgN J hr hα hI (0,v₀) h0).contDiffAt
      ((hI.preimage continuous_fst).mem_nhds h0)).differentiableAt (by simp)
  have he := qq5388
    (KAJ.q7N (K := {x | r x ≤ 0}) (α := α) e b).subtypeL
    (C.q21 J hr hα)
    (fun v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b) => C.fields.q4o hα J.first J.second (0,v))
    _ v₀ hQ (C.fields.qq5408 J h0 hΦ hα g v₀ hbase)
    (fun v => C.qbc J hr hα (0,v) h0)
  exact congrArg (fun L => L w) he
end KAD
end
end
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq6930 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6931 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6932 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6933 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6934 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6935 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6413 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6937 : AddZeroClass (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6938 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq6939 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
theorem q3L.qq5410
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : KAF.q6 e b (fun x => r x < 0))
    (hKper : KAF.q6 e b (fun x => r x ≤ 0))
    (g : (KAJ.q2 (F := ℝ) hΩK α)) (hg : KAF.q6 e b (KAJ.qc (KAJ.q2.value g)))
    (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) (hbase : C.fields.background 0 + J.second v₀ = KAJ.q2.q2w g) :
    (fderiv ℝ (C.q21 J hr hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) =
        fderiv ℝ (KAF.q3J hΩ hclosure hΩper hKper hα KAH.q3 g hg) 0 := by
  ext w : 1
  apply Subtype.ext
  have hleft := C.qq5409 J hr hα hI h0 hΦ g v₀ w hbase
  have hright := KAF.qgJ
    hΩ hclosure hΩper hKper hα KAH.q3 g hg (0 : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) w
  have heq : g + (0 : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)).val = g := by simp only [ZeroMemClass.coe_zero,add_zero]
  exact hleft.trans ((congrArg
    (fun z : (KAJ.q2 (F := ℝ) hΩK α) => fderiv ℝ (KAF.q44 hα KAH.q3) z w.val) heq).symm.trans
      hright.symm)
theorem q3L.qq5411
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    (hr : KAF.q6 e b r) (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : KAF.q6 e b (fun x => r x < 0))
    (hKper : KAF.q6 e b (fun x => r x ≤ 0))
    (g : (KAJ.q2 (F := ℝ) hΩK α)) (hg : KAF.q6 e b (KAJ.qc (KAJ.q2.value g)))
    (v₀ : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) (hbase : C.fields.background 0 + J.second v₀ = KAJ.q2.q2w g)
    (hinv : (fderiv ℝ (KAF.q3J hΩ hclosure hΩper hKper hα KAH.q3 g hg) 0).IsInvertible) :
    ((fderiv ℝ (C.q21 J hr hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  rw [C.qq5410 J hr hα hI h0 hΦ hΩ hclosure hΩper hKper g hg v₀ hbase]
  exact hinv
end KAD
end
end
section
open Set Metric Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace KAD
open KAF KAJ KAH KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : KAF.q0 n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × KAF.q0 n 4 → KAF.q0 n 4}
  {B₀ f : KAF.q0 n 4 → ℝ}
  {e : KAF.q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq6940 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6941 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6942 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6943 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6944 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6945 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6946 : NormedAddCommGroup ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6947 : NormedSpace ℝ ((KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4) →L[ℝ] (KAF.q0 n 4)) := inferInstance
local instance qq6948 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6949 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6950 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6951 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq6952 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq6953 : AddZeroClass (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
omit [Fintype ι] in
theorem q20.qq5412
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (B : (KAJ.q2 (F := ℝ) hΩK α))
    (hB : ∀ x : {x | r x ≤ 0}, KAJ.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x)
    (v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) : C.background 0 + J.second v = KAJ.q2.q2w (B+v.val) := by
  have hb : C.background 0 = B.val.2.2 :=
    C.qq5391 h0 hΦ B.val.2.2 hB
  have hv : J.second v = v.val.val.2.2 :=
    KAJ.q1.q2D (J.second_value v)
  change C.background 0 + J.second v = B.val.2.2 + v.val.val.2.2
  exact congrArg₂ (· + ·) hb hv
omit [Fintype ι] in
theorem q20.qq5413
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α) (v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) :
    C.q3s hα J.first J.second (0,v) =
      KAJ.q1.map (KAF.q1P KAH.q3) (C.background 0+J.second v) := by
  exact C.qq5395 h0 hΦ hα J.first J.second v
omit [Fintype ι] in
theorem q20.qq5414
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α) (g : (KAJ.q2 (F := ℝ) hΩK α)) (v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0+J.second v = KAJ.q2.q2w g) :
    C.q3s hα J.first J.second (0,v) = KAF.qN hΩK α KAH.q3 g := by
  have hb := congrArg (KAJ.q1.map (KAF.q1P KAH.q3)) hbase
  exact (C.qq5413 J h0 hΦ hα v).trans hb
theorem q3L.qq5415
    (C : q3L r α I Φ B₀ f e b) (J : q1f hΩK α e b)
    (hrp : KAF.q6 e b r) (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α) (g : (KAJ.q2 (F := ℝ) hΩK α)) (v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.fields.background 0+J.second v = KAJ.q2.q2w g)
    (heq : ∀ x : {x | r x ≤ 0},
      KAC.qa n (KAJ.q1.value (KAF.qN hΩK α KAH.q3 g) x) = f x) :
    C.q21 J hrp hα (0,v) = 0 := by
  apply Subtype.ext
  have heq' : ∀ x, KAC.qa n (KAJ.q1.value
      (KAJ.q1.map (KAF.q1P KAH.q3) g.val.2.2) x) = f x := heq
  have hz : C.fields.q4o hα J.first J.second (0,v) = 0 := by
    exact C.fields.qq5394 h0 hΦ hα J.first J.second v
      g.val.2.2 hbase heq'
  exact (C.qbc J hrp hα (0,v) h0).trans hz
omit [Fintype ι] in
theorem q20.qq5416
    (C : q20 r α I Φ B₀ f) (J : q1f hΩK α e b)
    (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α) (g : (KAJ.q2 (F := ℝ) hΩK α)) (v : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0+J.second v = KAJ.q2.q2w g)
    (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (KAF.qC (KAJ.q1.value (KAF.qN hΩK α KAH.q3 g) x) z).re) :
    C.q4h J hα (0,v) := by
  unfold q20.q4h
  rw [C.qq5414 J h0 hΦ hα g v hbase]
  exact hpos
end KAD
end
end
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF
open KAJ KAD KAH KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : q0 n 4 → ℝ} {α : ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq6954 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6955 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6956 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6957 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6958 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6959 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6960 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6961 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq6962 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq6963 : AddZeroClass (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
theorem qq5417
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (B₀ f : (q0 n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hB₀p : q6 e b B₀) (hfp : q6 e b f)
    (B : (KAJ.q2 (F := ℝ) hΩK α)) (hBp : q6 e b (KAJ.qc (KAJ.q2.value B)))
    (hB₂ : ∀ x : {x | r x ≤ 0}, KAJ.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) (ψ : (q0 n 4) → ℝ) (hψ : ContDiff ℝ 2 ψ) (hψp : q6 e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψ₂ : ∀ x : {x | r x ≤ 0}, KAJ.q2.qt (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x)
    (hpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → KAC.qa n (q4 KAH.q3 ψ x) = f x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hinv : (fderiv ℝ (q3J hΩ hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAH.q3 B hBp) u).IsInvertible) :
    qvK e b r ψ B₀ hΩK α := by
  obtain ⟨J⟩ := KAD.qvN (by omega) e b hK hr hrp hbounded hreg hΩK hα hα1
  have hgp : q6 e b (KAJ.qc (KAJ.q2.value (B+u.val))) := by
    change q6 e b (KAJ.qc (KAJ.q2.value B+KAJ.q2.value u.val))
    rw [KAJ.qfW]
    exact hBp.add u.property.2
  have hH (x : {x | r x ≤ 0}) :
      KAJ.q1.value (qN hΩK α KAH.q3 (B+u.val)) x =
        q4 KAH.q3 ψ x :=
    q7u KAH.q3 (B+u.val) ψ x (hψ₂ x)
  intro D
  obtain ⟨C⟩ := D.qq5386 hK hr.continuous hrp hbounded hα.le hα1
    B₀ f hB₀ hf hB₀p.fderiv.fderiv hfp
  have hI : IsOpen {t : ℝ | |t| < D.radius} := isOpen_lt continuous_abs continuous_const
  have h0 : (0 : ℝ) ∈ {t | |t| < D.radius} := by simpa using D.radius_pos
  have hbase := C.fields.qq5412 J h0 D.at_zero B hB₂ u
  have hzero := C.qq5415 J hrp h0 D.at_zero hα.le (B+u.val) u hbase
    (fun x ↦ by rw [hH x]; exact heq x x.property)
  have hshift := qKH hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAH.q3
    B (B+u.val) hBp hgp u rfl
  have hder := C.qq5411 J hrp hα.le hI h0 D.at_zero hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) (B+u.val) hgp u hbase
    (by rw [hshift]; exact hinv)
  have hpositive := C.fields.qq5416 J h0 D.at_zero hα.le (B+u.val) u hbase
    (fun x ↦ by
      rw [hH x]
      exact (qba _
        (q4r KAH.q3 hψ.contDiffAt)).mp (hpos x x.property))
  obtain ⟨v,hv,hv0,hvalue⟩ := C.qq5405 hn J hK
    (hr.of_le (by simp)) hrp hbounded hrpos (hB₀.of_le (by simp)) hB₀p
    ψ hψ.contDiffOn hψ.continuous.continuousOn hψp (fun x hx ↦ hpos x hx.le) hψbd
    (fun x hx ↦ heq x hx.le) D.bijective D.inverse_smooth
    (fun t ht l x ↦ D.equivariant t l x) D.open_domain D.closed_domain
    hα.le hI h0 u hzero hder hpositive
  let inc : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b) →L[ℝ] (KAJ.q2 (F := ℝ) hΩK α) := (KAJ.q2.q2a (hΩK := hΩK) (α := α) e b).subtypeL
  refine ⟨fun t ↦ inc (v t),?_,hvalue⟩
  exact inc.contDiff.contDiffAt.comp 0 hv
end KAF
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAJ KAH KAC
variable {m n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qcd.qq5418
    [Nontrivial (q0 n 4)] (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (q0 n 4))
    {e : (q0 n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (q0 n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : qcd e b r ψ B hΩD α)
    (hr : ContDiff ℝ 3 r) (hrp : q6 e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (q0 n 4)) (P' : (q0 n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P' y)) =ᶠ[𝓝 (G x)] id)
    (c : ℝ) (hlevel : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1, r (G z) = -c * ℓ z)
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (KAC.q8 (q4 KAH.q3 ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      KAC.qa n (q4 KAH.q3 ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  apply qq5380 (hΩD := hΩD) (α := α) hr hreg hψ hB G P' hG hP load hl
    ℓ ν hν hR hGS hPG hGP _ hpos he
  intro v hv
  have hzero : (0 : (EuclideanSpace ℝ (Fin m))) ∈ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    simp only [mem_inter_iff,Set.mem_ofPred_eq,map_zero,le_refl,true_and,mem_ball,dist_self]
    exact hR
  obtain ⟨D,hD⟩ := qox j e b r hrp hG hP rfl
    (hPG 0 hzero) ((-c) • ℓ) 0 (by
      intro z hz
      simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel z hz) v
    (by simp only [smul_apply,hv,smul_zero])
  obtain ⟨U,hU,hvalue⟩ := hc D
  obtain ⟨O,hO,hzeroO,hgerm⟩ := qov hGS hvalue hD
  exact ⟨O,hO,hzeroO,U,hU,hgerm⟩
end KAF
end
end
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace KAF
open KAJ KAH KAC KAE
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qcd.qq5419
    [Nontrivial (q0 n 4)] (hn : 1 ≤ n)
    {e : (q0 n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (q0 n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : qcd e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → KAC.qa n (q4 KAH.q3 ψ x) = load x)
    {a : (q0 n 4)} (ha : r a = 0) :
    ∃ O : Set (q0 n 4), IsOpen O ∧ a ∈ O ∧ ∃ g : (q0 n 4) → ℝ, ContDiff ℝ 4 g ∧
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
    KAE.qn9 k hr' a' (hreg' a' ha') isOpen_univ (mem_univ a')
  have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
  obtain ⟨hPa,RV,hRV,W,hW,haW,hballW,hGP₀,hPW⟩ :=
    KAE.qbT (hP₀.of_le (by simp)) (hG₀.of_le (by simp))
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
  obtain ⟨ρ,hρ,hρR,g,hg,hgeq⟩ := hc.qq5418 j
    (hr.of_le (by simp)) hrp hreg hψ hB G P' hG hP load hl
    (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp) hR
    hside hPG hGP c hlevel (fun z hz ↦ hpos _ (hside z hz)) (fun z hz ↦ he _ (hside z hz))
  let O : Set (q0 n 4) := (j.symm ⁻¹' W) ∩ P' ⁻¹' ball 0 ρ
  have hO : IsOpen O := (hW.preimage j.symm.continuous).inter (isOpen_ball.preimage hP.continuous)
  have haO : a ∈ O := by
    refine ⟨haW,?_⟩
    change dist (P₀ (j.symm a)) 0 < ρ
    rw [show P₀ (j.symm a) = 0 from hPa,dist_self]
    exact hρ
  refine ⟨O,hO,haO,fun x ↦ g (P' x),hg.comp (hP.of_le (by simp)),?_⟩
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
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAM
open KAF KAJ
variable {m N : ℕ} {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qq5420
    (hm : 0 < m) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : KAF.q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : KAJ.q2 (F := ℝ) hΩD α) (hU : U ∈ KAJ.q2.q2a e b)
    (hN : 2 ≤ N)
    (hf : ContDiffOn ℝ N (KAJ.qc (KAJ.q2.value U)) {x | r x ≤ 0}) :
    ∃ g : E → ℝ, ContDiff ℝ N g ∧ KAF.q6 e b g ∧
      (∀ x, r x = 0 → g x = 0) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.value U x = g x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qs U x = fderiv ℝ g x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qt U x =
        fderiv ℝ (fderiv ℝ g) x) := by
  have hper : KAF.q6 e b (KAJ.qc (KAJ.q2.value U)) := hU.2
  obtain ⟨g, hg, hgp, hgeq⟩ := qtu hm L
    e b hC r hr hrp hbounded hreg (KAJ.qc (KAJ.q2.value U)) hper hf
  have heq : ∀ x : {x | r x ≤ 0}, g x = KAJ.q2.value U x := by
    intro x
    simpa only [KAJ.q1b _ x.property] using hgeq x x.property
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r (hr.of_le (by simp)) hreg]
  obtain ⟨hfirst, hsecond⟩ := KAJ.q2.qnb
    (isOpen_lt hr.continuous continuous_const) hclosure U g
    (hg.of_le (by exact_mod_cast hN)) heq
  refine ⟨g, hg, hgp, ?_, (fun x => (heq x).symm),
    (fun x => (hfirst x).symm), (fun x => (hsecond x).symm)⟩
  intro x hx
  rw [heq ⟨x, hx.le⟩]
  exact hU.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false, not_false_eq_true])
end KAM
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAF
open KAJ
variable {m : ℕ} {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Nontrivial E] in
theorem qq5421
    (hm : 0 < m) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : KAJ.q2 (F := ℝ) hΩD α) (hU : U ∈ KAJ.q2.q2a e b) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ q6 e b g ∧
      (∀ x, r x = 0 → g x = 0) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.value U x = g x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qs U x = fderiv ℝ g x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qt U x =
        fderiv ℝ (fderiv ℝ g) x) := by
  exact KAM.qq5420 hm L e b hC
    r hr hrp hbounded hreg U hU (by norm_num)
    (qKt (hr.of_le (by simp)) hreg U)
end KAF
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
theorem qq5422
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : Continuous r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {q : ℕ} (f : E → ℝ) (hfp : q6 e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ q f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ q g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ q g ∧ q6 e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  apply KAM.qFp
    e b hC hr hrp hbounded q f hfp
  intro x hx
  by_cases hi : r x < 0
  · refine ⟨{x | r x < 0},isOpen_lt hr continuous_const,hi,f,?_,?_⟩
    · intro y hy
      exact (hint y hy).contDiffWithinAt
    · intro y hy hyr
      rfl
  · exact hbd x (le_antisymm hx (le_of_not_gt hi))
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
open KAJ KAH KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem qcd.qq5423
    [Nontrivial (q0 n 4)] (hn : 1 ≤ n)
    {e : (q0 n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {K : Set V} (hK : IsCompact K)
    {r ψ B : (q0 n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : qcd e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hψp : q6 e b ψ) (hB : ContDiff ℝ ∞ B)
    (load : (q0 n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → KAC.qa n (q4 KAH.q3 ψ x) = load x) :
    ∃ g : (q0 n 4) → ℝ, ContDiff ℝ 4 g ∧ q6 e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨g,hg,hgp,hgeq⟩ := qq5422
    e b hK hr.continuous hrp hbounded ψ hψp
    (fun x hx ↦ hc.qq5381 hr.continuous hrp hψ (hB.of_le (by simp)) hx)
    (by
      intro a ha
      obtain ⟨O,hO,haO,v,hv,heq⟩ := hc.qq5419 hn
        hr hrp hreg hψ hB load hl hpos he ha
      exact ⟨O,hO,haO,v,hv.contDiffOn,heq⟩)
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r (hr.of_le (by simp)) hreg]
  obtain ⟨hfirst,hsecond⟩ := qKU
    (isOpen_lt hr.continuous continuous_const) hΩD hclosure
    (hg.of_le (by norm_num)) hψ (fun x hx ↦ hgeq x hx)
  exact ⟨g,hg,hgp,hgeq,(fun x hx ↦ hfirst hx),(fun x hx ↦ hsecond hx)⟩
end KAF
end
end
section
noncomputable section
open Set Module
open scoped ContDiff
namespace KAF
open KAJ KAH
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : q0 n 4 → ℝ} {α : ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq6968 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6969 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6970 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6971 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qq5424 [Nontrivial (q0 n 4)]
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (B₀ : (q0 n 4) → ℝ) (hB₀ : ContDiff ℝ 2 B₀) (hB₀p : q6 e b B₀)
    (B : (KAJ.q2 (F := ℝ) hΩK α))
    (hB₀v : ∀ x : {x | r x ≤ 0}, KAJ.q2.value B x = B₀ x)
    (hB₁ : ∀ x : {x | r x ≤ 0}, KAJ.q2.qs B x = fderiv ℝ B₀ x)
    (hB₂ : ∀ x : {x | r x ≤ 0}, KAJ.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b)) :
    ∃ ψ : (q0 n 4) → ℝ, ContDiff ℝ 2 ψ ∧ q6 e b ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.value (B+u.val) x = ψ x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qs (B+u.val) x = fderiv ℝ ψ x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qt (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨v,hv,hvp,hvbd,hv₀,hv₁,hv₂⟩ := qq5421
    (m := n*4) (by omega) (q4V n).symm.toContinuousLinearEquiv e b hK
    r hr hrp hbounded hreg u.val u.property
  refine ⟨B₀+v,hB₀.add hv,hB₀p.add hvp,?_,?_,?_,?_⟩
  · intro x hx
    simp only [Pi.add_apply,hvbd x hx,add_zero]
  · intro x
    change KAJ.q2.value B x+KAJ.q2.value u.val x = B₀ x+v x
    rw [hB₀v,hv₀]
  · intro x
    change KAJ.q2.qs B x+KAJ.q2.qs u.val x = _
    rw [hB₁,hv₁,fderiv_add (hB₀.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)]
  · intro x
    change KAJ.q2.qt B x+KAJ.q2.qt u.val x = _
    rw [hB₂,hv₂]
    exact (qgd hB₀ hv x).symm
end KAF
end
end
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF
open KAJ KAH KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : q0 n 4 → ℝ} {α : ℝ}
  {e : q0 n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance qq6972 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6973 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6974 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6975 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6976 : NormedAddCommGroup (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6977 : NormedSpace ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6978 : Module ℝ (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
local instance qq6979 : IsBoundedSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance qq6980 : ContinuousSMul ℝ (KAJ.q2 (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance qq6981 : AddZeroClass (KAJ.q2 (F := ℝ) hΩK α) := inferInstance
theorem qq5425 [Nontrivial (q0 n 4)]
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : q6 e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x < 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (B₀ f : (q0 n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hB₀p : q6 e b B₀) (hfp : q6 e b f)
    (B : (KAJ.q2 (F := ℝ) hΩK α)) (hBp : q6 e b (KAJ.qc (KAJ.q2.value B)))
    (hB₀v : ∀ x : {x | r x ≤ 0}, KAJ.q2.value B x = B₀ x)
    (hB₁ : ∀ x : {x | r x ≤ 0}, KAJ.q2.qs B x = fderiv ℝ B₀ x)
    (hB₂ : ∀ x : {x | r x ≤ 0}, KAJ.q2.qt B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (KAJ.q2.qn (hΩK := hΩK) (α := α) e b))
    (hpos : ∀ x : {x | r x ≤ 0},
      (KAC.q8 (KAJ.q1.value (qN hΩK α KAH.q3 (B+u.val)) x)).PosDef)
    (heq : ∀ x : {x | r x ≤ 0},
      KAC.qa n (KAJ.q1.value (qN hΩK α KAH.q3 (B+u.val)) x) = f x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hinv : (fderiv ℝ (q3J hΩ hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le KAH.q3 B hBp) u).IsInvertible) :
    ∃ ψ : (q0 n 4) → ℝ, ContDiff ℝ 4 ψ ∧ q6 e b ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.value (B+u.val) x = ψ x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qs (B+u.val) x = fderiv ℝ ψ x) ∧
      (∀ x : {x | r x ≤ 0}, KAJ.q2.qt (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) ∧
      (∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 ψ x)).PosDef) ∧
      (∀ x, r x ≤ 0 → KAC.qa n (q4 KAH.q3 ψ x) = f x) := by
  obtain ⟨v,hv,hvp,hvbd,hv₀,hv₁,hv₂⟩ := qq5424 hn hK
    hr hrp hbounded hreg B₀ (hB₀.of_le (by simp)) hB₀p B hB₀v hB₁ hB₂ u
  have hH (x : {x | r x ≤ 0}) :
      KAJ.q1.value (qN hΩK α KAH.q3 (B+u.val)) x =
        q4 KAH.q3 v x :=
    q7u KAH.q3 (B+u.val) v x (hv₂ x)
  have hvpos (x : (q0 n 4)) (hx : r x ≤ 0) : (KAC.q8 (q4 KAH.q3 v x)).PosDef := by
    rw [← hH ⟨x,hx⟩]
    exact hpos ⟨x,hx⟩
  have hveq (x : (q0 n 4)) (hx : r x ≤ 0) : KAC.qa n (q4 KAH.q3 v x) = f x := by
    rw [← hH ⟨x,hx⟩]
    exact heq ⟨x,hx⟩
  have hc := qq5417 hn hK hr hrp hbounded hreg hrpos
    hα hα1 B₀ f hB₀ hf hB₀p hfp B hBp hB₂ u v hv hvp hvbd hv₂ hvpos hveq hΩ hclosure hinv
  obtain ⟨ψ,hψ,hψp,hψ₀,hψ₁,hψ₂⟩ := hc.to_two.qq5423 hn hK
    hr hrp hbounded hreg hv hvp hB₀ f hf hvpos hveq
  have hjet₂ (x : {x | r x ≤ 0}) : KAJ.q2.qt (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x := (hv₂ x).trans (hψ₂ x x.property).symm
  have hnew (x : {x | r x ≤ 0}) :=
    q7u KAH.q3 (B+u.val) ψ x (hjet₂ x)
  refine ⟨ψ,hψ,hψp,(fun x hx ↦ (hψ₀ x hx.le).trans (hvbd x hx)),
    (fun x ↦ (hv₀ x).trans (hψ₀ x x.property).symm),
    (fun x ↦ (hv₁ x).trans (hψ₁ x x.property).symm),hjet₂,?_,?_⟩
  · intro x hx
    rw [← hnew ⟨x,hx⟩]
    exact hpos ⟨x,hx⟩
  · intro x hx
    rw [← hnew ⟨x,hx⟩]
    exact heq ⟨x,hx⟩
end KAF
end
end
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace KAF
open KAH KAJ KAC
variable {n : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance qq6982 : NormedAddCommGroup ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6983 : NormedSpace ℝ ((q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6984 : NormedAddCommGroup ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
local instance qq6985 : NormedSpace ℝ ((q0 n 4) →L[ℝ] (q0 n 4) →L[ℝ] ℝ) := inferInstance
theorem qR.qq5426
    (hn : 1 ≤ n) (e : (q0 n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (q0 n 4) → ℝ} [hlin : Fact (LinearControl e lat r)]
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀)
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    (hrp : q6 e lat r) (hB₀p : q6 e lat B₀)
    (hF₀p : q6 e lat F₀) (hF₁p : q6 e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (KAC.q8 (q4 KAH.q3 r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (s : qR e lat r B₀ F₀ F₁) :
    ∀ᶠ t in 𝓝 s.t, t ∈ Icc (0 : ℝ) 1 → q79 e lat r B₀ F₀ F₁ t := by
  let : NeZero n := ⟨by omega⟩
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x hx => (show r x < 0 from hx).le
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [KAA.q7t r (hr.of_le (by simp)) hreg]
  obtain ⟨B,_,_,_,hBv,hB₁,hB₂,hBp⟩ := qji
    (hΩD := hΩD) (α := (1/2:ℝ)) e lat hK hr.continuous hrp hbounded B₀
    (hB₀.of_le (by simp)) hB₀p (by norm_num) (by norm_num)
  have hrough := s.qq5326 hn e lat hK hr (hB₀.of_le (by simp))
    (hF₀.of_le (by simp)) (hF₁.of_le (by simp)) hrp hB₀p hF₀p hF₁p hbounded
    hreg hrpos hpos₀ hpos₁ hΩ hclosure (by norm_num : (0:ℝ)<1/2) (by norm_num)
    B hBp hB₂
  filter_upwards [hrough] with t ht
  intro hparam
  obtain ⟨u,hupos,hueq,huinv⟩ := ht
  have hft : ContDiff ℝ ∞ (q1a F₀ F₁ t) :=
    (contDiff_const.mul hF₀).add (contDiff_const.mul hF₁)
  obtain ⟨ψ,hψ,hψp,hψbd,_,_,_,hψpos,hψeq⟩ :=
    qq5425 hn hK hr hrp hbounded hreg
      (fun x hx => hrpos x hx.le) (by norm_num : (0:ℝ)<1/2) (by norm_num)
      B₀ (q1a F₀ F₁ t) hB₀ hft hB₀p (qtg e lat hF₀p hF₁p t)
      B hBp hBv hB₁ hB₂ u hupos hueq hΩ hclosure huinv
  exact KAF.q79.qq4404 e lat hparam (hB₀.of_le (by simp)) hB₀p
    ψ hψ hψp hψbd hψpos hψeq
end KAF
end
end

open KAF KAJ KAC KAH

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1_H1_R1.H2
  intro m hm
  dsimp only
  intro P V ι _ _ _ _ _ _ _ L b K hK r hr hp hb hg hpos hx hlin B F G hB hF hG hBp hFp hGp hFpos hGpos
  letI : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  letI : Nonempty {x | r x ≤ 0} := hx
  letI : Fact (LinearControl L b r) := ⟨by
    intro α ha hb ψ hψ hψp hψpos
    apply hlin α ha hb ψ hψ hψp
    simp only [(quaternionSymbol m).exists.choose_spec.1]
    exact hψpos⟩
  simp only [(quaternionSymbol m).exists.choose_spec.1, (pfaffianVariation m).exists.choose_spec.1] at hpos ⊢
  rintro t ht ⟨u,hu,hup,hz,hpo,he⟩
  let s : qR L b r B F G := ⟨t,ht,u,hu,hup,hz,hpo,he⟩
  have hs := qR.qq5426 hm L b hK hr hB hF hG hp hBp hFp hGp
    hb hg hpos hFpos hGpos s
  filter_upwards [hs] with y hy
  intro hparam
  obtain ⟨v,rfl⟩ := hy hparam
  exact ⟨v.u,v.smooth,v.periodic,v.zero,v.positive,v.equation⟩
