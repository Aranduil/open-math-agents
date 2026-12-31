import OMAStatements.S_oeis_a178207

-- Problem: A178207: a(n) = 4*n - 2*A000120(n) + 1 where A000120(n) = number of nonzero digits in the binary representation of n.
-- Upstream: formal-conjectures statements/oeis-a178207.lean:0 (declaration OMA.S_oeis_a178207.main)
-- Credit: @huurou
-- uses note #3188609
-- uses note #3188877

open scoped Manifold ContDiff

namespace A178207Common

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The conjectured ambient dimension for an `n`-dimensional manifold. -/
def ambientDim (n : ℕ) : ℕ := 4 * n - 2 * (Nat.digits 2 n).sum + 1

/-- Tangents at distinct points and the chord between their images are independent. -/
def TotallySkew {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    (f : M → Space d) : Prop :=
  ∀ x y : M, x ≠ y →
    Function.Injective (fun w : (Space n × Space n) × ℝ =>
      let dx : Space d := mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f x w.1.1
      let dy : Space d := mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f y w.1.2
      dx + dy + w.2 • (f y - f x))

/-- Exact statement of `OMA.S_oeis_a178207.main` parameterized by universe `u`. -/
def MainStmt.{u} : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Space n) M]
    [IsManifold 𝓘(ℝ, Space n) ∞ M], 1 < n →
    ∃ f : M → Space (ambientDim n),
      ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Space (ambientDim n)) ∞ f ∧
      Topology.IsEmbedding f ∧
      (∀ p : M, Function.Injective (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space (ambientDim n)) f p)) ∧
      TotallySkew (n := n) f

abbrev Vec4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := Metric.sphere (0 : Vec4) 1

/-- Construct a `Vec4` from 4 real coordinates `(w, x, y, z)`. -/
def mkVec4 (w x y z : ℝ) : Vec4 :=
  WithLp.toLp 2 ![w, x, y, z]

/-- Quaternion multiplication on `Vec4`. -/
def qmul (u v : Vec4) : Vec4 :=
  mkVec4
    (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3)
    (u 0 * v 1 + u 1 * v 0 + u 2 * v 3 - u 3 * v 2)
    (u 0 * v 2 - u 1 * v 3 + u 2 * v 0 + u 3 * v 1)
    (u 0 * v 3 + u 1 * v 2 - u 2 * v 1 + u 3 * v 0)

noncomputable def qA : Vec4 := mkVec4 (1 / Real.sqrt 2) 0 0 (1 / Real.sqrt 2)
def qB : Vec4 := mkVec4 0 1 0 0

lemma norm_sq_vec4 (u : Vec4) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

lemma norm_sq_mkVec4 (w x y z : ℝ) :
    ‖mkVec4 w x y z‖ ^ 2 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_vec4]
  rfl

lemma norm_qmul (u v : Vec4) : ‖qmul u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖qmul u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_vec4 u, norm_sq_vec4 v]
    simp only [qmul, norm_sq_mkVec4]
    ring
  nlinarith [norm_nonneg (qmul u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

lemma norm_qA : ‖qA‖ = 1 := by
  have hsq : ‖qA‖ ^ 2 = 1 := by
    simp only [qA, norm_sq_mkVec4]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  nlinarith [norm_nonneg qA]

lemma norm_qB : ‖qB‖ = 1 := by
  have hsq : ‖qB‖ ^ 2 = 1 := by
    simp only [qB, norm_sq_mkVec4]
    norm_num
  nlinarith [norm_nonneg qB]

/-- Right action `q ↦ q * (1 + k) / √2` on `S3`. -/
noncomputable def actA (q : S3) : S3 :=
  ⟨qmul q.1 qA, by
    rw [Metric.mem_sphere, dist_zero_right, norm_qmul, norm_qA, mul_one]
    have hq := Metric.mem_sphere.mp q.2
    rw [dist_zero_right] at hq
    exact hq⟩

/-- Right action `q ↦ q * i` on `S3`. -/
def actB (q : S3) : S3 :=
  ⟨qmul q.1 qB, by
    rw [Metric.mem_sphere, dist_zero_right, norm_qmul, norm_qB, mul_one]
    have hq := Metric.mem_sphere.mp q.2
    rw [dist_zero_right] at hq
    exact hq⟩

/-- 7×7 orthogonal equivariance matrix for `actA`. -/
def MA : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1,  0,  0,  0,  0,  0,  0;
     0, -1,  0,  0,  0,  0,  0;
     0,  0,  0, -1,  0,  0,  0;
     0,  0,  1,  0,  0,  0,  0;
     0,  0,  0,  0,  1,  0,  0;
     0,  0,  0,  0,  0, -1,  0;
     0,  0,  0,  0,  0,  0, -1]

/-- 7×7 orthogonal equivariance matrix for `actB`. -/
def MB : Matrix (Fin 7) (Fin 7) ℝ :=
  !![-1,  0,  0, 0, 0, 0, 0;
      0, -1,  0, 0, 0, 0, 0;
      0,  0, -1, 0, 0, 0, 0;
      0,  0,  0, 1, 0, 0, 0;
      0,  0,  0, 0, 1, 0, 0;
      0,  0,  0, 0, 0, 1, 0;
      0,  0,  0, 0, 0, 0, 1]

/-- Extract the first 7 columns of a 9×9 matrix. -/
def first7 (G : Matrix (Fin 9) (Fin 9) ℝ) : Matrix (Fin 9) (Fin 7) ℝ :=
  fun i j => G i (Fin.castAdd 2 j)

/-- Bridge check: Sec1 + Sec2 + Sec3 immediately imply `¬ MainStmt.{u}`. -/
theorem bridge_test.{u}
    (hSec1 : MainStmt.{u} →
      ∃ U : S3 → Matrix (Fin 9) (Fin 7) ℝ,
        Continuous U ∧
        (∀ q : S3, (U q).transpose * (U q) = 1) ∧
        (∀ q : S3, U (actA q) = U q * MA) ∧
        (∀ q : S3, U (actB q) = U q * MB))
    (hSec2 : ∀ U : S3 → Matrix (Fin 9) (Fin 7) ℝ,
      Continuous U →
      (∀ q : S3, (U q).transpose * (U q) = 1) →
      ∃ G : S3 → Matrix (Fin 9) (Fin 9) ℝ,
        Continuous G ∧
        (∀ q : S3, (G q).transpose * (G q) = 1) ∧
        (∀ q : S3, (G q).det = 1) ∧
        (∀ q : S3, first7 (G q) = U q))
    (hSec3 : ∀ G : S3 → Matrix (Fin 9) (Fin 9) ℝ,
      Continuous G →
      (∀ q : S3, (G q).transpose * (G q) = 1) →
      (∀ q : S3, (G q).det = 1) →
      (∀ q : S3, first7 (G (actA q)) = first7 (G q) * MA) →
      (∀ q : S3, first7 (G (actB q)) = first7 (G q) * MB) →
      False) :
    ¬ MainStmt.{u} := by
  intro hmain
  obtain ⟨U, hUc, hUo, hUA, hUB⟩ := hSec1 hmain
  obtain ⟨G, hGc, hGo, hGd, hGe⟩ := hSec2 U hUc hUo
  exact hSec3 G hGc hGo hGd
    (fun q => by rw [hGe, hGe, hUA])
    (fun q => by rw [hGe, hGe, hUB])

end A178207Common

namespace A178207Sec1

open A178207Common

/-! ### 1. Veronese曲面と単位円の直積によるコンパクト滑らか3次元多様体 -/

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Veronese := {P : Mat3 // P.transpose = P ∧ P * P = P ∧ P.trace = 1}
abbrev S1 := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}
abbrev M0 := Veronese × S1
abbrev M.{u} := ULift.{u} M0

def normSq3 (v : Fin 3 → ℝ) : ℝ := ∑ k : Fin 3, (v k) ^ 2

lemma normSq3_pos_of_ne {v : Fin 3 → ℝ} {k : Fin 3} (hk : v k ≠ 0) : 0 < normSq3 v := by
  have hle : (v k) ^ 2 ≤ normSq3 v :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ k)
  nlinarith [sq_pos_of_ne_zero hk]

lemma normSq3_eq_zero_iff (v : Fin 3 → ℝ) : normSq3 v = 0 ↔ v = 0 := by
  constructor
  · intro h; funext k
    have hle : (v k) ^ 2 ≤ normSq3 v :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ k)
    change v k = 0; nlinarith [sq_nonneg (v k)]
  · intro h; simp [normSq3, h]

noncomputable def projMat (v : Fin 3 → ℝ) : Mat3 :=
  fun a b => (v a * v b) / normSq3 v

lemma projMat_transpose (v : Fin 3 → ℝ) : (projMat v).transpose = projMat v := by
  ext a b; simp [Matrix.transpose_apply, projMat, mul_comm]

lemma projMat_mul_self {v : Fin 3 → ℝ} (hv : normSq3 v ≠ 0) :
    projMat v * projMat v = projMat v := by
  ext a b; simp only [Matrix.mul_apply, projMat]
  have hf : ∑ k : Fin 3, (v a * v k / normSq3 v) * (v k * v b / normSq3 v) =
      (v a * v b / (normSq3 v * normSq3 v)) * ∑ k : Fin 3, (v k) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hf]; change (v a * v b / (normSq3 v * normSq3 v)) * normSq3 v = _; field_simp [hv]

lemma projMat_trace {v : Fin 3 → ℝ} (hv : normSq3 v ≠ 0) : (projMat v).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, projMat]
  have hf : ∑ a : Fin 3, v a * v a / normSq3 v = (∑ a : Fin 3, (v a) ^ 2) / normSq3 v := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hf]; exact div_self hv

lemma projMat_mem_V {v : Fin 3 → ℝ} (hv : normSq3 v ≠ 0) :
    projMat v ∈ {P : Mat3 | P.transpose = P ∧ P * P = P ∧ P.trace = 1} :=
  ⟨projMat_transpose v, projMat_mul_self hv, projMat_trace hv⟩

lemma projMat_smul {v : Fin 3 → ℝ} {c : ℝ} (hc : c ≠ 0) :
    projMat (fun k => c * v k) = projMat v := by
  ext a b; simp only [projMat, normSq3]
  have hs : ∑ k : Fin 3, (c * v k) ^ 2 = c ^ 2 * ∑ k : Fin 3, (v k) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  by_cases h0 : ∑ k : Fin 3, (v k) ^ 2 = 0
  · simp [h0]
  · field_simp [pow_ne_zero 2 hc, h0]

lemma sum_sq_eq_trace_mul (Q : Mat3) (hQ : Q.transpose = Q) :
    ∑ a : Fin 3, ∑ b : Fin 3, (Q a b) ^ 2 = (Q * Q).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hab : Q b a = Q a b := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ a) b
  rw [hab]; ring

lemma eq_projMat_of_pos_diag (P : Veronese) (i : Fin 3) (hi : 0 < P.1 i i) :
    P.1 = projMat (fun a => P.1 a i) := by
  have hsym : ∀ a b, P.1 b a = P.1 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun P.2.1 a) b
  have hmul : ∀ a b, ∑ k : Fin 3, P.1 a k * P.1 k b = P.1 a b := fun a b => by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun P.2.2.1 a) b
  set u : Fin 3 → ℝ := fun a => P.1 a i
  have hu : normSq3 u = P.1 i i := by
    calc ∑ k : Fin 3, (P.1 k i) ^ 2 = ∑ k : Fin 3, P.1 i k * P.1 k i :=
          Finset.sum_congr rfl fun k _ => by rw [hsym k i]; ring
      _ = P.1 i i := hmul i i
  have hune : normSq3 u ≠ 0 := by linarith
  set Q : Mat3 := P.1 - projMat u
  have hQt : Q.transpose = Q := by simp [Q, P.2.1, projMat_transpose]
  have hPu : P.1 * projMat u = projMat u := by
    ext a b; simp only [Matrix.mul_apply, projMat, u]
    have hf : ∑ k : Fin 3, P.1 a k * (P.1 k i * P.1 b i / normSq3 u) =
        (∑ k : Fin 3, P.1 a k * P.1 k i) * (P.1 b i / normSq3 u) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hf, hmul a i]; ring
  have huP : projMat u * P.1 = projMat u := by
    simpa [Matrix.transpose_mul, projMat_transpose, P.2.1] using congr_arg Matrix.transpose hPu
  have hQ2 : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, P.2.2.1, hPu, huP, projMat_mul_self hune]; abel
  have hsum : ∑ a : Fin 3, ∑ b : Fin 3, (Q a b) ^ 2 = 0 := by
    rw [sum_sq_eq_trace_mul Q hQt, hQ2]
    simp [Q, Matrix.trace_sub, P.2.2.2, projMat_trace hune]
  ext a b
  have h1 : (Q a b) ^ 2 ≤ ∑ c : Fin 3, (Q a c) ^ 2 :=
    Finset.single_le_sum (fun c _ => sq_nonneg (Q a c)) (Finset.mem_univ b)
  have h2 : ∑ c : Fin 3, (Q a c) ^ 2 ≤ ∑ d : Fin 3, ∑ c : Fin 3, (Q d c) ^ 2 :=
    Finset.single_le_sum (fun d _ => Finset.sum_nonneg fun c _ => sq_nonneg (Q d c)) (Finset.mem_univ a)
  exact sub_eq_zero.mp (by change Q a b = 0; nlinarith [sq_nonneg (Q a b)])

instance : SecondCountableTopology Mat3 :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
instance : SecondCountableTopology Veronese :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance : CompactSpace Veronese := by
  let S : Set Mat3 := {P : Mat3 | P.transpose = P ∧ P * P = P ∧ P.trace = 1}
  have h1 : IsClosed {P : Mat3 | P.transpose = P} :=
    isClosed_eq continuous_id.matrix_transpose continuous_id
  have h2 : IsClosed {P : Mat3 | P * P = P} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id
  have h3 : IsClosed {P : Mat3 | P.trace = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_id.matrix_elem i i) continuous_const
  have hclosed : IsClosed S := h1.inter (h2.inter h3)
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : S ⊆ Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1 := by
    intro P ⟨hPt, hP2, hPtr⟩ i _ j _
    have hsum : ∑ a : Fin 3, ∑ b : Fin 3, (P a b) ^ 2 = 1 := by
      rw [sum_sq_eq_trace_mul P hPt, hP2, hPtr]
    have h1 : (P i j) ^ 2 ≤ ∑ c : Fin 3, (P i c) ^ 2 :=
      Finset.single_le_sum (fun c _ => sq_nonneg (P i c)) (Finset.mem_univ j)
    have h2 : ∑ c : Fin 3, (P i c) ^ 2 ≤ ∑ d : Fin 3, ∑ c : Fin 3, (P d c) ^ 2 :=
      Finset.single_le_sum (fun d _ => Finset.sum_nonneg fun c _ => sq_nonneg (P d c)) (Finset.mem_univ i)
    exact ⟨by nlinarith, by nlinarith⟩
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance : CompactSpace S1 := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}
  have hclosed : IsClosed S :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hsub : S ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro p hp; change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
           ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
  exact isCompact_iff_compactSpace.mp ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub)

section UniverseM
universe u

instance : CompactSpace (M.{u}) := Homeomorph.ulift.symm.compactSpace
instance : T2Space (M.{u}) := Homeomorph.ulift.symm.t2Space
instance : SecondCountableTopology (M.{u}) :=
  Homeomorph.ulift.isInducing.secondCountableTopology

end UniverseM

def vecOf (i : Fin 3) (y : ℝ × ℝ) : Fin 3 → ℝ :=
  fun k => if k = i then 1 else if k = i + 1 then y.1 else y.2

lemma vecOf_self (i : Fin 3) (y : ℝ × ℝ) : vecOf i y i = 1 := by simp [vecOf]
lemma vecOf_add_one (i : Fin 3) (y : ℝ × ℝ) : vecOf i y (i + 1) = y.1 := by
  have : i + 1 ≠ i := by fin_cases i <;> decide
  simp [vecOf, this]
lemma vecOf_add_two (i : Fin 3) (y : ℝ × ℝ) : vecOf i y (i + 2) = y.2 := by
  have h1 : i + 2 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  simp [vecOf, h1, h2]

lemma normSq3_vecOf_pos (i : Fin 3) (y : ℝ × ℝ) : 0 < normSq3 (vecOf i y) :=
  normSq3_pos_of_ne (by rw [vecOf_self]; exact one_ne_zero)

noncomputable def vTo (i : Fin 3) (P : Veronese) : ℝ × ℝ :=
  (P.1 i (i + 1) / P.1 i i, P.1 i (i + 2) / P.1 i i)

noncomputable def vInv (i : Fin 3) (y : ℝ × ℝ) : Veronese :=
  ⟨projMat (vecOf i y), projMat_mem_V (ne_of_gt (normSq3_vecOf_pos i y))⟩

lemma vTo_vInv (i : Fin 3) (y : ℝ × ℝ) : vTo i (vInv i y) = y := by
  have hs : normSq3 (vecOf i y) ≠ 0 := ne_of_gt (normSq3_vecOf_pos i y)
  simp only [vTo, vInv, projMat, vecOf_self, vecOf_add_one, vecOf_add_two]
  ext <;> field_simp [hs]

lemma vInv_vTo (i : Fin 3) (P : Veronese) (hi : 0 < P.1 i i) : vInv i (vTo i P) = P := by
  have hsym : ∀ a b, P.1 b a = P.1 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun P.2.1 a) b
  apply Subtype.ext; change projMat (vecOf i (vTo i P)) = P.1
  rw [eq_projMat_of_pos_diag P i hi]
  have hvec : vecOf i (vTo i P) = fun k => (P.1 i i)⁻¹ * P.1 k i := by
    funext k
    have hc : k = i ∨ k = i + 1 ∨ k = i + 2 := by fin_cases i <;> fin_cases k <;> decide
    rcases hc with rfl | rfl | rfl
    · simp [vecOf_self, inv_mul_cancel₀ (ne_of_gt hi)]
    · simp [vecOf_add_one, vTo, hsym (i + 1) i, div_eq_inv_mul]
    · simp [vecOf_add_two, vTo, hsym (i + 2) i, div_eq_inv_mul]
  rw [hvec, projMat_smul (inv_ne_zero (ne_of_gt hi))]

lemma exists_pos_diag (P : Veronese) : ∃ i : Fin 3, 0 < P.1 i i := by
  by_contra h; push Not at h
  have : P.1.trace ≤ 0 := Finset.sum_nonpos fun i _ => h i
  linarith [P.2.2.2]

def sgn (s : Bool) : ℝ := if s then 1 else -1
lemma sgn_sq (s : Bool) : (sgn s) ^ 2 = 1 := by cases s <;> norm_num [sgn]

noncomputable def sTo (s : Bool) (p : S1) : ℝ := p.1.2 / (1 + sgn s * p.1.1)

noncomputable def sInv (s : Bool) (t : ℝ) : S1 :=
  ⟨(sgn s * (1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)), by
    have hd : 1 + t ^ 2 ≠ 0 := by positivity
    have hε := sgn_sq s
    field_simp [hd]; nlinarith⟩

lemma sInv_pos (s : Bool) (t : ℝ) : 0 < 1 + sgn s * (sInv s t).1.1 := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hε := sgn_sq s
  have heq : 1 + sgn s * (sInv s t).1.1 = 2 / (1 + t ^ 2) := by
    simp only [sInv]; field_simp [ne_of_gt hd]; nlinarith
  rw [heq]; positivity

lemma sTo_sInv (s : Bool) (t : ℝ) : sTo s (sInv s t) = t := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hε := sgn_sq s
  simp only [sTo, sInv]; field_simp [ne_of_gt hd]
  rw [show 1 + t ^ 2 + sgn s ^ 2 * (1 - t ^ 2) = 2 by rw [hε]; ring]; ring

lemma sInv_sTo (s : Bool) (p : S1) (hp : 0 < 1 + sgn s * p.1.1) : sInv s (sTo s p) = p := by
  have hε := sgn_sq s
  have hc := p.2
  set d : ℝ := 1 + sgn s * p.1.1
  have hd : d ≠ 0 := ne_of_gt hp
  have hden : 1 + (p.1.2 / d) ^ 2 = 2 / d := by field_simp [hd]; simp only [d]; nlinarith
  apply Subtype.ext; ext
  · change sgn s * (1 - (p.1.2 / d) ^ 2) / (1 + (p.1.2 / d) ^ 2) = p.1.1
    rw [hden]; field_simp [hd]; simp only [d]
    have hfac : (1 + sgn s * p.1.1) ^ 2 - p.1.2 ^ 2 = 2 * sgn s * p.1.1 * (1 + sgn s * p.1.1) := by
      nlinarith [hε, hc]
    rw [hfac]; ring_nf; rw [show sgn s ^ 3 = sgn s by rw [pow_succ, hε, one_mul]]
    rw [hε]; ring
  · change 2 * (p.1.2 / d) / (1 + (p.1.2 / d) ^ 2) = p.1.2
    rw [hden]; field_simp [hd]

lemma exists_s1_chart (p : S1) : ∃ s : Bool, 0 < 1 + sgn s * p.1.1 := by
  by_cases h : 0 < 1 + p.1.1
  · exact ⟨true, by simpa [sgn] using h⟩
  · exact ⟨false, by simp only [sgn, Bool.false_eq_true, ↓reduceIte]; linarith⟩

/-- `M`上の有理6チャート(終域は`Space 3`全体) -/
noncomputable def chart.{u} (k : Fin 3 × Bool) : OpenPartialHomeomorph (M.{u}) (Space 3) where
  toFun m := WithLp.toLp 2 ![(vTo k.1 m.down.1).1, (vTo k.1 m.down.1).2, sTo k.2 m.down.2]
  invFun z := ULift.up (vInv k.1 (z 0, z 1), sInv k.2 (z 2))
  source := {m | 0 < m.down.1.1 k.1 k.1 ∧ 0 < 1 + sgn k.2 * m.down.2.1.1}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := by
    refine ⟨?_, sInv_pos k.2 (z 2)⟩
    have hs := normSq3_vecOf_pos k.1 (z 0, z 1)
    change 0 < (vecOf k.1 (z 0, z 1) k.1 * vecOf k.1 (z 0, z 1) k.1) / normSq3 (vecOf k.1 (z 0, z 1))
    rw [vecOf_self, mul_one]; positivity
  left_inv' m hm := by
    apply ULift.ext; ext1
    · exact vInv_vTo k.1 m.down.1 hm.1
    · exact sInv_sTo k.2 m.down.2 hm.2
  right_inv' z _ := by
    ext j; fin_cases j <;> simp [vTo_vInv, sTo_sInv]
  open_source := by
    have hV : Continuous (fun m : M.{u} => m.down.1) :=
      (continuous_fst : Continuous (Prod.fst : M0 → Veronese)).comp continuous_uliftDown
    have hS : Continuous (fun m : M.{u} => m.down.2) :=
      (continuous_snd : Continuous (Prod.snd : M0 → S1)).comp continuous_uliftDown
    have he : Continuous (fun m : M.{u} => m.down.1.1 k.1 k.1) :=
      (continuous_subtype_val.comp hV).matrix_elem k.1 k.1
    have h1 : IsOpen {m : M.{u} | 0 < m.down.1.1 k.1 k.1} :=
      isOpen_lt (continuous_const : Continuous (fun _ : M.{u} => (0 : ℝ))) he
    have h2 : IsOpen {m : M.{u} | 0 < 1 + sgn k.2 * m.down.2.1.1} :=
      isOpen_lt (continuous_const : Continuous (fun _ : M.{u} => (0 : ℝ)))
        (continuous_const.add (continuous_const.mul
          (continuous_fst.comp (continuous_subtype_val.comp hS))))
    exact h1.inter h2
  open_target := isOpen_univ
  continuousOn_toFun := by
    let src : Set (M.{u}) := {m | 0 < m.down.1.1 k.1 k.1 ∧ 0 < 1 + sgn k.2 * m.down.2.1.1}
    have hV : Continuous (fun m : M.{u} => m.down.1) :=
      (continuous_fst : Continuous (Prod.fst : M0 → Veronese)).comp continuous_uliftDown
    have hS : Continuous (fun m : M.{u} => m.down.2) :=
      (continuous_snd : Continuous (Prod.snd : M0 → S1)).comp continuous_uliftDown
    have he : ∀ a b : Fin 3, Continuous (fun m : M.{u} => m.down.1.1 a b) := fun a b =>
      (continuous_subtype_val.comp hV).matrix_elem a b
    have hc := continuous_fst.comp (continuous_subtype_val.comp hS)
    have hs := continuous_snd.comp (continuous_subtype_val.comp hS)
    have hpi : ContinuousOn (fun m : M.{u} =>
        ![(vTo k.1 m.down.1).1, (vTo k.1 m.down.1).2, sTo k.2 m.down.2]) src := by
      refine continuousOn_pi.mpr fun j => ?_
      fin_cases j
      · exact (he k.1 (k.1 + 1)).continuousOn.div (he k.1 k.1).continuousOn fun _ hm => ne_of_gt hm.1
      · exact (he k.1 (k.1 + 2)).continuousOn.div (he k.1 k.1).continuousOn fun _ hm => ne_of_gt hm.1
      · exact hs.continuousOn.div (continuous_const.add (continuous_const.mul hc)).continuousOn
          fun _ hm => ne_of_gt hm.2
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
  continuousOn_invFun := by
    have hcoord : ∀ j : Fin 3, Continuous (fun z : Space 3 => z j) :=
      fun j => (continuous_apply j).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    have hv_vec : ∀ a : Fin 3, Continuous (fun z : Space 3 => vecOf k.1 (z 0, z 1) a) := fun a => by
      simp only [vecOf]; split_ifs
      · exact continuous_const
      · exact hcoord 0
      · exact hcoord 1
    have hnsq : Continuous (fun z : Space 3 => normSq3 (vecOf k.1 (z 0, z 1))) :=
      continuous_finsetSum _ fun a _ => (hv_vec a).pow 2
    have hv : Continuous (fun z : Space 3 => vInv k.1 (z 0, z 1)) :=
      Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun b =>
        ((hv_vec a).mul (hv_vec b)).div hnsq fun z => ne_of_gt (normSq3_vecOf_pos k.1 (z 0, z 1))) _
    have hs_den : Continuous (fun z : Space 3 => 1 + (z 2) ^ 2) :=
      continuous_const.add ((hcoord 2).pow 2)
    have hs : Continuous (fun z : Space 3 => sInv k.2 (z 2)) :=
      Continuous.subtype_mk
        (((continuous_const.mul (continuous_const.sub ((hcoord 2).pow 2))).div hs_den
            fun _ => by positivity).prodMk
         ((continuous_const.mul (hcoord 2)).div hs_den fun _ => by positivity)) _
    exact (continuous_uliftUp.comp (hv.prodMk hs)).continuousOn

section ManifoldM
universe u

noncomputable instance : ChartedSpace (Space 3) (M.{u}) where
  atlas := Set.range (chart.{u})
  chartAt m := chart (Classical.choose (exists_pos_diag m.down.1),
    Classical.choose (exists_s1_chart m.down.2))
  mem_chart_source m :=
    ⟨Classical.choose_spec (exists_pos_diag m.down.1),
     Classical.choose_spec (exists_s1_chart m.down.2)⟩
  chart_mem_atlas _ := ⟨_, rfl⟩

end ManifoldM

lemma contDiffAt_space3_of_coords {f : Space 3 → Space 3} {z : Space 3}
    (h : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun w : Space 3 => f w j) z) : ContDiffAt ℝ ∞ f z :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr h)

lemma contDiffAt_coord3 (j : Fin 3) (z : Space 3) : ContDiffAt ℝ ∞ (fun w : Space 3 => w j) z :=
  (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).contDiff.contDiffAt

lemma contDiffAt_vecOf_comp (i a : Fin 3) (z : Space 3) :
    ContDiffAt ℝ ∞ (fun w : Space 3 => vecOf i (w 0, w 1) a) z := by
  simp only [vecOf]; split_ifs
  · exact contDiffAt_const
  · exact contDiffAt_coord3 0 z
  · exact contDiffAt_coord3 1 z

lemma chart_trans_contDiffOn.{u} (k k' : Fin 3 × Bool) :
    ContDiffOn ℝ ∞ (chart.{u} k' ∘ (chart.{u} k).symm)
      ((chart.{u} k).symm ⁻¹' (chart.{u} k').source) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hvec_ne : vecOf k.1 (z 0, z 1) k'.1 ≠ 0 := by
    intro h0
    have h1 : 0 < (vInv k.1 (z 0, z 1)).1 k'.1 k'.1 := hz.1
    have h2 : (vInv k.1 (z 0, z 1)).1 k'.1 k'.1 = 0 := by simp [vInv, projMat, h0]
    linarith
  have hV_eq : ∀ (a : Fin 3) (w : Space 3),
      (vInv k.1 (w 0, w 1)).1 k'.1 a / (vInv k.1 (w 0, w 1)).1 k'.1 k'.1 =
        vecOf k.1 (w 0, w 1) a / vecOf k.1 (w 0, w 1) k'.1 := fun a w => by
    by_cases hwa : vecOf k.1 (w 0, w 1) k'.1 = 0
    · simp [vInv, projMat, hwa]
    · simp only [vInv, projMat]; field_simp [ne_of_gt (normSq3_vecOf_pos k.1 (w 0, w 1)), hwa]
  have hS_eq : ∀ w : Space 3, sTo k'.2 (sInv k.2 (w 2)) = if k.2 = k'.2 then w 2 else (w 2)⁻¹ :=
    fun w => by
      by_cases hk : k.2 = k'.2
      · simp [hk, sTo_sInv]
      · have hsgn : sgn k'.2 = -sgn k.2 := by cases h1 : k.2 <;> cases h2 : k'.2 <;> simp_all [sgn]
        have hε := sgn_sq k.2
        simp only [hk, ↓reduceIte, sTo, sInv, hsgn]
        by_cases hw : w 2 = 0
        · simp [hw]
        · field_simp [show 1 + (w 2) ^ 2 ≠ 0 by positivity, hw]
          rw [show 1 + (w 2) ^ 2 + -(sgn k.2 ^ 2 * (1 - (w 2) ^ 2)) = 2 * (w 2) ^ 2 by rw [hε]; ring]
          exact div_self (by positivity)
  have hz2_ne : k.2 ≠ k'.2 → z 2 ≠ 0 := fun hne h0 => by
    have hsgn : sgn k'.2 = -sgn k.2 := by cases h1 : k.2 <;> cases h2 : k'.2 <;> simp_all [sgn]
    have hε := sgn_sq k.2
    have h1 : 0 < 1 + sgn k'.2 * (sInv k.2 (z 2)).1.1 := hz.2
    have hval : 1 + sgn k'.2 * (sInv k.2 (z 2)).1.1 = 0 := by
      simp only [sInv, hsgn, h0]; ring_nf; rw [hε]; ring
    linarith
  refine contDiffAt_space3_of_coords fun j => ?_
  fin_cases j
  · change ContDiffAt ℝ ∞ (fun w : Space 3 => (vTo k'.1 (vInv k.1 (w 0, w 1))).1) z
    have : (fun w : Space 3 => (vTo k'.1 (vInv k.1 (w 0, w 1))).1) =
        fun w => vecOf k.1 (w 0, w 1) (k'.1 + 1) / vecOf k.1 (w 0, w 1) k'.1 :=
      funext (hV_eq (k'.1 + 1))
    rw [this]; exact (contDiffAt_vecOf_comp k.1 (k'.1 + 1) z).div (contDiffAt_vecOf_comp k.1 k'.1 z) hvec_ne
  · change ContDiffAt ℝ ∞ (fun w : Space 3 => (vTo k'.1 (vInv k.1 (w 0, w 1))).2) z
    have : (fun w : Space 3 => (vTo k'.1 (vInv k.1 (w 0, w 1))).2) =
        fun w => vecOf k.1 (w 0, w 1) (k'.1 + 2) / vecOf k.1 (w 0, w 1) k'.1 :=
      funext (hV_eq (k'.1 + 2))
    rw [this]; exact (contDiffAt_vecOf_comp k.1 (k'.1 + 2) z).div (contDiffAt_vecOf_comp k.1 k'.1 z) hvec_ne
  · change ContDiffAt ℝ ∞ (fun w : Space 3 => sTo k'.2 (sInv k.2 (w 2))) z
    rw [funext hS_eq]
    by_cases hk : k.2 = k'.2
    · simp only [hk, ↓reduceIte]; exact contDiffAt_coord3 2 z
    · simp only [hk, ↓reduceIte]; exact (contDiffAt_coord3 2 z).inv (hz2_ne hk)

section IsManifoldM
universe u

instance : IsManifold 𝓘(ℝ, Space 3) ∞ (M.{u}) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Space 3) ∞ (M.{u}) fun e e' he he' => ?_
  rcases he with ⟨k, rfl⟩; rcases he' with ⟨k', rfl⟩
  have h := chart_trans_contDiffOn.{u} k k'
  refine h.congr (fun _ _ => rfl) |>.mono ?_
  intro z hz
  exact hz.1.2

end IsManifoldM

/-! ### 2. 四元数回転正規直交三組 -/

def imPart (u : Vec4) : Space 3 := WithLp.toLp 2 ![u 1, u 2, u 3]
def qconj (u : Vec4) : Vec4 := mkVec4 (u 0) (-u 1) (-u 2) (-u 3)
def ei : Vec4 := mkVec4 0 1 0 0
def ej : Vec4 := mkVec4 0 0 1 0
def ek : Vec4 := mkVec4 0 0 0 1

lemma qmul_assoc (u v w : Vec4) : qmul (qmul u v) w = qmul u (qmul v w) := by
  ext i; fin_cases i <;> simp [qmul, mkVec4] <;> ring

lemma qconj_qmul (u v : Vec4) : qconj (qmul u v) = qmul (qconj v) (qconj u) := by
  ext i; fin_cases i <;> simp [qconj, qmul, mkVec4] <;> ring

lemma qA_conj_ei : qmul (qmul qA ei) (qconj qA) = ej := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  ext i; fin_cases i <;> (simp [qA, ei, ej, qmul, qconj, mkVec4]; try (field_simp [hs]; linarith))

lemma qA_conj_ej : qmul (qmul qA ej) (qconj qA) = -ei := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  ext i; fin_cases i <;> (simp [qA, ei, ej, qmul, qconj, mkVec4]; try (field_simp [hs]; linarith))

lemma qA_conj_ek : qmul (qmul qA ek) (qconj qA) = ek := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  ext i; fin_cases i <;> (simp [qA, ek, qmul, qconj, mkVec4]; try (field_simp [hs]; linarith))

lemma qB_conj_ei : qmul (qmul qB ei) (qconj qB) = ei := by
  ext i; fin_cases i <;> simp [qB, ei, qmul, qconj, mkVec4]
lemma qB_conj_ej : qmul (qmul qB ej) (qconj qB) = -ej := by
  ext i; fin_cases i <;> simp [qB, ej, qmul, qconj, mkVec4]
lemma qB_conj_ek : qmul (qmul qB ek) (qconj qB) = -ek := by
  ext i; fin_cases i <;> simp [qB, ek, qmul, qconj, mkVec4]

def rotVec (q : S3) (e : Vec4) : Space 3 := imPart (qmul (qmul q.1 e) (qconj q.1))
def rotA (q : S3) : Space 3 := rotVec q ei
def rotB (q : S3) : Space 3 := rotVec q ej
def rotC (q : S3) : Space 3 := rotVec q ek

lemma rotVec_neg (q : S3) (e : Vec4) : rotVec q (-e) = -rotVec q e := by
  ext i; fin_cases i <;> simp [rotVec, imPart, qmul, mkVec4] <;> ring

lemma rotVec_conj_mul (q : S3) (r e : Vec4) :
    qmul (qmul (qmul q.1 r) e) (qconj (qmul q.1 r)) =
      qmul (qmul q.1 (qmul (qmul r e) (qconj r))) (qconj q.1) := by
  simp only [qconj_qmul, qmul_assoc]

lemma rotA_actA (q : S3) : rotA (actA q) = rotB q := by
  simp only [rotA, rotB, rotVec, actA, rotVec_conj_mul, qA_conj_ei]
lemma rotB_actA (q : S3) : rotB (actA q) = -rotA q := by
  simp only [rotA, rotB, rotVec, actA, rotVec_conj_mul, qA_conj_ej]
  exact rotVec_neg q ei
lemma rotC_actA (q : S3) : rotC (actA q) = rotC q := by
  simp only [rotC, rotVec, actA, rotVec_conj_mul, qA_conj_ek]
lemma rotA_actB (q : S3) : rotA (actB q) = rotA q := by
  simp only [rotA, rotVec, actB, rotVec_conj_mul, qB_conj_ei]
lemma rotB_actB (q : S3) : rotB (actB q) = -rotB q := by
  simp only [rotB, rotVec, actB, rotVec_conj_mul, qB_conj_ej]
  exact rotVec_neg q ej
lemma rotC_actB (q : S3) : rotC (actB q) = -rotC q := by
  simp only [rotC, rotVec, actB, rotVec_conj_mul, qB_conj_ek]
  exact rotVec_neg q ek

lemma s3_norm_sq (q : S3) : (q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2 + (q.1 3) ^ 2 = 1 := by
  have h : ‖q.1‖ = 1 := by simp
  have := norm_sq_vec4 q.1; rw [h] at this; linarith

lemma rotA_normSq (q : S3) : normSq3 (rotA q) = 1 := by
  have hq := s3_norm_sq q
  simp only [normSq3, rotA, rotVec, imPart, qmul, qconj, ei, mkVec4, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  calc _ = ((q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2 + (q.1 3) ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hq, one_pow]

lemma rotB_normSq (q : S3) : normSq3 (rotB q) = 1 := by
  have hq := s3_norm_sq q
  simp only [normSq3, rotB, rotVec, imPart, qmul, qconj, ej, mkVec4, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  calc _ = ((q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2 + (q.1 3) ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hq, one_pow]

lemma rotC_normSq (q : S3) : normSq3 (rotC q) = 1 := by
  have hq := s3_norm_sq q
  simp only [normSq3, rotC, rotVec, imPart, qmul, qconj, ek, mkVec4, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  calc _ = ((q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2 + (q.1 3) ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hq, one_pow]

lemma rotA_ne_zero (q : S3) : rotA q ≠ 0 := fun h => by
  have := rotA_normSq q; simp [normSq3, h] at this
lemma rotB_ne_zero (q : S3) : rotB q ≠ 0 := fun h => by
  have := rotB_normSq q; simp [normSq3, h] at this

lemma rotA_dot_rotB (q : S3) : ∑ i : Fin 3, rotA q i * rotB q i = 0 := by
  simp only [rotA, rotB, rotVec, imPart, qmul, qconj, ei, ej, mkVec4, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  ring

lemma rotA_dot_rotC (q : S3) : ∑ i : Fin 3, rotA q i * rotC q i = 0 := by
  simp only [rotA, rotC, rotVec, imPart, qmul, qconj, ei, ek, mkVec4, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  ring

lemma rotB_dot_rotC (q : S3) : ∑ i : Fin 3, rotB q i * rotC q i = 0 := by
  simp only [rotB, rotC, rotVec, imPart, qmul, qconj, ej, ek, mkVec4, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  ring

lemma continuous_rotVec (e : Vec4) : Continuous (fun q : S3 => rotVec q e) := by
  have hq : ∀ i : Fin 4, Continuous (fun q : S3 => q.1 i) := fun i =>
    (EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hpi : Continuous (fun q : S3 =>
      ![qmul (qmul q.1 e) (qconj q.1) 1,
        qmul (qmul q.1 e) (qconj q.1) 2,
        qmul (qmul q.1 e) (qconj q.1) 3]) := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp [qmul, qconj, mkVec4] <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

/-! ### 3. 局所チャート表現と1次独立性 -/

noncomputable def piV (u : Space 3) : Veronese :=
  if h : u ≠ 0 then
    ⟨projMat u, projMat_mem_V fun hz => h (by ext k; exact congr_fun ((normSq3_eq_zero_iff u).mp hz) k)⟩
  else vInv 0 (0, 0)

lemma piV_neg (u : Space 3) : piV (-u) = piV u := by
  by_cases h : u = 0
  · simp [h]
  · simp only [piV, h, neg_ne_zero.mpr h, ↓reduceDIte, ne_eq, not_false_eq_true]
    apply Subtype.ext; ext a b; simp [projMat, normSq3]

noncomputable def embPt.{u} (u : Space 3) (t : ℝ) : M.{u} := ULift.up (piV u, sInv true t)
lemma embPt_neg.{u} (u : Space 3) (t : ℝ) : embPt.{u} (-u) t = embPt.{u} u t := by simp [embPt, piV_neg]

lemma embPt_ne_of_orth.{u} {a b : Space 3} (ha : normSq3 a = 1) (hb : normSq3 b = 1)
    (hab : ∑ i : Fin 3, a i * b i = 0) : embPt.{u} a 0 ≠ embPt.{u} b 0 := by
  intro heq
  have ha0 : a ≠ 0 := fun h => by simp [normSq3, h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [normSq3, h] at hb
  have hmat : projMat a = projMat b := by
    simpa [embPt, piV, ha0, hb0] using congr_arg (fun m : M.{u} => m.down.1.1) heq
  have hsum : ∑ k : Fin 3, (∑ j : Fin 3, projMat a k j * a j) * a k =
      ∑ k : Fin 3, (∑ j : Fin 3, projMat b k j * a j) * a k := by
    simp_rw [hmat]
  have hlhs : ∑ k : Fin 3, (∑ j : Fin 3, projMat a k j * a j) * a k = 1 := by
    have hin : ∀ k : Fin 3, ∑ j : Fin 3, projMat a k j * a j = a k := fun k => by
      simp only [projMat, ha, div_one]
      calc ∑ j : Fin 3, a k * a j * a j = a k * normSq3 a := by
            simp only [normSq3, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = a k := by rw [ha, mul_one]
    simp_rw [hin]
    calc ∑ k : Fin 3, a k * a k = normSq3 a := Finset.sum_congr rfl fun k _ => (sq _).symm
      _ = 1 := ha
  have hrhs : ∑ k : Fin 3, (∑ j : Fin 3, projMat b k j * a j) * a k = 0 := by
    have hin : ∀ k : Fin 3, ∑ j : Fin 3, projMat b k j * a j = 0 := fun k => by
      simp only [projMat, hb, div_one]
      calc ∑ j : Fin 3, b k * b j * a j = b k * ∑ j : Fin 3, a j * b j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hab, mul_zero]
    simp [hin]
  linarith

noncomputable def psiMap (i : Fin 3) (p : Space 3 × ℝ) : Space 3 :=
  WithLp.toLp 2 ![p.1 (i + 1) / p.1 i, p.1 (i + 2) / p.1 i, p.2]

lemma contDiffAt_psiMap (i : Fin 3) {p : Space 3 × ℝ} (hp : p.1 i ≠ 0) :
    ContDiffAt ℝ ∞ (psiMap i) p := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : Space 3 × ℝ => q.1 j) p := fun j =>
    ((EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Space 3) ℝ)).contDiff.contDiffAt
  have hpi : ContDiffAt ℝ ∞ (fun q : Space 3 × ℝ =>
      ![q.1 (i + 1) / q.1 i, q.1 (i + 2) / q.1 i, q.2]) p := by
    refine contDiffAt_pi.mpr fun j => ?_
    fin_cases j
    · exact (hc (i + 1)).div (hc i) hp
    · exact (hc (i + 2)).div (hc i) hp
    · exact (ContinuousLinearMap.snd ℝ (Space 3) ℝ).contDiff.contDiffAt
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp p hpi

lemma chart_symm_psiMap.{u} (i : Fin 3) {p : Space 3 × ℝ} (hp : p.1 i ≠ 0) :
    (chart.{u} (i, true)).symm (psiMap i p) = embPt.{u} p.1 p.2 := by
  have hp0 : p.1 ≠ 0 := fun h => hp (by simp [h])
  apply ULift.ext; refine Prod.ext ?_ rfl
  apply Subtype.ext
  change projMat (vecOf i (p.1 (i + 1) / p.1 i, p.1 (i + 2) / p.1 i)) = (piV p.1).1
  unfold piV; rw [dif_pos hp0]
  have hvec : vecOf i (p.1 (i + 1) / p.1 i, p.1 (i + 2) / p.1 i) = fun k => (p.1 i)⁻¹ * p.1 k := by
    funext k
    have hc : k = i ∨ k = i + 1 ∨ k = i + 2 := by fin_cases i <;> fin_cases k <;> decide
    rcases hc with rfl | rfl | rfl
    · simp [vecOf_self, inv_mul_cancel₀ hp]
    · simp [vecOf_add_one, div_eq_inv_mul]
    · simp [vecOf_add_two, div_eq_inv_mul]
  rw [hvec, projMat_smul (inv_ne_zero hp)]

lemma fderiv_psiMap_apply (i : Fin 3) {a : Space 3} (ha : a i ≠ 0) (w : Space 3) (r : ℝ) :
    let v := fderiv ℝ (psiMap i) (a, 0) (w, r)
    v 0 = (w (i + 1) * a i - a (i + 1) * w i) / (a i) ^ 2 ∧
    v 1 = (w (i + 2) * a i - a (i + 2) * w i) / (a i) ^ 2 ∧
    v 2 = r := by
  have hL : ∀ j : Fin 3, HasFDerivAt (fun q : Space 3 × ℝ => q.1 j)
      ((EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Space 3) ℝ)) (a, 0) :=
    fun j => ((EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (Space 3) ℝ)).hasFDerivAt
  have hinv := (hasDerivAt_inv ha).comp_hasFDerivAt (a, 0) (hL i)
  have hdiv : ∀ j : Fin 3,
      (fderiv ℝ (fun q : Space 3 × ℝ => q.1 j / q.1 i) (a, 0) (w, r)) =
        (w j * a i - a j * w i) / (a i) ^ 2 := fun j => by
    have hm := (hL j).mul hinv
    have hfd : HasFDerivAt (fun q : Space 3 × ℝ => q.1 j / q.1 i)
        ((a i)⁻¹ • ((EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Space 3) ℝ)) +
         a j • (-(a i ^ 2)⁻¹ • ((EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).comp
           (ContinuousLinearMap.fst ℝ (Space 3) ℝ)))) (a, 0) := by
      have heq : (fun q : Space 3 × ℝ => q.1 j / q.1 i) =
          (fun q : Space 3 × ℝ => q.1 j) * ((fun y : ℝ => y⁻¹) ∘ fun q : Space 3 × ℝ => q.1 i) :=
        funext fun q => div_eq_mul_inv _ _
      rw [heq, add_comm]
      exact hm
    rw [hfd.fderiv]
    rw [add_apply, smul_apply, smul_apply, smul_apply]
    change (a i)⁻¹ * w j + a j * (-(a i ^ 2)⁻¹ * w i) = (w j * a i - a j * w i) / (a i) ^ 2
    field_simp [ha]; ring
  have hdiff := (contDiffAt_psiMap i (p := (a, 0)) ha).differentiableAt (by simp)
  have hcoord : ∀ j : Fin 3,
      (fderiv ℝ (psiMap i) (a, 0) (w, r)) j =
        fderiv ℝ (fun q : Space 3 × ℝ => psiMap i q j) (a, 0) (w, r) := fun j => by
    have hcomp := ((EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).hasFDerivAt.comp (a, 0) hdiff.hasFDerivAt).fderiv
    have hval := (congr_fun (congr_arg DFunLike.coe hcomp) (w, r)).symm
    exact hval
  refine ⟨by rw [hcoord 0]; exact hdiv (i + 1), by rw [hcoord 1]; exact hdiv (i + 2), ?_⟩
  rw [hcoord 2]
  have h2 := (ContinuousLinearMap.snd ℝ (Space 3) ℝ).hasFDerivAt (x := (a, 0))
  change fderiv ℝ (ContinuousLinearMap.snd ℝ (Space 3) ℝ) (a, 0) (w, r) = r
  rw [h2.fderiv]; rfl

lemma psiMap_tangent_indep (i : Fin 3) {a b c : Space 3}
    (hai : a i ≠ 0) (ha1 : normSq3 a = 1) (hb1 : normSq3 b = 1) (hc1 : normSq3 c = 1)
    (hab : ∑ k : Fin 3, a k * b k = 0) (hac : ∑ k : Fin 3, a k * c k = 0)
    (hbc : ∑ k : Fin 3, b k * c k = 0) {r1 r2 r3 : ℝ}
    (hzero : r1 • fderiv ℝ (psiMap i) (a, 0) (b, 0) +
             r2 • fderiv ℝ (psiMap i) (a, 0) (c, 0) +
             r3 • fderiv ℝ (psiMap i) (a, 0) (0, 1) = 0) :
    r1 = 0 ∧ r2 = 0 ∧ r3 = 0 := by
  set w : Space 3 := r1 • b + r2 • c
  have hlin : fderiv ℝ (psiMap i) (a, 0) (w, r3) = 0 := by
    have hs : (w, r3) = r1 • (b, (0 : ℝ)) + r2 • (c, (0 : ℝ)) + r3 • ((0 : Space 3), (1 : ℝ)) := by
      ext k <;> simp [w]
    rw [hs, map_add, map_add, map_smul, map_smul, map_smul, hzero]
  obtain ⟨h0, h1, h2⟩ := fderiv_psiMap_apply i hai w r3
  have hr3 : r3 = 0 := by rw [hlin] at h2; simpa using h2.symm
  have hai2 : (a i) ^ 2 ≠ 0 := pow_ne_zero 2 hai
  have heq1 : w (i + 1) * a i = a (i + 1) * w i := by
    rw [hlin] at h0; linarith [(div_eq_zero_iff.mp h0.symm).resolve_right hai2]
  have heq2 : w (i + 2) * a i = a (i + 2) * w i := by
    rw [hlin] at h1; linarith [(div_eq_zero_iff.mp h1.symm).resolve_right hai2]
  have hprop : ∀ k : Fin 3, w k = (w i / a i) * a k := fun k => by
    have hc : k = i ∨ k = i + 1 ∨ k = i + 2 := by fin_cases i <;> fin_cases k <;> decide
    rcases hc with rfl | rfl | rfl
    · field_simp [hai]
    · field_simp [hai]; linarith
    · field_simp [hai]; linarith
  have hwa : ∑ k : Fin 3, w k * a k = 0 := by
    calc ∑ k : Fin 3, w k * a k = r1 * (∑ k, a k * b k) + r2 * (∑ k, a k * c k) := by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hab, hac]; ring
  have hscale : w i / a i = 0 := by
    have : ∑ k : Fin 3, w k * a k = (w i / a i) * normSq3 a := by
      simp only [normSq3, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hprop k]; ring
    rw [this, ha1, mul_one] at hwa; exact hwa
  have hw0 : ∀ k : Fin 3, w k = 0 := fun k => by rw [hprop k, hscale, zero_mul]
  have hr1 : r1 = 0 := by
    have hwb : ∑ k : Fin 3, w k * b k = 0 := by simp [hw0]
    have hc' : ∑ k : Fin 3, w k * b k = r1 * normSq3 b + r2 * (∑ k, b k * c k) := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, normSq3, Finset.mul_sum,
        ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hc', hb1, hbc] at hwb; linarith
  have hr2 : r2 = 0 := by
    have hwc : ∑ k : Fin 3, w k * c k = 0 := by simp [hw0]
    have hc' : ∑ k : Fin 3, w k * c k = r1 * (∑ k, b k * c k) + r2 * normSq3 c := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, normSq3, Finset.mul_sum,
        ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hc', hbc, hc1] at hwc; linarith
  exact ⟨hr1, hr2, hr3⟩

lemma exists_nonzero_coord {a : Space 3} (ha : a ≠ 0) : ∃ i : Fin 3, a i ≠ 0 := by
  by_contra h; push Not at h; exact ha (by ext i; exact h i)

lemma cast_ambientDim3 : ambientDim 3 = 9 := by norm_num [ambientDim]

/-! ### 4. 2項べき級数とPolar分解 -/

noncomputable def binomC (k : ℕ) : ℝ := (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k
lemma binomC_zero : binomC 0 = 1 := by simp [binomC]
lemma binomC_nonneg (k : ℕ) : 0 ≤ binomC k := by unfold binomC; positivity

lemma nat_choose_central_rec (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 2) (k + 1) * (k + 1) := by
    simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) k * (k + 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * k) k
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have hs := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
      rwa [show 2 * k + 1 - k = k + 1 by omega] at hs
    rwa [hsym] at h
  nlinarith

lemma binomC_rec (k : ℕ) :
    2 * ((k : ℝ) + 1) * binomC (k + 1) = (2 * (k : ℝ) + 1) * binomC k := by
  have hnat : ((k : ℝ) + 1) * (Nat.choose (2 * k + 2) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast nat_choose_central_rec k
  simp only [binomC, pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring]
  field_simp [show (4 : ℝ) ^ k ≠ 0 by positivity]; linarith

lemma binomC_cauchy (n : ℕ) : ∑ i ∈ Finset.range (n + 1), binomC i * binomC (n - i) = 1 := by
  have hsym : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m + 1), 2 * (i : ℝ) * (binomC i * binomC (m - i)) =
        (m : ℝ) * ∑ i ∈ Finset.range (m + 1), binomC i * binomC (m - i) := fun m => by
    set s := ∑ i ∈ Finset.range (m + 1), 2 * (i : ℝ) * (binomC i * binomC (m - i))
    have href : ∑ i ∈ Finset.range (m + 1), 2 * ((m - i : ℕ) : ℝ) * (binomC i * binomC (m - i)) = s := by
      have hcongr : ∑ i ∈ Finset.range (m + 1), 2 * ((m - i : ℕ) : ℝ) * (binomC i * binomC (m - i)) =
          ∑ i ∈ Finset.range (m + 1), 2 * ((m + 1 - 1 - i : ℕ) : ℝ) *
            (binomC (m + 1 - 1 - i) * binomC (m - (m + 1 - 1 - i))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, mul_comm (binomC i)]
      exact hcongr.trans (Finset.sum_range_reflect
        (fun j => 2 * (j : ℝ) * (binomC j * binomC (m - j))) (m + 1))
    have hadd : s + s = 2 * (m : ℝ) * ∑ i ∈ Finset.range (m + 1), binomC i * binomC (m - i) := by
      calc s + s = ∑ i ∈ Finset.range (m + 1), 2 * (i : ℝ) * (binomC i * binomC (m - i)) +
              ∑ i ∈ Finset.range (m + 1), 2 * ((m - i : ℕ) : ℝ) * (binomC i * binomC (m - i)) := by rw [href]
        _ = ∑ i ∈ Finset.range (m + 1), 2 * (m : ℝ) * (binomC i * binomC (m - i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring
        _ = 2 * (m : ℝ) * ∑ i ∈ Finset.range (m + 1), binomC i * binomC (m - i) := by
            rw [← Finset.mul_sum]
    linarith
  induction n with
  | zero => simp [binomC_zero]
  | succ n ih =>
    have hstep :
        ∑ i ∈ Finset.range (n + 2), 2 * (i : ℝ) * (binomC i * binomC (n + 1 - i)) =
          ∑ k ∈ Finset.range (n + 1), 2 * (k : ℝ) * (binomC k * binomC (n - k)) +
          ∑ k ∈ Finset.range (n + 1), binomC k * binomC (n - k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_add_right]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrec := binomC_rec k
      push_cast
      calc 2 * ((k : ℝ) + 1) * (binomC (k + 1) * binomC (n - k))
          = (2 * ((k : ℝ) + 1) * binomC (k + 1)) * binomC (n - k) := by ring
        _ = ((2 * (k : ℝ) + 1) * binomC k) * binomC (n - k) := by rw [hrec]
        _ = 2 * (k : ℝ) * (binomC k * binomC (n - k)) + binomC k * binomC (n - k) := by ring
    have h1 := hsym (n + 1)
    have h2 := hsym n
    rw [hstep, h2, ih] at h1
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast at h1
    have heq_mul : ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 2), binomC i * binomC (n + 1 - i) =
        ((n : ℝ) + 1) * 1 := by linarith
    exact mul_left_cancel₀ hpos heq_mul

lemma binomC_le_one (k : ℕ) : binomC k ≤ 1 := by
  have hle : binomC k * binomC (k - k) ≤ ∑ i ∈ Finset.range (k + 1), binomC i * binomC (k - i) :=
    Finset.single_le_sum (fun i _ => mul_nonneg (binomC_nonneg i) (binomC_nonneg (k - i)))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rwa [Nat.sub_self, binomC_zero, mul_one, binomC_cauchy k] at hle

abbrev Mat7 := Matrix (Fin 7) (Fin 7) ℝ
abbrev Op7 := Space 7 →L[ℝ] Space 7

noncomputable def matToOp (A : Mat7) : Op7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (A.mulVec v.ofLp)
      map_add' := fun u v => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r v => by ext i; simp [Matrix.mulVec_smul] }

noncomputable def opToMat (T : Op7) : Mat7 := fun i j => T (EuclideanSpace.single j 1) i

lemma matToOp_apply (A : Mat7) (v : Space 7) (i : Fin 7) :
    matToOp A v i = ∑ j : Fin 7, A i j * v j := rfl
lemma matToOp_one : matToOp 1 = (1 : Op7) := by ext v i; simp [matToOp, Matrix.one_mulVec]
lemma matToOp_mul (A B : Mat7) : matToOp (A * B) = matToOp A * matToOp B := by
  ext v i; change ((A * B).mulVec v.ofLp) i = (A.mulVec (B.mulVec v.ofLp)) i; rw [Matrix.mulVec_mulVec]
lemma matToOp_add (A B : Mat7) : matToOp (A + B) = matToOp A + matToOp B := by
  ext v i; simp [matToOp_apply, add_mul, Finset.sum_add_distrib]
lemma matToOp_sub (A B : Mat7) : matToOp (A - B) = matToOp A - matToOp B := by
  ext v i; simp [matToOp_apply, sub_mul, Finset.sum_sub_distrib]
lemma matToOp_smul (r : ℝ) (A : Mat7) : matToOp (r • A) = r • matToOp A := by
  ext v i; simp [matToOp_apply, Finset.mul_sum, mul_assoc]
lemma opToMat_matToOp (A : Mat7) : opToMat (matToOp A) = A := by
  ext i j; simp [opToMat, matToOp_apply]

lemma matToOp_opToMat (T : Op7) : matToOp (opToMat T) = T := by
  ext v i
  have hv : v = ∑ j : Fin 7, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, matToOp_apply, opToMat]
  change ∑ j : Fin 7, T (EuclideanSpace.single j 1) i * v j =
    (∑ j : Fin 7, v j • T (EuclideanSpace.single j 1)) i
  simp [mul_comm]

lemma opToMat_mul (S T : Op7) : opToMat (S * T) = opToMat S * opToMat T := by
  conv_lhs => rw [← matToOp_opToMat S, ← matToOp_opToMat T]
  rw [← matToOp_mul, opToMat_matToOp]
lemma opToMat_one : opToMat 1 = (1 : Mat7) := by rw [← matToOp_one, opToMat_matToOp]

lemma inner_space7 (u v : Space 7) : inner ℝ u v = ∑ i : Fin 7, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

lemma matToOp_symm_inner {A : Mat7} (hA : A.transpose = A) (u v : Space 7) :
    inner ℝ u (matToOp A v) = inner ℝ (matToOp A u) v := by
  simp only [inner_space7, matToOp_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : A i j = A j i := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA j) i
  rw [hij]; ring

lemma opNorm_le_of_symm_quad {T : Op7} {r : ℝ} (hr : 0 ≤ r)
    (hsym : ∀ u v : Space 7, inner ℝ u (T v) = inner ℝ (T u) v)
    (hquad : ∀ v : Space 7, |inner ℝ v (T v)| ≤ r * ‖v‖ ^ 2) : ‖T‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound T hr fun v => ?_
  by_cases hTv : T v = 0
  · rw [hTv, norm_zero]; positivity
  · have hpos : 0 < ‖T v‖ := norm_pos_iff.mpr hTv
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv => hTv (by rw [hv, map_zero])
    let u : Space 7 := (‖v‖ / ‖T v‖) • T v
    have hu_norm : ‖u‖ = ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [ne_of_gt hpos]
    have hpol : inner ℝ (u + v) (T (u + v)) - inner ℝ (u - v) (T (u - v)) = 4 * inner ℝ u (T v) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      linarith [show inner ℝ v (T u) = inner ℝ u (T v) by rw [real_inner_comm (T u) v, ← hsym u v]]
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [parallelogram_law_with_norm ℝ u v]
    have hbound : 4 * inner ℝ u (T v) ≤ 4 * r * ‖v‖ ^ 2 := by
      have h1 := (le_abs_self _).trans (hquad (u + v))
      have h2 := (neg_le_abs _).trans (hquad (u - v))
      have : 4 * inner ℝ u (T v) ≤ r * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by linarith
      rw [hpar, hu_norm] at this; linarith
    have hinner : inner ℝ u (T v) = ‖v‖ * ‖T v‖ := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [ne_of_gt hpos]
    rw [hinner] at hbound; nlinarith

noncomputable def invSqrtSeries (T : Op7) : Op7 := ∑' k : ℕ, binomC k • T ^ k

lemma summable_norm_invSqrtSeries {T : Op7} (hT : ‖T‖ < 1) :
    Summable (fun k : ℕ => ‖binomC k • T ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg T) hT)
  rw [norm_smul, Real.norm_of_nonneg (binomC_nonneg k)]
  calc binomC k * ‖T ^ k‖ ≤ 1 * ‖T ^ k‖ := mul_le_mul_of_nonneg_right (binomC_le_one k) (norm_nonneg _)
    _ = ‖T ^ k‖ := one_mul _
    _ ≤ ‖T‖ ^ k := norm_pow_le T k

private lemma op7_mul_smul (A B : Op7) (r : ℝ) : A * (r • B) = r • (A * B) := by ext v i; simp
private lemma op7_smul_mul (A B : Op7) (r : ℝ) : (r • A) * B = r • (A * B) := by ext v i; simp

lemma invSqrtSeries_sq_mul {T : Op7} (hT : ‖T‖ < 1) :
    invSqrtSeries T * invSqrtSeries T * (1 - T) = 1 := by
  have hs := summable_norm_invSqrtSeries hT
  have hcauchy : invSqrtSeries T * invSqrtSeries T = ∑' n : ℕ, T ^ n := by
    unfold invSqrtSeries
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs hs]
    congr 1; funext n
    have hterm : ∑ i ∈ Finset.range (n + 1), (binomC i • T ^ i) * (binomC (n - i) • T ^ (n - i)) =
        (∑ i ∈ Finset.range (n + 1), binomC i * binomC (n - i)) • T ^ n := by
      have h1 : ∀ i ∈ Finset.range (n + 1),
          (binomC i • T ^ i) * (binomC (n - i) • T ^ (n - i)) =
            (binomC i * binomC (n - i)) • T ^ n := fun i hi => by
        rw [op7_smul_mul, op7_mul_smul, smul_smul, ← pow_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [Finset.sum_congr rfl h1]
      exact Finset.sum_smul.symm
    rw [hterm, binomC_cauchy n, one_smul]
  rw [hcauchy]
  have hgeom : Summable (fun n : ℕ => T ^ n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg T) hT) (norm_pow_le T)
  have htend := hgeom.hasSum.tendsto_sum_nat.mul_const (1 - T)
  have htend1 : Filter.Tendsto (fun N : ℕ => (1 : Op7) - T ^ N) Filter.atTop (nhds 1) := by
    have hp : Filter.Tendsto (fun N : ℕ => T ^ N) Filter.atTop (nhds (0 : Op7)) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ => norm_nonneg _) (norm_pow_le T)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT)
    simpa using tendsto_const_nhds.sub hp
  have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, T ^ n) * (1 - T) = 1 - T ^ N := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel
  simp_rw [hpart] at htend; exact tendsto_nhds_unique htend htend1

lemma invSqrtSeries_comm_sub {T : Op7} (hT : ‖T‖ < 1) :
    invSqrtSeries T * (1 - T) = (1 - T) * invSqrtSeries T := by
  have hs := (summable_norm_invSqrtSeries hT).of_norm
  unfold invSqrtSeries; rw [← hs.tsum_mul_right, ← hs.tsum_mul_left]
  congr 1; funext k
  have hc : T ^ k * T = T * T ^ k := by rw [← pow_succ, ← pow_succ']
  rw [op7_smul_mul, op7_mul_smul]; congr 1
  rw [mul_sub, sub_mul, mul_one, one_mul, hc]

lemma invSqrtSeries_symm {T : Op7} (hT : ‖T‖ < 1)
    (hsym : ∀ u v : Space 7, inner ℝ u (T v) = inner ℝ (T u) v) (u v : Space 7) :
    inner ℝ u (invSqrtSeries T v) = inner ℝ (invSqrtSeries T u) v := by
  have hp : ∀ (k : ℕ) (x y : Space 7), inner ℝ x ((T ^ k) y) = inner ℝ ((T ^ k) x) y := fun k => by
    induction k with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      rw [pow_succ]
      change inner ℝ x ((T ^ k) (T y)) = inner ℝ ((T ^ k * T) x) y
      rw [ih, hsym]
      have hc : T ^ k * T = T * T ^ k := by rw [← pow_succ, ← pow_succ']
      change inner ℝ ((T * T ^ k) x) y = inner ℝ ((T ^ k * T) x) y; rw [hc]
  have hs := (summable_norm_invSqrtSeries hT).of_norm
  let evL : Op7 →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Space 7) v)
  let evR : Op7 →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Space 7) u)
  have h1 : inner ℝ u (invSqrtSeries T v) = ∑' k : ℕ, evL (binomC k • T ^ k) := evL.map_tsum hs
  have h2 : inner ℝ (invSqrtSeries T u) v = ∑' k : ℕ, evR (binomC k • T ^ k) := by
    rw [real_inner_comm]; exact evR.map_tsum hs
  rw [h1, h2]; congr 1; funext k
  change inner ℝ u ((binomC k • T ^ k) v) = inner ℝ v ((binomC k • T ^ k) u)
  conv_rhs => rw [real_inner_comm]
  simp only [smul_apply, real_inner_smul_right, real_inner_smul_left, hp k u v]

lemma invSqrtSeries_conj {T Q Qt : Op7} (hT : ‖T‖ < 1) (hQQt : Q * Qt = 1) (hQtQ : Qt * Q = 1) :
    invSqrtSeries (Qt * T * Q) = Qt * invSqrtSeries T * Q := by
  have hp : ∀ k : ℕ, (Qt * T * Q) ^ k = Qt * T ^ k * Q := fun k => by
    induction k with
    | zero => simp [hQtQ]
    | succ k ih =>
      rw [pow_succ, ih]
      calc Qt * T ^ k * Q * (Qt * T * Q) = Qt * T ^ k * (Q * Qt) * T * Q := by simp only [mul_assoc]
        _ = Qt * T ^ (k + 1) * Q := by rw [hQQt, mul_one, pow_succ]; simp only [mul_assoc]
  have hs := (summable_norm_invSqrtSeries hT).of_norm
  let conjL : Op7 →L[ℝ] Op7 := LinearMap.mkContinuous
    { toFun := fun S => Qt * S * Q
      map_add' := fun _ _ => by simp [mul_add, add_mul]
      map_smul' := fun r S => by dsimp only [RingHom.id_apply]; rw [op7_mul_smul, op7_smul_mul] }
    (‖Qt‖ * ‖Q‖) (fun S => by
      calc ‖Qt * S * Q‖ ≤ ‖Qt * S‖ * ‖Q‖ := norm_mul_le _ _
        _ ≤ ‖Qt‖ * ‖S‖ * ‖Q‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖Qt‖ * ‖Q‖ * ‖S‖ := by ring)
  have heq : Qt * invSqrtSeries T * Q = ∑' k : ℕ, conjL (binomC k • T ^ k) := conjL.map_tsum hs
  rw [heq]; unfold invSqrtSeries; congr 1; funext k; rw [hp k]
  change binomC k • (Qt * T ^ k * Q) = Qt * (binomC k • T ^ k) * Q
  rw [op7_mul_smul, op7_smul_mul]

noncomputable def Hmat (X : Mat7) : Mat7 := opToMat (invSqrtSeries (matToOp X))

lemma Hmat_symm {X : Mat7} (hXt : X.transpose = X) (hXn : ‖matToOp X‖ < 1) :
    (Hmat X).transpose = Hmat X := by
  ext i j; simp only [Matrix.transpose_apply, Hmat, opToMat]
  have h1 := invSqrtSeries_symm hXn (matToOp_symm_inner hXt)
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hL : inner ℝ (EuclideanSpace.single j 1) (invSqrtSeries (matToOp X) (EuclideanSpace.single i 1)) =
      invSqrtSeries (matToOp X) (EuclideanSpace.single i 1) j := by simp [inner_space7]
  have hR : inner ℝ (invSqrtSeries (matToOp X) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1) =
      invSqrtSeries (matToOp X) (EuclideanSpace.single j 1) i := by simp [inner_space7]
  rwa [hL, hR] at h1

lemma Hmat_polar_id {X : Mat7} (hXn : ‖matToOp X‖ < 1) :
    Hmat X * (1 - X) * Hmat X = 1 := by
  rw [Hmat, ← opToMat_matToOp (1 - X), ← opToMat_mul, ← opToMat_mul, matToOp_sub, matToOp_one,
    mul_assoc, ← invSqrtSeries_comm_sub hXn, ← mul_assoc, invSqrtSeries_sq_mul hXn, opToMat_one]

lemma Hmat_conj {X M7 : Mat7} (hXn : ‖matToOp X‖ < 1)
    (h1 : M7 * M7.transpose = 1) (h2 : M7.transpose * M7 = 1) :
    Hmat (M7.transpose * X * M7) = M7.transpose * Hmat X * M7 := by
  rw [Hmat, matToOp_mul, matToOp_mul,
    invSqrtSeries_conj hXn (by rw [← matToOp_mul, h1, matToOp_one])
      (by rw [← matToOp_mul, h2, matToOp_one])]
  calc opToMat (matToOp M7.transpose * invSqrtSeries (matToOp X) * matToOp M7)
      = opToMat (matToOp M7.transpose) * opToMat (invSqrtSeries (matToOp X)) * opToMat (matToOp M7) := by
          rw [opToMat_mul, opToMat_mul]
    _ = M7.transpose * Hmat X * M7 := by simp only [opToMat_matToOp, Hmat]

lemma matToOp_continuous : Continuous (matToOp : Mat7 → Op7) := by
  let L : Mat7 →ₗ[ℝ] Op7 := { toFun := matToOp, map_add' := matToOp_add, map_smul' := matToOp_smul }
  have : FiniteDimensional ℝ Mat7 := inferInstanceAs (FiniteDimensional ℝ (Fin 7 → Fin 7 → ℝ))
  exact L.continuous_of_finiteDimensional

lemma opToMat_continuous : Continuous (opToMat : Op7 → Mat7) :=
  continuous_pi fun i => continuous_pi fun j =>
    ((EuclideanSpace.proj i : Space 7 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (Space 7) (EuclideanSpace.single j 1))).continuous

lemma continuous_mat_mul {m n p : ℕ} {α : Type*} [TopologicalSpace α]
    {A : α → Matrix (Fin m) (Fin n) ℝ} {B : α → Matrix (Fin n) (Fin p) ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x => A x * B x) :=
  continuous_pi fun i => continuous_pi fun j => by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum Finset.univ fun k _ =>
      ((continuous_apply k).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hB))

lemma continuous_mat_transpose {m n : ℕ} {α : Type*} [TopologicalSpace α]
    {A : α → Matrix (Fin m) (Fin n) ℝ} (hA : Continuous A) : Continuous (fun x => (A x).transpose) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp ((continuous_apply j).comp hA)

lemma MA_orth1 : MA.transpose * MA = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MA, Matrix.mul_apply, Fin.sum_univ_succ]
lemma MA_orth2 : MA * MA.transpose = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MA, Matrix.mul_apply, Fin.sum_univ_succ]
lemma MB_orth1 : MB.transpose * MB = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MB, Matrix.mul_apply, Fin.sum_univ_succ]
lemma MB_orth2 : MB * MB.transpose = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MB, Matrix.mul_apply, Fin.sum_univ_succ]

lemma polar_from_inj (F : S3 → Matrix (Fin 9) (Fin 7) ℝ)
    (hF_cont : Continuous F)
    (hF_A : ∀ q : S3, F (actA q) = F q * MA)
    (hF_B : ∀ q : S3, F (actB q) = F q * MB)
    (hF_inj : ∀ (q : S3) (v : Fin 7 → ℝ), (F q).mulVec v = 0 → v = 0) :
    ∃ U : S3 → Matrix (Fin 9) (Fin 7) ℝ,
      Continuous U ∧
      (∀ q : S3, (U q).transpose * (U q) = 1) ∧
      (∀ q : S3, U (actA q) = U q * MA) ∧
      (∀ q : S3, U (actB q) = U q * MB) := by
  let S : S3 → Mat7 := fun q => (F q).transpose * F q
  let τ : S3 → ℝ := fun q => (S q).trace
  let X : S3 → Mat7 := fun q => 1 - (τ q)⁻¹ • S q
  have hS_quad : ∀ (q : S3) (v : Space 7),
      inner ℝ v (matToOp (S q) v) = ∑ i : Fin 9, ((F q).mulVec v.ofLp i) ^ 2 := fun q v => by
    simp only [inner_space7, matToOp_apply, S, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    have hL : ∑ a : Fin 7, v a * ∑ b : Fin 7, (∑ i : Fin 9, F q i a * F q i b) * v b =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ i : Fin 9, (F q i a * v a) * (F q i b * v b) :=
      Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i : Fin 9, (∑ a : Fin 7, F q i a * v a) ^ 2 =
        ∑ i : Fin 9, ∑ a : Fin 7, ∑ b : Fin 7, (F q i a * v a) * (F q i b * v b) :=
      Finset.sum_congr rfl fun i _ => by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [hL, hR]
    calc ∑ a : Fin 7, ∑ b : Fin 7, ∑ i : Fin 9, (F q i a * v a) * (F q i b * v b)
        = ∑ a : Fin 7, ∑ i : Fin 9, ∑ b : Fin 7, (F q i a * v a) * (F q i b * v b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 9, ∑ a : Fin 7, ∑ b : Fin 7, (F q i a * v a) * (F q i b * v b) :=
            Finset.sum_comm
  have hτ_eq : ∀ q : S3, τ q = ∑ i : Fin 9, ∑ j : Fin 7, (F q i j) ^ 2 := fun q => by
    simp only [τ, S, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hS_pos_of_ne : ∀ (q : S3) (v : Space 7), v ≠ 0 → 0 < inner ℝ v (matToOp (S q) v) := by
    intro q v hv; rw [hS_quad]
    have hmul_ne : (F q).mulVec v.ofLp ≠ 0 := fun h => hv (by ext j; exact congr_fun (hF_inj q _ h) j)
    by_contra h; push Not at h; apply hmul_ne; funext i
    have hle := Finset.single_le_sum (fun k _ => sq_nonneg ((F q).mulVec v.ofLp k)) (Finset.mem_univ i)
    change (F q).mulVec v.ofLp i = 0; nlinarith [sq_nonneg ((F q).mulVec v.ofLp i)]
  have hτ_pos : ∀ q : S3, 0 < τ q := fun q => by
    have hne : (EuclideanSpace.single (0 : Fin 7) (1 : ℝ)) ≠ 0 := fun h => by
      have := congr_arg (fun w : Space 7 => w 0) h; simp at this
    have hp := hS_pos_of_ne q _ hne
    rw [hS_quad] at hp
    have hle : ∑ i : Fin 9, ((F q).mulVec (EuclideanSpace.single (0 : Fin 7) (1 : ℝ)).ofLp i) ^ 2 ≤ τ q := by
      rw [hτ_eq]; refine Finset.sum_le_sum fun i _ => ?_
      have : (F q).mulVec (EuclideanSpace.single (0 : Fin 7) (1 : ℝ)).ofLp i = F q i 0 := by
        simp [Matrix.mulVec, dotProduct]
      rw [this]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 7))
    linarith
  have hS_le_τ : ∀ (q : S3) (v : Space 7), inner ℝ v (matToOp (S q) v) ≤ τ q * ‖v‖ ^ 2 := by
    intro q v; rw [hS_quad, hτ_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hc : (∑ j : Fin 7, F q i j * v.ofLp j) ^ 2 ≤
        (∑ j : Fin 7, (F q i j) ^ 2) * ∑ j : Fin 7, (v.ofLp j) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (F q i) v.ofLp
    simpa [Matrix.mulVec, dotProduct] using hc
  let quadS : S3 × Space 7 → ℝ := fun p => ∑ i : Fin 9, ((F p.1).mulVec p.2.ofLp i) ^ 2
  let φ : S3 × Metric.sphere (0 : Space 7) 1 → ℝ := fun p => (τ p.1)⁻¹ * quadS (p.1, p.2.1)
  have hS_cont : Continuous S := continuous_mat_mul (continuous_mat_transpose hF_cont) hF_cont
  have hτ_cont : Continuous τ :=
    continuous_finsetSum Finset.univ fun j _ => hS_cont.matrix_elem j j
  have hquad_cont : Continuous quadS :=
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_finsetSum Finset.univ fun j _ =>
        ((hF_cont.comp continuous_fst).matrix_elem i j).mul
        ((EuclideanSpace.proj j : Space 7 →L[ℝ] ℝ).continuous.comp continuous_snd)).pow 2
  have hφ_cont : Continuous φ :=
    ((hτ_cont.comp continuous_fst).inv₀ fun p => ne_of_gt (hτ_pos p.1)).mul
      (hquad_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hne_dom : (Set.univ : Set (S3 × Metric.sphere (0 : Space 7) 1)).Nonempty :=
    ⟨(⟨mkVec4 1 0 0 0, by
        rw [Metric.mem_sphere, dist_zero_right]
        nlinarith [norm_sq_mkVec4 1 0 0 0, norm_nonneg (mkVec4 1 0 0 0)]⟩,
      ⟨EuclideanSpace.single 0 1, by
        rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]; norm_num⟩),
     Set.mem_univ _⟩
  obtain ⟨p0, _, hp0_min⟩ := isCompact_univ.exists_isMinOn hne_dom hφ_cont.continuousOn
  set δ : ℝ := φ p0
  have hδ_pos : 0 < δ := by
    refine mul_pos (inv_pos.mpr (hτ_pos p0.1)) ?_
    rw [show quadS (p0.1, p0.2.1) = inner ℝ p0.2.1 (matToOp (S p0.1) p0.2.1) from (hS_quad p0.1 p0.2.1).symm]
    refine hS_pos_of_ne p0.1 p0.2.1 fun h => ?_
    have hn : ‖p0.2.1‖ = 1 := by simp
    simp [h] at hn
  have hδ_le_one : δ ≤ 1 := by
    have hn : ‖p0.2.1‖ = 1 := by simp
    have h1 := hS_le_τ p0.1 p0.2.1; rw [hn, one_pow, mul_one, hS_quad] at h1
    have ht := hτ_pos p0.1
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt ht))).trans_eq (inv_mul_cancel₀ (ne_of_gt ht))
  have hX_norm : ∀ q : S3, ‖matToOp (X q)‖ ≤ 1 - δ := fun q => by
    have hXt : (X q).transpose = X q := by simp [X, S, Matrix.transpose_sub, Matrix.transpose_mul]
    refine opNorm_le_of_symm_quad (by linarith) (matToOp_symm_inner hXt) fun v => ?_
    have hqv : inner ℝ v (matToOp (X q) v) = ‖v‖ ^ 2 - (τ q)⁻¹ * quadS (q, v) := by
      simp only [X, matToOp_sub, matToOp_one, matToOp_smul, sub_apply, one_apply_eq_self,
        smul_apply, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right, hS_quad]
      rfl
    rw [hqv, abs_of_nonneg]
    · by_cases hv : v = 0
      · simp [hv, quadS]
      · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let vs : Metric.sphere (0 : Space 7) 1 :=
          ⟨(‖v‖)⁻¹ • v, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (ne_of_gt hvp)]⟩
        have hmin : φ p0 ≤ φ (q, vs) := hp0_min (Set.mem_univ (q, vs))
        have hsc : quadS (q, vs.1) = (‖v‖ ^ 2)⁻¹ * quadS (q, v) := by
          have hvs : vs.1 = (‖v‖)⁻¹ • v := rfl
          rw [hvs]
          simp only [quadS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmv : (F q).mulVec ((‖v‖)⁻¹ • v).ofLp i = (‖v‖)⁻¹ * (F q).mulVec v.ofLp i :=
            congr_fun (Matrix.mulVec_smul (F q) (‖v‖)⁻¹ v.ofLp) i
          rw [hmv, mul_pow, inv_pow]
        have hmin' : δ ≤ (τ q)⁻¹ * ((‖v‖ ^ 2)⁻¹ * quadS (q, v)) := by
          rw [← hsc]
          exact hmin
        have hm := mul_le_mul_of_nonneg_right hmin' (sq_nonneg ‖v‖)
        have hsimp : (τ q)⁻¹ * ((‖v‖ ^ 2)⁻¹ * quadS (q, v)) * ‖v‖ ^ 2 =
            (τ q)⁻¹ * quadS (q, v) := by field_simp [pow_ne_zero 2 (ne_of_gt hvp)]
        rw [hsimp] at hm
        linarith
    · have ht := hτ_pos q
      have h1 : quadS (q, v) ≤ τ q * ‖v‖ ^ 2 := by
        change ∑ i : Fin 9, ((F q).mulVec v.ofLp i) ^ 2 ≤ τ q * ‖v‖ ^ 2
        rw [← hS_quad q v]; exact hS_le_τ q v
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt ht))
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht), one_mul] at h2; linarith
  have hX_lt : ∀ q : S3, ‖matToOp (X q)‖ < 1 := fun q => by linarith [hX_norm q]
  let U : S3 → Matrix (Fin 9) (Fin 7) ℝ := fun q => (Real.sqrt (τ q))⁻¹ • (F q * Hmat (X q))
  have hX_cont : Continuous X :=
    continuous_const.sub ((hτ_cont.inv₀ fun q => ne_of_gt (hτ_pos q)).smul hS_cont)
  have hH_cont : Continuous (fun q : S3 => Hmat (X q)) :=
    opToMat_continuous.comp <| continuous_tsum
      (fun k => (continuous_const (y := binomC k)).smul ((matToOp_continuous.comp hX_cont).pow k))
      (summable_geometric_of_lt_one (by linarith : 0 ≤ 1 - δ) (by linarith : 1 - δ < 1))
      (fun k q => by
        rw [norm_smul, Real.norm_of_nonneg (binomC_nonneg k)]
        calc binomC k * ‖(matToOp (X q)) ^ k‖ ≤ 1 * ‖(matToOp (X q)) ^ k‖ :=
              mul_le_mul_of_nonneg_right (binomC_le_one k) (norm_nonneg _)
          _ = ‖(matToOp (X q)) ^ k‖ := one_mul _
          _ ≤ ‖matToOp (X q)‖ ^ k := norm_pow_le _ k
          _ ≤ (1 - δ) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hX_norm q) k)
  have hU_cont : Continuous U :=
    ((Real.continuous_sqrt.comp hτ_cont).inv₀
      fun q => ne_of_gt (Real.sqrt_pos.mpr (hτ_pos q))).smul (continuous_mat_mul hF_cont hH_cont)
  have hU_orth : ∀ q : S3, (U q).transpose * U q = 1 := fun q => by
    have hXt : (X q).transpose = X q := by simp [X, S, Matrix.transpose_sub, Matrix.transpose_mul]
    have hsq : (Real.sqrt (τ q))⁻¹ * (Real.sqrt (τ q))⁻¹ = (τ q)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hτ_pos q))]
    calc (U q).transpose * U q
        = ((Real.sqrt (τ q))⁻¹ * (Real.sqrt (τ q))⁻¹) • ((Hmat (X q)).transpose * (S q * Hmat (X q))) := by
          simp only [U, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, S, Matrix.mul_assoc]
      _ = Hmat (X q) * (((τ q)⁻¹ • S q) * Hmat (X q)) := by
          rw [hsq, Hmat_symm hXt (hX_lt q), Matrix.smul_mul, Matrix.mul_smul]
      _ = Hmat (X q) * (1 - X q) * Hmat (X q) := by simp [X, Matrix.mul_assoc]
      _ = 1 := Hmat_polar_id (hX_lt q)
  have hU_equiv : ∀ (M7 : Mat7) (_ : M7.transpose * M7 = 1) (_ : M7 * M7.transpose = 1)
      (q q' : S3), F q' = F q * M7 → U q' = U q * M7 := fun M7 h1 h2 q q' hFq => by
    have hSq : S q' = M7.transpose * S q * M7 := by simp only [S, hFq, Matrix.transpose_mul, Matrix.mul_assoc]
    have hτq : τ q' = τ q := by
      simp only [τ, hSq]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have hXq : X q' = M7.transpose * X q * M7 := by
      simp only [X, hτq, hSq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1,
        Matrix.mul_smul, Matrix.smul_mul]
    simp only [U, hFq, hτq, hXq, Hmat_conj (hX_lt q) h2 h1]
    rw [Matrix.smul_mul]; congr 1
    calc F q * M7 * (M7.transpose * Hmat (X q) * M7)
        = F q * (M7 * M7.transpose) * Hmat (X q) * M7 := by simp only [Matrix.mul_assoc]
      _ = F q * Hmat (X q) * M7 := by rw [h2, Matrix.mul_one]
  exact ⟨U, hU_cont, hU_orth,
    fun q => hU_equiv MA MA_orth1 MA_orth2 q (actA q) (hF_A q),
    fun q => hU_equiv MB MB_orth1 MB_orth2 q (actB q) (hF_B q)⟩

/-! ### 5. 主定理`sec1_frame_from_main`の証明 -/

theorem sec1_frame_from_main.{u} (hmain : MainStmt.{u}) :
    ∃ U : S3 → Matrix (Fin 9) (Fin 7) ℝ,
      Continuous U ∧
      (∀ q : S3, (U q).transpose * (U q) = 1) ∧
      (∀ q : S3, U (actA q) = U q * MA) ∧
      (∀ q : S3, U (actB q) = U q * MB) := by
  obtain ⟨f, hf_smooth, _hf_emb, _hf_imm, hf_skew⟩ := hmain 3 (M.{u}) (by norm_num)
  let G0 : Space 3 × ℝ → Space (ambientDim 3) := fun p => f (embPt.{u} p.1 p.2)
  let g : Space 3 → Space (ambientDim 3) := fun u => G0 (u, 0)
  let Dg : Space 3 → Space 3 → Space (ambientDim 3) := fun u w => fderiv ℝ g u w
  let h : Space 3 → Space (ambientDim 3) := fun u => fderiv ℝ G0 (u, 0) (0, 1)
  have hG0_smooth : ∀ {u : Space 3} {t : ℝ}, u ≠ 0 → ContDiffAt ℝ ∞ G0 (u, t) := by
    intro u t hu
    obtain ⟨i, hi⟩ := exists_nonzero_coord hu
    let e := chart.{u} (i, true)
    have hcard : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Space 3) ∞ (M.{u}) :=
      StructureGroupoid.subset_maximalAtlas _ ⟨(i, true), rfl⟩
    have hφ_m : ContMDiffAt 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) ∞ (f ∘ e.symm) (psiMap i (u, t)) := by
      have hc := contMDiffAt_symm_of_mem_maximalAtlas hcard (Set.mem_univ (psiMap i (u, t)))
      have hf' : ContMDiffAt 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) ∞ f (e.symm (psiMap i (u, t))) :=
        hf_smooth.contMDiffAt
      exact hf'.comp (psiMap i (u, t)) hc
    have hcomp := (contMDiffAt_iff_contDiffAt.mp hφ_m).comp (u, t) (contDiffAt_psiMap i (p := (u, t)) hi)
    have hev : G0 =ᶠ[nhds (u, t)] ((f ∘ e.symm) ∘ psiMap i) := by
      have ho : IsOpen {p : Space 3 × ℝ | p.1 i ≠ 0} :=
        isOpen_ne.preimage ((EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).continuous.comp continuous_fst)
      filter_upwards [ho.mem_nhds hi] with p hp
      change f (embPt.{u} p.1 p.2) = f (e.symm (psiMap i p))
      rw [chart_symm_psiMap i hp]
    exact hcomp.congr_of_eventuallyEq hev
  have hg_smooth : ∀ {u : Space 3}, u ≠ 0 → ContDiffAt ℝ ∞ g u := by
    intro u hu
    let ins : Space 3 →L[ℝ] (Space 3 × ℝ) := (ContinuousLinearMap.id ℝ (Space 3)).prod 0
    have hcomp : ContDiffAt ℝ ∞ (G0 ∘ ins) u :=
      (hG0_smooth (u := u) (t := 0) hu).comp u ins.contDiff.contDiffAt
    exact hcomp
  have hg_neg : ∀ u : Space 3, g (-u) = g u := fun u => by simp [g, G0, embPt_neg]
  have hDg_neg : ∀ {u : Space 3} (w : Space 3), u ≠ 0 → Dg (-u) w = -Dg u w := by
    intro u w hu
    have hdiff := (hg_smooth (neg_ne_zero.mpr hu)).differentiableAt (by simp)
    have hneg : HasFDerivAt (fun x : Space 3 => -x) (-ContinuousLinearMap.id ℝ (Space 3)) u :=
      (-ContinuousLinearMap.id ℝ (Space 3)).hasFDerivAt
    have hcomp := (hdiff.hasFDerivAt.comp u hneg).fderiv
    rw [show g ∘ (fun x : Space 3 => -x) = g from funext hg_neg] at hcomp
    have hval := congr_fun (congr_arg DFunLike.coe hcomp) w
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg] at hval
    change fderiv ℝ g (-u) w = -fderiv ℝ g u w
    rw [show fderiv ℝ g u w = -fderiv ℝ g (-u) w from hval, neg_neg]
  have hh_neg : ∀ {u : Space 3}, u ≠ 0 → h (-u) = h u := by
    intro u hu
    let swap : (Space 3 × ℝ) →L[ℝ] (Space 3 × ℝ) :=
      (-ContinuousLinearMap.fst ℝ (Space 3) ℝ).prod (ContinuousLinearMap.snd ℝ (Space 3) ℝ)
    have hdiff := (hG0_smooth (u := -u) (t := 0) (neg_ne_zero.mpr hu)).differentiableAt (by simp)
    have hcomp := (hdiff.hasFDerivAt.comp (u, 0) swap.hasFDerivAt).fderiv
    rw [show G0 ∘ swap = G0 from funext fun p => by
      change G0 (-p.1, p.2) = G0 (p.1, p.2); simp [G0, embPt_neg]] at hcomp
    simpa [h, swap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
      (congr_fun (congr_arg DFunLike.coe hcomp) (0, 1)).symm
  have hDg_neg_arg : ∀ u w : Space 3, Dg u (-w) = -Dg u w := fun u w => map_neg (fderiv ℝ g u) w
  have hDg_eq_G0 : ∀ {u : Space 3} (w : Space 3), u ≠ 0 → Dg u w = fderiv ℝ G0 (u, 0) (w, 0) := by
    intro u w hu
    have hdiff := (hG0_smooth (u := u) (t := 0) hu).differentiableAt (by simp)
    let ins : Space 3 →L[ℝ] (Space 3 × ℝ) := (ContinuousLinearMap.id ℝ (Space 3)).prod 0
    have hcomp := (hdiff.hasFDerivAt.comp u ins.hasFDerivAt).fderiv
    have hval : (fderiv ℝ (G0 ∘ ins) u) w = fderiv ℝ G0 (u, 0) (w, 0) := by
      simpa [ins, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
        congr_fun (congr_arg DFunLike.coe hcomp) w
    exact hval
  have hDg_indep : ∀ {a b c : Space 3} (ra1 ra2 ra3 : ℝ),
      normSq3 a = 1 → normSq3 b = 1 → normSq3 c = 1 →
      (∑ k : Fin 3, a k * b k = 0) → (∑ k : Fin 3, a k * c k = 0) →
      (∑ k : Fin 3, b k * c k = 0) →
      ∃ v : Space 3,
        ra1 • Dg a b + ra2 • Dg a c + ra3 • h a =
          mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (embPt.{u} a 0) v ∧
        (v = 0 → ra1 = 0 ∧ ra2 = 0 ∧ ra3 = 0) := by
    intro a b c ra1 ra2 ra3 ha1 hb1 hc1 hab hac hbc
    have ha0 : a ≠ 0 := fun h => by simp [normSq3, h] at ha1
    obtain ⟨i, hi⟩ := exists_nonzero_coord ha0
    let e := chart.{u} (i, true)
    let z := psiMap i (a, 0)
    have hcard : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Space 3) ∞ (M.{u}) :=
      StructureGroupoid.subset_maximalAtlas _ ⟨(i, true), rfl⟩
    have hsymm_eq : e.symm z = embPt.{u} a 0 := chart_symm_psiMap i (p := (a, 0)) hi
    have hsymm_md := (contMDiffAt_symm_of_mem_maximalAtlas hcard (Set.mem_univ z)).mdifferentiableAt (by simp)
    have hchart_md := (contMDiffAt_of_mem_maximalAtlas hcard (e.map_target (Set.mem_univ z))).mdifferentiableAt (by simp)
    have hf_md : MDifferentiableAt 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (e.symm z) :=
      hf_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hφ_d : DifferentiableAt ℝ (f ∘ e.symm) z :=
      mdifferentiableAt_iff_differentiableAt.mp (hf_md.comp z hsymm_md)
    have hψ_d := (contDiffAt_psiMap i (p := (a, 0)) hi).differentiableAt (by simp)
    have hev : G0 =ᶠ[nhds (a, 0)] ((f ∘ e.symm) ∘ psiMap i) := by
      have ho : IsOpen {p : Space 3 × ℝ | p.1 i ≠ 0} :=
        isOpen_ne.preimage ((EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).continuous.comp continuous_fst)
      filter_upwards [ho.mem_nhds hi] with p hp
      change f (embPt.{u} p.1 p.2) = f (e.symm (psiMap i p))
      rw [chart_symm_psiMap i hp]
    have hG0_fd : fderiv ℝ G0 (a, 0) = (fderiv ℝ (f ∘ e.symm) z).comp (fderiv ℝ (psiMap i) (a, 0)) := by
      rw [hev.fderiv_eq]; exact (hφ_d.hasFDerivAt.comp (a, 0) hψ_d.hasFDerivAt).fderiv
    let w0 : Space 3 := ra1 • fderiv ℝ (psiMap i) (a, 0) (b, 0) +
      ra2 • fderiv ℝ (psiMap i) (a, 0) (c, 0) +
      ra3 • fderiv ℝ (psiMap i) (a, 0) (0, 1)
    let v : Space 3 := mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space 3) e.symm z w0
    refine ⟨v, ?_, fun hv0 => ?_⟩
    · have hlhs : ra1 • Dg a b + ra2 • Dg a c + ra3 • h a = fderiv ℝ (f ∘ e.symm) z w0 := by
        rw [hDg_eq_G0 b ha0, hDg_eq_G0 c ha0]
        simp only [h, hG0_fd, ContinuousLinearMap.comp_apply, w0, map_add, map_smul]
      rw [hlhs, ← mfderiv_eq_fderiv, mfderiv_comp z hf_md hsymm_md]
      change mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (e.symm z) v = _
      rw [hsymm_eq]
    · have hw0 : w0 = 0 := by
        have hcomp := mfderiv_comp z hchart_md hsymm_md
        have hev_id : (e ∘ e.symm) =ᶠ[nhds z] id := by
          filter_upwards [e.open_target.mem_nhds (Set.mem_univ z)] with y hy
          exact e.right_inv hy
        rw [show mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space 3) (e ∘ e.symm) z = ContinuousLinearMap.id ℝ (Space 3) by
          rw [mfderiv_eq_fderiv, hev_id.fderiv_eq, fderiv_id]] at hcomp
        have hval := congr_fun (congr_arg DFunLike.coe hcomp) w0
        change w0 = mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space 3) e (e.symm z) v at hval
        rw [hval, hv0]
        exact (mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space 3) e (e.symm z)).map_zero
      exact psiMap_tangent_indep i hi ha1 hb1 hc1 hab hac hbc hw0
  let colVec (q : S3) (j : Fin 7) : Space (ambientDim 3) :=
    let a := rotA q; let b := rotB q; let c := rotC q
    match j with
    | ⟨0, _⟩ => Dg a b - Dg b a
    | ⟨1, _⟩ => Dg a b + Dg b a
    | ⟨2, _⟩ => Dg a c
    | ⟨3, _⟩ => Dg b c
    | ⟨4, _⟩ => h a + h b
    | ⟨5, _⟩ => h a - h b
    | ⟨6, _⟩ => g b - g a
  let F : S3 → Matrix (Fin 9) (Fin 7) ℝ := fun q i j => colVec q j (i.cast cast_ambientDim3.symm)
  have hF_cont : Continuous F := by
    have hg_c : Continuous (fun u : {u : Space 3 // u ≠ 0} => g u.1) :=
      continuous_iff_continuousAt.mpr fun u => (hg_smooth u.2).continuousAt.comp continuous_subtype_val.continuousAt
    have hDg_c : Continuous (fun p : {u : Space 3 // u ≠ 0} × Space 3 => Dg p.1.1 p.2) :=
      continuous_iff_continuousAt.mpr fun p => by
        have h1 : ContinuousAt (fderiv ℝ g) p.1.1 := (hg_smooth p.1.2).continuousAt_fderiv (by simp)
        have h2 : ContinuousAt (fun q : {u : Space 3 // u ≠ 0} × Space 3 => q.1.1) p :=
          (continuous_subtype_val.comp continuous_fst).continuousAt
        exact (ContinuousAt.comp (g := fderiv ℝ g)
          (f := fun q : {u : Space 3 // u ≠ 0} × Space 3 => q.1.1) h1 h2).clm_apply
          continuous_snd.continuousAt
    have hh_c : Continuous (fun u : {u : Space 3 // u ≠ 0} => h u.1) :=
      continuous_iff_continuousAt.mpr fun u => by
        have h1 : ContinuousAt (fderiv ℝ G0) (u.1, 0) := (hG0_smooth u.2).continuousAt_fderiv (by simp)
        have h2 : ContinuousAt (fun v : {u : Space 3 // u ≠ 0} => (v.1, (0 : ℝ))) u :=
          (continuous_subtype_val.prodMk continuous_const).continuousAt
        exact (ContinuousAt.comp (g := fderiv ℝ G0)
          (f := fun v : {u : Space 3 // u ≠ 0} => (v.1, (0 : ℝ))) h1 h2).clm_apply
          continuous_const.continuousAt
    let aS : S3 → {u : Space 3 // u ≠ 0} := fun q => ⟨rotA q, rotA_ne_zero q⟩
    let bS : S3 → {u : Space 3 // u ≠ 0} := fun q => ⟨rotB q, rotB_ne_zero q⟩
    have ha_c : Continuous aS := Continuous.subtype_mk (continuous_rotVec ei) _
    have hb_c : Continuous bS := Continuous.subtype_mk (continuous_rotVec ej) _
    have hc_c : Continuous rotC := continuous_rotVec ek
    have hcol : ∀ j : Fin 7, Continuous (fun q : S3 => colVec q j) := fun j => by
      fin_cases j
      · exact (hDg_c.comp (ha_c.prodMk (continuous_rotVec ej))).sub
          (hDg_c.comp (hb_c.prodMk (continuous_rotVec ei)))
      · exact (hDg_c.comp (ha_c.prodMk (continuous_rotVec ej))).add
          (hDg_c.comp (hb_c.prodMk (continuous_rotVec ei)))
      · exact hDg_c.comp (ha_c.prodMk hc_c)
      · exact hDg_c.comp (hb_c.prodMk hc_c)
      · exact (hh_c.comp ha_c).add (hh_c.comp hb_c)
      · exact (hh_c.comp ha_c).sub (hh_c.comp hb_c)
      · exact (hg_c.comp hb_c).sub (hg_c.comp ha_c)
    exact continuous_pi fun i => continuous_pi fun j =>
      (EuclideanSpace.proj (i.cast cast_ambientDim3.symm)).continuous.comp (hcol j)
  have hF_A : ∀ q : S3, F (actA q) = F q * MA := fun q => by
    ext i j
    rw [Matrix.mul_apply]
    simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, MA]
    fin_cases j <;>
      simp [colVec, rotA_actA, rotB_actA, rotC_actA, hDg_neg _ (rotA_ne_zero q),
        hDg_neg_arg, hh_neg (rotA_ne_zero q), hg_neg] <;>
      abel
  have hF_B : ∀ q : S3, F (actB q) = F q * MB := fun q => by
    ext i j
    rw [Matrix.mul_apply]
    simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, MB]
    fin_cases j <;>
      simp [colVec, rotA_actB, rotB_actB, rotC_actB, hDg_neg _ (rotB_ne_zero q),
        hDg_neg_arg, hh_neg (rotB_ne_zero q), hg_neg] <;>
      abel
  have hF_inj : ∀ (q : S3) (v : Fin 7 → ℝ), (F q).mulVec v = 0 → v = 0 := by
    intro q v hv
    have hvec : ∑ j : Fin 7, v j • colVec q j = 0 := by
      ext k
      have hk := congr_fun hv (k.cast cast_ambientDim3)
      simp only [Matrix.mulVec, dotProduct, F, Fin.cast_cast, Pi.zero_apply] at hk
      change (∑ j : Fin 7, v j • colVec q j) k = 0
      rw [← hk]
      simp [mul_comm]
    have hrearr :
        ((v 0 + v 1) • Dg (rotA q) (rotB q) + v 2 • Dg (rotA q) (rotC q) + (v 4 + v 5) • h (rotA q)) +
        ((-v 0 + v 1) • Dg (rotB q) (rotA q) + v 3 • Dg (rotB q) (rotC q) + (v 4 - v 5) • h (rotB q)) +
        v 6 • (g (rotB q) - g (rotA q)) = 0 := by
      have hsum : ∑ j : Fin 7, v j • colVec q j =
          ((v 0 + v 1) • Dg (rotA q) (rotB q) + v 2 • Dg (rotA q) (rotC q) + (v 4 + v 5) • h (rotA q)) +
          ((-v 0 + v 1) • Dg (rotB q) (rotA q) + v 3 • Dg (rotB q) (rotC q) + (v 4 - v 5) • h (rotB q)) +
          v 6 • (g (rotB q) - g (rotA q)) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        change v 0 • (Dg (rotA q) (rotB q) - Dg (rotB q) (rotA q)) +
          (v 1 • (Dg (rotA q) (rotB q) + Dg (rotB q) (rotA q)) +
          (v 2 • Dg (rotA q) (rotC q) +
          (v 3 • Dg (rotB q) (rotC q) +
          (v 4 • (h (rotA q) + h (rotB q)) +
          (v 5 • (h (rotA q) - h (rotB q)) +
          v 6 • (g (rotB q) - g (rotA q))))))) = _
        module
      rw [← hsum, hvec]
    have hba : ∑ k : Fin 3, rotB q k * rotA q k = 0 := by
      rw [← rotA_dot_rotB q]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    obtain ⟨vx, hdx, hvx⟩ := hDg_indep (v 0 + v 1) (v 2) (v 4 + v 5)
      (rotA_normSq q) (rotB_normSq q) (rotC_normSq q)
      (rotA_dot_rotB q) (rotA_dot_rotC q) (rotB_dot_rotC q)
    obtain ⟨vy, hdy, hvy⟩ := hDg_indep (-v 0 + v 1) (v 3) (v 4 - v 5)
      (rotB_normSq q) (rotA_normSq q) (rotC_normSq q)
      hba (rotB_dot_rotC q) (rotA_dot_rotC q)
    rw [hdx, hdy] at hrearr
    have hskew := hf_skew (embPt.{u} (rotA q) 0) (embPt.{u} (rotB q) 0)
      (embPt_ne_of_orth (rotA_normSq q) (rotB_normSq q) (rotA_dot_rotB q))
      (a₁ := ((vx, vy), v 6)) (a₂ := ((0, 0), 0)) (by
        let dx1 : Space (ambientDim 3) := mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (embPt.{u} (rotA q) 0) vx
        let dy1 : Space (ambientDim 3) := mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (embPt.{u} (rotB q) 0) vy
        let dx0 : Space (ambientDim 3) := mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (embPt.{u} (rotA q) 0) 0
        let dy0 : Space (ambientDim 3) := mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (embPt.{u} (rotB q) 0) 0
        change dx1 + dy1 + v 6 • (f (embPt.{u} (rotB q) 0) - f (embPt.{u} (rotA q) 0)) =
          dx0 + dy0 + (0 : ℝ) • (f (embPt.{u} (rotB q) 0) - f (embPt.{u} (rotA q) 0))
        have h0x : dx0 = 0 := (mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (embPt.{u} (rotA q) 0)).map_zero
        have h0y : dy0 = 0 := (mfderiv 𝓘(ℝ, Space 3) 𝓘(ℝ, Space (ambientDim 3)) f (embPt.{u} (rotB q) 0)).map_zero
        rw [h0x, h0y, add_zero, zero_smul, add_zero]
        exact hrearr)
    obtain ⟨h1, hv2, h3⟩ := hvx (congr_arg (fun t => t.1.1) hskew)
    obtain ⟨h4, hv3, h5⟩ := hvy (congr_arg (fun t => t.1.2) hskew)
    have hv6 : v 6 = 0 := congr_arg Prod.snd hskew
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv4 : v 4 = 0 := by linarith
    have hv5 : v 5 = 0 := by linarith
    funext j
    fin_cases j
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
    · exact hv5
    · exact hv6
  exact polar_from_inj F hF_cont hF_A hF_B hF_inj

end A178207Sec1

namespace A178207Sec2

open A178207Common

/-! ### 1. Basic geometry on `ℝ^9` and matrix augmentation -/

def dot9 (u v : Fin 9 → ℝ) : ℝ := ∑ i : Fin 9, u i * v i
def normSq9 (u : Fin 9 → ℝ) : ℝ := dot9 u u
noncomputable def norm9 (u : Fin 9 → ℝ) : ℝ := Real.sqrt (normSq9 u)
noncomputable def normalize9 (u : Fin 9 → ℝ) : Fin 9 → ℝ := fun i => (norm9 u)⁻¹ * u i
abbrev col (U : Matrix (Fin 9) (Fin 7) ℝ) (j : Fin 7) : Fin 9 → ℝ := fun i => U i j
def frobSq (A B : Matrix (Fin 9) (Fin 7) ℝ) : ℝ :=
  ∑ i : Fin 9, ∑ j : Fin 7, (A i j - B i j) ^ 2

def augment (U : Matrix (Fin 9) (Fin 7) ℝ) (v1 v2 : Fin 9 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j =>
    if h : j.val < 7 then U i ⟨j.val, h⟩
    else if j.val = 7 then v1 i
    else v2 i

noncomputable def rot1 (θ : ℝ) (v1 v2 : Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun i => Real.cos θ * v1 i + Real.sin θ * v2 i

noncomputable def rot2 (θ : ℝ) (v1 v2 : Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun i => -Real.sin θ * v1 i + Real.cos θ * v2 i

structure IsCompletion (U : Matrix (Fin 9) (Fin 7) ℝ) (v1 v2 : Fin 9 → ℝ) : Prop where
  orthU1 : ∀ j : Fin 7, dot9 (col U j) v1 = 0
  orthU2 : ∀ j : Fin 7, dot9 (col U j) v2 = 0
  norm1 : dot9 v1 v1 = 1
  norm2 : dot9 v2 v2 = 1
  orth12 : dot9 v1 v2 = 0

lemma dot9_comm (u v : Fin 9 → ℝ) : dot9 u v = dot9 v u := by
  simp only [dot9, mul_comm]

lemma dot9_sub_right (u v w : Fin 9 → ℝ) :
    dot9 u (fun i => v i - w i) = dot9 u v - dot9 u w := by
  simp only [dot9, mul_sub, Finset.sum_sub_distrib]

lemma dot9_sub_left (u v w : Fin 9 → ℝ) :
    dot9 (fun i => u i - v i) w = dot9 u w - dot9 v w := by
  simp only [dot9, sub_mul, Finset.sum_sub_distrib]

lemma dot9_add_right (u v w : Fin 9 → ℝ) :
    dot9 u (fun i => v i + w i) = dot9 u v + dot9 u w := by
  simp only [dot9, mul_add, Finset.sum_add_distrib]

lemma dot9_add_left (u v w : Fin 9 → ℝ) :
    dot9 (fun i => u i + v i) w = dot9 u w + dot9 v w := by
  simp only [dot9, add_mul, Finset.sum_add_distrib]

lemma dot9_smul_left (c : ℝ) (u v : Fin 9 → ℝ) :
    dot9 (fun i => c * u i) v = c * dot9 u v := by
  simp only [dot9, mul_assoc, Finset.mul_sum]

lemma dot9_smul_right (c : ℝ) (u v : Fin 9 → ℝ) :
    dot9 u (fun i => c * v i) = c * dot9 u v := by
  rw [dot9_comm, dot9_smul_left, dot9_comm]

lemma dot9_neg_right (u v : Fin 9 → ℝ) :
    dot9 u (fun i => -v i) = -dot9 u v := by
  simp only [dot9, mul_neg, Finset.sum_neg_distrib]

lemma dot9_neg_left (u v : Fin 9 → ℝ) :
    dot9 (fun i => -u i) v = -dot9 u v := by
  rw [dot9_comm, dot9_neg_right, dot9_comm]

lemma dot9_sum_right {ι : Type*} (s : Finset ι) (u : Fin 9 → ℝ) (f : ι → Fin 9 → ℝ) :
    dot9 u (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, dot9 u (f j) := by
  simp only [dot9, Finset.mul_sum]; exact Finset.sum_comm

lemma sq_dot9_le (u v : Fin 9 → ℝ) : (dot9 u v) ^ 2 ≤ normSq9 u * normSq9 v := by
  simpa only [dot9, normSq9, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

lemma normSq9_eq_sum_sq (u : Fin 9 → ℝ) : normSq9 u = ∑ i : Fin 9, (u i) ^ 2 := by
  simp only [normSq9, dot9, pow_two]

lemma dot9_normalize9_left {u : Fin 9 → ℝ} (v : Fin 9 → ℝ) :
    dot9 (normalize9 u) v = (norm9 u)⁻¹ * dot9 u v := dot9_smul_left _ _ _

lemma dot9_normalize9_self {u : Fin 9 → ℝ} (hu : 0 < normSq9 u) :
    dot9 (normalize9 u) (normalize9 u) = 1 := by
  rw [dot9_normalize9_left, dot9_comm, dot9_normalize9_left, dot9_comm]
  change (norm9 u)⁻¹ * ((norm9 u)⁻¹ * normSq9 u) = 1
  have hn : 0 < norm9 u := Real.sqrt_pos.mpr hu
  have hsq : norm9 u * norm9 u = normSq9 u := Real.mul_self_sqrt hu.le
  rw [← hsq]
  field_simp [hn.ne']

lemma normalize9_of_normSq9_eq_one {u : Fin 9 → ℝ} (hu : dot9 u u = 1) :
    normalize9 u = u := by
  ext i
  simp [normalize9, norm9, normSq9, hu]

lemma col_orth {U : Matrix (Fin 9) (Fin 7) ℝ} (hU : U.transpose * U = 1) (j k : Fin 7) :
    dot9 (col U j) (col U k) = if j = k then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dot9, col] using
    congr_fun (congr_fun hU j) k

lemma continuous_coord4 (i : Fin 4) : Continuous (fun q : S3 => q.1 i) :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

lemma norm_sq_S3 (q : S3) : ‖q.1‖ ^ 2 = 1 := by
  have h := Metric.mem_sphere.mp q.2; rw [dist_zero_right] at h; rw [h, one_pow]

lemma mem_S3_of_sq {v : Vec4} (h : ‖v‖ ^ 2 = 1) : v ∈ Metric.sphere (0 : Vec4) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; nlinarith [norm_nonneg v]

lemma dot9_linComb {u v : Fin 9 → ℝ} (hu : dot9 u u = 1) (hv : dot9 v v = 1) (huv : dot9 u v = 0)
    (a b c d : ℝ) :
    dot9 (fun i => a * u i + b * v i) (fun i => c * u i + d * v i) = a * c + b * d := by
  simp only [dot9_add_left, dot9_add_right, dot9_smul_left, dot9_smul_right,
    hu, hv, huv, dot9_comm v u]
  ring

lemma continuous_linComb {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {u v : X → Fin 9 → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x i => a x * u x i + b x * v x i) :=
  continuous_pi (fun i => (ha.mul ((continuous_apply i).comp hu)).add
    (hb.mul ((continuous_apply i).comp hv)))

lemma continuous_dot9 {X : Type*} [TopologicalSpace X] {u v : X → Fin 9 → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => dot9 (u x) (v x)) :=
  continuous_finsetSum Finset.univ (fun i _ =>
    ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv))

lemma continuous_augment {X : Type*} [TopologicalSpace X]
    {U : X → Matrix (Fin 9) (Fin 7) ℝ} {v1 v2 : X → Fin 9 → ℝ}
    (hU : Continuous U) (h1 : Continuous v1) (h2 : Continuous v2) :
    Continuous (fun x => augment (U x) (v1 x) (v2 x)) := by
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  unfold augment
  split_ifs with hlt heq
  · exact (continuous_apply ⟨j.val, hlt⟩).comp ((continuous_apply i).comp hU)
  · exact (continuous_apply i).comp h1
  · exact (continuous_apply i).comp h2

lemma first7_augment (U : Matrix (Fin 9) (Fin 7) ℝ) (v1 v2 : Fin 9 → ℝ) :
    first7 (augment U v1 v2) = U := by
  ext i j; simp [first7, augment, j.isLt]

lemma augment_orth {U : Matrix (Fin 9) (Fin 7) ℝ} {v1 v2 : Fin 9 → ℝ}
    (hU : U.transpose * U = 1) (hc : IsCompletion U v1 v2) :
    (augment U v1 v2).transpose * (augment U v1 v2) = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change dot9 (fun i => augment U v1 v2 i j) (fun i => augment U v1 v2 i k) = _
  unfold augment
  by_cases hj : j.val < 7 <;> by_cases hk : k.val < 7
  · simp only [hj, hk, dite_true]
    simpa only [Fin.ext_iff] using col_orth hU ⟨j.val, hj⟩ ⟨k.val, hk⟩
  · have hne : j ≠ k := fun h => hk (h ▸ hj)
    simp only [hj, hk, dite_true, dite_false, hne, if_false]
    by_cases hk7 : k.val = 7
    · simp only [hk7, if_true]; exact hc.orthU1 ⟨j.val, hj⟩
    · simp only [hk7, if_false]; exact hc.orthU2 ⟨j.val, hj⟩
  · have hne : j ≠ k := fun h => hj (h ▸ hk)
    simp only [hj, hk, dite_true, dite_false, hne, if_false]
    rw [dot9_comm]
    by_cases hj7 : j.val = 7
    · simp only [hj7, if_true]; exact hc.orthU1 ⟨k.val, hk⟩
    · simp only [hj7, if_false]; exact hc.orthU2 ⟨k.val, hk⟩
  · simp only [hj, hk, dite_false]
    by_cases hj7 : j.val = 7 <;> by_cases hk7 : k.val = 7
    · have heq : j = k := Fin.ext (hj7.trans hk7.symm)
      simp only [hk7, if_true, heq]; exact hc.norm1
    · have hne : j ≠ k := fun h => hk7 (h ▸ hj7)
      simp only [hj7, hk7, if_true, if_false, hne]; exact hc.orth12
    · have hne : j ≠ k := fun h => hj7 (h ▸ hk7)
      simp only [hj7, hk7, if_true, if_false, hne]; rw [dot9_comm]; exact hc.orth12
    · have heq : j = k := Fin.ext (by omega)
      simp only [hk7, if_false, heq, if_true]; exact hc.norm2

lemma det_eq_one_or_neg_one {G : Matrix (Fin 9) (Fin 9) ℝ} (hG : G.transpose * G = 1) :
    G.det = 1 ∨ G.det = -1 := by
  have h := congr_arg Matrix.det hG
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact sq_eq_one_iff.mp (by linarith [sq G.det])

lemma det_augment_neg_right (U : Matrix (Fin 9) (Fin 7) ℝ) (v1 v2 : Fin 9 → ℝ) :
    (augment U v1 (fun i => -v2 i)).det = -(augment U v1 v2).det := by
  let D : Matrix (Fin 9) (Fin 9) ℝ := Matrix.diagonal (fun j : Fin 9 => if j.val = 8 then -1 else 1)
  have hmul : augment U v1 (fun i => -v2 i) = augment U v1 v2 * D := by
    ext i j
    rw [Matrix.mul_diagonal]
    unfold augment
    by_cases hlt : j.val < 7
    · simp [hlt, show j.val ≠ 8 by omega]
    · by_cases h7 : j.val = 7
      · simp [h7]
      · simp [show j.val = 8 by omega]
  rw [hmul, Matrix.det_mul]
  have hdetD : D.det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single (8 : Fin 9)]
    · norm_num
    · intro b _ hb; simp [show b.val ≠ 8 from fun h => hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdetD, mul_neg_one]

lemma isCompletion_neg_right {U : Matrix (Fin 9) (Fin 7) ℝ} {v1 v2 : Fin 9 → ℝ}
    (hc : IsCompletion U v1 v2) : IsCompletion U v1 (fun i => -v2 i) where
  orthU1 := hc.orthU1
  orthU2 j := by rw [dot9_neg_right, hc.orthU2 j, neg_zero]
  norm1 := hc.norm1
  norm2 := by rw [dot9_neg_left, dot9_neg_right, hc.norm2, neg_neg]
  orth12 := by rw [dot9_neg_right, hc.orth12, neg_zero]

lemma isCompletion_rot {U : Matrix (Fin 9) (Fin 7) ℝ} {v1 v2 : Fin 9 → ℝ}
    (hc : IsCompletion U v1 v2) (θ : ℝ) :
    IsCompletion U (rot1 θ v1 v2) (rot2 θ v1 v2) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  refine ⟨fun j => by unfold rot1; simp [dot9_add_right, dot9_smul_right, hc.orthU1 j, hc.orthU2 j],
    fun j => by unfold rot2; simp [dot9_add_right, dot9_neg_right, dot9_smul_right, hc.orthU1 j, hc.orthU2 j],
    by unfold rot1; rw [dot9_linComb hc.norm1 hc.norm2 hc.orth12]; nlinarith,
    by unfold rot2; rw [dot9_linComb hc.norm1 hc.norm2 hc.orth12]; nlinarith,
    by unfold rot1 rot2; rw [dot9_linComb hc.norm1 hc.norm2 hc.orth12]; ring⟩

lemma det_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {g : X → ℝ} (hg : ContinuousOn g s)
    (hpm : ∀ x ∈ s, g x = 1 ∨ g x = -1) {x0 x1 : X} (hx0 : x0 ∈ s) (hx1 : x1 ∈ s) :
    g x1 = g x0 := by
  by_contra hne
  have hzero : ∃ x ∈ s, g x = 0 := by
    rcases hpm x0 hx0 with h0 | h0 <;> rcases hpm x1 hx1 with h1 | h1
    · exact absurd (h1.trans h0.symm) hne
    · exact (hs.intermediate_value₂ hx1 hx0 hg continuousOn_const (by linarith) (by linarith)).elim
        (fun x hx => ⟨x, hx.1, hx.2⟩)
    · exact (hs.intermediate_value₂ hx0 hx1 hg continuousOn_const (by linarith) (by linarith)).elim
        (fun x hx => ⟨x, hx.1, hx.2⟩)
    · exact absurd (h1.trans h0.symm) hne
  obtain ⟨x, hxs, hgx⟩ := hzero
  rcases hpm x hxs with h | h <;> linarith

lemma det_augment_rot {U : Matrix (Fin 9) (Fin 7) ℝ} {v1 v2 : Fin 9 → ℝ}
    (hU : U.transpose * U = 1) (hc : IsCompletion U v1 v2)
    (hdet : (augment U v1 v2).det = 1) (θ : ℝ) :
    (augment U (rot1 θ v1 v2) (rot2 θ v1 v2)).det = 1 := by
  have hgc : Continuous (fun t => (augment U (rot1 t v1 v2) (rot2 t v1 v2)).det) :=
    Continuous.matrix_det (continuous_augment continuous_const
      (continuous_linComb Real.continuous_cos Real.continuous_sin continuous_const continuous_const)
      (continuous_linComb Real.continuous_sin.neg Real.continuous_cos continuous_const continuous_const))
  have h0 : (augment U (rot1 0 v1 v2) (rot2 0 v1 v2)).det = 1 := by
    simpa [show rot1 0 v1 v2 = v1 by ext i; simp [rot1],
      show rot2 0 v1 v2 = v2 by ext i; simp [rot2]] using hdet
  rw [← h0]
  exact det_eq_of_isPreconnected isPreconnected_univ hgc.continuousOn
    (fun t _ => det_eq_one_or_neg_one (augment_orth hU (isCompletion_rot hc t)))
    (Set.mem_univ 0) (Set.mem_univ θ)

/-! ### 2. Orthogonal projection and single-point completion -/

def projOrth (U : Matrix (Fin 9) (Fin 7) ℝ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun i => x i - ∑ j : Fin 7, dot9 (col U j) x * U i j

lemma dot9_col_projOrth {U : Matrix (Fin 9) (Fin 7) ℝ} (hU : U.transpose * U = 1)
    (x : Fin 9 → ℝ) (j : Fin 7) : dot9 (col U j) (projOrth U x) = 0 := by
  unfold projOrth
  rw [dot9_sub_right, dot9_sum_right]
  have hterm : ∀ k : Fin 7,
      dot9 (col U j) (fun i => dot9 (col U k) x * U i k) =
      dot9 (col U k) x * (if j = k then 1 else 0) := by
    intro k; rw [dot9_smul_right]; congr 1; exact col_orth hU j k
  simp [hterm]

lemma projOrth_eq_self {U : Matrix (Fin 9) (Fin 7) ℝ} {x : Fin 9 → ℝ}
    (hx : ∀ j : Fin 7, dot9 (col U j) x = 0) : projOrth U x = x := by
  ext i; simp [projOrth, hx]

lemma dot9_projOrth_of_orth {U : Matrix (Fin 9) (Fin 7) ℝ} {w x : Fin 9 → ℝ}
    (hw : ∀ j : Fin 7, dot9 (col U j) w = 0) : dot9 w (projOrth U x) = dot9 w x := by
  unfold projOrth
  rw [dot9_sub_right, dot9_sum_right]
  have hzero : ∑ j : Fin 7, dot9 w (fun i => dot9 (col U j) x * U i j) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [dot9_smul_right, dot9_comm w, hw j, mul_zero])
  rw [hzero, sub_zero]

lemma normSq9_projOrth_sub {U : Matrix (Fin 9) (Fin 7) ℝ} (hU : U.transpose * U = 1)
    (x : Fin 9 → ℝ) :
    normSq9 (fun i => projOrth U x i - x i) = ∑ j : Fin 7, (dot9 (col U j) x) ^ 2 := by
  let s : Fin 9 → ℝ := fun i => ∑ j : Fin 7, dot9 (col U j) x * U i j
  have hsub : (fun i => projOrth U x i - x i) = fun i => -s i := by ext i; simp [projOrth, s]
  rw [hsub]
  change dot9 (fun i => -s i) (fun i => -s i) = _
  rw [dot9_neg_left, dot9_neg_right, neg_neg, dot9_sum_right]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dot9_smul_right, dot9_comm s, dot9_sum_right]
  have hterm : ∀ k : Fin 7,
      dot9 (col U j) (fun i => dot9 (col U k) x * U i k) =
      dot9 (col U k) x * (if j = k then 1 else 0) := by
    intro k; rw [dot9_smul_right]; congr 1; exact col_orth hU j k
  simp [hterm, pow_two]

lemma normSq9_projOrth {U : Matrix (Fin 9) (Fin 7) ℝ} (hU : U.transpose * U = 1)
    (x : Fin 9 → ℝ) :
    normSq9 (projOrth U x) = normSq9 x - ∑ j : Fin 7, (dot9 (col U j) x) ^ 2 := by
  have hsub := normSq9_projOrth_sub hU x
  have horth : dot9 (projOrth U x) (fun i => projOrth U x i - x i) = 0 := by
    have : (fun i => projOrth U x i - x i) = fun i => -∑ j : Fin 7, dot9 (col U j) x * U i j := by
      ext i; simp [projOrth]
    rw [this, dot9_neg_right, dot9_sum_right]
    have hz : ∑ j : Fin 7, dot9 (projOrth U x) (fun i => dot9 (col U j) x * U i j) = 0 :=
      Finset.sum_eq_zero (fun j _ => by
        rw [dot9_smul_right, dot9_comm (projOrth U x), dot9_col_projOrth hU x j, mul_zero])
    rw [hz, neg_zero]
  have hdecomp : normSq9 x = normSq9 (projOrth U x) + normSq9 (fun i => projOrth U x i - x i) := by
    have hx : x = fun i => projOrth U x i - (projOrth U x i - x i) := by ext i; ring
    conv_lhs => rw [hx]
    change dot9 (fun i => projOrth U x i - (projOrth U x i - x i))
      (fun i => projOrth U x i - (projOrth U x i - x i)) = _
    simp only [dot9_sub_left, dot9_sub_right, horth, dot9_comm (fun i => projOrth U x i - x i),
      normSq9]
    have hpx : dot9 (projOrth U x) x = dot9 (projOrth U x) (projOrth U x) := by
      have h := horth; rw [dot9_sub_right] at h; linarith
    rw [hpx]; ring
  linarith

lemma exists_completion_at_point (U : Matrix (Fin 9) (Fin 7) ℝ) (hU : U.transpose * U = 1) :
    ∃ v1 v2 : Fin 9 → ℝ, IsCompletion U v1 v2 ∧ (augment U v1 v2).det = 1 := by
  let std9 : Fin 9 → Fin 9 → ℝ := fun m i => if i = m then 1 else 0
  have hdot_std : ∀ (w : Fin 9 → ℝ) (m : Fin 9), dot9 w (std9 m) = w m := fun w m => by
    simp [dot9, std9]
  have hnorm_std : ∀ m : Fin 9, normSq9 (std9 m) = 1 := fun m => by
    rw [normSq9, hdot_std]; simp [std9]
  have hsumU : ∑ m : Fin 9, ∑ j : Fin 7, (dot9 (col U j) (std9 m)) ^ 2 = 7 := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin 7, ∑ m : Fin 9, (dot9 (col U j) (std9 m)) ^ 2 = 1 := fun j => by
      simp only [hdot_std, ← normSq9_eq_sum_sq]
      simpa [normSq9] using col_orth hU j j
    simp [hcol]
  have hsum1 : ∑ m : Fin 9, normSq9 (projOrth U (std9 m)) = 2 := by
    simp only [normSq9_projOrth hU, hnorm_std, Finset.sum_sub_distrib, hsumU]; norm_num
  have hex1 : ∃ m1 : Fin 9, 0 < normSq9 (projOrth U (std9 m1)) := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (fun m (_ : m ∈ Finset.univ) => hall m)]
  obtain ⟨m1, hm1⟩ := hex1
  let v1 : Fin 9 → ℝ := normalize9 (projOrth U (std9 m1))
  have hv1_orthU : ∀ j : Fin 7, dot9 (col U j) v1 = 0 := fun j => by
    rw [dot9_comm, dot9_normalize9_left, dot9_comm, dot9_col_projOrth hU, mul_zero]
  have hv1_norm : dot9 v1 v1 = 1 := dot9_normalize9_self hm1
  let p2 : Fin 9 → Fin 9 → ℝ := fun m i => projOrth U (std9 m) i - dot9 v1 (std9 m) * v1 i
  have hp2_norm : ∀ m : Fin 9, normSq9 (p2 m) = normSq9 (projOrth U (std9 m)) - (v1 m) ^ 2 := by
    intro m
    have hdp : dot9 v1 (projOrth U (std9 m)) = dot9 v1 (std9 m) :=
      dot9_projOrth_of_orth hv1_orthU
    change dot9 (fun i => projOrth U (std9 m) i - dot9 v1 (std9 m) * v1 i)
      (fun i => projOrth U (std9 m) i - dot9 v1 (std9 m) * v1 i) = _
    simp only [dot9_sub_left, dot9_sub_right, dot9_smul_left, dot9_smul_right,
      dot9_comm (projOrth U (std9 m)) v1, hdp, hv1_norm, hdot_std, normSq9]
    ring
  have hsum2 : ∑ m : Fin 9, normSq9 (p2 m) = 1 := by
    simp only [hp2_norm, Finset.sum_sub_distrib, hsum1, ← normSq9_eq_sum_sq]
    change 2 - dot9 v1 v1 = 1
    rw [hv1_norm]; norm_num
  have hex2 : ∃ m2 : Fin 9, 0 < normSq9 (p2 m2) := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (fun m (_ : m ∈ Finset.univ) => hall m)]
  obtain ⟨m2, hm2⟩ := hex2
  let v2 : Fin 9 → ℝ := normalize9 (p2 m2)
  have hp2_orthU : ∀ j : Fin 7, dot9 (col U j) (p2 m2) = 0 := fun j => by
    change dot9 (col U j) (fun i => projOrth U (std9 m2) i - dot9 v1 (std9 m2) * v1 i) = 0
    rw [dot9_sub_right, dot9_col_projOrth hU, dot9_smul_right, hv1_orthU j, mul_zero, sub_self]
  have hp2_orth1 : dot9 v1 (p2 m2) = 0 := by
    change dot9 v1 (fun i => projOrth U (std9 m2) i - dot9 v1 (std9 m2) * v1 i) = 0
    rw [dot9_sub_right, dot9_projOrth_of_orth hv1_orthU, dot9_smul_right, hv1_norm, mul_one, sub_self]
  have hc : IsCompletion U v1 v2 :=
    { orthU1 := hv1_orthU
      orthU2 := fun j => by rw [dot9_comm, dot9_normalize9_left, dot9_comm, hp2_orthU j, mul_zero]
      norm1 := hv1_norm
      norm2 := dot9_normalize9_self hm2
      orth12 := by rw [dot9_comm, dot9_normalize9_left, dot9_comm, hp2_orth1, mul_zero] }
  rcases det_eq_one_or_neg_one (augment_orth hU hc) with hpos | hneg
  · exact ⟨v1, v2, hc, hpos⟩
  · exact ⟨v1, fun i => -v2 i, isCompletion_neg_right hc,
      by rw [det_augment_neg_right, hneg, neg_neg]⟩

/-! ### 3. Discrete parallel transport via Gram-Schmidt -/

lemma normSq9_projOrth_sub_le_frobSq {U U' : Matrix (Fin 9) (Fin 7) ℝ} {v : Fin 9 → ℝ}
    (hU' : U'.transpose * U' = 1) (hvU : ∀ j : Fin 7, dot9 (col U j) v = 0)
    (hv1 : dot9 v v = 1) :
    normSq9 (fun i => projOrth U' v i - v i) ≤ frobSq U' U := by
  rw [normSq9_projOrth_sub hU']
  calc
    ∑ j : Fin 7, (dot9 (col U' j) v) ^ 2
        = ∑ j : Fin 7, (dot9 (fun i => col U' j i - col U j i) v) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => by rw [dot9_sub_left, hvU j, sub_zero])
    _ ≤ ∑ j : Fin 7, normSq9 (fun i => col U' j i - col U j i) * normSq9 v :=
          Finset.sum_le_sum (fun j _ => sq_dot9_le _ _)
    _ = ∑ j : Fin 7, ∑ i : Fin 9, (U' i j - U i j) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => by
            change normSq9 (fun i => U' i j - U i j) * dot9 v v = _
            rw [hv1, mul_one, normSq9_eq_sum_sq])
    _ = frobSq U' U := Finset.sum_comm

noncomputable def transportStep (U' : Matrix (Fin 9) (Fin 7) ℝ)
    (p : (Fin 9 → ℝ) × (Fin 9 → ℝ)) : (Fin 9 → ℝ) × (Fin 9 → ℝ) :=
  let w1 := normalize9 (projOrth U' p.1)
  let p2 := projOrth U' p.2
  let u2 := fun i => p2 i - dot9 w1 p2 * w1 i
  (w1, normalize9 u2)

lemma transportStep_self {U : Matrix (Fin 9) (Fin 7) ℝ} {p : (Fin 9 → ℝ) × (Fin 9 → ℝ)}
    (hc : IsCompletion U p.1 p.2) : transportStep U p = p := by
  unfold transportStep
  simp only [projOrth_eq_self hc.orthU1, projOrth_eq_self hc.orthU2,
    normalize9_of_normSq9_eq_one hc.norm1, normalize9_of_normSq9_eq_one hc.norm2,
    hc.orth12, zero_mul, sub_zero]

lemma transportStep_bounds {U U' : Matrix (Fin 9) (Fin 7) ℝ} {p : (Fin 9 → ℝ) × (Fin 9 → ℝ)}
    (hU' : U'.transpose * U' = 1) (hc : IsCompletion U p.1 p.2)
    (hfrob : frobSq U' U ≤ 1 / 16) :
    let p1 := projOrth U' p.1
    let w1 := normalize9 p1
    let p2 := projOrth U' p.2
    let u2 := fun i => p2 i - dot9 w1 p2 * w1 i
    15 / 16 ≤ normSq9 p1 ∧ 1 / 4 ≤ normSq9 u2 ∧ IsCompletion U' w1 (normalize9 u2) := by
  intro p1 w1 p2 u2
  have heps1 := (normSq9_projOrth_sub_le_frobSq hU' hc.orthU1 hc.norm1).trans hfrob
  have heps2 := (normSq9_projOrth_sub_le_frobSq hU' hc.orthU2 hc.norm2).trans hfrob
  have hnp1 : 15 / 16 ≤ normSq9 p1 := by
    linarith [normSq9_projOrth hU' p.1, normSq9_projOrth_sub hU' p.1, heps1,
      show normSq9 p.1 = 1 from hc.norm1]
  have hnp2 : 15 / 16 ≤ normSq9 p2 := by
    linarith [normSq9_projOrth hU' p.2, normSq9_projOrth_sub hU' p.2, heps2,
      show normSq9 p.2 = 1 from hc.norm2]
  have hp1_pos : 0 < normSq9 p1 := by linarith
  have hw1_orthU : ∀ j : Fin 7, dot9 (col U' j) w1 = 0 := fun j => by
    rw [dot9_comm, dot9_normalize9_left, dot9_comm, dot9_col_projOrth hU' p.1 j, mul_zero]
  have hw1_norm : dot9 w1 w1 = 1 := dot9_normalize9_self hp1_pos
  have hdot12_sq : (dot9 w1 p2) ^ 2 ≤ 1 / 15 := by
    have hdp : dot9 w1 p2 = (norm9 p1)⁻¹ * dot9 (fun i => p1 i - p.1 i) p.2 := by
      rw [dot9_projOrth_of_orth hw1_orthU, dot9_normalize9_left, dot9_sub_left, hc.orth12, sub_zero]
    have hsq1 : norm9 p1 ^ 2 = normSq9 p1 := Real.sq_sqrt hp1_pos.le
    rw [hdp, mul_pow, inv_pow, hsq1]
    have hcs : (dot9 (fun i => p1 i - p.1 i) p.2) ^ 2 ≤ normSq9 (fun i => p1 i - p.1 i) * 1 := by
      simpa only [normSq9, hc.norm2] using sq_dot9_le (fun i => p1 i - p.1 i) p.2
    have hmul := mul_le_mul (inv_anti₀ (by norm_num : (0 : ℝ) < 15 / 16) hnp1)
      (by linarith : (dot9 (fun i => p1 i - p.1 i) p.2) ^ 2 ≤ 1 / 16) (sq_nonneg _) (by norm_num)
    linarith
  have hnu2 : 1 / 4 ≤ normSq9 u2 := by
    have hcalc : normSq9 u2 = normSq9 p2 - (dot9 w1 p2) ^ 2 := by
      change dot9 (fun i => p2 i - dot9 w1 p2 * w1 i) (fun i => p2 i - dot9 w1 p2 * w1 i) = _
      simp only [dot9_sub_left, dot9_sub_right, dot9_smul_left, dot9_smul_right,
        dot9_comm p2 w1, hw1_norm, normSq9]
      ring
    linarith
  have hu2_orthU : ∀ j : Fin 7, dot9 (col U' j) u2 = 0 := fun j => by
    change dot9 (col U' j) (fun i => p2 i - dot9 w1 p2 * w1 i) = 0
    rw [dot9_sub_right, dot9_col_projOrth hU' p.2 j, dot9_smul_right, hw1_orthU j, mul_zero, sub_self]
  have hu2_orth1 : dot9 w1 u2 = 0 := by
    change dot9 w1 (fun i => p2 i - dot9 w1 p2 * w1 i) = 0
    rw [dot9_sub_right, dot9_smul_right, hw1_norm, mul_one, sub_self]
  exact ⟨hnp1, hnu2,
    { orthU1 := hw1_orthU
      orthU2 := fun j => by rw [dot9_comm, dot9_normalize9_left, dot9_comm, hu2_orthU j, mul_zero]
      norm1 := hw1_norm
      norm2 := dot9_normalize9_self (by linarith)
      orth12 := by rw [dot9_comm, dot9_normalize9_left, dot9_comm, hu2_orth1, mul_zero] }⟩

lemma continuousAt_normalize9 {X : Type*} [TopologicalSpace X] {v : X → Fin 9 → ℝ} {x : X}
    (hv : ContinuousAt v x) (hpos : 0 < normSq9 (v x)) :
    ContinuousAt (fun y => normalize9 (v y)) x := by
  have hnsq : ContinuousAt (fun y => normSq9 (v y)) x :=
    tendsto_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).continuousAt.comp hv).mul ((continuous_apply i).continuousAt.comp hv))
  have hinv := (Real.continuous_sqrt.continuousAt.comp hnsq).inv₀ (Real.sqrt_pos.mpr hpos).ne'
  rw [continuousAt_pi]
  intro i
  exact hinv.mul ((continuous_apply i).continuousAt.comp hv)

lemma continuousAt_transportStep {X : Type*} [TopologicalSpace X]
    {U : X → Matrix (Fin 9) (Fin 7) ℝ} {p : X → (Fin 9 → ℝ) × (Fin 9 → ℝ)} {x : X}
    (hU : ContinuousAt U x) (hp : ContinuousAt p x)
    (hp1_pos : 0 < normSq9 (projOrth (U x) (p x).1))
    (hu2_pos : 0 < normSq9 (fun i => projOrth (U x) (p x).2 i -
      dot9 (normalize9 (projOrth (U x) (p x).1)) (projOrth (U x) (p x).2) *
      normalize9 (projOrth (U x) (p x).1) i)) :
    ContinuousAt (fun y => transportStep (U y) (p y)) x := by
  have hUij : ∀ (i : Fin 9) (j : Fin 7), ContinuousAt (fun y => U y i j) x := fun i j =>
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hU)
  have hproj : ∀ {v : X → Fin 9 → ℝ}, ContinuousAt v x →
      ContinuousAt (fun y => projOrth (U y) (v y)) x := by
    intro v hv
    rw [continuousAt_pi]
    intro i
    refine ((continuous_apply i).continuousAt.comp hv).sub
      (tendsto_finsetSum Finset.univ (fun j _ => ?_))
    have hdot : ContinuousAt (fun y => dot9 (col (U y) j) (v y)) x :=
      tendsto_finsetSum Finset.univ (fun k _ =>
        (hUij k j).mul ((continuous_apply k).continuousAt.comp hv))
    exact hdot.mul (hUij i j)
  have hp1c := hproj (continuous_fst.continuousAt.comp hp)
  have hp2c := hproj (continuous_snd.continuousAt.comp hp)
  have hw1c := continuousAt_normalize9 hp1c hp1_pos
  have hdotc : ContinuousAt (fun y => dot9 (normalize9 (projOrth (U y) (p y).1))
      (projOrth (U y) (p y).2)) x :=
    tendsto_finsetSum Finset.univ (fun k _ =>
      ((continuous_apply k).continuousAt.comp hw1c).mul
        ((continuous_apply k).continuousAt.comp hp2c))
  have hu2c : ContinuousAt (fun y i => projOrth (U y) (p y).2 i -
      dot9 (normalize9 (projOrth (U y) (p y).1)) (projOrth (U y) (p y).2) *
      normalize9 (projOrth (U y) (p y).1) i) x := by
    rw [continuousAt_pi]
    intro i
    exact ((continuous_apply i).continuousAt.comp hp2c).sub
      (hdotc.mul ((continuous_apply i).continuousAt.comp hw1c))
  exact hw1c.prodMk (continuousAt_normalize9 hu2c hu2_pos)

noncomputable def transport {X : Type*} (f : ℕ → X → Matrix (Fin 9) (Fin 7) ℝ)
    (p0 : (Fin 9 → ℝ) × (Fin 9 → ℝ)) : ℕ → X → (Fin 9 → ℝ) × (Fin 9 → ℝ)
  | 0, _ => p0
  | k + 1, x => transportStep (f (k + 1) x) (transport f p0 k x)

/-! ### 4. Hemisphere homotopies and uniform step count -/

lemma exists_step_count {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    (F : X → ℝ → Y) (hF : Continuous (fun z : X × Set.Icc (0 : ℝ) 1 => F z.1 z.2.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ x : X, ∀ s t : ℝ, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      |s - t| ≤ 1 / (K : ℝ) → dist (F x s) (F x t) < ε := by
  obtain ⟨δ, hδ, hdist⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF)) ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hKpos : 0 < K := by exact_mod_cast lt_trans (div_pos one_pos hδ) hK
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hinv_lt : 1 / (K : ℝ) < δ :=
    (div_lt_iff₀ hKr).mpr (by linarith [(div_lt_iff₀ hδ).mp hK])
  refine ⟨K, hKpos, fun x s t hs ht hst => hdist (a := (x, ⟨s, hs⟩)) (b := (x, ⟨t, ht⟩)) ?_⟩
  have hd : dist ((x, ⟨s, hs⟩) : X × Set.Icc (0 : ℝ) 1) (x, ⟨t, ht⟩) = |s - t| := by
    simp [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
  rw [hd]
  exact lt_of_le_of_lt hst hinv_lt

def basisVec4 (idx : Fin 4) (sgn : ℝ) : Vec4 :=
  WithLp.toLp 2 (fun i => if i = idx then sgn else 0)

lemma norm_basisVec4 (idx : Fin 4) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    ‖basisVec4 idx sgn‖ = 1 := by
  have hsq : ‖basisVec4 idx sgn‖ ^ 2 = 1 := by
    rw [norm_sq_vec4]; fin_cases idx <;> simp [basisVec4, hsgn]
  nlinarith [norm_nonneg (basisVec4 idx sgn)]

lemma basisVec4_mem_S3 (idx : Fin 4) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    basisVec4 idx sgn ∈ Metric.sphere (0 : Vec4) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_basisVec4 idx hsgn

lemma norm_sq_linComb_hemi (idx : Fin 4) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (q : S3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 ≤ sgn * q.1 idx) :
    1 / 2 ≤ ‖(1 - t) • basisVec4 idx sgn + t • q.1‖ ^ 2 := by
  have hqnorm := norm_sq_S3 q
  rw [norm_sq_vec4] at hqnorm ⊢
  have hcoord : ∀ i : Fin 4,
      ((1 - t) • basisVec4 idx sgn + t • q.1) i =
      (1 - t) * (if i = idx then sgn else 0) + t * q.1 i := fun i => by simp [basisVec4]
  simp only [hcoord]
  fin_cases idx <;> simp [Fin.ext_iff] at hq ⊢ <;>
    nlinarith [sq_nonneg (2 * t - 1), mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hq]

noncomputable def hemiHomotopy (idx : Fin 4) (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (q : {q : S3 // 0 ≤ sgn * q.1 idx}) (t : ℝ) : S3 :=
  let v := (1 - t) • basisVec4 idx sgn + t • q.1.1
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨‖v‖⁻¹ • v, by
      have hpos : 0 < ‖v‖ ^ 2 := by linarith [norm_sq_linComb_hemi idx hsgn q.1 ht.1 ht.2 q.2]
      have hne : ‖v‖ ≠ 0 := fun h => by rw [h] at hpos; norm_num at hpos
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]⟩
  else q.1

lemma hemiHomotopy_zero (idx : Fin 4) (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (q : {q : S3 // 0 ≤ sgn * q.1 idx}) :
    hemiHomotopy idx sgn hsgn q 0 = ⟨basisVec4 idx sgn, basisVec4_mem_S3 idx hsgn⟩ := by
  ext i; simp [hemiHomotopy, norm_basisVec4 idx hsgn]

lemma hemiHomotopy_one (idx : Fin 4) (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (q : {q : S3 // 0 ≤ sgn * q.1 idx}) :
    hemiHomotopy idx sgn hsgn q 1 = q.1 := by
  have hq : ‖q.1.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp q.1.2
  ext i; simp [hemiHomotopy, hq]

lemma continuous_hemiHomotopy (idx : Fin 4) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    Continuous (fun z : {q : S3 // 0 ≤ sgn * q.1 idx} × Set.Icc (0 : ℝ) 1 =>
      hemiHomotopy idx sgn hsgn z.1 z.2.1) := by
  refine Continuous.subtype_mk ?_ _
  have heq : (fun z : {q : S3 // 0 ≤ sgn * q.1 idx} × Set.Icc (0 : ℝ) 1 =>
      (hemiHomotopy idx sgn hsgn z.1 z.2.1).1) =
      fun z => ‖(1 - z.2.1) • basisVec4 idx sgn + z.2.1 • z.1.1.1‖⁻¹ •
        ((1 - z.2.1) • basisVec4 idx sgn + z.2.1 • z.1.1.1) := by
    ext z i; simp [hemiHomotopy, z.2.2]
  change Continuous (fun z : {q : S3 // 0 ≤ sgn * q.1 idx} × Set.Icc (0 : ℝ) 1 =>
    (hemiHomotopy idx sgn hsgn z.1 z.2.1).1)
  rw [heq]
  have hv : Continuous (fun z : {q : S3 // 0 ≤ sgn * q.1 idx} × Set.Icc (0 : ℝ) 1 =>
      (1 - z.2.1) • basisVec4 idx sgn + z.2.1 • z.1.1.1) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
  exact (hv.norm.inv₀ (fun z h => by
    have hge := norm_sq_linComb_hemi idx hsgn z.1.1 z.2.2.1 z.2.2.2 z.1.2
    rw [h] at hge; norm_num at hge)).smul hv

lemma hemiHomotopy_preserves_zero_coord {idx other : Fin 4} (hne : other ≠ idx)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (q : {q : S3 // 0 ≤ sgn * q.1 idx}) (t : ℝ)
    (hq0 : q.1.1 other = 0) :
    (hemiHomotopy idx sgn hsgn q t).1 other = 0 := by
  unfold hemiHomotopy
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht, basisVec4, hne, hq0]

/-- Extend an orthonormal 7-frame over a closed hemisphere of `S^3` to a continuous `SO(9)` map. -/
lemma extend_hemi (U : S3 → Matrix (Fin 9) (Fin 7) ℝ)
    (hU_cont : Continuous U) (hU_orth : ∀ q : S3, (U q).transpose * (U q) = 1)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    ∃ (v1 v2 : {q : S3 // 0 ≤ sgn * q.1 0} → Fin 9 → ℝ),
      Continuous v1 ∧ Continuous v2 ∧
      (∀ q, IsCompletion (U q.1) (v1 q) (v2 q)) ∧
      (∀ q, (augment (U q.1) (v1 q) (v2 q)).det = 1) := by
  let H := {q : S3 // 0 ≤ sgn * q.1 0}
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_const.mul (continuous_coord4 0))).isCompact
  let γ : H → ℝ → S3 := hemiHomotopy 0 sgn hsgn
  have hγ_cont := continuous_hemiHomotopy 0 sgn hsgn
  let F : H → ℝ → (Fin 9 × Fin 7 → ℝ) := fun q t p => U (γ q t) p.1 p.2
  have hF_cont : Continuous (fun z : H × Set.Icc (0 : ℝ) 1 => F z.1 z.2.1) :=
    continuous_pi (fun p => (continuous_apply p.2).comp ((continuous_apply p.1).comp
      (hU_cont.comp hγ_cont)))
  obtain ⟨K, hKpos, hK⟩ := exists_step_count F hF_cont (ε := 1 / 32) (by norm_num)
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hfrob_step : ∀ (q : H) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      |s - t| ≤ 1 / (K : ℝ) → frobSq (U (γ q s)) (U (γ q t)) ≤ 1 / 16 := by
    intro q s t hs ht hst
    have hd := hK q s t hs ht hst
    have hentry : ∀ (i : Fin 9) (j : Fin 7), (U (γ q s) i j - U (γ q t) i j) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      intro i j
      have habs : |U (γ q s) i j - U (γ q t) i j| < 1 / 32 :=
        lt_of_le_of_lt (by simpa [F, Real.dist_eq] using dist_le_pi_dist (F q s) (F q t) (i, j)) hd
      nlinarith [sq_abs (U (γ q s) i j - U (γ q t) i j), abs_nonneg (U (γ q s) i j - U (γ q t) i j)]
    calc
      frobSq (U (γ q s)) (U (γ q t))
          ≤ ∑ _i : Fin 9, ∑ _j : Fin 7, (1 / 32 : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
      _ = 63 / 1024 := by norm_num
      _ ≤ 1 / 16 := by norm_num
  let pole : S3 := ⟨basisVec4 0 sgn, basisVec4_mem_S3 0 hsgn⟩
  obtain ⟨v10, v20, hc0, hdet0⟩ := exists_completion_at_point (U pole) (hU_orth pole)
  let f : ℕ → H → Matrix (Fin 9) (Fin 7) ℝ := fun k q => U (γ q ((k : ℝ) / (K : ℝ)))
  let P := transport f (v10, v20)
  have hdiv_mem : ∀ {k : ℕ}, k ≤ K → ((k : ℝ) / (K : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun hk =>
    ⟨by positivity, (div_le_one hKr).mpr (Nat.cast_le.mpr hk)⟩
  have hind : ∀ k : ℕ, k ≤ K →
      Continuous (P k) ∧
      (∀ q : H, IsCompletion (f k q) (P k q).1 (P k q).2) ∧
      (∀ q : H, (augment (f k q) (P k q).1 (P k q).2).det = 1) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨continuous_const,
        fun q => by simpa [P, transport, f, γ, pole, hemiHomotopy_zero] using hc0,
        fun q => by simpa [P, transport, f, γ, pole, hemiHomotopy_zero] using hdet0⟩
    | succ k ih =>
      obtain ⟨hcont_k, hcomp_k, hdet_k⟩ := ih (Nat.le_of_succ_le hk)
      have hseg_mem : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
          ((k : ℝ) + t) / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
        ⟨div_nonneg (add_nonneg (Nat.cast_nonneg k) ht.1) hKr.le, (div_le_one hKr).mpr (by
          linarith [ht.2, show (k : ℝ) + 1 ≤ K by exact_mod_cast hk])⟩
      have hstep_b : ∀ (q : H) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
          let U' := U (γ q (((k : ℝ) + t) / (K : ℝ)))
          let p1 := projOrth U' (P k q).1
          let w1 := normalize9 p1
          let p2 := projOrth U' (P k q).2
          let u2 := fun i => p2 i - dot9 w1 p2 * w1 i
          15 / 16 ≤ normSq9 p1 ∧ 1 / 4 ≤ normSq9 u2 ∧ IsCompletion U' w1 (normalize9 u2) :=
        fun q t ht => transportStep_bounds (hU_orth _) (hcomp_k q)
          (hfrob_step q _ _ (hseg_mem t ht) (hdiv_mem (Nat.le_of_succ_le hk)) (by
            have hdiff : ((k : ℝ) + t) / (K : ℝ) - (k : ℝ) / (K : ℝ) = t / (K : ℝ) := by ring
            rw [hdiff, abs_of_nonneg (div_nonneg ht.1 hKr.le)]
            exact div_le_div_of_nonneg_right ht.2 hKr.le))
      have hfsucc_eq : ∀ q : H, f (k + 1) q = U (γ q (((k : ℝ) + 1) / (K : ℝ))) := fun q => by
        simp [f, Nat.cast_succ]
      have hfsucc_cont : Continuous (f (k + 1)) :=
        hU_cont.comp (hγ_cont.comp (continuous_id.prodMk
          (continuous_const : Continuous (fun _ : H =>
            (⟨((k + 1 : ℕ) : ℝ) / (K : ℝ), hdiv_mem hk⟩ : Set.Icc (0 : ℝ) 1)))))
      have hcont_succ : Continuous (P (k + 1)) := by
        rw [continuous_iff_continuousAt]
        intro q
        have hb := hstep_b q 1 ⟨zero_le_one, le_rfl⟩
        rw [← hfsucc_eq q] at hb
        exact continuousAt_transportStep hfsucc_cont.continuousAt hcont_k.continuousAt
          (by linarith [hb.1]) (by linarith [hb.2.1])
      have hcomp_succ : ∀ q : H, IsCompletion (f (k + 1) q) (P (k + 1) q).1 (P (k + 1) q).2 := by
        intro q; have hb := hstep_b q 1 ⟨zero_le_one, le_rfl⟩; rw [← hfsucc_eq q] at hb; exact hb.2.2
      have hdet_succ : ∀ q : H, (augment (f (k + 1) q) (P (k + 1) q).1 (P (k + 1) q).2).det = 1 := by
        intro q
        let Useg : Set.Icc (0 : ℝ) 1 → Matrix (Fin 9) (Fin 7) ℝ :=
          fun t => U (γ q (((k : ℝ) + t.1) / (K : ℝ)))
        let pseg : Set.Icc (0 : ℝ) 1 → (Fin 9 → ℝ) × (Fin 9 → ℝ) :=
          fun t => transportStep (Useg t) (P k q)
        let g : Set.Icc (0 : ℝ) 1 → ℝ := fun t => (augment (Useg t) (pseg t).1 (pseg t).2).det
        have hUseg_cont : Continuous Useg :=
          hU_cont.comp (hγ_cont.comp (continuous_const.prodMk
            (Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const _)
              (fun t => hseg_mem t.1 t.2))))
        have hpseg_cont : Continuous pseg := by
          rw [continuous_iff_continuousAt]
          intro t
          have hb := hstep_b q t.1 t.2
          exact continuousAt_transportStep hUseg_cont.continuousAt continuousAt_const
            (by linarith [hb.1]) (by linarith [hb.2.1])
        have hg_cont : Continuous g :=
          Continuous.matrix_det (continuous_augment hUseg_cont
            (continuous_fst.comp hpseg_cont) (continuous_snd.comp hpseg_cont))
        have hpre : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
          (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc).isPreconnected_univ
        have hg0 : g ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 := by
          have hU0 : Useg ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = f k q := by simp [Useg, f]
          have hp0 : pseg ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = P k q := by
            simp only [pseg, hU0]; exact transportStep_self (hcomp_k q)
          simpa [g, hU0, hp0] using hdet_k q
        have hg1 : g ⟨1, ⟨zero_le_one, le_rfl⟩⟩ =
            (augment (f (k + 1) q) (P (k + 1) q).1 (P (k + 1) q).2).det := by
          simp [g, pseg, Useg, P, transport, f, Nat.cast_succ]
        exact hg1.symm.trans ((det_eq_of_isPreconnected hpre hg_cont.continuousOn
          (fun t _ => det_eq_one_or_neg_one (augment_orth (hU_orth _) (hstep_b q t.1 t.2).2.2))
          (Set.mem_univ _) (Set.mem_univ _)).trans hg0)
      exact ⟨hcont_succ, hcomp_succ, hdet_succ⟩
  obtain ⟨hcontK, hcompK, hdetK⟩ := hind K le_rfl
  have hfK : ∀ q : H, f K q = U q.1 := fun q => by
    simp [f, div_self hKr.ne', γ, hemiHomotopy_one]
  exact ⟨fun q => (P K q).1, fun q => (P K q).2,
    continuous_fst.comp hcontK, continuous_snd.comp hcontK,
    fun q => by simpa only [hfK q] using hcompK q,
    fun q => by simpa only [hfK q] using hdetK q⟩

/-! ### 5. `SO(2)` angle lift on the equator `S^2` and gluing on `S^3` -/

abbrev S2 := {q : S3 // q.1 0 = 0}

lemma exists_angle_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  by_cases hb : 0 ≤ b
  · exact ⟨Real.arccos a, Real.cos_arccos ha1 ha2,
      by rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]⟩
  · exact ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2],
      by rw [Real.sin_neg, Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith,
        Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hb), neg_neg]⟩

noncomputable def angleStep (θ : ℝ) (cs : ℝ × ℝ) : ℝ :=
  θ + Real.arcsin (Real.cos θ * cs.2 - Real.sin θ * cs.1)

lemma angleStep_spec {θ : ℝ} {cs : ℝ × ℝ}
    (hunit : cs.1 ^ 2 + cs.2 ^ 2 = 1)
    (hdot : 0 ≤ Real.cos θ * cs.1 + Real.sin θ * cs.2) :
    Real.cos (angleStep θ cs) = cs.1 ∧ Real.sin (angleStep θ cs) = cs.2 := by
  set c := Real.cos θ
  set s := Real.sin θ
  set d := c * cs.2 - s * cs.1
  set p := c * cs.1 + s * cs.2
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hpyth : d ^ 2 + p ^ 2 = 1 := by dsimp [d, p]; nlinarith [hcs, hunit]
  have hsin_a : Real.sin (Real.arcsin d) = d := Real.sin_arcsin (by nlinarith) (by nlinarith)
  have hcos_a : Real.cos (Real.arcsin d) = p := by
    rw [Real.cos_arcsin, show 1 - d ^ 2 = p ^ 2 by linarith, Real.sqrt_sq hdot]
  constructor
  · change Real.cos (θ + Real.arcsin d) = cs.1
    rw [Real.cos_add, hcos_a, hsin_a]
    calc c * p - s * d = (c ^ 2 + s ^ 2) * cs.1 := by dsimp [d, p]; ring
      _ = cs.1 := by rw [hcs, one_mul]
  · change Real.sin (θ + Real.arcsin d) = cs.2
    rw [Real.sin_add, hcos_a, hsin_a]
    calc s * p + c * d = (c ^ 2 + s ^ 2) * cs.2 := by dsimp [d, p]; ring
      _ = cs.2 := by rw [hcs, one_mul]

noncomputable def liftAngleIter {X : Type*} (f : ℕ → X → ℝ × ℝ) (θ0 : ℝ) : ℕ → X → ℝ
  | 0, _ => θ0
  | k + 1, x => angleStep (liftAngleIter f θ0 k x) (f (k + 1) x)

lemma continuous_angleStep {X : Type*} [TopologicalSpace X] {θ : X → ℝ} {cs : X → ℝ × ℝ}
    (hθ : Continuous θ) (hcs : Continuous cs) : Continuous (fun x => angleStep (θ x) (cs x)) :=
  hθ.add (Real.continuous_arcsin.comp
    (((Real.continuous_cos.comp hθ).mul (continuous_snd.comp hcs)).sub
      ((Real.continuous_sin.comp hθ).mul (continuous_fst.comp hcs))))

lemma liftAngle_S2_hemi (cs : S2 → ℝ × ℝ) (hcs_cont : Continuous cs)
    (hcs_unit : ∀ q : S2, (cs q).1 ^ 2 + (cs q).2 ^ 2 = 1)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    ∃ θ : {q : S2 // 0 ≤ sgn * q.1.1 1} → ℝ,
      Continuous θ ∧
      (∀ q, Real.cos (θ q) = (cs q.1).1 ∧ Real.sin (θ q) = (cs q.1).2) := by
  let E := {q : S2 // 0 ≤ sgn * q.1.1 1}
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_coord4 0) continuous_const).isCompact
  have : CompactSpace E := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const
      (continuous_const.mul ((continuous_coord4 1).comp continuous_subtype_val))).isCompact
  let toH : E → {q : S3 // 0 ≤ sgn * q.1 1} := fun q => ⟨q.1.1, q.2⟩
  let γ : E → ℝ → S2 := fun q t =>
    ⟨hemiHomotopy 1 sgn hsgn (toH q) t,
      hemiHomotopy_preserves_zero_coord (by decide) sgn hsgn (toH q) t q.1.2⟩
  have hγ_cont : Continuous (fun z : E × Set.Icc (0 : ℝ) 1 => γ z.1 z.2.1) :=
    Continuous.subtype_mk
      ((continuous_hemiHomotopy 1 sgn hsgn).comp
        (((Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _).comp
          continuous_fst).prodMk continuous_snd)) _
  let F : E → ℝ → ℝ × ℝ := fun q t => cs (γ q t)
  obtain ⟨K, hKpos, hK⟩ := exists_step_count F (hcs_cont.comp hγ_cont) (ε := 1 / 2) (by norm_num)
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  let pole : S2 := ⟨⟨basisVec4 1 sgn, basisVec4_mem_S3 1 hsgn⟩, by simp [basisVec4]⟩
  obtain ⟨θ0, hθ0c, hθ0s⟩ := exists_angle_of_sq_add_sq_eq_one (hcs_unit pole)
  let f : ℕ → E → ℝ × ℝ := fun k q => cs (γ q ((k : ℝ) / (K : ℝ)))
  let Θ := liftAngleIter f θ0
  have hind : ∀ k : ℕ, k ≤ K →
      Continuous (Θ k) ∧
      (∀ q : E, Real.cos (Θ k q) = (f k q).1 ∧ Real.sin (Θ k q) = (f k q).2) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨continuous_const, fun q => by
        simpa [Θ, liftAngleIter, f, γ, pole, hemiHomotopy_zero] using And.intro hθ0c hθ0s⟩
    | succ k ih =>
      obtain ⟨hcont_k, hspec_k⟩ := ih (Nat.le_of_succ_le hk)
      have hmem : ∀ j : ℕ, j ≤ K → ((j : ℝ) / (K : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
        ⟨by positivity, (div_le_one hKr).mpr (Nat.cast_le.mpr hj)⟩
      have hfsucc_cont : Continuous (f (k + 1)) :=
        hcs_cont.comp (hγ_cont.comp (continuous_id.prodMk
          (continuous_const : Continuous (fun _ : E =>
            (⟨((k + 1 : ℕ) : ℝ) / (K : ℝ), hmem (k + 1) hk⟩ : Set.Icc (0 : ℝ) 1)))))
      refine ⟨continuous_angleStep hcont_k hfsucc_cont, fun q => ?_⟩
      have hd := hK q _ _ (hmem (k + 1) hk) (hmem k (Nat.le_of_succ_le hk)) (by
        have hdiff : ((k + 1 : ℕ) : ℝ) / (K : ℝ) - (k : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
          push_cast; ring
        rw [hdiff, abs_of_nonneg (by positivity)])
      have h1 : |(f (k + 1) q).1 - (f k q).1| < 1 / 2 :=
        lt_of_le_of_lt (by simp only [F, f, Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _) hd
      have h2 : |(f (k + 1) q).2 - (f k q).2| < 1 / 2 :=
        lt_of_le_of_lt (by simp only [F, f, Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _) hd
      exact angleStep_spec (hcs_unit (γ q (((k + 1 : ℕ) : ℝ) / (K : ℝ)))) (by
        rw [(hspec_k q).1, (hspec_k q).2]
        nlinarith [hcs_unit (γ q ((k : ℝ) / (K : ℝ))), hcs_unit (γ q (((k + 1 : ℕ) : ℝ) / (K : ℝ))),
          sq_abs ((f (k + 1) q).1 - (f k q).1), sq_abs ((f (k + 1) q).2 - (f k q).2),
          abs_nonneg ((f (k + 1) q).1 - (f k q).1), abs_nonneg ((f (k + 1) q).2 - (f k q).2)])
  obtain ⟨hcontK, hspecK⟩ := hind K le_rfl
  refine ⟨Θ K, hcontK, fun q => ?_⟩
  simpa only [show f K q = cs q.1 by simp [f, γ, div_self hKr.ne', hemiHomotopy_one, toH]] using hspecK q

lemma continuous_glue_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X → ℝ) (hφ : Continuous φ)
    (f1 : {x : X // 0 ≤ φ x} → Y) (f2 : {x : X // φ x ≤ 0} → Y)
    (hf1 : Continuous f1) (hf2 : Continuous f2)
    (heq : ∀ x (h1 : 0 ≤ φ x) (h2 : φ x ≤ 0), f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) :
    Continuous (fun x => if h : 0 ≤ φ x then f1 ⟨x, h⟩ else f2 ⟨x, le_of_not_ge h⟩) := by
  let g : X → Y := fun x => if h : 0 ≤ φ x then f1 ⟨x, h⟩ else f2 ⟨x, le_of_not_ge h⟩
  rw [continuous_iff_isClosed]
  intro s hs
  have hpre : g ⁻¹' s = Subtype.val '' (f1 ⁻¹' s) ∪ Subtype.val '' (f2 ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      by_cases h : 0 ≤ φ x
      · left; exact ⟨⟨x, h⟩, by simpa [g, h] using hx, rfl⟩
      · right; exact ⟨⟨x, le_of_not_ge h⟩, by simpa [g, h] using hx, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · simpa [g, y.2] using hy
      · by_cases h : 0 ≤ φ y.1
        · simpa [g, h, heq y.1 h y.2] using hy
        · simpa [g, h] using hy
  rw [hpre]
  exact ((isClosed_le continuous_const hφ).isClosedEmbedding_subtypeVal.isClosedMap _
      (hs.preimage hf1)).union
    ((isClosed_le hφ continuous_const).isClosedEmbedding_subtypeVal.isClosedMap _
      (hs.preimage hf2))

lemma liftAngle_S2 (cs : S2 → ℝ × ℝ) (hcs_cont : Continuous cs)
    (hcs_unit : ∀ q : S2, (cs q).1 ^ 2 + (cs q).2 ^ 2 = 1) :
    ∃ θ : S2 → ℝ, Continuous θ ∧
      (∀ q : S2, Real.cos (θ q) = (cs q).1 ∧ Real.sin (θ q) = (cs q).2) := by
  obtain ⟨θp, hθpc, hθps⟩ := liftAngle_S2_hemi cs hcs_cont hcs_unit 1 (by norm_num)
  obtain ⟨θm, hθmc, hθms⟩ := liftAngle_S2_hemi cs hcs_cont hcs_unit (-1) (by norm_num)
  let Eq1 := {q : S2 // q.1.1 1 = 0}
  let qBase : Eq1 := ⟨⟨⟨mkVec4 0 0 1 0, mem_S3_of_sq (by simp [norm_sq_mkVec4])⟩, rfl⟩, rfl⟩
  have hEq1_pre : IsPreconnected (Set.univ : Set Eq1) := by
    let φ : ℝ → Eq1 := fun t => ⟨⟨⟨mkVec4 0 0 (Real.cos t) (Real.sin t),
      mem_S3_of_sq (by simp [norm_sq_mkVec4, Real.cos_sq_add_sin_sq])⟩, rfl⟩, rfl⟩
    have hφc : Continuous φ :=
      Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
        ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_pi (fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_const
            · exact Real.continuous_cos
            · exact Real.continuous_sin))) _) _) _
    have hsurj : φ '' Set.univ = Set.univ := by
      ext q
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      have hqnorm := norm_sq_S3 q.1.1
      rw [norm_sq_vec4, q.1.2, q.2] at hqnorm
      obtain ⟨t, htc, hts⟩ := exists_angle_of_sq_add_sq_eq_one (by linarith :
        (q.1.1.1 2) ^ 2 + (q.1.1.1 3) ^ 2 = 1)
      exact ⟨t, by ext i; fin_cases i; exact q.1.2.symm; exact q.2.symm; exact htc; exact hts⟩
    rw [← hsurj]
    exact isPreconnected_univ.image φ hφc.continuousOn
  let toEp : Eq1 → {q : S2 // 0 ≤ (1 : ℝ) * q.1.1 1} := fun q => ⟨q.1, by simp [q.2]⟩
  let toEm : Eq1 → {q : S2 // 0 ≤ (-1 : ℝ) * q.1.1 1} := fun q => ⟨q.1, by simp [q.2]⟩
  let diff : Eq1 → ℝ := fun q => (θp (toEp q) - θm (toEm q)) / (2 * Real.pi)
  have hdiff_cont : Continuous diff :=
    ((hθpc.comp (Continuous.subtype_mk continuous_subtype_val _)).sub
      (hθmc.comp (Continuous.subtype_mk continuous_subtype_val _))).div_const _
  have hdiff_int : ∀ q : Eq1, ∃ m : ℤ, diff q = m := fun q => by
    have hcos_sub : Real.cos (θp (toEp q) - θm (toEm q)) = 1 := by
      rw [Real.cos_sub, (hθps (toEp q)).1, (hθps (toEp q)).2, (hθms (toEm q)).1, (hθms (toEm q)).2]
      nlinarith [hcs_unit q.1]
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hcos_sub
    exact ⟨m, by
      change (θp (toEp q) - θm (toEm q)) / (2 * Real.pi) = m
      rw [← hm]; field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]⟩
  obtain ⟨m, hm⟩ := hdiff_int qBase
  have hdiff_const : ∀ q : Eq1, diff q = m := fun q => by
    by_contra hne
    obtain ⟨k, hk⟩ := hdiff_int q
    have hkm : k ≠ m := fun h => hne (hk.trans (by rw [h]))
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have hle : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      obtain ⟨x, _, hx⟩ := hEq1_pre.intermediate_value₂ (Set.mem_univ q) (Set.mem_univ qBase)
        hdiff_cont.continuousOn (continuousOn_const (c := (m : ℝ) - 1 / 2))
        (by rw [hk]; linarith) (by rw [hm]; linarith)
      obtain ⟨j, hj⟩ := hdiff_int x
      have : (2 * j : ℤ) = 2 * m - 1 := by exact_mod_cast (by linarith : (2 * j : ℝ) = 2 * m - 1)
      omega
    · have hle : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      obtain ⟨x, _, hx⟩ := hEq1_pre.intermediate_value₂ (Set.mem_univ qBase) (Set.mem_univ q)
        hdiff_cont.continuousOn (continuousOn_const (c := (m : ℝ) + 1 / 2))
        (by rw [hm]; linarith) (by rw [hk]; linarith)
      obtain ⟨j, hj⟩ := hdiff_int x
      have : (2 * j : ℤ) = 2 * m + 1 := by exact_mod_cast (by linarith : (2 * j : ℝ) = 2 * m + 1)
      omega
  let f1 : {q : S2 // 0 ≤ q.1.1 1} → ℝ := fun q => θp ⟨q.1, by simp [q.2]⟩
  let f2 : {q : S2 // q.1.1 1 ≤ 0} → ℝ := fun q => θm ⟨q.1, by linarith [q.2]⟩ + m * (2 * Real.pi)
  have heq : ∀ q (h1 : 0 ≤ q.1.1 1) (h2 : q.1.1 1 ≤ 0), f1 ⟨q, h1⟩ = f2 ⟨q, h2⟩ := by
    intro q h1 h2
    have hq0 : q.1.1 1 = 0 := le_antisymm h2 h1
    have hsub := (div_eq_iff (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).mp (hdiff_const ⟨q, hq0⟩)
    dsimp [f1, f2, toEp, toEm] at hsub ⊢; linarith
  let θ : S2 → ℝ := fun q => if h : 0 ≤ q.1.1 1 then f1 ⟨q, h⟩ else f2 ⟨q, le_of_not_ge h⟩
  refine ⟨θ,
    continuous_glue_le (fun q : S2 => q.1.1 1)
      ((continuous_coord4 1).comp continuous_subtype_val) f1 f2
      (hθpc.comp (Continuous.subtype_mk continuous_subtype_val _))
      ((hθmc.comp (Continuous.subtype_mk continuous_subtype_val _)).add continuous_const) heq,
    fun q => ?_⟩
  by_cases h : 0 ≤ q.1.1 1
  · simpa [θ, f1, h] using hθps ⟨q, by simp [h]⟩
  · simp only [θ, f2, h, dite_false, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact hθms ⟨q, by linarith [le_of_not_ge h]⟩

lemma transition_rot_eq {U : Matrix (Fin 9) (Fin 7) ℝ}
    {vp1 vp2 vm1 vm2 : Fin 9 → ℝ}
    (hU : U.transpose * U = 1)
    (hcp : IsCompletion U vp1 vp2) (hcm : IsCompletion U vm1 vm2)
    (hdp : (augment U vp1 vp2).det = 1) (hdm : (augment U vm1 vm2).det = 1) :
    let c := dot9 vm1 vp1
    let s := dot9 vm2 vp1
    c ^ 2 + s ^ 2 = 1 ∧
    (∀ θ : ℝ, Real.cos θ = c → Real.sin θ = s →
      rot1 θ vm1 vm2 = vp1 ∧ rot2 θ vm1 vm2 = vp2) := by
  intro c s
  set c' := dot9 vm1 vp2
  set s' := dot9 vm2 vp2
  let Gm := augment U vm1 vm2
  let Gp := augment U vp1 vp2
  have hGm_mul : Gm * Gm.transpose = 1 := mul_eq_one_comm.mp (augment_orth hU hcm)
  have hbasis : ∀ x : Fin 9 → ℝ, (∀ j : Fin 7, dot9 (col U j) x = 0) →
      x = fun i => dot9 vm1 x * vm1 i + dot9 vm2 x * vm2 i := by
    intro x hx
    ext i
    have hi : x i = ∑ k : Fin 9, (Gm * Gm.transpose) i k * x k := by
      simp [hGm_mul, Matrix.one_apply]
    have hswap : ∑ k : Fin 9, (Gm * Gm.transpose) i k * x k =
        ∑ j : Fin 9, Gm i j * dot9 (fun k => Gm k j) x := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, dot9, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    rw [hi, hswap, Fin.sum_univ_succAbove _ 8, Fin.sum_univ_succAbove _ 7]
    have hsum7 : ∑ r : Fin 7,
        Gm i ((8 : Fin 9).succAbove ((7 : Fin 8).succAbove r)) *
        dot9 (fun k => Gm k ((8 : Fin 9).succAbove ((7 : Fin 8).succAbove r))) x = 0 :=
      Finset.sum_eq_zero (fun r _ => by
        have heq : (8 : Fin 9).succAbove ((7 : Fin 8).succAbove r) = Fin.castAdd 2 r := by
          fin_cases r <;> decide
        have hcol : (fun k => Gm k (Fin.castAdd 2 r)) = col U r := by
          ext k; simp [Gm, augment, col, r.isLt]
        rw [heq, hcol, hx r, mul_zero])
    rw [hsum7, add_zero, show (8 : Fin 9).succAbove 7 = 7 by decide]
    have hg7 : ∀ k, Gm k 7 = vm1 k := fun k => by simp [Gm, augment]
    have hg8 : ∀ k, Gm k 8 = vm2 k := fun k => by simp [Gm, augment]
    simp only [hg7, hg8]; ring
  have hvp1 := hbasis vp1 hcp.orthU1
  have hvp2 := hbasis vp2 hcp.orthU2
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by
    have h := hcp.norm1; conv_lhs at h => rw [hvp1]
    rw [dot9_linComb hcm.norm1 hcm.norm2 hcm.orth12] at h; nlinarith
  have hcs2 : c' ^ 2 + s' ^ 2 = 1 := by
    have h := hcp.norm2; conv_lhs at h => rw [hvp2]
    rw [dot9_linComb hcm.norm1 hcm.norm2 hcm.orth12] at h; nlinarith
  have horth : c * c' + s * s' = 0 := by
    have h := hcp.orth12; conv_lhs at h => rw [hvp1, hvp2]
    rw [dot9_linComb hcm.norm1 hcm.norm2 hcm.orth12] at h; exact h
  let e9 : Fin 7 ⊕ Fin 2 ≃ Fin 9 := finSumFinEquiv.trans (finCongr rfl)
  have hinl : ∀ r : Fin 7, e9 (Sum.inl r) = Fin.castAdd 2 r := fun r => by fin_cases r <;> decide
  have hinr0 : e9 (Sum.inr 0) = 7 := by decide
  have hinr1 : e9 (Sum.inr 1) = 8 := by decide
  have hGm_l : ∀ r k, Gm k (Fin.castAdd 2 r) = col U r k := fun r k => by simp [Gm, augment, r.isLt]
  have hGp_l : ∀ r k, Gp k (Fin.castAdd 2 r) = col U r k := fun r k => by simp [Gp, augment, r.isLt]
  have hGm_7 : ∀ k, Gm k 7 = vm1 k := fun k => by simp [Gm, augment]
  have hGm_8 : ∀ k, Gm k 8 = vm2 k := fun k => by simp [Gm, augment]
  have hGp_7 : ∀ k, Gp k 7 = vp1 k := fun k => by simp [Gp, augment]
  have hGp_8 : ∀ k, Gp k 8 = vp2 k := fun k => by simp [Gp, augment]
  let R2 : Matrix (Fin 2) (Fin 2) ℝ := ![![c, c'], ![s, s']]
  have hblock : Matrix.reindex e9.symm e9.symm (Gm.transpose * Gp) =
      Matrix.fromBlocks (1 : Matrix (Fin 7) (Fin 7) ℝ) 0 0 R2 := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.mul_apply, Matrix.transpose_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simpa only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hinl, hGm_l, hGp_l, dot9] using
          col_orth hU i j
      | inr j =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hinl, hGm_l]
        fin_cases j
        · simpa only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hinr0, hGp_7, dot9] using
            hcp.orthU1 i
        · simpa only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hinr1, hGp_8, dot9] using
            hcp.orthU2 i
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hinl, hGp_l]
        fin_cases i
        · simpa only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hinr0, hGm_7, dot9, dot9_comm]
            using (dot9_comm vm1 (col U j)).trans (hcm.orthU1 j)
        · simpa only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hinr1, hGm_8, dot9, dot9_comm]
            using (dot9_comm vm2 (col U j)).trans (hcm.orthU2 j)
      | inr j =>
        rw [Matrix.fromBlocks_apply₂₂]
        fin_cases i <;> fin_cases j <;>
          simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
            show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
            R2, hinr0, hinr1, hGm_7, hGm_8, hGp_7, hGp_8,
            Matrix.cons_val_zero, Matrix.cons_val_one,
            c, s, c', s', dot9]
  have hdet_eq : c * s' - s * c' = 1 := by
    have h1 : (Matrix.reindex e9.symm e9.symm (Gm.transpose * Gp)).det = 1 := by
      rw [Matrix.det_reindex_self, Matrix.det_mul, Matrix.det_transpose, hdm, hdp, mul_one]
    rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_two] at h1
    simpa [R2, mul_comm] using h1
  have hc'_eq : c' = -s := by nlinarith [sq_nonneg (c' + s), sq_nonneg (s' - c)]
  have hs'_eq : s' = c := by nlinarith [sq_nonneg (c' + s), sq_nonneg (s' - c)]
  refine ⟨hcs1, fun θ hθc hθs => ⟨?_, ?_⟩⟩
  · ext i; unfold rot1; rw [hθc, hθs, congr_fun hvp1 i]
  · ext i; unfold rot2; rw [hθc, hθs, congr_fun hvp2 i]
    change -s * vm1 i + c * vm2 i = c' * vm1 i + s' * vm2 i
    rw [hc'_eq, hs'_eq]

noncomputable def eqProj (q : S3) : S2 :=
  if h : (q.1 0) ^ 2 < 1 then
    let r := Real.sqrt (1 - (q.1 0) ^ 2)
    ⟨⟨mkVec4 0 (q.1 1 / r) (q.1 2 / r) (q.1 3 / r), mem_S3_of_sq (by
      have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hqnorm := norm_sq_S3 q
      rw [norm_sq_vec4] at hqnorm
      rw [norm_sq_mkVec4]; field_simp [hr.ne']
      nlinarith [hqnorm, Real.sq_sqrt (by linarith : 0 ≤ 1 - (q.1 0) ^ 2)])⟩, rfl⟩
  else
    ⟨⟨mkVec4 0 1 0 0, mem_S3_of_sq (by simp [norm_sq_mkVec4])⟩, rfl⟩

lemma eqProj_of_eq_zero {q : S3} (hq : q.1 0 = 0) : eqProj q = ⟨q, hq⟩ := by
  have hlt : (q.1 0) ^ 2 < 1 := by rw [hq]; norm_num
  ext i; simp only [eqProj, hlt, dite_true]; fin_cases i <;> simp [mkVec4, hq]

lemma continuousAt_eqProj {q : S3} (hq : (q.1 0) ^ 2 < 1) : ContinuousAt eqProj q := by
  have hopen : IsOpen {p : S3 | (p.1 0) ^ 2 < 1} :=
    isOpen_lt ((continuous_coord4 0).pow 2) continuous_const
  let raw : S3 → Vec4 := fun p =>
    let r := Real.sqrt (1 - (p.1 0) ^ 2)
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, p.1 1 / r, p.1 2 / r, p.1 3 / r]
  have hraw : ContinuousAt raw q := by
    have hr : ContinuousAt (fun p : S3 => Real.sqrt (1 - (p.1 0) ^ 2)) q :=
      Real.continuous_sqrt.continuousAt.comp
        ((continuous_const.sub ((continuous_coord4 0).pow 2)).continuousAt)
    have hrne : Real.sqrt (1 - (q.1 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    refine (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous.continuousAt.comp ?_
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact continuousAt_const
    · exact (continuous_coord4 1).continuousAt.div hr hrne
    · exact (continuous_coord4 2).continuousAt.div hr hrne
    · exact (continuous_coord4 3).continuousAt.div hr hrne
  have heq : (fun p : S3 => (eqProj p).1.1) =ᶠ[nhds q] raw := by
    filter_upwards [hopen.mem_nhds hq] with p hp; simp [eqProj, hp, raw, mkVec4]
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hraw.congr heq.symm))

/-! ### 6. Main theorem -/

theorem sec2_complete_to_SO9
    (U : A178207Common.S3 → Matrix (Fin 9) (Fin 7) ℝ)
    (hU_cont : Continuous U)
    (hU_orth : ∀ q : A178207Common.S3, (U q).transpose * (U q) = 1) :
    ∃ G : A178207Common.S3 → Matrix (Fin 9) (Fin 9) ℝ,
      Continuous G ∧
      (∀ q : A178207Common.S3, (G q).transpose * (G q) = 1) ∧
      (∀ q : A178207Common.S3, (G q).det = 1) ∧
      (∀ q : A178207Common.S3, A178207Common.first7 (G q) = U q) := by
  obtain ⟨vp1, vp2, hvp1c, hvp2c, hcp, hdp⟩ := extend_hemi U hU_cont hU_orth 1 (by norm_num)
  obtain ⟨vm1, vm2, hvm1c, hvm2c, hcm, hdm⟩ := extend_hemi U hU_cont hU_orth (-1) (by norm_num)
  let cs : S2 → ℝ × ℝ := fun q =>
    (dot9 (vm1 ⟨q.1, by simp [q.2]⟩) (vp1 ⟨q.1, by simp [q.2]⟩),
     dot9 (vm2 ⟨q.1, by simp [q.2]⟩) (vp1 ⟨q.1, by simp [q.2]⟩))
  have hcs_cont : Continuous cs :=
    (continuous_dot9 (hvm1c.comp (Continuous.subtype_mk continuous_subtype_val _))
      (hvp1c.comp (Continuous.subtype_mk continuous_subtype_val _))).prodMk
    (continuous_dot9 (hvm2c.comp (Continuous.subtype_mk continuous_subtype_val _))
      (hvp1c.comp (Continuous.subtype_mk continuous_subtype_val _)))
  have htrans := fun q : S2 => transition_rot_eq (hU_orth q.1)
    (hcp ⟨q.1, by simp [q.2]⟩) (hcm ⟨q.1, by simp [q.2]⟩)
    (hdp ⟨q.1, by simp [q.2]⟩) (hdm ⟨q.1, by simp [q.2]⟩)
  obtain ⟨θ, hθ_cont, hθ_spec⟩ := liftAngle_S2 cs hcs_cont (fun q => (htrans q).1)
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_coord4 0) continuous_const).isCompact
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hθ_cont.continuousOn
  have hMnn : 0 ≤ M :=
    (norm_nonneg (θ ⟨⟨mkVec4 0 1 0 0, mem_S3_of_sq (by simp [norm_sq_mkVec4])⟩, rfl⟩)).trans
      (hM _ (Set.mem_univ _))
  let Dm := {q : S3 // q.1 0 ≤ 0}
  let θt : Dm → ℝ := fun q => if q.1.1 0 = -1 then 0 else (1 + q.1.1 0) * θ (eqProj q.1)
  have hq0_ge : ∀ q : Dm, -1 ≤ q.1.1 0 := fun q => by
    have h := norm_sq_S3 q.1; rw [norm_sq_vec4] at h; nlinarith
  have hc0d : Continuous (fun p : Dm => p.1.1 0) := (continuous_coord4 0).comp continuous_subtype_val
  have hθt_cont : Continuous θt := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hneg1 : q.1.1 0 = -1
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hdist⟩ := (Metric.continuousAt_iff.mp
        (((continuous_const.add hc0d).mul continuous_const : Continuous fun p : Dm => (1 + p.1.1 0) * M).continuousAt)) ε hε
      refine ⟨δ, hδ, fun p hp => ?_⟩
      have hbound : |(1 + p.1.1 0) * M| < ε := by simpa [hneg1, Real.dist_eq] using hdist hp
      have hle : |θt p - 0| ≤ |(1 + p.1.1 0) * M| := by
        rw [sub_zero]
        by_cases hp1 : p.1.1 0 = -1
        · simp [θt, hp1]
        · have h1 : 0 ≤ 1 + p.1.1 0 := by linarith [hq0_ge p]
          simp only [θt, hp1, ↓reduceIte, abs_mul, abs_of_nonneg h1, abs_of_nonneg hMnn]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hM (eqProj p.1) (Set.mem_univ _)) h1
      rw [show θt q = 0 by simp [θt, hneg1], Real.dist_eq]
      exact lt_of_le_of_lt hle hbound
    · have hgt : -1 < q.1.1 0 := lt_of_le_of_ne (hq0_ge q) (Ne.symm hneg1)
      have hcont_rhs : ContinuousAt (fun p : Dm => (1 + p.1.1 0) * θ (eqProj p.1)) q :=
        (continuousAt_const.add hc0d.continuousAt).mul
          (hθ_cont.continuousAt.comp
            ((continuousAt_eqProj (by nlinarith [q.2, hgt])).comp continuous_subtype_val.continuousAt))
      exact hcont_rhs.congr (by
        filter_upwards [(isOpen_ne.preimage hc0d).mem_nhds hneg1] with p hp
        exact (if_neg hp).symm)
  let Gp : {q : S3 // 0 ≤ q.1 0} → Matrix (Fin 9) (Fin 9) ℝ :=
    fun q => augment (U q.1) (vp1 ⟨q.1, by simp [q.2]⟩) (vp2 ⟨q.1, by simp [q.2]⟩)
  let Gm : Dm → Matrix (Fin 9) (Fin 9) ℝ :=
    fun q => augment (U q.1)
      (rot1 (θt q) (vm1 ⟨q.1, by linarith [q.2]⟩) (vm2 ⟨q.1, by linarith [q.2]⟩))
      (rot2 (θt q) (vm1 ⟨q.1, by linarith [q.2]⟩) (vm2 ⟨q.1, by linarith [q.2]⟩))
  have hvm1d := hvm1c.comp (Continuous.subtype_mk continuous_subtype_val (fun q : Dm => by linarith [q.2]))
  have hvm2d := hvm2c.comp (Continuous.subtype_mk continuous_subtype_val (fun q : Dm => by linarith [q.2]))
  have heq : ∀ q (h1 : 0 ≤ q.1 0) (h2 : q.1 0 ≤ 0), Gp ⟨q, h1⟩ = Gm ⟨q, h2⟩ := fun q h1 h2 => by
    have hq0 : q.1 0 = 0 := le_antisymm h2 h1
    have hrot := (htrans ⟨q, hq0⟩).2 (θ ⟨q, hq0⟩) (hθ_spec ⟨q, hq0⟩).1 (hθ_spec ⟨q, hq0⟩).2
    dsimp [Gp, Gm]
    rw [show θt ⟨q, h2⟩ = θ ⟨q, hq0⟩ by simp [θt, hq0, eqProj_of_eq_zero hq0], hrot.1, hrot.2]
  let G : S3 → Matrix (Fin 9) (Fin 9) ℝ :=
    fun q => if h : 0 ≤ q.1 0 then Gp ⟨q, h⟩ else Gm ⟨q, le_of_not_ge h⟩
  refine ⟨G,
    continuous_glue_le (fun q : S3 => q.1 0) (continuous_coord4 0) Gp Gm
      (continuous_augment (hU_cont.comp continuous_subtype_val)
        (hvp1c.comp (Continuous.subtype_mk continuous_subtype_val _))
        (hvp2c.comp (Continuous.subtype_mk continuous_subtype_val _)))
      (continuous_augment (hU_cont.comp continuous_subtype_val)
        (continuous_linComb (Real.continuous_cos.comp hθt_cont) (Real.continuous_sin.comp hθt_cont) hvm1d hvm2d)
        (continuous_linComb (Real.continuous_sin.comp hθt_cont).neg (Real.continuous_cos.comp hθt_cont) hvm1d hvm2d)) heq,
    fun q => by
      by_cases h : 0 ≤ q.1 0
      · simpa [G, Gp, h] using augment_orth (hU_orth q) (hcp ⟨q, by simp [h]⟩)
      · simpa [G, Gm, h] using augment_orth (hU_orth q)
          (isCompletion_rot (hcm ⟨q, by linarith [le_of_not_ge h]⟩) (θt ⟨q, le_of_not_ge h⟩)),
    fun q => by
      by_cases h : 0 ≤ q.1 0
      · simpa [G, Gp, h] using hdp ⟨q, by simp [h]⟩
      · simpa [G, Gm, h] using det_augment_rot (hU_orth q)
          (hcm ⟨q, by linarith [le_of_not_ge h]⟩) (hdm ⟨q, by linarith [le_of_not_ge h]⟩)
          (θt ⟨q, le_of_not_ge h⟩),
    fun q => by by_cases h : 0 ≤ q.1 0 <;> simp [G, Gp, Gm, h, first7_augment]⟩

end A178207Sec2

namespace A178207Sec3

open A178207Common
open scoped Matrix

noncomputable section

/-! ### Part 1: Cl(0, 9) realized on `EuclideanSpace ℝ (Fin 9 → Bool)` -/

abbrev Mask := Fin 9 → Bool
abbrev W := EuclideanSpace ℝ Mask
abbrev Cl09 := W →L[ℝ] W
abbrev Vec9 := EuclideanSpace ℝ (Fin 9)

private lemma cl_mul_neg (a b : Cl09) : a * (-b) = -(a * b) := by ext ψ m; simp
private lemma cl_neg_mul (a b : Cl09) : (-a) * b = -(a * b) := by ext ψ m; simp
private lemma cl_neg_mul_neg (a b : Cl09) : (-a) * (-b) = a * b := by ext ψ m; simp
private lemma cl_mul_one (a : Cl09) : a * 1 = a := by ext ψ m; rfl
private lemma cl_one_mul (a : Cl09) : 1 * a = a := by ext ψ m; rfl
private lemma cl_mul_assoc (a b c : Cl09) : a * b * c = a * (b * c) := by ext ψ m; rfl
private lemma cl_smul_mul (c : ℝ) (a b : Cl09) : (c • a) * b = c • (a * b) := by ext ψ m; simp
private lemma cl_mul_smul (c : ℝ) (a b : Cl09) : a * (c • b) = c • (a * b) := by ext ψ m; simp
private lemma cl_zero_smul (a : Cl09) : (0 : ℝ) • a = 0 := by ext ψ m; simp
private lemma cl_add_smul (r s : ℝ) (a : Cl09) : (r + s) • a = r • a + s • a := by
  ext ψ m; simp [add_mul]
private lemma cl_neg_smul (r : ℝ) (a : Cl09) : (-r) • a = -(r • a) := by ext ψ m; simp
private lemma cl_two_smul (a : Cl09) : (2 : ℝ) • a = a + a := by ext ψ m; simp [two_mul]
private lemma cl_neg_one_smul (a : Cl09) : (-1 : ℝ) • a = -a := by ext ψ m; simp
private lemma continuousOn_subtype_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Prop} {f : Y → X} {s : Set Y} (hf : ContinuousOn f s) (hp : ∀ y, p (f y)) :
    ContinuousOn (fun y => (⟨f y, hp y⟩ : Subtype p)) s :=
  continuousOn_iff_continuous_domRestrict.mpr (Continuous.subtype_mk hf.domRestrict fun y => hp y.1)
private lemma cl_mul_neg_one (a : Cl09) : a * (-1 : Cl09) = -a := by ext ψ m; simp
private lemma cl_neg_one_mul (a : Cl09) : (-1 : Cl09) * a = -a := by ext ψ m; simp
private lemma cl_adj_one : ContinuousLinearMap.adjoint (1 : Cl09) = 1 :=
  ContinuousLinearMap.adjoint_id
private lemma cl_adj_mul (a b : Cl09) :
    ContinuousLinearMap.adjoint (a * b) =
      ContinuousLinearMap.adjoint b * ContinuousLinearMap.adjoint a :=
  ContinuousLinearMap.adjoint_comp a b

def emptyMask : Mask := fun _ => false
def flipMask (i : Fin 9) (m : Mask) : Mask := Function.update m i (!m i)

@[simp] lemma flipMask_apply_self (i : Fin 9) (m : Mask) : flipMask i m i = !m i := by
  simp [flipMask]

lemma flipMask_apply_ne {i j : Fin 9} (h : j ≠ i) (m : Mask) : flipMask i m j = m j := by
  simp [flipMask, h]

@[simp] lemma flipMask_self (i : Fin 9) (m : Mask) : flipMask i (flipMask i m) = m := by
  funext j; by_cases h : j = i <;> [ (subst h; simp [flipMask]); simp [flipMask, h] ]

lemma flipMask_comm (i j : Fin 9) (m : Mask) :
    flipMask i (flipMask j m) = flipMask j (flipMask i m) := by
  by_cases hij : i = j
  · subst hij; rfl
  · funext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [flipMask]

def flipEquiv (i : Fin 9) : Mask ≃ Mask :=
  ⟨flipMask i, flipMask i, flipMask_self i, flipMask_self i⟩

def countLt (i : Fin 9) (m : Mask) : ℕ :=
  (Finset.univ.filter fun j : Fin 9 => j < i ∧ m j = true).card

def countGt (i : Fin 9) (m : Mask) : ℕ :=
  (Finset.univ.filter fun j : Fin 9 => i < j ∧ m j = true).card

def maskCard (m : Mask) : ℕ :=
  (Finset.univ.filter fun j : Fin 9 => m j = true).card

private lemma neg_one_pow_card_flip (p : Fin 9 → Prop) [DecidablePred p]
    (b : Fin 9) (m : Mask) :
    (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin 9 => p j ∧ flipMask b m j = true).card =
      (if p b then -1 else 1) *
        (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin 9 => p j ∧ m j = true).card := by
  set S := Finset.univ.filter fun j : Fin 9 => p j ∧ m j = true
  set T := Finset.univ.filter fun j : Fin 9 => p j ∧ flipMask b m j = true
  by_cases hp : p b
  · rw [if_pos hp]
    cases hb : m b
    · have hT : T = insert b S := by
        ext j; simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hj : j = b <;> [ (subst hj; simp [flipMask, hp, hb]); simp [flipMask, hj] ]
      rw [hT, Finset.card_insert_of_notMem (by simp [S, hb]), pow_succ]; ring
    · have hS : S = insert b T := by
        ext j; simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hj : j = b <;> [ (subst hj; simp [flipMask, hp, hb]); simp [flipMask, hj] ]
      rw [hS, Finset.card_insert_of_notMem (by simp [T, flipMask, hb]), pow_succ]; ring
  · rw [if_neg hp, one_mul]; congr 2; ext j
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = b <;> [ (subst hj; simp [hp]); simp [flipMask, hj] ]

lemma neg_one_pow_countLt_flip (a b : Fin 9) (m : Mask) :
    (-1 : ℝ) ^ countLt a (flipMask b m) = (if b < a then -1 else 1) * (-1 : ℝ) ^ countLt a m :=
  neg_one_pow_card_flip (fun j => j < a) b m

lemma neg_one_pow_countGt_flip (a b : Fin 9) (m : Mask) :
    (-1 : ℝ) ^ countGt a (flipMask b m) = (if a < b then -1 else 1) * (-1 : ℝ) ^ countGt a m :=
  neg_one_pow_card_flip (fun j => a < j) b m

lemma neg_one_pow_maskCard_flip (b : Fin 9) (m : Mask) :
    (-1 : ℝ) ^ maskCard (flipMask b m) = -(-1 : ℝ) ^ maskCard m := by
  unfold maskCard; simpa using neg_one_pow_card_flip (fun _ => True) b m

def sgnL (i : Fin 9) (m : Mask) : ℝ := (-1 : ℝ) ^ countLt i m * (if m i then -1 else 1)
def sgnR (i : Fin 9) (m : Mask) : ℝ := (-1 : ℝ) ^ countGt i m * (if m i then -1 else 1)

lemma sgnL_flip_self (i : Fin 9) (m : Mask) : sgnL i (flipMask i m) = -sgnL i m := by
  simp only [sgnL, neg_one_pow_countLt_flip, lt_irrefl, ite_false, one_mul, flipMask_apply_self]
  cases m i <;> norm_num

lemma sgnL_eq_neg_sgnR_of_even {i : Fin 9} {m : Mask} (hmi : m i = true)
    (heven : Even (maskCard m)) : sgnL i m = -sgnR i m := by
  have hpart : maskCard m = countLt i m + countGt i m + 1 := by
    have h1 : (Finset.univ.filter fun j : Fin 9 => m j = true) =
        insert i ((Finset.univ.filter fun j : Fin 9 => j < i ∧ m j = true) ∪
                  (Finset.univ.filter fun j : Fin 9 => i < j ∧ m j = true)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union]
      constructor
      · intro hmj; rcases lt_trichotomy j i with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hlt, hmj⟩)
        · exact Or.inl heq
        · exact Or.inr (Or.inr ⟨hgt, hmj⟩)
      · rintro (rfl | ⟨_, hmj⟩ | ⟨_, hmj⟩) <;> assumption
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin 9 => j < i ∧ m j = true)
        (Finset.univ.filter fun j : Fin 9 => i < j ∧ m j = true) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact absurd (lt_trans h1.1 h2.1) (lt_irrefl j)
    unfold maskCard countLt countGt
    rw [h1, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint hdisj]
  have hpow : (-1 : ℝ) ^ countLt i m * (-1 : ℝ) ^ countGt i m = -1 := by
    obtain ⟨k, hk⟩ := heven
    rw [← pow_add, show countLt i m + countGt i m = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hsq : (-1 : ℝ) ^ countGt i m * (-1 : ℝ) ^ countGt i m = 1 := by
    rw [← mul_pow]; norm_num
  have hlt_eq : (-1 : ℝ) ^ countLt i m = -(-1 : ℝ) ^ countGt i m := by
    calc (-1 : ℝ) ^ countLt i m
        = (-1 : ℝ) ^ countLt i m * ((-1 : ℝ) ^ countGt i m * (-1 : ℝ) ^ countGt i m) := by
            rw [hsq, mul_one]
      _ = ((-1 : ℝ) ^ countLt i m * (-1 : ℝ) ^ countGt i m) * (-1 : ℝ) ^ countGt i m := by ring
      _ = -(-1 : ℝ) ^ countGt i m := by rw [hpow]; ring
  simp only [sgnL, sgnR, hlt_eq]; ring

def delta (m0 : Mask) : W := WithLp.toLp 2 (fun m => if m = m0 then (1 : ℝ) else 0)
def pair78 : Mask := flipMask 7 (flipMask 8 emptyMask)

lemma emptyMask_ne_pair78 : emptyMask ≠ pair78 := by
  intro h; have := congrFun h 7; simp [pair78, flipMask, emptyMask] at this

@[simp] lemma delta_apply (m0 m : Mask) : delta m0 m = if m = m0 then 1 else 0 := rfl

lemma norm_delta (m0 : Mask) : ‖delta m0‖ = 1 := by
  have hsq : ‖delta m0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [delta]
  nlinarith [norm_nonneg (delta m0)]

lemma inner_delta (m0 : Mask) (ψ : W) : inner ℝ (delta m0) ψ = ψ m0 := by
  rw [PiLp.inner_apply]; simp [delta]

lemma eq_zero_of_delta_eq_zero (x : Cl09) (h : ∀ m : Mask, x (delta m) = 0) : x = 0 := by
  ext ψ m
  have hψ : ψ = ∑ m0 : Mask, ψ m0 • delta m0 := by ext m1; simp [delta]
  rw [hψ, map_sum]; simp [map_smul, h]

def mkFlipOp (sgn : Fin 9 → Mask → ℝ) (i : Fin 9) : Cl09 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (fun m => sgn i (flipMask i m) * ψ (flipMask i m))
      map_add' := fun ψ φ => by ext m; simp [mul_add]
      map_smul' := fun c ψ => by ext m; simp [mul_left_comm] }

def L (i : Fin 9) : Cl09 := mkFlipOp sgnL i
def R (i : Fin 9) : Cl09 := mkFlipOp sgnR i
def omega : Cl09 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (fun m => (-1 : ℝ) ^ maskCard m * ψ m)
      map_add' := fun ψ φ => by ext m; simp [mul_add]
      map_smul' := fun c ψ => by ext m; simp [mul_left_comm] }

@[simp] lemma L_apply (i : Fin 9) (ψ : W) (m : Mask) :
    (L i ψ) m = sgnL i (flipMask i m) * ψ (flipMask i m) := rfl
@[simp] lemma R_apply (i : Fin 9) (ψ : W) (m : Mask) :
    (R i ψ) m = sgnR i (flipMask i m) * ψ (flipMask i m) := rfl
@[simp] lemma omega_apply (ψ : W) (m : Mask) :
    (omega ψ) m = (-1 : ℝ) ^ maskCard m * ψ m := rfl

lemma L_delta (i : Fin 9) (m0 : Mask) : L i (delta m0) = sgnL i m0 • delta (flipMask i m0) := by
  ext m; simp only [L_apply, delta_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : flipMask i m = m0
  · simp [show m = flipMask i m0 by rw [← h, flipMask_self]]
  · simp [h, show m ≠ flipMask i m0 from fun hm => h (by rw [hm, flipMask_self])]

lemma R_delta (i : Fin 9) (m0 : Mask) : R i (delta m0) = sgnR i m0 • delta (flipMask i m0) := by
  ext m; simp only [R_apply, delta_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : flipMask i m = m0
  · simp [show m = flipMask i m0 by rw [← h, flipMask_self]]
  · simp [h, show m ≠ flipMask i m0 from fun hm => h (by rw [hm, flipMask_self])]

lemma sgnL_empty (i : Fin 9) : sgnL i emptyMask = 1 := by simp [sgnL, countLt, emptyMask]
lemma sgnR_empty (i : Fin 9) : sgnR i emptyMask = 1 := by simp [sgnR, countGt, emptyMask]

lemma L_delta_empty_eq_R (i : Fin 9) : L i (delta emptyMask) = R i (delta emptyMask) := by
  rw [L_delta, R_delta, sgnL_empty, sgnR_empty]

lemma L_mul_self (i : Fin 9) : L i * L i = -1 := by
  ext ψ m; change (L i (L i ψ)) m = -ψ m
  simp only [L_apply, flipMask_self, ← mul_assoc, sgnL_flip_self]
  have hsq : sgnL i m * sgnL i m = 1 := by
    have h1 : (-1 : ℝ) ^ countLt i m * (-1 : ℝ) ^ countLt i m = 1 := by rw [← mul_pow]; norm_num
    simp only [sgnL]; cases m i <;> simp [h1]
  rw [neg_mul, hsq]; simp

lemma L_mul_L_of_ne {i j : Fin 9} (hij : i ≠ j) : L i * L j = -(L j * L i) := by
  ext ψ m; change (L i (L j ψ)) m = -((L j (L i ψ)) m)
  simp only [L_apply]
  have h1 : sgnL i (flipMask i m) * sgnL j (flipMask j (flipMask i m)) =
      -(sgnL j (flipMask j m) * sgnL i (flipMask i (flipMask j m))) := by
    simp only [sgnL, flipMask_comm j i m, neg_one_pow_countLt_flip,
      flipMask_apply_ne hij, flipMask_apply_ne hij.symm, flipMask_apply_self]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le)]; ring
    · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt]; ring
  rw [← mul_assoc, ← mul_assoc, h1, neg_mul, flipMask_comm i j m]

lemma L_mul_R (i j : Fin 9) : L i * R j = R j * L i := by
  ext ψ m; change (L i (R j ψ)) m = (R j (L i ψ)) m
  simp only [L_apply, R_apply]
  have h1 : sgnL i (flipMask i m) * sgnR j (flipMask j (flipMask i m)) =
      sgnR j (flipMask j m) * sgnL i (flipMask i (flipMask j m)) := by
    by_cases hij : i = j
    · subst hij
      simp only [sgnL, sgnR, flipMask_self, neg_one_pow_countLt_flip, neg_one_pow_countGt_flip,
        lt_irrefl, ite_false, one_mul, flipMask_apply_self]
      cases m i <;> ring
    · simp only [sgnL, sgnR, flipMask_comm j i m, neg_one_pow_countLt_flip,
        neg_one_pow_countGt_flip, flipMask_apply_ne hij, flipMask_apply_ne (Ne.symm hij),
        flipMask_apply_self]
      ring
  rw [← mul_assoc, ← mul_assoc, h1, flipMask_comm i j m]

lemma omega_mul_L (i : Fin 9) : omega * L i = -(L i * omega) := by
  ext ψ m; change (omega (L i ψ)) m = -((L i (omega ψ)) m)
  simp only [omega_apply, L_apply, neg_one_pow_maskCard_flip]; ring

lemma L_adjoint (i : Fin 9) : ContinuousLinearMap.adjoint (L i) = -L i := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ψ φ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change ∑ m : Mask, φ m * (-(L i ψ) m) = ∑ m : Mask, (L i φ) m * ψ m
  rw [← Equiv.sum_comp (flipEquiv i)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [flipEquiv, Equiv.coe_fn_mk, L_apply, flipMask_self, sgnL_flip_self]; ring

lemma L78_delta_empty : (L 7 * L 8) (delta emptyMask) = delta pair78 := by
  change L 7 (L 8 (delta emptyMask)) = delta pair78
  rw [L_delta, map_smul, L_delta, sgnL_empty, one_smul]
  have hc : countLt 7 (flipMask 8 emptyMask) = 0 := by
    simp only [countLt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hj, hmj⟩
    have hne : j ≠ 8 := ne_of_lt (lt_trans hj (by decide : (7 : Fin 9) < 8))
    simp [flipMask, hne, emptyMask] at hmj
  have h2 : sgnL 7 (flipMask 8 emptyMask) = 1 := by
    unfold sgnL; rw [hc, flipMask_apply_ne (by decide : (7 : Fin 9) ≠ 8)]; simp [emptyMask]
  rw [h2, one_smul]; rfl

lemma L78_sq : (L 7 * L 8) * (L 7 * L 8) = -1 := by
  calc (L 7 * L 8) * (L 7 * L 8)
      = L 7 * ((L 8 * L 7) * L 8) := by simp only [cl_mul_assoc]
    _ = L 7 * (-(L 7 * L 8) * L 8) := by rw [L_mul_L_of_ne (by decide)]
    _ = -((L 7 * L 7) * (L 8 * L 8)) := by simp only [cl_neg_mul, cl_mul_neg, cl_mul_assoc]
    _ = -1 := by rw [L_mul_self, L_mul_self, cl_neg_mul_neg, cl_one_mul]

/-- Standard basis vector `e_i ∈ ℝ^9`. -/
def e9 (i : Fin 9) : Vec9 := WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0)
@[simp] lemma e9_apply (i j : Fin 9) : e9 i j = if j = i then 1 else 0 := rfl

lemma norm_e9 (i : Fin 9) : ‖e9 i‖ = 1 := by
  have hsq : ‖e9 i‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e9]
  nlinarith [norm_nonneg (e9 i)]

/-- Clifford vector embedding `ι(v) = ∑_i v_i L_i`. -/
def vecEmbed (v : Vec9) : Cl09 := ∑ i : Fin 9, v i • L i

lemma vecEmbed_e9 (i : Fin 9) : vecEmbed (e9 i) = L i := by
  unfold vecEmbed; rw [Finset.sum_eq_single i]
  · simp [e9]
  · intro j _ hji; simp [e9, hji]; exact cl_zero_smul _
  · simp

lemma vecEmbed_add (u v : Vec9) : vecEmbed (u + v) = vecEmbed u + vecEmbed v := by
  simp only [vecEmbed, PiLp.add_apply]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cl_add_smul _ _ _

lemma vecEmbed_smul (c : ℝ) (v : Vec9) : vecEmbed (c • v) = c • vecEmbed v := by
  simp only [vecEmbed, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

lemma vecEmbed_neg (v : Vec9) : vecEmbed (-v) = -vecEmbed v := by
  simp only [vecEmbed, PiLp.neg_apply]; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => cl_neg_smul _ _

lemma read_vecEmbed (a : Vec9) (i : Fin 9) :
    (vecEmbed a (delta emptyMask)) (flipMask i emptyMask) = a i := by
  unfold vecEmbed
  rw [sum_apply]
  have hLk : ∀ k : Fin 9, (L k (delta emptyMask)) (flipMask i emptyMask) =
      if k = i then 1 else 0 := by
    intro k; rw [L_delta, sgnL_empty, one_smul, delta_apply]
    by_cases hki : k = i
    · subst hki; simp
    · have hne : flipMask i emptyMask ≠ flipMask k emptyMask := fun h => by
        have := congrFun h i; simp [flipMask, emptyMask, Ne.symm hki] at this
      simp [hki, hne]
  have hsum : (∑ k : Fin 9, (a k • L k) (delta emptyMask)) (flipMask i emptyMask) =
      ∑ k : Fin 9, a k * (L k (delta emptyMask)) (flipMask i emptyMask) := by
    change (WithLp.ofLp (∑ k : Fin 9, a k • (L k (delta emptyMask)))) (flipMask i emptyMask) = _
    simp
  rw [hsum]; simp [hLk]

lemma vecEmbed_continuous : Continuous vecEmbed :=
  continuous_finsetSum _ fun i _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin 9 => ℝ) i).smul continuous_const

lemma vecEmbed_adjoint (v : Vec9) : ContinuousLinearMap.adjoint (vecEmbed v) = -vecEmbed v := by
  simp [vecEmbed, map_sum, map_smul, L_adjoint, Finset.sum_neg_distrib]

lemma vecEmbed_mul_add (u v : Vec9) :
    vecEmbed u * vecEmbed v + vecEmbed v * vecEmbed u = (-2 * inner ℝ u v) • (1 : Cl09) := by
  simp only [vecEmbed, Finset.sum_mul, Finset.mul_sum]
  have hswap : ∑ x : Fin 9, ∑ i : Fin 9, (v i • L i) * (u x • L x) =
      ∑ x : Fin 9, ∑ i : Fin 9, (u i • L x) * (v x • L i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [cl_smul_mul, cl_mul_smul, smul_smul, mul_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  have hterm : ∀ x i : Fin 9,
      (u i • L i) * (v x • L x) + (u i • L x) * (v x • L i) =
        if i = x then (-2 * (v x * u i)) • (1 : Cl09) else 0 := by
    intro x i; by_cases hix : i = x
    · subst hix
      simp only [ite_true, cl_smul_mul, cl_mul_smul, smul_smul, L_mul_self, smul_neg]
      ext ψ m; simp; ring
    · rw [if_neg hix]; simp only [cl_smul_mul, cl_mul_smul, smul_smul, L_mul_L_of_ne hix,
        smul_neg, neg_add_cancel]
  simp_rw [← Finset.sum_add_distrib, hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_smul]
  rw [PiLp.inner_apply, Finset.mul_sum]; congr 1

lemma vecEmbed_mul_self (v : Vec9) : vecEmbed v * vecEmbed v = (-(‖v‖ ^ 2)) • (1 : Cl09) := by
  have h := vecEmbed_mul_add v v
  rw [real_inner_self_eq_norm_sq] at h
  have h3 := congrArg (fun x : Cl09 => ((1 : ℝ) / 2) • x)
    (show (2 : ℝ) • (vecEmbed v * vecEmbed v) = (-2 * ‖v‖ ^ 2) • (1 : Cl09) by
      rw [cl_two_smul]; exact h)
  simp only [smul_smul] at h3
  rw [show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_smul,
    show (1 : ℝ) / 2 * (-2 * ‖v‖ ^ 2) = -(‖v‖ ^ 2) by ring] at h3
  exact h3

lemma vecEmbed_isometry {u : Vec9} (hu : ‖u‖ = 1) (ψ : W) : ‖vecEmbed u ψ‖ = ‖ψ‖ := by
  have hsq : ‖vecEmbed u ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← ContinuousLinearMap.adjoint_inner_right, vecEmbed_adjoint]
    change inner ℝ ψ ((-(vecEmbed u * vecEmbed u)) ψ) = inner ℝ ψ ψ
    rw [vecEmbed_mul_self, hu]; simp
  nlinarith [norm_nonneg (vecEmbed u ψ), norm_nonneg ψ]

def reflVec (u w : Vec9) : Vec9 := w - (2 * inner ℝ u w) • u

lemma vecEmbed_conj_unit {u : Vec9} (hu : ‖u‖ = 1) (w : Vec9) :
    vecEmbed u * vecEmbed w * ContinuousLinearMap.adjoint (vecEmbed u) =
      -vecEmbed (reflVec u w) := by
  rw [vecEmbed_adjoint]
  have hanti : vecEmbed u * vecEmbed w =
      (-2 * inner ℝ u w) • (1 : Cl09) - vecEmbed w * vecEmbed u :=
    eq_sub_of_add_eq (vecEmbed_mul_add u w)
  have hu2 : vecEmbed u * vecEmbed u = -(1 : Cl09) := by
    rw [vecEmbed_mul_self, hu, one_pow, cl_neg_one_smul]
  calc vecEmbed u * vecEmbed w * (-vecEmbed u)
      = -(((-2 * inner ℝ u w) • (1 : Cl09) - vecEmbed w * vecEmbed u) * vecEmbed u) := by
          rw [hanti, cl_mul_neg]
    _ = -((-2 * inner ℝ u w) • vecEmbed u - vecEmbed w * (vecEmbed u * vecEmbed u)) := by
          rw [sub_mul, cl_smul_mul, cl_one_mul, cl_mul_assoc]
    _ = -((-2 * inner ℝ u w) • vecEmbed u + vecEmbed w) := by
          rw [hu2, cl_mul_neg_one, sub_neg_eq_add]
    _ = -(vecEmbed w - (2 * inner ℝ u w) • vecEmbed u) := by
          congr 1; rw [show -2 * inner ℝ u w = -(2 * inner ℝ u w) by ring,
            add_comm, sub_eq_add_neg, cl_neg_smul]
    _ = -vecEmbed (reflVec u w) := by
          congr 1; unfold reflVec
          rw [show w - (2 * inner ℝ u w) • u = w + -((2 * inner ℝ u w) • u) from sub_eq_add_neg _ _,
            vecEmbed_add, vecEmbed_neg, vecEmbed_smul, ← sub_eq_add_neg]

lemma reflVec_norm {u : Vec9} (hu : ‖u‖ = 1) (w : Vec9) : ‖reflVec u w‖ = ‖w‖ := by
  have hsq : ‖reflVec u w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [reflVec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    rw [real_inner_comm w u]; ring
  nlinarith [norm_nonneg (reflVec u w), norm_nonneg w]

lemma reflVec_self {u : Vec9} (hu : ‖u‖ = 1) : reflVec u u = -u := by
  rw [reflVec, real_inner_self_eq_norm_sq, hu]; simp; module

lemma reflVec_orth {u w : Vec9} (h : inner ℝ u w = 0) : reflVec u w = w := by simp [reflVec, h]

def reflMat (u : Vec9) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => (1 : Matrix (Fin 9) (Fin 9) ℝ) i j - 2 * u i * u j

lemma reflMat_mulVec (u w : Vec9) :
    WithLp.toLp 2 (reflMat u *ᵥ WithLp.ofLp w) = reflVec u w := by
  ext i
  change ∑ j : Fin 9, ((1 : Matrix (Fin 9) (Fin 9) ℝ) i j - 2 * u i * u j) * w j =
    w i - 2 * inner ℝ u w * u i
  rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1; refine Finset.sum_congr rfl fun j _ => by simp [RCLike.inner_apply]; ring

lemma reflMat_transpose (u : Vec9) : (reflMat u).transpose = reflMat u := by
  ext i j; simp [reflMat, Matrix.one_apply, eq_comm]; ring

lemma reflMat_orth {u : Vec9} (hu : ‖u‖ = 1) : (reflMat u).transpose * reflMat u = 1 := by
  rw [reflMat_transpose]; ext i j
  change ∑ k : Fin 9, ((1 : Matrix (Fin 9) (Fin 9) ℝ) i k - 2 * u i * u k) *
      ((1 : Matrix (Fin 9) (Fin 9) ℝ) k j - 2 * u k * u j) = (1 : Matrix (Fin 9) (Fin 9) ℝ) i j
  have hnorm : ∑ k : Fin 9, u k * u k = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    convert hsq using 1; refine Finset.sum_congr rfl fun k _ => by simp [sq, Real.norm_eq_abs]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, mul_ite,
    one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hs : ∑ k : Fin 9, 2 * u i * u k * (2 * u k * u j) = 4 * u i * u j := by
    calc ∑ k : Fin 9, 2 * u i * u k * (2 * u k * u j)
        = (4 * u i * u j) * ∑ k : Fin 9, u k * u k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = 4 * u i * u j := by rw [hnorm, mul_one]
  rw [hs]; ring

lemma reflMat_det {u : Vec9} (hu : ‖u‖ = 1) : (reflMat u).det = -1 := by
  have hdiag : (reflMat (e9 0)).det = -1 := by
    have hd : reflMat (e9 0) = Matrix.diagonal (fun i : Fin 9 => if i = 0 then (-1 : ℝ) else 1) := by
      ext i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [reflMat, e9, Matrix.one_apply, Matrix.diagonal, hi, hj]
      · norm_num
      · simp [Ne.symm hj]
    rw [hd, Matrix.det_diagonal]; simp
  by_cases h0 : u = e9 0
  · rw [h0, hdiag]
  · by_cases hm : u = -e9 0
    · rw [hm, show reflMat (-e9 0) = reflMat (e9 0) by
        ext i j; simp only [reflMat, PiLp.neg_apply]; ring, hdiag]
    · set w := (‖u - e9 0‖)⁻¹ • (u - e9 0)
      have hpos : 0 < ‖u - e9 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hrefl : reflVec w u = e9 0 := by
        have hsq : ‖u - e9 0‖ ^ 2 = 2 * (1 - inner ℝ (e9 0) u) := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu, norm_e9,
            one_pow]
          rw [real_inner_comm u (e9 0)]; ring
        have hcoef : 2 * inner ℝ w u * (‖u - e9 0‖)⁻¹ = 1 := by
          simp only [w, inner_smul_left, inner_sub_left, conj_trivial,
            real_inner_self_eq_norm_sq, hu, one_pow]
          field_simp [hpos.ne']; linarith
        calc reflVec w u = u - (2 * inner ℝ w u * (‖u - e9 0‖)⁻¹) • (u - e9 0) := by
                simp [reflVec, w, smul_smul]
          _ = e9 0 := by rw [hcoef, one_smul]; abel
      have hconj : reflMat w * reflMat u * reflMat w = reflMat (e9 0) := by
        ext i j
        have hvec : reflVec w (reflVec u (reflVec w (e9 j))) = reflVec (e9 0) (e9 j) := by
          have h1 : reflVec w (reflVec w (e9 j)) = e9 j := by
            simp only [reflVec, inner_sub_right, inner_smul_right,
              real_inner_self_eq_norm_sq, hw, one_pow, mul_one]; module
          have h2 : inner ℝ (reflVec w u) (e9 j) = inner ℝ u (reflVec w (e9 j)) := by
            simp only [reflVec, inner_sub_left, inner_sub_right, inner_smul_left,
              inner_smul_right, conj_trivial]; rw [real_inner_comm w u]; ring
          calc reflVec w (reflVec u (reflVec w (e9 j)))
              = reflVec w (reflVec w (e9 j)) - (2 * inner ℝ u (reflVec w (e9 j))) • reflVec w u := by
                  simp only [reflVec, inner_sub_right, inner_smul_right,
                    real_inner_self_eq_norm_sq, hw, one_pow, mul_one]; module
            _ = reflVec (e9 0) (e9 j) := by rw [h1, ← h2, hrefl]; rfl
        have hm1 : WithLp.toLp 2 ((reflMat w * reflMat u * reflMat w) *ᵥ WithLp.ofLp (e9 j)) =
            reflVec w (reflVec u (reflVec w (e9 j))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← reflMat_mulVec, ← reflMat_mulVec,
            ← reflMat_mulVec]
        have hL := congrFun (congrArg WithLp.ofLp (hm1.trans hvec)) i
        have hR := congrFun (congrArg WithLp.ofLp (reflMat_mulVec (e9 0) (e9 j))) i
        have hej : ∀ M : Matrix (Fin 9) (Fin 9) ℝ, (M *ᵥ WithLp.ofLp (e9 j)) i = M i j :=
          fun M => by simp [Matrix.mulVec, dotProduct, e9]
        exact (hej _).symm.trans (hL.trans (hR.symm.trans (hej _)))
      have hdet := congrArg Matrix.det hconj
      simp only [Matrix.det_mul, hdiag] at hdet
      have hwdet : (reflMat w).det * (reflMat w).det = 1 := by
        have ho := congrArg Matrix.det (reflMat_orth hw)
        rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at ho
      nlinarith

/-! ### Part 2: `SO9`, `Spin9`, covering map `ρ : Spin9 →* SO9`, and local section -/

abbrev SO9 := {M : Matrix (Fin 9) (Fin 9) ℝ // M.transpose * M = 1 ∧ M.det = 1}

instance : Group SO9 where
  one := ⟨1, by simp, by simp⟩
  mul A B := ⟨A.1 * B.1, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1.transpose, A.2.1,
      Matrix.one_mul, B.2.1],
    by rw [Matrix.det_mul, A.2.2, B.2.2, one_mul]⟩
  inv A := ⟨A.1.transpose, by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp A.2.1,
    by rw [Matrix.det_transpose, A.2.2]⟩
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)
  inv_mul_cancel A := Subtype.ext A.2.1

private lemma cont_so9_entry (i j : Fin 9) : Continuous (fun M : SO9 => M.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous fun M : SO9 => M.1))

instance : ContinuousMul SO9 := by
  refine ⟨Continuous.subtype_mk (f := fun p : SO9 × SO9 => p.1.1 * p.2.1)
    (continuous_pi fun i => continuous_pi fun j => ?_) _⟩
  simp_rw [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ =>
    ((cont_so9_entry i k).comp continuous_fst).mul ((cont_so9_entry k j).comp continuous_snd)

instance : ContinuousInv SO9 :=
  ⟨Continuous.subtype_mk (f := fun a : SO9 => a.1.transpose)
    (continuous_pi fun i => continuous_pi fun j => cont_so9_entry j i) _⟩

def spin9Gen : Set Cl09 :=
  {x : Cl09 | ∃ u v : Vec9, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ x = vecEmbed u * vecEmbed v}

def spin9Submonoid : Submonoid Cl09 := Submonoid.closure spin9Gen

def rhoMat (x : Cl09) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => ((x * L j * ContinuousLinearMap.adjoint x) (delta emptyMask)) (flipMask i emptyMask)

lemma rhoMat_continuous : Continuous rhoMat :=
  continuous_pi fun i => continuous_pi fun _j =>
    (PiLp.continuous_apply 2 (fun _ : Mask => ℝ) (flipMask i emptyMask)).comp
      ((ContinuousLinearMap.apply ℝ W (delta emptyMask)).continuous.comp
        ((continuous_id.mul continuous_const).mul ContinuousLinearMap.adjoint.continuous))

lemma rhoMat_eq_of_conj (x : Cl09) (M : Matrix (Fin 9) (Fin 9) ℝ)
    (h : ∀ v : Vec9, x * vecEmbed v * ContinuousLinearMap.adjoint x =
      vecEmbed (WithLp.toLp 2 (M *ᵥ WithLp.ofLp v))) : rhoMat x = M := by
  ext i j
  have hj := h (e9 j); rw [vecEmbed_e9] at hj
  change ((x * L j * ContinuousLinearMap.adjoint x) (delta emptyMask)) (flipMask i emptyMask) = M i j
  rw [hj, read_vecEmbed]; simp [Matrix.mulVec, dotProduct, e9]

lemma spin9_props (x : Cl09) (hx : x ∈ spin9Submonoid) :
    (∀ i : Fin 9, x * R i = R i * x) ∧
    (omega * x = x * omega) ∧
    (∀ ψ : W, ‖x ψ‖ = ‖ψ‖) ∧
    (ContinuousLinearMap.adjoint x ∈ spin9Submonoid) ∧
    (x * ContinuousLinearMap.adjoint x = 1) ∧
    (ContinuousLinearMap.adjoint x * x = 1) ∧
    (∃ M : SO9, ∀ v : Vec9, x * vecEmbed v * ContinuousLinearMap.adjoint x =
      vecEmbed (WithLp.toLp 2 (M.1 *ᵥ WithLp.ofLp v))) := by
  refine Submonoid.closure_induction ?_ ?_ ?_ hx
  · rintro y ⟨u, v, hu, hv, rfl⟩
    have hcomm_vec : ∀ w : Vec9, ∀ i : Fin 9, vecEmbed w * R i = R i * vecEmbed w := by
      intro w i; simp only [vecEmbed, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [cl_smul_mul, cl_mul_smul, L_mul_R]
    have homega_vec : ∀ w : Vec9, omega * vecEmbed w = -(vecEmbed w * omega) := by
      intro w; simp only [vecEmbed, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [cl_smul_mul, cl_mul_smul, omega_mul_L, smul_neg]
    have hadj : ContinuousLinearMap.adjoint (vecEmbed u * vecEmbed v) =
        vecEmbed v * vecEmbed u := by
      rw [cl_adj_mul, vecEmbed_adjoint, vecEmbed_adjoint, cl_neg_mul_neg]
    have hu2 : vecEmbed u * vecEmbed u = -1 := by rw [vecEmbed_mul_self, hu, one_pow, cl_neg_one_smul]
    have hv2 : vecEmbed v * vecEmbed v = -1 := by rw [vecEmbed_mul_self, hv, one_pow, cl_neg_one_smul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rw [cl_mul_assoc, hcomm_vec v i, ← cl_mul_assoc, hcomm_vec u i, cl_mul_assoc]
    · rw [← cl_mul_assoc, homega_vec u, cl_neg_mul, cl_mul_assoc, homega_vec v, cl_mul_neg,
        neg_neg, ← cl_mul_assoc]
    · intro ψ; change ‖vecEmbed u (vecEmbed v ψ)‖ = ‖ψ‖
      rw [vecEmbed_isometry hu, vecEmbed_isometry hv]
    · rw [hadj]; exact Submonoid.subset_closure ⟨v, u, hv, hu, rfl⟩
    · rw [hadj, cl_mul_assoc, ← cl_mul_assoc (vecEmbed v), hv2, cl_neg_one_mul, cl_mul_neg, hu2,
        neg_neg]
    · rw [hadj, cl_mul_assoc, ← cl_mul_assoc (vecEmbed u), hu2, cl_neg_one_mul, cl_mul_neg, hv2,
        neg_neg]
    · refine ⟨⟨reflMat u * reflMat v, by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat u).transpose,
            reflMat_orth hu, Matrix.one_mul, reflMat_orth hv],
          by rw [Matrix.det_mul, reflMat_det hu, reflMat_det hv]; norm_num⟩, fun w => ?_⟩
      rw [hadj]
      calc vecEmbed u * vecEmbed v * vecEmbed w * (vecEmbed v * vecEmbed u)
          = vecEmbed u * (vecEmbed v * vecEmbed w * (-ContinuousLinearMap.adjoint (vecEmbed v))) *
              (-ContinuousLinearMap.adjoint (vecEmbed u)) := by
              rw [vecEmbed_adjoint, vecEmbed_adjoint]; simp only [neg_neg, cl_mul_assoc]
        _ = vecEmbed u * (vecEmbed v * vecEmbed w * ContinuousLinearMap.adjoint (vecEmbed v)) *
              ContinuousLinearMap.adjoint (vecEmbed u) := by
              simp only [cl_mul_neg, cl_neg_mul, neg_neg]
        _ = -(vecEmbed u * vecEmbed (reflVec v w) * ContinuousLinearMap.adjoint (vecEmbed u)) := by
              rw [vecEmbed_conj_unit hv, cl_mul_neg, cl_neg_mul]
        _ = vecEmbed (WithLp.toLp 2 ((reflMat u * reflMat v) *ᵥ WithLp.ofLp w)) := by
              rw [vecEmbed_conj_unit hu, neg_neg, ← Matrix.mulVec_mulVec, ← reflMat_mulVec,
                ← reflMat_mulVec]
  · refine ⟨fun _ => by rw [cl_one_mul, cl_mul_one], by rw [cl_one_mul, cl_mul_one],
      fun _ => rfl, by rw [cl_adj_one]; exact spin9Submonoid.one_mem,
      by rw [cl_adj_one, cl_one_mul], by rw [cl_adj_one, cl_one_mul],
      ⟨1, fun v => by rw [cl_adj_one, cl_one_mul, cl_mul_one]; change vecEmbed v = vecEmbed (WithLp.toLp 2 ((1 : Matrix (Fin 9) (Fin 9) ℝ) *ᵥ _)); rw [Matrix.one_mulVec]⟩⟩
  · rintro a b _ _ ha hb
    obtain ⟨haR, haO, haN, haA, haAA, haAA', ⟨Ma, hMa⟩⟩ := ha
    obtain ⟨hbR, hbO, hbN, hbA, hbAA, hbAA', ⟨Mb, hMb⟩⟩ := hb
    refine ⟨fun i => by rw [cl_mul_assoc, hbR i, ← cl_mul_assoc, haR i, cl_mul_assoc],
      by rw [← cl_mul_assoc, haO, cl_mul_assoc, hbO, ← cl_mul_assoc],
      fun ψ => by change ‖a (b ψ)‖ = ‖ψ‖; rw [haN, hbN],
      by rw [cl_adj_mul]; exact spin9Submonoid.mul_mem hbA haA,
      by rw [cl_adj_mul, cl_mul_assoc, ← cl_mul_assoc b, hbAA, cl_one_mul, haAA],
      by rw [cl_adj_mul, cl_mul_assoc, ← cl_mul_assoc (ContinuousLinearMap.adjoint a), haAA',
          cl_one_mul, hbAA'],
      ⟨Ma * Mb, fun v => by
        rw [cl_adj_mul]
        calc a * b * vecEmbed v * (ContinuousLinearMap.adjoint b * ContinuousLinearMap.adjoint a)
            = a * (b * vecEmbed v * ContinuousLinearMap.adjoint b) *
                ContinuousLinearMap.adjoint a := by simp only [cl_mul_assoc]
          _ = vecEmbed (WithLp.toLp 2 ((Ma * Mb).1 *ᵥ WithLp.ofLp v)) := by
                rw [hMb, hMa, Matrix.mulVec_mulVec]; rfl⟩⟩

abbrev Spin9 := {x : Cl09 // x ∈ spin9Submonoid}

instance : Group Spin9 where
  one := ⟨1, spin9Submonoid.one_mem⟩
  mul a b := ⟨a.1 * b.1, spin9Submonoid.mul_mem a.2 b.2⟩
  inv a := ⟨ContinuousLinearMap.adjoint a.1, (spin9_props a.1 a.2).2.2.2.1⟩
  mul_assoc a b c := Subtype.ext (cl_mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (cl_one_mul a.1)
  mul_one a := Subtype.ext (cl_mul_one a.1)
  inv_mul_cancel a := Subtype.ext (spin9_props a.1 a.2).2.2.2.2.2.1

instance : ContinuousMul Spin9 :=
  ⟨Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _⟩

instance : ContinuousInv Spin9 :=
  ⟨Continuous.subtype_mk (ContinuousLinearMap.adjoint.continuous.comp continuous_subtype_val) _⟩

def spinNegOne : Spin9 := ⟨-(1 : Cl09), by
  rw [show -(1 : Cl09) = vecEmbed (e9 0) * vecEmbed (e9 0) by rw [vecEmbed_e9, L_mul_self]]
  exact Submonoid.subset_closure ⟨e9 0, e9 0, norm_e9 0, norm_e9 0, rfl⟩⟩

lemma spinNegOne_sq : spinNegOne * spinNegOne = 1 :=
  Subtype.ext (by change (-(1 : Cl09)) * (-(1 : Cl09)) = 1; rw [cl_neg_mul_neg, cl_one_mul])

lemma spinNegOne_comm (x : Spin9) : spinNegOne * x = x * spinNegOne :=
  Subtype.ext (by change (-(1 : Cl09)) * x.1 = x.1 * (-(1 : Cl09)); rw [cl_neg_one_mul, cl_mul_neg_one])

/-- The double covering homomorphism `ρ : Spin(9) →* SO(9)`. -/
def rho : Spin9 →* SO9 where
  toFun x := ⟨rhoMat x.1, by
    obtain ⟨M, hM⟩ := (spin9_props x.1 x.2).2.2.2.2.2.2
    rw [rhoMat_eq_of_conj x.1 M.1 hM]; exact M.2⟩
  map_one' := Subtype.ext <| rhoMat_eq_of_conj 1 1 fun v => by
    rw [cl_adj_one, cl_one_mul, cl_mul_one, Matrix.one_mulVec]
  map_mul' a b := Subtype.ext <| by
    obtain ⟨Ma, hMa⟩ := (spin9_props a.1 a.2).2.2.2.2.2.2
    obtain ⟨Mb, hMb⟩ := (spin9_props b.1 b.2).2.2.2.2.2.2
    change rhoMat (a.1 * b.1) = rhoMat a.1 * rhoMat b.1
    rw [rhoMat_eq_of_conj a.1 Ma.1 hMa, rhoMat_eq_of_conj b.1 Mb.1 hMb]
    exact rhoMat_eq_of_conj (a.1 * b.1) (Ma.1 * Mb.1) fun v => by
      rw [cl_adj_mul]
      calc a.1 * b.1 * vecEmbed v * (ContinuousLinearMap.adjoint b.1 * ContinuousLinearMap.adjoint a.1)
          = a.1 * (b.1 * vecEmbed v * ContinuousLinearMap.adjoint b.1) *
              ContinuousLinearMap.adjoint a.1 := by simp only [cl_mul_assoc]
        _ = vecEmbed (WithLp.toLp 2 ((Ma.1 * Mb.1) *ᵥ WithLp.ofLp v)) := by
              rw [hMb, hMa, Matrix.mulVec_mulVec]

lemma rho_continuous : Continuous rho :=
  Continuous.subtype_mk (rhoMat_continuous.comp continuous_subtype_val) _

lemma rho_conj (x : Spin9) (v : Vec9) :
    x.1 * vecEmbed v * ContinuousLinearMap.adjoint x.1 =
      vecEmbed (WithLp.toLp 2 ((rho x).1 *ᵥ WithLp.ofLp v)) := by
  obtain ⟨M, hM⟩ := (spin9_props x.1 x.2).2.2.2.2.2.2
  change _ = vecEmbed (WithLp.toLp 2 (rhoMat x.1 *ᵥ WithLp.ofLp v))
  rw [rhoMat_eq_of_conj x.1 M.1 hM]; exact hM v

lemma rho_comm_L_of_col (x : Spin9) (j : Fin 9)
    (hcol : ∀ i : Fin 9, (rho x).1 i j = (1 : Matrix (Fin 9) (Fin 9) ℝ) i j) :
    L j * x.1 = x.1 * L j := by
  have h1 := rho_conj x (e9 j); rw [vecEmbed_e9] at h1
  have hvec : WithLp.toLp 2 ((rho x).1 *ᵥ WithLp.ofLp (e9 j)) = e9 j := by
    ext i; change ((rho x).1 *ᵥ WithLp.ofLp (e9 j)) i = (1 : Matrix (Fin 9) (Fin 9) ℝ) i j
    simp [Matrix.mulVec, dotProduct, e9, hcol i]
  rw [hvec, vecEmbed_e9] at h1
  calc L j * x.1 = x.1 * L j * ContinuousLinearMap.adjoint x.1 * x.1 := by rw [h1]
    _ = x.1 * L j * (ContinuousLinearMap.adjoint x.1 * x.1) := cl_mul_assoc _ _ _
    _ = x.1 * L j := by rw [(spin9_props x.1 x.2).2.2.2.2.2.1, cl_mul_one]

lemma eq_of_commR_and_delta_empty (z : Cl09)
    (hR : ∀ i : Fin 9, z * R i = R i * z) (h0 : z (delta emptyMask) = 0) : z = 0 := by
  have hall : ∀ n : ℕ, ∀ m : Mask, maskCard m = n → z (delta m) = 0 := by
    intro n; induction n with
    | zero =>
      intro m hm
      have hempty : m = emptyMask := by
        funext i; cases hi : m i
        · rfl
        · have : 0 < maskCard m := Finset.card_pos.mpr ⟨i, by simp [hi]⟩; omega
      rw [hempty, h0]
    | succ k ih =>
      intro m hm
      have hne : (Finset.univ.filter fun j : Fin 9 => m j = true).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he; have : maskCard m = 0 := by simp [maskCard, he]
        omega
      obtain ⟨i, hi⟩ := hne; have hmi : m i = true := (Finset.mem_filter.mp hi).2
      set m' := flipMask i m
      have hcard : maskCard m' = k := by
        have hS : (Finset.univ.filter fun j : Fin 9 => m j = true) =
            insert i (Finset.univ.filter fun j : Fin 9 => m' j = true) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hj : j = i <;> [ (subst hj; simp [hmi]); simp [m', flipMask, hj] ]
        have hc : maskCard m = maskCard m' + 1 := by
          unfold maskCard; rw [hS, Finset.card_insert_of_notMem (by simp [m', flipMask, hmi])]
        omega
      have hzm : sgnR i m' • z (delta m) = 0 := by
        calc sgnR i m' • z (delta m) = z (R i (delta m')) := by rw [R_delta, map_smul]; simp [m']
          _ = R i (z (delta m')) := by change (z * R i) (delta m') = (R i * z) (delta m'); rw [hR i]
          _ = 0 := by rw [ih m' hcard, map_zero]
      exact (smul_eq_zero.mp hzm).resolve_left (by simp only [sgnR]; cases m' i <;> simp)
  exact eq_zero_of_delta_eq_zero z fun m => hall (maskCard m) m rfl

lemma spin9_delta_empty_zero_of_comm (x : Spin9) (S : Finset (Fin 9))
    (hcomm : ∀ i ∈ S, L i * x.1 = x.1 * L i) (m : Mask)
    (hsupp : ¬Even (maskCard m) ∨ ∃ i ∈ S, m i = true) :
    (x.1 (delta emptyMask)) m = 0 := by
  obtain ⟨hR, hO, _, _, _, _, _⟩ := spin9_props x.1 x.2
  have hodd_zero : ¬Even (maskCard m) → (x.1 (delta emptyMask)) m = 0 := by
    intro hodd
    have h1 : omega (delta emptyMask) = delta emptyMask := by
      ext k; simp only [omega_apply, delta_apply]
      by_cases hk : k = emptyMask
      · subst hk; simp [maskCard, emptyMask]
      · simp [hk]
    have hfix : omega (x.1 (delta emptyMask)) = x.1 (delta emptyMask) := by
      calc omega (x.1 (delta emptyMask)) = (omega * x.1) (delta emptyMask) := rfl
        _ = (x.1 * omega) (delta emptyMask) := by rw [hO]
        _ = x.1 (omega (delta emptyMask)) := rfl
        _ = x.1 (delta emptyMask) := by rw [h1]
    have hval := congrFun (congrArg WithLp.ofLp hfix) m
    change (-1 : ℝ) ^ maskCard m * (x.1 (delta emptyMask)) m = (x.1 (delta emptyMask)) m at hval
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hval; linarith
  rcases hsupp with hodd | ⟨i, hiS, hmi⟩
  · exact hodd_zero hodd
  · by_cases heven : Even (maskCard m)
    · have hLR : L i (x.1 (delta emptyMask)) = R i (x.1 (delta emptyMask)) := by
        calc L i (x.1 (delta emptyMask)) = (L i * x.1) (delta emptyMask) := rfl
          _ = (x.1 * L i) (delta emptyMask) := by rw [hcomm i hiS]
          _ = x.1 (R i (delta emptyMask)) := by change x.1 (L i _) = _; rw [L_delta_empty_eq_R]
          _ = (R i * x.1) (delta emptyMask) := by change (x.1 * R i) _ = _; rw [hR i]
      have hval := congrFun (congrArg WithLp.ofLp hLR) (flipMask i m)
      simp only [L_apply, R_apply, flipMask_self] at hval
      rw [sgnL_eq_neg_sgnR_of_even hmi heven] at hval
      have hsne : sgnR i m ≠ 0 := by simp only [sgnR]; cases m i <;> simp
      exact (mul_eq_zero.mp (show 2 * sgnR i m * (x.1 (delta emptyMask)) m = 0 by linarith)).resolve_left
        (mul_ne_zero (by norm_num) hsne)
    · exact hodd_zero heven

lemma spin9_ker_eq_pm_one (x : Spin9) (hx : rho x = 1) : x = 1 ∨ x = spinNegOne := by
  have hcomm : ∀ i ∈ (Finset.univ : Finset (Fin 9)), L i * x.1 = x.1 * L i :=
    fun i _ => rho_comm_L_of_col x i fun j => by rw [hx]; rfl
  set c := (x.1 (delta emptyMask)) emptyMask
  have hv : x.1 (delta emptyMask) = c • delta emptyMask := by
    ext m; simp only [PiLp.smul_apply, smul_eq_mul, delta_apply]
    by_cases hm : m = emptyMask
    · subst hm; simp [c]
    · simp only [hm, ite_false, mul_zero]
      have hex : ∃ i : Fin 9, m i = true := by
        by_contra hall; push Not at hall; apply hm; funext i
        cases hi : m i <;> [exact rfl; exact absurd hi (hall i)]
      obtain ⟨i, hi⟩ := hex
      exact spin9_delta_empty_zero_of_comm x Finset.univ hcomm m (Or.inr ⟨i, Finset.mem_univ i, hi⟩)
  have hxeq : x.1 = c • (1 : Cl09) := sub_eq_zero.mp <| eq_of_commR_and_delta_empty _
    (fun i => by rw [sub_mul, mul_sub, (spin9_props x.1 x.2).1 i, cl_smul_mul, cl_mul_smul,
      cl_one_mul, cl_mul_one])
    (by simp [hv])
  have hc2 : c ^ 2 = 1 := by
    have hnorm := (spin9_props x.1 x.2).2.2.1 (delta emptyMask)
    rw [hxeq] at hnorm; change ‖c • delta emptyMask‖ = ‖delta emptyMask‖ at hnorm
    rw [norm_smul, norm_delta, mul_one, Real.norm_eq_abs] at hnorm
    nlinarith [sq_abs c]
  rcases sq_eq_one_iff.mp hc2 with hc | hc
  · left; exact Subtype.ext (by rw [hxeq, hc, one_smul]; rfl)
  · right; exact Subtype.ext (by rw [hxeq, hc, cl_neg_one_smul]; rfl)

lemma spin9_fix7_eq_R (x : Spin9)
    (hcol : ∀ j : Fin 7, ∀ i : Fin 9,
      (rho x).1 i (Fin.castAdd 2 j) = (1 : Matrix (Fin 9) (Fin 9) ℝ) i (Fin.castAdd 2 j)) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ x.1 = c • (1 : Cl09) + s • (L 7 * L 8) := by
  let S : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 => i.val < 7
  have hcomm : ∀ i ∈ S, L i * x.1 = x.1 * L i := by
    intro i hi
    have hlt : i.val < 7 := (Finset.mem_filter.mp hi).2
    rw [show i = Fin.castAdd 2 ⟨i.val, hlt⟩ by ext; simp]
    exact rho_comm_L_of_col x (Fin.castAdd 2 ⟨i.val, hlt⟩) (hcol ⟨i.val, hlt⟩)
  set c := (x.1 (delta emptyMask)) emptyMask
  set s := (x.1 (delta emptyMask)) pair78
  have hv : x.1 (delta emptyMask) = c • delta emptyMask + s • delta pair78 := by
    ext m; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, delta_apply]
    by_cases hm0 : m = emptyMask
    · subst hm0; simp [c, emptyMask_ne_pair78]
    · by_cases hmp : m = pair78
      · subst hmp; simp [s, emptyMask_ne_pair78.symm]
      · simp only [hm0, hmp, ite_false, mul_zero, add_zero]
        refine spin9_delta_empty_zero_of_comm x S hcomm m ?_
        by_cases hlow : ∃ i ∈ S, m i = true
        · exact Or.inr hlow
        · left; push Not at hlow
          have hfalse : ∀ i : Fin 9, i.val < 7 → m i = false := fun i hi => by
            cases hmi : m i <;> simp_all [S]
          have hcard1 : ∀ k : Fin 9, (Finset.univ.filter fun j : Fin 9 => m j = true) = {k} →
              ¬Even (maskCard m) := fun k hk => by rw [show maskCard m = 1 by simp [maskCard, hk]]; decide
          cases h7 : m 7 <;> cases h8 : m 8
          · exfalso; apply hm0; funext i
            by_cases hi : i.val < 7 <;> [exact hfalse i hi; (fin_cases i <;> simp_all [emptyMask])]
          · exact hcard1 8 (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]; fin_cases j <;> simp_all)
          · exact hcard1 7 (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]; fin_cases j <;> simp_all)
          · exfalso; apply hmp; funext i; fin_cases i <;> simp_all [pair78, flipMask, emptyMask]
  have hL78R : ∀ i : Fin 9, (L 7 * L 8) * R i = R i * (L 7 * L 8) := fun i => by
    rw [cl_mul_assoc, L_mul_R, ← cl_mul_assoc, L_mul_R, cl_mul_assoc]
  have hxeq : x.1 = c • (1 : Cl09) + s • (L 7 * L 8) := sub_eq_zero.mp <|
    eq_of_commR_and_delta_empty _
      (fun i => by rw [sub_mul, mul_sub, add_mul, mul_add, (spin9_props x.1 x.2).1 i,
        cl_smul_mul, cl_mul_smul, cl_smul_mul, cl_mul_smul, cl_one_mul, cl_mul_one, hL78R i])
      (by simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, L78_delta_empty, hv,
            sub_self])
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hsq : ‖c • delta emptyMask + s • delta pair78‖ ^ 2 = 1 := by
      rw [← hv, (spin9_props x.1 x.2).2.2.1 (delta emptyMask), norm_delta, one_pow]
    rw [← real_inner_self_eq_norm_sq] at hsq
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, inner_delta, delta_apply, ite_true, emptyMask_ne_pair78,
      emptyMask_ne_pair78.symm, ite_false] at hsq
    nlinarith
  exact ⟨c, s, hcs, hxeq⟩

def reflPair (v u : Vec9) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) : Spin9 :=
  ⟨vecEmbed v * vecEmbed (-u), Submonoid.subset_closure ⟨v, -u, hv, by simpa using hu, rfl⟩⟩

lemma rho_reflPair_mulVec {v u : Vec9} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (w : Vec9) :
    WithLp.toLp 2 ((rho (reflPair v u hv hu)).1 *ᵥ WithLp.ofLp w) = reflVec v (reflVec u w) := by
  have h1 : (reflPair v u hv hu).1 * vecEmbed w *
      ContinuousLinearMap.adjoint (reflPair v u hv hu).1 = vecEmbed (reflVec v (reflVec u w)) := by
    change vecEmbed v * vecEmbed (-u) * vecEmbed w *
      ContinuousLinearMap.adjoint (vecEmbed v * vecEmbed (-u)) = _
    rw [cl_adj_mul]
    calc vecEmbed v * vecEmbed (-u) * vecEmbed w *
            (ContinuousLinearMap.adjoint (vecEmbed (-u)) * ContinuousLinearMap.adjoint (vecEmbed v))
        = vecEmbed v * (vecEmbed (-u) * vecEmbed w *
            ContinuousLinearMap.adjoint (vecEmbed (-u))) *
            ContinuousLinearMap.adjoint (vecEmbed v) := by simp only [cl_mul_assoc]
      _ = -(vecEmbed v * vecEmbed (reflVec u w) * ContinuousLinearMap.adjoint (vecEmbed v)) := by
            rw [vecEmbed_conj_unit (by simpa using hu),
              show reflVec (-u) w = reflVec u w by simp [reflVec, inner_neg_left],
              cl_mul_neg, cl_neg_mul]
      _ = vecEmbed (reflVec v (reflVec u w)) := by rw [vecEmbed_conj_unit hv, neg_neg]
  ext i
  have hval := congrFun (congrArg WithLp.ofLp (congrArg (fun op : Cl09 => op (delta emptyMask))
    ((rho_conj (reflPair v u hv hu) w).symm.trans h1))) (flipMask i emptyMask)
  rwa [read_vecEmbed, read_vecEmbed] at hval

def matCol (M : Matrix (Fin 9) (Fin 9) ℝ) (j : Fin 9) : Vec9 := WithLp.toLp 2 (fun i => M i j)

lemma matCol_eq_mulVec (M : Matrix (Fin 9) (Fin 9) ℝ) (j : Fin 9) :
    matCol M j = WithLp.toLp 2 (M *ᵥ WithLp.ofLp (e9 j)) := by
  ext i; simp [matCol, Matrix.mulVec, dotProduct, e9]

lemma matCol_norm (M : SO9) (j : Fin 9) : ‖matCol M.1 j‖ = 1 := by
  have hsq : ‖matCol M.1 j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hjj := congrFun (congrFun M.2.1 j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hjj
    convert hjj using 1; exact Finset.sum_congr rfl fun i _ => by simp [matCol, sq, Real.norm_eq_abs]
  nlinarith [norm_nonneg (matCol M.1 j)]

lemma matCol_orth_of_ne (M : SO9) {i j : Fin 9} (hij : i ≠ j) :
    inner ℝ (matCol M.1 i) (matCol M.1 j) = 0 := by
  rw [PiLp.inner_apply]
  have h := congrFun (congrFun M.2.1 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hij] at h
  convert h using 1; exact Finset.sum_congr rfl fun k _ => by simp [matCol, RCLike.inner_apply, mul_comm]

lemma SO9_eq_one_of_fix8 (M : SO9) (h : ∀ j : Fin 9, j.val < 8 → matCol M.1 j = e9 j) : M = 1 := by
  apply Subtype.ext
  have hlast_off : ∀ i : Fin 9, i.val < 8 → M.1 i 8 = 0 := by
    intro i hi
    have ho := matCol_orth_of_ne M (by intro heq; subst heq; omega : i ≠ 8)
    rw [h i hi, PiLp.inner_apply] at ho; simpa [e9, matCol] using ho
  have hdiag : M.1 = Matrix.diagonal (fun i : Fin 9 => if i = 8 then M.1 8 8 else 1) := by
    ext i j; by_cases hj : j.val < 8
    · have hc := congrFun (congrArg WithLp.ofLp (h j hj)) i
      change M.1 i j = (if i = j then 1 else 0) at hc
      rw [Matrix.diagonal_apply]; by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_neg (show i ≠ 8 from fun h8 => by subst h8; omega)]
        simpa using hc
      · rw [if_neg hij]; simpa [hij] using hc
    · have hj8 : j = 8 := by fin_cases j <;> simp_all
      subst hj8; by_cases hi : i.val < 8
      · simp [hlast_off i hi, show i ≠ 8 from fun h8 => by subst h8; omega]
      · have hi8 : i = 8 := by fin_cases i <;> simp_all
        subst hi8; simp
  have h88 : M.1 8 8 = 1 := by
    have hdet := M.2.2; rw [hdiag, Matrix.det_diagonal] at hdet; simpa using hdet
  rw [hdiag, h88]; ext i j
  change (Matrix.diagonal fun i : Fin 9 => if i = 8 then (1 : ℝ) else 1) i j =
    (1 : Matrix (Fin 9) (Fin 9) ℝ) i j
  simp [Matrix.diagonal, Matrix.one_apply]

def spinStepVec (M : SO9) (k : Fin 9) : Vec9 :=
  let s := matCol M.1 k + e9 k
  if ‖s‖ = 0 then e9 8 else (‖s‖)⁻¹ • s

lemma spinStepVec_norm (M : SO9) (k : Fin 9) : ‖spinStepVec M k‖ = 1 := by
  unfold spinStepVec; dsimp only; split_ifs with h
  · exact norm_e9 8
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h]

def spinStep (M : SO9) (k : Fin 9) : Spin9 :=
  reflPair (spinStepVec M k) (e9 k) (spinStepVec_norm M k) (norm_e9 k)

lemma spinStep_action (M : SO9) (k : Fin 9) (hk : k.val < 8)
    (hfix : ∀ j : Fin 9, j < k → matCol M.1 j = e9 j) :
    ∀ j : Fin 9, j ≤ k → matCol ((rho (spinStep M k))⁻¹ * M).1 j = e9 j := by
  have hmap_k : reflVec (spinStepVec M k) (reflVec (e9 k) (e9 k)) = matCol M.1 k := by
    rw [reflVec_self (norm_e9 k)]; unfold spinStepVec; dsimp only; split_ifs with hz
    · have hne : (8 : Fin 9) ≠ k := fun heq => by subst heq; omega
      rw [reflVec_orth (by simp [inner_neg_right, PiLp.inner_apply, e9, hne])]
      exact (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hz)).symm
    · set s := matCol M.1 k + e9 k
      have hsq : ‖s‖ ^ 2 = 2 * inner ℝ s (e9 k) := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [s, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
          matCol_norm, norm_e9, one_pow]
        rw [real_inner_comm (e9 k) (matCol M.1 k)]; ring
      have hcoef : 2 * inner ℝ ((‖s‖)⁻¹ • s) (-e9 k) * (‖s‖)⁻¹ = -1 := by
        simp only [inner_smul_left, inner_neg_right, conj_trivial]; field_simp [hz]; linarith
      calc reflVec ((‖s‖)⁻¹ • s) (-e9 k)
          = -e9 k - (2 * inner ℝ ((‖s‖)⁻¹ • s) (-e9 k) * (‖s‖)⁻¹) • s := by
              simp [reflVec, smul_smul]
        _ = matCol M.1 k := by rw [hcoef]; simp [s]
  have hmap_lt : ∀ j : Fin 9, j < k →
      reflVec (spinStepVec M k) (reflVec (e9 k) (e9 j)) = e9 j := by
    intro j hj; have hne : k ≠ j := ne_of_gt hj
    have hjk : inner ℝ (e9 k) (e9 j) = 0 := by simp [PiLp.inner_apply, e9, hne]
    rw [reflVec_orth hjk]
    have hmk : inner ℝ (matCol M.1 k) (e9 j) = 0 := by
      rw [← hfix j hj]; exact matCol_orth_of_ne M hne
    refine reflVec_orth ?_; unfold spinStepVec; dsimp only; split_ifs
    · have hne8 : (8 : Fin 9) ≠ j := fun heq => by subst heq; omega
      simp [PiLp.inner_apply, e9, hne8]
    · rw [inner_smul_left, conj_trivial, inner_add_left, hmk, hjk, add_zero, mul_zero]
  intro j hj
  set R := (rho (spinStep M k)).1
  have hw : WithLp.toLp 2 (R *ᵥ WithLp.ofLp (e9 j)) = matCol M.1 j := by
    have hr := rho_reflPair_mulVec (spinStepVec_norm M k) (norm_e9 k) (e9 j)
    change WithLp.toLp 2 (R *ᵥ WithLp.ofLp (e9 j)) = _ at hr
    rw [hr]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [hmap_lt j hlt, hfix j hlt]
    · exact hmap_k
  rw [matCol_eq_mulVec]
  change WithLp.toLp 2 ((R.transpose * M.1) *ᵥ WithLp.ofLp (e9 j)) = e9 j
  rw [← Matrix.mulVec_mulVec, ← show WithLp.ofLp (matCol M.1 j) = M.1 *ᵥ WithLp.ofLp (e9 j) by
      rw [matCol_eq_mulVec], ← hw, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      (rho (spinStep M k)).2.1, Matrix.one_mulVec]

lemma spinStep_dist_bound (M : SO9) (k : Fin 9) {δ : ℝ} (hδ : δ ≤ 1)
    (hdist : ∀ j : Fin 9, ‖matCol M.1 j - e9 j‖ < δ) :
    ∀ j : Fin 9, ‖matCol ((rho (spinStep M k))⁻¹ * M).1 j - e9 j‖ < 9 * δ := by
  set u := matCol M.1 k; set s := u + e9 k
  have huδ : ‖u - e9 k‖ < δ := hdist k
  have htri : 2 - ‖s‖ ≤ ‖u - e9 k‖ := by
    have h1 : ‖(2 : ℝ) • e9 k‖ ≤ ‖s‖ + ‖e9 k - u‖ := by
      rw [show (2 : ℝ) • e9 k = s + (e9 k - u) by simp [s]; module]; exact norm_add_le _ _
    rw [norm_smul, norm_e9, norm_sub_rev] at h1; norm_num at h1; linarith
  have hr_ge : 1 ≤ ‖s‖ := by linarith
  have hr_le : ‖s‖ ≤ 2 := by
    calc ‖u + e9 k‖ ≤ ‖u‖ + ‖e9 k‖ := norm_add_le _ _
      _ = 2 := by rw [matCol_norm, norm_e9]; norm_num
  have hne : ‖s‖ ≠ 0 := by linarith
  have hv_dist : ‖spinStepVec M k - e9 k‖ ≤ 2 * ‖u - e9 k‖ := by
    have h1 : spinStepVec M k - e9 k = (‖s‖)⁻¹ • ((u - e9 k) + (2 - ‖s‖) • e9 k) := by
      ext i; unfold spinStepVec; dsimp only; rw [if_neg hne]
      change (‖s‖)⁻¹ * (u i + e9 k i) - e9 k i = (‖s‖)⁻¹ * ((u i - e9 k i) + (2 - ‖s‖) * e9 k i)
      field_simp [hne]; ring
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    calc (‖s‖)⁻¹ * ‖(u - e9 k) + (2 - ‖s‖) • e9 k‖
        ≤ 1 * (‖u - e9 k‖ + ‖(2 - ‖s‖) • e9 k‖) :=
            mul_le_mul (inv_le_one_of_one_le₀ hr_ge) (norm_add_le _ _) (norm_nonneg _) (by norm_num)
      _ = ‖u - e9 k‖ + (2 - ‖s‖) := by
            rw [one_mul, norm_smul, norm_e9, mul_one, Real.norm_of_nonneg (by linarith)]
      _ ≤ 2 * ‖u - e9 k‖ := by linarith
  have hrefl_diff : ∀ w : Vec9,
      ‖reflVec (spinStepVec M k) (reflVec (e9 k) w) - w‖ ≤ 4 * ‖spinStepVec M k - e9 k‖ * ‖w‖ := by
    intro w; set y := reflVec (e9 k) w; set v := spinStepVec M k
    have hy : ‖y‖ = ‖w‖ := reflVec_norm (norm_e9 k) w
    have hinv : reflVec (e9 k) y = w := by
      simp only [y, reflVec, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_e9, one_pow, mul_one]; module
    have hdiff : reflVec v y - w =
        (-2 * inner ℝ (v - e9 k) y) • v + (-2 * inner ℝ (e9 k) y) • (v - e9 k) := by
      calc reflVec v y - w = reflVec v y - reflVec (e9 k) y := by rw [hinv]
        _ = (-2 * inner ℝ (v - e9 k) y) • v + (-2 * inner ℝ (e9 k) y) • (v - e9 k) := by
            unfold reflVec; rw [inner_sub_left]; module
    rw [hdiff]
    calc ‖(-2 * inner ℝ (v - e9 k) y) • v + (-2 * inner ℝ (e9 k) y) • (v - e9 k)‖
        ≤ ‖(-2 * inner ℝ (v - e9 k) y) • v‖ + ‖(-2 * inner ℝ (e9 k) y) • (v - e9 k)‖ :=
            norm_add_le _ _
      _ = 2 * |inner ℝ (v - e9 k) y| + 2 * |inner ℝ (e9 k) y| * ‖v - e9 k‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [show ‖v‖ = 1 from spinStepVec_norm M k, mul_one]
      _ ≤ 2 * (‖v - e9 k‖ * ‖y‖) + 2 * (‖e9 k‖ * ‖y‖) * ‖v - e9 k‖ := by
            gcongr; exact abs_real_inner_le_norm _ _; exact abs_real_inner_le_norm _ _
      _ = 4 * ‖v - e9 k‖ * ‖w‖ := by rw [norm_e9, hy]; ring
  intro j; set R := (rho (spinStep M k)).1
  have hR_orth : R.transpose * R = 1 := (rho (spinStep M k)).2.1
  have hnorm_R : ∀ w : Vec9, ‖WithLp.toLp 2 (R.transpose *ᵥ WithLp.ofLp w)‖ = ‖w‖ := by
    intro w; have hsq : ‖WithLp.toLp 2 (R.transpose *ᵥ WithLp.ofLp w)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have h1 : ∀ x : Fin 9 → ℝ, ∑ i, (x i) ^ 2 = dotProduct x x := fun x => by simp [dotProduct, sq]
      rw [h1, h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        mul_eq_one_comm.mp hR_orth, Matrix.one_mulVec]
    nlinarith [norm_nonneg (WithLp.toLp 2 (R.transpose *ᵥ WithLp.ofLp w)), norm_nonneg w]
  have hstep1 : matCol ((rho (spinStep M k))⁻¹ * M).1 j - e9 j =
      WithLp.toLp 2 (R.transpose *ᵥ WithLp.ofLp (matCol M.1 j - WithLp.toLp 2 (R *ᵥ WithLp.ofLp (e9 j)))) := by
    ext i; rw [matCol_eq_mulVec, matCol_eq_mulVec]
    change ((R.transpose * M.1) *ᵥ WithLp.ofLp (e9 j)) i - (e9 j) i =
      (R.transpose *ᵥ (M.1 *ᵥ WithLp.ofLp (e9 j) - R *ᵥ WithLp.ofLp (e9 j))) i
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec (e9 j).ofLp R.transpose R, hR_orth,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]; rfl
  have hRvec : WithLp.toLp 2 (R *ᵥ WithLp.ofLp (e9 j)) =
      reflVec (spinStepVec M k) (reflVec (e9 k) (e9 j)) :=
    rho_reflPair_mulVec (spinStepVec_norm M k) (norm_e9 k) (e9 j)
  rw [hstep1, hnorm_R]
  calc ‖matCol M.1 j - WithLp.toLp 2 (R *ᵥ WithLp.ofLp (e9 j))‖
      = ‖(matCol M.1 j - e9 j) - (WithLp.toLp 2 (R *ᵥ WithLp.ofLp (e9 j)) - e9 j)‖ := by
          congr 1; abel
    _ ≤ ‖matCol M.1 j - e9 j‖ + ‖WithLp.toLp 2 (R *ᵥ WithLp.ofLp (e9 j)) - e9 j‖ := norm_sub_le _ _
    _ ≤ ‖matCol M.1 j - e9 j‖ + 4 * ‖spinStepVec M k - e9 k‖ * ‖e9 j‖ := by
          rw [hRvec]; gcongr; exact hrefl_diff (e9 j)
    _ < 9 * δ := by rw [norm_e9, mul_one]; linarith [hdist j, huδ]

def eps0 : ℝ := 1 / 10 ^ 9
def U_SO9 : Set SO9 := {M : SO9 | ∀ j : Fin 9, ‖matCol M.1 j - e9 j‖ < eps0}

def spinSecAux : ℕ → SO9 → Spin9
  | 0, _ => 1
  | k + 1, M =>
      let s := spinSecAux k M
      if h : k < 8 then s * spinStep ((rho s)⁻¹ * M) ⟨k, by omega⟩ else s

lemma spinSecAux_spec (k : ℕ) (hk : k ≤ 8) (M : SO9) :
    ∀ j : Fin 9, j.val < k → matCol ((rho (spinSecAux k M))⁻¹ * M).1 j = e9 j := by
  induction k with
  | zero => intro j hj; omega
  | succ m ih =>
    have hm : m < 8 := by omega
    simp only [spinSecAux, dif_pos hm]
    rw [show (rho (spinSecAux m M * spinStep ((rho (spinSecAux m M))⁻¹ * M) ⟨m, by omega⟩))⁻¹ * M =
        (rho (spinStep ((rho (spinSecAux m M))⁻¹ * M) ⟨m, by omega⟩))⁻¹ * ((rho (spinSecAux m M))⁻¹ * M)
        by simp [map_mul, mul_inv_rev, mul_assoc]]
    intro j hj
    exact spinStep_action _ ⟨m, by omega⟩ hm (fun i hi => ih hm.le i hi) j (Nat.le_of_lt_succ hj)

lemma spinSecAux_dist (k : ℕ) (hk : k ≤ 8) {M : SO9} (hM : M ∈ U_SO9) :
    ∀ j : Fin 9, ‖matCol ((rho (spinSecAux k M))⁻¹ * M).1 j - e9 j‖ < (9 : ℝ) ^ k * eps0 := by
  induction k with
  | zero => intro j; simpa [spinSecAux] using hM j
  | succ m ih =>
    have hm : m < 8 := by omega
    simp only [spinSecAux, dif_pos hm]
    rw [show (rho (spinSecAux m M * spinStep ((rho (spinSecAux m M))⁻¹ * M) ⟨m, by omega⟩))⁻¹ * M =
        (rho (spinStep ((rho (spinSecAux m M))⁻¹ * M) ⟨m, by omega⟩))⁻¹ * ((rho (spinSecAux m M))⁻¹ * M)
        by simp [map_mul, mul_inv_rev, mul_assoc]]
    have hδ : (9 : ℝ) ^ m * eps0 ≤ 1 := by
      have hp : (9 : ℝ) ^ m ≤ (9 : ℝ) ^ 7 := by gcongr; norm_num; omega
      have hm1 : (9 : ℝ) ^ m * eps0 ≤ (9 : ℝ) ^ 7 * eps0 :=
        mul_le_mul_of_nonneg_right hp (by norm_num [eps0])
      linarith [show (9 : ℝ) ^ 7 * eps0 ≤ 1 by norm_num [eps0]]
    intro j
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
      spinStep_dist_bound _ ⟨m, by omega⟩ hδ (ih hm.le) j

lemma spinSecAux_continuousOn (k : ℕ) (hk : k ≤ 8) : ContinuousOn (spinSecAux k) U_SO9 := by
  induction k with
  | zero => exact continuousOn_const
  | succ m ih =>
    have hm : m < 8 := by omega
    have hcongr : ∀ M, spinSecAux (m + 1) M =
        spinSecAux m M * spinStep ((rho (spinSecAux m M))⁻¹ * M) ⟨m, by omega⟩ := fun M => by
      change (let s := spinSecAux m M; if h : m < 8 then s * spinStep ((rho s)⁻¹ * M) ⟨m, by omega⟩ else s) = _
      dsimp only; rw [dif_pos hm]
    rw [show spinSecAux (m + 1) = fun M => spinSecAux m M *
          spinStep ((rho (spinSecAux m M))⁻¹ * M) ⟨m, by omega⟩ from funext hcongr]
    have hsc := ih hm.le
    have hM'c : ContinuousOn (fun M : SO9 => (rho (spinSecAux m M))⁻¹ * M) U_SO9 :=
      ((rho_continuous.comp_continuousOn hsc).inv).mul continuousOn_id
    set g : SO9 → Vec9 := fun M =>
      matCol ((rho (spinSecAux m M))⁻¹ * M).1 ⟨m, by omega⟩ + e9 ⟨m, by omega⟩
    have hg_cont : ContinuousOn g U_SO9 :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin 9 => ℝ)).comp_continuousOn <|
        continuousOn_pi.mpr fun i => (cont_so9_entry i ⟨m, by omega⟩).comp_continuousOn hM'c).add
        continuousOn_const
    have hg_ne : ∀ M ∈ U_SO9, ‖g M‖ ≠ 0 := by
      intro M hM
      have hpow : (9 : ℝ) ^ m ≤ (9 : ℝ) ^ 7 := by gcongr; norm_num; omega
      have hle7 : (9 : ℝ) ^ m * eps0 ≤ (9 : ℝ) ^ 7 * eps0 :=
        mul_le_mul_of_nonneg_right hpow (by norm_num [eps0])
      have hlt1 : (9 : ℝ) ^ m * eps0 < 1 := by
        linarith [show (9 : ℝ) ^ 7 * eps0 < 1 by norm_num [eps0]]
      have hd := spinSecAux_dist m hm.le hM ⟨m, by omega⟩
      have htri : ‖(2 : ℝ) • e9 ⟨m, by omega⟩‖ ≤ ‖g M‖ +
          ‖e9 ⟨m, by omega⟩ - matCol ((rho (spinSecAux m M))⁻¹ * M).1 ⟨m, by omega⟩‖ := by
        rw [show (2 : ℝ) • e9 ⟨m, by omega⟩ = g M +
            (e9 ⟨m, by omega⟩ - matCol ((rho (spinSecAux m M))⁻¹ * M).1 ⟨m, by omega⟩)
            by simp [g]; module]; exact norm_add_le _ _
      rw [norm_smul, norm_e9, norm_sub_rev] at htri; norm_num at htri; linarith
    have hvecc : ContinuousOn (fun M : SO9 =>
        spinStepVec ((rho (spinSecAux m M))⁻¹ * M) ⟨m, by omega⟩) U_SO9 :=
      ((hg_cont.norm.inv₀ hg_ne).smul hg_cont).congr fun M hM => by
        simp [spinStepVec, g, hg_ne M hM]
    exact hsc.mul <| continuousOn_subtype_mk
      ((vecEmbed_continuous.comp_continuousOn hvecc).mul continuousOn_const) _

def spinSec (M : SO9) : Spin9 := spinSecAux 8 M
lemma spinSec_continuousOn : ContinuousOn spinSec U_SO9 := spinSecAux_continuousOn 8 le_rfl
lemma spinSec_spec (M : SO9) : rho (spinSec M) = M :=
  eq_of_inv_mul_eq_one <| SO9_eq_one_of_fix8 ((rho (spinSec M))⁻¹ * M) (spinSecAux_spec 8 le_rfl M)
lemma rho_surjective : Function.Surjective rho := fun M => ⟨spinSec M, spinSec_spec M⟩

/-! ### Part 3: Paths on `S2`/`S3` and reusable covering lift over `S3` -/

def pN : S3 := ⟨mkVec4 1 0 0 0, by
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (mkVec4 1 0 0 0), show ‖mkVec4 1 0 0 0‖ ^ 2 = 1 by simp [norm_sq_mkVec4]]⟩
def pS : S3 := ⟨mkVec4 (-1) 0 0 0, by
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (mkVec4 (-1) 0 0 0), show ‖mkVec4 (-1) 0 0 0‖ ^ 2 = 1 by simp [norm_sq_mkVec4]]⟩
def pEq : S3 := ⟨mkVec4 0 1 0 0, by
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (mkVec4 0 1 0 0), show ‖mkVec4 0 1 0 0‖ ^ 2 = 1 by simp [norm_sq_mkVec4]]⟩

private lemma S3_norm_eq_one (q : S3) : ‖q.1‖ = 1 := by
  have h := Metric.mem_sphere.mp q.2; rwa [dist_zero_right] at h

def hemiPath (p q : S3) (t : ℝ) : S3 :=
  let v := (1 - t) • p.1 + t • q.1
  if h : ‖v‖ = 0 then p
  else ⟨(‖v‖)⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ h]⟩

lemma hemiPath_ne_zero {p q : S3} (h : p.1 + q.1 ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - t) • p.1 + t • q.1‖ ≠ 0 := by
  intro hz
  have hv : (1 - t) • p.1 + t • q.1 = 0 := norm_eq_zero.mp hz
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left hv)
  rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
    Real.norm_of_nonneg ht.1, S3_norm_eq_one p, S3_norm_eq_one q, mul_one, mul_one] at hn
  rw [show t = 1 / 2 by linarith] at hv
  exact h ((smul_eq_zero.mp (by rw [smul_add]; convert hv using 2; norm_num : ((1 : ℝ) / 2) • (p.1 + q.1) = 0)).resolve_left (by norm_num))

lemma hemiPath_zero {p q : S3} : hemiPath p q 0 = p := by
  unfold hemiPath; dsimp only; simp [S3_norm_eq_one p]
lemma hemiPath_one {p q : S3} : hemiPath p q 1 = q := by
  unfold hemiPath; dsimp only; simp [S3_norm_eq_one q]

lemma hemiPath_joint_cont (p : S3) {D : Set S3}
    (hne : ∀ q ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - t) • p.1 + t • q.1‖ ≠ 0) :
    ContinuousOn (fun x : S3 × ℝ => hemiPath p x.1 x.2) (D ×ˢ Set.Icc (0 : ℝ) 1) := by
  let g : S3 × ℝ → Vec4 := fun x => (1 - x.2) • p.1 + x.2 • x.1.1
  have hg : Continuous g := ((continuous_const.sub continuous_snd).smul continuous_const).add
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  let h : S3 × ℝ → Vec4 := fun x => if ‖g x‖ = 0 then p.1 else (‖g x‖)⁻¹ • g x
  have hh_mem : ∀ x, h x ∈ S3 := fun x => by
    dsimp only [h]; split_ifs with hz
    · exact p.2
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hz]
  have hh_cont : ContinuousOn h (D ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((hg.continuousOn.norm.inv₀ (fun x hx => hne x.1 hx.1 x.2 hx.2)).smul hg.continuousOn).congr
      fun x hx => by dsimp only [h]; rw [if_neg (hne x.1 hx.1 x.2 hx.2)]; rfl
  exact (continuousOn_subtype_mk hh_cont hh_mem).congr fun x hx => by
    apply Subtype.ext; change (hemiPath p x.1 x.2).1 = h x
    unfold hemiPath; dsimp only [h]; by_cases hz : ‖g x‖ = 0
    · exact absurd hz (hne x.1 hx.1 x.2 hx.2)
    · rw [dif_neg hz, if_neg hz]

private lemma hemiPath_seg_cont (a b : S3) (hab : a.1 + b.1 ≠ 0) :
    ContinuousOn (hemiPath a b) (Set.Icc (0 : ℝ) 1) := by
  let g : ℝ → Vec4 := fun t => (1 - t) • a.1 + t • b.1
  have hg : Continuous g := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  let h : ℝ → Vec4 := fun t => if ‖g t‖ = 0 then a.1 else (‖g t‖)⁻¹ • g t
  have hh_mem : ∀ t, h t ∈ S3 := fun t => by
    dsimp only [h]; split_ifs with hz
    · exact a.2
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hz]
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) :=
    ((hg.continuousOn.norm.inv₀ (fun t ht => hemiPath_ne_zero hab ht)).smul hg.continuousOn).congr
      fun t ht => by dsimp only [h]; rw [if_neg (hemiPath_ne_zero hab ht)]; rfl
  exact (continuousOn_subtype_mk hh_cont hh_mem).congr fun t ht => by
    apply Subtype.ext; change (hemiPath a b t).1 = h t
    unfold hemiPath; dsimp only [h]; by_cases hz : ‖g t‖ = 0
    · exact absurd hz (hemiPath_ne_zero hab ht)
    · rw [dif_neg hz, if_neg hz]

private lemma concatPath_cont (p w q : S3) (hpw : p.1 + w.1 ≠ 0) (hwq : w.1 + q.1 ≠ 0) :
    ContinuousOn (fun t : ℝ => if t ≤ 1 / 2 then hemiPath p w (2 * t) else hemiPath w q (2 * t - 1))
      (Set.Icc (0 : ℝ) 1) := by
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
    ext t; constructor
    · intro ht; by_cases h : t ≤ 1 / 2 <;> [exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨le_of_not_ge h, ht.2⟩]
    · rintro (ht | ht) <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact ((hemiPath_seg_cont p w hpw).comp (show Continuous (fun t : ℝ => 2 * t) from
      continuous_const.mul continuous_id).continuousOn
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht =>
        by dsimp only [Function.comp_apply]; rw [if_pos ht.2]
  · refine ((hemiPath_seg_cont w q hwq).comp (show Continuous (fun t : ℝ => 2 * t - 1) from
      (continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => ?_
    dsimp only [Function.comp_apply]
    by_cases h : t ≤ 1 / 2
    · rw [if_pos h, le_antisymm h ht.1]; norm_num [hemiPath_one, hemiPath_zero]
    · rw [if_neg h]

private lemma orth_avoids (p q : S3) (hsum : p.1 + q.1 = 0) (v : Vec4)
    (hv : ‖v‖ = 1) (hvo : inner ℝ p.1 v = 0) :
    ∃ w : S3, w.1 = v ∧ p.1 + w.1 ≠ 0 ∧ w.1 + q.1 ≠ 0 := by
  refine ⟨⟨v, by rw [Metric.mem_sphere, dist_zero_right, hv]⟩, rfl, ?_, ?_⟩
  · intro hz; change p.1 + v = 0 at hz
    rw [eq_neg_of_add_eq_zero_right hz, inner_neg_right,
      real_inner_self_eq_norm_sq, S3_norm_eq_one p] at hvo; norm_num at hvo
  · intro hz
    have hve : v = p.1 := eq_of_sub_eq_zero (by rw [eq_neg_of_add_eq_zero_right hsum] at hz; simpa [sub_eq_add_neg] using hz)
    rw [hve, real_inner_self_eq_norm_sq, S3_norm_eq_one p] at hvo; norm_num at hvo

lemma exists_path_S2 (p q : S3) (hp : p.1 0 = 0) (hq : q.1 0 = 0) :
    ∃ γ : ℝ → S3, ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 0 = 0) ∧ γ 0 = p ∧ γ 1 = q := by
  by_cases hsum : p.1 + q.1 ≠ 0
  · exact ⟨hemiPath p q, hemiPath_seg_cont p q hsum,
      fun t ht => by simp [hemiPath, hemiPath_ne_zero hsum ht, hp, hq], hemiPath_zero, hemiPath_one⟩
  · push Not at hsum
    have hv : ∃ v : Vec4, v 0 = 0 ∧ ‖v‖ = 1 ∧ inner ℝ p.1 v = 0 := by
      by_cases h12 : (p.1 1) ^ 2 + (p.1 2) ^ 2 = 0
      · exact ⟨mkVec4 0 1 0 0, rfl,
          by nlinarith [norm_nonneg (mkVec4 0 1 0 0), show ‖mkVec4 0 1 0 0‖ ^ 2 = 1 by simp [norm_sq_mkVec4]],
          by rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [mkVec4, hp, show p.1 1 = 0 by nlinarith]⟩
      · set r := Real.sqrt ((p.1 1) ^ 2 + (p.1 2) ^ 2)
        have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h12))
        refine ⟨mkVec4 0 (-p.1 2 / r) (p.1 1 / r) 0, rfl, ?_,
          by rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [mkVec4, hp]; ring⟩
        have hsq : ‖mkVec4 0 (-p.1 2 / r) (p.1 1 / r) 0‖ ^ 2 = 1 := by
          rw [norm_sq_mkVec4]; field_simp [hr.ne']; linarith [Real.sq_sqrt (by positivity : 0 ≤ (p.1 1) ^ 2 + (p.1 2) ^ 2)]
        nlinarith [norm_nonneg (mkVec4 0 (-p.1 2 / r) (p.1 1 / r) 0)]
    obtain ⟨v, hv0, hvn, hvo⟩ := hv
    obtain ⟨w, hwv, hpw, hwq⟩ := orth_avoids p q hsum v hvn hvo
    have hw0 : w.1 0 = 0 := by rw [hwv, hv0]
    refine ⟨fun t => if t ≤ 1 / 2 then hemiPath p w (2 * t) else hemiPath w q (2 * t - 1),
      concatPath_cont p w q hpw hwq, ?_, by simp [hemiPath_zero], by simp; norm_num [hemiPath_one]⟩
    intro t ht; by_cases h : t ≤ 1 / 2
    · simp only [h, ite_true]
      have hn := hemiPath_ne_zero hpw (show 2 * t ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith⟩)
      unfold hemiPath; dsimp only; rw [dif_neg hn]; simp [hp, hw0]
    · simp only [h, ite_false]
      have hn := hemiPath_ne_zero hwq (show 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith [ht.2]⟩)
      unfold hemiPath; dsimp only; rw [dif_neg hn]; simp [hw0, hq]

lemma exists_path_S3 (p q : S3) :
    ∃ γ : ℝ → S3, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q := by
  by_cases hsum : p.1 + q.1 ≠ 0
  · exact ⟨hemiPath p q, hemiPath_seg_cont p q hsum, hemiPath_zero, hemiPath_one⟩
  · push Not at hsum
    let v : Vec4 := mkVec4 (-p.1 1) (p.1 0) (-p.1 3) (p.1 2)
    have hvn : ‖v‖ = 1 := by
      have hp := norm_sq_vec4 p.1; rw [S3_norm_eq_one p, one_pow] at hp
      nlinarith [norm_nonneg v, show ‖v‖ ^ 2 = 1 by rw [norm_sq_mkVec4]; linarith]
    have hvo : inner ℝ p.1 v = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [v, mkVec4]; ring
    obtain ⟨w, _, hpw, hwq⟩ := orth_avoids p q hsum v hvn hvo
    exact ⟨fun t => if t ≤ 1 / 2 then hemiPath p w (2 * t) else hemiPath w q (2 * t - 1),
      concatPath_cont p w q hpw hwq, by simp [hemiPath_zero], by simp; norm_num [hemiPath_one]⟩

private lemma hemiPath_pole_ne_zero (p : S3) {q : S3} (h0 : 0 ≤ inner ℝ p.1 q.1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖(1 - t) • p.1 + t • q.1‖ ≠ 0 := by
  have hsq : 1 / 2 ≤ ‖(1 - t) • p.1 + t • q.1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hcomm : inner ℝ q.1 p.1 = inner ℝ p.1 q.1 := real_inner_comm _ _
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, S3_norm_eq_one p, S3_norm_eq_one q, one_pow, hcomm]
    have hprod : 0 ≤ t * (1 - t) * inner ℝ p.1 q.1 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) h0
    have hid : (1 - t) * ((1 - t) * 1 + t * inner ℝ p.1 q.1) +
        t * ((1 - t) * inner ℝ p.1 q.1 + t * 1) =
        1 / 2 + (2 * t - 1) ^ 2 / 2 + 2 * (t * (1 - t) * inner ℝ p.1 q.1) := by ring
    linarith [sq_nonneg (2 * t - 1), hprod]
  intro hz; rw [hz] at hsq; norm_num at hsq

/-- Slice continuity of `q ↦ f (hemiPath p q t)` on `D`. -/
private lemma continuousOn_hemi_slice {B : Type*} [TopologicalSpace B]
    (f : S3 → B) (hf : Continuous f) (p : S3) (D : Set S3)
    (hne : ∀ q ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - t) • p.1 + t • q.1‖ ≠ 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun q : S3 => f (hemiPath p q t)) D := by
  let g : S3 → Vec4 := fun q => (1 - t) • p.1 + t • q.1
  have hg : Continuous g :=
    (continuous_const (y := (1 - t) • p.1)).add ((continuous_const (y := t)).smul continuous_subtype_val)
  let h : S3 → Vec4 := fun q => if ‖g q‖ = 0 then p.1 else (‖g q‖)⁻¹ • g q
  have hh_mem : ∀ q, h q ∈ S3 := fun q => by
    dsimp only [h]; split_ifs with hz
    · exact p.2
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hz]
  have hh_cont : ContinuousOn h D :=
    ((hg.continuousOn.norm.inv₀ (fun q hq => hne q hq t ht)).smul hg.continuousOn).congr
      fun q hq => by dsimp only [h]; rw [if_neg (hne q hq t ht)]; rfl
  refine hf.comp_continuousOn <| (continuousOn_subtype_mk hh_cont hh_mem).congr fun q hq => ?_
  apply Subtype.ext; change (hemiPath p q t).1 = h q
  unfold hemiPath; dsimp only [h]; rw [dif_neg (hne q hq t ht), if_neg (hne q hq t ht)]

/-- Hemisphere lifting lemma via uniform subdivision along normalized linear paths from a pole. -/
private lemma lift_on_hemi
    {E B : Type*} [Group E] [TopologicalSpace E] [ContinuousMul E]
    [Group B] [TopologicalSpace B] [ContinuousMul B] [ContinuousInv B]
    (π : E →* B) (hπ_surj : Function.Surjective π)
    (U : Set B) (s : B → E) (hs_cont : ContinuousOn s U) (hs_spec : ∀ b ∈ U, π (s b) = b)
    (ψ : B → ℝ) (hψ_cont : Continuous ψ) (hψ_one : ψ 1 = 0)
    (ε : ℝ) (hε_pos : 0 < ε) (hψ_sub : ∀ b : B, ψ b < ε → b ∈ U)
    (f : S3 → B) (hf_cont : Continuous f)
    (p : S3) (D : Set S3) (hD_closed : IsClosed D)
    (hne : ∀ q ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - t) • p.1 + t • q.1‖ ≠ 0) :
    ∃ F : S3 → E, ContinuousOn F D ∧ ∀ q ∈ D, π (F q) = f q := by
  have : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Vec4) 1)
  have hK : IsCompact (D ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ.of_isClosed_subset hD_closed (Set.subset_univ D)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  have hγ : ContinuousOn (fun x : S3 × ℝ => hemiPath p x.1 x.2) (D ×ˢ Set.Icc (0 : ℝ) 1) :=
    hemiPath_joint_cont p hne
  have hf_γ : ContinuousOn (fun x : S3 × ℝ => f (hemiPath p x.1 x.2)) (D ×ˢ Set.Icc (0 : ℝ) 1) :=
    hf_cont.comp_continuousOn hγ
  let S : Set (S3 × (ℝ × ℝ)) := D ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  let p1 : S3 × (ℝ × ℝ) → S3 × ℝ := fun x => (x.1, x.2.1)
  let p2 : S3 × (ℝ × ℝ) → S3 × ℝ := fun x => (x.1, x.2.2)
  have hp1 : Continuous p1 := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hp2 : Continuous p2 := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  let h : S3 × (ℝ × ℝ) → ℝ := fun x =>
    ψ ((f (hemiPath p (p1 x).1 (p1 x).2))⁻¹ * f (hemiPath p (p2 x).1 (p2 x).2))
  have h1 : ContinuousOn (fun x : S3 × (ℝ × ℝ) => f (hemiPath p (p1 x).1 (p1 x).2)) S :=
    hf_γ.comp hp1.continuousOn fun _ hx => ⟨hx.1, hx.2.1⟩
  have h2 : ContinuousOn (fun x : S3 × (ℝ × ℝ) => f (hemiPath p (p2 x).1 (p2 x).2)) S :=
    hf_γ.comp hp2.continuousOn fun _ hx => ⟨hx.1, hx.2.2⟩
  have hh : ContinuousOn h S := hψ_cont.comp_continuousOn (h1.inv.mul h2)
  have huc : UniformContinuousOn h S := hK.uniformContinuousOn_of_continuous hh
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε_pos
  obtain ⟨N, hN_pos, hstep⟩ : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / N < δ := by
    refine ⟨Nat.ceil (1 / δ) + 1, Nat.succ_pos _, ?_⟩
    have hNr : (0 : ℝ) < ((Nat.ceil (1 / δ) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hδ_pos).mp (show 1 / δ < ((Nat.ceil (1 / δ) + 1 : ℕ) : ℝ) by
      push_cast; linarith [Nat.le_ceil (1 / δ)])
    linarith
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinc : ∀ q ∈ D, ∀ k : ℕ, k < N →
      (f (hemiPath p q ((k : ℝ) / N)))⁻¹ * f (hemiPath p q (((k : ℝ) + 1) / N)) ∈ U := by
    intro q hq k hk
    have ht0 : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast hk.le)⟩
    have ht1 : ((k : ℝ) + 1) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast hk)⟩
    have hd : dist (q, ((k : ℝ) / N, ((k : ℝ) + 1) / N)) (q, ((k : ℝ) / N, (k : ℝ) / N)) < δ := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      rw [show ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N by ring, abs_of_pos (by positivity)]
      exact max_lt hδ_pos (max_lt hδ_pos hstep)
    have hv := hδ _ ⟨hq, ht0, ht1⟩ _ ⟨hq, ht0, ht0⟩ hd
    have hdiag : h (q, ((k : ℝ) / N, (k : ℝ) / N)) = 0 := by
      dsimp only [h, p1, p2]; rw [inv_mul_cancel, hψ_one]
    rw [hdiag, Real.dist_eq, sub_zero] at hv
    exact hψ_sub _ (lt_of_le_of_lt (le_abs_self _) hv)
  obtain ⟨e0, he0⟩ := hπ_surj (f p)
  have hf_t := continuousOn_hemi_slice f hf_cont p D hne
  let part : ℕ → S3 → E := Nat.rec (fun _ => e0) fun k acc q =>
    acc q * s ((f (hemiPath p q ((k : ℝ) / N)))⁻¹ * f (hemiPath p q (((k : ℝ) + 1) / N)))
  refine ⟨part N, ?_, ?_⟩
  · have hc : ∀ m : ℕ, m ≤ N → ContinuousOn (part m) D := by
      intro m; induction m with
      | zero => intro _; exact continuousOn_const
      | succ k ih =>
        intro hk
        have ht0 : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast (Nat.le_of_succ_le hk))⟩
        have ht1 : ((k : ℝ) + 1) / N ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast hk)⟩
        exact (ih (Nat.le_of_succ_le hk)).mul
          (hs_cont.comp ((hf_t _ ht0).inv.mul (hf_t _ ht1)) fun q hq => hinc q hq k hk)
    exact hc N le_rfl
  · intro q hq
    have hp : ∀ m : ℕ, m ≤ N → π (part m q) = f (hemiPath p q ((m : ℝ) / N)) := by
      intro m; induction m with
      | zero => intro _; simp [part, he0, hemiPath_zero]
      | succ k ih =>
        intro hk
        change π (part k q * s ((f (hemiPath p q ((k : ℝ) / N)))⁻¹ *
          f (hemiPath p q (((k : ℝ) + 1) / N)))) = f (hemiPath p q (((k + 1 : ℕ) : ℝ) / N))
        rw [map_mul, ih (Nat.le_of_succ_le hk), hs_spec _ (hinc q hq k hk),
          mul_inv_cancel_left]; push_cast; rfl
    have hlast := hp N le_rfl; rw [div_self hN.ne', hemiPath_one] at hlast; exact hlast

/-- Generic covering-space lifting theorem on `S3` using hemisphere subdivisions. -/
theorem lift_on_S3
    {E B : Type*} [Group E] [TopologicalSpace E] [T2Space E] [ContinuousMul E] [ContinuousInv E]
    [Group B] [TopologicalSpace B] [ContinuousMul B] [ContinuousInv B]
    (π : E →* B) (hπ_surj : Function.Surjective π)
    (U : Set B) (s : B → E) (hs_cont : ContinuousOn s U) (hs_spec : ∀ b ∈ U, π (s b) = b)
    (ψ : B → ℝ) (hψ_cont : Continuous ψ) (hψ_one : ψ 1 = 0)
    (ε : ℝ) (hε_pos : 0 < ε) (hψ_sub : ∀ b : B, ψ b < ε → b ∈ U)
    (V : Set E) (hV_open : IsOpen V) (hV_one : (1 : E) ∈ V)
    (hV_ker : ∀ e ∈ V, π e = 1 → e = 1)
    (f : S3 → B) (hf_cont : Continuous f) :
    ∃ F : S3 → E, Continuous F ∧ ∀ q : S3, π (F q) = f q := by
  have hD_lift := lift_on_hemi π hπ_surj U s hs_cont hs_spec ψ hψ_cont hψ_one ε hε_pos hψ_sub f hf_cont
  set Dp : Set S3 := {q : S3 | 0 ≤ q.1 0}
  set Dm : Set S3 := {q : S3 | q.1 0 ≤ 0}
  have hDp_cl : IsClosed Dp :=
    isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp continuous_subtype_val)
  have hDm_cl : IsClosed Dm :=
    isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp continuous_subtype_val) continuous_const
  obtain ⟨Fp, hFp_c, hFp_p⟩ := hD_lift pN Dp hDp_cl fun q hq t ht =>
    hemiPath_pole_ne_zero pN (by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      have h0 : 0 ≤ q.1 0 := hq
      simpa [pN, mkVec4] using h0) ht
  obtain ⟨Fm, hFm_c, hFm_p⟩ := hD_lift pS Dm hDm_cl fun q hq t ht =>
    hemiPath_pole_ne_zero pS (by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      have h0 : q.1 0 ≤ 0 := hq
      have hpS : pS.1 0 = -1 ∧ pS.1 1 = 0 ∧ pS.1 2 = 0 ∧ pS.1 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
      simp only [RCLike.inner_apply, conj_trivial, hpS.1, hpS.2.1, hpS.2.2.1, hpS.2.2.2]
      linarith) ht
  set c : E := (Fp pEq)⁻¹ * Fm pEq
  have hc_ker : π c = 1 := by
    simp [c, map_mul, map_inv, hFp_p pEq (by simp [Dp, pEq, mkVec4]), hFm_p pEq (by simp [Dm, pEq, mkVec4])]
  have hagree : ∀ q : S3, q.1 0 = 0 → Fp q = Fm q * c⁻¹ := by
    intro q hq
    obtain ⟨γ, hγ_c, hγ_0, hγ0, hγ1⟩ := exists_path_S2 pEq q rfl hq
    set g : ℝ → E := fun t => (Fp (γ t))⁻¹ * Fm (γ t)
    have hg_c : Continuous (fun u : Set.Icc (0 : ℝ) 1 => g u.1) :=
      ((hFp_c.comp hγ_c fun t ht => by simp [Dp, hγ_0 t ht]).inv.mul
       (hFm_c.comp hγ_c fun t ht => by simp [Dm, hγ_0 t ht])).domRestrict
    have hg_ker : ∀ u : Set.Icc (0 : ℝ) 1, π (g u.1) = 1 := fun u => by
      simp [g, map_mul, map_inv, hFp_p (γ u.1) (by simp [Dp, hγ_0 u.1 u.2]),
        hFm_p (γ u.1) (by simp [Dm, hγ_0 u.1 u.2])]
    have hopen : IsOpen {u : Set.Icc (0 : ℝ) 1 | g u.1 = c} := by
      rw [isOpen_iff_mem_nhds]; intro u hu
      have hpre : (fun w : Set.Icc (0 : ℝ) 1 => c⁻¹ * g w.1) ⁻¹' V ∈ nhds u :=
        (hV_open.preimage (continuous_const.mul hg_c)).mem_nhds (by
          change c⁻¹ * g u.1 ∈ V; rw [hu, inv_mul_cancel]; exact hV_one)
      refine Filter.mem_of_superset hpre fun w hw => ?_
      change c⁻¹ * g w.1 ∈ V at hw
      exact (eq_of_inv_mul_eq_one (hV_ker _ hw (by simp [map_mul, map_inv, hc_ker, hg_ker w]))).symm
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hall := (isClopen_iff.mp ⟨isClosed_singleton.preimage hg_c, hopen⟩).resolve_left fun he => by
      have h0 : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ {u | g u.1 = c} := by
        change g 0 = c; simp [g, hγ0, c]
      exact (Set.eq_empty_iff_forall_notMem.mp he) _ h0
    have hd : (Fp q)⁻¹ * Fm q = c := by
      have h1 : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ (fun u : Set.Icc (0 : ℝ) 1 => g u.1) ⁻¹' {c} := by
        rw [hall]; trivial
      change g 1 = c at h1; dsimp only [g] at h1; rwa [hγ1] at h1
    calc Fp q = Fp q * ((Fp q)⁻¹ * Fm q) * c⁻¹ := by rw [hd, mul_inv_cancel_right]
      _ = Fm q * c⁻¹ := by simp
  let F : S3 → E := fun q => if 0 ≤ q.1 0 then Fp q else Fm q * c⁻¹
  refine ⟨F, ?_, ?_⟩
  · rw [← continuousOn_univ, show (Set.univ : Set S3) = Dp ∪ Dm by ext q; simp [Dp, Dm, le_total]]
    refine ContinuousOn.union_of_isClosed
      (hFp_c.congr fun q hq => if_pos hq)
      ((hFm_c.mul continuousOn_const).congr fun q hq => by
        change F q = Fm q * c⁻¹; dsimp only [F]; by_cases h : 0 ≤ q.1 0
        · rw [if_pos h]; exact hagree q (le_antisymm hq h)
        · rw [if_neg h])
      hDp_cl hDm_cl
  · intro q; dsimp only [F]; by_cases h : 0 ≤ q.1 0
    · rw [if_pos h]; exact hFp_p q h
    · rw [if_neg h, map_mul, map_inv, hc_ker, inv_one, mul_one]; exact hFm_p q (le_of_not_ge h)

abbrev S1 := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

instance : CommGroup S1 where
  one := ⟨(1, 0), by norm_num⟩
  mul a b := ⟨(a.1.1 * b.1.1 - a.1.2 * b.1.2, a.1.1 * b.1.2 + a.1.2 * b.1.1), by nlinarith [a.2, b.2]⟩
  inv a := ⟨(a.1.1, -a.1.2), by nlinarith [a.2]⟩
  mul_assoc a b c := Subtype.ext (Prod.ext
    (by change (a.1.1 * b.1.1 - a.1.2 * b.1.2) * c.1.1 - (a.1.1 * b.1.2 + a.1.2 * b.1.1) * c.1.2 =
          a.1.1 * (b.1.1 * c.1.1 - b.1.2 * c.1.2) - a.1.2 * (b.1.1 * c.1.2 + b.1.2 * c.1.1); ring)
    (by change (a.1.1 * b.1.1 - a.1.2 * b.1.2) * c.1.2 + (a.1.1 * b.1.2 + a.1.2 * b.1.1) * c.1.1 =
          a.1.1 * (b.1.1 * c.1.2 + b.1.2 * c.1.1) + a.1.2 * (b.1.1 * c.1.1 - b.1.2 * c.1.2); ring))
  one_mul a := Subtype.ext (Prod.ext (by change 1 * a.1.1 - 0 * a.1.2 = a.1.1; ring)
                                     (by change 1 * a.1.2 + 0 * a.1.1 = a.1.2; ring))
  mul_one a := Subtype.ext (Prod.ext (by change a.1.1 * 1 - a.1.2 * 0 = a.1.1; ring)
                                     (by change a.1.1 * 0 + a.1.2 * 1 = a.1.2; ring))
  inv_mul_cancel a := Subtype.ext (Prod.ext (by change a.1.1 * a.1.1 - (-a.1.2) * a.1.2 = 1; nlinarith [a.2])
                                            (by change a.1.1 * a.1.2 + (-a.1.2) * a.1.1 = 0; ring))
  mul_comm a b := Subtype.ext (Prod.ext
    (by change a.1.1 * b.1.1 - a.1.2 * b.1.2 = b.1.1 * a.1.1 - b.1.2 * a.1.2; ring)
    (by change a.1.1 * b.1.2 + a.1.2 * b.1.1 = b.1.1 * a.1.2 + b.1.2 * a.1.1; ring))

instance : ContinuousMul S1 :=
  ⟨Continuous.subtype_mk
    ((((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
       (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).sub
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).mul
       (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
     (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
       (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).mul
       (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))) _⟩

instance : ContinuousInv S1 :=
  ⟨Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg) _⟩

def eS1 : Multiplicative ℝ →* S1 where
  toFun θ := ⟨(Real.cos (Multiplicative.toAdd θ / 2), Real.sin (Multiplicative.toAdd θ / 2)), by
    simp⟩
  map_one' := Subtype.ext (Prod.ext (by simp; rfl) (by simp; rfl))
  map_mul' a b := Subtype.ext (Prod.ext
    (by simp [toAdd_mul, add_div, Real.cos_add]; rfl)
    (by simp [toAdd_mul, add_div, Real.sin_add]; change _ = Real.cos _ * Real.sin _ + Real.sin _ * Real.cos _; ring))

lemma lift_S1 (x y : S3 → ℝ) (hx : Continuous x) (hy : Continuous y)
    (hxy : ∀ q : S3, x q ^ 2 + y q ^ 2 = 1) :
    ∃ θ : S3 → ℝ, Continuous θ ∧
      (∀ q : S3, Real.cos (θ q / 2) = x q) ∧ (∀ q : S3, Real.sin (θ q / 2) = y q) := by
  have hsurj : Function.Surjective eS1 := by
    rintro ⟨⟨a, b⟩, hab⟩
    have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    by_cases hb : 0 ≤ b
    · refine ⟨Multiplicative.ofAdd (2 * Real.arccos a), Subtype.ext (Prod.ext
        (by simp [eS1, Real.cos_arccos ha.1 ha.2])
        (by simp only [eS1, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
              show 2 * Real.arccos a / 2 = Real.arccos a by ring, Real.sin_arccos,
              show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]))⟩
    · push Not at hb
      refine ⟨Multiplicative.ofAdd (-(2 * Real.arccos a)), Subtype.ext (Prod.ext
        (by simp only [eS1, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
              show -(2 * Real.arccos a) / 2 = -Real.arccos a by ring, Real.cos_neg,
              Real.cos_arccos ha.1 ha.2])
        (by simp only [eS1, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
              show -(2 * Real.arccos a) / 2 = -Real.arccos a by ring, Real.sin_neg, Real.sin_arccos,
              show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg hb, neg_neg]))⟩
  have hV_ker : ∀ θ : Multiplicative ℝ, |Multiplicative.toAdd θ| < Real.pi → eS1 θ = 1 → θ = 1 := by
    intro θ hθ heq
    have hsin : Real.sin (Multiplicative.toAdd θ / 2) = 0 := congrArg (fun z : S1 => z.1.2) heq
    have hbd : |Multiplicative.toAdd θ / 2| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hlt := abs_lt.mp hbd
    have h0 : Multiplicative.toAdd θ / 2 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hn | hp
      · linarith [Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith [Real.pi_pos])]
      · linarith [Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])]
    have h0' : Multiplicative.toAdd θ = 0 := by linarith
    exact Multiplicative.toAdd.injective (by simp [h0'])
  have : T2Space (Multiplicative ℝ) := TopologicalSpace.t2Space_of_metrizableSpace
  obtain ⟨F, hFc, hFp⟩ := lift_on_S3 eS1 hsurj {z : S1 | 0 < z.1.1}
    (fun z => Multiplicative.ofAdd (2 * Real.arcsin z.1.2))
    (continuous_ofAdd.comp (continuous_const.mul
      (Real.continuous_arcsin.comp (continuous_snd.comp continuous_subtype_val)))).continuousOn
    (fun ⟨⟨a, b⟩, hab⟩ ha => Subtype.ext (Prod.ext
      (by simp only [eS1, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
            show 2 * Real.arcsin b / 2 = Real.arcsin b by ring, Real.cos_arcsin,
            show 1 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq (le_of_lt ha)])
      (by simp only [eS1, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
            show 2 * Real.arcsin b / 2 = Real.arcsin b by ring,
            Real.sin_arcsin (by nlinarith) (by nlinarith)])))
    (fun z => 1 - z.1.1) (continuous_const.sub (continuous_fst.comp continuous_subtype_val))
    (by change 1 - 1 = 0; ring) 1 zero_lt_one (fun z hz => by change 0 < z.1.1; linarith)
    {θ : Multiplicative ℝ | |Multiplicative.toAdd θ| < Real.pi}
    (isOpen_lt (continuous_abs.comp continuous_toAdd) continuous_const) (by simp [Real.pi_pos]) hV_ker
    (fun q => ⟨(x q, y q), hxy q⟩) (Continuous.subtype_mk (hx.prodMk hy) _)
  exact ⟨fun q => Multiplicative.toAdd (F q), hFc,
    fun q => congrArg (fun z : S1 => z.1.1) (hFp q),
    fun q => congrArg (fun z : S1 => z.1.2) (hFp q)⟩

/-! ### Part 4: `P`, `Q`, `R(θ)`, `Q16`, and the main contradiction -/

private lemma norm_pair_lin (i j : Fin 9) (hij : i ≠ j) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • e9 i + b • e9 j‖ = 1 := by
  have hsq : ‖a • e9 i + b • e9 j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    have ho : inner ℝ (e9 i) (e9 j) = 0 := by simp [PiLp.inner_apply, e9, hij]
    have ho' : inner ℝ (e9 j) (e9 i) = 0 := by rw [real_inner_comm]; exact ho
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, norm_e9, one_pow, mul_one, ho, ho']
    linarith
  nlinarith [norm_nonneg (a • e9 i + b • e9 j)]

def RSpin (θ : ℝ) : Spin9 :=
  reflPair (Real.cos (θ / 2) • e9 7 + Real.sin (θ / 2) • e9 8) (e9 7)
    (norm_pair_lin 7 8 (by decide) _ _ (by linarith [Real.sin_sq_add_cos_sq (θ / 2)])) (norm_e9 7)

lemma RSpin_val (θ : ℝ) :
    (RSpin θ).1 = Real.cos (θ / 2) • (1 : Cl09) + Real.sin (θ / 2) • (L 7 * L 8) := by
  change vecEmbed (Real.cos (θ / 2) • e9 7 + Real.sin (θ / 2) • e9 8) * vecEmbed (-e9 7) = _
  rw [vecEmbed_add, vecEmbed_smul, vecEmbed_smul, vecEmbed_neg, vecEmbed_e9, vecEmbed_e9,
    add_mul, cl_mul_neg, cl_mul_neg, cl_smul_mul, cl_smul_mul, L_mul_self,
    L_mul_L_of_ne (by decide : (8 : Fin 9) ≠ 7), smul_neg, smul_neg, neg_neg, neg_neg]

lemma RSpin_mul (θ₁ θ₂ : ℝ) : RSpin θ₁ * RSpin θ₂ = RSpin (θ₁ + θ₂) :=
  Subtype.ext <| by
    change (RSpin θ₁).1 * (RSpin θ₂).1 = (RSpin (θ₁ + θ₂)).1
    rw [RSpin_val, RSpin_val, RSpin_val]
    simp only [add_mul, mul_add, cl_smul_mul, cl_mul_smul, cl_one_mul, cl_mul_one, smul_smul,
      L78_sq, smul_neg, add_div, Real.cos_add, Real.sin_add]
    module

lemma RSpin_zero : RSpin 0 = 1 := Subtype.ext (by
  change (RSpin 0).1 = 1; rw [RSpin_val]; simp [cl_zero_smul])

lemma RSpin_neg_one_iff {θ : ℝ} (h : RSpin θ = spinNegOne) : Real.cos (θ / 2) = -1 := by
  have hv := congrArg (fun x : Spin9 => (x.1 (delta emptyMask)) emptyMask) h
  rw [RSpin_val, add_apply, smul_apply, smul_apply, one_apply_eq_self, L78_delta_empty] at hv
  simpa [spinNegOne, delta_apply, emptyMask_ne_pair78] using hv

def PFlip : Spin9 := ⟨L 1 * L 5 * L 6 * L 8, by
  have h15 : L 1 * L 5 ∈ spin9Submonoid :=
    Submonoid.subset_closure ⟨e9 1, e9 5, norm_e9 1, norm_e9 5, by simp [vecEmbed_e9]⟩
  have h68 : L 6 * L 8 ∈ spin9Submonoid :=
    Submonoid.subset_closure ⟨e9 6, e9 8, norm_e9 6, norm_e9 8, by simp [vecEmbed_e9]⟩
  simpa [cl_mul_assoc] using spin9Submonoid.mul_mem h15 h68⟩

def rot90 : Spin9 :=
  reflPair ((1 / Real.sqrt 2) • e9 2 + (1 / Real.sqrt 2) • e9 3) (e9 2)
    (norm_pair_lin 2 3 (by decide) _ _ (by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith))
    (norm_e9 2)

lemma rot90_val : rot90.1 = (1 / Real.sqrt 2) • ((1 : Cl09) + L 2 * L 3) := by
  change vecEmbed ((1 / Real.sqrt 2) • e9 2 + (1 / Real.sqrt 2) • e9 3) * vecEmbed (-e9 2) = _
  rw [vecEmbed_add, vecEmbed_smul, vecEmbed_smul, vecEmbed_neg, vecEmbed_e9, vecEmbed_e9,
    add_mul, cl_mul_neg, cl_mul_neg, cl_smul_mul, cl_smul_mul, L_mul_self,
    L_mul_L_of_ne (by decide : (3 : Fin 9) ≠ 2), smul_neg, smul_neg, neg_neg, neg_neg, smul_add]

def PSpin : Spin9 := PFlip * rot90
def QSpin : Spin9 := ⟨L 0 * L 1 * L 2 * L 8, by
  have h01 : L 0 * L 1 ∈ spin9Submonoid :=
    Submonoid.subset_closure ⟨e9 0, e9 1, norm_e9 0, norm_e9 1, by simp [vecEmbed_e9]⟩
  have h28 : L 2 * L 8 ∈ spin9Submonoid :=
    Submonoid.subset_closure ⟨e9 2, e9 8, norm_e9 2, norm_e9 8, by simp [vecEmbed_e9]⟩
  simpa [cl_mul_assoc] using spin9Submonoid.mul_mem h01 h28⟩

private lemma quad_mul_L_comm (a b c d j : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (L a * L b * L c * L d) * L j =
      (if j = a ∨ j = b ∨ j = c ∨ j = d then (-1 : ℝ) else 1) • (L j * (L a * L b * L c * L d)) := by
  have hm : ∀ k : Fin 9, L k * L j = (if j = k then (1 : ℝ) else -1) • (L j * L k) := fun k => by
    by_cases h : j = k
    · subst h; simp
    · simp only [h, ite_false, cl_neg_one_smul, L_mul_L_of_ne (Ne.symm h)]
  calc (L a * L b * L c * L d) * L j
      = L a * L b * L c * (L d * L j) := cl_mul_assoc _ _ _
    _ = (if j = d then (1 : ℝ) else -1) • (L a * L b * (L c * L j) * L d) := by
          rw [hm d]; simp only [cl_mul_smul, cl_mul_assoc]
    _ = ((if j = d then (1 : ℝ) else -1) * (if j = c then 1 else -1)) •
          (L a * (L b * L j) * L c * L d) := by
          rw [hm c]; simp only [cl_mul_smul, cl_smul_mul, smul_smul, cl_mul_assoc]
    _ = ((if j = d then (1 : ℝ) else -1) * (if j = c then 1 else -1) * (if j = b then 1 else -1)) •
          ((L a * L j) * L b * L c * L d) := by
          rw [hm b]; simp only [cl_mul_smul, cl_smul_mul, smul_smul, cl_mul_assoc]
    _ = ((if j = d then (1 : ℝ) else -1) * (if j = c then 1 else -1) *
          (if j = b then 1 else -1) * (if j = a then 1 else -1)) •
          (L j * (L a * L b * L c * L d)) := by
          rw [hm a]; simp only [cl_smul_mul, smul_smul, cl_mul_assoc]
    _ = _ := by
          congr 1
          by_cases hja : j = a
          · subst hja; simp [hab, hac, had]
          · by_cases hjb : j = b
            · subst hjb; simp [hja, hbc, hbd]
            · by_cases hjc : j = c
              · subst hjc; simp [hja, hjb, hcd]
              · by_cases hjd : j = d
                · subst hjd; simp [hja, hjb, hjc]
                · simp [hja, hjb, hjc, hjd]

private lemma quad_sq (a b c d : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (L a * L b * L c * L d) * (L a * L b * L c * L d) = 1 := by
  have h1 : (L a * L b * L c * L d) * L a = -(L a * (L a * L b * L c * L d)) := by
    simpa [cl_neg_one_smul] using quad_mul_L_comm a b c d a hab hac had hbc hbd hcd
  calc (L a * L b * L c * L d) * (L a * L b * L c * L d)
      = ((L a * L b * L c * L d) * L a) * (L b * L c * L d) := by simp only [cl_mul_assoc]
    _ = -(L a * L a) * (L b * L c * L d * (L b * L c * L d)) := by
          rw [h1]; simp only [cl_neg_mul, cl_mul_assoc]
    _ = (L b * L c * L d) * (L b * L c * L d) := by
          rw [L_mul_self, neg_neg, cl_one_mul]
    _ = L b * L c * (L d * L b) * L c * L d := by simp only [cl_mul_assoc]
    _ = -(L b * (L c * L b) * L d * L c * L d) := by
          rw [L_mul_L_of_ne hbd.symm]; simp only [cl_mul_neg, cl_neg_mul, cl_mul_assoc]
    _ = (L b * L b) * (L c * (L d * L c) * L d) := by
          rw [L_mul_L_of_ne hbc.symm]; simp only [cl_mul_neg, cl_neg_mul, neg_neg, cl_mul_assoc]
    _ = (L c * L c) * (L d * L d) := by
          rw [L_mul_self, cl_neg_one_mul, L_mul_L_of_ne hcd.symm]
          simp only [cl_mul_neg, cl_neg_mul, neg_neg, cl_mul_assoc]
    _ = 1 := by rw [L_mul_self, L_mul_self, cl_neg_mul_neg, cl_one_mul]

lemma PFlip_sq : PFlip * PFlip = 1 :=
  Subtype.ext <| quad_sq 1 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
lemma QSpin_sq : QSpin * QSpin = 1 :=
  Subtype.ext <| quad_sq 0 1 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma PFlip_comm_rot90 : PFlip * rot90 = rot90 * PFlip :=
  Subtype.ext <| by
    change PFlip.1 * rot90.1 = rot90.1 * PFlip.1; rw [rot90_val]
    have h2 : PFlip.1 * L 2 = L 2 * PFlip.1 := by
      simpa [PFlip] using quad_mul_L_comm 1 5 6 8 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h3 : PFlip.1 * L 3 = L 3 * PFlip.1 := by
      simpa [PFlip] using quad_mul_L_comm 1 5 6 8 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [cl_mul_smul, cl_smul_mul, mul_add, add_mul, cl_mul_one, cl_one_mul,
      ← cl_mul_assoc, h2, cl_mul_assoc, h3, ← cl_mul_assoc]

lemma rot90_pow_four : rot90 * rot90 * rot90 * rot90 = spinNegOne :=
  Subtype.ext <| by
    have h23_sq : (L 2 * L 3) * (L 2 * L 3) = -1 := by
      calc (L 2 * L 3) * (L 2 * L 3) = L 2 * (L 3 * L 2) * L 3 := by simp only [cl_mul_assoc]
        _ = -((L 2 * L 2) * (L 3 * L 3)) := by
              rw [L_mul_L_of_ne (by decide : (3 : Fin 9) ≠ 2)]
              simp only [cl_mul_neg, cl_neg_mul, cl_mul_assoc]
        _ = -1 := by rw [L_mul_self, L_mul_self, cl_neg_mul_neg, cl_one_mul]
    have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith
    have hsq : rot90.1 * rot90.1 = L 2 * L 3 := by
      rw [rot90_val, cl_smul_mul, cl_mul_smul, smul_smul, h2, add_mul, mul_add, mul_add,
        cl_one_mul, cl_mul_one, cl_one_mul, h23_sq,
        show (1 : Cl09) + L 2 * L 3 + (L 2 * L 3 + -1) = (2 : ℝ) • (L 2 * L 3) by
          rw [cl_two_smul]; abel, smul_smul]; norm_num
    change rot90.1 * rot90.1 * rot90.1 * rot90.1 = -(1 : Cl09)
    calc rot90.1 * rot90.1 * rot90.1 * rot90.1
        = (rot90.1 * rot90.1) * (rot90.1 * rot90.1) := by simp only [cl_mul_assoc]
      _ = (L 2 * L 3) * (L 2 * L 3) := by rw [hsq]
      _ = -1 := h23_sq

lemma PSpin_pow_four : PSpin * PSpin * PSpin * PSpin = spinNegOne := by
  have hc : rot90 * PFlip = PFlip * rot90 := PFlip_comm_rot90.symm
  have h1 : ∀ x : Spin9, rot90 * (PFlip * x) = PFlip * (rot90 * x) := fun x => by
    rw [← mul_assoc, hc, mul_assoc]
  unfold PSpin
  calc PFlip * rot90 * (PFlip * rot90) * (PFlip * rot90) * (PFlip * rot90)
      = PFlip * (rot90 * (PFlip * (rot90 * (PFlip * (rot90 * (PFlip * rot90)))))) := by
          simp only [mul_assoc]
    _ = PFlip * (PFlip * (PFlip * (PFlip * (rot90 * (rot90 * (rot90 * rot90)))))) := by
          rw [h1, h1, h1, h1, h1, h1]
    _ = (PFlip * PFlip) * (PFlip * PFlip) * (rot90 * rot90 * rot90 * rot90) := by
          simp only [mul_assoc]
    _ = spinNegOne := by rw [PFlip_sq, rot90_pow_four, one_mul, one_mul]

private lemma quad_mul_L78_neg (x : Cl09) (h7 : x * L 7 = L 7 * x) (h8 : x * L 8 = -(L 8 * x)) :
    x * (L 7 * L 8) = -(L 7 * L 8) * x := by
  calc x * (L 7 * L 8) = (x * L 7) * L 8 := (cl_mul_assoc _ _ _).symm
    _ = L 7 * (x * L 8) := by rw [h7, cl_mul_assoc]
    _ = -(L 7 * L 8) * x := by rw [h8, cl_mul_neg, cl_neg_mul, cl_mul_assoc]

lemma PSpin_mul_RSpin (θ : ℝ) : PSpin * RSpin θ = RSpin (-θ) * PSpin :=
  Subtype.ext <| by
    have hflip : PFlip.1 * (L 7 * L 8) = -(L 7 * L 8) * PFlip.1 := quad_mul_L78_neg PFlip.1
      (by simpa [PFlip] using quad_mul_L_comm 1 5 6 8 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by simpa [PFlip, cl_neg_one_smul] using quad_mul_L_comm 1 5 6 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hc : ∀ (a b : Fin 9), a ∈ ({2, 3} : Finset (Fin 9)) → b ∈ ({7, 8} : Finset (Fin 9)) →
        L a * L b = -(L b * L a) := fun a b ha hb => L_mul_L_of_ne (by fin_cases ha <;> fin_cases hb <;> decide)
    have h23 : (L 2 * L 3) * (L 7 * L 8) = (L 7 * L 8) * (L 2 * L 3) := by
      calc (L 2 * L 3) * (L 7 * L 8) = L 2 * (L 3 * L 7) * L 8 := by simp only [cl_mul_assoc]
        _ = -(L 2 * L 7 * (L 3 * L 8)) := by rw [hc 3 7 (by simp) (by simp)]; simp only [cl_mul_neg, cl_neg_mul, cl_mul_assoc]
        _ = L 2 * L 7 * (L 8 * L 3) := by rw [hc 3 8 (by simp) (by simp)]; simp only [cl_mul_neg, neg_neg]
        _ = -(L 7 * (L 2 * L 8) * L 3) := by rw [hc 2 7 (by simp) (by simp)]; simp only [cl_neg_mul, cl_mul_assoc]
        _ = (L 7 * L 8) * (L 2 * L 3) := by rw [hc 2 8 (by simp) (by simp)]; simp only [cl_mul_neg, cl_neg_mul, neg_neg, cl_mul_assoc]
    have hrot : rot90.1 * (L 7 * L 8) = (L 7 * L 8) * rot90.1 := by
      rw [rot90_val, cl_smul_mul, cl_mul_smul, add_mul, mul_add, cl_one_mul, cl_mul_one, h23]
    change (PFlip.1 * rot90.1) * (RSpin θ).1 = (RSpin (-θ)).1 * (PFlip.1 * rot90.1)
    rw [RSpin_val, RSpin_val, neg_div, Real.cos_neg, Real.sin_neg,
      mul_add, add_mul, cl_mul_smul, cl_smul_mul, cl_mul_smul, cl_smul_mul,
      cl_mul_one, cl_one_mul, cl_neg_smul]
    congr 1
    rw [cl_mul_assoc, hrot, ← cl_mul_assoc, hflip, cl_neg_mul, cl_neg_mul, cl_mul_assoc, smul_neg]

lemma QSpin_mul_RSpin (θ : ℝ) : QSpin * RSpin θ = RSpin (-θ) * QSpin :=
  Subtype.ext <| by
    have hQ : QSpin.1 * (L 7 * L 8) = -(L 7 * L 8) * QSpin.1 := quad_mul_L78_neg QSpin.1
      (by simpa [QSpin] using quad_mul_L_comm 0 1 2 8 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by simpa [QSpin, cl_neg_one_smul] using quad_mul_L_comm 0 1 2 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    change QSpin.1 * (RSpin θ).1 = (RSpin (-θ)).1 * QSpin.1
    rw [RSpin_val, RSpin_val, neg_div, Real.cos_neg, Real.sin_neg,
      mul_add, add_mul, cl_mul_smul, cl_smul_mul, cl_mul_smul, cl_smul_mul,
      cl_mul_one, cl_one_mul, cl_neg_smul, hQ, cl_neg_mul, smul_neg]

private lemma read_rho_col (H : Spin9) (i : Fin 9) (j : Fin 7) :
    (rho H).1 i (Fin.castAdd 2 j) =
      ((H.1 * L (Fin.castAdd 2 j) * ContinuousLinearMap.adjoint H.1) (delta emptyMask))
        (flipMask i emptyMask) := by
  have hc := rho_conj H (e9 (Fin.castAdd 2 j)); rw [vecEmbed_e9] at hc
  rw [hc, read_vecEmbed]; simp [Matrix.mulVec, dotProduct, e9]

private lemma read_L_col (k i : Fin 9) :
    (L k (delta emptyMask)) (flipMask i emptyMask) = if k = i then 1 else 0 := by
  rw [L_delta, sgnL_empty, one_smul, delta_apply]
  by_cases hki : k = i
  · subst hki; simp
  · have hne : flipMask i emptyMask ≠ flipMask k emptyMask := fun h => by
      have := congrFun h i; simp [flipMask, emptyMask, Ne.symm hki] at this
    simp [hki, hne]

lemma rho_PSpin_first7 :
    ∀ (i : Fin 9) (j : Fin 7), (rho PSpin).1 i (Fin.castAdd 2 j) =
      if h : i.val < 7 then MA ⟨i.val, h⟩ j else 0 := by
  have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith
  have hadj : ContinuousLinearMap.adjoint rot90.1 = (1 / Real.sqrt 2) • ((1 : Cl09) - L 2 * L 3) := by
    rw [rot90_val, map_smul, map_add, cl_adj_one, cl_adj_mul, L_adjoint, L_adjoint,
      cl_neg_mul_neg, L_mul_L_of_ne (by decide : (3 : Fin 9) ≠ 2), sub_eq_add_neg]
  have hrot_conj : ∀ j : Fin 9, rot90.1 * L j * ContinuousLinearMap.adjoint rot90.1 =
      if j = 2 then L 3 else if j = 3 then -L 2 else L j := by
    intro j
    have hinv := (spin9_props rot90.1 rot90.2).2.2.2.2.1
    rw [hadj, rot90_val, cl_smul_mul, cl_smul_mul, cl_mul_smul, smul_smul, hsq2]
    by_cases hj2 : j = 2
    · subst hj2; simp only [ite_true]
      have ht : ((1 : Cl09) + L 2 * L 3) * L 2 * ((1 : Cl09) - L 2 * L 3) = (2 : ℝ) • L 3 := by
        rw [add_mul, cl_one_mul,
          show (L 2 * L 3) * L 2 = L 3 by rw [cl_mul_assoc, L_mul_L_of_ne (by decide), cl_mul_neg, ← cl_mul_assoc, L_mul_self, cl_neg_one_mul, neg_neg],
          add_mul, mul_sub, cl_mul_one, mul_sub, cl_mul_one,
          show L 2 * (L 2 * L 3) = -L 3 by rw [← cl_mul_assoc, L_mul_self, cl_neg_one_mul],
          show L 3 * (L 2 * L 3) = L 2 by rw [← cl_mul_assoc, L_mul_L_of_ne (by decide), cl_neg_mul, cl_mul_assoc, L_mul_self, cl_mul_neg_one, neg_neg],
          cl_two_smul]; abel
      rw [ht, smul_smul]; norm_num
    · by_cases hj3 : j = 3
      · subst hj3; simp only [hj2, ite_false, ite_true]
        have ht : ((1 : Cl09) + L 2 * L 3) * L 3 * ((1 : Cl09) - L 2 * L 3) = (2 : ℝ) • (-L 2) := by
          rw [add_mul, cl_one_mul,
            show (L 2 * L 3) * L 3 = -L 2 by rw [cl_mul_assoc, L_mul_self, cl_mul_neg_one],
            add_mul, mul_sub, cl_mul_one, mul_sub, cl_mul_one, cl_neg_mul,
            show L 3 * (L 2 * L 3) = L 2 by rw [← cl_mul_assoc, L_mul_L_of_ne (by decide), cl_neg_mul, cl_mul_assoc, L_mul_self, cl_mul_neg_one, neg_neg],
            show L 2 * (L 2 * L 3) = -L 3 by rw [← cl_mul_assoc, L_mul_self, cl_neg_one_mul],
            cl_two_smul]; abel
        rw [ht, smul_smul]; norm_num
      · simp only [hj2, hj3, ite_false]
        have hc : (L 2 * L 3) * L j = L j * (L 2 * L 3) := by
          rw [cl_mul_assoc, L_mul_L_of_ne (Ne.symm hj3), cl_mul_neg, ← cl_mul_assoc,
            L_mul_L_of_ne (Ne.symm hj2), cl_neg_mul, neg_neg, cl_mul_assoc]
        rw [hadj, rot90_val, cl_smul_mul, cl_mul_smul, smul_smul, hsq2] at hinv
        have ht : ((1 : Cl09) + L 2 * L 3) * L j * ((1 : Cl09) - L 2 * L 3) =
            ((1 : Cl09) + L 2 * L 3) * ((1 : Cl09) - L 2 * L 3) * L j := by
          have hsub : L j * ((1 : Cl09) - L 2 * L 3) = ((1 : Cl09) - L 2 * L 3) * L j := by
            rw [mul_sub, sub_mul, cl_mul_one, cl_one_mul, hc]
          rw [cl_mul_assoc, hsub, ← cl_mul_assoc]
        rw [ht, ← cl_smul_mul, hinv, cl_one_mul]
  have hPflip_conj : ∀ k : Fin 9, PFlip.1 * L k * ContinuousLinearMap.adjoint PFlip.1 =
      (if k = 1 ∨ k = 5 ∨ k = 6 ∨ k = 8 then (-1 : ℝ) else 1) • L k := fun k => by
    rw [show PFlip.1 * L k = (if k = 1 ∨ k = 5 ∨ k = 6 ∨ k = 8 then (-1 : ℝ) else 1) • (L k * PFlip.1) from
          quad_mul_L_comm 1 5 6 8 k (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      cl_smul_mul, cl_mul_assoc]
    have hinvP : PFlip.1 * ContinuousLinearMap.adjoint PFlip.1 = 1 :=
      (spin9_props PFlip.1 PFlip.2).2.2.2.2.1
    rw [hinvP, cl_mul_one]
  intro i j; rw [read_rho_col]
  rw [show PSpin.1 * L (Fin.castAdd 2 j) * ContinuousLinearMap.adjoint PSpin.1 =
        PFlip.1 * (rot90.1 * L (Fin.castAdd 2 j) * ContinuousLinearMap.adjoint rot90.1) *
          ContinuousLinearMap.adjoint PFlip.1 by
      change (PFlip.1 * rot90.1) * L _ * ContinuousLinearMap.adjoint (PFlip.1 * rot90.1) = _
      rw [cl_adj_mul]; simp only [cl_mul_assoc], hrot_conj]
  fin_cases j
  · simp only [Fin.castAdd, Fin.castLE, Fin.mk_zero, show (0 : Fin 9) ≠ 2 by decide,
      show (0 : Fin 9) ≠ 3 by decide, ite_false, hPflip_conj 0, smul_apply, PiLp.smul_apply,
      smul_eq_mul, read_L_col]; fin_cases i <;> simp [MA]
  · simp only [Fin.castAdd, Fin.castLE, Fin.mk_one, show (1 : Fin 9) ≠ 2 by decide,
      show (1 : Fin 9) ≠ 3 by decide, ite_false, hPflip_conj 1, smul_apply, PiLp.smul_apply,
      smul_eq_mul, read_L_col]; fin_cases i <;> simp [MA]
  · change ((PFlip.1 * (if (2 : Fin 9) = 2 then L 3 else if (2 : Fin 9) = 3 then -L 2 else L 2) *
      ContinuousLinearMap.adjoint PFlip.1) (delta emptyMask)) (flipMask i emptyMask) = _
    rw [if_pos rfl, hPflip_conj 3]; simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, read_L_col]
    fin_cases i <;> simp [MA]
  · change ((PFlip.1 * (if (3 : Fin 9) = 2 then L 3 else if (3 : Fin 9) = 3 then -L 2 else L 3) *
      ContinuousLinearMap.adjoint PFlip.1) (delta emptyMask)) (flipMask i emptyMask) = _
    rw [if_neg (by decide), if_pos rfl, cl_mul_neg, cl_neg_mul, hPflip_conj 2]
    simp only [neg_apply, PiLp.neg_apply, smul_apply, PiLp.smul_apply,
      smul_eq_mul, read_L_col]; fin_cases i <;> simp [MA]
  · change ((PFlip.1 * (if (4 : Fin 9) = 2 then L 3 else if (4 : Fin 9) = 3 then -L 2 else L 4) *
      ContinuousLinearMap.adjoint PFlip.1) (delta emptyMask)) (flipMask i emptyMask) = _
    rw [if_neg (by decide), if_neg (by decide), hPflip_conj 4]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, read_L_col]; fin_cases i <;> simp [MA]
  · change ((PFlip.1 * (if (5 : Fin 9) = 2 then L 3 else if (5 : Fin 9) = 3 then -L 2 else L 5) *
      ContinuousLinearMap.adjoint PFlip.1) (delta emptyMask)) (flipMask i emptyMask) = _
    rw [if_neg (by decide), if_neg (by decide), hPflip_conj 5]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, read_L_col]; fin_cases i <;> simp [MA]
  · change ((PFlip.1 * (if (6 : Fin 9) = 2 then L 3 else if (6 : Fin 9) = 3 then -L 2 else L 6) *
      ContinuousLinearMap.adjoint PFlip.1) (delta emptyMask)) (flipMask i emptyMask) = _
    rw [if_neg (by decide), if_neg (by decide), hPflip_conj 6]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, read_L_col]; fin_cases i <;> simp [MA]

lemma rho_QSpin_first7 :
    ∀ (i : Fin 9) (j : Fin 7), (rho QSpin).1 i (Fin.castAdd 2 j) =
      if h : i.val < 7 then MB ⟨i.val, h⟩ j else 0 := by
  intro i j; rw [read_rho_col]
  have hQinv : QSpin.1 * ContinuousLinearMap.adjoint QSpin.1 = 1 :=
    (spin9_props QSpin.1 QSpin.2).2.2.2.2.1
  have hQconj : QSpin.1 * L (Fin.castAdd 2 j) * ContinuousLinearMap.adjoint QSpin.1 =
      (if Fin.castAdd 2 j = (0 : Fin 9) ∨ Fin.castAdd 2 j = 1 ∨ Fin.castAdd 2 j = 2 ∨
          Fin.castAdd 2 j = 8 then (-1 : ℝ) else 1) • L (Fin.castAdd 2 j) := by
    rw [show QSpin.1 * L (Fin.castAdd 2 j) =
          (if Fin.castAdd 2 j = (0 : Fin 9) ∨ Fin.castAdd 2 j = 1 ∨ Fin.castAdd 2 j = 2 ∨
              Fin.castAdd 2 j = 8 then (-1 : ℝ) else 1) • (L (Fin.castAdd 2 j) * QSpin.1) from
          quad_mul_L_comm 0 1 2 8 (Fin.castAdd 2 j) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      cl_smul_mul, cl_mul_assoc, hQinv, cl_mul_one]
  rw [hQconj]; simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, read_L_col]
  fin_cases j <;> fin_cases i <;> simp [MB]

lemma MA_mul_transpose : MA * MA.transpose = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MA, Matrix.mul_apply, Fin.sum_univ_succ]
lemma MB_mul_transpose : MB * MB.transpose = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MB, Matrix.mul_apply, Fin.sum_univ_succ]

lemma actA_continuous : Continuous actA := by
  have hc : ∀ i : Fin 4, Continuous (fun q : S3 => q.1 i) :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    (continuous_pi fun i => ?_)) _
  fin_cases i <;> dsimp [qmul, mkVec4] <;> fun_prop

lemma actB_continuous : Continuous actB := by
  have hc : ∀ i : Fin 4, Continuous (fun q : S3 => q.1 i) :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    (continuous_pi fun i => ?_)) _
  fin_cases i <;> dsimp [qmul, mkVec4] <;> fun_prop

lemma actA_four_eq_actB_two (q : S3) : actA (actA (actA (actA q))) = actB (actB q) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs]; norm_num
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [actA, actB, qmul, qA, qB, mkVec4] <;> field_simp [hne] <;>
    (ring_nf; try rw [hs4]; try ring)

def powA (n : Fin 8) : Vec4 :=
  let s := 1 / Real.sqrt 2
  match n with
  | 0 => mkVec4 1 0 0 0 | 1 => mkVec4 s 0 0 s | 2 => mkVec4 0 0 0 1 | 3 => mkVec4 (-s) 0 0 s
  | 4 => mkVec4 (-1) 0 0 0 | 5 => mkVec4 (-s) 0 0 (-s) | 6 => mkVec4 0 0 0 (-1) | 7 => mkVec4 s 0 0 (-s)

lemma norm_powA (n : Fin 8) : ‖powA n‖ = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : ‖powA n‖ ^ 2 = 1 := by
    fin_cases n <;> simp [powA, norm_sq_mkVec4] <;> field_simp [hne] <;> linarith
  nlinarith [norm_nonneg (powA n)]

def q16 : Fin 8 × Bool → S3
  | (n, false) => ⟨powA n, by rw [Metric.mem_sphere, dist_zero_right, norm_powA]⟩
  | (n, true) => ⟨qmul (powA n) qB, by
      rw [Metric.mem_sphere, dist_zero_right, norm_qmul, norm_powA, norm_qB, mul_one]⟩

private def add1Fin8 : Fin 8 → Fin 8
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 0

private def sub1Fin8 : Fin 8 → Fin 8
  | 0 => 7 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6

def mulA16 : Fin 8 × Bool ≃ Fin 8 × Bool :=
  ⟨fun | (n, false) => (add1Fin8 n, false) | (n, true) => (sub1Fin8 n, true),
   fun | (n, false) => (sub1Fin8 n, false) | (n, true) => (add1Fin8 n, true),
   fun | (n, false) => by fin_cases n <;> decide | (n, true) => by fin_cases n <;> decide,
   fun | (n, false) => by fin_cases n <;> decide | (n, true) => by fin_cases n <;> decide⟩

def mulB16 : Fin 8 × Bool ≃ Fin 8 × Bool :=
  ⟨fun | (n, false) => (n, true) | (n, true) => (n + 4, false),
   fun | (n, false) => (n + 4, true) | (n, true) => (n, false),
   fun | (n, false) => by simp | (n, true) => by fin_cases n <;> decide,
   fun | (n, false) => by fin_cases n <;> decide | (n, true) => by simp⟩

lemma actA_q16 (t : Fin 8 × Bool) : actA (q16 t) = q16 (mulA16 t) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rcases t with ⟨n, b⟩; apply Subtype.ext; ext i
  cases b <;> fin_cases n <;> fin_cases i <;>
    simp [actA, q16, mulA16, add1Fin8, sub1Fin8, powA, qmul, qA, qB, mkVec4] <;>
    field_simp [hne] <;> linarith [hs]

lemma actB_q16 (t : Fin 8 × Bool) : actB (q16 t) = q16 (mulB16 t) := by
  rcases t with ⟨n, b⟩; apply Subtype.ext; ext i
  cases b <;> fin_cases n <;> fin_cases i <;> simp [actB, q16, mulB16, powA, qmul, qB, mkVec4]

/-- Main theorem of Section 3: no continuous `SO(9)`-valued equivariant map on `S^3` exists. -/
theorem sec3_spin9_no_equivariant_SO9
    (G : A178207Common.S3 → Matrix (Fin 9) (Fin 9) ℝ)
    (hG_cont : Continuous G)
    (hG_orth : ∀ q : A178207Common.S3, (G q).transpose * (G q) = 1)
    (hG_det : ∀ q : A178207Common.S3, (G q).det = 1)
    (hG_A : ∀ q : A178207Common.S3,
      A178207Common.first7 (G (A178207Common.actA q)) = A178207Common.first7 (G q) * A178207Common.MA)
    (hG_B : ∀ q : A178207Common.S3,
      A178207Common.first7 (G (A178207Common.actB q)) = A178207Common.first7 (G q) * A178207Common.MB) :
    False := by
  obtain ⟨Gt, hGt_c, hGt_p⟩ := lift_on_S3 rho rho_surjective U_SO9 spinSec spinSec_continuousOn
    (fun M _ => spinSec_spec M)
    (fun M => ∑ i : Fin 9, ∑ j : Fin 9, (M.1 i j - (1 : Matrix (Fin 9) (Fin 9) ℝ) i j) ^ 2)
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((cont_so9_entry i j).sub continuous_const).pow 2)
    (by simp [show (1 : SO9).1 = (1 : Matrix (Fin 9) (Fin 9) ℝ) from rfl]) (eps0 ^ 2) (by norm_num [eps0])
    (fun M hM j => by
      have hle : ‖matCol M.1 j - e9 j‖ ^ 2 ≤
          ∑ i : Fin 9, ∑ k : Fin 9, (M.1 i k - (1 : Matrix (Fin 9) (Fin 9) ℝ) i k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [matCol, e9, Matrix.one_apply, Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun k => (M.1 i k - (1 : Matrix (Fin 9) (Fin 9) ℝ) i k) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [norm_nonneg (matCol M.1 j - e9 j), show 0 < eps0 by norm_num [eps0]])
    {x : Spin9 | ‖x.1 (delta emptyMask) - delta emptyMask‖ < 1}
    (isOpen_lt (((ContinuousLinearMap.apply ℝ W (delta emptyMask)).continuous.comp
      continuous_subtype_val).sub continuous_const).norm continuous_const)
    (by simp)
    (fun x hx hrho => by
      rcases spin9_ker_eq_pm_one x hrho with rfl | rfl
      · rfl
      · exfalso
        have h2 : ‖spinNegOne.1 (delta emptyMask) - delta emptyMask‖ = 2 := by
          change ‖-(delta emptyMask) - delta emptyMask‖ = 2
          rw [show -(delta emptyMask) - delta emptyMask = (-2 : ℝ) • delta emptyMask by
                rw [neg_smul, two_smul ℝ]; abel, norm_smul, norm_delta]; norm_num
        linarith [show ‖spinNegOne.1 (delta emptyMask) - delta emptyMask‖ < 1 from hx])
    (fun q => ⟨G q, hG_orth q, hG_det q⟩) (Continuous.subtype_mk hG_cont _)
  have hfirst7_fix : ∀ (H : Spin9) (M7 : Matrix (Fin 7) (Fin 7) ℝ)
      (hH : ∀ i : Fin 9, ∀ j : Fin 7, (rho H).1 i (Fin.castAdd 2 j) =
        if h : i.val < 7 then M7 ⟨i.val, h⟩ j else 0)
      (hM7 : M7 * M7.transpose = 1) (act : S3 → S3)
      (hact : ∀ q : S3, first7 (G (act q)) = first7 (G q) * M7)
      (q : S3) (j : Fin 7) (i : Fin 9),
      (rho ((Gt q)⁻¹ * Gt (act q) * H⁻¹)).1 i (Fin.castAdd 2 j) =
        (1 : Matrix (Fin 9) (Fin 9) ℝ) i (Fin.castAdd 2 j) := by
    intro H M7 hH hM7 act hact q j i
    have hmul7 : ∀ A : Matrix (Fin 9) (Fin 9) ℝ, first7 (A * (rho H).1) = first7 A * M7 := by
      intro A; ext r c; simp only [first7, Matrix.mul_apply, hH]
      rw [Fin.sum_univ_add (a := 7) (b := 2)]
      simp only [Fin.val_castAdd, Fin.is_lt, dite_true, Fin.eta, Fin.val_natAdd,
        show ∀ k : Fin 2, ¬(7 + k.val < 7) from fun k => by omega, dite_false, mul_zero,
        Finset.sum_const_zero, add_zero]
    have hinv7 : first7 (G (act q) * (rho H).1.transpose) = first7 (G q) := by
      have h1 := hmul7 (G (act q) * (rho H).1.transpose)
      rw [Matrix.mul_assoc, (rho H).2.1, Matrix.mul_one, hact q] at h1
      calc first7 (G (act q) * (rho H).1.transpose)
          = (first7 (G (act q) * (rho H).1.transpose) * M7) * M7.transpose := by
              rw [Matrix.mul_assoc, hM7, Matrix.mul_one]
        _ = first7 (G q) := by rw [← h1, Matrix.mul_assoc, hM7, Matrix.mul_one]
    have hrho_eq : (rho ((Gt q)⁻¹ * Gt (act q) * H⁻¹)).1 =
        (G q).transpose * (G (act q) * (rho H).1.transpose) := by
      simp only [map_mul, map_inv, hGt_p]
      change ((G q).transpose * G (act q)) * (rho H).1.transpose = _; exact Matrix.mul_assoc _ _ _
    rw [hrho_eq]
    have h := congrFun (congrFun (show first7 ((G q).transpose * (G (act q) * (rho H).1.transpose)) =
        (G q).transpose * first7 (G (act q) * (rho H).1.transpose) by ext r c; simp [first7, Matrix.mul_apply]) i) j
    rw [hinv7] at h
    exact h.trans (by simpa [first7, Matrix.mul_apply] using congrFun (congrFun (hG_orth q) i) (Fin.castAdd 2 j))
  have hlift_act : ∀ (H : Spin9) (M7 : Matrix (Fin 7) (Fin 7) ℝ)
      (hH : ∀ i : Fin 9, ∀ j : Fin 7, (rho H).1 i (Fin.castAdd 2 j) =
        if h : i.val < 7 then M7 ⟨i.val, h⟩ j else 0)
      (hM7 : M7 * M7.transpose = 1) (act : S3 → S3) (hact_c : Continuous act)
      (hact : ∀ q : S3, first7 (G (act q)) = first7 (G q) * M7),
      ∃ θ : S3 → ℝ, Continuous θ ∧ ∀ q : S3, Gt (act q) = Gt q * RSpin (θ q) * H := by
    intro H M7 hH hM7 act hact_c hact
    let z : S3 → Spin9 := fun q => (Gt q)⁻¹ * Gt (act q) * H⁻¹
    have hz_c : Continuous z := (hGt_c.inv.mul (hGt_c.comp hact_c)).mul continuous_const
    have hz_eq : ∀ q : S3, ((z q).1 (delta emptyMask)) emptyMask ^ 2 +
        ((z q).1 (delta emptyMask)) pair78 ^ 2 = 1 ∧
        (z q).1 = ((z q).1 (delta emptyMask)) emptyMask • (1 : Cl09) +
          ((z q).1 (delta emptyMask)) pair78 • (L 7 * L 8) := fun q => by
      obtain ⟨c, s, hcs, hzq⟩ := spin9_fix7_eq_R (z q) (hfirst7_fix H M7 hH hM7 act hact q)
      have hx : ((z q).1 (delta emptyMask)) emptyMask = c := by
        rw [hzq, add_apply, smul_apply, smul_apply, one_apply_eq_self, L78_delta_empty]
        simp [delta_apply, emptyMask_ne_pair78]
      have hy : ((z q).1 (delta emptyMask)) pair78 = s := by
        rw [hzq, add_apply, smul_apply, smul_apply, one_apply_eq_self, L78_delta_empty]
        simp [delta_apply, emptyMask_ne_pair78.symm]
      exact ⟨by rw [hx, hy]; exact hcs, by rw [hx, hy]; exact hzq⟩
    have hc_coord : ∀ m : Mask, Continuous (fun q => ((z q).1 (delta emptyMask)) m) := fun m =>
      (PiLp.continuous_apply 2 (fun _ : Mask => ℝ) m).comp
        ((ContinuousLinearMap.apply ℝ W (delta emptyMask)).continuous.comp
          (continuous_subtype_val.comp hz_c))
    obtain ⟨θ, hθc, hcos, hsin⟩ := lift_S1 _ _ (hc_coord emptyMask) (hc_coord pair78) fun q => (hz_eq q).1
    refine ⟨θ, hθc, fun q => ?_⟩
    have hzR : z q = RSpin (θ q) := Subtype.ext (by rw [RSpin_val, hcos, hsin]; exact (hz_eq q).2)
    simpa [z, mul_assoc] using congrArg (fun x : Spin9 => Gt q * x * H) hzR
  obtain ⟨a, ha_c, hGt_A⟩ := hlift_act PSpin MA rho_PSpin_first7 MA_mul_transpose actA actA_continuous hG_A
  obtain ⟨b, hb_c, hGt_B⟩ := hlift_act QSpin MB rho_QSpin_first7 MB_mul_transpose actB actB_continuous hG_B
  let Φ : S3 → ℝ := fun q =>
    a q - a (actA q) + a (actA (actA q)) - a (actA (actA (actA q))) - b q + b (actB q)
  have hΦ_c : Continuous Φ :=
    ((((ha_c.sub (ha_c.comp actA_continuous)).add
      (ha_c.comp (actA_continuous.comp actA_continuous))).sub
      (ha_c.comp (actA_continuous.comp (actA_continuous.comp actA_continuous)))).sub hb_c).add
      (hb_c.comp actB_continuous)
  have hΦ_ne : ∀ q : S3, Φ q ≠ 0 := by
    intro q h0
    have hstepA : ∀ (r : S3) (θ : ℝ) (P : Spin9), Gt (actA r) = Gt r * RSpin (a r) * PSpin →
        Gt (actA r) * RSpin θ * P = Gt r * RSpin (a r - θ) * (PSpin * P) := fun r θ P hr => by
      rw [hr]; simp only [mul_assoc]
      rw [show PSpin * (RSpin θ * P) = RSpin (-θ) * (PSpin * P) by
            rw [← mul_assoc, PSpin_mul_RSpin, mul_assoc],
          ← mul_assoc (RSpin (a r)), RSpin_mul, sub_eq_add_neg]
    have hA4 : Gt (actA (actA (actA (actA q)))) =
        Gt q * RSpin (a q - a (actA q) + a (actA (actA q)) - a (actA (actA (actA q)))) * spinNegOne := by
      have h1 := hstepA (actA (actA q)) (a (actA (actA (actA q)))) PSpin (hGt_A _)
      have h2 := hstepA (actA q) (a (actA (actA q)) - a (actA (actA (actA q)))) (PSpin * PSpin) (hGt_A _)
      have h3 := hstepA q (a (actA q) - (a (actA (actA q)) - a (actA (actA (actA q)))))
        (PSpin * (PSpin * PSpin)) (hGt_A _)
      rw [hGt_A (actA (actA (actA q))), h1, h2, h3,
        show PSpin * (PSpin * (PSpin * PSpin)) = spinNegOne by
          simpa [mul_assoc] using PSpin_pow_four]
      congr 2; ring
    have hB2 : Gt (actB (actB q)) = Gt q * RSpin (b q - b (actB q)) := by
      rw [hGt_B, hGt_B]; simp only [mul_assoc]
      rw [show QSpin * (RSpin (b (actB q)) * QSpin) = RSpin (-b (actB q)) * (QSpin * QSpin) by
            rw [← mul_assoc, QSpin_mul_RSpin, mul_assoc],
          QSpin_sq, mul_one, ← mul_assoc, mul_assoc (Gt q), RSpin_mul, sub_eq_add_neg]
    rw [actA_four_eq_actB_two] at hA4
    have hRinv : ∀ θ : ℝ, (RSpin θ)⁻¹ = RSpin (-θ) := fun θ =>
      inv_eq_of_mul_eq_one_right (by rw [RSpin_mul, add_neg_cancel, RSpin_zero])
    have h1 : RSpin (a q - a (actA q) + a (actA (actA q)) - a (actA (actA (actA q)))) *
        spinNegOne * RSpin (-(b q - b (actB q))) = 1 := by
      have hc := congrArg (fun x : Spin9 => (Gt q)⁻¹ * x * (RSpin (b q - b (actB q)))⁻¹) (hA4.symm.trans hB2)
      simp only [hRinv, mul_assoc, inv_mul_cancel_left] at hc
      rw [RSpin_mul, add_neg_cancel, RSpin_zero] at hc
      simpa [mul_assoc] using hc
    have h2 : RSpin (Φ q) * spinNegOne = 1 := by
      rw [mul_assoc, spinNegOne_comm, ← mul_assoc, RSpin_mul] at h1
      convert h1 using 2; dsimp [Φ]; ring
    have hcos := RSpin_neg_one_iff (show RSpin (Φ q) = spinNegOne by
      calc RSpin (Φ q) = (RSpin (Φ q) * spinNegOne) * spinNegOne := by
              rw [mul_assoc, spinNegOne_sq, mul_one]
        _ = spinNegOne := by rw [h2, one_mul])
    rw [h0] at hcos; norm_num at hcos
  have hsum_zero : ∑ t : Fin 8 × Bool, Φ (q16 t) = 0 := by
    have hA_inv : ∀ f : S3 → ℝ, ∑ t : Fin 8 × Bool, f (actA (q16 t)) = ∑ t : Fin 8 × Bool, f (q16 t) :=
      fun f => by simp_rw [actA_q16]; exact Equiv.sum_comp mulA16 (fun t => f (q16 t))
    have hB_inv : ∀ f : S3 → ℝ, ∑ t : Fin 8 × Bool, f (actB (q16 t)) = ∑ t : Fin 8 × Bool, f (q16 t) :=
      fun f => by simp_rw [actB_q16]; exact Equiv.sum_comp mulB16 (fun t => f (q16 t))
    simp only [Φ, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith [hA_inv a, hA_inv (fun q => a (actA q)), hA_inv (fun q => a (actA (actA q))), hB_inv b]
  have hle : ∃ t₁ : Fin 8 × Bool, Φ (q16 t₁) ≤ 0 := by
    by_contra h; push Not at h
    linarith [Finset.sum_pos (fun t _ => h t) ⟨(0, false), Finset.mem_univ _⟩]
  have hge : ∃ t₂ : Fin 8 × Bool, 0 ≤ Φ (q16 t₂) := by
    by_contra h; push Not at h
    linarith [Finset.sum_neg (fun t _ => h t) ⟨(0, false), Finset.mem_univ _⟩]
  obtain ⟨t₁, ht₁⟩ := hle; obtain ⟨t₂, ht₂⟩ := hge
  obtain ⟨γ, hγc, hγ0, hγ1⟩ := exists_path_S3 (q16 t₁) (q16 t₂)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (hΦ_c.comp_continuousOn hγc)
    (show (0 : ℝ) ∈ Set.Icc (Φ (γ 0)) (Φ (γ 1)) by rw [hγ0, hγ1]; exact ⟨ht₁, ht₂⟩)
  exact hΦ_ne (γ t) ht

end

end A178207Sec3

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178207.main) := by
  intro hmain
  refine A178207Common.bridge_test
    A178207Sec1.sec1_frame_from_main
    A178207Sec2.sec2_complete_to_SO9
    A178207Sec3.sec3_spin9_no_equivariant_SO9 ?_
  intro n M _ _ _ _ _ _ hn
  rcases hmain n M hn with ⟨f, hf1, hf2, hf3, hf4⟩
  exact ⟨f, hf1, hf2, hf3, fun x y hxy => hf4 x y hxy⟩
