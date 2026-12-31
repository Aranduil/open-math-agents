import FormalConjectures.Wikipedia.MoserWorm
import Mathlib

/-!
# 用有理数级数表示平面曲线覆盖常数

每项只用有限的有理数运算。枚举整数像素、有限位姿表和网格精度。
检查所有满足两点距离约束的格点串，统计通过测试的表所节省的折算面积。
证明分为两个方向。舍入并校正旋转给出真实覆盖，紧致性和外正则性保证
任意严格偏大的面积预算都能通过某个有限测试。级数不附带收敛速度估计。
-/

open EuclideanGeometry MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatticeArc

abbrev Q := ℚ × ℚ
abbrev Z := ℤ × ℤ
abbrev Pose := Q × Q
abbrev Code := ℕ × List Z × List Pose

def m (n : ℕ) := n + 4
def step (n : ℕ) : ℚ := 1 / (m n : ℚ)
def box (r : ℤ) : Finset Z := (Finset.Icc (-r) r) ×ˢ (Finset.Icc (-r) r)
def node (n : ℕ) (p : Z) : Q := (p.1 * step n, p.2 * step n)
def grid (n : ℕ) : Finset Q := (box (m n)).image (node n)
abbrev Idx (n : ℕ) := Fin (m n + 1)
abbrev Word (n : ℕ) := Idx n → ↥(grid n)
def tick (n : ℕ) (i : Idx n) : ℚ := i.val * step n
def sq (x : Q) : ℚ := x.1 ^ 2 + x.2 ^ 2

def legal {n : ℕ} (w : Word n) : Prop :=
  ∀ i j, sq ((w i).val - (w j).val) ≤ (|tick n i - tick n j| + 4 * step n) ^ 2

def rotOK (n : ℕ) (p : Pose) : Prop :=
  (1 - 2 * step n) ^ 2 ≤ sq p.1 ∧ sq p.1 ≤ (1 + 2 * step n) ^ 2

def move (p : Pose) (x : Q) : Q :=
  (p.1.1 * x.1 - p.1.2 * x.2 + p.2.1, p.1.1 * x.2 + p.1.2 * x.1 + p.2.2)

def loc (n : ℕ) (x : Q) : Z := (⌊x.1 / step n⌋, ⌊x.2 / step n⌋)

def pixels {n : ℕ} (p : Pose) (w : Word n) : Finset Z :=
  Finset.univ.biUnion fun i => (box 12).image fun b => loc n (move p (w i).val) + b

def passes (n : ℕ) (K : Finset Z) (P : Finset Pose) : Prop :=
  ∀ w : Word n, legal w → ∃ p ∈ P, rotOK n p ∧ pixels p w ⊆ K

instance {n : ℕ} (w : Word n) : Decidable (legal w) := by unfold legal; infer_instance
instance (n : ℕ) (p : Pose) : Decidable (rotOK n p) := by unfold rotOK; infer_instance
instance (n : ℕ) (K : Finset Z) (P : Finset Pose) : Decidable (passes n K P) := by
  unfold passes
  infer_instance

def cost (n : ℕ) (K : Finset Z) : ℚ := K.card * step n ^ 2

def score (c : Code) : ℚ :=
  if passes c.1 c.2.1.toFinset c.2.2.toFinset then 1 / (1 + cost c.1 c.2.1.toFinset) else 0

def term (i : ℕ) : ℚ := (((Encodable.decode i : Option Code)).map score).getD 0

def record : ℕ → ℚ
  | 0 => 0
  | i + 1 => max (record i) (term i)

def gain (i : ℕ) : ℚ := max 0 (term i - record i)

end LatticeArc

noncomputable def OMA.answer : ℝ≥0∞ :=
  (∑' i : ℕ, ENNReal.ofReal (LatticeArc.gain i : ℝ))⁻¹ - 1

namespace LatticeArc

noncomputable section

abbrev T := Set.Icc (0 : ℝ) 1
abbrev plane := Complex.orthonormalBasisOneI.repr.symm
def δ (n : ℕ) : ℝ := (step n : ℝ)
def C (x : Q) : ℂ := ⟨x.1, x.2⟩
def key (n : ℕ) (x : ℂ) : Z := (⌊x.re / δ n⌋, ⌊x.im / δ n⌋)
def rnd (n : ℕ) (x : ℂ) : Q := node n (key n x)

lemma mesh (n : ℕ) : δ n = 1 / (m n : ℝ) := by simp [δ, step]
lemma pos (n : ℕ) : 0 < δ n := by rw [mesh]; unfold m; positivity
lemma small (n : ℕ) : δ n ≤ 1 / 4 := by
  rw [mesh]
  exact one_div_le_one_div_of_le (by norm_num) (by simp [m])

lemma vanishes : Tendsto δ atTop (𝓝 0) := by
  simp_rw [funext mesh]
  exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4)

lemma subC (x y : Q) : C (x - y) = C x - C y := by apply Complex.ext <;> simp [C]
lemma sqC (x : Q) : (sq x : ℝ) = ‖C x‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [C, sq, pow_two]

lemma moveC (p : Pose) (x : Q) : C (move p x) = C p.1 * C x + C p.2 := by
  apply Complex.ext <;> simp [move, C]

lemma locC (n : ℕ) (x : Q) : loc n x = key n (C x) := by
  simp [key, loc, C, δ, ← Rat.cast_div]

lemma nodeC (n : ℕ) (k : Z) :
    (C (node n k)).re = k.1 * δ n ∧ (C (node n k)).im = k.2 * δ n := by
  simp [node, C, δ]

lemma coord (n : ℕ) (x : ℝ) :
    (⌊x / δ n⌋ : ℝ) * δ n ≤ x ∧ x < (⌊x / δ n⌋ : ℝ) * δ n + δ n := by
  have h := pos n
  exact ⟨(le_div_iff₀ h).mp (Int.floor_le _), by
    simpa [add_mul] using (div_lt_iff₀ h).mp (Int.lt_floor_add_one (x / δ n))⟩

lemma close (n : ℕ) (x : ℂ) : dist (C (rnd n x)) x ≤ 2 * δ n := by
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, rnd, (nodeC ..).1, (nodeC ..).2]
  simp only [key]
  rw [two_mul]
  apply add_le_add
  · rw [abs_le]
    constructor <;> linarith [(coord n x.re).1, (coord n x.re).2, pos n]
  · rw [abs_le]
    constructor <;> linarith [(coord n x.im).1, (coord n x.im).2, pos n]

lemma rot_iff (n : ℕ) (p : Pose) :
    rotOK n p ↔ |‖C p.1‖ - 1| ≤ 2 * δ n := by
  have hp := pos n
  have hl := small n
  have h : rotOK n p ↔
      (1 - 2 * δ n) ^ 2 ≤ ‖C p.1‖ ^ 2 ∧ ‖C p.1‖ ^ 2 ≤ (1 + 2 * δ n) ^ 2 := by
    rw [← sqC]
    unfold rotOK δ
    norm_cast
  rw [h, sq_le_sq₀ (by linarith) (norm_nonneg _),
    sq_le_sq₀ (norm_nonneg _) (by linarith), abs_le]
  constructor <;> intro e <;> constructor <;> linarith [e.1, e.2]

lemma mul_mesh (n : ℕ) : (m n : ℝ) * δ n = 1 := by
  rw [mesh, mul_one_div, div_self (by unfold m; positivity)]

lemma box_iff (k : Z) (r : ℤ) :
    k ∈ box r ↔ (-r ≤ k.1 ∧ k.1 ≤ r) ∧ (-r ≤ k.2 ∧ k.2 ≤ r) := by
  simp [box]

lemma grid_bound (n : ℕ) (q : ↥(grid n)) : ‖C q.val‖ ≤ 2 := by
  obtain ⟨k,hk,h⟩ := Finset.mem_image.mp q.property
  rw [← h]
  rw [box_iff] at hk
  have b (a : ℤ) (ha : -(m n : ℤ) ≤ a ∧ a ≤ m n) : |(a : ℝ) * δ n| ≤ 1 := by
    rw [abs_mul, abs_of_pos (pos n), ← mul_mesh n]
    apply mul_le_mul_of_nonneg_right _ (pos n).le
    exact_mod_cast abs_le.mpr ha
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [(nodeC ..).1, (nodeC ..).2]
  linarith [b _ hk.1, b _ hk.2]

lemma rnd_mem (n : ℕ) (x : ℂ) (hx : ‖x‖ ≤ 1) : rnd n x ∈ grid n := by
  refine Finset.mem_image.mpr ⟨key n x, ?_, rfl⟩
  have b (a : ℝ) (ha : |a| ≤ 1) :
      -(m n : ℤ) ≤ ⌊a / δ n⌋ ∧ ⌊a / δ n⌋ ≤ m n := by
    have h : |a / δ n| ≤ (m n : ℝ) := by
      rw [abs_div, abs_of_pos (pos n), div_le_iff₀ (pos n), mul_mesh]
      exact ha
    constructor
    · rw [Int.le_floor, Int.cast_neg, Int.cast_natCast]
      exact (abs_le.mp h).1
    · exact_mod_cast (Int.floor_le _).trans (abs_le.mp h).2
  exact (box_iff ..).mpr ⟨b _ ((Complex.abs_re_le_norm x).trans hx),
    b _ ((Complex.abs_im_le_norm x).trans hx)⟩

def time (n : ℕ) (i : Idx n) : T :=
  ⟨(tick n i : ℝ), by
    have h : (tick n i : ℝ) = i.val * δ n := by simp [tick, δ]
    rw [h]
    refine ⟨by have := pos n; positivity, ?_⟩
    have hi := Nat.le_of_lt_succ i.isLt
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (pos n).le).trans_eq (mul_mesh n)⟩

lemma sample_exists (n : ℕ) (t : T) : ∃ i : Idx n, dist (time n i) t ≤ δ n := by
  have h := mul_mesh n
  have h0 := pos n
  let i : Idx n := ⟨⌊t.val / δ n⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    ((div_le_iff₀ h0).mpr (t.property.2.trans_eq h.symm)))⟩
  refine ⟨i, ?_⟩
  have ht : (time n i).val = (⌊t.val / δ n⌋₊ : ℝ) * δ n := by
    simp [time, tick, i, δ]
  rw [Subtype.dist_eq, Real.dist_eq, ht, abs_le]
  have a := (le_div_iff₀ h0).mp (Nat.floor_le (div_nonneg t.property.1 h0.le))
  have b := (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one (t.val / δ n))
  constructor <;> linarith

lemma legal_iff {n : ℕ} (w : Word n) :
    legal w ↔ ∀ i j, dist (C (w i).val) (C (w j).val) ≤
      dist (time n i) (time n j) + 4 * δ n := by
  unfold legal
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have he : 0 ≤ dist (time n i) (time n j) + 4 * δ n := by have := pos n; positivity
  rw [← sq_le_sq₀ dist_nonneg he, dist_eq_norm, ← subC, ← sqC, Subtype.dist_eq, Real.dist_eq]
  change _ ↔ _ ≤ (|(tick n i : ℝ) - (tick n j : ℝ)| + 4 * (step n : ℝ)) ^ 2
  norm_cast

lemma round_word (n : ℕ) (f : T → ℂ) (hf : LipschitzWith 1 f) (hb : ∀ t, ‖f t‖ ≤ 1) :
    ∃ w : Word n, legal w ∧ ∀ t, ∃ i, dist (C (w i).val) (f t) ≤ 3 * δ n := by
  let w : Word n := fun i => ⟨_, rnd_mem n _ (hb (time n i))⟩
  have hw (i : Idx n) : dist (C (w i).val) (f (time n i)) ≤ 2 * δ n := close n _
  have hl (s t : T) : dist (f s) (f t) ≤ dist s t := by simpa using hf.dist_le_mul s t
  refine ⟨w, (legal_iff w).mpr ?_, ?_⟩
  · intro i j
    have hj := hw j
    rw [dist_comm] at hj
    linarith [dist_triangle (C (w i).val) (f (time n i)) (C (w j).val),
      dist_triangle (f (time n i)) (f (time n j)) (C (w j).val),
      hw i, hl (time n i) (time n j)]
  · intro t
    obtain ⟨i,hi⟩ := sample_exists n t
    refine ⟨i, ?_⟩
    linarith [dist_triangle (C (w i).val) (f (time n i)) (f t), hw i, hl (time n i) t]

lemma key_near {n : ℕ} {x y : ℂ} (h : dist x y ≤ 7 * δ n) :
    key n x - key n y ∈ box 12 := by
  have b (u v : ℝ) (hu : |u - v| ≤ 7 * δ n) :
      -12 ≤ ⌊u / δ n⌋ - ⌊v / δ n⌋ ∧ ⌊u / δ n⌋ - ⌊v / δ n⌋ ≤ 12 := by
    have hp := pos n
    obtain ⟨ha,hb⟩ := abs_le.mp hu
    obtain ⟨h₁,h₂⟩ := coord n u
    obtain ⟨h₃,h₄⟩ := coord n v
    have hr : (-12 : ℝ) ≤ (⌊u / δ n⌋ : ℝ) - ⌊v / δ n⌋ ∧
        (⌊u / δ n⌋ : ℝ) - ⌊v / δ n⌋ ≤ 12 := by
      constructor <;> apply (mul_le_mul_iff_left₀ hp).mp <;> linarith
    exact_mod_cast hr
  rw [dist_eq_norm] at h
  rw [box_iff]
  exact ⟨b _ _ ((Complex.abs_re_le_norm (x-y)).trans h),
         b _ _ ((Complex.abs_im_le_norm (x-y)).trans h)⟩

lemma key_far {n : ℕ} {x y : ℂ} (h : key n x - key n y ∈ box 12) :
    dist x y ≤ 26 * δ n := by
  have b (u v : ℝ) (hu : -12 ≤ ⌊u / δ n⌋ - ⌊v / δ n⌋ ∧
      ⌊u / δ n⌋ - ⌊v / δ n⌋ ≤ 12) : |u - v| ≤ 13 * δ n := by
    have hr : (-12 : ℝ) ≤ (⌊u / δ n⌋ : ℝ) - ⌊v / δ n⌋ ∧
        (⌊u / δ n⌋ : ℝ) - ⌊v / δ n⌋ ≤ 12 := by exact_mod_cast hu
    have ha := mul_le_mul_of_nonneg_right hr.1 (pos n).le
    have hb := mul_le_mul_of_nonneg_right hr.2 (pos n).le
    obtain ⟨h₁,h₂⟩ := coord n u
    obtain ⟨h₃,h₄⟩ := coord n v
    rw [abs_le]
    constructor <;> linarith
  rw [box_iff] at h
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  linarith [b x.re y.re h.1, b x.im y.im h.2]

lemma unit_approx {n : ℕ} {p : Pose} (hp : rotOK n p) :
    ∃ a : Circle, ‖(a : ℂ) - C p.1‖ ≤ 2 * δ n := by
  have h := (rot_iff n p).mp hp
  let z := C p.1
  have hn : 0 < ‖z‖ := by dsimp [z]; linarith [(abs_le.mp h).1, small n]
  have hz : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']
  let a : Circle := ⟨z / (‖z‖ : ℂ), by simpa [Submonoid.unitSphere] using hz⟩
  have he : (a : ℂ) * (‖z‖ : ℂ) = z := div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  refine ⟨a, ?_⟩
  change ‖(a : ℂ) - z‖ ≤ _
  have he' : (a : ℂ) - z = a * ((1 - ‖z‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, he]
  rw [he', norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact h

lemma cover_word {n : ℕ} (w : Word n) (p : Pose) (hp : rotOK n p) :
    ∃ a : Circle, ∀ (x : ℂ) (i : Idx n), dist (C (w i).val) x ≤ 3 * δ n →
      key n (a * x + C p.2) ∈ pixels p w := by
  obtain ⟨a,ha⟩ := unit_approx hp
  refine ⟨a, fun x i hi => ?_⟩
  let y := C (w i).val
  have h₁ : dist ((a : ℂ) * x) (a * y) ≤ 3 * δ n := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, ← dist_eq_norm, dist_comm]
    exact hi
  have h₂ : dist ((a : ℂ) * y) (C p.1 * y) ≤ 4 * δ n := by
    rw [dist_eq_norm, ← sub_mul, norm_mul]
    exact (mul_le_mul ha (grid_bound n (w i)) (norm_nonneg _) (by have := pos n; positivity)).trans
      (by linarith)
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
  rw [locC, moveC]
  refine Finset.mem_image.mpr ⟨_ - _, key_near ?_, add_sub_cancel ..⟩
  rw [dist_add_right]
  exact (dist_triangle _ ((a : ℂ) * y) _).trans (by linarith)

def cell (n : ℕ) (k : Z) : Set ℝ² := {x | key n (plane x) = k}
def areaSet (n : ℕ) (K : Finset Z) : Set ℝ² := ⋃ k ∈ K, cell n k

lemma mem_areaSet {x : ℝ²} {n : ℕ} {K : Finset Z} :
    x ∈ areaSet n K ↔ key n (plane x) ∈ K := by
  simp [areaSet, cell]

lemma cell_info (n : ℕ) (k : Z) :
    MeasurableSet (cell n k) ∧ volume (cell n k) = ENNReal.ofReal (δ n ^ 2) := by
  let I (a : ℤ) := Ico ((a : ℝ) * δ n) (a * δ n + δ n)
  have hi (x : ℝ) (a : ℤ) : ⌊x / δ n⌋ = a ↔ x ∈ I a := by
    rw [Int.floor_eq_iff, le_div_iff₀ (pos n), div_lt_iff₀ (pos n), add_mul, one_mul]
    rfl
  have h : cell n k =
      (Complex.measurableEquivRealProd ∘ plane) ⁻¹' (I k.1 ×ˢ I k.2) := by
    ext x
    change (⌊(plane x).re / δ n⌋, ⌊(plane x).im / δ n⌋) = k ↔
      (plane x).re ∈ I k.1 ∧ (plane x).im ∈ I k.2
    rw [← hi, ← hi, Prod.ext_iff]
  rw [h]
  have hm : MeasurableSet (I k.1 ×ˢ I k.2) := measurableSet_Ico.prod measurableSet_Ico
  have hp := Complex.volume_preserving_equiv_real_prod.comp plane.measurePreserving
  refine ⟨hp.measurable hm, ?_⟩
  rw [hp.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
  simp [I, Real.volume_Ico, pow_two,
    ENNReal.ofReal_mul (pos n).le]

lemma area_info (n : ℕ) (K : Finset Z) :
    MeasurableSet (areaSet n K) ∧ volume (areaSet n K) = ENNReal.ofReal (cost n K : ℝ) := by
  have hm (k : Z) (_ : k ∈ K) : MeasurableSet (cell n k) := (cell_info n k).1
  have hd : (K : Set Z).PairwiseDisjoint (cell n) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  unfold areaSet
  refine ⟨MeasurableSet.biUnion K.countable_toSet hm, ?_⟩
  rw [measure_biUnion_finset hd hm]
  simp_rw [fun k => (cell_info n k).2]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp [cost, δ, ENNReal.ofReal_mul (Nat.cast_nonneg _)]

lemma det_plane (e : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ((plane.trans e).trans plane.symm).toLinearEquiv.det = e.toLinearEquiv.det :=
  LinearEquiv.det_conj e.toLinearEquiv plane.symm.toLinearEquiv

lemma det_complex (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) :
    ((plane.symm.trans e).trans plane).toLinearEquiv.det = e.toLinearEquiv.det :=
  LinearEquiv.det_conj e.toLinearEquiv plane.toLinearEquiv

lemma fit {U : Set ℝ²} (hu : U ∈ MoserWorm.WormCovers)
    (f : T → ℂ) (hf : LipschitzWith 1 f) :
    ∃ a : Circle, ∃ b : ℂ, ∀ t, plane.symm (a * f t + b) ∈ U := by
  have hl : LipschitzWith 1 (fun t => plane.symm (f t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [plane.symm.dist_map]
    exact hf.dist_le_mul _ _
  obtain ⟨e,v,he,hU⟩ := hu.2 _ ⟨_, hl, rfl⟩
  let E := (plane.symm.trans e.symm).trans plane
  have hd : E.toLinearEquiv.det = 1 := by
    unfold E
    rw [det_complex]
    change (e.toLinearEquiv.symm).det = _
    exact (map_inv LinearEquiv.det e.toLinearEquiv).trans (by rw [he, inv_one])
  obtain ⟨a,ha|ha⟩ := linear_isometry_complex E
  · refine ⟨a, -plane (e.symm v), fun t => ?_⟩
    obtain ⟨x,hx,h⟩ := hU ⟨t,rfl⟩
    rw [← rotation_apply, ← ha]
    change plane.symm (plane (e.symm (plane.symm (f t))) + _) ∈ U
    have hev : e.symm (plane.symm (f t)) = x + e.symm v := by
      change e x + v = plane.symm (f t) at h
      rw [← h, map_add, e.symm_apply_apply]
    rw [hev, map_add plane, add_neg_cancel_right, plane.symm_apply_apply]
    exact hx
  · rw [ha] at hd
    change (Complex.conjLIE.toLinearEquiv.trans (rotation a).toLinearEquiv).det = 1 at hd
    rw [LinearEquiv.det_trans, linearEquiv_det_rotation, Complex.linearEquiv_det_conjLIE,
      one_mul] at hd
    have : (-1 : ℝ) = 1 := congrArg Units.val hd
    norm_num at this

lemma sound {n : ℕ} {K : Finset Z} {P : Finset Pose} (h : passes n K P) :
    areaSet n K ∈ MoserWorm.WormCovers := by
  refine ⟨(area_info n K).1, ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  let o : T := ⟨0,le_rfl,zero_le_one⟩
  let g (t : T) := plane (f t - f o)
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    unfold g
    rw [plane.dist_map, dist_sub_right]
    exact hf.dist_le_mul _ _
  have hb (t : T) : ‖g t‖ ≤ 1 := by
    have ht : dist t o ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |t.val - 0| ≤ _
      simpa [abs_of_nonneg t.property.1] using t.property.2
    unfold g
    rw [plane.norm_map, ← dist_eq_norm]
    exact (hf.dist_le_mul t o).trans (by simpa using ht)
  obtain ⟨w,hw,hw'⟩ := round_word n g hg hb
  obtain ⟨p,_,hp,hK⟩ := h w hw
  obtain ⟨a,ha⟩ := cover_word w p hp
  let E := (plane.trans (rotation a)).trans plane.symm
  let v := plane.symm (C p.2)
  refine ⟨E.symm, f o - E.symm v, ?_, ?_⟩
  · change E.toLinearEquiv.symm.det = 1
    have hd : E.toLinearEquiv.det = 1 :=
      (det_plane (rotation a)).trans (linearEquiv_det_rotation a)
    exact (map_inv LinearEquiv.det E.toLinearEquiv).trans (by rw [hd, inv_one])
  · rintro _ ⟨t,rfl⟩
    obtain ⟨i,hi⟩ := hw' t
    refine ⟨E (f t - f o) + v, mem_areaSet.mpr ?_, ?_⟩
    · rw [map_add]
      change key n (plane (plane.symm (a * g t)) + plane (plane.symm (C p.2))) ∈ K
      rw [plane.apply_symm_apply, plane.apply_symm_apply]
      exact hK (ha _ _ hi)
    · change E.symm (E (f t - f o) + v) + (f o - E.symm v) = f t
      rw [map_add, E.symm_apply_apply]
      abel

/- 沿同一个自由超滤子取极限。即使坏像素对应的采样时刻随精度改变，
两点约束仍能把它的极限识别为同一条曲线上的点。 -/

lemma compact_lim {X : Type} [TopologicalSpace X] (l : Ultrafilter ℕ)
    {s : Set X} (hs : IsCompact s) (x : ℕ → X) (hx : ∀ n, x n ∈ s) :
    ∃ a : X, Tendsto x l (𝓝 a) := by
  obtain ⟨a,_,ha⟩ := hs.ultrafilter_le_nhds (l.map x) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact eventually_map.mpr (Eventually.of_forall hx))
  exact ⟨a,ha⟩

lemma approx_lim {X : Type} [MetricSpace X] {l : Filter ℕ} {u v : ℕ → X} {a : X}
    {r : ℕ → ℝ} (hv : Tendsto v l (𝓝 a)) (hr : Tendsto r l (𝓝 0))
    (hu : ∀ n, dist (u n) (v n) ≤ r n) : Tendsto u l (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
  have h := hr.add hv
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg)
    (fun n => (dist_triangle _ (v n) _).trans (add_le_add (hu n) le_rfl))

lemma scaled_lim {l : Filter ℕ} (hl : l ≤ atTop) (r : ℝ) :
    Tendsto (fun n => r * δ n) l (𝓝 0) := by
  simpa using (vanishes.mono_left hl).const_mul r

lemma word_limit (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (w : ∀ n, Word n) (hw : ∀ n, legal (w n)) :
    ∃ f : T → ℂ, LipschitzWith 1 f ∧
      ∀ (i : ∀ n, Idx n) (t : T), Tendsto (fun n => time n (i n)) l (𝓝 t) →
        Tendsto (fun n => C (w n (i n)).val) l (𝓝 (f t)) := by
  choose j hj using fun (t : T) (n : ℕ) => sample_exists n t
  have ht (t : T) : Tendsto (fun n => time n (j t n)) l (𝓝 t) :=
    approx_lim tendsto_const_nhds (vanishes.mono_left hl) (hj t)
  have hlim (t : T) : ∃ z : ℂ, Tendsto (fun n => C (w n (j t n)).val) l (𝓝 z) :=
    compact_lim l (isCompact_closedBall (0 : ℂ) 2) _ fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact grid_bound n _
  choose f hf using hlim
  refine ⟨f, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro s t
    have H := ((ht s).dist (ht t)).add (scaled_lim hl 4)
    rw [add_zero] at H
    rw [NNReal.coe_one, one_mul]
    exact le_of_tendsto_of_tendsto' ((hf s).dist (hf t)) H
      (fun n => (legal_iff _).mp (hw n) _ _)
  · intro i t hi
    have H := (hi.dist (ht t)).add (scaled_lim hl 4)
    rw [dist_self, add_zero] at H
    exact approx_lim (hf t) H (fun n => (legal_iff _).mp (hw n) _ _)

lemma rounded_pose (n : ℕ) (a : Circle) (b : ℂ) :
    rotOK n (rnd n a, rnd n b) := by
  rw [rot_iff]
  have h := abs_norm_sub_norm_le (C (rnd n a)) (a : ℂ)
  rw [Circle.norm_coe, ← dist_eq_norm] at h
  exact h.trans (close n _)

lemma find_scale (U : Set ℝ²) (hu : U ∈ MoserWorm.WormCovers) (ho : IsOpen U) :
    ∃ n, ∀ w : Word n, legal w → ∃ p, rotOK n p ∧ areaSet n (pixels p w) ⊆ U := by
  by_contra hf
  simp only [not_exists, not_forall, not_and] at hf
  choose w hw bad using hf
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨f,hf',hg⟩ := word_limit l hl w hw
  obtain ⟨a,b,hfit⟩ := fit hu f hf'
  let p (n : ℕ) : Pose := (rnd n a, rnd n b)
  have hb (n : ℕ) : ∃ (x : ℝ²) (i : Idx n), x ∉ U ∧
      dist (plane x) (C (p n).1 * C (w n i).val + C (p n).2) ≤ 26 * δ n := by
    obtain ⟨x,hx,hout⟩ := Set.not_subset.mp (bad n (p n) (rounded_pose n a b))
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (mem_areaSet.mp hx)
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hi
    rw [locC, moveC] at he
    refine ⟨x,i,hout,key_far ?_⟩
    rw [← he, add_sub_cancel_left]
    exact hk
  choose x i hout hx using hb
  obtain ⟨t,ht⟩ := compact_lim l isCompact_univ (fun n => time n (i n)) (fun _ => mem_univ _)
  have ha : Tendsto (fun n => C (p n).1) l (𝓝 (a : ℂ)) :=
    approx_lim tendsto_const_nhds (scaled_lim hl 2) (fun n => close n a)
  have hc : Tendsto (fun n => C (p n).2) l (𝓝 b) :=
    approx_lim tendsto_const_nhds (scaled_lim hl 2) (fun n => close n b)
  have hlim : Tendsto (fun n => plane (x n)) l (𝓝 ((a : ℂ) * f t + b)) :=
    approx_lim ((ha.mul (hg i t ht)).add hc) (scaled_lim hl 26) hx
  have H : Tendsto x l (𝓝 (plane.symm (a * f t + b))) := by
    simpa only [Function.comp_def, plane.symm_apply_apply] using (plane.symm.continuous.tendsto _).comp hlim
  obtain ⟨n,hn⟩ := (H.eventually (ho.eventually_mem (hfit t))).exists
  exact hout n hn

lemma finite_table (U : Set ℝ²) (hu : U ∈ MoserWorm.WormCovers) (ho : IsOpen U) :
    ∃ (n : ℕ) (K : Finset Z) (P : Finset Pose),
      passes n K P ∧ areaSet n K ⊆ U := by
  obtain ⟨n,hn⟩ := find_scale U hu ho
  let S := {w : Word n // legal w}
  choose p hp hU using fun w : S => hn w.val w.property
  let K := Finset.univ.biUnion fun w : S => pixels (p w) w.val
  let P := Finset.univ.image p
  refine ⟨n,K,P,?_,?_⟩
  · intro w hw
    let v : S := ⟨w,hw⟩
    exact ⟨p v, Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩, hp v,
      fun _ hk => Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hk⟩⟩
  · intro x hx
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp (mem_areaSet.mp hx)
    exact hU w (mem_areaSet.mpr hw)

lemma record_pos (i : ℕ) : 0 ≤ record i := by
  induction i with
  | zero => exact le_rfl
  | succ i hi => exact le_max_of_le_left hi

def total : ℝ≥0∞ := ∑' i : ℕ, ENNReal.ofReal (gain i : ℝ)

lemma partial_score (j : ℕ) :
    ∑ i ∈ Finset.range j, ENNReal.ofReal (gain i : ℝ) = ENNReal.ofReal (record j : ℝ) := by
  induction j with
  | zero => simp [record]
  | succ j hj =>
    have h : record (j+1) = record j + gain j := by
      rw [record, gain, add_max, add_zero, add_sub_cancel]
    rw [Finset.sum_range_succ, hj, h, Rat.cast_add, ENNReal.ofReal_add]
    · exact_mod_cast record_pos j
    · exact_mod_cast (show 0 ≤ gain j from le_max_left _ _)

lemma score_eq (c : Code) (h : passes c.1 c.2.1.toFinset c.2.2.toFinset) :
    ENNReal.ofReal (score c : ℝ) = (1 + volume (areaSet c.1 c.2.1.toFinset))⁻¹ := by
  rw [score, if_pos h, (area_info ..).2, one_div, Rat.cast_inv, Rat.cast_add, Rat.cast_one]
  have hn : 0 ≤ (cost c.1 c.2.1.toFinset : ℝ) := by unfold cost; positivity
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add zero_le_one hn,
      ENNReal.ofReal_one]

lemma code_le (c : Code) : ENNReal.ofReal (score c : ℝ) ≤ total := by
  let i := Encodable.encode c
  have ht : term i = score c := by simp [term, i, Encodable.encodek]
  have h : score c ≤ record (i+1) := by
    rw [record, ht]
    exact le_max_right _ _
  have hr : (score c : ℝ) ≤ (record (i+1) : ℝ) := by exact_mod_cast h
  refine (ENNReal.ofReal_le_ofReal hr).trans ?_
  rw [← partial_score]
  exact ENNReal.sum_le_tsum _

lemma answer_le {U : Set ℝ²} (hu : U ∈ MoserWorm.WormCovers) (ho : IsOpen U) :
    OMA.answer ≤ volume U := by
  obtain ⟨n,K,P,h,hsub⟩ := finite_table U hu ho
  let c : Code := (n,K.toList,P.toList)
  have hc : passes c.1 c.2.1.toFinset c.2.2.toFinset := by simpa [c] using h
  have hle := code_le c
  rw [score_eq c hc] at hle
  change total⁻¹ - 1 ≤ _
  apply tsub_le_iff_left.mpr
  apply ENNReal.inv_le_iff_inv_le.mpr
  apply le_trans _ hle
  apply ENNReal.inv_le_inv.mpr
  exact add_le_add le_rfl (measure_mono (by simpa [c] using hsub))

lemma best (v : ℝ≥0∞) (hv : ∀ X ∈ MoserWorm.WormCovers, v ≤ volume X) :
    v ≤ OMA.answer := by
  have hc (c : Code) : ENNReal.ofReal (score c : ℝ) ≤ (1 + v)⁻¹ := by
    by_cases h : passes c.1 c.2.1.toFinset c.2.2.toFinset
    · rw [score_eq c h]
      exact ENNReal.inv_le_inv.mpr (add_le_add le_rfl (hv _ (sound h)))
    · simp [score, h]
  have ht (i : ℕ) : ENNReal.ofReal (term i : ℝ) ≤ (1 + v)⁻¹ := by
    unfold term
    cases (Encodable.decode i : Option Code) with
    | none => simp
    | some c => exact hc c
  change v ≤ total⁻¹ - 1
  apply ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top
  apply ENNReal.le_inv_iff_le_inv.mpr
  rw [total, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun j => ?_
  rw [partial_score]
  induction j with
  | zero => simp [record]
  | succ i hi =>
    rw [record, Rat.cast_max]
    rcases le_total (record i : ℝ) (term i : ℝ) with h|h
    · rw [max_eq_right h]
      exact ht i
    · rw [max_eq_left h]
      exact hi

end
end LatticeArc

theorem OMA.solution : MoserWorm.mosers_worm_problem.answer = OMA.answer → type_of% @MoserWorm.mosers_worm_problem := by
  intro h
  rw [h]
  constructor
  · rintro _ ⟨X,hX,rfl⟩
    by_contra! hlt
    obtain ⟨U,hsub,ho,hU⟩ := X.exists_isOpen_lt_of_lt OMA.answer hlt
    have hu : U ∈ MoserWorm.WormCovers := by
      refine ⟨ho.measurableSet, fun w hw => ?_⟩
      obtain ⟨e,v,he,hw'⟩ := hX.2 w hw
      exact ⟨e,v,he,hw'.trans (Set.image_mono hsub)⟩
    exact hU.not_ge (LatticeArc.answer_le hu ho)
  · intro v hv
    exact LatticeArc.best v fun X hX => hv ⟨X,hX,rfl⟩

