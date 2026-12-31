import OMAStatements.S_arxiv_1907_09547_c2
import Mathlib

/-!
Proof of Theorem 3.4 of Davis, Drusvyatskiy and Charisopoulos (arXiv 1907.09547).

1. One step of Algorithm 1 from a point `x` of the tube `T_γ` satisfies
   `E_z dist(y⁺, S)² + (2 - γ) α μ dist(x, S) ≤ dist(x, S)² + α² Lbar²` (the paper's (A.2)).
2. For one epoch, the stopped potential
   `V_k = 1[y_0..y_(k-1) ∈ T_γ] (dist(y_k,S)² or (γμ/η)²) + (2-γ) α μ Σ_{j<k} 1[...] dist(y_j,S)`
   grows by at most `α² Lbar²` in expectation per step; Markov's inequality then bounds the
   probability that the epoch's output is farther than `ε` from `S` (the paper's Lemma 3.3).
3. Induction over the epochs, with the epoch bound applied at every starting point, gives
   Theorem 3.4.
-/

namespace OMA.P_arxiv_1907_09547_c2

open MeasureTheory OMA.S_arxiv_1907_09547_c2

variable {d : ℕ}

/-- If `A + t B ≥ 0` for all `t ∈ (0, 1]` and `B ≥ 0`, then `A ≥ 0`. -/
lemma nonneg_of_forall_small {A B : ℝ} (hB : 0 ≤ B) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A + t * B) :
    0 ≤ A := by
  by_contra hA
  push Not at hA
  set t := min 1 ((-A) / (2 * (B + 1))) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (-A) / (2 * (B + 1)) := min_le_right _ _
  have h1 := h t ht0 ht1
  have h2 : t * B ≤ (-A) / (2 * (B + 1)) * B := mul_le_mul_of_nonneg_right ht2 hB
  have h3 : (-A) / (2 * (B + 1)) * B ≤ (-A) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- The three-point inequality at the minimizer of a convex function plus a quadratic. -/
lemma three_point {X U : Set (E d)} (hX : Convex ℝ X) (hXU : X ⊆ U) {g : E d → ℝ}
    (hg : ConvexOn ℝ U g) {α : ℝ} (hα : 0 < α) {x p : E d} (hp : p ∈ X)
    (hmin : ∀ y ∈ X, g p + ‖p - x‖ ^ 2 / (2 * α) ≤ g y + ‖y - x‖ ^ 2 / (2 * α))
    {y : E d} (hy : y ∈ X) :
    g p + ‖p - x‖ ^ 2 / (2 * α) + ‖y - p‖ ^ 2 / (2 * α) ≤ g y + ‖y - x‖ ^ 2 / (2 * α) := by
  have key : 0 ≤ (g y - g p + inner ℝ (p - x) (y - p) / α) +
      0 * (‖y - p‖ ^ 2 / (2 * α)) := by
    rw [zero_mul, add_zero]
    refine nonneg_of_forall_small (B := ‖y - p‖ ^ 2 / (2 * α)) (by positivity) fun t ht0 ht1 => ?_
    have hpt : (1 - t) • p + t • y ∈ X := hX hp hy (by linarith) ht0.le (by ring)
    have hconv := hg.2 (hXU hp) (hXU hy) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    have hm := hmin _ hpt
    have heq : (1 - t) • p + t • y - x = (p - x) + t • (y - p) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    rw [heq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht0] at hm
    simp only [smul_eq_mul] at hconv
    have h4 : 0 ≤ t * (g y - g p) + (2 * (t * inner ℝ (p - x) (y - p)) +
        (t * ‖y - p‖) ^ 2) / (2 * α) := by
      have : g p ≤ (1 - t) * g p + t * g y + (2 * (t * inner ℝ (p - x) (y - p)) +
          (t * ‖y - p‖) ^ 2) / (2 * α) := by
        have e : (‖p - x‖ ^ 2 + 2 * (t * inner ℝ (p - x) (y - p)) + (t * ‖y - p‖) ^ 2) /
            (2 * α) = ‖p - x‖ ^ 2 / (2 * α) + (2 * (t * inner ℝ (p - x) (y - p)) +
            (t * ‖y - p‖) ^ 2) / (2 * α) := by ring
        linarith
      linarith
    have h5 : t * ((g y - g p + inner ℝ (p - x) (y - p) / α) + t * (‖y - p‖ ^ 2 / (2 * α))) =
        t * (g y - g p) + (2 * (t * inner ℝ (p - x) (y - p)) + (t * ‖y - p‖) ^ 2) / (2 * α) := by
      field_simp
      ring
    rw [← h5] at h4
    exact (mul_nonneg_iff_of_pos_left ht0).1 h4
  rw [zero_mul, add_zero] at key
  have hxy : y - x = (y - p) + (p - x) := by abel
  rw [hxy, norm_add_sq_real]
  have : inner ℝ (y - p) (p - x) = inner ℝ (p - x) (y - p) := real_inner_comm _ _
  rw [this]
  have e2 : (‖y - p‖ ^ 2 + 2 * inner ℝ (p - x) (y - p) + ‖p - x‖ ^ 2) / (2 * α) =
      ‖y - p‖ ^ 2 / (2 * α) + ‖p - x‖ ^ 2 / (2 * α) + inner ℝ (p - x) (y - p) / α := by
    field_simp; ring
  rw [e2]
  linarith

/-- All assumptions of the theorem, bundled. -/
structure Setting (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (f : E d → ℝ) (X U S : Set (E d)) (F : E d → E d → Ω → ℝ) (L : E d → Ω → ℝ)
    (μ η Lbar : ℝ) (prox : ℝ → E d → Ω → E d) : Prop where
  convX : Convex ℝ X
  closedX : IsClosed X
  XU : X ⊆ U
  μpos : 0 < μ
  closedS : IsClosed S
  SX : S ⊆ X
  sharp : ∀ x ∈ X, ∀ ε' > 0, ∃ y ∈ S, dist x y = Metric.infDist x S ∧
    μ * Metric.infDist x S ≤ f x - f y + ε'
  ηpos : 0 < η
  int : ∀ x ∈ U, ∀ y ∈ U, Integrable (F x y) P
  mean : ∀ x ∈ U, ∫ z, F x x z ∂P = f x
  acc : ∀ x ∈ U, ∀ y ∈ U, ∫ z, (F x y z - f y) ∂P ≤ η / 2 * ‖y - x‖ ^ 2
  conv : ∀ x ∈ U, ∀ᵐ z ∂P, ConvexOn ℝ U fun y => F x y z
  Lbarpos : 0 < Lbar
  Lmeas : ∀ x, Measurable (L x)
  sub : ∀ x ∈ tube X S μ η 2, ∀ᵐ z ∂P, ∃ v : E d, ‖v‖ ≤ L x z ∧
    ∀ y ∈ U, F x x z + inner ℝ v (y - x) ≤ F x y z
  L2 : ∀ x ∈ tube X S μ η 2, ∫⁻ z, ENNReal.ofReal (L x z ^ 2) ∂P ≤ ENNReal.ofReal (Lbar ^ 2)
  proxMeas : ∀ α > 0, Measurable fun p : E d × Ω => prox α p.1 p.2
  proxMin : ∀ α > 0, ∀ x ∈ X, (∀ z, prox α x z ∈ X) ∧ ∀ᵐ z ∂P, ∀ y ∈ X,
    F x (prox α x z) z + ‖prox α x z - x‖ ^ 2 / (2 * α) ≤ F x y z + ‖y - x‖ ^ 2 / (2 * α)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : E d → ℝ} {X U S : Set (E d)} {F : E d → E d → Ω → ℝ} {L : E d → Ω → ℝ}
  {μ η Lbar : ℝ} {prox : ℝ → E d → Ω → E d}

lemma tube_mono {γ γ' : ℝ} (h : γ ≤ γ') (hμ : 0 < μ) (hη : 0 < η) {x : E d}
    (hx : x ∈ tube X S μ η γ) : x ∈ tube X S μ η γ' :=
  ⟨hx.1, hx.2.trans (by gcongr)⟩

/-- The paper's (A.2): one step of Algorithm 1 from a point of the tube. -/
lemma step_bound (h : Setting d Ω P f X U S F L μ η Lbar prox) {α γ : ℝ} (hα : 0 < α)
    (hγ : γ ≤ 2) {x : E d} (hx : x ∈ tube X S μ η γ) :
    ∫⁻ z, ENNReal.ofReal (Metric.infDist (prox α x z) S ^ 2) ∂P +
        ENNReal.ofReal ((2 - γ) * α * μ * Metric.infDist x S) ≤
      ENNReal.ofReal (Metric.infDist x S ^ 2) + ENNReal.ofReal (α ^ 2 * Lbar ^ 2) := by
  set D := Metric.infDist x S with hD
  have hxX : x ∈ X := hx.1
  have hxU : x ∈ U := h.XU hxX
  have hx2 : x ∈ tube X S μ η 2 := tube_mono hγ h.μpos h.ηpos hx
  have hD0 : 0 ≤ D := Metric.infDist_nonneg
  have hDγ : η * D ≤ γ * μ := by
    have := hx.2
    rw [le_div_iff₀ h.ηpos] at this
    linarith
  have hGm : Measurable fun z => Metric.infDist (prox α x z) S ^ 2 :=
    ((Metric.continuous_infDist_pt S).measurable.comp
      ((h.proxMeas α hα).comp measurable_prodMk_left)).pow_const 2
  -- the square of `L x` is integrable with integral at most `Lbar²`
  have hLint : Integrable (fun z => L x z ^ 2) P := by
    refine ⟨((h.Lmeas x).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => sq_nonneg _)]
    exact (h.L2 x hx2).trans_lt ENNReal.ofReal_lt_top
  have hLle : ∫ z, L x z ^ 2 ∂P ≤ Lbar ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => sq_nonneg _)
      ((h.Lmeas x).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (h.L2 x hx2)
  -- the bound with slack `ε'`
  have slack : ∀ ε' > 0, ∫⁻ z, ENNReal.ofReal (Metric.infDist (prox α x z) S ^ 2) ∂P ≠ ⊤ ∧
      (∫⁻ z, ENNReal.ofReal (Metric.infDist (prox α x z) S ^ 2) ∂P).toReal ≤
      D ^ 2 + α * η * D ^ 2 - 2 * α * μ * D + 2 * α * ε' + α ^ 2 * Lbar ^ 2 := by
    intro ε' hε'
    obtain ⟨yb, hybS, hdist, hsh⟩ := h.sharp x hxX ε' hε'
    have hybX : yb ∈ X := h.SX hybS
    have hybU : yb ∈ U := h.XU hybX
    have hnorm : ‖yb - x‖ = D := by rw [← dist_eq_norm, dist_comm, hdist]
    set H : Ω → ℝ := fun z => ‖yb - x‖ ^ 2 + 2 * α * (F x yb z - F x x z) + α ^ 2 * L x z ^ 2
    have hpt : ∀ᵐ z ∂P, Metric.infDist (prox α x z) S ^ 2 ≤ H z := by
      filter_upwards [(h.proxMin α hα x hxX).2, h.conv x hxU, h.sub x hx2] with z hmin hcv hsb
      obtain ⟨v, hv, hsub⟩ := hsb
      set pz := prox α x z
      have hpX : pz ∈ X := (h.proxMin α hα x hxX).1 z
      have h3 := three_point h.convX h.XU hcv hα hpX hmin hybX
      have hs := hsub pz (h.XU hpX)
      have hcs : -(L x z * ‖pz - x‖) ≤ inner ℝ v (pz - x) := by
        have := abs_real_inner_le_norm v (pz - x)
        have h' : ‖v‖ * ‖pz - x‖ ≤ L x z * ‖pz - x‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
        have := neg_abs_le (inner ℝ v (pz - x))
        linarith
      have hdl : Metric.infDist pz S ≤ ‖yb - pz‖ := by
        rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem hybS
      have hsq : Metric.infDist pz S ^ 2 ≤ ‖yb - pz‖ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hdl 2
      have hmain : ‖yb - pz‖ ^ 2 ≤ H z := by
        simp only [H]
        have e1 : ‖yb - pz‖ ^ 2 ≤ ‖yb - x‖ ^ 2 - ‖pz - x‖ ^ 2 + 2 * α * (F x yb z - F x pz z) := by
          have := h3
          field_simp at this
          nlinarith
        nlinarith [sq_nonneg (‖pz - x‖ - α * L x z)]
      exact hsq.trans hmain
    have hA : Integrable (fun z => F x yb z - F x x z) P :=
      (h.int x hxU yb hybU).sub (h.int x hxU x hxU)
    have hB : Integrable (fun z => ‖yb - x‖ ^ 2 + 2 * α * (F x yb z - F x x z)) P :=
      (integrable_const _).add (hA.const_mul (2 * α))
    have hHint : Integrable H P := hB.add (hLint.const_mul (α ^ 2))
    have hH0 : 0 ≤ᵐ[P] H := hpt.mono fun z hz => (sq_nonneg _).trans hz
    have hle : ∫⁻ z, ENNReal.ofReal (Metric.infDist (prox α x z) S ^ 2) ∂P ≤
        ENNReal.ofReal (∫ z, H z ∂P) :=
      (lintegral_mono_ae (hpt.mono fun z hz => ENNReal.ofReal_le_ofReal hz)).trans
        (ofReal_integral_eq_lintegral_ofReal hHint hH0).symm.le
    have i1 : ∫ z, H z ∂P = ∫ z, (‖yb - x‖ ^ 2 + 2 * α * (F x yb z - F x x z)) ∂P +
        ∫ z, α ^ 2 * L x z ^ 2 ∂P := integral_add hB (hLint.const_mul _)
    have i2 : ∫ z, (‖yb - x‖ ^ 2 + 2 * α * (F x yb z - F x x z)) ∂P =
        ‖yb - x‖ ^ 2 + 2 * α * ((∫ z, F x yb z ∂P) - ∫ z, F x x z ∂P) := by
      rw [integral_add (integrable_const _) (hA.const_mul _), integral_const_mul,
        integral_sub (h.int x hxU yb hybU) (h.int x hxU x hxU)]
      simp
    have i3 : ∫ z, (F x yb z - f yb) ∂P = (∫ z, F x yb z ∂P) - f yb := by
      rw [integral_sub (h.int x hxU yb hybU) (integrable_const _)]
      simp
    have ha := h.acc x hxU yb hybU
    rw [i3, hnorm] at ha
    have hm := h.mean x hxU
    have hb : ∫ z, α ^ 2 * L x z ^ 2 ∂P ≤ α ^ 2 * Lbar ^ 2 := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hLle (sq_nonneg _)
    have hIle : ∫ z, H z ∂P ≤ D ^ 2 + α * η * D ^ 2 - 2 * α * μ * D + 2 * α * ε' +
        α ^ 2 * Lbar ^ 2 := by
      rw [i1, i2, hnorm, hm]
      nlinarith
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, ?_⟩
    exact (ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae hH0) hle).trans hIle
  -- remove the slack
  have hfin : ∫⁻ z, ENNReal.ofReal (Metric.infDist (prox α x z) S ^ 2) ∂P ≠ ⊤ :=
    (slack 1 one_pos).1
  set g := (∫⁻ z, ENNReal.ofReal (Metric.infDist (prox α x z) S ^ 2) ∂P).toReal with hg
  have hg0 : 0 ≤ g := ENNReal.toReal_nonneg
  have hgle : g ≤ D ^ 2 + α * η * D ^ 2 - 2 * α * μ * D + α ^ 2 * Lbar ^ 2 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    have h2 := (slack (e / (2 * α)) (by positivity)).2
    have e2 : 2 * α * (e / (2 * α)) = e := by field_simp
    rw [e2] at h2
    linarith
  have hlast : g + (2 - γ) * α * μ * D ≤ D ^ 2 + α ^ 2 * Lbar ^ 2 := by
    have : α * η * D ^ 2 ≤ α * γ * μ * D := by
      have := mul_le_mul_of_nonneg_left hDγ (mul_nonneg hα.le hD0)
      nlinarith
    nlinarith
  have h2γ : 0 ≤ 2 - γ := by linarith
  rw [← ENNReal.ofReal_toReal hfin, ← hg, ← ENNReal.ofReal_add hg0
    (mul_nonneg (mul_nonneg (mul_nonneg h2γ hα.le) h.μpos.le) hD0),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hlast

lemma path_succ {α : ℝ} {x : E d} {n : ℕ} (zs : Fin (n + 1) → Ω) (k : ℕ) :
    path prox α x zs (k + 1) = path prox α (prox α x (zs 0)) (Fin.tail zs) k := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    rw [path, ih]
    by_cases hk : k < n
    · rw [dif_pos (by omega), path, dif_pos hk]
      rfl
    · rw [dif_neg (by omega), path, dif_neg hk]

lemma path_zero_len {α : ℝ} {x : E d} (zs : Fin 0 → Ω) (k : ℕ) : path prox α x zs k = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, dif_neg (by omega), ih]

lemma path_mem (h : Setting d Ω P f X U S F L μ η Lbar prox) {α : ℝ} (hα : 0 < α) {n : ℕ}
    (zs : Fin n → Ω) (k : ℕ) {x : E d} (hx : x ∈ X) : path prox α x zs k ∈ X := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [path]
    split_ifs
    · exact (h.proxMin α hα _ ih).1 _
    · exact ih

lemma path_meas (h : Setting d Ω P f X U S F L μ η Lbar prox) {α : ℝ} (hα : 0 < α) {n : ℕ}
    (k : ℕ) : Measurable fun p : E d × (Fin n → Ω) => path prox α p.1 p.2 k := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    by_cases hk : k < n
    · have : (fun p : E d × (Fin n → Ω) => path prox α p.1 p.2 (k + 1)) =
          fun p => prox α (path prox α p.1 p.2 k) (p.2 ⟨k, hk⟩) := by
        funext p; rw [path, dif_pos hk]
      rw [this]
      exact (h.proxMeas α hα).comp (ih.prodMk ((measurable_pi_apply _).comp measurable_snd))
    · have : (fun p : E d × (Fin n → Ω) => path prox α p.1 p.2 (k + 1)) =
          fun p => path prox α p.1 p.2 k := by
        funext p; rw [path, dif_neg hk]
      rw [this]; exact ih

lemma tube_closed (h : Setting d Ω P f X U S F L μ η Lbar prox) (γ : ℝ) :
    IsClosed (tube X S μ η γ) :=
  h.closedX.inter (isClosed_le (Metric.continuous_infDist_pt S) continuous_const)

open Classical in
/-- The potential of the paper's Lemma 3.3 along the path from `x`: while the path stays in the
tube it collects `(2 - γ) α μ dist(y_k, S)`, it ends with `dist(y_n, S)²`, and at the first exit
it is `(γ μ / η)²`. -/
noncomputable def pot (X S : Set (E d)) (μ η γ α : ℝ) (prox : ℝ → E d → Ω → E d) :
    E d → (n : ℕ) → (Fin n → Ω) → ℝ
  | x, 0, _ => Metric.infDist x S ^ 2
  | x, n + 1, zs => if x ∈ tube X S μ η γ then
      (2 - γ) * α * μ * Metric.infDist x S + pot X S μ η γ α prox (prox α x (zs 0)) n (Fin.tail zs)
    else (γ * μ / η) ^ 2

lemma pot_nonneg {γ α : ℝ} (hγ : γ ≤ 2) (hα : 0 ≤ α) (hμ : 0 ≤ μ) (n : ℕ) (x : E d)
    (zs : Fin n → Ω) : 0 ≤ pot X S μ η γ α prox x n zs := by
  induction n generalizing x with
  | zero => exact sq_nonneg _
  | succ n ih =>
    rw [pot]
    split_ifs
    · have : 0 ≤ 2 - γ := by linarith
      have := ih (prox α x (zs 0)) (Fin.tail zs)
      have := Metric.infDist_nonneg (x := x) (s := S)
      positivity
    · positivity

lemma measurable_tail' {β : Type*} [MeasurableSpace β] {n : ℕ} :
    Measurable fun zs : Fin (n + 1) → β => Fin.tail zs :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

open Classical in
lemma pot_meas (h : Setting d Ω P f X U S F L μ η Lbar prox) {γ α : ℝ} (hα : 0 < α) (n : ℕ) :
    Measurable fun p : E d × (Fin n → Ω) => pot X S μ η γ α prox p.1 n p.2 := by
  induction n with
  | zero => exact ((Metric.continuous_infDist_pt S).measurable.comp measurable_fst).pow_const 2
  | succ n ih =>
    have e : (fun p : E d × (Fin (n + 1) → Ω) => pot X S μ η γ α prox p.1 (n + 1) p.2) =
        fun p => if p.1 ∈ tube X S μ η γ then
          (2 - γ) * α * μ * Metric.infDist p.1 S +
            pot X S μ η γ α prox (prox α p.1 (p.2 0)) n (Fin.tail p.2)
        else (γ * μ / η) ^ 2 := by
      funext p; rw [pot]
    rw [e]
    refine Measurable.ite (measurable_fst (tube_closed h γ).measurableSet) ?_ measurable_const
    refine (((Metric.continuous_infDist_pt S).measurable.comp measurable_fst).const_mul _).add ?_
    exact ih.comp (((h.proxMeas α hα).comp (measurable_fst.prodMk
      ((measurable_pi_apply 0).comp measurable_snd))).prodMk (measurable_tail'.comp measurable_snd))

lemma lint_const_add {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (c : ENNReal) (g : β → ENNReal) : ∫⁻ a, c + g a ∂ν = c + ∫⁻ a, g a ∂ν := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

lemma lint_add_const {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (c : ENNReal) (g : β → ENNReal) : ∫⁻ a, g a + c ∂ν = ∫⁻ a, g a ∂ν + c := by
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

open Classical in
/-- The potential grows by at most `α² Lbar²` per step in expectation (the paper's Lemma 3.3). -/
lemma pot_int (h : Setting d Ω P f X U S F L μ η Lbar prox) {γ α : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 2)
    (hα : 0 < α) (n : ℕ) {x : E d} (hx : x ∈ X) :
    ∫⁻ zs, ENNReal.ofReal (pot X S μ η γ α prox x n zs) ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (Metric.infDist x S ^ 2) + n * ENNReal.ofReal (α ^ 2 * Lbar ^ 2) := by
  induction n generalizing x with
  | zero => simp [pot]
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0
    set G : Ω × (Fin n → Ω) → ENNReal := fun q => ENNReal.ofReal (if x ∈ tube X S μ η γ then
        (2 - γ) * α * μ * Metric.infDist x S + pot X S μ η γ α prox (prox α x q.1) n q.2
      else (γ * μ / η) ^ 2) with hG
    have hGm : Measurable G := by
      refine ENNReal.measurable_ofReal.comp (Measurable.ite (MeasurableSet.const _)
        (measurable_const.add ((pot_meas h hα n).comp (((h.proxMeas α hα).comp
          (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))) measurable_const)
    have e1 : (fun zs : Fin (n + 1) → Ω => ENNReal.ofReal (pot X S μ η γ α prox x (n + 1) zs)) =
        fun zs => G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0 zs) := by
      funext zs
      simp only [hG, pot, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_symm_mk]
      rfl
    rw [e1, hmp.lintegral_comp hGm, lintegral_prod _ hGm.aemeasurable]
    have h2 : (0 : ℝ) ≤ 2 - γ := by linarith
    by_cases ht : x ∈ tube X S μ η γ
    · simp only [hG, if_pos ht]
      have hD0 : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
      have hβ : 0 ≤ (2 - γ) * α * μ * Metric.infDist x S :=
        mul_nonneg (mul_nonneg (mul_nonneg h2 hα.le) h.μpos.le) hD0
      calc ∫⁻ z, ∫⁻ zs, ENNReal.ofReal ((2 - γ) * α * μ * Metric.infDist x S +
              pot X S μ η γ α prox (prox α x (z, zs).1) n (z, zs).2)
              ∂(Measure.pi fun _ : Fin n => P) ∂P
          = ∫⁻ z, (ENNReal.ofReal ((2 - γ) * α * μ * Metric.infDist x S) +
              ∫⁻ zs, ENNReal.ofReal (pot X S μ η γ α prox (prox α x z) n zs)
              ∂(Measure.pi fun _ : Fin n => P)) ∂P := by
            refine lintegral_congr fun z => ?_
            simp only
            rw [← lint_const_add]
            refine lintegral_congr fun zs => ?_
            rw [ENNReal.ofReal_add hβ (pot_nonneg hγ hα.le h.μpos.le _ _ _)]
        _ ≤ ∫⁻ z, (ENNReal.ofReal ((2 - γ) * α * μ * Metric.infDist x S) +
              (ENNReal.ofReal (Metric.infDist (prox α x z) S ^ 2) +
                n * ENNReal.ofReal (α ^ 2 * Lbar ^ 2))) ∂P := by
            refine lintegral_mono fun z => ?_
            gcongr
            exact ih ((h.proxMin α hα x hx).1 z)
        _ = ENNReal.ofReal ((2 - γ) * α * μ * Metric.infDist x S) +
              ∫⁻ z, ENNReal.ofReal (Metric.infDist (prox α x z) S ^ 2) ∂P +
                n * ENNReal.ofReal (α ^ 2 * Lbar ^ 2) := by
            rw [lint_const_add, lint_add_const]
            ring
        _ ≤ ENNReal.ofReal (Metric.infDist x S ^ 2) + ENNReal.ofReal (α ^ 2 * Lbar ^ 2) +
              n * ENNReal.ofReal (α ^ 2 * Lbar ^ 2) := by
            gcongr 1
            rw [add_comm]
            exact step_bound h hα hγ ht
        _ = _ := by push_cast; ring
    · simp only [hG, if_neg ht, lintegral_const, measure_univ, mul_one]
      have hlt : γ * μ / η < Metric.infDist x S := by
        by_contra hc; exact ht ⟨hx, not_lt.1 hc⟩
      have : (γ * μ / η) ^ 2 ≤ Metric.infDist x S ^ 2 :=
        pow_le_pow_left₀ (by have := h.μpos; have := h.ηpos; positivity) hlt.le 2
      exact (ENNReal.ofReal_le_ofReal this).trans le_self_add

/-- The indicator that `y` is farther than `ε` from `S`. -/
noncomputable def ind (S : Set (E d)) (ε : ℝ) (y : E d) : ℝ :=
  if ε < Metric.infDist y S then 1 else 0

lemma ind_nonneg (S : Set (E d)) (ε : ℝ) (y : E d) : 0 ≤ ind S ε y := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (S : Set (E d)) (ε : ℝ) (y : E d) : ind S ε y ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_meas (S : Set (E d)) (ε : ℝ) : Measurable (ind S ε) :=
  Measurable.ite (measurableSet_lt measurable_const (Metric.continuous_infDist_pt S).measurable)
    measurable_const measurable_const

open Classical in
/-- Pointwise: the number of outputs `y_j`, `j < n`, farther than `ε` from `S` is controlled by
the potential. -/
lemma count_bound {γ α ε : ℝ} (hγ0 : 0 < γ) (hγ : γ < 2) (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hε : 0 < ε) (n : ℕ) (x : E d) (zs : Fin n → Ω) :
    (∑ j : Fin n, ind S ε (path prox α x zs j)) ≤
      n * pot X S μ η γ α prox x n zs / (γ * μ / η) ^ 2 +
        pot X S μ η γ α prox x n zs / ((2 - γ) * α * μ * ε) := by
  have h2 : 0 < 2 - γ := by linarith
  have hβ : 0 < (2 - γ) * α * μ := by positivity
  have hc : 0 < (γ * μ / η) ^ 2 := by positivity
  induction n generalizing x with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, zero_mul, zero_div,
      zero_add, pot]
    positivity
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, path_succ]
    rw [show path prox α x zs 0 = x from rfl]
    have ih' := ih (prox α x (zs 0)) (Fin.tail zs)
    have hp' := pot_nonneg (X := X) (S := S) (η := η) (prox := prox) hγ.le hα.le hμ.le n
      (prox α x (zs 0)) (Fin.tail zs)
    set p' := pot X S μ η γ α prox (prox α x (zs 0)) n (Fin.tail zs)
    rw [pot]
    split_ifs with ht
    · have hD0 : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
      have hi : ind S ε x ≤ Metric.infDist x S / ε := by
        unfold ind
        split_ifs with hl
        · exact (one_le_div hε).2 hl.le
        · positivity
      have e1 : (2 - γ) * α * μ * Metric.infDist x S / ((2 - γ) * α * μ * ε) =
          Metric.infDist x S / ε := mul_div_mul_left _ _ hβ.ne'
      have e2 : ((n + 1 : ℕ) : ℝ) * ((2 - γ) * α * μ * Metric.infDist x S + p') / (γ * μ / η) ^ 2 +
          ((2 - γ) * α * μ * Metric.infDist x S + p') / ((2 - γ) * α * μ * ε) =
          (n * p' / (γ * μ / η) ^ 2 + p' / ((2 - γ) * α * μ * ε)) +
          (Metric.infDist x S / ε +
            ((n + 1) * ((2 - γ) * α * μ * Metric.infDist x S) + p') / (γ * μ / η) ^ 2) := by
        rw [add_div _ p' ((2 - γ) * α * μ * ε), e1]
        push_cast
        ring
      rw [e2]
      have : 0 ≤ ((n + 1) * ((2 - γ) * α * μ * Metric.infDist x S) + p') / (γ * μ / η) ^ 2 := by
        positivity
      linarith
    · have hs : (∑ j : Fin n, ind S ε (path prox α (prox α x (zs 0)) (Fin.tail zs) j)) ≤ n := by
        calc _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => ind_le_one _ _ _
          _ = n := by simp
      have h1 := ind_le_one S ε x
      have e3 : ((n + 1 : ℕ) : ℝ) * (γ * μ / η) ^ 2 / (γ * μ / η) ^ 2 = n + 1 := by
        rw [mul_div_assoc, div_self hc.ne', mul_one]; push_cast; ring
      rw [e3]
      have : 0 ≤ (γ * μ / η) ^ 2 / ((2 - γ) * α * μ * ε) := by positivity
      linarith

open Classical in
/-- The paper's Lemma 3.3 for one epoch: the output index is uniform, so the failure
probability is an average of the counts above. -/
lemma epoch_bound (h : Setting d Ω P f X U S F L μ η Lbar prox) {γ α ε : ℝ} (hγ0 : 0 < γ)
    (hγ : γ < 2) (hα : 0 < α) (hε : 0 < ε) (K : ℕ) {x : E d} (hx : x ∈ X) :
    epochMeasure P K {w | ε < Metric.infDist (epochOut prox α K x w) S} ≤
      ENNReal.ofReal ((Metric.infDist x S ^ 2 + ((K : ℝ) + 1) * (α ^ 2 * Lbar ^ 2)) *
        (1 / (γ * μ / η) ^ 2 + 1 / ((2 - γ) * α * μ * ε * ((K : ℝ) + 1)))) := by
  have h2 : 0 < 2 - γ := by linarith
  have hμ := h.μpos
  have hη := h.ηpos
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set M := 1 / (γ * μ / η) ^ 2 + 1 / ((2 - γ) * α * μ * ε * ((K : ℝ) + 1)) with hM
  have hM0 : 0 ≤ M := by positivity
  set φ : (Fin (K + 1) → Ω) × Fin (K + 1) → ENNReal := fun w =>
    ENNReal.ofReal (ind S ε (path prox α x w.1 w.2)) with hφ
  have hφm : Measurable φ := by
    refine measurable_from_prod_countable_left fun j => ?_
    have hpm : Measurable fun zs : Fin (K + 1) → Ω => path prox α x zs (j : ℕ) :=
      (path_meas h hα (j : ℕ)).comp (measurable_const.prodMk measurable_id)
    exact ENNReal.measurable_ofReal.comp ((ind_meas S ε).comp hpm)
  have s1 : epochMeasure P K {w | ε < Metric.infDist (epochOut prox α K x w) S} ≤
      epochMeasure P K {w | 1 ≤ φ w} := by
    refine measure_mono fun w hw => ?_
    simp only [Set.mem_ofPred_eq, epochOut] at hw ⊢
    simp only [hφ, ind, if_pos hw, ENNReal.ofReal_one, le_refl]
  have s2 : epochMeasure P K {w | 1 ≤ φ w} ≤ ∫⁻ w, φ w ∂(epochMeasure P K) := by
    simpa using mul_meas_ge_le_lintegral₀ hφm.aemeasurable (1 : ENNReal) (μ := epochMeasure P K)
  have hu : ∀ j : Fin (K + 1), (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (K + 1)))) {j} =
      ENNReal.ofReal (1 / ((K : ℝ) + 1)) := by
    intro j
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.ofReal_div_of_pos hK, ENNReal.ofReal_one]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have s3 : ∀ zs : Fin (K + 1) → Ω,
      ∫⁻ j, φ (zs, j) ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin (K + 1)))) ≤
        ENNReal.ofReal (pot X S μ η γ α prox x (K + 1) zs) * ENNReal.ofReal M := by
    intro zs
    rw [lintegral_fintype]
    simp only [hu, hφ]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => ind_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => ind_nonneg _ _ _),
      ← ENNReal.ofReal_mul (pot_nonneg (by linarith) hα.le hμ.le _ _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hcb := count_bound (X := X) (S := S) (prox := prox) hγ0 hγ hα hμ hη hε (K + 1) x zs
    have hpos : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
    calc (∑ j : Fin (K + 1), ind S ε (path prox α x zs j)) * (1 / ((K : ℝ) + 1))
        ≤ (((K + 1 : ℕ) : ℝ) * pot X S μ η γ α prox x (K + 1) zs / (γ * μ / η) ^ 2 +
            pot X S μ η γ α prox x (K + 1) zs / ((2 - γ) * α * μ * ε)) * (1 / ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcb hpos
      _ = pot X S μ η γ α prox x (K + 1) zs * M := by
          rw [hM]
          push_cast
          field_simp
  calc epochMeasure P K {w | ε < Metric.infDist (epochOut prox α K x w) S}
      ≤ ∫⁻ w, φ w ∂(epochMeasure P K) := s1.trans s2
    _ = ∫⁻ zs, ∫⁻ j, φ (zs, j) ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin (K + 1))))
          ∂(Measure.pi fun _ : Fin (K + 1) => P) := by
        rw [epochMeasure, lintegral_prod _ hφm.aemeasurable]
    _ ≤ ∫⁻ zs, ENNReal.ofReal (pot X S μ η γ α prox x (K + 1) zs) * ENNReal.ofReal M
          ∂(Measure.pi fun _ : Fin (K + 1) => P) := lintegral_mono s3
    _ = (∫⁻ zs, ENNReal.ofReal (pot X S μ η γ α prox x (K + 1) zs)
          ∂(Measure.pi fun _ : Fin (K + 1) => P)) * ENNReal.ofReal M :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp ((pot_meas h hα _).comp
          (measurable_const.prodMk measurable_id)))
    _ ≤ (ENNReal.ofReal (Metric.infDist x S ^ 2) + ((K + 1 : ℕ) : ENNReal) *
          ENNReal.ofReal (α ^ 2 * Lbar ^ 2)) * ENNReal.ofReal M := by
        gcongr
        exact pot_int h hγ0 hγ.le hα (K + 1) hx
    _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rfl

lemma epochOut_meas (h : Setting d Ω P f X U S F L μ η Lbar prox) {α : ℝ} (hα : 0 < α) (K : ℕ) :
    Measurable fun p : E d × ((Fin (K + 1) → Ω) × Fin (K + 1)) => epochOut prox α K p.1 p.2 := by
  have hg : Measurable fun q : (E d × (Fin (K + 1) → Ω)) × Fin (K + 1) =>
      path prox α q.1.1 q.1.2 q.2 :=
    measurable_from_prod_countable_left fun j => path_meas h hα (j : ℕ)
  exact hg.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

lemma run_meas (h : Setting d Ω P f X U S F L μ η Lbar prox) {α₀ : ℝ} (hα : 0 < α₀) (K : ℕ)
    (n : ℕ) : ∀ s : ℕ, Measurable fun p : E d × (Fin n → (Fin (K + 1) → Ω) × Fin (K + 1)) =>
      run prox α₀ K s p.1 p.2 := by
  induction n with
  | zero => intro s; exact measurable_fst
  | succ n ih =>
    intro s
    have e : (fun p : E d × (Fin (n + 1) → (Fin (K + 1) → Ω) × Fin (K + 1)) =>
        run prox α₀ K s p.1 p.2) = fun p =>
          run prox α₀ K (s + 1) (epochOut prox (α₀ / 2 ^ s) K p.1 (p.2 0)) (Fin.tail p.2) := by
      funext p; rfl
    rw [e]
    exact (ih (s + 1)).comp (((epochOut_meas h (by positivity) K).comp (measurable_fst.prodMk
      ((measurable_pi_apply 0).comp measurable_snd))).prodMk (measurable_tail'.comp measurable_snd))

instance epochMeasure_prob (K : ℕ) : IsProbabilityMeasure (epochMeasure P K) := by
  unfold epochMeasure; infer_instance

/-- The bound for one epoch with the step sizes of RMBA. -/
noncomputable def bnd (μ η Lbar γ α₀ R₀ : ℝ) (K : ℕ) (u : ℕ) : ℝ :=
  2 * (R₀ ^ 2 * (1 / 4) ^ u) / (γ * μ / η) ^ 2 + 4 * R₀ / ((2 - γ) * α₀ * μ * ((K : ℝ) + 1))

lemma bnd_nonneg {γ α₀ R₀ : ℝ} (hγ : γ < 2) (hα : 0 < α₀) (hμ : 0 < μ) (hR : 0 < R₀) (K u : ℕ) :
    0 ≤ bnd μ η Lbar γ α₀ R₀ K u := by
  have : 0 < 2 - γ := by linarith
  unfold bnd; positivity

lemma epoch_step (h : Setting d Ω P f X U S F L μ η Lbar prox) {γ α₀ R₀ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ < 2) (hα0 : 0 < α₀) (hR0 : 0 < R₀) (K : ℕ)
    (hαK : α₀ ^ 2 * Lbar ^ 2 * ((K : ℝ) + 1) = R₀ ^ 2) (s : ℕ) {x : E d} (hx : x ∈ X)
    (hD : Metric.infDist x S ≤ R₀ / 2 ^ s) :
    epochMeasure P K {w | R₀ / 2 ^ (s + 1) < Metric.infDist (epochOut prox (α₀ / 2 ^ s) K x w) S}
      ≤ ENNReal.ofReal (bnd μ η Lbar γ α₀ R₀ K s) := by
  have hμ := h.μpos
  have hη := h.ηpos
  have h2 : 0 < 2 - γ := by linarith
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine (epoch_bound h hγ0 hγ (by positivity) (by positivity) K hx).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hD0 : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
  have e1 : ((K : ℝ) + 1) * ((α₀ / 2 ^ s) ^ 2 * Lbar ^ 2) = (R₀ / 2 ^ s) ^ 2 := by
    rw [div_pow, div_pow, ← hαK]; field_simp
  rw [e1]
  have hM : 0 ≤ 1 / (γ * μ / η) ^ 2 + 1 / ((2 - γ) * (α₀ / 2 ^ s) * μ * (R₀ / 2 ^ (s + 1)) *
      ((K : ℝ) + 1)) := by positivity
  have hsq : Metric.infDist x S ^ 2 ≤ (R₀ / 2 ^ s) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  calc (Metric.infDist x S ^ 2 + (R₀ / 2 ^ s) ^ 2) * (1 / (γ * μ / η) ^ 2 +
        1 / ((2 - γ) * (α₀ / 2 ^ s) * μ * (R₀ / 2 ^ (s + 1)) * ((K : ℝ) + 1)))
      ≤ (2 * (R₀ / 2 ^ s) ^ 2) * (1 / (γ * μ / η) ^ 2 +
        1 / ((2 - γ) * (α₀ / 2 ^ s) * μ * (R₀ / 2 ^ (s + 1)) * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) hM
    _ = bnd μ η Lbar γ α₀ R₀ K s := by
        have e4 : ((2 : ℝ) ^ s) ^ 2 = 4 ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have e5 : (4 : ℝ) ^ s = 2 ^ (s * 2) := by rw [Nat.mul_comm, pow_mul]; norm_num
        unfold bnd
        rw [one_div_pow, div_pow, e4, pow_succ]
        field_simp
        rw [e5]
        ring

lemma epochs (h : Setting d Ω P f X U S F L μ η Lbar prox) {γ α₀ R₀ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ < 2) (hα0 : 0 < α₀) (hR0 : 0 < R₀) (K : ℕ)
    (hαK : α₀ ^ 2 * Lbar ^ 2 * ((K : ℝ) + 1) = R₀ ^ 2) (n : ℕ) :
    ∀ (s : ℕ) (x : E d), x ∈ X → Metric.infDist x S ≤ R₀ / 2 ^ s →
      (Measure.pi fun _ : Fin n => epochMeasure P K)
          {ω | R₀ / 2 ^ (s + n) < Metric.infDist (run prox α₀ K s x ω) S} ≤
        ENNReal.ofReal (∑ t ∈ Finset.range n, bnd μ η Lbar γ α₀ R₀ K (s + t)) := by
  induction n with
  | zero =>
    intro s x hx hD
    have : {ω : Fin 0 → (Fin (K + 1) → Ω) × Fin (K + 1) |
        R₀ / 2 ^ (s + 0) < Metric.infDist (run prox α₀ K s x ω) S} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, add_zero]
      exact hD
    rw [this, measure_empty]
    exact bot_le
  | succ n ih =>
    intro s x hx hD
    set ν := epochMeasure P K
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    set B : Set (((Fin (K + 1) → Ω) × Fin (K + 1)) × (Fin n → (Fin (K + 1) → Ω) × Fin (K + 1))) :=
      {q | R₀ / 2 ^ (s + 1 + n) < Metric.infDist
        (run prox α₀ K (s + 1) (epochOut prox (α₀ / 2 ^ s) K x q.1) q.2) S} with hB
    have hBm : MeasurableSet B := measurableSet_lt measurable_const
      ((Metric.continuous_infDist_pt S).measurable.comp ((run_meas h hα0 K n (s + 1)).comp
        (((epochOut_meas h (by positivity) K).comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)))
    have hA : {ω : Fin (n + 1) → (Fin (K + 1) → Ω) × Fin (K + 1) |
        R₀ / 2 ^ (s + (n + 1)) < Metric.infDist (run prox α₀ K s x ω) S} =
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => (Fin (K + 1) → Ω) × Fin (K + 1)) 0
          ⁻¹' B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hB, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_symm_mk]
      rw [show s + (n + 1) = s + 1 + n by omega]
      rfl
    rw [hA, hmp.measure_preimage hBm.nullMeasurableSet, Measure.prod_apply hBm]
    set G := {w : (Fin (K + 1) → Ω) × Fin (K + 1) |
      R₀ / 2 ^ (s + 1) < Metric.infDist (epochOut prox (α₀ / 2 ^ s) K x w) S} with hG
    have hGm : MeasurableSet G := measurableSet_lt measurable_const
      ((Metric.continuous_infDist_pt S).measurable.comp
        ((epochOut_meas h (by positivity) K).comp (measurable_const.prodMk measurable_id)))
    set c := ENNReal.ofReal (∑ t ∈ Finset.range n, bnd μ η Lbar γ α₀ R₀ K (s + 1 + t))
    have hpt : ∀ w, (Measure.pi fun _ : Fin n => ν) (Prod.mk w ⁻¹' B) ≤ G.indicator 1 w + c := by
      intro w
      by_cases hw : w ∈ G
      · rw [Set.indicator_of_mem hw, Pi.one_apply]
        exact prob_le_one.trans le_self_add
      · rw [Set.indicator_of_notMem hw, zero_add]
        have hx1 : epochOut prox (α₀ / 2 ^ s) K x w ∈ X :=
          path_mem h (by positivity) _ _ hx
        have hD1 : Metric.infDist (epochOut prox (α₀ / 2 ^ s) K x w) S ≤ R₀ / 2 ^ (s + 1) :=
          not_lt.1 hw
        have hpre : Prod.mk w ⁻¹' B = {ω' | R₀ / 2 ^ (s + 1 + n) < Metric.infDist
            (run prox α₀ K (s + 1) (epochOut prox (α₀ / 2 ^ s) K x w) ω') S} := by
          ext ω'; simp only [hB, Set.mem_preimage, Set.mem_ofPred_eq]
        rw [hpre]
        exact ih (s + 1) _ hx1 hD1
    calc ∫⁻ w, (Measure.pi fun _ : Fin n => ν) (Prod.mk w ⁻¹' B) ∂ν
        ≤ ∫⁻ w, (G.indicator 1 w + c) ∂ν := lintegral_mono hpt
      _ = ν G + c := by rw [lint_add_const, lintegral_indicator_one hGm]
      _ ≤ ENNReal.ofReal (bnd μ η Lbar γ α₀ R₀ K s) + c := by
          gcongr
          exact epoch_step h hγ0 hγ hα0 hR0 K hαK s hx hD
      _ = ENNReal.ofReal (∑ t ∈ Finset.range (n + 1), bnd μ η Lbar γ α₀ R₀ K (s + t)) := by
          rw [← ENNReal.ofReal_add (bnd_nonneg hγ hα0 h.μpos hR0 K s)
            (Finset.sum_nonneg fun t _ => bnd_nonneg hγ hα0 h.μpos hR0 K _),
            Finset.sum_range_succ', add_comm]
          congr 2
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          omega

lemma sol : type_of% @OMA.S_arxiv_1907_09547_c2.main := by
  intro d Ω _ P _ f X U S F L μ η Lbar prox hXc hXcl hUo hUc hXU hμ hScl hSX hmin hsharp hη hint
    hmean hacc hconv hLbar hLm hsub hL2 hpm hpmin ε δ₂ γ R₀ x₀ hε hδ0 hδ1 hγ0 hγ2 hx0 hD0 _hRc
    T K α₀
  have h : Setting d Ω P f X U S F L μ η Lbar prox :=
    ⟨hXc, hXcl, hXU, hμ, hScl, hSX, hsharp, hη, hint, hmean, hacc, hconv, hLbar, hLm, hsub, hL2,
      hpm, hpmin⟩
  have hTdef : T = ⌈Real.logb 2 (R₀ / ε)⌉₊ := rfl
  have hKdef : K = ⌊16 / (2 - γ) ^ 2 * (T : ℝ) ^ 2 * (Lbar / (δ₂ * μ)) ^ 2⌋₊ := rfl
  have hαdef : α₀ = Real.sqrt (R₀ ^ 2 / (Lbar ^ 2 * (K + 1))) := rfl
  clear_value α₀ K T
  have h2 : 0 < 2 - γ := by linarith
  have hDx0 : 0 ≤ Metric.infDist x₀ S := Metric.infDist_nonneg
  have hR0nn : 0 ≤ R₀ := hDx0.trans hD0
  have hA0 : 0 ≤ 8 / 3 * R₀ ^ 2 * (η / (γ * μ)) ^ 2 := by positivity
  -- the sample count
  have hTK : (T : ℝ) * K ≤ 16 / ((2 - γ) ^ 2 * δ₂ ^ 2) * (Lbar / μ) ^ 2 * (T : ℝ) ^ 3 := by
    have hKle : (K : ℝ) ≤ 16 / (2 - γ) ^ 2 * (T : ℝ) ^ 2 * (Lbar / (δ₂ * μ)) ^ 2 := by
      rw [hKdef]; exact Nat.floor_le (by positivity)
    calc (T : ℝ) * K ≤ T * (16 / (2 - γ) ^ 2 * (T : ℝ) ^ 2 * (Lbar / (δ₂ * μ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hKle (Nat.cast_nonneg _)
      _ = _ := by field_simp
  refine ⟨?_, hTK⟩
  by_cases hT : T = 0
  · subst hT
    have hset : {ω : Fin 0 → (Fin (K + 1) → Ω) × Fin (K + 1) |
        Metric.infDist (run prox α₀ K 0 x₀ ω) S ≤ ε} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, run]
      have hR0ε : R₀ ≤ ε := by
        rcases hR0nn.eq_or_lt with h0 | h0
        · rw [← h0]; exact hε.le
        · have hl : Real.logb 2 (R₀ / ε) ≤ 0 := Nat.ceil_eq_zero.1 hTdef.symm
          have := (Real.logb_nonpos_iff (by norm_num : (1 : ℝ) < 2) (by positivity)).1 hl
          rwa [div_le_one hε] at this
      exact hD0.trans hR0ε
    rw [hset, measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · have hR0 : 0 < R₀ := by
      rcases hR0nn.eq_or_lt with h0 | h0
      · exfalso; apply hT; rw [hTdef, ← h0]; simp
      · exact h0
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hα0 : 0 < α₀ := by rw [hαdef]; exact Real.sqrt_pos.2 (by positivity)
    have hαK : α₀ ^ 2 * Lbar ^ 2 * ((K : ℝ) + 1) = R₀ ^ 2 := by
      rw [hαdef, Real.sq_sqrt (by positivity)]; field_simp
    have hep := epochs h hγ0 hγ2 hα0 hR0 K hαK T 0 x₀ hx0 (by simpa using hD0)
    simp only [zero_add] at hep
    -- `2^(-T) R₀ ≤ ε` from the ceiling
    have hsmall : R₀ / 2 ^ T ≤ ε := by
      have hl : Real.logb 2 (R₀ / ε) ≤ T := by rw [hTdef]; exact Nat.le_ceil _
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast,
        div_le_iff₀ hε] at hl
      rw [div_le_iff₀ (by positivity)]
      linarith
    -- the sum of the epoch bounds
    have hsum : ∑ t ∈ Finset.range T, bnd μ η Lbar γ α₀ R₀ K t ≤
        8 / 3 * R₀ ^ 2 * (η / (γ * μ)) ^ 2 + δ₂ := by
      unfold bnd
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
      have hg : ∑ t ∈ Finset.range T, (1 / 4 : ℝ) ^ t ≤ 4 / 3 := by
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have : 0 ≤ (1 / 4 : ℝ) ^ T := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith
      have h1 : 2 * (R₀ ^ 2 * ∑ t ∈ Finset.range T, (1 / 4 : ℝ) ^ t) / (γ * μ / η) ^ 2 ≤
          8 / 3 * R₀ ^ 2 * (η / (γ * μ)) ^ 2 := by
        calc 2 * (R₀ ^ 2 * ∑ t ∈ Finset.range T, (1 / 4 : ℝ) ^ t) / (γ * μ / η) ^ 2
            ≤ 2 * (R₀ ^ 2 * (4 / 3)) / (γ * μ / η) ^ 2 := by gcongr
          _ = 8 / 3 * R₀ ^ 2 * (η / (γ * μ)) ^ 2 := by field_simp; ring
      set r := Real.sqrt ((K : ℝ) + 1) with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 hK1
      have hr2 : r ^ 2 = (K : ℝ) + 1 := Real.sq_sqrt hK1.le
      have hαr : α₀ * Lbar * r = R₀ := by
        have : (α₀ * Lbar * r) ^ 2 = R₀ ^ 2 := by rw [mul_pow, mul_pow, hr2, hαK]
        exact (pow_left_inj₀ (by positivity) hR0.le two_ne_zero).1 this
      have hQ : 4 * R₀ / ((2 - γ) * α₀ * μ * ((K : ℝ) + 1)) = 4 * Lbar / ((2 - γ) * μ * r) := by
        rw [← hαr, ← hr2]; field_simp
      have hKlt : 16 / (2 - γ) ^ 2 * (T : ℝ) ^ 2 * (Lbar / (δ₂ * μ)) ^ 2 < (K : ℝ) + 1 := by
        rw [hKdef]; exact Nat.lt_floor_add_one _
      have hlt : 4 * T * Lbar / ((2 - γ) * δ₂ * μ) < r := by
        have e : (4 * T * Lbar / ((2 - γ) * δ₂ * μ)) ^ 2 =
            16 / (2 - γ) ^ 2 * (T : ℝ) ^ 2 * (Lbar / (δ₂ * μ)) ^ 2 := by field_simp; ring
        exact (pow_lt_pow_iff_left₀ (by positivity) hr0.le two_ne_zero).1 (by rw [e, hr2]; exact hKlt)
      have key : 4 * T * Lbar ≤ δ₂ * ((2 - γ) * μ * r) := by
        rw [div_lt_iff₀ (by positivity)] at hlt
        nlinarith
      have h2' : (T : ℝ) * (4 * R₀ / ((2 - γ) * α₀ * μ * ((K : ℝ) + 1))) ≤ δ₂ := by
        rw [hQ, show (T : ℝ) * (4 * Lbar / ((2 - γ) * μ * r)) = 4 * T * Lbar / ((2 - γ) * μ * r) by
          ring, div_le_iff₀ (by positivity)]
        linarith
      linarith
    set bad := {ω : Fin T → (Fin (K + 1) → Ω) × Fin (K + 1) |
      R₀ / 2 ^ T < Metric.infDist (run prox α₀ K 0 x₀ ω) S} with hbad
    have hgood : badᶜ ⊆ {ω | Metric.infDist (run prox α₀ K 0 x₀ ω) S ≤ ε} := by
      intro ω hω
      simp only [hbad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
      exact hω.trans hsmall
    have hS0 : 0 ≤ ∑ t ∈ Finset.range T, bnd μ η Lbar γ α₀ R₀ K t :=
      Finset.sum_nonneg fun t _ => bnd_nonneg hγ2 hα0 hμ hR0 K t
    have h1 : (1 : ENNReal) ≤ (Measure.pi fun _ : Fin T => epochMeasure P K) bad +
        (Measure.pi fun _ : Fin T => epochMeasure P K) badᶜ := by
      rw [← measure_univ (μ := Measure.pi fun _ : Fin T => epochMeasure P K), ← Set.union_compl_self bad]
      exact measure_union_le _ _
    calc ENNReal.ofReal (1 - 8 / 3 * R₀ ^ 2 * (η / (γ * μ)) ^ 2 - δ₂)
        ≤ ENNReal.ofReal (1 - ∑ t ∈ Finset.range T, bnd μ η Lbar γ α₀ R₀ K t) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 - ENNReal.ofReal (∑ t ∈ Finset.range T, bnd μ η Lbar γ α₀ R₀ K t) := by
          rw [ENNReal.ofReal_sub _ hS0, ENNReal.ofReal_one]
      _ ≤ (Measure.pi fun _ : Fin T => epochMeasure P K) badᶜ := by
          rw [tsub_le_iff_right]
          calc (1 : ENNReal) ≤ _ := h1
            _ ≤ ENNReal.ofReal (∑ t ∈ Finset.range T, bnd μ η Lbar γ α₀ R₀ K t) +
                (Measure.pi fun _ : Fin T => epochMeasure P K) badᶜ := by gcongr
            _ = _ := add_comm _ _
      _ ≤ _ := measure_mono hgood

end OMA.P_arxiv_1907_09547_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09547_c2.main :=
  OMA.P_arxiv_1907_09547_c2.sol
