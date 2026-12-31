import OMAReductions.R_flagged_hesse_ququart_projective_simulability_R2
import Mathlib

-- Credit: @Qwert-ly
open OMA.S_flagged_hesse_ququart_projective_simulability
open Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace FrameApprox
abbrev V := Fin 4 → ℂ
abbrev F := Fin 16 → V
abbrev E := Fin 16 → M4
def P (x : V) : M4 := vecMulVec x (star x)

-- Polarization gives every matrix unit in the complex span.
lemma spanP : Submodule.span ℂ (Set.range P) = ⊤ := by
  let S := Submodule.span ℂ (Set.range P)
  have p (x : V) : P x ∈ S := Submodule.subset_span (Set.mem_range_self x)
  have cross (x y : V) : vecMulVec x (star y) ∈ S := by
    have h (u v : V) : vecMulVec u (star v) + vecMulVec v (star u) ∈ S := by
      convert S.sub_mem (S.sub_mem (p (u + v)) (p u)) (p v) using 1
      unfold P
      rw [star_add, add_vecMulVec, vecMulVec_add, vecMulVec_add]
      abel
    have b := h x (Complex.I • y)
    rw [star_smul, vecMulVec_smul, smul_vecMulVec, Complex.star_def,
      Complex.conj_I] at b
    convert S.smul_mem (2 : ℂ)⁻¹
      (S.add_mem (h x y) (S.smul_mem Complex.I b)) using 1
    rw [smul_add Complex.I, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul, neg_one_smul, add_add_add_comm, add_neg_cancel, add_zero,
      ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  apply top_unique
  intro A _
  rw [matrix_eq_sum_single A]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have h := cross (Pi.single i 1) (Pi.single j 1)
  have he : star (Pi.single j 1 : V) = Pi.single j 1 := by
    ext k
    simp [Pi.single_apply, apply_ite star]
  rw [he, ← single_eq_single_vecMulVec_single] at h
  simpa [Matrix.smul_single] using S.smul_mem (A i j) h

-- The columns are the outer products in entry coordinates.
def idx : Fin 16 ≃ Fin 4 × Fin 4 := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin (4 * 4)).symm
def flat (A : M4) (j : Fin 16) := A (idx j).1 (idx j).2
def D (z : F) : Matrix (Fin 16) (Fin 16) ℂ := of fun j i => flat (P (z i)) j

lemma decode (z : F) (c : Fin 16 → ℂ) (A : M4) :
    D z *ᵥ c = flat A ↔ ∑ i, c i • P (z i) = A := by
  have he : D z *ᵥ c = flat (∑ i, c i • P (z i)) := by
    funext j
    simp [D, flat, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  rw [he]
  refine ⟨fun h => ?_, fun h => congrArg flat h⟩
  ext j k
  simpa [flat] using congrFun h (idx.symm (j,k))

lemma good (z : F) : (D z).det ≠ 0 ↔ LinearIndependent ℂ (fun i => P (z i)) := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
    Fintype.linearIndependent_iff]
  constructor
  · intro h c hc i
    have e := (decode z c 0).mpr hc
    have eq : c = 0 := h (e.trans (mulVec_zero _).symm)
    exact congrFun eq i
  · intro h c d e
    have he : D z *ᵥ (c - d) = flat 0 := by rw [mulVec_sub, e, sub_self]; rfl
    exact sub_eq_zero.mp (funext (h _ ((decode z _ _).mp he)))

lemma sample : ∃ z : F, (D z).det ≠ 0 := by
  obtain ⟨s, hs, he, hi⟩ := exists_linearIndependent ℂ (Set.range P)
  rw [spanP] at he
  let b := Module.Basis.mk hi (by simpa using he.ge)
  let _ := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite s
  have hc : Fintype.card s = 16 := by
    rw [← Module.finrank_eq_card_basis b]
    simp [M4, Module.finrank_matrix]
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose z hz using fun i => hs (e i).property
  exact ⟨z, (good z).mpr (by simp_rw [hz]; exact hi.comp e e.injective)⟩

-- A real analytic determinant with a nonzero sample cannot vanish on a neighborhood.
lemma generic (z : F) : ∃ᶠ w in 𝓝 z, (D w).det ≠ 0 := by
  have ha : AnalyticOnNhd ℝ (fun w => (D w).det) Set.univ := by
    intro w _
    simp only [det_apply', D, of_apply, flat, P, vecMulVec_apply, Pi.star_apply]
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro i _
    have ev (j : Fin 4) : AnalyticAt ℝ (fun x : F => x i j) w :=
      ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.proj i : F →L[ℝ] V)).analyticAt w
    exact (ev _).mul (((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp (ev (idx (σ i)).2))
  intro h
  obtain ⟨w, hw⟩ := sample
  exact hw (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) (h.mono fun _ hx => not_not.mp hx) (Set.mem_univ w))

lemma contInv {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : A.det ≠ 0) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ h

lemma contP : Continuous P := by
  unfold P
  exact continuous_matrix fun i j => by simp only [vecMulVec_apply]; fun_prop

lemma ps (x : V) : (P x).PosSemidef := posSemidef_vecMulVec_self_star x

lemma transform (T : M4) (v : V) : P (T *ᵥ v) = T * P v * Tᴴ := by
  rw [P, P, mul_vecMulVec, vecMulVec_mul, star_mulVec]

section
open scoped MatrixOrder Matrix.Norms.L2Operator

-- Normalize only on the open set where the square root is invertible.
lemma tight (z : F) (hz : ∑ i, P (z i) = 1) :
    ∃ᶠ w in 𝓝 z, (D w).det ≠ 0 ∧ ∑ i, P (w i) = 1 := by
  let S (w : F) := ∑ i, P (w i)
  have pos (w) : 0 ≤ S w := Finset.sum_nonneg fun i _ => (ps _).nonneg
  let R (w : F) := CFC.sqrt (S w)
  have rz : R z = 1 := by simp [R, S, hz]
  have cr : Continuous R :=
    CFC.continuousOn_sqrt.comp_continuous (continuous_finsetSum _ fun i _ =>
      contP.comp (continuous_apply i)) (fun w => pos w)
  have rd : (R z).det ≠ 0 := by simp [rz]
  let f (w : F) : F := fun i => (R w)⁻¹ *ᵥ w i
  have cf : ContinuousAt f z := by
    have ci : ContinuousAt (fun w => (R w)⁻¹) z :=
      (contInv _ rd).comp cr.continuousAt
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    change ContinuousAt (fun w => ∑ k, (R w)⁻¹ j k * w i k) z
    apply tendsto_finsetSum
    intro k _
    have ck : ContinuousAt (fun w => (R w)⁻¹ j k) z :=
      (show Continuous (fun M : M4 => M j k) by fun_prop).continuousAt.comp ci
    exact ck.mul (show ContinuousAt (fun w : F => w i k) z from
      ((continuous_apply k).comp (continuous_apply i)).continuousAt)
  have tf : Tendsto f (𝓝 z) (𝓝 z) := by
    simpa [show f z = z by funext i; simp [f, rz]] using cf.tendsto
  intro h
  obtain ⟨w, hw, hu, bad⟩ := ((generic z).and_eventually
    (((cr.matrix_det.continuousAt).eventually_ne rd).and (tf.eventually h))).exists
  apply bad
  have u := isUnit_iff_ne_zero.mpr hu
  have hr : (R w)ᴴ = R w := (CFC.sqrt_nonneg (S w)).posSemidef.isHermitian
  have ri : (R w)⁻¹ᴴ = (R w)⁻¹ := by rw [conjTranspose_nonsing_inv, hr]
  constructor
  · rw [good, Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp ((good w).mp hw) c
    simpa only [f, transform, ri, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_nonsing_inv_cancel_left _ _ u,
      Matrix.nonsing_inv_mul _ u, Matrix.mul_assoc, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul] using
      congrArg (fun A => R w * A * R w) hc
  · simp only [f, transform, ri, ← Finset.sum_mul, ← Finset.mul_sum]
    have sqr : S w = R w * R w := by unfold R; rw [← sq, CFC.sq_sqrt _ (pos _)]
    change (R w)⁻¹ * S w * (R w)⁻¹ = 1
    rw [sqr, Matrix.nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_nonsing_inv _ u]

end

-- After normalization we can perturb the vectors again and repair tightness
-- by solving for the weights. Uniqueness forces these weights to be real.
def wt (w : F) := (D w)⁻¹ *ᵥ flat 1

lemma weights (w : F) (h : (D w).det ≠ 0) :
    ∑ i, wt w i • P (w i) = 1 := by
  rw [← decode, wt, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

lemma stable (z : F) (h : (D z).det ≠ 0) (hz : ∑ i, P (z i) = 1) :
    ∀ᶠ w in 𝓝 z, (D w).det ≠ 0 ∧ ∀ i, 0 < wt w i := by
  have cd : Continuous D := continuous_matrix fun j i => by
    simp only [D, of_apply, flat]
    exact (contP.comp (continuous_apply i)).matrix_elem _ _
  have ci : ContinuousAt (fun w => (D w)⁻¹) z := (contInv _ h).comp cd.continuousAt
  have cw : ContinuousAt wt z := by unfold wt; fun_prop
  have wz : wt z = 1 := by
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    rw [(decode z _ _).mpr (weights z h), eq_comm, decode]
    simpa using hz
  have hp : ∀ᶠ w in 𝓝 z, ∀ i, 0 < (wt w i).re := by
    rw [eventually_all]
    intro i
    exact (show ContinuousAt (fun w => (wt w i).re) z from
      Complex.continuous_re.continuousAt.comp (continuousAt_pi.mp cw i)).eventually
      (Ioi_mem_nhds (by simp [wz]))
  filter_upwards [cd.matrix_det.continuousAt.eventually_ne h, hp] with w hw hpw
  refine ⟨hw, fun i => ?_⟩
  have eq : (fun j => star (wt w j)) = wt w := by
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw))
    rw [(decode w _ _).mpr (weights w hw), decode]
    have hh (j) : (P (w j))ᴴ = P (w j) := (ps _).isHermitian
    simpa only [conjTranspose_sum, conjTranspose_smul, hh, conjTranspose_one] using
      congrArg Matrix.conjTranspose (weights w hw)
  have e := congrArg Complex.im (congrFun eq i)
  simp at e
  exact Complex.pos_iff.mpr ⟨hpw i, by linarith⟩

-- Gaussian rationals, represented inside the ambient complex field.
def G : Subfield ℂ where
  carrier := {x | ∃ a b : ℚ, x.re = a ∧ x.im = b}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    exact ⟨a+c,b+d, by simp [ha,hb,hc,hd]⟩
  neg_mem' := by
    rintro x ⟨a,b,ha,hb⟩
    exact ⟨-a,-b, by simp [ha,hb]⟩
  mul_mem' := by
    rintro x y ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    exact ⟨a*c-b*d,a*d+b*c, by simp [ha,hb,hc,hd]⟩
  inv_mem' := by
    rintro x ⟨a,b,ha,hb⟩
    exact ⟨a/(a*a+b*b),-b/(a*a+b*b), by
      simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply,ha,hb]⟩

lemma gstar {x : ℂ} (h : x ∈ G) : star x ∈ G := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a,-b, by simp [ha,hb]⟩

lemma denseG : Dense (G : Set ℂ) := by
  let f (p : ℝ × ℝ) : ℂ := p.1 + p.2 * Complex.I
  have hd : DenseRange (fun x : ℚ => (x : ℝ)) := Rat.denseRange_cast
  intro x
  have h := (hd.prodMap hd) (x.re, x.im)
  have cf : Continuous f := by unfold f; fun_prop
  have sub : f '' Set.range (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ)))
      ⊆ (G : Set ℂ) := by
    rintro _ ⟨_, ⟨⟨a,b⟩,rfl⟩,rfl⟩
    exact ⟨a,b, by simp [f]⟩
  simpa [f] using closure_mono sub (image_closure_subset_closure_image cf ⟨_,h,rfl⟩)

lemma allDense {α ι : Type} [TopologicalSpace α] {s : Set α} (h : Dense s) :
    Dense {v : ι → α | ∀ i, v i ∈ s} := by
  simpa [Set.pi, Set.ofPred_forall] using
    (dense_pi (s := fun _ : ι => s) Set.univ (fun _ _ => h))

def GM {n : Type} (A : Matrix n n ℂ) := ∀ i j, A i j ∈ G

lemma denseE : Dense {C : E | ∀ i, GM (C i)} := by
  have hm : Dense {C : M4 | GM C} := by
    let f : (Fin 4 → V) → M4 := fun x => of x
    have cf : Continuous f := continuous_matrix fun _ _ => by simp only [f, of_apply]; fun_prop
    intro C
    have hd := allDense (ι := Fin 4) (allDense (ι := Fin 4) denseG) (fun i j => C i j)
    exact closure_mono (s := f '' {v : Fin 4 → V | ∀ i j, v i j ∈ G})
      (by rintro _ ⟨v,hv,rfl⟩; exact hv)
      (image_closure_subset_closure_image cf ⟨_,hd,rfl⟩)
  exact allDense hm

lemma gP {x : V} (hx : ∀ i, x i ∈ G) : GM (P x) :=
  fun i j => G.mul_mem (hx i) (gstar (hx j))

lemma gOne {n : Type} [DecidableEq n] : GM (1 : Matrix n n ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact G.one_mem
  · exact G.zero_mem

lemma gMul {A B : M4} (ha : GM A) (hb : GM B) : GM (A * B) :=
  fun i j => G.sum_mem fun k _ => G.mul_mem (ha i k) (hb k j)

lemma gDet {A : Matrix (Fin 16) (Fin 16) ℂ} (ha : GM A) : A.det ∈ G := by
  rw [det_apply']
  exact G.sum_mem fun σ _ => G.mul_mem (G.intCast_mem _) (G.prod_mem fun i _ => ha _ _)

lemma gWt {w : F} (hw : ∀ i j, w i j ∈ G) (i : Fin 16) : wt w i ∈ G := by
  have hd : GM (D w) := fun j k => gP (hw k) _ _
  have hi : GM (D w)⁻¹ := by
    intro j k
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    refine G.mul_mem (G.inv_mem (gDet hd)) (gDet ?_)
    intro a b
    by_cases e : a = k
    · subst a
      simp only [updateRow_self, Pi.single_apply]
      split
      · exact G.one_mem
      · exact G.zero_mem
    · rw [updateRow_ne e]
      exact hd _ _
  exact G.sum_mem fun j _ => G.mul_mem (hi i j) (gOne (n := Fin 4) (idx j).1 (idx j).2)

lemma clearReal {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, ∃ q : ℚ, x i = q) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, ∃ a : ℤ, (n : ℝ) * x i = a := by
  choose q hq using hx
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun i _ => (q i).den_pos), fun i => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  rw [hk, hq, Rat.cast_def]
  push_cast
  have hd : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  field_simp

def Integral (A : E) := ∀ i j k, ∃ a b : ℤ,
  (A i j k).re = (a : ℝ) ∧ (A i j k).im = (b : ℝ)

lemma clearG (A : E) (ha : ∀ i, GM (A i)) :
    ∃ n : ℕ, 0 < n ∧ Integral ((n : ℂ) • A) := by
  let f (u : Bool × Fin 16 × Fin 4 × Fin 4) :=
    let x := A u.2.1 u.2.2.1 u.2.2.2
    if u.1 then x.re else x.im
  have hf (u) : ∃ q : ℚ, f u = q := by
    obtain ⟨a,b,ea,eb⟩ := ha u.2.1 u.2.2.1 u.2.2.2
    dsimp [f]
    split
    · exact ⟨a,ea⟩
    · exact ⟨b,eb⟩
  obtain ⟨n,hn,h⟩ := clearReal f hf
  refine ⟨n,hn,fun i j k => ?_⟩
  obtain ⟨a,ea⟩ := h (true,i,j,k)
  obtain ⟨b,eb⟩ := h (false,i,j,k)
  exact ⟨a,b, by simpa [f] using And.intro ea eb⟩

lemma squareP (x : V) : P x * P x = (P x).trace • P x := by
  unfold P
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_vecMulVec, dotProduct_comm]

lemma trPos {x : V} (h : x ≠ 0) : 0 < (P x).trace := by
  rw [P, trace_vecMulVec, dotProduct_self_star_pos_iff]
  exact h

def Q (x : V) : M4 := 1 - (P x).trace⁻¹ • P x

lemma qp {x : V} (hx : x ≠ 0) : Q x * P x = 0 := by
  rw [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, squareP,
    inv_smul_smul₀ (trPos hx).ne', sub_self]

lemma rps (x : V) : ((P x).trace⁻¹ • P x).PosSemidef := by
  have ht := (ps x).trace_nonneg
  have he : (P x).trace = ((P x).trace.re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using ht)
  apply (ps x).smul
  rw [he, ← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Complex.nonneg_iff.mp ht).1)

lemma qherm (x : V) : (Q x)ᴴ = Q x := isHermitian_one.sub (rps x).isHermitian

lemma qps {x : V} (hx : x ≠ 0) : (Q x).PosSemidef := by
  have he : (Q x)ᴴ * Q x = Q x := by
    rw [qherm]
    conv_lhs => rhs; unfold Q
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, qp hx, smul_zero, sub_zero]
  exact he ▸ posSemidef_conjTranspose_mul_self (Q x)

lemma complement {X Y : M4} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (e : X + Y = 1) {a b : ℂ} (ha : 0 < a) (hb : 0 < b) :
    (a • X + b • Y).PosDef := by
  let c : ℂ := (min a.re b.re : ℝ)
  have hca : c ≤ a := Complex.le_def.mpr ⟨min_le_left _ _, (Complex.pos_iff.mp ha).2⟩
  have hcb : c ≤ b := Complex.le_def.mpr ⟨min_le_right _ _, (Complex.pos_iff.mp hb).2⟩
  have hc : 0 < c := Complex.zero_lt_real.mpr
    (lt_min (Complex.pos_iff.mp ha).1 (Complex.pos_iff.mp hb).1)
  have eq : a • X + b • Y = c • (1 : M4) + ((a-c) • X + (b-c) • Y) := by
    rw [← e, smul_add, sub_smul, sub_smul]
    abel
  rw [eq]
  exact (PosDef.one.smul hc).add_posSemidef
    ((hx.smul (sub_nonneg.mpr hca)).add (hy.smul (sub_nonneg.mpr hcb)))

-- The regularizer acts only on the orthogonal complement of the contact vector.
def cost (x : V) (C : M4) (t : ℂ) : M4 :=
  (Q x)ᴴ * (Cᴴ * C) * Q x + t • Q x

lemma costOK {x : V} (hx : x ≠ 0) (C : M4) {t a b : ℂ}
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    (a • P x).PosSemidef ∧ (a • P x) * (a • P x) = (a • P x).trace • (a • P x) ∧
    (b • cost x C t).PosSemidef ∧ (b • cost x C t) * (a • P x) = 0 ∧
    (b • cost x C t + a • P x).PosDef := by
  have hc := (posSemidef_conjTranspose_mul_self C).conjTranspose_mul_mul_same (Q x)
  refine ⟨(ps x).smul ha.le, ?_, (hc.add ((qps hx).smul ht.le)).smul hb.le, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, squareP, trace_smul, smul_eq_mul, mul_smul,
      smul_comm (P x).trace a]
  · rw [Matrix.smul_mul, Matrix.mul_smul, cost, Matrix.add_mul,
      Matrix.mul_assoc _ (Q x), qp hx, Matrix.mul_zero, Matrix.smul_mul, qp hx]
    simp
  · have he : Q x + (P x).trace⁻¹ • P x = 1 := sub_add_cancel _ _
    have hp := complement (qps hx) (rps x) he (mul_pos hb ht) (mul_pos ha (trPos hx))
    rw [mul_smul a, smul_inv_smul₀ (trPos hx).ne'] at hp
    rw [cost, smul_add, smul_smul, add_assoc]
    exact PosDef.posSemidef_add (hc.smul hb.le) hp

lemma gCost {x : V} {C : M4} {t : ℂ} (hx : ∀ j, x j ∈ G) (hc : GM C) (ht : t ∈ G) :
    GM (cost x C t) := by
  have hq : GM (Q x) := by
    have htr : (P x).trace ∈ G := G.sum_mem fun i _ => gP hx i i
    exact fun i j => G.sub_mem (gOne i j) (G.mul_mem (G.inv_mem htr) (gP hx i j))
  have adj {M : M4} (h : GM M) : GM Mᴴ := fun i j => gstar (h j i)
  have h := gMul (gMul (adj hq) (gMul (adj hc) hc)) hq
  exact fun i j => G.add_mem (h i j) (G.mul_mem ht (hq i j))

def target : Set E :=
  {L | ∃ (s : ℝ) (n : ℕ) (A B : Fin 16 → M4),
      0 < s ∧ L = s • B ∧ 0 < n ∧
      (∀ i j k, ∃ a b c d : ℤ,
        (A i j k).re = (a : ℝ) ∧ (A i j k).im = (b : ℝ) ∧
        (B i j k).re = (c : ℝ) ∧ (B i j k).im = (d : ℝ)) ∧
      (∀ i, (A i).PosSemidef ∧ A i * A i = (A i).trace • A i ∧
        (B i).PosSemidef ∧ B i * A i = 0 ∧ (B i + A i).PosDef) ∧
      (∑ i, A i) = (n : ℂ) • (1 : M4) ∧
      (∀ d : Fin 16 → ℝ, (∑ i, (d i : ℂ) • A i) = 0 → ∀ i, d i = 0)}

def costs (w : F) (C : E) (t : ℂ) : E := fun i => cost (w i) (C i) t

lemma nz {w : F} (hw : (D w).det ≠ 0) (i : Fin 16) : w i ≠ 0 := by
  intro he
  have h : P (w i) ≠ 0 := ((good w).mp hw).ne_zero i
  exact h (by simp [he, P])

lemma integerData {w : F} {C : E} {t : ℂ} (hw : (D w).det ≠ 0)
    (hp : ∀ i, 0 < wt w i) (gw : ∀ i j, w i j ∈ G)
    (gc : ∀ i, GM (C i)) (ht : 0 < t) (gt : t ∈ G) : costs w C t ∈ target := by
  let A : E := fun i => wt w i • P (w i)
  have ga (i) : GM (A i) := fun j k => G.mul_mem (gWt gw i) (gP (gw i) j k)
  obtain ⟨n,hn,ha⟩ := clearG A ga
  obtain ⟨m,hm,hb⟩ := clearG (costs w C t) fun i => gCost (gw i) (gc i) gt
  have nc : (0 : ℂ) < n := by exact_mod_cast hn
  have mc : (0 : ℂ) < m := by exact_mod_cast hm
  refine ⟨(m : ℝ)⁻¹,n,(n : ℂ) • A,(m : ℂ) • costs w C t, by positivity, ?_,hn,
    ?_,?_,?_,?_⟩
  · funext i
    apply Matrix.ext
    intro j k
    simp only [Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, smul_eq_mul]
    rw [inv_mul_cancel_left₀ mc.ne']
  · intro i j k
    obtain ⟨a,b,h1,h2⟩ := ha i j k
    obtain ⟨c,d,h3,h4⟩ := hb i j k
    exact ⟨a,b,c,d,h1,h2,h3,h4⟩
  · intro i
    simp only [Pi.smul_apply, A, smul_smul, costs]
    simpa only [smul_smul] using costOK (nz hw i) (C i) ht (mul_pos nc (hp i)) mc
  · simp only [Pi.smul_apply, ← Finset.smul_sum, A, weights w hw]
  · intro d hd i
    simp only [Pi.smul_apply, A, smul_smul] at hd
    have h := Fintype.linearIndependent_iff.mp ((good w).mp hw)
      (fun j => (d j : ℂ) * ((n : ℂ) * wt w j)) hd i
    exact Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h).resolve_right (mul_pos nc (hp i)).ne')

lemma contFrame (w : F) (hw : ∀ i, w i ≠ 0) (C : E) (t : ℂ) :
    ContinuousAt (fun z => costs z C t) w := by
  have hq (i) : ContinuousAt (fun z : F => Q (z i)) w := by
    unfold Q
    have h : Continuous (fun z : F => (P (z i)).trace) :=
      (contP.comp (continuous_apply i)).matrix_trace
    exact continuousAt_const.sub
      ((h.continuousAt.inv₀ (trPos (hw i)).ne').smul
        (contP.comp (continuous_apply i)).continuousAt)
  refine continuousAt_pi.mpr fun i => ?_
  have hc : Continuous (fun X : M4 => Xᴴ * ((C i)ᴴ * C i) * X + t • X) := by fun_prop
  exact hc.continuousAt.comp (hq i)

-- Close first in the rational directions, then in the generic tight frames.
lemma frames (z : F) (hz : ∀ i, z i ≠ 0) (hs : ∑ i, P (z i) = 1)
    {C : E} (hc : ∀ i, GM (C i)) {t : ℂ} (ht : 0 < t) (gt : t ∈ G) :
    costs z C t ∈ closure target := by
  refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (contFrame z hz C t).tendsto
  apply (tight z hs).mono
  rintro w ⟨hw,he⟩
  have hd : Dense {v : F | ∀ i j, v i j ∈ G} := allDense (allDense denseG)
  refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (contFrame w (nz hw) C t).tendsto
  apply ((mem_closure_iff_frequently.mp (hd w)).and_eventually (stable w hw he)).mono
  rintro v ⟨gv,hv,hp⟩
  exact subset_closure (integerData hv hp gv hc ht gt)

lemma matrices (z : F) (hz : ∀ i, z i ≠ 0) (hs : ∑ i, P (z i) = 1)
    (C : E) {t : ℂ} (ht : 0 < t) (gt : t ∈ G) : costs z C t ∈ closure target := by
  have h : Continuous (fun B => costs z B t) := by unfold costs cost; fun_prop
  refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (h.tendsto C)
  exact (mem_closure_iff_frequently.mp (denseE C)).mono fun _ hc => frames z hz hs hc ht gt

lemma limitCost (z : F) (hz : ∀ i, z i ≠ 0) (hs : ∑ i, P (z i) = 1) (C : E) :
    costs z C 0 ∈ closure target := by
  have h : Continuous (costs z C) := by unfold costs cost; fun_prop
  have ht := h.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  refine isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  apply matrices z hz hs C
  · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simpa using Complex.zero_lt_real.mpr hp
  · exact G.div_mem G.one_mem (G.add_mem (by simp) G.one_mem)

open scoped MatrixOrder Matrix.Norms.L2Operator

lemma recover (x : V) (K : M4) (hk : K.PosSemidef) (he : K * P x = 0) :
    cost x (CFC.sqrt K) 0 = K := by
  have hr : (CFC.sqrt K)ᴴ = CFC.sqrt K := (CFC.sqrt_nonneg K).posSemidef.isHermitian
  have hq : K * Q x = K := by
    rw [Q, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, he, smul_zero, sub_zero]
  have hq' : (Q x)ᴴ * K = K := by
    have kh : Kᴴ = K := hk.isHermitian
    simpa only [conjTranspose_mul, kh] using congrArg Matrix.conjTranspose hq
  rw [cost, hr, ← sq, CFC.sq_sqrt _ hk.nonneg, hq', hq, zero_smul, add_zero]

end FrameApprox

open FrameApprox
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem OMA.solution : OMA.R_flagged_hesse_ququart_projective_simulability_R2.H4 := by
  intro z K hz hs
  let C (i) := CFC.sqrt (K i)
  have he : costs z C 0 = K :=
    funext fun i => recover (z i) (K i) (hz i).2.1 (hz i).2.2
  exact he ▸ limitCost z (fun i => (hz i).1) hs C
