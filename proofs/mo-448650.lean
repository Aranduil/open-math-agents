import OMAStatements.S_mo_448650

-- Problem: mo-448650
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Credit: @sashaMSU for the frame proof of nondegeneracy and simplified norm bounds.
--
-- Proof outline (original argument; the coproduct and right invariance are not needed).
-- Write theta(x) = sum_i <v_i, x v_i>. Since theta extends psi, the map La |-> (pi(a) v_i)_i is an isometry U
-- (frame), so every v_i is right bounded. Hence any admissible pair (y, eta) in the Plancherel infimum satisfies
-- |eta|^2 = theta(y* y), and it remains to find one admissible eta when theta(y* y) is finite (joint).
-- Take eta = U* (y v_i)_i. For a right bounded pair (xi, R) let u_F = xi - sum_{i in F} R R_i* v_i. Then
-- pi(a) u_F tends to 0 and y u_F tends to z = y xi - R eta, and z = 0 is shown by a Baire category argument (vanish):
--   * detect: for each b in M some bounded w has w z nonzero and w b u_F bounded. This uses the field semifinite,
--     that every nonzero positive x dominates a nonzero element of finite weight. With the weaker usual notion of
--     semifiniteness the argument fails (unbounded densities on B(l2)).
--   * small: there are b in M of arbitrarily small norm with b u_F tending to a point near z. This uses that pi is
--     nondegenerate (nondeg), which follows directly from the isometric frame.

open OMA.S_mo_448650 Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal ENNReal
noncomputable section
namespace WeightProof
variable {Q : AlgebraicQuantumGroup} {g : GNSData Q} {m : MultUnitaryData Q g}
variable (θ : RightInvNSFWeight Q g m)
abbrev Op {Q : AlgebraicQuantumGroup} (g : GNSData Q) := g.H →L[ℂ] g.H
open scoped ComplexOrder
open ContinuousLinearMap

lemma commStar {T : Op g} (h : inCommutant g T) : inCommutant g (star T) := by
  intro a
  simpa [g.π_star] using congrArg star (h (star a)).symm

lemma mStar {x : Op g} (h : inVNA g x) : inVNA g (star x) := by
  intro T ht
  simpa using congrArg star (h _ (commStar ht)).symm

lemma mMul {x y : Op g} (h : inVNA g x) (k : inVNA g y) : inVNA g (x*y) := by
  intro T ht
  rw [← mul_assoc, h T ht, mul_assoc, k T ht, mul_assoc]

lemma mPi (g : GNSData Q) (a : Q.A) : inVNA g (g.π a) := fun _ h => h a

lemma rightComm {ξ : g.H} {R : Op g} (h : RightMultOp g ξ R) : inCommutant g R := by
  intro a
  ext v
  refine g.Λ_dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  rw [mul_apply_eq_comp, mul_apply_eq_comp, g.π_apply_Λ, h, h, g.π_mul, mul_apply_eq_comp]

lemma sqInner (x : Op g) (v : g.H) :
    (⟪v, (star x * x) v⟫_ℂ).re = ‖x v‖ ^ 2 := by
  rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

lemma sqPos (x : Op g) : IsPositiveOp (star x * x) := by
  refine ⟨by unfold IsSelfAdjoint; simp, fun v => ?_⟩
  rw [sqInner]
  positivity

lemma sqRoot {x : Op g} (hx : inVNA g x) (hp : IsPositiveOp x) :
    ∃ y : Op g, inVNA g y ∧ star y * y = x := by
  have hn : 0 ≤ x := by
    rw [nonneg_iff_isPositive]
    refine ⟨hp.1.isSymmetric, fun v => ?_⟩
    change 0 ≤ (⟪x v, v⟫_ℂ).re
    rw [← inner_conj_symm, Complex.conj_re]
    exact hp.2 v
  refine ⟨CFC.sqrt x, ?_, ?_⟩
  · intro T ht
    have h : Commute x T := (hx T ht).symm
    rw [CFC.sqrt_eq_real_sqrt x hn]
    exact (h.cfcₙ (by rw [hp.1]; exact h) Real.sqrt).symm.eq
  · rw [(CFC.sqrt_nonneg x).isSelfAdjoint, CFC.sqrt_mul_sqrt_self x hn]

lemma valSq {y : Op g} (hy : inVNA g y) :
    θ.val (star y * y) = ∑' i, ENNReal.ofReal (‖y (θ.vec i)‖ ^ 2) := by
  rw [θ.normal _ (mMul (mStar hy) hy) (sqPos y)]
  simp_rw [sqInner]

abbrev Col := lp (fun _ : θ.idx => g.H) 2

lemma colNorm (u : Col θ) :
    (∑' i, ENNReal.ofReal (‖u i‖ ^ 2)) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have h : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable fun i => ‖u i‖ ^ 2 := by
    simpa using (memℓp_gen_iff h).mp (lp.memℓp u)
  have he : ‖u‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 := by simpa using lp.norm_rpow_eq_tsum h u
  rw [he, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs]

lemma colMem {y : Op g} (hy : inVNA g y) (hf : θ.val (star y * y) ≠ ⊤) :
    Memℓp (fun i => y (θ.vec i)) 2 := by
  rw [valSq θ hy] at hf
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hf

lemma piVal (a : Q.A) :
    θ.val (star (g.π a) * g.π a) = ENNReal.ofReal (‖g.Λ a‖ ^ 2) := by
  have he : g.π (star a * a) = star (g.π a) * g.π a := by rw [g.π_mul, g.π_star]
  rw [← he, θ.extends_ψ _ (he.symm ▸ sqPos (g.π a)), ← g.Λ_inner]
  congr 1
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

lemma frame :
    ∃ U : g.H →ₗᵢ[ℂ] Col θ, ∀ a i, U (g.Λ a) i = g.π a (θ.vec i) := by
  let f : Q.A →ₗ[ℂ] Col θ :=
    { toFun := fun a => ⟨_, colMem θ (mPi g a) (by rw [piVal]; simp)⟩
      map_add' := by intro a b; ext i; change g.π (a+b) _ = g.π a _ + g.π b _; simp
      map_smul' := by intro c a; ext i; change g.π (c • a) _ = c • g.π a _; simp }
  have fn (a : Q.A) : ‖f a‖ = ‖g.Λ a‖ := by
    have h := (colNorm θ (f a)).symm.trans ((valSq θ (mPi g a)).symm.trans (piVal θ a))
    have hh := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h
    nlinarith [norm_nonneg (f a), norm_nonneg (g.Λ a)]
  let F := f.extendOfNorm g.Λ
  have hF (a : Q.A) : F (g.Λ a) = f a :=
    LinearMap.extendOfNorm_eq g.Λ_dense ⟨1, by simp [fn]⟩ a
  have hm (v : g.H) : ‖F v‖ = ‖v‖ := by
    refine g.Λ_dense.induction_on v (isClosed_eq (by fun_prop) continuous_norm) ?_
    intro a
    rw [hF, fn]
  refine ⟨⟨F.toLinearMap, hm⟩, fun a i => ?_⟩
  exact congrArg (fun t : Col θ => t i) (hF a)
lemma projComm (L : Submodule ℂ g.H) (T : Op g)
    (h : ∀ v ∈ L, T v ∈ L) (k : ∀ v ∈ L, star T v ∈ L) :
    L.topologicalClosure.starProjection * T = T * L.topologicalClosure.starProjection := by
  let K := L.topologicalClosure
  have hi (S : Op g) (hs : ∀ v ∈ L, S v ∈ L) (v : g.H) (hv : v ∈ K) : S v ∈ K :=
    closure_minimal (s := (L : Set g.H)) (t := S ⁻¹' (K : Set g.H))
      (fun x hx => L.le_topologicalClosure (hs x hx))
      (L.isClosed_topologicalClosure.preimage S.continuous) hv
  ext v
  change K.starProjection (T v) = T (K.starProjection v)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hi T h _ (K.starProjection_apply_mem v)) ?_
  intro w hw
  rw [← map_sub, ← adjoint_inner_right]
  exact (K.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal v)
    _ (hi _ k _ hw)

def orbit (g : GNSData Q) (z : g.H) : Submodule ℂ g.H where
  carrier := {v | ∃ T, inCommutant g T ∧ T z = v}
  add_mem' := by
    rintro _ _ ⟨S,hS,rfl⟩ ⟨T,hT,rfl⟩
    exact ⟨S+T, fun a => by rw [add_mul, mul_add, hS a, hT a], rfl⟩
  zero_mem' := ⟨0, fun _ => by simp, rfl⟩
  smul_mem' := by
    rintro c _ ⟨S,hS,rfl⟩
    exact ⟨c • S, fun a => by rw [smul_mul_assoc, mul_smul_comm, hS a], rfl⟩

lemma orbitP (g : GNSData Q) (z : g.H) :
    inVNA g (orbit g z).topologicalClosure.starProjection := by
  have h (T : Op g) (ht : inCommutant g T) : ∀ v ∈ orbit g z, T v ∈ orbit g z := by
    rintro _ ⟨S,hs,rfl⟩
    exact ⟨T*S, fun a => by rw [mul_assoc, hs a, ← mul_assoc, ht a, mul_assoc], rfl⟩
  exact fun T ht => (projComm _ T (h T ht) (h _ (commStar ht))).symm


lemma factor {d y : Op g} (h : ∀ v, ‖y v‖ ≤ ‖d v‖) :
    ∃ w : Op g, ∀ v, w (d v) = y v := by
  let L := LinearMap.range d.toLinearMap
  let K := L.topologicalClosure
  let e := d.toLinearMap.codRestrict K (fun v => L.le_topologicalClosure ⟨v, rfl⟩)
  have hd : DenseRange e := by
    intro v
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact v.property
  let w := y.toLinearMap.extendOfNorm e
  refine ⟨w.comp K.orthogonalProjectionOnto, fun v => ?_⟩
  have he : K.orthogonalProjectionOnto (d v) = e v :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (e v).property)
  rw [comp_apply, he]
  exact LinearMap.extendOfNorm_eq hd ⟨1, fun t => by rw [one_mul]; exact h t⟩ v

def Bdd {ι : Type} (u : ι → g.H) (b : Op g) := ∃ C : ℝ, ∀ i, ‖b (u i)‖ ≤ C

lemma detect {ι : Type} (u : ι → g.H)
    (hu : ∀ y : Op g, inVNA g y → θ.val (star y * y) ≠ ⊤ → Bdd u y)
    (z : g.H) (hz : z ≠ 0) (b : Op g) (hb : inVNA g b) :
    ∃ w : Op g, w z ≠ 0 ∧ Bdd u (w*b) := by
  let K := (orbit g z).topologicalClosure
  let p := K.starProjection
  have hp : inVNA g p := orbitP g z
  have hpz : p z = z := Submodule.starProjection_eq_self_iff.mpr
    ((orbit g z).le_topologicalClosure ⟨1, fun _ => by simp, rfl⟩)
  let d := p * b
  by_cases hd : d = 0
  · exact ⟨p, by rw [hpz]; exact hz, 0, fun i => by change ‖d _‖ ≤ _; simp [hd]⟩
  have hm := mMul hp hb
  have hn : star d * d ≠ 0 := by
    intro he
    apply hd
    ext v
    have h := sqInner d v
    rw [he, zero_apply, inner_zero_right, Complex.zero_re] at h
    exact norm_eq_zero.mp (by nlinarith)
  obtain ⟨c,hc,hcp,hcn,hsub,hfin⟩ :=
    θ.semifinite _ (mMul (mStar hm) hm) (sqPos d) hn
  obtain ⟨y,hy,rfl⟩ := sqRoot hc hcp
  have hh (v : g.H) : ‖y v‖ ≤ ‖d v‖ := by
    have hs := hsub.2 v
    rw [sub_apply, inner_sub_right, Complex.sub_re, sqInner, sqInner] at hs
    nlinarith [norm_nonneg (d v)]
  obtain ⟨w,hw⟩ := factor hh
  have he : ∃ T : Op g, inCommutant g T ∧ w (p (T z)) ≠ 0 := by
    by_contra! he
    have hzero : (K : Set g.H) ⊆ {v | w (p v) = 0} := by
      refine closure_minimal (s := (orbit g z : Set g.H)) ?_
        (isClosed_eq (by fun_prop) continuous_const)
      rintro _ ⟨T,hT,rfl⟩
      exact he T hT
    apply hcn
    have hy0 : y = 0 := by
      ext v
      have h : w (p (p (b v))) = 0 := hzero (K.starProjection_apply_mem _)
      have hpp : p (p (b v)) = p (b v) :=
        Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _)
      rw [hpp] at h
      exact (hw v).symm.trans h
    simp [hy0]
  obtain ⟨T,hT,ht⟩ := he
  obtain ⟨C,hC⟩ := hu y hy hfin
  refine ⟨w * p * T, ht, ‖T‖ * C, fun i => ?_⟩
  rw [mul_assoc, hb T hT, ← mul_assoc]
  change ‖w (d (T (u i)))‖ ≤ _
  rw [hw, ← mul_apply_eq_comp, ← hy T hT, mul_apply_eq_comp]
  exact (T.le_opNorm (y (u i))).trans (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))

def coord (U : g.H →ₗᵢ[ℂ] Col θ) (i : θ.idx) : Op g :=
  (lp.evalCLM ℂ (fun _ : θ.idx => g.H) 2 i).comp U.toContinuousLinearMap

lemma coordR {U : g.H →ₗᵢ[ℂ] Col θ} (hU : ∀ a i, U (g.Λ a) i = g.π a (θ.vec i)) (i : θ.idx) :
    RightMultOp g (θ.vec i) (coord θ U i) := fun a => hU a i

-- The common kernel is invariant under each frame coordinate R.
-- It is also perpendicular to range R, by density of Λ and the formula
-- R (Λ a) = π(a) v. Thus all coordinates of a kernel vector vanish.
include θ in
lemma nondeg {z : g.H} (h : ∀ a, g.π a z = 0) : z = 0 := by
  obtain ⟨U,hU⟩ := frame θ
  apply U.injective
  rw [map_zero]
  ext i
  let R := coord θ U i
  have hr : RightMultOp g (θ.vec i) R := coordR θ hU i
  change R z = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine g.Λ_dense.induction_on (p := fun v => ⟪R z, R v⟫_ℂ = 0) z
    (isClosed_eq (by fun_prop) continuous_const) fun a => ?_
  rw [hr, ← star_star a, g.π_star, star_eq_adjoint, adjoint_inner_right,
    ← mul_apply_eq_comp, ← rightComm hr, mul_apply_eq_comp, h, map_zero, inner_zero_left]

include θ in
lemma approx {y : Op g} (hy : inVNA g y) (z : g.H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Q.A, ‖y z - g.π a z‖ < δ := by
  let L : Submodule ℂ g.H := LinearMap.range ((ContinuousLinearMap.apply ℂ g.H z).toLinearMap ∘ₗ g.π)
  let q := L.topologicalClosure.starProjection
  have hL (a : Q.A) : ∀ v ∈ L, g.π a v ∈ L := by
    rintro _ ⟨b, rfl⟩
    exact ⟨a * b, by simp [g.π_mul]⟩
  have hq : inCommutant g q := fun a =>
    projComm L (g.π a) (hL a) (by rw [← g.π_star]; exact hL (star a))
  have hz : q z = z := by
    have h0 : z - q z = 0 := nondeg θ fun a => by
      have h1 : g.π a (q z) = q (g.π a z) := by
        rw [← mul_apply_eq_comp, ← hq a, mul_apply_eq_comp]
      have h2 : q (g.π a z) = g.π a z := Submodule.starProjection_eq_self_iff.mpr
        (L.le_topologicalClosure ⟨a, rfl⟩)
      rw [map_sub, h1, h2, sub_self]
    exact (sub_eq_zero.mp h0).symm
  have hyz : y z ∈ L.topologicalClosure := by
    have h1 : q (y z) = y z := by
      rw [← mul_apply_eq_comp, hy q hq, mul_apply_eq_comp, hz]
    rw [← h1]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hyz δ hδ
  exact ⟨a, by rw [dist_eq_norm] at ha; exact ha⟩

lemma unitP (d : Op g) (k : ℝ) (hk : 0 ≤ k) : IsUnit (1 + (k : ℂ) • (d * star d) : Op g) := by
  have h0 : (0 : Op g) ≤ (k : ℂ) • (d * star d) :=
    smul_nonneg (by exact_mod_cast hk) (mul_star_self_nonneg d)
  exact CStarAlgebra.isUnit_of_le (1 : Op g) (le_add_of_nonneg_right h0)

include θ in
lemma small {ι : Type} {l : Filter ι} (u : ι → g.H)
    (hA : ∀ a, Tendsto (fun i => g.π a (u i)) l (𝓝 0)) (hB : ∀ a, Bdd u (g.π a))
    {y : Op g} (hy : inVNA g y) (hb : Bdd u y) {z : g.H}
    (hz : Tendsto (fun i => y (u i)) l (𝓝 z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Op g, inVNA g b ∧ Bdd u b ∧ ‖b‖ ≤ ε ∧
      ∃ z' : g.H, Tendsto (fun i => b (u i)) l (𝓝 z') ∧ ‖z' - z‖ ≤ ε := by
  obtain ⟨a, ha⟩ := approx θ (mStar hy) z (sq_pos_of_pos hε)
  let d : Op g := y - g.π (star a)
  have hd : inVNA g d := fun T hT => by
    rw [mul_sub, sub_mul, hy T hT, mPi g (star a) T hT]
  have hds : ‖star d z‖ ≤ ε ^ 2 := by
    have : star d z = star y z - g.π a z := by simp [d, g.π_star]
    rw [this]; exact ha.le
  have hdz : Tendsto (fun i => d (u i)) l (𝓝 z) := by
    simpa [d] using hz.sub (hA (star a))
  obtain ⟨C₁, hC₁⟩ := hb
  obtain ⟨C₂, hC₂⟩ := hB (star a)
  let k : ℝ := (ε ^ 2)⁻¹
  have hk : 0 < k := by positivity
  obtain ⟨P, hP⟩ := unitP d k hk.le
  let w : Op g := ↑P⁻¹
  have hPw (v : g.H) : w v + (k : ℂ) • d (star d (w v)) = v := by
    have h := congrArg (fun T : Op g => T v) P.mul_inv
    rw [hP] at h
    simpa [w] using h
  have hw : inVNA g w := fun T hT => by
    have h1 : Commute T (P : Op g) := by
      rw [hP]
      refine (Commute.one_right T).add_right (Commute.smul_right ?_ _)
      exact Commute.mul_right (hd T hT) (mStar hd T hT)
    exact h1.units_inv_right.eq
  have hbn (v : g.H) : ‖w (d v)‖ ≤ ε / 2 * ‖v‖ := by
    set t := w (d v) with ht
    have h1 := congrArg (fun s => (⟪t, s⟫_ℂ).re) (hPw (d v))
    simp only [← ht, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul] at h1
    have h2 : (⟪t, t⟫_ℂ).re = ‖t‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) t).symm
    have h3 : (⟪t, d (star d t)⟫_ℂ).re = ‖star d t‖ ^ 2 := by
      rw [← adjoint_inner_left, ← star_eq_adjoint]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have h4 : (⟪t, d v⟫_ℂ).re ≤ ‖star d t‖ * ‖v‖ := by
      rw [← adjoint_inner_left, ← star_eq_adjoint]
      exact re_inner_le_norm (𝕜 := ℂ) _ _
    rw [h2, h3] at h1
    have H := h1.le.trans h4
    unfold k at H
    field_simp at H
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hε)
    nlinarith only [H, sq_nonneg (2 * ‖star d t‖ - ε^2 * ‖v‖)]
  refine ⟨w * d, mMul hw hd, ⟨‖w‖ * (C₁ + C₂), fun i => ?_⟩, ?_, w z, ?_, ?_⟩
  · refine (w.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_sub_le _ _).trans (add_le_add (hC₁ i) (hC₂ i))
  · refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => (hbn v).trans ?_
    nlinarith [norm_nonneg v]
  · exact (w.continuous.tendsto z).comp hdz
  · have h1 : w z - z = -((k : ℂ) • w (d (star d z))) := by
      have h2 : w (z + (k : ℂ) • d (star d z)) = z := by
        have h := congrArg (fun T : Op g => T z) P.inv_mul
        rw [hP] at h
        simpa [w] using h
      rw [map_add, map_smul] at h2
      calc w z - z = w z - (w z + (k : ℂ) • w (d (star d z))) := by rw [h2]
        _ = _ := sub_add_cancel_left _ _
    rw [h1, norm_neg, norm_smul]
    have h3 := hbn (star d z)
    have hkn : ‖(k : ℂ)‖ = k := by simp [abs_of_pos hk]
    rw [hkn]
    unfold k
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hε)]
    nlinarith [mul_le_mul_of_nonneg_left hds hε.le, pow_pos hε 3]

lemma baireOf (E : Type) [NormedAddCommGroup E] [CompleteSpace E] : BaireSpace E := inferInstance

def bddSub {ι : Type} (u : ι → g.H) : Submodule ℂ (Op g) where
  carrier := {b | inVNA g b ∧ Bdd u b}
  add_mem' := by
    rintro b c ⟨hb, C, hC⟩ ⟨hc, D, hD⟩
    exact ⟨fun T hT => by rw [mul_add, add_mul, hb T hT, hc T hT], C + D,
      fun i => (norm_add_le _ _).trans (add_le_add (hC i) (hD i))⟩
  zero_mem' := ⟨fun T _ => by simp, 0, fun i => by simp⟩
  smul_mem' := by
    rintro c b ⟨hb, C, hC⟩
    exact ⟨fun T hT => by rw [mul_smul_comm, smul_mul_assoc, hb T hT], ‖c‖ * C, fun i => by
      rw [ContinuousLinearMap.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)⟩

lemma closureM {ι : Type} (u : ι → g.H) {b : Op g} (hb : b ∈ (bddSub u).topologicalClosure) :
    inVNA g b := by
  intro T hT
  have hc : IsClosed {c : Op g | T * c = c * T} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  exact closure_minimal (s := (bddSub u : Set (Op g))) (fun c hc => hc.1 T hT) hc hb

lemma vanish {ι : Type} {l : Filter ι} [l.NeBot] (u : ι → g.H)
    (hu : ∀ y : Op g, inVNA g y → θ.val (star y * y) ≠ ⊤ → Bdd u y)
    (hA : ∀ a, Tendsto (fun i => g.π a (u i)) l (𝓝 0))
    {y : Op g} (hy : inVNA g y) (hb : Bdd u y) {z : g.H}
    (hz : Tendsto (fun i => y (u i)) l (𝓝 z)) : z = 0 := by
  by_contra hz0
  have hB (a : Q.A) : Bdd u (g.π a) := hu _ (mPi g a) (by rw [piVal]; simp)
  let X := (bddSub u).topologicalClosure
  have : CompleteSpace X := (bddSub u).isClosed_topologicalClosure.completeSpace_coe
  have : BaireSpace X := baireOf X
  let S (n : ℕ) : Set X :=
    {b | ∀ t : ℝ, 0 ≤ t → ∀ i, t ≤ n * (1 + ‖(b : Op g) (u i) - (t : ℂ) • z‖)}
  have hS (n : ℕ) : IsClosed (S n) := by
    simp only [S, Set.setOf_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun i => ?_
    refine isClosed_le continuous_const ?_
    have : Continuous fun b : X => (b : Op g) (u i) :=
      (ContinuousLinearMap.apply ℂ g.H (u i)).continuous.comp continuous_subtype_val
    fun_prop
  have hU : ⋃ n, S n = Set.univ := by
    refine Set.eq_univ_of_forall fun b => ?_
    obtain ⟨w, hw, C, hC⟩ := detect θ u hu z hz0 b (closureM u b.2)
    have hw' : 0 < ‖w z‖ := norm_pos_iff.mpr hw
    obtain ⟨n, hn⟩ := exists_nat_ge ((|C| + ‖w‖) / ‖w z‖)
    rw [div_le_iff₀ hw'] at hn
    refine Set.mem_iUnion.mpr ⟨n, fun t ht i => ?_⟩
    set s := ‖(b : Op g) (u i) - (t : ℂ) • z‖
    have h1 : t * ‖w z‖ ≤ C + ‖w‖ * s := by
      have h2 : ‖w ((t : ℂ) • z)‖ = t * ‖w z‖ := by
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
      have h3 : w ((t : ℂ) • z) = w ((b : Op g) (u i)) - w ((b : Op g) (u i) - (t : ℂ) • z) := by
        rw [← map_sub]; congr 1; abel
      rw [← h2, h3]
      exact (norm_sub_le _ _).trans (add_le_add (hC i) (w.le_opNorm _))
    have hs : 0 ≤ s := norm_nonneg _
    have h4 : t * ‖w z‖ ≤ n * (1 + s) * ‖w z‖ := by
      have h5 : C + ‖w‖ * s ≤ (|C| + ‖w‖) * (1 + s) := by
        nlinarith [le_abs_self C, abs_nonneg C, norm_nonneg w, mul_nonneg (abs_nonneg C) hs]
      nlinarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1 + s)]
    exact le_of_mul_le_mul_right h4 hw'
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hS hU
  have hD : Dense {b : X | (b : Op g) ∈ bddSub u} := by
    intro b
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono (s := (bddSub u : Set (Op g))) ?_ b.2
    exact fun c hc => ⟨⟨c, (bddSub u).le_topologicalClosure hc⟩, hc, rfl⟩
  obtain ⟨b, hbS, hbN⟩ := hD.inter_open_nonempty _ isOpen_interior hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior b hbS
  obtain ⟨C₀, hC₀⟩ := hbN.2
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * n * (1 + |C₀|))
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  let ε : ℝ := min (r / (2 * m)) (1 / (2 * (n + 1)))
  have hε : 0 < ε := by positivity
  obtain ⟨c, hc, hcb, hcn, z', hz', hzz⟩ := small θ u hA hB hy hb hz hε
  have hmem : (m : ℂ) • c ∈ bddSub u := (bddSub u).smul_mem _ ⟨hc, hcb⟩
  let e : X := ⟨(m : ℂ) • c, (bddSub u).le_topologicalClosure hmem⟩
  have he : ‖e‖ < r := by
    change ‖(m : ℂ) • c‖ < r
    rw [norm_smul, Complex.norm_natCast]
    calc (m : ℝ) * ‖c‖ ≤ m * (r / (2 * m)) := by gcongr; exact hcn.trans (min_le_left _ _)
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hin : b + e ∈ S n := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact he))
  have hest (i : ι) : (m : ℝ) ≤ n * (1 + |C₀| + m * ‖c (u i) - z‖) := by
    have h1 := hin m hm0.le i
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    have h2 : ((b + e : X) : Op g) (u i) - ((m : ℝ) : ℂ) • z =
        (b : Op g) (u i) + (m : ℂ) • (c (u i) - z) := by
      change (b : Op g) (u i) + (m : ℂ) • c (u i) - ((m : ℝ) : ℂ) • z = _
      rw [smul_sub, Complex.ofReal_natCast]; abel
    rw [h2, add_assoc]
    refine add_le_add_right ((norm_add_le _ _).trans (add_le_add ((hC₀ i).trans (le_abs_self _)) ?_)) 1
    rw [norm_smul, Complex.norm_natCast]
  have hlim : (m : ℝ) ≤ n * (1 + |C₀| + m * ‖z' - z‖) := by
    refine ge_of_tendsto' (f := fun i => (n : ℝ) * (1 + |C₀| + m * ‖c (u i) - z‖)) (x := l) ?_ hest
    exact (((hz'.sub_const z).norm.const_mul _).const_add _).const_mul _
  have h1 : ‖z' - z‖ ≤ 1 / (2 * (n + 1)) := hzz.trans (min_le_right _ _)
  have h2 : (n : ℝ) * (m * ‖z' - z‖) ≤ m / 2 := by
    calc (n : ℝ) * (m * ‖z' - z‖) ≤ n * (m * (1 / (2 * (n + 1)))) := by gcongr
      _ = m / 2 * (n / (n + 1)) := by field_simp
      _ ≤ m / 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
      _ = m / 2 := mul_one _
  nlinarith

open scoped Classical in
lemma adjSingle (U : g.H →ₗᵢ[ℂ] Col θ) (i : θ.idx) (v : g.H) :
    adjoint U.toContinuousLinearMap (lp.single 2 i v) = star (coord θ U i) v := by
  refine ext_inner_right ℂ fun t => ?_
  rw [adjoint_inner_left, star_eq_adjoint, adjoint_inner_left, lp.inner_single_left]
  rfl

open scoped Classical in
lemma joint {U : g.H →ₗᵢ[ℂ] Col θ} (hU : ∀ a i, U (g.Λ a) i = g.π a (θ.vec i))
    {y : Op g} (hy : inVNA g y) (hf : θ.val (star y * y) ≠ ⊤) :
    ∃ η : g.H, ∀ (ξ : g.H) (R : Op g), RightMultOp g ξ R → y ξ = R η := by
  let W := adjoint U.toContinuousLinearMap
  let col (b : Op g) (hb : inVNA g b) (hbf : θ.val (star b * b) ≠ ⊤) : Col θ := ⟨_, colMem θ hb hbf⟩
  refine ⟨W (col y hy hf), fun ξ R hR => ?_⟩
  let u (F : Finset θ.idx) : g.H := ξ - ∑ i ∈ F, R (star (coord θ U i) (θ.vec i))
  have hu (b : Op g) (hb : inVNA g b) (hbf : θ.val (star b * b) ≠ ⊤) (F : Finset θ.idx) :
      b (u F) = b ξ - R (W (∑ i ∈ F, lp.single 2 i (col b hb hbf i))) := by
    simp only [u, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjSingle]
    have h1 := hb R (rightComm hR)
    have h2 := hb _ (commStar (rightComm (coordR θ hU i)))
    calc b (R (star (coord θ U i) (θ.vec i)))
        = R (b (star (coord θ U i) (θ.vec i))) := (congrArg (fun T : Op g => T _) h1).symm
      _ = R (star (coord θ U i) (b (θ.vec i))) :=
          congrArg R (congrArg (fun T : Op g => T (θ.vec i)) h2).symm
  have hlim (b : Op g) (hb : inVNA g b) (hbf : θ.val (star b * b) ≠ ⊤) :
      Tendsto (fun F => b (u F)) atTop (𝓝 (b ξ - R (W (col b hb hbf)))) := by
    simp_rw [hu b hb hbf]
    refine tendsto_const_nhds.sub ((R.continuous.tendsto _).comp ((W.continuous.tendsto _).comp ?_))
    exact lp.hasSum_single (by norm_num) (col b hb hbf)
  have hbd (b : Op g) (hb : inVNA g b) (hbf : θ.val (star b * b) ≠ ⊤) : Bdd u b := by
    refine ⟨‖b ξ‖ + ‖R‖ * (‖W‖ * ‖col b hb hbf‖), fun F => ?_⟩
    rw [hu b hb hbf]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have h3 := lp.norm_sum_single h2 (col b hb hbf) F
    have h4 := lp.sum_rpow_le_norm_rpow h2 (col b hb hbf) F
    rw [← h3] at h4
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2).mp h4
  have hpi (a : Q.A) : Tendsto (fun F => g.π a (u F)) atTop (𝓝 0) := by
    have hbf : θ.val (star (g.π a) * g.π a) ≠ ⊤ := by rw [piVal]; simp
    have h := hlim _ (mPi g a) hbf
    have h1 : col (g.π a) (mPi g a) hbf = U (g.Λ a) := by
      ext i; exact (hU a i).symm
    have h2 : W (U (g.Λ a)) = g.Λ a := by
      refine ext_inner_right ℂ fun t => ?_
      rw [adjoint_inner_left]
      exact U.inner_map_map _ _
    rwa [h1, h2, hR a, sub_self] at h
  exact sub_eq_zero.mp (vanish θ u hbd hpi hy (hbd y hy hf) (hlim y hy hf))

end WeightProof
end

open OMA.S_mo_448650 WeightProof in
theorem OMA.solution : type_of% @OMA.S_mo_448650.main := by
  intro Q g m θ x hx hp
  obtain ⟨U, hU⟩ := frame θ
  have key (y : Op g) (hy : inVNA g y) (η : g.H)
      (h : ∀ (ξ : g.H) (R : Op g), RightMultOp g ξ R → y ξ = R η) :
      θ.val (star y * y) = ENNReal.ofReal (‖η‖ ^ 2) := by
    have h1 (i : θ.idx) : y (θ.vec i) = U η i := h _ _ (coordR θ hU i)
    rw [valSq θ hy]
    simp_rw [h1]
    rw [colNorm, U.norm_map]
  refine le_antisymm (le_sInf ?_) ?_
  · rintro r ⟨y, η, hy, rfl, h, rfl⟩
    exact (key y hy η h).le
  · by_cases ht : θ.val x = ⊤
    · rw [ht]; exact le_top
    obtain ⟨y, hy, rfl⟩ := sqRoot hx hp
    obtain ⟨η, hη⟩ := joint θ hU hy ht
    exact sInf_le ⟨y, η, hy, rfl, hη, key y hy η hη⟩

