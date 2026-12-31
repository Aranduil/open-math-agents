import OMAReductions.R_mo_245082_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-245082.lean (author @evnsnclr)
-- Adapted from that merged proof of the full statement; H2 only asks for the positive diagonal.

/- Let V be the space of triples d in ℓ²(G)³ with d i = d 0 * r i, where r = (δ₁, x, w).
   It is closed, invariant under left translations, and the first coordinate is injective on it.
   A polar decomposition of that coordinate gives an intertwining isometry J from V into ℓ²(G),
   and u is J applied to the square root of B at r, where B = E₁*E₁ + E₂*E₂ for the other two
   coordinates. -/

section

open scoped lp InnerProductSpace ComplexOrder
open ContinuousLinearMap

variable {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem sqrt_inner (T : K →L[ℂ] K) (hT : 0 ≤ T) (x y : K) :
    ⟪CFC.sqrt T x, CFC.sqrt T y⟫_ℂ = ⟪x, T y⟫_ℂ :=
  ((IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).isSymmetric _ _).trans
    (congrArg _ (DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self T hT) y))

private theorem sqrt_comm (T : K →L[ℂ] K) (V : K ≃ₗᵢ[ℂ] K) (h : ∀ x, T (V x) = V (T x)) (x : K) :
    CFC.sqrt T (V x) = V (CFC.sqrt T x) :=
  DFunLike.congr_fun ((show Commute T V.toContinuousLinearEquiv.toContinuousLinearMap from
    ContinuousLinearMap.ext h).cfcₙ_nnreal _).eq x

private theorem diagonal {ι : Type} (E : Fin 3 → K →L[ℂ] H) (U : ι → K ≃ₗᵢ[ℂ] K)
    (S : ι → H ≃ₗᵢ[ℂ] H) (hE : ∀ i s a, E i (U s a) = S s (E i a)) (hE0 : (E 0).ker = ⊥) (a : K) :
    ∃ u : H, ∀ s, ⟪u, S s u⟫_ℂ = ⟪E 1 a, S s (E 1 a)⟫_ℂ + ⟪E 2 a, S s (E 2 a)⟫_ℂ := by
  have hadj i s h : adjoint (E i) (S s h) = U s (adjoint (E i) h) := by
    refine ext_inner_left ℂ fun b => ?_
    obtain ⟨c, rfl⟩ := (U s).surjective b
    simp [adjoint_inner_right, hE]
  have hd : DenseRange (adjoint (E 0)) :=
    (Submodule.dense_iff_topologicalClosure_eq_top (s := (adjoint (E 0)).range)).2
      (by rw [← orthogonal_ker, hE0, Submodule.bot_orthogonal_eq_top])
  let A := (E 0).comp (adjoint (E 0))
  have hA : 0 ≤ A := (nonneg_iff_isPositive _).2 (E 0).isPositive_self_comp_adjoint
  let P := CFC.sqrt A
  have hPP h k : ⟪P h, P k⟫_ℂ = ⟪adjoint (E 0) h, adjoint (E 0) k⟫_ℂ :=
    (sqrt_inner A hA h k).trans (adjoint_inner_left (E 0) (adjoint (E 0) k) h).symm
  let J := (P : H →ₗ[ℂ] H).extendOfNorm (adjoint (E 0)).toLinearMap
  have hJ h : J (adjoint (E 0) h) = P h := LinearMap.extendOfNorm_eq hd
    ⟨1, fun k => by
      change ‖P k‖ ≤ 1 * ‖adjoint (E 0) k‖
      rw [one_mul, norm_eq_sqrt_re_inner (𝕜 := ℂ), hPP, ← norm_eq_sqrt_re_inner]⟩ h
  have key s z : ⟪J z, S s (J z)⟫_ℂ = ⟪z, U s z⟫_ℂ := by
    refine hd.induction_on z (isClosed_eq (J.continuous.inner ((S s).continuous.comp J.continuous))
      (continuous_id.inner (U s).continuous)) fun h => ?_
    rw [hJ, ← sqrt_comm A (S s) (fun k => by simp [A, hadj, hE]), hPP, hadj]
  have hB i : 0 ≤ (adjoint (E i)).comp (E i) :=
    (nonneg_iff_isPositive _).2 (E i).isPositive_adjoint_comp_self
  let B := (adjoint (E 1)).comp (E 1) + (adjoint (E 2)).comp (E 2)
  refine ⟨J (CFC.sqrt B a), fun s => ?_⟩
  rw [key, ← sqrt_comm B (U s) (fun b => by simp [B, hE, hadj]),
    sqrt_inner B (add_nonneg (hB 1) (hB 2))]
  simp [B, adjoint_inner_right, hE]

private noncomputable def reidx {G : Type} (e : G ≃ G) : ℓ²(G, ℂ) ≃ₗᵢ[ℂ] ℓ²(G, ℂ) :=
  (HilbertBasis.mk ((default : HilbertBasis G ℂ ℓ²(G, ℂ)).orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp]; exact (HilbertBasis.dense_span _).ge)).repr

private theorem reidx_apply {G : Type} (e : G ≃ G) (x : ℓ²(G, ℂ)) (t : G) :
    reidx e x t = x (e t) := by
  classical
  rw [reidx, HilbertBasis.repr_apply_apply, HilbertBasis.coe_mk]
  change ⟪lp.single 2 (e t) (1 : ℂ), x⟫_ℂ = x (e t)
  simp [lp.inner_single_left]

theorem OMA.solution : OMA.R_mo_245082_R1.H2 := by
  intro G _ x w _ _
  classical
  let δ (t : G) : ℓ²(G, ℂ) := lp.single 2 t 1
  let r : Fin 3 → ℓ²(G, ℂ) := ![δ 1, x, w]
  let S (s : G) := reidx (Equiv.mulLeft s⁻¹)
  let row (y : ℓ²(G, ℂ)) (t : G) := star (reidx ((Equiv.inv G).trans (Equiv.mulRight t)) y)
  let π (i : Fin 3) : PiLp 2 (fun _ : Fin 3 => ℓ²(G, ℂ)) →L[ℂ] ℓ²(G, ℂ) := PiLp.proj 2 _ i
  let V : Submodule ℂ (PiLp 2 fun _ : Fin 3 => ℓ²(G, ℂ)) :=
    ⨅ i, ⨅ t, ((innerSL ℂ (δ t)).comp (π i) - (innerSL ℂ (row (r i) t)).comp (π 0)).ker
  have hV d : d ∈ V ↔ ∀ i t, d i t = ⟪row (r i) t, d 0⟫_ℂ := by
    simp [V, π, δ, lp.inner_single_left, sub_eq_zero]
  have : CompleteSpace V := by
    apply IsClosed.completeSpace_coe (hs := ?_)
    simp only [V, Submodule.coe_iInf]
    exact isClosed_iInter fun i => isClosed_iInter fun t => ContinuousLinearMap.isClosed_ker _
  let g (s : G) := LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 3 => S s
  have hg s d (hd : d ∈ V) : g s d ∈ V := by
    refine (hV _).2 fun i t => ?_
    rw [show row (r i) t = S s (row (r i) (s⁻¹ * t)) from
      lp.ext (funext fun u => by simp [row, S, reidx_apply, mul_assoc])]
    change S s (d i) t = ⟪S s _, S s (d 0)⟫_ℂ
    rw [(S s).inner_map_map, ← (hV d).1 hd]
    exact reidx_apply _ _ _
  let U (s : G) : V ≃ₗᵢ[ℂ] V := LinearIsometryEquiv.ofSurjective
    ⟨(g s).toLinearEquiv.toLinearMap.restrict (hg s), fun a => (g s).norm_map a⟩ fun a =>
      ⟨⟨g s⁻¹ a, hg _ _ a.2⟩, Subtype.ext <| PiLp.ext fun i => lp.ext <| funext fun t => by
        change S s (S s⁻¹ (a.1 i)) t = a.1 i t
        simp [S, reidx_apply]⟩
  let a : V := ⟨WithLp.toLp 2 r, (hV _).2 fun i t => by
    simp [r, δ, row, lp.inner_single_right, reidx_apply]⟩
  obtain ⟨u, hu⟩ := diagonal (fun i => (π i).comp V.subtypeL) U S (fun _ _ _ => rfl)
    (LinearMap.ker_eq_bot'.2 fun a ha => Subtype.ext <| PiLp.ext fun i => lp.ext <| funext fun t => by
      rw [(hV a.1).1 a.2, show a.1 0 = 0 from ha, inner_zero_right]
      rfl) a
  refine ⟨u, fun s => ?_⟩
  have hc y z : OMA.S_mo_245082.coefficient y z s = ⟪z, S s y⟫_ℂ := by
    simp [OMA.S_mo_245082.coefficient, lp.inner_eq_tsum, S, reidx_apply, mul_comm]
  simp only [hc]
  exact hu s

end
