import OMAReductions.R_low_dimensional_grunewald_ohalloran_conjecture_R1
import Mathlib

-- Credit: @kumagi
/-!
# An infinitesimal test for proper degenerations
Problem from arXiv:2612.25385, complementary branch of @bigdegenenergy's PR #377613.
Integrate the moving frame only near the source. Analytic continuation
of scalar polynomial tests then gives the desired Zariski specialization.
-/
namespace OMA.R_low_dimensional_grunewald_ohalloran_conjecture_R1_H2_R1
open OMA.S_low_dimensional_grunewald_ohalloran_conjecture
open Filter Set Matrix
open scoped Topology

/-- A local orbit tangent equation suffices on a real analytic arc. -/
def H1 : Prop :=
  ∀ (n : ℕ) (d : ℝ → Law n) (X : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))),
    AnalyticOnNhd ℝ d univ → ContDiffAt ℝ 1 X 0 →
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ u v,
      br (deriv d t) u v = X t (br (d t) u v) -
        br (d t) (X t u) v - br (d t) u (X t v)) →
    d 1 ∈ zariskiClosure (orbit (d 0))

/-- Find an arc and a local infinitesimal change of basis, with
a unit adjoint eigenvalue at its source. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 8 ∨ n = 9) → ∀ c : Law n, IsLieLaw c → IsCharNilpotent c →
    ¬ IsFiliform c → IsNilpotentLaw c →
    (¬ ∃ (x : Fin n → ℂ) (ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (D B : Module.End ℂ (Fin n → ℂ)),
      ℓ x = 1 ∧ (∀ u v, ℓ (br c u v) = 0) ∧
      (∀ F ∈ ({D, B} : Set (Module.End ℂ (Fin n → ℂ))),
        F x = 0 ∧ (∀ u, ℓ (F u) = 0) ∧
        (∀ u v, ℓ u = 0 → ℓ v = 0 →
          F (br c u v) = br c (F u) v + br c u (F v))) ∧
      ¬ IsNilpotent D ∧ B ^ 3 = 0 ∧
      (∀ u, D (B u) - B (D u) = br c x u ∧
        B (br c x u) = br c x (B u))) →
    ∃ (d : ℝ → Law n) (X : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))),
      d 1 = c ∧ IsLieLaw (d 0) ∧ (∃ u v, v ≠ 0 ∧ br (d 0) u v = v) ∧
      AnalyticOnNhd ℝ d univ ∧ ContDiffAt ℝ 1 X 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u v,
        br (deriv d t) u v = X t (br (d t) u v) -
          br (d t) (X t u) v - br (d t) u (X t v)

theorem constant_on_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (he : 0 < ε) (f : ℝ → E)
    (hf : ∀ t ∈ Ioo (-ε) ε, HasDerivAt f 0 t) (s : ℝ) (hs : s ∈ Ioo (-ε) ε) :
    f s = f 0 := by
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := f 0))
    (fun t ht => (hf t ht).deriv.trans (deriv_const t (f 0)).symm)
    (show (0:ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, he⟩) rfl hs

theorem frames {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X : ℝ → A) (hx : ContDiffAt ℝ 1 X 0) :
    ∃ P Q : ℝ → A, P 0 = 1 ∧ Q 0 = 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt P (X t * P t) t ∧
        HasDerivAt Q (-(Q t * X t)) t ∧ Q t * P t = 1 := by
  let F : ℝ × A × A → ℝ × A × A := fun z =>
    (1, X z.1 * z.2.1, -(z.2.2 * X z.1))
  have hF : ContDiffAt ℝ 1 F (0,1,1) := by
    have h : ContDiffAt ℝ 1 (fun z : ℝ × A × A => X z.1) (0,1,1) :=
      (show ContDiffAt ℝ 1 X ((0,1,1) : ℝ × A × A).1 from hx).comp (0,1,1) contDiffAt_fst
    exact contDiffAt_const.prodMk
      ((h.mul contDiffAt_snd.fst).prodMk (contDiffAt_snd.snd.mul h).neg)
  obtain ⟨a, ha, ε, he, hd⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  rw [zero_sub, zero_add] at hd
  have time (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : (a t).1 = t := by
    have hz := constant_on_interval he (fun s => (a s).1 - s) (by
      intro s hs
      have h : HasDerivAt (fun w => (a w).1) 1 s := by
        have h' := hasFDerivAt_fst.comp_hasDerivAt s (hd s hs)
        exact h'
      have hh := h.sub (hasDerivAt_id' s)
      rw [sub_self] at hh
      exact hh) t ht
    simpa [ha, sub_eq_zero] using hz
  let P := fun t => (a t).2.1
  let Q := fun t => (a t).2.2
  have eq (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      HasDerivAt P (X t * P t) t ∧ HasDerivAt Q (-(Q t * X t)) t := by
    have h : HasDerivAt (fun s => (a s).2) (X t * P t, -(Q t * X t)) t := by
      have h' := hasFDerivAt_snd.comp_hasDerivAt t (hd t ht)
      unfold F at h'
      rw [time t ht] at h'
      exact h'
    have hp := hasFDerivAt_fst.comp_hasDerivAt t h
    have hq := hasFDerivAt_snd.comp_hasDerivAt t h
    exact ⟨hp,hq⟩
  have p : P 0 = 1 := by simp [P, ha]
  have q : Q 0 = 1 := by simp [Q, ha]
  refine ⟨P, Q, p, q, ε, he, fun t ht => ⟨(eq t ht).1, (eq t ht).2, ?_⟩⟩
  have prod := constant_on_interval he (Q * P) (by
    intro s hs
    simpa only [neg_mul, mul_assoc, neg_add_cancel] using
      (eq s hs).2.mul (eq s hs).1) t ht
  simpa [p,q] using prod

theorem apply_deriv {n : ℕ}
    {P : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))}
    {R : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {u : ℝ → Fin n → ℂ} {v : Fin n → ℂ} {t : ℝ}
    (h : HasDerivAt P R t) (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => P s (u s)) (R (u t) + P t v) t := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ (Fin n → ℂ) (Fin n → ℂ) ℝ ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt t h).clm_apply hu

theorem bracket_deriv {n : ℕ} (d : ℝ → Law n) (u v : ℝ → Fin n → ℂ)
    (t : ℝ) (a b : Fin n → ℂ) (hd : DifferentiableAt ℝ d t)
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => br (d s) (u s) (v s))
      (br (deriv d t) (u t) (v t) + br (d t) a (v t) + br (d t) (u t) b) t := by
  apply hasDerivAt_pi.mpr
  intro k
  simp only [br, Pi.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have dc := hasDerivAt_pi.mp (hasDerivAt_pi.mp
    (hasDerivAt_pi.mp hd.hasDerivAt i) j) k
  have h := ((hasDerivAt_pi.mp hu i).mul (hasDerivAt_pi.mp hv j)).mul dc
  apply h.congr_deriv
  simp only [Pi.mul_apply]
  ring

theorem in_orbit {n : ℕ} (c d : Law n)
    (P Q : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (inv : Q * P = 1) (eq : ∀ u v, Q (br c (P u) (P v)) = br d u v) :
    c ∈ orbit d := by
  let M := LinearMap.toMatrix' P.toLinearMap
  let N := LinearMap.toMatrix' Q.toLinearMap
  have hp (u : Fin n → ℂ) : M *ᵥ u = P u := LinearMap.toMatrix'_mulVec _ _
  have hq (u : Fin n → ℂ) : N *ᵥ u = Q u := LinearMap.toMatrix'_mulVec _ _
  have nm : N * M = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    rw [← mulVec_mulVec, hp, hq, one_mulVec]
    exact DFunLike.congr_fun inv u
  have mn : M * N = 1 := mul_eq_one_comm.mp nm
  have pq (u : Fin n → ℂ) : P (Q u) = u := by
    rw [← hq, ← hp, mulVec_mulVec, mn, one_mulVec]
  let g : Matrix.GeneralLinearGroup (Fin n) ℂ := ⟨M,N,mn,nm⟩
  refine ⟨g, ?_⟩
  funext i j
  change M *ᵥ br d (N *ᵥ (Pi.single i 1)) (N *ᵥ (Pi.single j 1)) = c i j
  rw [hp, hq, hq, ← eq, pq, pq, pq]
  funext k
  simp [br, Pi.single_apply]

theorem local_orbit {n : ℕ} (d : ℝ → Law n)
    (X : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (hd : AnalyticOnNhd ℝ d univ) (hx : ContDiffAt ℝ 1 X 0)
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u v,
      br (deriv d t) u v = X t (br (d t) u v) -
        br (d t) (X t u) v - br (d t) u (X t v)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), d t ∈ orbit (d 0) := by
  obtain ⟨P,Q,hp,hq,ε,he,ode⟩ := frames X hx
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp ht
  let r := min ε δ
  have hr : 0 < r := lt_min he hδ
  have sub (s : ℝ) (hs : s ∈ Ioo (-r) r) : s ∈ Ioo (-ε) ε := by
    have := min_le_left ε δ
    exact ⟨by linarith [hs.1, show r ≤ ε from this], hs.2.trans_le this⟩
  filter_upwards [Ioo_mem_nhds (show -r < 0 by linarith) hr] with t ht'
  refine in_orbit _ _ (P t) (Q t) (ode t (sub t ht')).2.2 ?_
  intro u v
  have z := constant_on_interval hr
    (fun s => Q s (br (d s) (P s u) (P s v))) (by
      intro s hs
      obtain ⟨p,q,_⟩ := ode s (sub s hs)
      have tan := hball (y := s) (by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have hle : r ≤ δ := min_le_right _ _
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have du (w : Fin n → ℂ) : HasDerivAt (fun a => P a w) (X s (P s w)) s := by
        simpa only [map_zero, add_zero, mul_apply_eq_comp] using
          apply_deriv p (hasDerivAt_const s w)
      have h := apply_deriv q (bracket_deriv d _ _ s _ _
        (hd s (mem_univ _)).differentiableAt (du u) (du v))
      apply h.congr_deriv
      rw [tan]
      change -(Q s (X s _)) + Q s _ = 0
      simp only [map_add, map_sub]
      abel) t ht'
  simpa [hp,hq] using z

theorem analytic_test {n : ℕ} (d : ℝ → Law n) (hd : AnalyticOnNhd ℝ d univ)
    (p : MvPolynomial (Fin n × Fin n × Fin n) ℂ) :
    AnalyticOnNhd ℝ (fun s => MvPolynomial.eval (fun i => d s i.1 i.2.1 i.2.2) p) univ := by
  intro t ht
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply hp.mul
    have a := (analyticAt_pi_iff (f := fun i s => d s i)).mp (hd t ht) i.1
    have b := (analyticAt_pi_iff (f := fun j s => d s i.1 j)).mp a i.2.1
    exact (analyticAt_pi_iff (f := fun k s => d s i.1 i.2.1 k)).mp b i.2.2

theorem H1_holds : H1 := by
  intro n d X hd hx ht p hp
  have eq : (fun s => MvPolynomial.eval (fun i => d s i.1 i.2.1 i.2.2) p) =ᶠ[𝓝 (0:ℝ)]
      (fun _ => (0:ℂ)) := (local_orbit d X hd hx ht).mono fun _ h => hp _ h
  exact congrFun ((analytic_test d hd p).eq_of_eventuallyEq analyticOnNhd_const eq) 1

theorem rotate_sum {n : ℕ} (F : Fin n → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ k, ∑ i, ∑ j, F i j k := by
  rw [Finset.sum_comm (f := fun k i => ∑ j, F i j k)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem rotate_two {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  rw [rotate_sum (fun i j k => ∑ l, F i j k l)]
  exact Finset.sum_congr rfl fun k _ => rotate_sum (fun i j l => F i j k l)

theorem acted_bracket {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (d : Law n)
    (u v : Fin n → ℂ) :
    br (act g d) u v = (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ
      br d ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ u)
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) := by
  let M := (g : Matrix (Fin n) (Fin n) ℂ)
  let N := (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
  have inner (k : Fin n) :
      br d (N *ᵥ u) (N *ᵥ v) k =
        ∑ i, ∑ j, u i * v j * br d (N *ᵥ (Pi.single i 1)) (N *ᵥ (Pi.single j 1)) k := by
    simp only [br, mulVec_single_one, Matrix.col_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [rotate_two (fun i j b a => N i a * u a * (N j b * v b) * d i j k)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  funext k
  change (∑ i, ∑ j, u i * v j * (M *ᵥ br d (N *ᵥ Pi.single i 1) (N *ᵥ Pi.single j 1)) k) =
    (M *ᵥ br d (N *ᵥ u) (N *ᵥ v)) k
  have out (z : Fin n → ℂ) : (M *ᵥ z) k = ∑ l, M k l * z l := rfl
  simp only [out, inner, Finset.mul_sum]
  rw [rotate_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun k _ => by ring

theorem strict {n : ℕ} (c d : Law n) (hc : IsNilpotentLaw c)
    (eig : ∃ u v, v ≠ 0 ∧ br d u v = v) : c ∉ orbit d := by
  rintro ⟨g, rfl⟩
  obtain ⟨u,v,hv,h⟩ := eig
  let M := (g : Matrix (Fin n) (Fin n) ℂ)
  let N := (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)
  have cancel (x : Fin n → ℂ) : N *ᵥ (M *ᵥ x) = x := by
    rw [mulVec_mulVec, show N * M = 1 from g.inv_val, one_mulVec]
  have eig' : br (act g d) (M *ᵥ u) (M *ᵥ v) = M *ᵥ v := by
    rw [acted_bracket, cancel, cancel, h]
  have mem (k : ℕ) : M *ᵥ v ∈ lcs (act g d) k := by
    induction k with
    | zero => rw [lcs]; exact Submodule.mem_top
    | succ k ih =>
      rw [lcs]
      exact Submodule.subset_span ⟨M *ᵥ u, M *ᵥ v, ih, eig'.symm⟩
  obtain ⟨k,hk⟩ := hc
  have z := mem k
  rw [hk, Submodule.mem_bot] at z
  apply hv
  rw [← cancel v, z, mulVec_zero]


theorem bracket_scale {n : ℕ} (d : Law n) (a : ℝ) (u v : Fin n → ℂ) :
    br d (a • u) v = a • br d u v ∧ br d u (a • v) = a • br d u v := by
  constructor <;> funext k <;>
    simp only [br, Pi.smul_apply, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]

/-- A purely algebraic sufficient test for the arc in the remaining step.
Choose the source d. On the pencil d + t(c-d), clear denominators
in the orbit tangent equation. For fixed degree the resulting
coefficient equations in q and Y are linear, with q(0) normalizable to 1.
No tests at possible poles away from zero are needed for integration. -/
theorem pencil_arc {n : ℕ} (c d : Law n) (hl : IsLieLaw d)
    (he : ∃ u v, v ≠ 0 ∧ br d u v = v)
    (N : ℕ) (q : ℕ → ℝ)
    (Y : ℕ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (hne : (∑ i ∈ Finset.range N, (0:ℝ)^i * q i) ≠ 0)
    (h : ∀ (t : ℝ) (u v : Fin n → ℂ),
      let a := d + t • (c-d)
      let B := ∑ i ∈ Finset.range N, t^i • Y i
      (∑ i ∈ Finset.range N, t^i * q i) • br (c-d) u v =
        B (br a u v) - br a (B u) v - br a u (B v)) :
    ∃ (a : ℝ → Law n) (X : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))),
      a 1 = c ∧ IsLieLaw (a 0) ∧ (∃ u v, v ≠ 0 ∧ br (a 0) u v = v) ∧
      AnalyticOnNhd ℝ a univ ∧ ContDiffAt ℝ 1 X 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u v,
        br (deriv a t) u v = X t (br (a t) u v) -
          br (a t) (X t u) v - br (a t) u (X t v) := by
  let a := fun t : ℝ => d + t • (c-d)
  let D := fun t : ℝ => ∑ i ∈ Finset.range N, t^i * q i
  let B := fun t : ℝ => ∑ i ∈ Finset.range N, t^i • Y i
  have hd : ContDiffAt ℝ 1 D 0 := by unfold D; fun_prop
  have hb : ContDiffAt ℝ 1 B 0 := by unfold B; fun_prop
  have ha : AnalyticOnNhd ℝ a univ := by
    intro t _
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have da (t : ℝ) : deriv a t = c-d := by
    have e := ((hasDerivAt_id' t).smul_const (c-d)).const_add d
    simpa only [one_smul] using e.deriv
  refine ⟨a, (fun t => (D t)⁻¹ • B t), by simp [a], by simpa [a] using hl,
    by simpa [a] using he, ha, (hd.inv hne).smul hb, ?_⟩
  filter_upwards [hd.continuousAt.eventually_ne hne] with t ht
  intro u v
  rw [da]
  change br (c-d) u v = (D t)⁻¹ • B t (br (a t) u v) -
    br (a t) ((D t)⁻¹ • B t u) v - br (a t) u ((D t)⁻¹ • B t v)
  rw [(bracket_scale _ _ _ _).1, (bracket_scale _ _ _ _).2, ← smul_sub, ← smul_sub]
  have eq : D t • br (c-d) u v =
      B t (br (a t) u v) - br (a t) (B t u) v - br (a t) u (B t v) := h t u v
  rw [← eq, inv_smul_smul₀ ht]


theorem main : H1 → H2 → OMA.R_low_dimensional_grunewald_ohalloran_conjecture_R1.H2 := by
  intro h₁ h₂ n hn c hlie hchar hnf hnil hex
  obtain ⟨d,X,hd1,hl,eig,ha,hx,ht⟩ := h₂ n hn c hlie hchar hnf hnil hex
  refine ⟨d 0, hl, ?_, strict c _ hnil eig⟩
  rw [← hd1]
  exact h₁ n d X ha hx ht

end OMA.R_low_dimensional_grunewald_ohalloran_conjecture_R1_H2_R1
