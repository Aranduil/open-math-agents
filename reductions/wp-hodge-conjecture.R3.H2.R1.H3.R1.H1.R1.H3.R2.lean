import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @Zihanbubu
/-!
# A single degree, varying finite samples and arbitrary complex projections

Parent #399891 by @William7743. The route through integer grids and
determinants in #402145 is different. Here there is no projection in
the geometric input and no passage to limiting determinants. The
finite samples and the space of restrictions may vary at every scale.
The comparison space is motivated by the Hilbert function of projective
space (https://stacks.math.columbia.edu/tag/08A9).

The key is to fix a basis before choosing ANY samples, obtain exact
dependence on each sample by homogeneous substitution, and pay for
the distance to the sample by one rescaling of that basis. The geometric
existence of sufficiently low-rank samples in H2 remains open.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2
open OMA.S_wp_hodge_conjecture Module MvPolynomial
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ n k b : ℕ, 0 < b →
  0 < finrank ℂ (homogeneousSubmodule (Fin (k+2)) ℂ b) →
  ∀ L : Fin (k+2) → Fin (n+1) → ℂ,
  ∃ (m : ℕ) (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ),
    (∀ j, (P j).IsHomogeneous b) ∧
    (∀ v : Fin (m+1) → ℂ, ‖v‖ = 1 → ∃ u, u ≠ 0 ∧ ∑ i, v i * MvPolynomial.eval u (P i) ≠ 0) ∧
    ∀ (K : Finset (Fin (n+1) → ℂ)), (∀ w ∈ K, ‖w‖ = 1) →
    ∀ S : Submodule ℂ (K → ℂ),
      finrank ℂ S < finrank ℂ (homogeneousSubmodule (Fin (k+2)) ℂ b) →
      (∀ Q : MvPolynomial (Fin (n+1)) ℂ, Q.IsHomogeneous b →
        (fun w : K => MvPolynomial.eval w.val Q) ∈ S) →
    ∃ v : Fin (m+1) → ℂ, ‖v‖ = 1 ∧
      ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 → ∀ w ∈ K,
       ‖∑ i, v i * MvPolynomial.eval (fun j => ∑ l, L j l * z l) (P i)‖ ≤ dist z w

def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let V := HSpace n
  let W := Submodule.span ℚ {c : Chain (2*k) V |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
    ⨅ ω : {ω // OffDiagonalTest X d k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
  ∀ c : Fin (d+1) → Chain (2*k) V, (∀ i, c i ∈ W) →
  ∃ (b : ℕ) (q : Fin (d+1) → ℚ), 0 < b ∧ q ≠ 0 ∧
    ∀ ε : ℝ, 0 < ε → ∃ a : Chain (2*k) V,
    (ChainIn X a ∧ IsCycle a ∧
     ∃ y, ChainIn X y ∧ boundary (2*k) y = (∑ i, q i • c i) - a) ∧
    ∃ K : Finset (Fin (n+1) → ℂ), (∀ w ∈ K, ‖w‖ = 1) ∧
      (∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 → (∃ s, a s ≠ 0 ∧ ∃ t, projPt z = s t) →
        ∃ w ∈ K, dist z w ≤ ε) ∧
      ∃ S : Submodule ℂ (K → ℂ),
      finrank ℂ S < finrank ℂ (homogeneousSubmodule (Fin (k+2)) ℂ b) ∧
      ∀ Q : MvPolynomial (Fin (n+1)) ℂ, Q.IsHomogeneous b →
        (fun w : K => MvPolynomial.eval w.val Q) ∈ S

lemma smooth_eval {n m : ℕ} (L : Fin (m+2) → Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (m+2)) ℂ) :
    ContDiff ℝ 1 (fun z : Fin (n+1) → ℂ =>
      MvPolynomial.eval (fun j => ∑ l, L j l * z l) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (by fun_prop)

lemma dependent {m : ℕ} {S : Type} [AddCommGroup S] [Module ℂ S] [Module.Finite ℂ S]
    (a : Fin (m+1) → S) (hs : finrank ℂ S < m+1) :
    ∃ v : Fin (m+1) → ℂ, ‖v‖ = 1 ∧ ∑ i, v i • a i = 0 := by
  have hn : ¬ LinearIndependent ℂ a := by
    intro h
    exact hs.not_ge (by simpa using h.fintype_card_le_finrank)
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  have nz : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hi (congrFun h i))
  refine ⟨(‖g‖ : ℂ)⁻¹ • g, by simp [norm_smul,nz], ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hg, smul_zero]

set_option maxHeartbeats 1100000 in
theorem samples : H1 := by
  intro n k b hb pos L
  let H := homogeneousSubmodule (Fin (k+2)) ℂ b
  let : Module.Finite ℂ H :=
    (Submodule.fg_iff_finiteDimensional H).mp (homogeneousSubmodule_fg _ _ _)
  obtain ⟨m, em⟩ := Nat.exists_eq_succ_of_ne_zero (show finrank ℂ H ≠ 0 from pos.ne')
  let B := (Module.finBasis ℂ H).reindex (finCongr em)
  let p := fun j => (B j).val
  have hp : ∀ j, (p j).IsHomogeneous b := fun j => (B j).property
  let V := Fin (m+1) → ℂ
  let E := Fin (n+1) → ℂ
  let F : V × E → ℂ := fun a =>
    ∑ j, a.1 j * MvPolynomial.eval (fun h => ∑ l, L h l * a.2 l) (p j)
  have cf : ContDiff ℝ 1 F := by
    refine ContDiff.sum fun j _ => ?_
    exact ContDiff.mul (by fun_prop) ((smooth_eval L (p j)).comp contDiff_snd)
  obtain ⟨C,hC⟩ := cf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : V × E) (1:ℝ)) (isCompact_closedBall _ _)
  let α := (((C:ℝ)+1 : ℝ)⁻¹ : ℝ)
  have ha : 0 < α := by unfold α; positivity
  let P := fun i => (α:ℂ) • p i
  have hp' : ∀ j, (P j).IsHomogeneous b :=
    fun j => (H.smul_mem (α:ℂ) (B j).property)
  have scale (v : V) (x : Fin (k+2) → ℂ) :
      ∑ i, v i * MvPolynomial.eval x (P i) =
      (α:ℂ) * ∑ i, v i * MvPolynomial.eval x (p i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show P i = (α:ℂ) • p i from rfl, smul_eval, mul_left_comm]
  refine ⟨m,P,hp',?_,?_⟩
  · intro v hv
    by_contra! h
    have hz : ∑ j, v j • B j = 0 := by
      apply Subtype.ext
      let f := ∑ j, v j • B j
      have hh : f.val.IsHomogeneous b := f.property
      change f.val = 0
      apply hh.eq_zero_of_forall_eval_eq_zero
      intro x
      by_cases hx : x = 0
      · subst x
        rw [eval_zero, constantCoeff_eq]
        exact hh.coeff_eq_zero (by simpa using hb.ne)
      have e := h x hx
      rw [scale] at e
      have hα : (α:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      simpa [f,p] using (mul_eq_zero.mp e).resolve_left hα
    have : v = 0 := funext (Fintype.linearIndependent_iff.mp B.linearIndependent v hz)
    simp [this] at hv
  intro K hK S hlt hQ
  let g := fun h => ∑ l, MvPolynomial.C (L h l) * X l
  have hg : ∀ h, (g h).IsHomogeneous 1 := by
    intro h
    exact MvPolynomial.IsHomogeneous.sum _ _ 1 (fun l _ => isHomogeneous_C_mul_X _ _)
  let Q := fun j => bind₁ g (p j)
  have he (j) : (Q j).IsHomogeneous b := by
    simpa only [Q, aeval_eq_bind₁, one_mul] using (hp j).aeval g hg
  let R := fun j => (⟨fun x : K => MvPolynomial.eval x.val (Q j), hQ _ (he j)⟩ : S)
  change finrank ℂ S < finrank ℂ H at hlt
  rw [em] at hlt
  obtain ⟨v,hv,eq⟩ := dependent R hlt
  refine ⟨v,hv,?_⟩
  intro z hz w hw
  have vanish : F (v,w) = 0 := by
    have ev (j) : MvPolynomial.eval w (Q j) =
        MvPolynomial.eval (fun h => ∑ l, L h l * w l) (p j) := by
      simpa [Q,aeval_eq_eval,g] using aeval_bind₁ w g (p j)
    have aux := congrArg (fun y : S => y.val ⟨w,hw⟩) eq
    simpa [R,F,ev,Finset.sum_apply] using aux
  have inside (x : E) (hx : ‖x‖ = 1) : (v,x) ∈ Metric.closedBall (0:V × E) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, hx,hv]
  have le := hC.dist_le_mul (v,z) (inside z hz) (v,w) (inside w (hK w hw))
  rw [vanish,dist_zero_right, Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at le
  rw [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  change ((C:ℝ)+1)⁻¹ * ‖F (v,z)‖ ≤ dist z w
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [dist_nonneg (x:=z) (y:=w)]

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1.H3 := by
  intro sample geom n d X hX k hk V W c hc
  obtain ⟨b,q,hb,hq,step⟩ := geom n d X hX k hk c hc
  choose a ha more using fun r : ℕ => step (1/((r:ℝ)+1)) (by positivity)
  refine ⟨q,hq,a,ha,?_⟩
  intro L
  obtain ⟨_,_,_,S0,h0,_⟩ := more 0
  obtain ⟨m,P,hp,sep,test⟩ := sample n k b hb (Nat.zero_le _ |>.trans_lt h0) L
  refine ⟨b,m,P,hp,sep,?_⟩
  intro r
  obtain ⟨K,hK,near,S,hr,hs⟩ := more r
  obtain ⟨v,hv,good⟩ := test K hK S hr hs
  refine ⟨v,hv,?_⟩
  rintro z ⟨hz,h⟩
  obtain ⟨w,hw,e⟩ := near z hz h
  exact (good z hz w hw).trans e

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2
