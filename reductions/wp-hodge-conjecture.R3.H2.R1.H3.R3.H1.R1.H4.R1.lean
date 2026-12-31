import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1
import Mathlib

/-!
# Secant jets from local frames and detection by polynomial twists
Credit: @Zihanbubu. After @William7743, PR #401249, and the Hodge
problem of @Hennyrick.

A projector need not have a complex derivative. After multiplication
by the projector at the base point, its increments have a complex
linear approximation along the lifted variety.
This is proved below, with a quadratic remainder global in the second
lift. No choice of a single projective coordinate chart is needed.

The remaining input is a period generation statement motivated by
the twist argument in the parent. No algebraicity result is assumed
as a library theorem.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1
open OMA.S_wp_hodge_conjecture Filter
open scoped Topology

section Jets
private abbrev Mat (r : ℕ) := (Fin (r+1) → ℂ) →L[ℂ] (Fin (r+1) → ℂ)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {r : ℕ}

private lemma quad {g : W → Mat r} {w : W} (hg : ContDiffAt ℝ 2 g w) :
    ∃ K : ℝ, ∀ᶠ z in 𝓝 w, ‖g z - g w - fderiv ℝ g w (z-w)‖ ≤ K * ‖z-w‖^2 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) w := hg.fderiv_right (by norm_num)
  obtain ⟨K,t,ht,hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht (show {p | ContDiffAt ℝ 2 g p} ∈ 𝓝 w from hg.eventually (by simp)))
  refine ⟨K, ?_⟩
  filter_upwards [Metric.ball_mem_nhds w hr] with z hz
  have hz' : ‖z-w‖ < r := by simpa [Metric.mem_ball,dist_eq_norm] using hz
  have inc := (Metric.closedBall_subset_ball hz').trans hsub
  have endp : z ∈ Metric.closedBall w ‖z-w‖ := by simp [Metric.mem_closedBall,dist_eq_norm]
  rw [pow_two, ← mul_assoc]
  refine (convex_closedBall w ‖z-w‖).norm_image_sub_le_of_norm_fderiv_le'
    ?_ ?_ (Metric.mem_closedBall_self (norm_nonneg _)) endp
  · intro p hp
    have a : ContDiffAt ℝ 2 g p := (inc hp).2
    exact a.differentiableAt (by norm_num)
  · intro p hp
    apply hK.norm_sub_le_of_le (inc hp).1 (mem_of_mem_nhds ht)
    simpa [Metric.mem_closedBall,dist_eq_norm] using hp

private def frame (D : Set W) (P : W → Mat r) (w : W) : Prop :=
  ∃ f S : W → Mat r, ContDiffAt ℝ 2 f w ∧ ContDiffAt ℝ 2 S w ∧ DifferentiableAt ℂ S w ∧
    S w * P w = P w ∧ ∀ᶠ z in 𝓝 w, z ∈ D → f z = P z ∧ P z * S z = S z

set_option maxHeartbeats 900000 in
private lemma localJet {D : Set W} {P : W → Mat r} {w : W}
    (idem : P w * P w = P w) (fr : frame D P w) :
    ∃ (A : W →L[ℂ] Mat r) (K : ℝ), ∀ᶠ z in 𝓝 w, z ∈ D →
      ‖(P z - P w)*P w - A (z-w)‖ ≤ K * ‖z-w‖^2 := by
  obtain ⟨f,S,hf,hS,hc,h0,loc⟩ := fr
  let g := fun z => (1 - f z) * (S z - S w) * P w
  let _ : IsScalarTower ℂ (Mat r) (Mat r) := ⟨fun c a b => by ext v; rfl⟩
  let _ : SMulCommClass ℂ (Mat r) (Mat r) :=
    ⟨fun c a b => by
      apply ContinuousLinearMap.ext
      intro v
      exact (map_smul a c (b v)).symm⟩
  let A := (ContinuousLinearMap.mulLeftRight ℂ (Mat r) (1-f w) (P w)).comp (fderiv ℂ S w)
  have hg : ContDiffAt ℝ 2 g w := by
    unfold g
    exact ((contDiffAt_const.sub hf).mul (hS.sub contDiffAt_const)).mul contDiffAt_const
  have hdf := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have d := ((hdf.const_sub 1).mul' ((hc.hasFDerivAt.restrictScalars ℝ).sub_const (S w))).mul_const' (P w)
  have dh (x : W) : fderiv ℝ g w x = A x := by
    have he := congrArg (fun L : W →L[ℝ] (Mat r) => L x) d.fderiv
    simp at he
    exact he
  obtain ⟨K,hK⟩ := quad hg
  refine ⟨A,K,?_⟩
  filter_upwards [hK,loc] with z hz he
  intro hx
  obtain ⟨hfz,hsz⟩ := he hx
  have gw : g w = 0 := by simp [g]
  have gz : g z = (P z - P w) * P w := by
    unfold g
    rw [hfz,sub_mul,mul_sub,mul_sub,one_mul,one_mul,hsz]
    simp only [sub_mul, mul_assoc, h0, idem]
    abel
  rwa [gz,gw,sub_zero,dh] at hz

private lemma globalJet {D : Set W} {P : W → Mat r}
    {B : ℝ} (hb : ∀ x ∈ D, ‖P x‖ ≤ B)
    (he : ∀ w ∈ D, P w * P w = P w ∧ frame D P w) :
    ∃ (C : W → ℝ) (A : W → W →L[ℂ] Mat r), ∀ w ∈ D, ‖A w‖ ≤ C w ∧
      ∀ z ∈ D, ‖(P z - P w)*P w - A w (z-w)‖ ≤ C w * ‖z-w‖^2 := by
  have all (w : W) : ∃ (C : ℝ) (A : W →L[ℂ] Mat r), w ∈ D →
      ‖A‖ ≤ C ∧ ∀ z ∈ D, ‖(P z - P w)*P w - A (z-w)‖ ≤ C * ‖z-w‖^2 := by
    by_cases hw : w ∈ D
    · obtain ⟨A,K,hK⟩ := localJet (he w hw).1 (he w hw).2
      obtain ⟨ρ,hr,hs⟩ := Metric.mem_nhds_iff.mp hK
      let M := (B + ‖P w‖) * ‖P w‖
      have hB : 0 ≤ B := le_trans (norm_nonneg _) (hb w hw)
      have hm : 0 ≤ M := by unfold M; positivity
      let C := max (max K ‖A‖) (M / ρ^2 + ‖A‖ / ρ)
      refine ⟨C,A,fun _ => ⟨le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩⟩
      intro z hz
      by_cases h : ‖z-w‖ < ρ
      · have hz' : z ∈ Metric.ball w ρ := by simpa [Metric.mem_ball,dist_eq_norm] using h
        exact (hs hz' hz).trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) (sq_nonneg _))
      have hrz := le_of_not_gt h
      have c₁ : M ≤ M / ρ^2 * ‖z-w‖^2 := calc
        _ = M / ρ^2 * ρ^2 := (div_mul_cancel₀ M (by positivity : ρ^2 ≠ 0)).symm
        _ ≤ _ := by gcongr
      have c₂ : ‖A‖ * ‖z-w‖ ≤ ‖A‖ / ρ * ‖z-w‖^2 := by
        rw [pow_two, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          _ = ‖A‖ / ρ * ρ := (div_mul_cancel₀ _ hr.ne').symm
          _ ≤ _ := by gcongr
      calc
        _ ≤ ‖(P z - P w) * P w‖ + ‖A (z-w)‖ := norm_sub_le _ _
        _ ≤ M + ‖A‖ * ‖z-w‖ := add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
            (add_le_add_left (hb z hz) _)) (norm_nonneg _))) (A.le_opNorm _)
        _ ≤ _ := (add_le_add c₁ c₂).trans (by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · exact ⟨0, 0, fun h => (hw h).elim⟩
  choose C A h using all
  exact ⟨C,A,h⟩

end Jets

private lemma large_twist (p : Polynomial ℂ) (h : p.eval 0 ≠ 0) (m : ℕ) :
    ∃ k ≥ m, p.eval (k : ℂ) ≠ 0 := by
  by_contra! stop
  have inf := (Set.Ici_infinite m).image
    (Nat.cast_injective (R := ℂ)).injOn
  have e : p = 0 := p.eq_zero_of_infinite_isRoot (inf.mono (by
    rintro _ ⟨k,hk,rfl⟩
    exact stop k hk))
  simp [e] at h

private def cone {n : ℕ} (X : Set (HSpace n)) :=
  {w : Fin (n+1) → ℂ | w ≠ 0 ∧ projPt w ∈ X}

private def regular {n r : ℕ} (X : Set (HSpace n)) (F : C(HSpace n, Mat r)) : Prop :=
  (∀ x ∈ X, F x * F x = F x) ∧ (∃ B : ℝ, ∀ x ∈ X, ‖F x‖ ≤ B) ∧
  ∀ w ∈ cone X, frame (cone X) (fun z => F (projPt z)) w

/-- Degrees and sizes of the realizing projectors can vary with the twist.
Only values on smooth cycles are prescribed. -/
private def twists {n : ℕ} (X : Set (HSpace n)) (j : ℕ) :
    Set (Chain (2*j) (HSpace n) → ℂ) :=
  {q | ∃ (p : Chain (2*j) (HSpace n) → Polynomial ℂ) (m : ℕ),
    (∀ y, ChainIn X y → IsSmoothChain y → IsCycle y → (p y).eval 0 = q y) ∧
    ∀ k : ℕ, m ≤ k → ∃ (r : ℕ) (F : C(HSpace n, Mat r)), regular X F ∧
      ∃ h : Chain (2*j) (Mat r) →ₗ[ℚ] ℂ,
        (∀ b, ChainIn {a : Mat r | a*a=a} b → h (boundary (2*j) b)=0) ∧
        ∀ y, ChainIn X y → IsSmoothChain y → IsCycle y →
          (p y).eval (k : ℂ) =
            h (Finsupp.mapDomain (fun s : Simplex (2*j) (HSpace n) => F.comp s) y)}

private lemma extract {U : Type} (s : Set (U → ℂ)) (f : U → ℂ)
    (hf : f ∈ Submodule.span ℂ s) (x : U) (hx : f x ≠ 0) :
    ∃ q ∈ s, q x ≠ 0 := by
  by_contra! h
  apply hx
  clear hx
  induction hf using Submodule.span_induction with
  | mem q hq => exact h q hq
  | zero => rfl
  | add a b _ _ ha hb => simp [ha,hb]
  | smul a b _ hb => simp [hb]

/-- A jet on all lifts, independent of any finite sample.
This analytic statement is proved in this file. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)) (F : C(HSpace n, Mat r)), regular X F →
    ∃ (C : (Fin (n+1) → ℂ) → ℝ)
      (A : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ) →L[ℂ] Mat r),
    ∀ w ∈ cone X, ‖A w‖ ≤ C w ∧ ∀ z ∈ cone X,
      ‖(F (projPt z)-F (projPt w))*F (projPt w) - A w (z-w)‖ ≤ C w*‖z-w‖^2

/-- Open geometric input. Generation of pure rational periods by
constant coefficients of polynomial families of pullback periods. -/
def H2 : Prop :=
  ∀ n d (Z : Set (HSpace n)), SmoothProj n d Z → SimplyConnectedSpace (↥Z) → 0 < d → ∀ k, k≤d →
  let i := d+k
  let j := d+(d-k)
  let N := (n+1)^3-1
  let e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow 3 (n+1) (by omega))])
  let V := HSpace N
  let X := {y : V | ∃ x : Fin 3 → HSpace n, (∀ t, x t∈Z) ∧
    ∀ a b, y (a,b)=∏ t, x t (e a t,e b t)}
  ∀ η : AmbientForm V (2*j),
    ((∀ r : ℕ, ContDiff ℝ r η) ∧
    (∀ U g, HolLiftInto X (d:=i+j) U g → ∀ x∈U,
      let a := fun t => projPt (g t)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun t => D (z • v t))=z^j*star z^j*η (a x) (D ∘ v))) →
    (∀ z : Chain (2*j) V, ChainIn X z → IsSmoothChain z → IsCycle z →
      ∃ q : ℚ, (q:ℂ)=period η z) →
  period η ∈ Submodule.span ℂ (twists X j)

theorem tally : H1 := by
  rintro n r X F ⟨idem,⟨B,hb⟩,fr⟩
  exact globalJet (D := cone X) (P := fun z => F (projPt z)) (B := B)
    (fun z hz => hb _ hz.2) (fun w hw => ⟨idem _ hw.2,fr w hw⟩)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1.H4 := by
  intro jets generate n d Z hz hs hd k hk i j N e V X η hη hq y hy hsy hcy hne
  have gen : period η ∈ Submodule.span ℂ (twists X j) := generate n d Z hz hs hd k hk η hη hq
  obtain ⟨q,⟨p,m,h0,ht⟩,hn⟩ := extract _ _ gen y hne
  obtain ⟨l,hl,hnl⟩ := large_twist (p y) (by rwa [h0 y hy hsy hcy]) m
  obtain ⟨r,F,reg,h,hb,he⟩ := ht l hl
  obtain ⟨C,A,bounds⟩ := jets N r X F reg
  refine ⟨r,F,reg.1,?_,C,?_⟩
  · rintro ⟨b,hin,eb⟩
    apply hnl
    rw [he y hy hsy hcy, ← eb]
    exact hb b hin
  · intro T
    refine ⟨F,A,?_⟩
    intro w _ hw hwX
    have hw' : w ∈ cone X := ⟨hw,hwX⟩
    exact ⟨reg.1 _ hwX, by simp, (bounds w hw').1,
      fun z _ h hx => (bounds w hw').2 z ⟨h,hx⟩⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H4_R1
