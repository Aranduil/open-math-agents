import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405116
noncomputable section
namespace Concentration26
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 MvPolynomial Filter Topology Set
variable {n j q m t : ℕ}
-- Credit: @William7743 for SupportDimension.Facts and prior sources therein.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.lean#L6682-L6725
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
lemma proj_cont {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro i
  exact ((continuous_apply i.1).mul (continuous_apply i.2).star).continuousAt.div
    (continuous_finsetSum _ (fun j _ => (continuous_apply j).mul (continuous_apply j).star)).continuousAt
    (normSum_ne_zero' hz)

abbrev Rows (n j : ℕ) := Fin (j+2) → Fin (n+1) → ℂ
abbrev Words (j m t : ℕ) := Fin m → Fin t → Fin (j+2)
def read (A : Rows n j) (z : Fin (n+1) → ℂ) (a : Fin (j+2)) :=
  ∑ i, A a i * z i
def score (W : Words j m t) (u : Fin m → ℂ) (x : Fin (j+2) → ℂ) :=
  ∑ i, u i * ∏ a, x (W i a)

lemma residual (A : Rows n j) (W : Words j m t) (u : Fin m → ℂ) :
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous t ∧
      ∀ z, eval z p = score W u (read A z) := by
  let L (a : Fin (j+2)) := ∑ i, C (A a i) * X i
  have lh (a) : (L a).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
  let M (i : Fin m) := ∏ a, L (W i a)
  have mh (i) : (M i).IsHomogeneous t := by
    simpa [M] using IsHomogeneous.prod Finset.univ (fun a => L (W i a)) (fun _ => 1)
      (fun a _ => lh (W i a))
  refine ⟨∑ i, C (u i) * M i,?_,?_⟩
  · apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_C (Fin (n+1)) (u i)).mul (mh i)
  intro z
  simp [L,M,score,read]
lemma drop (A : Rows n j) (W : Words j m t) (u : Fin m → ℂ)
    (b : Fin (j+2) → ℂ) (b0 : b 0 = 1) (good : score W u b ≠ 0) :
    ∃ L : Fin (j+1) → Fin (n+1) → ℂ,
      ∀ z, (∃ i, read A z i ≠ 0) → score W u (read A z) = 0 → ∃ i, ∑ a, L i a * z a ≠ 0 := by
  let L := fun (i : Fin (j+1)) (a : Fin (n+1)) => A i.succ a - b i.succ * A 0 a
  refine ⟨L,?_⟩
  rintro z ⟨i,hi⟩ vanish
  by_contra! fail
  let c := read A z 0
  have eq (a : Fin (j+2)) : read A z a = c * b a := by
    cases a using Fin.cases with
    | zero => rw [b0,mul_one]
    | succ r =>
      have e : read A z r.succ - b r.succ * read A z 0 = 0 := by
        simpa only [read,L,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using fail r
      exact (sub_eq_zero.mp e).trans (mul_comm _ _)
  have hc : c ≠ 0 := by
    intro h
    exact hi (by rw [eq,h,zero_mul])
  apply mul_ne_zero (pow_ne_zero t hc) good
  rw [← vanish]
  unfold score
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [eq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

variable {Y : Set (HSpace n)}

lemma unit_locus (alg : ProjAlg n Y) :
    IsClosed {z : Fin (n+1) → ℂ | ‖z‖ = 1 ∧ projPt z ∈ Y} := by
  obtain ⟨S,hom,desc⟩ := alg
  let F := fun z : Fin (n+1) → ℂ => ∀ p ∈ S, eval z p = 0
  have e : {z : Fin (n+1) → ℂ | ‖z‖ = 1 ∧ projPt z ∈ Y} =
      {z : Fin (n+1) → ℂ | ‖z‖ = 1 ∧ F z} := by
    ext z
    change (‖z‖ = 1 ∧ projPt z ∈ Y) ↔ (‖z‖ = 1 ∧ F z)
    have h : ‖z‖ = 1 → z ≠ 0 := fun hz bad => by simp [bad] at hz
    refine ⟨fun ⟨u,v⟩ => ⟨u,?_⟩,fun ⟨u,v⟩ => ⟨u,(desc _).mpr ⟨z,h u,rfl,v⟩⟩⟩
    obtain ⟨w,hw,r,f⟩ := (desc _).mp v
    obtain ⟨c,_,hc⟩ := exists_smul_of_projPt_eq (h u) hw r.symm
    intro p hp
    obtain ⟨d,hd⟩ := hom _ hp
    rw [hc,eval_smul hd,f p hp,mul_zero]
  rw [e]
  change IsClosed ({z : Fin (n+1) → ℂ | ‖z‖ = 1} ∩ {z | F z})
  refine (isClosed_eq continuous_norm continuous_const).inter ?_
  change IsClosed {z : Fin (n+1) → ℂ | ∀ p ∈ S, eval z p = 0}
  have eq : {z : Fin (n+1) → ℂ | ∀ p ∈ S, eval z p = 0} =
      ⋂ p ∈ S, {z : Fin (n+1) → ℂ | eval z p = 0} := by ext; simp
  rw [eq]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

lemma cut (alg : ProjAlg n Y) (A : Rows n j)
    (cover : ∀ z, z ≠ 0 → projPt z ∈ Y → ∃ i, read A z i ≠ 0)
    (W : Words j m t) (u : Fin m → ℂ)
    (ind : ∃ b, b 0 = 1 ∧ score W u b ≠ 0) :
    ∃ D ⊆ Y, SmallSupport n j D ∧ ∀ z, z ≠ 0 → projPt z ∈ Y →
      score W u (read A z) = 0 → projPt z ∈ D := by
  obtain ⟨b,b0,good⟩ := ind
  obtain ⟨L,hL⟩ := drop A W u b b0 good
  obtain ⟨p,hom,ev⟩ := residual A W u
  obtain ⟨S,hs,eq⟩ := alg
  let D := {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ insert p S, eval z f = 0}
  have sub : D ⊆ Y := by
    rintro x ⟨z,hz,e,v⟩
    exact (eq x).mpr ⟨z,hz,e,fun f hf => v f (.inr hf)⟩
  refine ⟨D,sub,⟨⟨insert p S,?_,fun _ => Iff.rfl⟩,L,?_⟩,?_⟩
  · rintro f (rfl | hf)
    · exact ⟨t,hom⟩
    · exact hs _ hf
  · intro z hz hit
    apply hL _ (cover z hz (sub hit))
    obtain ⟨w,hw,e,v⟩ := hit
    obtain ⟨c,_,hc⟩ := exists_smul_of_projPt_eq hz hw e.symm
    rw [←ev,hc,eval_smul hom,v p (.inl rfl),mul_zero]
  · intro z hz hy v
    obtain ⟨w,hw,e,f⟩ := (eq _).mp hy
    obtain ⟨c,_,hc⟩ := exists_smul_of_projPt_eq hw hz e
    refine ⟨w,hw,e,?_⟩
    rintro a (rfl|ha)
    · rw [hc,eval_smul hom,ev,v,mul_zero]
    · exact f _ ha

lemma score_cont (A : Rows n j) (W : Words j m t) :
    Continuous (fun x : (Fin m → ℂ) × (Fin (n+1) → ℂ) => score W x.1 (read A x.2)) := by
  unfold score read
  fun_prop


/-- A single fixed-degree projection test in arbitrarily fine meshes yields
a fixed small support. The predicate can vary arbitrarily with the chain.
In particular, neither the homology class nor a period gap is prescribed. -/
theorem concentrate :
  ∀ (n j q m t : ℕ) (Y : Set (HSpace n)), ProjAlg n Y →
  ∀ (A : Fin (j+2) → Fin (n+1) → ℂ) (W : Fin m → Fin t → Fin (j+2)),
    let R := fun (z : Fin (n+1) → ℂ) i => ∑ l, A i l * z l
    let G := fun (u : Fin m → ℂ) (x : Fin (j+2) → ℂ) => ∑ i, u i * ∏ a, x (W i a)
    (∀ z, z ≠ 0 → projPt z ∈ Y → ∃ i, R z i ≠ 0) →
    (∀ u, ‖u‖ = 1 → ∃ b, b 0 = 1 ∧ G u b ≠ 0) →
    ∀ P : Chain q (HSpace n) → Prop,
    (∀ ε : ℝ, 0 < ε → ∃ u, ‖u‖ = 1 ∧ ∃ c, P c ∧ ChainIn Y c ∧
      ∀ s, c s ≠ 0 → ∀ y, ∃ z, ‖z‖ = 1 ∧ projPt z ∈ Y ∧
        ‖G u (R z)‖ ≤ ε ∧ dist (s y) (projPt z) ≤ ε) →
    ∃ D ⊆ Y, SmallSupport n j D ∧
      ∀ U, IsOpen U → D ⊆ U → ∃ c, P c ∧ ChainIn (Y ∩ U) c
    := by
  intro n j q m t Y alg A W R G cover ind P get
  let δ := fun r : ℕ => 1 / ((r : ℝ) + 1)
  have van : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (r) : 0 < δ r := by unfold δ; positivity
  choose u hu c hc cy cloud using fun r => get (δ r) (pos r)
  obtain ⟨v,hv,φ,hφ,uv⟩ := (isCompact_sphere (0 : Fin m → ℂ) 1).tendsto_subseq
    (x := u) (fun r => by simpa using hu r)
  obtain ⟨D,sub,small,locus⟩ := cut alg A cover W v (ind v (by simpa using hv))
  refine ⟨D,sub,small,?_⟩
  intro U op du
  by_contra fail
  have away (r : ℕ) : ∃ y, y ∉ U ∧ ∃ z, ‖z‖ = 1 ∧ projPt z ∈ Y ∧
      ‖G (u (φ r)) (R z)‖ ≤ δ (φ r) ∧ dist y (projPt z) ≤ δ (φ r) := by
    by_contra no
    apply fail
    refine ⟨c (φ r),hc _,?_⟩
    intro s hs y
    refine ⟨cy _ _ hs y,?_⟩
    by_contra hy
    exact no ⟨_,hy,cloud _ _ hs y⟩
  choose y bad z unit inside low close using away
  obtain ⟨w,hw,ψ,hψ,zw⟩ := (isCompact_sphere (0 : Fin (n+1) → ℂ) 1).tendsto_subseq
    (x := z) (fun r => by simpa using unit r)
  have wn : w ≠ 0 := by intro e; simp [e] at hw
  have wy : projPt w ∈ Y :=
    ((unit_locus alg).mem_of_tendsto zw (.of_forall (fun r => ⟨unit _,inside _⟩))).2
  have tiny := (van.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
  have scorev : G v (R w) = 0 := by
    have lim : Tendsto (fun r => ‖G (u (φ (ψ r))) (R (z (ψ r)))‖)
        atTop (𝓝 ‖G v (R w)‖) :=
      ((score_cont A W).continuousAt.tendsto.comp
        ((uv.comp hψ.tendsto_atTop).prodMk_nhds zw)).norm
    apply norm_eq_zero.mp
    exact tendsto_nhds_unique lim
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tiny
        (fun _ => norm_nonneg _) (fun _ => low _))
  have py : Tendsto (y ∘ ψ) atTop (𝓝 (projPt w)) := by
    have lp := (proj_cont wn).tendsto.comp zw
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [tiny.eventually (gt_mem_nhds (half_pos he)),
      Metric.tendsto_nhds.mp lp _ (half_pos he)] with r h₁ h₂
    exact (dist_triangle _ (projPt (z (ψ r))) _).trans_lt
      ((add_lt_add ((close (ψ r)).trans_lt h₁) h₂).trans_eq (add_halves _))
  exact op.isClosed_compl.mem_of_tendsto py (.of_forall (fun r => bad _))
    (du (locus w wn wy scorev))
end Concentration26
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H1_R1.H2 := Concentration26.concentrate
