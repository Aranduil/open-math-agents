import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
/-!
# Compact limit of buffered responses

Use one ultrafilter refining the two finite batches and small-scale filters.
Compactness of the product of unit spheres yields a limit for all
respondents at once. For any tuple in the limit cloud, pass the unit
approximate relations to a limit with the same ultrafilter. Each fixed
polynomial is eventually tested and the tolerance tends to zero.
This avoids assuming closedness of the response predicate.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial Module Set Filter Topology
namespace LimitProbes

-- Projector continuity adapted from William7743, R2.H3.R3.H3.lean,
-- blob 744141ac7230b09095bf1cb472e55ca7e2d0aed9.
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0
lemma project {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

lemma converge {I X : Type} [TopologicalSpace X] (u : Ultrafilter I)
    {K : Set X} (hk : IsCompact K) (f : I → X) (hf : ∀ i,f i ∈ K) :
    ∃ z∈K,Tendsto f (u : Filter I) (𝓝 z) := by
  apply isCompact_iff_ultrafilter_le_nhds.mp hk (u.map f)
  exact le_principal_iff.mpr (show ∀ᶠ i in (u : Filter I), f i∈K from Eventually.of_forall hf)

theorem main : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro N m t A _ T ct Z dep R mono make
  let I := Finset A × Finset (MvPolynomial (Fin (N+1)) ℂ) × ℕ
  let u : Ultrafilter I := Ultrafilter.of atTop
  let a₀ : A := Classical.arbitrary A
  let δ := fun i:I => 1/((i.2.2:ℝ)+1)
  have pos (i:I) : 0<δ i := by dsimp [δ]; positivity
  choose W hw rank resp using fun i:I => make (δ i) (pos i) i.2.1 (insert a₀ i.1)
  let arg := fun (i:I) (a:A) => if a∈i.1 then a else a₀
  have mem (i:I) (a:A) : arg i a ∈ insert a₀ i.1 := by
    by_cases ha : a∈i.1 <;> simp [arg,ha]
  choose w win ok using fun (i:I) (a:A) => resp i (arg i a) (mem i a)
  let K := {z:A→Z | ∀ a,z a∈Metric.sphere (0:Z) 1}
  have compact : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_sphere (0:Z) 1)
  obtain ⟨z,unit,lim⟩ := converge u compact w (by
    intro i a
    simpa only [Metric.mem_sphere,dist_zero_right] using (hw i _ (win i a)).1)
  have un (a:A) : ‖z a‖=1 := by simpa using unit a
  have proj (a:A) : Tendsto (fun i => projPt (w i a)) (u:Filter I) (𝓝 (projPt (z a))) :=
    (project (fun e => by simpa [e] using un a)).tendsto.comp (tendsto_pi_nhds.mp lim a)
  have tl : Tendsto δ (u:Filter I) (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (show Tendsto (fun i:I => i.2.2) atTop atTop from tendsto_atTop.2 (fun n => (eventually_ge_atTop ((∅,∅,n):I)).mono (fun _ hi => hi.2.2)))).mono_left
      (Ultrafilter.of_le _)
  refine ⟨range z,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨un a,ct.mem_of_tendsto (proj a) (Eventually.of_forall fun i => (hw i _ (win i a)).2)⟩
  · intro v
    choose a ha using fun j => (v j).property
    choose d nd rel using fun i:I =>
      rank i (fun j => ⟨w i (a j),win i _⟩)
    obtain ⟨c,nc,lc⟩ := converge u (isCompact_sphere (0:Fin m→ℂ) 1) d
      (fun i => by simpa using nd i)
    refine ⟨c,fun e => by simp [e] at nc,?_⟩
    intro p hp
    have cv : Tendsto (fun i => ∑ j, d i j * eval (w i (a j)) p) (u:Filter I)
        (𝓝 (∑ j,c j * eval (v j).val p)) := by
      apply tendsto_finsetSum
      intro j _
      rw [← ha j]
      exact (tendsto_pi_nhds.mp lc j).mul
        (p.continuous_eval.continuousAt.tendsto.comp (tendsto_pi_nhds.mp lim (a j)))
    have late : ∀ᶠ i in (u:Filter I),p∈i.2.1 :=
      (eventually_ge_atTop ((∅,{p},0):I) |>.filter_mono (Ultrafilter.of_le _)).mono
        (fun _ hi => hi.2.1 (Finset.mem_singleton_self _))
    exact norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto cv.norm tl (late.mono fun i hi => rel i p hi hp))
  · intro a V op inc
    obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp op _ (inc ⟨z a,mem_range_self _,rfl⟩)
    have near := tl.add ((proj a).dist (tendsto_const_nhds (x:=projPt (z a))))
    have late : ∀ᶠ i in (u:Filter I),a∈i.1 :=
      (eventually_ge_atTop (({a},∅,0):I) |>.filter_mono (Ultrafilter.of_le _)).mono
        (fun _ hi => hi.1 (Finset.mem_singleton_self _))
    obtain ⟨i,hi,hsmall⟩ := (late.and (near.eventually (gt_mem_nhds
      (by simpa using he : (0:ℝ)+dist (projPt (z a)) (projPt (z a))<ε)))).exists
    apply mono a _ _ ((Metric.ball_subset_ball' hsmall.le).trans sub)
    simpa [arg,hi] using ok i a

end LimitProbes

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := LimitProbes.main
