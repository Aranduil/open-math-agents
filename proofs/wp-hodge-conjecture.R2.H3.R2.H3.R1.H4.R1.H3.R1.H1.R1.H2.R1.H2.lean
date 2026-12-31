import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2. Credit: @drdedge.
/-!
# Compact transport along submersions

In each chart project linearly to the kernel coordinates of the
submersion and keep the actual base coordinate. The resulting chart
map has identity derivative. Local inversion gives ambient retractions
onto the fibres. A finite succession of bump moves advances the base
to the requested value. Each move keeps the previously completed
points fixed. This avoids gluing maps by averaging in the nonlinear
target. Only ambient extensions use convexity.
-/

namespace CompactTransport
open OMA.S_wp_hodge_conjecture


open Filter Topology Set
open scoped ContDiff Manifold

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Only the central inclusion and individual chart maps need smooth extension.
The target here is the ambient vector space, so the constraints are convex. -/
lemma ambient_extension {Z : Set E} (closed : IsClosed Z) {i : E → V}
    (loc : ∀ x ∈ Z, ∃ U ∈ 𝓝 x, ∃ g : E → V, ContDiffOn ℝ ∞ g U ∧ EqOn g i (U ∩ Z)) :
    ∃ g : E → V, ContDiff ℝ ∞ g ∧ EqOn g i Z := by
  classical
  let A := fun x => if x ∈ Z then ({i x} : Set V) else univ
  have cv : ∀ x, Convex ℝ (A x) := by
    intro x
    dsimp [A]
    split
    · exact convex_singleton _
    · exact convex_univ
  have aux : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ g : E → V, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ A y := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨U,hU,g,sg,eg⟩ := loc x hx
      refine ⟨U,hU,g,sg,fun y hy => ?_⟩
      by_cases hz : y ∈ Z
      · simpa [A,hz] using eg (show y ∈ U ∩ Z from ⟨hy,hz⟩)
      · simp [A,hz]
    · refine ⟨Zᶜ,closed.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,fun y hy => ?_⟩
      simp [A,show y ∉ Z from hy]
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) (n := ⊤) cv
    (fun x => by
      obtain ⟨U,hU,g,sg,hg⟩ := aux x
      exact ⟨U,hU,g,contMDiffOn_iff_contDiffOn.mpr sg,hg⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff, fun x hx => by simpa [A,hx] using hg x⟩

omit [FiniteDimensional ℝ V] in
lemma extend_germ {x : E} {f : E → V} {U : Set E} (hU : U ∈ 𝓝 x) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → V, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨W,subW,opW,hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opW.mem_nhds hxW)
  have closed : IsClosed (Metric.closedBall x r) := Metric.isClosed_closedBall
  obtain ⟨g,sg,eg⟩ := ambient_extension (i := f) closed
    (fun _ hx => ⟨W, opW.mem_nhds (sub hx), f,hf.mono subW,fun _ _ => rfl⟩)
  exact ⟨g,sg,mem_of_superset (Metric.closedBall_mem_nhds x hr) (fun _ hw => eg hw)⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma uniform_near {Z : Set E} (compact : IsCompact Z) {t : ℂ} {P : ℂ × E → Prop}
    (loc : ∀ z ∈ Z, ∀ᶠ w in 𝓝 (t,z), w.2 ∈ Z → P w) :
    ∀ᶠ u in 𝓝 t, ∀ z ∈ Z, P (u,z) := by
  let A := {w : ℂ × E | w.2 ∈ Z → P w}
  have sub : {t} ×ˢ Z ⊆ interior A := by
    rintro ⟨u,z⟩ ⟨h,hz⟩
    obtain rfl : u = t := h
    exact mem_interior_iff_mem_nhds.mpr (loc z hz)
  obtain ⟨U,W,oU,_,ht,hZ,h⟩ := generalized_tube_lemma isCompact_singleton compact isOpen_interior sub
  filter_upwards [oU.mem_nhds (ht (mem_singleton t))] with u hu
  exact fun z hz => (show (u,z) ∈ A from interior_subset (h ⟨hu,hZ hz⟩)) hz

omit [FiniteDimensional ℝ V] in
/-- Advance the base coordinate to its desired value near one source
point. Subtracting the old retraction value makes the move identically
zero outside the bump, where neither chart law need hold. -/
lemma step {Z : Set E} {t : ℂ} {i : E → V} (si : ContDiff ℝ ∞ i)
    {A : Set (ℂ × V)} {a : E}
    {R : ℂ × V → V} (sR : ContDiff ℝ ∞ R)
    (law : ∀ᶠ v in 𝓝 (t,i a), (v.1,R v) ∈ A ∧ (v ∈ A → R v = v.2)) :
    ∃ W ∈ 𝓝[Z] a, ∀ (q : ℂ × E → ℂ) (T : ℂ × E → V),
      ContDiff ℝ ∞ q → ContDiff ℝ ∞ T →
      (∀ z ∈ Z, q (t,z) = t ∧ T (t,z) = i z) →
      (∀ z ∈ Z, ∀ᶠ w in 𝓝 (t,z), w.2 ∈ Z → (q w,T w) ∈ A) →
      ∃ (p : ℂ × E → ℂ) (S : ℂ × E → V),
        ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ S ∧
        (∀ z ∈ Z, p (t,z) = t ∧ S (t,z) = i z) ∧
        (∀ z ∈ Z, ∀ᶠ w in 𝓝 (t,z), w.2 ∈ Z → (p w,S w) ∈ A) ∧
        ∀ w, w.2 ∈ W ∨ q w = w.1 → p w = w.1 := by
  have h : ∀ᶠ z in 𝓝 a, ∀ᶠ v in 𝓝 (t,i z), (v.1,R v) ∈ A ∧ (v ∈ A → R v = v.2) :=
    ((continuous_const.prodMk si.continuous).tendsto a).eventually law.eventually_nhds
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨Metric.closedBall a b.rIn,mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds a b.rIn_pos), ?_⟩
  intro q T sq sT center near
  let p := fun w : ℂ × E => q w + b w.2 • (w.1 - q w)
  let S := fun w : ℂ × E => T w + (R (p w,T w) - R (q w,T w))
  have sb : ContDiff ℝ ∞ (fun w : ℂ × E => b w.2) :=
    (b.contDiff (n := ⊤)).comp contDiff_snd
  have sp : ContDiff ℝ ∞ p := sq.add (sb.smul (contDiff_fst.sub sq))
  have sS : ContDiff ℝ ∞ S :=
    sT.add ((sR.comp (sp.prodMk sT)).sub (sR.comp (sq.prodMk sT)))
  have pc : ∀ z ∈ Z, p (t,z) = t := fun z hz => by simp [p,(center z hz).1]
  refine ⟨p,S,sp,sS,fun z hz => ⟨pc z hz,by simp [S,pc z hz,(center z hz).1,(center z hz).2]⟩,
    ?_,?_⟩
  · intro z hz
    by_cases hin : z ∈ Metric.closedBall a r
    · have aux : ∀ᶠ v in 𝓝 (t,i z), (v.1,R v) ∈ A ∧ (v ∈ A → R v = v.2) := sub hin
      have tend : Tendsto (fun w => (p w,T w)) (𝓝 (t,z)) (𝓝 (t,i z)) := by
        simpa only [pc z hz,(center z hz).2] using (sp.prodMk sT).continuous.tendsto (t,z)
      have old : Tendsto (fun w => (q w,T w)) (𝓝 (t,z)) (𝓝 (t,i z)) := by
        simpa only [(center z hz).1,(center z hz).2] using (sq.prodMk sT).continuous.tendsto (t,z)
      filter_upwards [near z hz,tend.eventually aux,old.eventually aux] with w hw hn ho hwZ
      have eq : R (q w,T w) = T w := ho.2 (hw hwZ)
      simpa only [S,eq,add_sub_cancel] using hn.1
    · have off : ∀ᶠ w : ℂ × E in 𝓝 (t,z), w.2 ∉ Metric.closedBall a r :=
        (continuous_snd.tendsto (t,z)).eventually (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hin)
      filter_upwards [near z hz,off] with w hw hno hwZ
      have zero : b w.2 = 0 := b.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr hno)).le
      simpa [S,p,zero] using hw hwZ
  · intro w hw
    rcases hw with hw|hw
    · simp [p,b.one_of_mem_closedBall hw]
    · simp [p,hw]

/-- Compact transport uses only ambient local retractions onto the
fibres. The first coordinate of the retraction is prescribed. The
remaining coordinates need not be injective on the transported slice. -/
lemma transport {Z : Set E} (compact : IsCompact Z) {t : ℂ} {A : Set (ℂ × V)} {i : E → V}
    (ini : ∀ z ∈ Z, (t,i z) ∈ A)
    (loc : ∀ z ∈ Z, ∃ U ∈ 𝓝 z, ∃ g : E → V, ContDiffOn ℝ ∞ g U ∧ EqOn g i (U ∩ Z))
    (ret : ∀ z ∈ Z, ∃ U ∈ 𝓝 (t,i z), ∃ R : ℂ × V → V, ContDiffOn ℝ ∞ R U ∧
      ∀ v ∈ U, (v.1,R v) ∈ A ∧ (v ∈ A → R v = v.2)) :
    ∃ T : ℂ × E → V, ContDiff ℝ ∞ T ∧
      (∀ z ∈ Z, T (t,z) = i z) ∧ ∀ᶠ u in 𝓝 t, ∀ z ∈ Z, (u,T (u,z)) ∈ A := by
  obtain ⟨g,sg,eg⟩ := ambient_extension compact.isClosed loc
  let good := fun (q : ℂ × E → ℂ) (T : ℂ × E → V) =>
    ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ T ∧
      (∀ z ∈ Z, q (t,z) = t ∧ T (t,z) = g z) ∧
      (∀ z ∈ Z, ∀ᶠ w in 𝓝 (t,z), w.2 ∈ Z → (q w,T w) ∈ A)
  let advance := fun W : Set E => ∀ q T, good q T →
    ∃ p S, good p S ∧ ∀ w : ℂ × E, w.2 ∈ W ∨ q w = w.1 → p w = w.1
  have total : advance Z := by
    refine compact.induction_on (p := advance) ?_ ?_ ?_ ?_
    · exact fun q T h => ⟨q,T,h,fun _ hw => hw.resolve_left (notMem_empty _)⟩
    · intro U W sub hw q T h
      obtain ⟨p,S,hp,eq⟩ := hw q T h
      exact ⟨p,S,hp,fun w h => eq w (h.imp_left (fun hm => sub hm))⟩
    · intro U W hu hw q T h
      obtain ⟨p,S,hp,eq⟩ := hu q T h
      obtain ⟨r,D,hr,eq'⟩ := hw p S hp
      refine ⟨r,D,hr,fun w hh => eq' w ?_⟩
      rcases hh with (hU|hW)|he
      · exact .inr (eq w (.inl hU))
      · exact .inl hW
      · exact .inr (eq w (.inr he))
    · intro a ha
      obtain ⟨U,hU,R,sR,law⟩ := ret a ha
      obtain ⟨f,sf,ef⟩ := extend_germ hU sR
      have h : ∀ᶠ v in 𝓝 (t,g a), (v.1,f v) ∈ A ∧ (v ∈ A → f v = v.2) := by
        rw [eg ha]
        filter_upwards [hU,ef] with v hv he
        rw [he]
        exact law v hv
      obtain ⟨W,hW,go⟩ := step (Z := Z) sg sf h
      refine ⟨W,hW,fun q T hq => ?_⟩
      obtain ⟨p,S,hp,hs,hc,hn,eq⟩ := go q T hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
      exact ⟨p,S,⟨hp,hs,hc,hn⟩,eq⟩
  have start : good (fun _ => t) (fun w => g w.2) := by
    refine ⟨contDiff_const, sg.comp contDiff_snd, fun _ _ => ⟨rfl,rfl⟩, fun z _ => ?_⟩
    exact Eventually.of_forall fun w hw => by simpa only [eg hw] using ini w.2 hw
  obtain ⟨p,T,valid,eq⟩ := total _ _ start
  refine ⟨T,valid.2.1,fun z hz => ((valid.2.2.1 z hz).2).trans (eg hz), ?_⟩
  filter_upwards [uniform_near compact (P := fun w => (p w,T w) ∈ A) valid.2.2.2] with u hu z hz
  have e := hu z hz
  rw [eq (u,z) (.inl hz)] at e
  exact e

section

open Filter Topology Set
open scoped ContDiff

variable {B E V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma inverse_id {f : B → B} {x : B} (sf : ContDiffAt ℝ ω f x)
    (df : HasFDerivAt f (ContinuousLinearMap.id ℝ B) x) :
    ∃ H : B → B, H (f x) = x ∧ ContDiffAt ℝ ω H (f x) ∧
      (∀ᶠ w in 𝓝 x, H (f w) = w) ∧ ∀ᶠ y in 𝓝 (f x), f (H y) = y := by
  have df' : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ B) : B →L[ℝ] B) x := df
  have nn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have h := sf.hasStrictFDerivAt' df' nn
  exact ⟨sf.localInverse df' nn,sf.localInverse_apply_image df' nn,
    sf.to_localInverse df' nn,h.eventually_left_inverse,h.eventually_right_inverse⟩

omit [FiniteDimensional ℝ V] in
/-- Linear projection to the source chart followed by local inversion
extends the chart inverse to ambient coordinates. -/
lemma immersion_extension {g : B → E} {x : B} {Z : Set E} {i : E → V}
    (sg : ContDiffAt ℝ ω g x) (inj : Function.Injective (fderiv ℝ g x))
    (cover : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝 (g x), y ∈ Z → y ∈ g '' W)
    (si : ContDiffAt ℝ ω (i ∘ g) x) :
    ∃ U ∈ 𝓝 (g x), ∃ G : E → V, ContDiffOn ℝ ∞ G U ∧ EqOn G i (U ∩ Z) := by
  let D := fderiv ℝ g x
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let L : E →L[ℝ] B := l.toContinuousLinearMap
  have leq : L.comp D = ContinuousLinearMap.id ℝ B :=
    ContinuousLinearMap.ext fun w => DFunLike.congr_fun hl w
  have dg : HasFDerivAt g D x := (sg.differentiableAt (by simp)).hasFDerivAt
  have d : HasFDerivAt (L ∘ g) (ContinuousLinearMap.id ℝ B) x := by
    rw [← leq]
    exact L.hasFDerivAt.comp x dg
  obtain ⟨H,eq,sh,left,_⟩ := inverse_id (L.contDiff.contDiffAt.comp x sg) d
  let G := (i ∘ g) ∘ H ∘ L
  have sG : ContDiffAt ℝ ω G (g x) :=
    ContDiffAt.comp (g x) (by simpa only [Function.comp_apply,show H (L (g x)) = x from eq] using si :
      ContDiffAt ℝ ω (i ∘ g) ((H ∘ L) (g x))) (sh.comp (g x) L.contDiff.contDiffAt)
  obtain ⟨U,hU,sU⟩ := sG.contDiffOn (m := ∞) le_top (fun _ => rfl)
  let W := {w | H (L (g w)) = w}
  let A := {y | y ∈ Z → y ∈ g '' W}
  have hA : A ∈ 𝓝 (g x) := cover W left
  refine ⟨U ∩ A,inter_mem hU hA,G,sU.mono inter_subset_left,?_⟩
  rintro y ⟨⟨_,ha⟩,hz⟩
  obtain ⟨w,hw,rfl⟩ := ha hz
  change i (g (H (L (g w)))) = i (g w)
  rw [show H (L (g w)) = w from hw]

/-- Keep the tangent coordinates in the kernel and prescribe the base
coordinate. In the source chart the resulting map has derivative one. -/
lemma fibre_retraction {g : B → V} {x : B} {M : Set V} {p : V → ℂ}
    (sg : ContDiffAt ℝ ω g x) (inj : Function.Injective (fderiv ℝ g x))
    (into : ∀ᶠ w in 𝓝 x, g w ∈ M)
    (cover : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝 (g x), y ∈ M → y ∈ g '' W)
    (sp : ContDiffAt ℝ ω (p ∘ g) x) (surj : Function.Surjective (fderiv ℝ (p ∘ g) x)) :
    ∃ U ∈ 𝓝 (p (g x),g x), ∃ R : ℂ × V → V, ContDiffOn ℝ ∞ R U ∧
      ∀ v ∈ U, (R v ∈ M ∧ p (R v) = v.1) ∧ (v.2 ∈ M ∧ p v.2 = v.1 → R v = v.2) := by
  let D := fderiv ℝ g x
  let P := fderiv ℝ (p ∘ g) x
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨r,hr⟩ := P.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let L : V →L[ℝ] B := l.toContinuousLinearMap
  let R : ℂ →L[ℝ] B := r.toContinuousLinearMap
  have leq : ∀ w, L (D w) = w := fun w => DFunLike.congr_fun hl w
  have req : ∀ u, P (R u) = u := fun u => DFunLike.congr_fun hr u
  let J : ℂ × V →L[ℝ] B :=
    L.comp (ContinuousLinearMap.snd ℝ ℂ V) +
      R.comp (ContinuousLinearMap.fst ℝ ℂ V - P.comp (L.comp (ContinuousLinearMap.snd ℝ ℂ V)))
  have jp : ∀ v, P (J v) = v.1 := by
    rintro ⟨u,y⟩
    change P (L y + R (u - P (L y))) = u
    rw [map_add,req,add_sub_cancel]
  let f := fun w => J (p (g w),g w)
  have sf : ContDiffAt ℝ ω f x := J.contDiff.contDiffAt.comp x (sp.prodMk sg)
  have dg : HasFDerivAt g D x := (sg.differentiableAt (by simp)).hasFDerivAt
  have dp : HasFDerivAt (p ∘ g) P x := (sp.differentiableAt (by simp)).hasFDerivAt
  have d : HasFDerivAt f (ContinuousLinearMap.id ℝ B) x := by
    have eq : J.comp (P.prod D) = ContinuousLinearMap.id ℝ B := by
      apply ContinuousLinearMap.ext
      intro w
      change L (D w) + R (P w - P (L (D w))) = w
      rw [leq,sub_self,map_zero,add_zero]
    rw [← eq]
    exact J.hasFDerivAt.comp x (dp.prodMk dg)
  obtain ⟨H,eq,sh,left,right⟩ := inverse_id sf d
  let c := (p (g x),g x)
  have hc : H (J c) = x := eq
  have sm : ContDiffAt ℝ ω (H ∘ J) c := sh.comp c J.contDiff.contDiffAt
  have tend : Tendsto (H ∘ J) (𝓝 c) (𝓝 x) := by
    simpa only [Function.comp_apply,hc] using sm.continuousAt.tendsto
  have smooth : ContDiffAt ℝ ω (g ∘ H ∘ J) c := by
    apply ContDiffAt.comp c _ sm
    simpa only [Function.comp_apply,hc] using sg
  obtain ⟨U,hU,sU⟩ := smooth.contDiffOn (m := ∞) le_top (fun _ => rfl)
  let W := {w | H (f w) = w}
  have a : ∀ᶠ v in 𝓝 c, v.2 ∈ M → v.2 ∈ g '' W :=
    (continuous_snd.tendsto c).eventually (cover W left)
  have b : ∀ᶠ v in 𝓝 c, f (H (J v)) = J v := (J.continuous.tendsto c).eventually right
  let A := {v : ℂ × V | (v.2 ∈ M → v.2 ∈ g '' W) ∧ f (H (J v)) = J v ∧ g (H (J v)) ∈ M}
  have hA : A ∈ 𝓝 c := a.and (b.and (tend.eventually into))
  refine ⟨U ∩ A,inter_mem hU hA,g ∘ H ∘ J,sU.mono inter_subset_left,?_⟩
  rintro v ⟨_,hv,hb,hi⟩
  refine ⟨⟨hi,?_⟩,?_⟩
  · have e := congrArg P hb
    simpa only [f,jp,Function.comp_apply] using e
  · rintro ⟨hm,he⟩
    obtain ⟨w,hw,hg⟩ := hv hm
    have vw : v = (p (g w),g w) := Prod.ext (by rw [hg,he]) hg.symm
    rw [vw]
    exact congrArg g (show H (f w) = w from hw)

end

-- Compactness proof from @chrisneeley.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1532
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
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

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)


end CompactTransport

open CompactTransport OMA.S_wp_hodge_conjecture
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro s m j Z M i p t alg into at_t inc sub
  let A := {v : ℂ × HSpace m | v.2 ∈ M ∧ p v.2 = v.1}
  refine transport (A := A) (projective_compact alg) (fun z hz => ⟨into hz,at_t z hz⟩) ?_ ?_
  · intro z hz
    obtain ⟨a,g,eq,sg,inj,cover,si⟩ := inc z hz
    rw [← eq] at cover ⊢
    exact immersion_extension sg inj cover si
  · intro z hz
    obtain ⟨a,g,eq,sg,inj,near,cover,sp,surj⟩ := sub z hz
    rw [← eq] at cover
    have ret := fibre_retraction sg inj near cover sp surj
    rw [eq,at_t z hz] at ret
    exact ret
