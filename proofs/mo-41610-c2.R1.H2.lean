import OMAReductions.R_mo_41610_c2_R1
import Mathlib
-- Credit: @Qwert-ly

open Set Filter Metric Complex
open scoped Topology Real
noncomputable section
namespace BandCut

/-
For an arc with stationary endpoints use a fractional linear map taking
those endpoints to zero and infinity, and the arc to the positive ray.
Lift the motion by the complex exponential. In logarithmic coordinates
it is stationary outside a vertical strip and has bounded displacement.
Compress the entire plane into a horizontal strip, leaving its middle
unchanged. The moving part tapers to a point at each end, so the
conjugate extends by the identity. A single branch of log now suffices
to transport it back into an arbitrarily small neighborhood of the arc.
-/

private def scale (d : ℝ) (z : ℂ) := max 1 ((|z.im| + d) / (2*d))
private def shrink (d : ℝ) (z : ℂ) := (scale d z)⁻¹ • z
private def weight (d : ℝ) (z : ℂ) := min 1 (2 - |z.im| / d)
private def expand (d : ℝ) (z : ℂ) := (weight d z)⁻¹ • z

variable {d M : ℝ}

private lemma scpos (d : ℝ) (z : ℂ) : 0 < scale d z :=
  zero_lt_one.trans_le (le_max_left _ _)

private lemma csh (d : ℝ) : Continuous (shrink d) :=
  ((show Continuous (scale d) by unfold scale; fun_prop).inv₀
    fun z => (scpos d z).ne').smul continuous_id

private lemma flat (hd : 0 < d) {z : ℂ} (h : |z.im| ≤ d) : shrink d z = z := by
  simp [shrink, scale, max_eq_left (show (|z.im| + d) / (2*d) ≤ 1 from
    (div_le_iff₀ (by positivity)).mpr (by linarith))]

private lemma wt (hd : 0 < d) (z : ℂ) :
    weight d (shrink d z) = (scale d z)⁻¹ := by
  have h := scpos d z
  unfold weight shrink
  rw [smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h)]
  rcases le_total (|z.im|) d with ha|ha
  · rw [show scale d z = 1 from max_eq_left ((div_le_iff₀ (by positivity)).mpr (by linarith)),
      inv_one, one_mul, min_eq_left (by linarith [(div_le_iff₀ hd).mpr (show |z.im| ≤ 1*d by linarith)])]
  · have he : scale d z = (|z.im|+d)/(2*d) :=
      max_eq_right ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have hh : (scale d z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    rw [show 2 - (scale d z)⁻¹ * |z.im| / d = (scale d z)⁻¹ by
      field_simp
      rw [he]
      field_simp
      ring, min_eq_right hh]

private lemma sh_in (hd : 0 < d) (z : ℂ) : |(shrink d z).im| < 2*d := by
  have h : 0 < weight d (shrink d z) := (wt hd z).symm ▸ inv_pos.mpr (scpos d z)
  exact (div_lt_iff₀ hd).mp (by linarith [(lt_min_iff.mp h).2])

private lemma undo (hd : 0 < d) (z : ℂ) : expand d (shrink d z) = z := by
  rw [expand, wt hd, inv_inv, shrink, smul_inv_smul₀ (scpos _ _).ne']

private lemma redo (hd : 0 < d) {z : ℂ} (hz : |z.im| < 2*d) :
    shrink d (expand d z) = z := by
  have hw : 0 < weight d z := lt_min one_pos (sub_pos.mpr ((div_lt_iff₀ hd).mpr hz))
  have he : scale d (expand d z) = (weight d z)⁻¹ := by
    unfold scale expand
    rw [smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hw)]
    rcases le_total (|z.im|) d with ha|ha
    · rw [show weight d z = 1 from min_eq_left (by linarith [(div_le_iff₀ hd).mpr (show |z.im| ≤ 1*d by linarith)]), inv_one, one_mul,
        max_eq_left ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    · have e : weight d z = 2 - |z.im| / d := min_eq_right (by
        linarith [(le_div_iff₀ hd).mpr (show 1*d ≤ |z.im| by linarith)])
      rw [show ((weight d z)⁻¹ * |z.im| + d) / (2*d) = (weight d z)⁻¹ by
        field_simp
        rw [e]
        field_simp
        ring, max_eq_right ((one_le_inv₀ hw).mpr (min_le_left _ _))]
  rw [shrink, he, inv_inv, expand, smul_inv_smul₀ hw.ne']

private lemma scdiff (hd : 0 < d) {z w : ℂ} (h : ‖w-z‖ ≤ 1) :
    |scale d w - scale d z| ≤ 1/(2*d) := by
  have hi := (abs_im_le_norm (w-z)).trans h
  rw [sub_im] at hi
  have hh := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hi)
  have h1 : (|w.im|+d)/(2*d) ≤ (|z.im|+d)/(2*d)+1/(2*d) := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have h2 : (|z.im|+d)/(2*d) ≤ (|w.im|+d)/(2*d)+1/(2*d) := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have : 0 < 1/(2*d) := by positivity
  unfold scale
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact max_le (by linarith [le_max_left (1:ℝ) ((|w.im|+d)/(2*d))])
      (by linarith [le_max_right (1:ℝ) ((|w.im|+d)/(2*d))])
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (1:ℝ) ((|z.im|+d)/(2*d))])
      (by linarith [le_max_right (1:ℝ) ((|z.im|+d)/(2*d))])

/-- Displacement after compression vanishes with the reciprocal scale. -/
private lemma sh_bound (hd : 0 < d) {z w : ℂ} (h : ‖w-z‖ ≤ 1) (hz : |w.re| ≤ M) :
    ‖shrink d w - shrink d z‖ ≤ (scale d z)⁻¹ * (1 + 1/(2*d)*(M+2*d)) := by
  have hr : |(shrink d w).re| ≤ M := by
    rw [shrink, smul_re, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (scpos _ _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
      (show 1 ≤ scale d w from le_max_left _ _))).trans hz
  have hn : ‖shrink d w‖ ≤ M+2*d :=
    (norm_le_abs_re_add_abs_im _).trans (add_le_add hr (sh_in hd w).le)
  have e : shrink d w - shrink d z = (scale d z)⁻¹ •
      ((w-z) + (scale d z - scale d w) • shrink d w) := by
    rw [sub_smul, show scale d w • shrink d w = w from smul_inv_smul₀ (scpos _ _).ne' _,
      show w - z + (scale d z • shrink d w - w) = scale d z • shrink d w - z by abel,
      smul_sub, inv_smul_smul₀ (scpos _ _).ne']
    rfl
  rw [e, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (scpos _ _)).le]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (scpos _ _)).le
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul (scdiff hd h) hn (norm_nonneg _) (by positivity)

private structure Motion (a : ℝ) where
  F : ℝ × ℂ → ℂ
  cont : Continuous F
  inj : ∀ t, Function.Injective (fun z => F (t,z))
  init : ∀ z, F (a,z) = z

variable {a : ℝ}

private lemma stable {f : ℂ → ℂ} (hi : Function.Injective f) {U : Set ℂ}
    (hf : ∀ z, z ∉ U → f z = z) : MapsTo f U U := by
  intro z hz
  by_contra hn
  exact hn ((hi (hf _ hn)).symm ▸ hz)

private def compactify (d : ℝ) (P : Motion a) (p : ℝ × ℂ) :=
  if |p.2.im| < 2*d then shrink d (P.F (p.1, expand d p.2)) else p.2

private lemma cf_inj (hd : 0 < d) (P : Motion a) (t : ℝ) :
    Function.Injective (fun z => compactify d P (t,z)) := by
  intro z w h
  dsimp only [compactify] at h
  split_ifs at h with hz hw hw
  · have h' := congrArg (expand d) h
    rw [undo hd, undo hd] at h'
    exact (redo hd hz).symm.trans ((congrArg (shrink d) (P.inj t h')).trans (redo hd hw))
  · exact (hw (h ▸ sh_in hd _)).elim
  · exact (hz (h.symm ▸ sh_in hd _)).elim
  · exact h

private lemma cf_bound (hd : 0 < d) (P : Motion a)
    (hs : ∀ t z, M ≤ |z.re| → P.F (t,z) = z)
    (hb : ∀ t z, ‖P.F (t,z) - z‖ ≤ 1) (hm : 0 < M) (p : ℝ × ℂ) :
    ‖compactify d P p - p.2‖ ≤ max 0 (weight d p.2) * (1 + 1/(2*d)*(M+2*d)) := by
  have hn : 0 ≤ max 0 (weight d p.2) * (1 + 1/(2*d)*(M+2*d)) := by positivity
  unfold compactify
  split_ifs with h
  · let z := expand d p.2
    have he : shrink d z = p.2 := redo hd h
    by_cases hz : M ≤ |z.re|
    · rw [hs _ _ hz, he, sub_self, norm_zero]; exact hn
    have hw : |(P.F (p.1,z)).re| < M :=
      stable (P.inj p.1) (U := {x | |x.re| < M})
        (fun x hx => hs p.1 x (not_lt.mp hx)) (show z ∈ _ from lt_of_not_ge hz)
    have e := sh_bound hd (hb p.1 z) hw.le
    rw [← wt hd, he] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · rw [sub_self, norm_zero]; exact hn

private lemma cf_cont (hd : 0 < d) (P : Motion a)
    (hs : ∀ t z, M ≤ |z.re| → P.F (t,z) = z)
    (hb : ∀ t z, ‖P.F (t,z) - z‖ ≤ 1) (hm : 0 < M) :
    Continuous (compactify d P) := by
  have cw : Continuous (fun p : ℝ × ℂ => weight d p.2) := by unfold weight; fun_prop
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : |p.2.im| < 2*d
  · have hw : 0 < weight d p.2 := lt_min one_pos (sub_pos.mpr ((div_lt_iff₀ hd).mpr h))
    have ce : ContinuousAt (fun q : ℝ × ℂ => expand d q.2) p :=
      (cw.continuousAt.inv₀ hw.ne').smul continuousAt_snd
    apply ((csh d).continuousAt.comp (P.cont.continuousAt.comp
      (continuousAt_fst.prodMk ce))).congr_of_eventuallyEq
    filter_upwards [(show Continuous (fun q : ℝ × ℂ => |q.2.im|) by fun_prop).continuousAt
      (gt_mem_nhds h)] with q hq
    exact if_pos hq
  have hw : max 0 (weight d p.2) = 0 := max_eq_left ((min_le_right _ _).trans
    (sub_nonpos.mpr ((le_div_iff₀ hd).mpr (le_of_not_gt h))))
  have ct := (((continuous_const (y := (0:ℝ))).max cw).mul (continuous_const
    (y := 1 + 1/(2*d)*(M+2*d)))).tendsto p
  have ct' : Tendsto (fun q : ℝ × ℂ => max 0 (weight d q.2) * (1 + 1/(2*d)*(M+2*d)))
      (𝓝 p) (𝓝 0) := by
    change Tendsto _ _ (𝓝 (max 0 (weight d p.2) * (1 + 1/(2*d)*(M+2*d)))) at ct
    rw [hw, zero_mul] at ct
    exact ct
  have hl : Tendsto (fun q => compactify d P q - q.2) (𝓝 p) (𝓝 0) :=
    squeeze_zero_norm (cf_bound hd P hs hb hm) ct'
  have ha := hl.add (continuous_snd.tendsto p)
  rw [ContinuousAt, show compactify d P p = p.2 from if_neg h]
  simpa only [sub_add_cancel, zero_add] using ha

private lemma support_cf (hd : 0 < d) (P : Motion a)
    (hs : ∀ t z, M ≤ |z.re| → P.F (t,z) = z) (t : ℝ) (z : ℂ)
    (hz : ¬ (|z.re| < M ∧ |z.im| < 2*d)) : compactify d P (t,z) = z := by
  dsimp only [compactify]
  split_ifs with h
  · have hw : 0 < weight d z := lt_min one_pos (sub_pos.mpr ((div_lt_iff₀ hd).mpr h))
    have hle : M ≤ |(expand d z).re| := by
      rw [expand, smul_re, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hw)]
      exact (le_of_not_gt (fun e => hz ⟨e,h⟩)).trans
        (le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ hw).mpr (min_le_left _ _)))
    rw [hs _ _ hle, redo hd h]
  rfl

private lemma tube {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {V : Set (ℝ × X)} (hv : ∀ x ∈ K, V ∈ 𝓝 (a,x)) :
    ∀ᶠ t in 𝓝 a, ∀ x ∈ K, (t,x) ∈ V := by
  have h : {a} ×ˢ K ⊆ interior V := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = a := ht
    exact mem_interior_iff_mem_nhds.mpr (hv x hx)
  obtain ⟨U,W,hu,_,ha,hw,he⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior h
  filter_upwards [hu.mem_nhds (ha (mem_singleton a))] with t ht
  exact fun x hx => interior_subset (@he (t,x) ⟨ht,hw hx⟩)

private lemma clamp {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 a, p t) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ t, p (σ t)) ∧ ∀ᶠ t in 𝓝 a, σ t = t := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  let σ := fun t => max (a-ε) (min (a+ε) t)
  refine ⟨σ,by unfold σ; fun_prop,fun t => hsub (mem_closedBall.mpr ?_),?_⟩
  · rw [Real.dist_eq,abs_le]
    have hu : σ t ≤ a+ε := max_le (by linarith) (min_le_left _ _)
    have hl : a-ε ≤ σ t := le_max_left _ _
    constructor <;> linarith
  · filter_upwards [closedBall_mem_nhds a hε] with t ht
    rw [mem_closedBall,Real.dist_eq,abs_le] at ht
    unfold σ
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private structure Chart (K : Set ℂ) where
  f : ℂ → ℂ
  g : ℂ → ℂ
  cf : ContinuousOn f K
  cg : ∀ x ∈ K, ContinuousAt g (f x)
  left : ∀ x ∈ K, g (f x) = x
  right : ∀ x ∈ K, ∀ᶠ y in 𝓝 (f x), f (g y) = y

private lemma transport {K : Set ℂ} (hk : IsCompact K) (C : Chart K) (P : Motion a)
    (hs : ∀ t z, z ∉ interior K → P.F (t,z) = z) :
    ∃ Q : Motion a, (∀ t z, z ∉ C.f '' K → Q.F (t,z) = z) ∧
      ∀ t x, x ∈ K → Q.F (t,C.f x) = C.f (P.F (t,x)) := by
  classical
  let L := C.f '' K
  let F := fun p : ℝ × ℂ => if p.2 ∈ L then C.f (P.F (p.1,C.g p.2)) else p.2
  have fix (t : ℝ) (x : ℂ) (hx : x ∉ L) : F (t,x) = x := if_neg hx
  have eval (t : ℝ) (x : ℂ) (hx : x ∈ K) : F (t,C.f x) = C.f (P.F (t,x)) := by
    dsimp only [F]
    rw [if_pos (show C.f x ∈ L from mem_image_of_mem _ hx), C.left x hx]
  have hm (t : ℝ) : MapsTo (fun x => P.F (t,x)) K K :=
    stable (P.inj t) (fun z hz => hs t z (mt (@interior_subset _ _ K z) hz))
  have im (t : ℝ) {x} (hx : x ∈ L) : F (t,x) ∈ L := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [eval _ _ hz]
    exact mem_image_of_mem _ (hm t hz)
  have inj (t : ℝ) : Function.Injective (fun x => F (t,x)) := by
    intro x y h
    change F (t,x) = F (t,y) at h
    by_cases hx : x ∈ L
    · by_cases hy : y ∈ L
      · obtain ⟨z,hz,rfl⟩ := hx
        obtain ⟨w,hw,rfl⟩ := hy
        rw [eval _ _ hz, eval _ _ hw] at h
        have he := congrArg C.g h
        rw [C.left _ (hm t hz), C.left _ (hm t hw)] at he
        exact congrArg _ (P.inj t he)
      rw [fix _ _ hy] at h
      exact (hy (h ▸ im t hx)).elim
    rw [fix _ _ hx] at h
    by_cases hy : y ∈ L
    · exact (hx (h.symm ▸ im t hy)).elim
    exact h.trans (fix _ _ hy)
  have ini (x : ℂ) : F (a,x) = x := by
    by_cases hx : x ∈ L
    · obtain ⟨z,hz,rfl⟩ := hx
      rw [eval _ _ hz, P.init]
    exact fix _ _ hx
  refine ⟨⟨F,?_,inj,ini⟩,fix,eval⟩
  have cl : IsClosed L := (hk.image_of_continuousOn C.cf).isClosed
  have cg : ContinuousOn C.g L := by
    rintro _ ⟨x,hx,rfl⟩
    exact (C.cg x hx).continuousWithinAt
  have ci : ContinuousOn F (univ ×ˢ L) := by
    refine (C.cf.comp (P.cont.comp_continuousOn
      (continuousOn_fst.prodMk (cg.comp continuousOn_snd (fun _ h => h.2)))) ?_).congr
        (fun z hz => if_pos hz.2)
    rintro ⟨t,_⟩ ⟨_,x,hx,rfl⟩
    change P.F (t,C.g (C.f x)) ∈ K
    rw [C.left _ hx]
    exact hm t hx
  have co : ContinuousOn F (univ ×ˢ (interior L)ᶜ) := by
    apply continuous_snd.continuousOn.congr
    rintro ⟨t,y⟩ ⟨_,hy⟩
    by_cases e : y ∈ L
    · obtain ⟨x,hx,rfl⟩ := e
      have hn : x ∉ interior K := by
        intro h
        apply hy
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [C.right x hx, (C.cg x hx) (show K ∈ 𝓝 (C.g (C.f x)) by rw [C.left x hx]; exact mem_interior_iff_mem_nhds.mp h)] with z he hz
        exact ⟨_,hz,he⟩
      exact (eval t _ hx).trans (congrArg _ (hs t _ hn))
    exact fix _ _ e
  rw [← continuousOn_univ]
  apply (ci.union_of_isClosed co (isClosed_univ.prod cl)
    (isClosed_univ.prod isOpen_interior.isClosed_compl)).mono
  intro z _
  by_cases h : z.2 ∈ L
  · exact .inl ⟨trivial,h⟩
  exact .inr ⟨trivial,fun e => h (interior_subset e)⟩

private lemma logarithmic (P : Motion a) {L : Set ℂ} (hl : IsCompact L) (h0 : 0 ∉ L)
    (hf : ∀ t z, z ∉ L → P.F (t,z) = z) :
    ∃ (M : ℝ) (D : ℝ × ℂ → ℂ), 0 < M ∧ Continuous D ∧
      (∀ t z, M ≤ |z.re| → D (t,z) = 0) ∧ (∀ z, D (a,z) = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 a, ∀ z, ‖D (t,z)‖ < ε) ∧
      (∀ t, Function.Injective (fun z => z + D (t,z))) ∧
      ∀ᶠ t in 𝓝 a, ∀ z, exp (z + D (t,z)) = P.F (t, exp z) := by
  let R := fun p : ℝ × ℂ => if p.2 = 0 then 1 else P.F p / p.2
  have ro (t : ℝ) (z : ℂ) (hz : z ∉ L) : R (t,z) = 1 := by
    dsimp only [R]
    split_ifs with h
    · rfl
    rw [hf _ _ hz, div_self h]
  have ra (z) : R (a,z) = 1 := by
    dsimp only [R]
    split_ifs with h
    · rfl
    rw [P.init, div_self h]
  have cr : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases h : p.2 = 0
    · apply (continuousAt_const (y := (1:ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt
        (hl.isClosed.isOpen_compl.mem_nhds (show p.2 ∈ Lᶜ by rw [h]; exact h0))] with q hq
      exact ro _ _ hq
    apply (P.cont.continuousAt.div continuousAt_snd h).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (isOpen_ne.mem_nhds h)] with q hq
    exact if_neg hq
  have good : ∀ᶠ t in 𝓝 a, ∀ z, R (t,z) ∈ slitPlane := by
    have ht := tube (a := a) hl (V := R ⁻¹' slitPlane) (fun x _ =>
      (isOpen_slitPlane.preimage cr).mem_nhds (by simp [ra]))
    filter_upwards [ht] with t h
    intro z
    by_cases hz : z ∈ L
    · exact h z hz
    simp [ro t z hz]
  obtain ⟨σ,cσ,hσ,eσ⟩ := clamp good
  let B := fun p : ℝ × ℂ => log (R (σ p.1,p.2))
  have cb : Continuous B := (cr.comp ((cσ.comp continuous_fst).prodMk continuous_snd)).clog
    (fun p => hσ _ _)
  have ba (z) : B (a,z) = 0 := by simp [B,eσ.self_of_nhds,ra]
  have bo (t z) (hz : z ∉ L) : B (t,z) = 0 := by simp [B,ro _ _ hz]
  have ex (t z) : exp (z + B (t,exp z)) = P.F (σ t,exp z) := by
    rw [exp_add, show exp (B (t,exp z)) = R (σ t,exp z) from
      exp_log (slitPlane_ne_zero (hσ _ _))]
    simp [R, exp_ne_zero, mul_div_cancel₀]
  obtain ⟨m,hm⟩ := hl.bddAbove_image (f := fun z => |Real.log ‖z‖|)
    ((continuousOn_id.norm.log (fun z hz => norm_ne_zero_iff.mpr
      (show z ≠ 0 from fun e => h0 (e ▸ hz)))).abs)
  refine ⟨|m|+1,fun p => B (p.1,exp p.2),by positivity,
    cb.comp (continuous_fst.prodMk (continuous_exp.comp continuous_snd)),?_,fun _ => ba _,?_,?_,?_⟩
  · intro t z hz
    apply bo
    intro he
    have h : |Real.log ‖exp z‖| ≤ m := hm (mem_image_of_mem _ he)
    rw [norm_exp,Real.log_exp] at h
    linarith [le_abs_self m]
  · intro ε hε
    have ht := tube (a := a) hl (V := {p | ‖B p‖ < ε}) (fun x _ =>
      (isOpen_lt cb.norm continuous_const).mem_nhds (by simpa only [mem_ofPred_eq,ba,norm_zero] using hε))
    filter_upwards [ht] with t ht'
    intro z
    by_cases hz : exp z ∈ L
    · exact ht' _ hz
    simpa only [bo _ _ hz,norm_zero] using hε
  · intro t z w h
    have he := congrArg exp h
    dsimp only at he h
    rw [ex,ex] at he
    rw [P.inj _ he] at h
    exact add_right_cancel h
  · filter_upwards [eσ] with t ht
    intro z
    simpa only [ht] using ex t z

private def box (M d : ℝ) := {z : ℂ | |z.re| ≤ M ∧ |z.im| ≤ 2*d}

private lemma box_compact (M d : ℝ) : IsCompact (box M d) := by
  apply (isCompact_closedBall (0:ℂ) (M+2*d)).of_isClosed_subset
  · exact (isClosed_le continuous_re.abs continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const)
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add hz.1 hz.2)

private lemma box_inside (M : ℝ) {U : Set ℂ} (hu : IsOpen U)
    (hp : ∀ x : ℝ, exp (x : ℂ) ∈ U) :
    ∃ d : ℝ, 0 < d ∧ 2*d < π ∧ ∀ z ∈ box M d, exp z ∈ U ∩ slitPlane := by
  let g := fun p : ℝ × ℝ => exp ((p.2 : ℂ) + p.1 * I)
  have hv : IsOpen (g ⁻¹' (U ∩ slitPlane)) := (hu.inter isOpen_slitPlane).preimage
    (by unfold g; fun_prop)
  have ht := tube (a := 0) (isCompact_Icc (a := -M) (b := M))
    (V := g ⁻¹' (U ∩ slitPlane)) (fun x _ => hv.mem_nhds (by
      simp only [mem_preimage,g,ofReal_zero,zero_mul,add_zero]
      refine ⟨hp x,?_⟩
      rw [← ofReal_exp]
      exact Or.inl (show 0 < ((Real.exp x : ℝ) : ℂ).re from Real.exp_pos x)))
  obtain ⟨ε,hε,h⟩ := nhds_basis_closedBall.mem_iff.mp ht
  refine ⟨min ε π / 4,by positivity,by linarith [min_le_right ε π,Real.pi_pos],?_⟩
  intro z hz
  have hy : z.im ∈ closedBall (0:ℝ) ε := by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    linarith [hz.2,min_le_left ε π]
  have he : g (z.im,z.re) = exp z := by simp [g]
  rw [← he]
  exact h hy z.re (abs_le.mp hz.1)

private lemma log_chart {U : Set ℂ} (C : Chart U)
    (hd : 2*d < π) (he : ∀ z ∈ box M d, exp z ∈ U ∩ slitPlane) :
    ∃ D : Chart (box M d), ∀ z, D.f z = C.f (exp z) := by
  refine ⟨⟨C.f ∘ exp, log ∘ C.g,
    C.cf.comp continuous_exp.continuousOn (fun z hz => (he z hz).1),?_,?_,?_⟩,fun _ => rfl⟩
  · intro z hz
    apply (continuousAt_clog _).comp (C.cg _ (he z hz).1)
    rw [C.left _ (he z hz).1]
    exact (he z hz).2
  · intro z hz
    simp only [Function.comp_apply,C.left _ (he z hz).1]
    exact log_exp (by linarith [(abs_le.mp hz.2).1]) (by linarith [(abs_le.mp hz.2).2])
  · intro z hz
    have h := (he z hz).1
    have ho : C.g (C.f (exp z)) ∈ slitPlane := by rw [C.left _ h]; exact (he z hz).2
    filter_upwards [C.right _ h, (C.cg _ h) (isOpen_slitPlane.mem_nhds ho)] with y hy hm
    simp only [Function.comp_apply,exp_log (slitPlane_ne_zero hm),hy]

private lemma along_ray (P : Motion a) {L : Set ℂ} (hl : IsCompact L) (h0 : 0 ∉ L)
    (hf : ∀ t z, z ∉ L → P.F (t,z) = z)
    {U : Set ℂ} (hu : IsOpen U) (C : Chart U) (hp : ∀ x : ℝ, exp (x : ℂ) ∈ U) :
    ∃ Q : Motion a, (∀ t z, z ∉ C.f '' U → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ x : ℝ, Q.F (t,C.f (exp x)) = C.f (P.F (t, exp x)) := by
  obtain ⟨M,D,hm,cd,hs,hda,hb,hi,he⟩ := logarithmic P hl h0 hf
  obtain ⟨d,hd,hd',hu'⟩ := box_inside M hu hp
  obtain ⟨E,hE⟩ := log_chart C hd' hu'
  obtain ⟨σ,cσ,hσ,eσ⟩ := clamp (hb 1 one_pos)
  let B : Motion a := {
    F := fun p => p.2 + D (σ p.1,p.2)
    cont := continuous_snd.add (cd.comp ((cσ.comp continuous_fst).prodMk continuous_snd))
    inj := fun t => hi (σ t)
    init := fun z => by simp [eσ.self_of_nhds,hda]
  }
  have bs (t z) (hz : M ≤ |z.re|) : B.F (t,z) = z := by simp [B,hs _ _ hz]
  have bb (t z) : ‖B.F (t,z) - z‖ ≤ 1 := by simpa [B] using (hσ t z).le
  let G : Motion a := {
    F := compactify d B
    cont := cf_cont hd B bs bb hm
    inj := cf_inj hd B
    init := fun z => by
      dsimp only [compactify]
      split_ifs with h
      · rw [B.init,redo hd h]
      rfl
  }
  have gs (t z) (hz : z ∉ interior (box M d)) : G.F (t,z) = z := by
    apply support_cf hd B bs
    intro h
    exact hz (mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (((isOpen_lt continuous_re.abs continuous_const).inter
        (isOpen_lt continuous_im.abs continuous_const)).mem_nhds h)
          (fun _ he => ⟨he.1.le,he.2.le⟩)))
  obtain ⟨Q,hq,eq⟩ := transport (box_compact _ _) E G gs
  refine ⟨Q,fun t z hz => hq t z ?_,?_⟩
  · rintro ⟨w,hw,rfl⟩
    exact hz ⟨exp w,(hu' _ hw).1,(hE w).symm⟩
  filter_upwards [eσ,he,hb d hd] with t ht et bt
  intro x
  rw [← et]
  by_cases hx : |x| ≤ M
  · have hk : (x : ℂ) ∈ box M d := ⟨hx,by simp; positivity⟩
    have hi' : |(x : ℂ).im| < 2*d := by simp; positivity
    have ex : expand d x = (x : ℂ) := by
      simpa only [flat hd (show |(x : ℂ).im| ≤ d by simpa using hd.le)] using undo hd x
    have eg : G.F (t,x) = (x : ℂ) + D (t,x) := by
      change compactify d B (t,x) = _
      dsimp only [compactify]
      rw [if_pos hi',ex]
      change shrink d ((x : ℂ) + D (σ t,x)) = _
      rw [ht, flat hd (by simpa using (abs_im_le_norm (D (t,x))).trans (bt x).le)]
    rw [← hE, eq t _ hk, eg, hE]
  · rw [hs t x (le_of_not_ge hx),add_zero,hq]
    rintro ⟨z,hz,e⟩
    rw [hE] at e
    have hh := congrArg C.g e
    rw [C.left _ (hu' _ hz).1,C.left _ (hp x)] at hh
    have hh' := congrArg norm hh
    rw [norm_exp,norm_exp,ofReal_re,Real.exp_eq_exp] at hh'
    exact hx (hh' ▸ hz.1)

private def mob (A B v z : ℂ) := A + v / (z-B)

private lemma mob_ne {A B v z : ℂ} (hv : v ≠ 0) (hz : z ≠ B) : mob A B v z ≠ A :=
  fun e => div_ne_zero hv (sub_ne_zero.mpr hz) (add_eq_left.mp e)

private lemma mob_cancel {A B v z : ℂ} (hv : v ≠ 0) (_hz : z ≠ B) :
    mob B A v (mob A B v z) = z := by
  rw [mob,mob,add_sub_cancel_left,div_div_cancel₀ hv,add_sub_cancel]

private lemma mob_cont {A B v z : ℂ} (hz : z ≠ B) : ContinuousAt (mob A B v) z :=
  continuousAt_const.add (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr hz))

private def mobChart {K : Set ℂ} (A B v : ℂ) (hv : v ≠ 0) (hb : B ∉ K) : Chart K where
  f := mob A B v
  g := mob B A v
  cf := fun _ hz => (mob_cont (ne_of_mem_of_not_mem hz hb)).continuousWithinAt
  cg := fun _ hz => mob_cont (mob_ne hv (ne_of_mem_of_not_mem hz hb))
  left := fun _ hz => mob_cancel hv (ne_of_mem_of_not_mem hz hb)
  right := by
    intro x hx
    filter_upwards [isOpen_ne.mem_nhds (mob_ne (A := A) hv (ne_of_mem_of_not_mem hx hb))]
      with y hy
    exact mob_cancel hv hy

private lemma local_ray (P : Motion a) {K U : Set ℂ} (hk : IsCompact K)
    (hf : ∀ t z, z ∉ interior K → P.F (t,z) = z)
    (hu : IsOpen U) (A B v : ℂ) (hv : v ≠ 0) (ha : A ∉ K)
    (hn : ∀ z ∈ K, mob B A v z ≠ 0)
    (hp : ∀ x : ℝ, exp x ≠ B ∧ mob A B v (exp x) ∈ U) :
    ∃ Q : Motion a, (∀ t z, z ∉ U → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ x : ℝ, Q.F (t,mob A B v (exp x)) = P.F (t,mob A B v (exp x)) := by
  let C := mobChart B A v hv ha
  obtain ⟨R,hr,er⟩ := transport hk C P hf
  let V := {z | z ≠ B ∧ mob A B v z ∈ U}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    exact fun z hz => inter_mem (isOpen_ne.mem_nhds hz.1) ((mob_cont hz.1) (hu.mem_nhds hz.2))
  let D := mobChart (K := V) A B v hv (fun h => h.1 rfl)
  have h0 : 0 ∉ C.f '' K := by
    rintro ⟨z,hz,h⟩
    exact hn z hz h
  obtain ⟨Q,hq,eq⟩ := along_ray R (hk.image_of_continuousOn C.cf) h0 hr hV D hp
  refine ⟨Q,fun t z hz => hq t z (by rintro ⟨w,hw,rfl⟩; exact hz hw.2),?_⟩
  filter_upwards [eq] with t ht
  intro x
  let z := mob A B v (exp x)
  refine (ht x).trans ?_
  by_cases hz : z ∈ K
  · have h : C.f z = exp x := mob_cancel hv (hp x).1
    have e := er t z hz
    rw [h] at e
    have hm := stable (P.inj t) (U := K) (fun w hw => hf t w
      (fun h' => hw (interior_subset h'))) hz
    rw [e]
    exact C.left _ hm
  have ho : exp x ∉ C.f '' K := by
    rintro ⟨w,hw,e⟩
    apply hz
    change D.f (exp x) ∈ K
    rw [← e,show D.f (C.f w) = w from C.left _ hw]
    exact hw
  rw [hr _ _ ho,hf _ _ (fun h => hz (interior_subset h))]
  rfl

private def line (p v : ℂ) (x : ℝ) := p + v / (x + I)

private lemma x_ne (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

private lemma line_cont (p v : ℂ) : Continuous (line p v) :=
  continuous_const.add (continuous_const.div (continuous_ofReal.add continuous_const) x_ne)

private lemma line_ne (p : ℂ) {v : ℂ} (hv : v ≠ 0) (x : ℝ) : line p v x ≠ p :=
  fun e => div_ne_zero hv (x_ne _) (add_eq_left.mp e)

private def coord (p v z : ℂ) := (v / (z-p)).re

private lemma coord_cont {p z : ℂ} (v : ℂ) (hz : z ≠ p) : ContinuousAt (coord p v) z :=
  continuous_re.continuousAt.comp ((continuousAt_const (y := v)).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz))

private lemma coord_line (p : ℂ) {v : ℂ} (hv : v ≠ 0) (x : ℝ) :
    coord p v (line p v x) = x := by
  simp [coord,line,div_div_cancel₀ hv]

private lemma circle_line {p c : ℂ} {s : ℝ} (h : p ∈ sphere c s) (z : ℂ)
    (hz : z ∈ sphere c s) (hne : z ≠ p) :
    line p (2*I*(c-p)) (coord p (2*I*(c-p)) z) = z := by
  let w := z-p
  let u := c-p
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hn : ‖w-u‖ = ‖u‖ := by
    dsimp only [w,u]
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, dist_comm c p,
      mem_sphere.mp h,mem_sphere.mp hz]
  have hh : normSq (w-u) = normSq u := by rw [normSq_eq_norm_sq,normSq_eq_norm_sq,hn]
  have hi : (2*I*u/w).im = 1 := by
    rw [div_im, ← sub_div, div_eq_iff (show normSq w ≠ 0 by rw [normSq_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hw))]
    simp only [normSq_apply,sub_re,sub_im,mul_re,mul_im,I_re,I_im,Complex.re_ofNat,Complex.im_ofNat] at hh ⊢
    linarith
  have e : (coord p (2*I*u) z : ℂ) + I = 2*I*u/w := by
    apply Complex.ext
    · simp [coord,w]
    · simp [hi]
  have hv : 2*I*u ≠ 0 := by
    intro hv
    simp [hv] at hi
  unfold line
  change p + 2*I*u / ((coord p (2*I*u) z : ℂ) + I) = z
  rw [e,div_div_cancel₀ hv]
  exact add_sub_cancel _ _

private lemma ray_parameters (p : ℂ) {v : ℂ} (hv : v ≠ 0) {l u : ℝ} (h : l < u) :
    ∃ B b : ℂ, b ≠ 0 ∧ mob (line p v u) B b 0 = line p v l ∧
      (∀ x : ℝ, exp x ≠ B ∧ mob (line p v u) B b (exp x) ∈ line p v '' Ioo l u) ∧
      ∀ y ∈ Ioo l u, ∃ x : ℝ, mob (line p v u) B b (exp x) = line p v y := by
  let B := -((l : ℂ) + I) / (u + I)
  let b := v * ((u : ℂ) - l) / (u + I)^2
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero hv (sub_ne_zero.mpr
    (fun e => h.ne' (ofReal_injective e)))) (pow_ne_zero _ (x_ne _))
  have form (t : ℝ) (ht : 0 ≤ t) :
      (t : ℂ) ≠ B ∧ mob (line p v u) B b t = line p v ((l+u*t)/(1+t)) := by
    have ht' : 0 < 1+t := by linarith
    have hn : (1:ℂ) + t ≠ 0 := by exact_mod_cast ht'.ne'
    have den : (l:ℂ)+I + (u+I)*t ≠ 0 := by
      intro e
      have hi := congrArg Complex.im e
      simp at hi
      linarith
    have he : (t:ℂ)-B = ((l:ℂ)+I + (u+I)*t)/(u+I) := by
      unfold B
      field_simp [x_ne]
      ring
    refine ⟨sub_ne_zero.mp (he.symm ▸ div_ne_zero den (x_ne _)),?_⟩
    rw [mob,he,line,line]
    push_cast
    rw [show ((l:ℂ)+u*t)/(1+t)+I = ((l:ℂ)+I + (u+I)*t)/(1+t) by
      field_simp
      ring]
    unfold b
    field_simp [x_ne]
    ring
  refine ⟨B,b,hb,by simpa using (form 0 le_rfl).2,?_,?_⟩
  · intro x
    rw [← ofReal_exp]
    have ht := Real.exp_pos x
    obtain ⟨e,g⟩ := form _ ht.le
    refine ⟨e,_,⟨(lt_div_iff₀ (by positivity : 0 < 1 + Real.exp x)).mpr ?_,
      (div_lt_iff₀ (by positivity : 0 < 1 + Real.exp x)).mpr ?_⟩,g.symm⟩
    · nlinarith
    · linarith
  · intro y hy
    let t := (y-l)/(u-y)
    have ht : 0 < t := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
    refine ⟨Real.log t,?_⟩
    rw [← ofReal_exp,Real.exp_log ht,(form t ht.le).2]
    congr 1
    apply (div_eq_iff (by positivity : 1+t ≠ 0)).mpr
    have he : t*(u-y) = y-l := div_mul_cancel₀ _ (sub_pos.mpr hy.2).ne'
    linarith

private lemma line_circle {p c : ℂ} {s : ℝ} (h : p ∈ sphere c s) (x : ℝ) :
    line p (2*I*(c-p)) x ∈ sphere c s := by
  have e : line p (2*I*(c-p)) x - c = (I-x)/(x+I)*(c-p) := by
    unfold line
    field_simp [x_ne]
    ring
  have ee : ‖I-x‖ = ‖(x:ℂ)+I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    simp [normSq_apply]
  rw [mem_sphere,dist_eq_norm,e,norm_mul,norm_div,ee,div_self (norm_ne_zero_iff.mpr
    (x_ne x)),one_mul,← dist_eq_norm,dist_comm]
  exact mem_sphere.mp h

/-- The compact moving set in one component fits between stationary endpoints. -/
private lemma interval_room {A W : Set ℝ} (hk : IsCompact A) (hw : IsOpen W)
    (ha : A ⊆ W) {x : ℝ} (hx : x ∈ A) :
    ∃ l u : ℝ, l < u ∧ l ∉ A ∧ u ∉ A ∧ Ioo l u ⊆ connectedComponentIn W x ∧
      A ∩ connectedComponentIn W x ⊆ Ioo l u := by
  let C := connectedComponentIn W x
  have hc : IsOpen C := hw.connectedComponentIn
  have hn : (A ∩ C).Nonempty := ⟨x,hx,mem_connectedComponentIn (ha hx)⟩
  have hkc : IsCompact (A ∩ C) := by
    have he : A ∩ C = A ∩ closure C := by
      refine Subset.antisymm (inter_subset_inter_right _ subset_closure) ?_
      rintro y ⟨hy,hc'⟩
      obtain ⟨z,hz,hzy⟩ := mem_closure_iff.mp hc' (connectedComponentIn W y)
        hw.connectedComponentIn (mem_connectedComponentIn (ha hy))
      have e : connectedComponentIn W y = C :=
        (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzy).symm
      exact ⟨hy,e ▸ mem_connectedComponentIn (ha hy)⟩
    rw [he]
    exact hk.inter_right isClosed_closure
  obtain ⟨m,hm,hle⟩ := hkc.exists_isMinOn hn continuousOn_id
  obtain ⟨n,hn',hge⟩ := hkc.exists_isMaxOn hn continuousOn_id
  obtain ⟨l,_,hl,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.mem_nhds hm.2)
  obtain ⟨_,u,hu,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.mem_nhds hn'.2)
  obtain ⟨l',hll,hlm⟩ := exists_between hl.1
  obtain ⟨u',hnu,huu⟩ := exists_between hu.2
  have hl' : l' ∈ C := hs ⟨hll,hlm.trans hl.2⟩
  have hu' : u' ∈ C := ht ⟨hu.1.trans hnu,huu⟩
  have hmn : m ≤ n := hle hn'
  refine ⟨l',u',hlm.trans (hmn.trans_lt hnu),fun h => hlm.not_ge (hle ⟨h,hl'⟩),
    fun h => hnu.not_ge (hge ⟨h,hu'⟩),?_,fun z hz =>
      ⟨hlm.trans_le (hle hz), lt_of_le_of_lt (hge hz) hnu⟩⟩
  exact Ioo_subset_Icc_self.trans (isPreconnected_connectedComponentIn.ordConnected.out hl' hu')

private def region (p v : ℂ) (U : Set ℂ) (T : Set ℝ) :=
  {z | z ∈ U ∧ z ≠ p ∧ coord p v z ∈ T}

private lemma region_open (p v : ℂ) {U : Set ℂ} {T : Set ℝ}
    (hu : IsOpen U) (ht : IsOpen T) : IsOpen (region p v U T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (hu.mem_nhds hz.1) (inter_mem (isOpen_ne.mem_nhds hz.2.1)
    ((coord_cont v hz.2.1) (ht.mem_nhds hz.2.2)))

private lemma one_sector (P : Motion a) {K U : Set ℂ} (hk : IsCompact K)
    (hf : ∀ t z, z ∉ interior K → P.F (t,z) = z)
    (hu : IsOpen U) (p : ℂ) {v : ℂ} (hv : v ≠ 0)
    (ha : line p v ⁻¹' K ⊆ line p v ⁻¹' U) (hpk : p ∉ K)
    {x : ℝ} (hx : line p v x ∈ K) :
    let T := connectedComponentIn (line p v ⁻¹' U) x
    ∃ Q : Motion a, (∀ t z, z ∉ region p v U T → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ y ∈ T, Q.F (t,line p v y) = P.F (t,line p v y) := by
  let T := connectedComponentIn (line p v ⁻¹' U) x
  have hw := hu.preimage (line_cont p v)
  have hc : IsCompact (line p v ⁻¹' K) := by
    apply (hk.image_of_continuousOn (f := coord p v) (fun z hz =>
      (coord_cont v (ne_of_mem_of_not_mem hz hpk)).continuousWithinAt)).of_isClosed_subset
      (hk.isClosed.preimage (line_cont p v))
    exact fun y hy => ⟨_,hy,coord_line p hv y⟩
  obtain ⟨l,u,hlu,hl,hur,hs,he⟩ := interval_room hc hw ha (x := x) hx
  obtain ⟨B,b,hb,hz,hi,ho⟩ := ray_parameters p hv hlu
  have hn (z) (hzk : z ∈ K) : mob B (line p v u) b z ≠ 0 := by
    intro h
    have e := mob_cancel (A := B) hb (show z ≠ line p v u from ne_of_mem_of_not_mem hzk hur)
    rw [h,hz] at e
    exact hl (show line p v l ∈ K by rwa [e])
  let V := region p v U T
  -- Restrict the support to the open arc, including in the transverse direction.
  let W := region p v U (Ioo l u)
  have hi' (r : ℝ) : exp r ≠ B ∧ mob (line p v u) B b (exp r) ∈ W := by
    obtain ⟨h,y,hy,e⟩ := hi r
    rw [← e]
    exact ⟨h,connectedComponentIn_subset (line p v ⁻¹' U) x (hs hy),line_ne p hv y,
      by rwa [coord_line p hv]⟩
  obtain ⟨Q,hq,eq⟩ := local_ray P hk hf (region_open p v hu isOpen_Ioo) _ _ _ hb hur hn hi'
  have hsub : W ⊆ V := fun _ h => ⟨h.1,h.2.1,hs h.2.2⟩
  refine ⟨Q,fun t z hz' => hq t z (fun h => hz' (hsub h)),?_⟩
  filter_upwards [eq] with t ht'
  intro y hy
  by_cases h : y ∈ Ioo l u
  · obtain ⟨r,hr⟩ := ho y h
    rw [← hr,ht']
  have hyk : line p v y ∉ K := fun h' => h (he ⟨h',hy⟩)
  rw [hf _ _ (fun h' => hyk (interior_subset h'))]
  exact hq _ _ (fun h' => h (by simpa only [coord_line p hv] using h'.2.2))

private def Motion.mul (P Q : Motion a) : Motion a where
  F := fun p => P.F (p.1,Q.F p)
  cont := P.cont.comp (continuous_fst.prodMk Q.cont)
  inj := fun t => (P.inj t).comp (Q.inj t)
  init := fun z => by rw [Q.init,P.init]

private lemma sectors (P : Motion a) {K U : Set ℂ} (hk : IsCompact K)
    (hf : ∀ t z, z ∉ interior K → P.F (t,z) = z)
    (hu : IsOpen U) (p : ℂ) {v : ℂ} (hv : v ≠ 0)
    (ha : line p v ⁻¹' K ⊆ line p v ⁻¹' U) (hpk : p ∉ K)
    (S : Finset ℝ) (hs : ∀ x ∈ S, line p v x ∈ K) :
    let T := ⋃ x ∈ S, connectedComponentIn (line p v ⁻¹' U) x
    ∃ Q : Motion a, (∀ t z, z ∉ region p v U T → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ y ∈ T, Q.F (t,line p v y) = P.F (t,line p v y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨⟨Prod.snd,continuous_snd,fun _ => Function.injective_id,fun _ => rfl⟩,
      fun _ _ _ => rfl,Eventually.of_forall (by simp)⟩
  | @insert x S _ ih =>
    let W := line p v ⁻¹' U
    let C := connectedComponentIn W x
    let T := ⋃ z ∈ S, connectedComponentIn W z
    obtain ⟨Q,hq,eq⟩ := ih (fun y hy => hs _ (Finset.mem_insert_of_mem hy))
    have e : (⋃ z ∈ insert x S, connectedComponentIn W z) = C ∪ T := by
      simp [C,T]
    change ∃ Q : Motion a, (∀ t z, z ∉ region p v U (⋃ z ∈ insert x S, connectedComponentIn W z) →
      Q.F (t,z) = z) ∧ ∀ᶠ t in 𝓝 a, ∀ y ∈ (⋃ z ∈ insert x S, connectedComponentIn W z),
        Q.F (t,line p v y) = P.F (t,line p v y)
    rw [e]
    by_cases h : C ⊆ T
    · rw [union_eq_self_of_subset_left h]
      exact ⟨Q,hq,eq⟩
    have hd : Disjoint C T := by
      rw [disjoint_left]
      intro y hy ht
      obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp ht
      have ee : C = connectedComponentIn W z :=
        (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyz).symm
      exact h (fun r hr => mem_iUnion₂.mpr ⟨z,hz,ee ▸ hr⟩)
    obtain ⟨R,hr,er⟩ := one_sector P hk hf hu p hv ha hpk (hs _ (Finset.mem_insert_self _ _))
    refine ⟨R.mul Q,?_,?_⟩
    · intro t z hz
      change R.F (t,Q.F (t,z)) = z
      rw [hq _ _ (fun he => hz ⟨he.1,he.2.1,.inr he.2.2⟩)]
      exact hr _ _ (fun he => hz ⟨he.1,he.2.1,.inl he.2.2⟩)
    filter_upwards [eq,er] with t hqt hrt
    intro y hy
    change R.F (t,Q.F (t,line p v y)) = _
    rcases hy with hy|hy
    · rw [hq _ _ (fun he => disjoint_left.mp hd hy
        (by simpa only [coord_line p hv] using he.2.2))]
      exact hrt _ hy
    have hyw : y ∈ W := by
      obtain ⟨z,_,he⟩ := mem_iUnion₂.mp hy
      exact connectedComponentIn_subset _ _ he
    have him : Q.F (t,line p v y) ∈ region p v U T :=
      stable (Q.inj t) (hq t) ⟨hyw,line_ne p hv y,by rwa [coord_line p hv]⟩
    exact (hr _ _ (fun he => disjoint_left.mp hd he.2.2 him.2.2)).trans (hqt y hy)

private lemma cut_pole (P : Motion a) {K U : Set ℂ} (hk : IsCompact K)
    (hf : ∀ t z, z ∉ interior K → P.F (t,z) = z)
    (hu : IsOpen U) {p c : ℂ} {s : ℝ} (hpos : 0 < s)
    (hp : p ∈ sphere c s) (hpk : p ∉ K) (ha : sphere c s ∩ K ⊆ U) :
    ∃ Q : Motion a, (∀ t z, z ∉ U → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ z ∈ sphere c s, Q.F (t,z) = P.F (t,z) := by
  let v := 2*I*(c-p)
  have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (sub_ne_zero.mpr
    (dist_pos.mp (by rw [dist_comm,mem_sphere.mp hp]; exact hpos)))
  let W := line p v ⁻¹' U
  let A := line p v ⁻¹' K
  have hw : IsOpen W := hu.preimage (line_cont p v)
  have hc : IsCompact A := by
    apply (hk.image_of_continuousOn (f := coord p v) (fun z hz =>
      (coord_cont v (ne_of_mem_of_not_mem hz hpk)).continuousWithinAt)).of_isClosed_subset
      (hk.isClosed.preimage (line_cont p v))
    exact fun y hy => ⟨_,hy,coord_line p hv y⟩
  have hs : A ⊆ W := fun x hx => ha ⟨line_circle hp x,hx⟩
  have cov : A ⊆ ⋃ x ∈ A, connectedComponentIn W x :=
    fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_connectedComponentIn (hs hx)⟩
  obtain ⟨S,sub,fin,h⟩ := hc.elim_finite_subcover_image (fun _ _ => hw.connectedComponentIn) cov
  obtain ⟨Q,hq,eq⟩ := sectors P hk hf hu p hv hs hpk fin.toFinset
    (fun _ hx => sub (fin.mem_toFinset.mp hx))
  refine ⟨Q,fun t z hz => hq _ _ (fun he => hz he.1),?_⟩
  filter_upwards [eq] with t ht
  intro z hz
  by_cases e : z = p
  · subst z
    exact (hq t p (fun he => he.2.1 rfl)).trans
      (hf _ _ (fun he => hpk (interior_subset he))).symm
  have hz' : line p v (coord p v z) = z := circle_line hp z hz e
  by_cases hy : coord p v z ∈ ⋃ x ∈ fin.toFinset, connectedComponentIn W x
  · simpa only [hz'] using ht _ hy
  have hn : z ∉ K := by
    intro he
    have hh : coord p v z ∈ A := show line p v (coord p v z) ∈ K by rwa [hz']
    obtain ⟨x,hx,he'⟩ := mem_iUnion₂.mp (h hh)
    exact hy (mem_iUnion₂.mpr ⟨x,fin.mem_toFinset.mpr hx,he'⟩)
  exact (hq _ _ (fun he => hy he.2.2)).trans (hf _ _ (fun he => hn (interior_subset he))).symm

private def radius (R k x : ℝ) := x + k * (max R x - R)

private def stretch (c : ℂ) (R k : ℝ) (z : ℂ) :=
  c + (radius R k (max R (dist z c)) / max R (dist z c)) • (z - c)

private lemma st_cont (c : ℂ) {R : ℝ} (hr : 0 < R) (k : ℝ) :
    Continuous (stretch c R k) := by
  unfold stretch radius
  exact continuous_const.add ((Continuous.div (by fun_prop) (by fun_prop)
    (fun z => (hr.trans_le (le_max_left R (dist z c))).ne')).smul
      (continuous_id.sub continuous_const))

private lemma st_fixed {c z : ℂ} {R : ℝ} (hr : 0 < R) (k : ℝ)
    (h : dist z c ≤ R) : stretch c R k z = z := by
  rw [stretch,max_eq_left h,radius,max_self,sub_self,mul_zero,add_zero,div_self hr.ne',
    one_smul,add_sub_cancel]

private lemma st_rad {c z : ℂ} {R k : ℝ} (hr : 0 < R) (hk : 0 < 1+k)
    (h : R ≤ dist z c) :
    R ≤ dist (stretch c R k z) c ∧ dist (stretch c R k z) c = radius R k (dist z c) := by
  have hb : R ≤ radius R k (dist z c) := by
    rw [radius,max_eq_right h]
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr h)]
  have hd := hr.trans_le h
  have he : dist (stretch c R k z) c = radius R k (dist z c) := by
    rw [stretch,max_eq_right h,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (div_pos (hr.trans_le hb) hd).le,← dist_eq_norm,div_mul_cancel₀ _ hd.ne']
  exact ⟨he.symm ▸ hb,he⟩

private lemma st_cancel {R k l : ℝ} (hr : 0 < R) (hk : 0 < 1+k)
    (hl : (1+l)*(1+k) = 1) (c z : ℂ) :
    stretch c R l (stretch c R k z) = z := by
  rcases le_total (dist z c) R with hx|hx
  · rw [st_fixed hr _ hx,st_fixed hr _ hx]
  obtain ⟨hh,e⟩ := st_rad hr hk hx
  have hrad : radius R l (radius R k (dist z c)) = dist z c := by
    have he : R ≤ radius R k (dist z c) := hh.trans_eq e
    rw [radius,max_eq_right he,radius,max_eq_right hx]
    linarith [congrArg (fun a : ℝ => a*(dist z c - R)) hl]
  have hp : 0 < radius R k (dist z c) := hr.trans_le (hh.trans_eq e)
  rw [stretch,max_eq_right hh,e,hrad,stretch,max_eq_right hx,add_sub_cancel_left,smul_smul,
    div_mul_div_cancel₀ hp.ne',div_self (hr.trans_le hx).ne',one_smul,add_sub_cancel]

/-- Without a protected patch, conjugate by a radial stretch outside an inner collar. -/
private lemma radial_cut (P : Motion a) (c : ℂ) {s u r : ℝ} (hs : 0 < s) (hu : s < u)
    (hf : ∀ t z, z ∉ ball c r → P.F (t,z) = z) :
    ∃ Q : Motion a, (∀ t z, z ∈ sphere c u → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ z ∈ sphere c s, Q.F (t,z) = P.F (t,z) := by
  let R := (s+u)/2
  have hr : 0 < R := by unfold R; linarith
  have hsr : s < R := by unfold R; linarith
  have hru : R < u := by unfold R; linarith
  let k := |r| / (u-R)
  let l := (1+k)⁻¹ - 1
  have hk : 0 < 1+k := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (abs_nonneg _) (sub_nonneg.mpr hru.le))
  have he : 1+l = (1+k)⁻¹ := by unfold l; ring
  have hl : (1+l)*(1+k) = 1 := by rw [he,inv_mul_cancel₀ hk.ne']
  let F := stretch c R k
  let G := stretch c R l
  have hg : Function.LeftInverse G F := st_cancel hr hk hl c
  have hi : Function.LeftInverse F G := st_cancel hr (he.symm ▸ inv_pos.mpr hk)
    ((mul_comm _ _).trans hl) c
  let Q : Motion a := {
    F := fun p => G (P.F (p.1,F p.2))
    cont := (st_cont c hr l).comp (P.cont.comp
      (continuous_fst.prodMk ((st_cont c hr k).comp continuous_snd)))
    inj := fun t => hi.injective.comp ((P.inj t).comp hg.injective)
    init := by intro z; rw [P.init,hg z]
  }
  refine ⟨Q,?_,?_⟩
  · intro t z hz
    have h := mem_sphere.mp hz
    have e : dist (F z) c = u + |r| := by
      rw [show dist (F z) c = _ from (st_rad hr hk (hru.le.trans_eq h.symm)).2,h,radius,
        max_eq_right hru.le,show k*(u-R) = |r| from div_mul_cancel₀ _ (sub_pos.mpr hru).ne']
    change G (P.F (t,F z)) = z
    rw [hf _ _ (mt mem_ball.mp (by linarith [le_abs_self r])),hg z]
  have ht := tube (a := a) (isCompact_sphere c s) (V := P.F ⁻¹' ball c R)
    (fun z hz => (isOpen_ball.preimage P.cont).mem_nhds (by
      rw [mem_preimage,P.init,mem_ball,mem_sphere.mp hz]; exact hsr))
  filter_upwards [ht] with t ht'
  intro z hz
  change stretch c R l (P.F (t,stretch c R k z)) = _
  rw [st_fixed hr k ((mem_sphere.mp hz).le.trans hsr.le),st_fixed hr l (mem_ball.mp (ht' z hz)).le]

private lemma pole_exists {c y : ℂ} {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hy : dist y c = s+d) :
    ∃ p ∈ sphere c s, dist p y < 3*d := by
  have hp : 0 < s+d := by positivity
  let k := s/(s+d)
  have hk : 0 < k := div_pos hs hp
  have he : k*(s+d) = s := div_mul_cancel₀ _ hp.ne'
  have hl : k < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨c+k • (y-c),?_,?_⟩
  · rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg hk.le,← dist_eq_norm,hy,he]
  rw [dist_comm,dist_eq_norm,show y - (c+k • (y-c)) = (1-k) • (y-c) by module,
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hl.le),← dist_eq_norm,hy]
  linarith

private lemma complex_cut {ι : Type} (S : Finset ι) (Y : ι → ℂ) (P : Motion a)
    (c : ℂ) {s d r : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hy : ∀ i ∈ S, dist (Y i) c = s+d)
    (hf : ∀ t z, z ∉ ball c r → P.F (t,z) = z)
    (hp : ∀ t, ∀ i ∈ S, ∀ z ∈ ball (Y i) (4*d), P.F (t,z) = z) :
    ∃ Q : Motion a, (∀ t z, z ∈ sphere c (s+2*d) → Q.F (t,z) = z) ∧
      (∀ t, ∀ i ∈ S, ∀ z ∈ ball (Y i) (2*d), Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ z ∈ sphere c s, Q.F (t,z) = P.F (t,z) := by
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · obtain ⟨Q,ho,he⟩ := radial_cut P c hs (show s < s+2*d by linarith) hf
    exact ⟨Q,ho,by simp [h],he⟩
  let K := closedBall c (r+1) ∩ ⋂ j ∈ S, (ball (Y j) (3*d))ᶜ
  let U := ball c (s+2*d) ∩ ⋂ j ∈ S, (closedBall (Y j) (2*d))ᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isOpen_ball.isClosed_compl)
  have hu : IsOpen U := isOpen_ball.inter (isOpen_biInter_finset
    fun _ _ => isClosed_closedBall.isOpen_compl)
  have ha : sphere c s ∩ K ⊆ U := by
    rintro z ⟨hz,_,hz'⟩
    refine ⟨mem_ball.mpr (by linarith [mem_sphere.mp hz]),mem_iInter₂.mpr ?_⟩
    intro j hj h
    exact mem_iInter₂.mp hz' j hj (mem_ball.mpr (by linarith [mem_closedBall.mp h]))
  have fix (t z) (hz : z ∉ interior K) : P.F (t,z) = z := by
    by_contra ne
    have hzc : z ∈ ball c r := Classical.byContradiction fun h => ne (hf t z h)
    have hm : z ∈ ball c (r+1) ∩ ⋂ j ∈ S, (closedBall (Y j) (3*d))ᶜ := by
      refine ⟨ball_subset_ball (by linarith : r ≤ r+1) hzc,mem_iInter₂.mpr ?_⟩
      intro j hj h
      exact ne (hp t j hj z (mem_ball.mpr (by linarith [mem_closedBall.mp h])))
    apply hz
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset ((isOpen_ball.inter (isOpen_biInter_finset
      fun _ _ => isClosed_closedBall.isOpen_compl)).mem_nhds hm) ?_
    rintro w ⟨hw,h'⟩
    exact ⟨ball_subset_closedBall hw,mem_iInter₂.mpr fun j hj h =>
      mem_iInter₂.mp h' j hj (ball_subset_closedBall h)⟩
  obtain ⟨p,hpc,hpi⟩ := pole_exists hs hd (hy i hi)
  have hpk : p ∉ K := fun h => mem_iInter₂.mp h.2 i hi (mem_ball.mpr hpi)
  obtain ⟨Q,hq,he⟩ := cut_pole P hk fix hu hs hpc hpk ha
  refine ⟨Q,fun t z hz => hq t z (fun h =>
    (mem_ball.mp h.1).ne (mem_sphere.mp hz)),?_,he⟩
  exact fun t j hj z hz => hq t z (fun h => mem_iInter₂.mp h.2 j hj (ball_subset_closedBall hz))

end BandCut

open BandCut

theorem OMA.solution : OMA.R_mo_41610_c2_R1.H2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  intro c r d hd hdr S hs a P cp pa po pe s u A
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨σ,cσ,hσ,eσ⟩ := clamp pe
  let B : Motion a := {
    F := fun z => e.symm (P (σ z.1) (e z.2))
    cont := e.symm.continuous.comp (cp.comp
      ((cσ.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
    inj := fun t => e.symm.injective.comp ((P (σ t)).injective.comp e.injective)
    init := by
      intro z
      rw [eσ.self_of_nhds,pa]
      exact e.symm_apply_apply _
  }
  have hy (y) (h : y ∈ S) : dist (e.symm y) (e.symm c) = s+d := by
    rw [e.symm.isometry.dist_eq,mem_sphere.mp (hs _ h)]
    unfold s
    ring
  have hf (t : ℝ) (z : ℂ) (h : z ∉ ball (e.symm c) r) : B.F (t,z) = z := by
    have hn : e z ∉ ball c r := by
      rw [mem_ball,← e.symm.isometry.dist_eq,e.symm_apply_apply]
      exact h
    exact (congrArg e.symm (po (σ t) hn)).trans (e.symm_apply_apply z)
  have hp (t : ℝ) (y) (h : y ∈ S) (z : ℂ) (hz : z ∈ ball (e.symm y) (4*d)) :
      B.F (t,z) = z := by
    have hm : e z ∈ ball y (4*d) := by
      rw [mem_ball,← e.symm.isometry.dist_eq,e.symm_apply_apply]
      exact hz
    exact (congrArg e.symm (hσ t y h hm)).trans (e.symm_apply_apply z)
  obtain ⟨Q,ho,hp',he⟩ := complex_cut S e.symm B (e.symm c)
    (show 0 < s by unfold s; linarith) hd hy hf hp
  let F := fun z : ℝ × E => e (Q.F (z.1,e.symm z.2))
  have cf : Continuous F := e.continuous.comp (Q.cont.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  refine ⟨_,(he.and eσ : ∀ᶠ t in 𝓝 a, _),F,cf.continuousOn,?_,?_⟩
  · intro x _
    unfold F
    rw [Q.init,e.apply_symm_apply]
  rintro t ⟨ht,ht'⟩
  refine ⟨(e.injective.comp ((Q.inj t).comp e.symm.injective)).injOn,?_,?_,?_⟩
  · intro x hx
    have h : e.symm x ∈ sphere (e.symm c) s := by rwa [mem_sphere,e.symm.isometry.dist_eq]
    change e (Q.F (t,e.symm x)) = _
    rw [ht _ h]
    change e (e.symm (P (σ t) (e (e.symm x)))) = _
    rw [e.apply_symm_apply,e.apply_symm_apply,ht']
  · intro x hx
    have h : e.symm x ∈ sphere (e.symm c) (s+2*d) := by
      rw [mem_sphere,e.symm.isometry.dist_eq,mem_sphere.mp hx]
      unfold s u
      ring
    exact (congrArg e (ho t _ h)).trans (e.apply_symm_apply _)
  · intro y hy' x hx
    have h : e.symm x ∈ ball (e.symm y) (2*d) := by
      rw [mem_ball,e.symm.isometry.dist_eq]
      exact hx.2
    exact (congrArg e (hp' t y hy' _ h)).trans (e.apply_symm_apply _)

end

