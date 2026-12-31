import OMAStatements.S_mo_390230
import Mathlib

-- Problem: mo-390230
-- Upstream: https://mathoverflow.net/questions/390230
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section

namespace OMA.Aux_mo_390230

open MeasureTheory Set Filter Metric OMA.S_mo_390230

theorem equi_integrable {n : ℕ} {f fstar : Point n → ℝ}
    (hf : Rearrangement f fstar) (hi : Integrable f) :
    Integrable fstar ∧ (∫ x, f x) = ∫ x, fstar x := by
  obtain ⟨mf, ms, fn, sn, -, hv⟩ := hf
  have he : (∫⁻ x, ENNReal.ofReal (f x)) = ∫⁻ x, ENNReal.ofReal (fstar x) := by
    rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ fn) mf.aemeasurable,
      lintegral_eq_lintegral_meas_lt volume (ae_of_all _ sn) ms.aemeasurable]
    exact setLIntegral_congr_fun measurableSet_Ioi hv
  have af := ae_of_all volume fn
  have as := ae_of_all volume sn
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable ms.aestronglyMeasurable as).mp
    (he ▸ (lintegral_ofReal_ne_top_iff_integrable hi.1 af).mpr hi), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae af hi.1,
    integral_eq_lintegral_of_nonneg_ae as ms.aestronglyMeasurable, he]

theorem exists_good {n : ℕ} {h : Point n → ℝ} (hn : ∀ x, 0 ≤ h x)
    (hz : ¬ h =ᵐ[volume] 0) {p : Point n → Prop} (hp : ∀ᵐ y ∂volume, p y) :
    ∃ y, 0 < h y ∧ p y := by
  have ⟨y, hy, hp⟩ := ((not_eventually.mp hz).and_eventually hp).exists
  exact ⟨y, (hn y).lt_of_ne' hy, hp⟩

theorem slice_meas {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hg : Measurable g) :
    AEStronglyMeasurable (interaction f h g) := by
  unfold interaction
  fun_prop

theorem bound_slice {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) {y : Point n} (hy : 0 < h y)
    (hi : Integrable (fun x => interaction f h g (x,y)))
    {s : Set (Point n)} {c : ℝ} (hc : 0 < c)
    (hb : ∀ᵐ x ∂volume.restrict s, c ≤ |g (dist x y)|) : IntegrableOn f s := by
  refine (hi.norm.div_const (c * h y)).integrableOn.mono' hf.aestronglyMeasurable
    (hb.mono fun x hx => ?_)
  simp only [interaction, norm_mul, Real.norm_of_nonneg (hfn x), Real.norm_of_nonneg hy.le,
    Real.norm_eq_abs (g _), ← dist_eq_norm]
  rw [le_div_iff₀ (mul_pos hc hy)]
  linarith [mul_le_mul_of_nonneg_left hx (mul_nonneg (hfn x) hy.le)]

theorem mass_integrable {n : ℕ} [Nontrivial (Point n)] {f h : Point n → ℝ}
    {g : ℝ → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hhn : ∀ x, 0 ≤ h x) (hhz : ¬ h =ᵐ[volume] 0)
    (hg : StrictAntiOn g (Ioi 0)) {R : ℝ} (hR : 0 < R) (hgR : g R < 0)
    (hi : Integrable (interaction f h g)) : Integrable f := by
  have hslice := hi.prod_left_ae
  have far (y : Point n) (hy : 0 < h y) (hyi : Integrable (fun x => interaction f h g (x,y)))
      (m : ℝ) (hm : 0 < m) (hgm : g m < 0) : IntegrableOn f (closedBall y m)ᶜ :=
    bound_slice hf hfn hy hyi (neg_pos.mpr hgm)
      ((ae_restrict_mem measurableSet_closedBall.compl).mono fun x hx =>
        have hx : m < dist x y := not_le.mp hx
        (neg_le_neg (hg hm (hm.trans hx) hx).le).trans (neg_le_abs _))
  obtain ⟨y, hy, hyi⟩ := exists_good hhn hhz hslice
  refine integrable_iff_integrableAtFilter_cocompact.mpr
    ⟨⟨_, (isCompact_closedBall y R).compl_mem_cocompact, far y hy hyi R hR hgR⟩, fun x => ?_⟩
  have pair (a b : Point n) (ha : 0 < h a) (hb : 0 < h b)
      (hai : Integrable (fun w => interaction f h g (w,a)))
      (hbi : Integrable (fun w => interaction f h g (w,b)))
      (hab : dist x a < dist x b) : IntegrableAtFilter f (nhds x) := by
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    have hm : 0 < m := dist_nonneg.trans_lt ham
    by_cases hgm : 0 ≤ g m
    · obtain ⟨t, hat, htm⟩ := exists_between ham
      have ht : 0 < t := dist_nonneg.trans_lt hat
      exact ⟨_, isOpen_ball.mem_nhds hat, bound_slice hf hfn ha hai (hgm.trans_lt (hg ht hm htm))
        ((ae_restrict_mem measurableSet_ball).mp
          ((ae_restrict_of_ae (volume.ae_ne a)).mono fun w hw hwt =>
            (hg (dist_pos.mpr hw) ht hwt).le.trans (le_abs_self _)))⟩
    · exact ⟨_, isClosed_closedBall.isOpen_compl.mem_nhds (not_le.mpr hmb),
        far b hb hbi m hm (not_le.mp hgm)⟩
  obtain ⟨z, hz, hzi, hzy⟩ := exists_good hhn hhz
    (hslice.and (measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume x (dist x y))))
  rcases lt_or_gt_of_ne (mt mem_sphere'.mpr hzy) with hlt | hgt
  exacts [pair z y hz hy hzi hyi hlt, pair y z hy hz hyi hzi hgt]

def cut (k : ℝ → ℝ) (m : ℕ) (r : ℝ) : ℝ := max (k r) (-(m : ℝ))

theorem cut_lim {n : ℕ} {f h : Point n → ℝ} {k : ℝ → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hk : Measurable k)
    (hi : Integrable (interaction f h k)) :
    (∀ m, Integrable (interaction f h (cut k m))) ∧
      Tendsto (fun m => energy f h (cut k m)) atTop (nhds (energy f h k)) := by
  have hle (m z) : ‖interaction f h (cut k m) z‖ ≤ ‖interaction f h k z‖ := by
    simp only [interaction, norm_mul]
    gcongr
    exact abs_le.mpr ⟨(neg_abs_le _).trans (le_max_left _ _),
      max_le (le_abs_self _) ((neg_nonpos.mpr m.cast_nonneg).trans (abs_nonneg _))⟩
  have hm (m : ℕ) : Integrable (interaction f h (cut k m)) :=
    hi.mono (slice_meas hf hh (hk.max measurable_const)) (ae_of_all _ (hle m))
  refine ⟨hm, tendsto_integral_of_dominated_convergence _ (fun m => (hm m).1) hi.norm
    (fun m => ae_of_all _ (hle m)) (ae_of_all _ fun z => ?_)⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (-k ‖z.1 - z.2‖)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm => ?_
  have : (N : ℝ) ≤ m := mod_cast hm
  simp [interaction, cut, max_eq_left (show -(m : ℝ) ≤ k ‖z.1 - z.2‖ by linarith)]

def phi (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

theorem phi_nn (t : ℝ) : 0 ≤ phi t :=
  Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos t).le)

theorem phi_bound (t : ℝ) : phi t ≤ |t| + 1 := by
  rw [phi, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  nlinarith [Real.exp_le_exp.mpr (le_abs_self t), Real.one_le_exp (abs_nonneg t),
    Real.add_one_le_exp 1]

theorem phi_strict : StrictMono phi := fun _ _ h => Real.log_lt_log (by positivity) (by simpa)

theorem psi_mono : Monotone fun t => t - phi t :=
  monotone_of_hasDerivAt_nonneg (fun t => (hasDerivAt_id t).sub
    (((Real.hasDerivAt_exp t).const_add 1).log (by positivity)))
    fun t => sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp))

theorem split {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (mf : Measurable f) (mh : Measurable h) (mp : Measurable (phi ∘ g))
    (hf : Integrable f) (hh : Integrable h) (hi : Integrable (interaction f h g)) :
    Integrable (interaction f h (phi ∘ g)) ∧ Integrable (interaction f h (g - phi ∘ g)) ∧
      energy f h g = energy f h (phi ∘ g) + energy f h (g - phi ∘ g) := by
  have hp : Integrable (interaction f h (phi ∘ g)) := by
    refine (hi.norm.add (hf.mul_prod hh).norm).mono' (slice_meas mf mh mp)
      (ae_of_all _ fun z => ?_)
    simp only [interaction, Function.comp_apply, Pi.add_apply, norm_mul,
      Real.norm_of_nonneg (phi_nn _)]
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (phi_bound _) (by positivity)
  have he : interaction f h (g - phi ∘ g) = interaction f h g - interaction f h (phi ∘ g) :=
    funext fun _ => mul_sub _ _ _
  refine ⟨hp, he ▸ hi.sub hp, ?_⟩
  simp only [energy, he]
  rw [integral_sub' hi hp, add_sub_cancel]

theorem translate_energy {n : ℕ} {f h fs hs : Point n → ℝ} {g : ℝ → ℝ}
    (hc : CommonTranslate f h fs hs) : energy f h g = energy fs hs g := by
  obtain ⟨a, ha, hb⟩ := hc
  unfold energy
  rw [Measure.volume_eq_prod, ← integral_sub_right_eq_self (interaction fs hs g) (a,a)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq ha,
    Measure.quasiMeasurePreserving_snd.ae_eq hb] with z h1 h2
  simp_all [interaction]

theorem nonneg_branch {n : ℕ} [Nontrivial (Point n)]
    {f h fs hs : Point n → ℝ} {g : ℝ → ℝ}
    (hr : NonnegativeRiesz f h fs hs) (mg : Measurable g) (hg : StrictAntiOn g (Ioi 0))
    (hn : ∀ r, 0 < r → 0 ≤ g r)
    (hi : Integrable (interaction f h g)) (his : Integrable (interaction fs hs g)) :
    energy f h g ≤ energy fs hs g ∧
      (energy f h g = energy fs hs g → CommonTranslate f h fs hs) := by
  let k : ℝ → ℝ := fun r => max (g r) 0
  have hks : StrictAntiOn k (Ioi 0) := hg.congr fun r hr => (max_eq_left (hn r hr)).symm
  have he (u v : Point n → ℝ) : interaction u v g =ᵐ[volume] interaction u v k :=
    ((quasiMeasurePreserving_sub volume volume).ae (volume.ae_ne 0)).mono
      fun z hz => by simp [interaction, k, max_eq_left (hn _ (norm_pos_iff.mpr hz))]
  rw [show energy f h g = energy f h k from integral_congr_ae (he f h),
    show energy fs hs g = energy fs hs k from integral_congr_ae (he fs hs)]
  have hc := hr k (mg.max measurable_const) (fun _ => le_max_right _ _) hks.antitoneOn
    (hi.congr (he f h)) (his.congr (he fs hs))
  exact ⟨hc.1, hc.2 hks⟩

theorem negative_branch {n : ℕ} [Nontrivial (Point n)]
    {f h fs hs : Point n → ℝ} {g : ℝ → ℝ}
    (hf : Rearrangement f fs) (hh : Rearrangement h hs)
    (hfz : ¬ f =ᵐ[volume] 0) (hhz : ¬ h =ᵐ[volume] 0)
    (hr : NonnegativeRiesz f h fs hs) (mg : Measurable g) (hg : StrictAntiOn g (Ioi 0))
    {R : ℝ} (hR : 0 < R) (hgn : g R < 0)
    (hi : Integrable (interaction f h g)) (his : Integrable (interaction fs hs g)) :
    energy f h g ≤ energy fs hs g ∧
      (energy f h g = energy fs hs g → CommonTranslate f h fs hs) := by
  have hif := mass_integrable hf.1 hf.2.2.1 hh.2.2.1 hhz hg hR hgn hi
  have hih := mass_integrable hh.1 hh.2.2.1 hf.2.2.1 hfz hg hR hgn
    (hi.swap.congr (ae_of_all _ fun z => by simp [interaction, mul_comm, norm_sub_rev]))
  obtain ⟨hifs, hmf⟩ := equi_integrable hf hif
  obtain ⟨hihs, hmh⟩ := equi_integrable hh hih
  have mp : Measurable (phi ∘ g) := (mg.exp.const_add 1).log
  have hk := phi_strict.comp_strictAntiOn hg
  obtain ⟨hp, hq, he⟩ := split hf.1 hh.1 mp hif hih hi
  obtain ⟨hps, hqs, hes⟩ := split hf.2.1 hh.2.1 mp hifs hihs his
  have hcomp := hr (phi ∘ g) mp (fun _ => phi_nn _) hk.antitoneOn hp hps
  obtain ⟨hcf, hlf⟩ := cut_lim hf.1 hh.1 (mg.sub mp) hq
  obtain ⟨hcs, hls⟩ := cut_lim hf.2.1 hh.2.1 (mg.sub mp) hqs
  have hle := le_of_tendsto_of_tendsto' hlf hls fun m => by
    let q := fun r => cut (g - phi ∘ g) m r + m
    have heq (u v : Point n → ℝ) : interaction u v q =
        fun z => interaction u v (cut (g - phi ∘ g) m) z + u z.1 * v z.2 * m :=
      funext fun _ => mul_add _ _ _
    have hw := (hif.mul_prod hih).mul_const (m : ℝ)
    have hws := (hifs.mul_prod hihs).mul_const (m : ℝ)
    have hc := (hr q (((mg.sub mp).max measurable_const).add_const _)
      (fun _ => neg_le_iff_add_nonneg.mp (le_max_right _ _))
      (fun a ha b hb hab =>
        add_le_add_left (max_le_max (psi_mono (hg.antitoneOn ha hb hab)) le_rfl) _)
      (heq f h ▸ (hcf m).add hw) (heq fs hs ▸ (hcs m).add hws)).1
    simp only [energy, heq] at hc
    rw [integral_add (hcf m) hw, integral_add (hcs m) hws, integral_mul_const, integral_mul_const,
      Measure.volume_eq_prod, integral_prod_mul f h, integral_prod_mul fs hs, hmf, hmh] at hc
    exact le_of_add_le_add_right hc
  exact ⟨by linarith [hcomp.1], fun _ => hcomp.2 hk (by linarith [hcomp.1])⟩

end OMA.Aux_mo_390230

open OMA.S_mo_390230 OMA.Aux_mo_390230 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_390230.main := by
  intro n hn f h fs hs g hf hh hfz hhz hr mg hg hi his
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine And.imp_right (fun h => ⟨h, translate_energy⟩) ?_
  by_cases hp : ∀ r, 0 < r → 0 ≤ g r
  · exact nonneg_branch hr mg hg hp hi his
  · push Not at hp
    obtain ⟨R, hR, hgn⟩ := hp
    exact negative_branch hf hh hfz hhz hr mg hg hR hgn hi his
