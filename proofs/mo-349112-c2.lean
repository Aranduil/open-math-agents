import OMAStatements.S_mo_349112_c2
import Mathlib

namespace HadamardNoInt

open Set Filter Topology

/-! ### 1. Basic locality and directional-derivative helpers -/

lemma iteratedFDeriv_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  induction j generalizing f g x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ j ih =>
    ext m
    simp only [iteratedFDeriv_succ_apply_left]
    have hf : iteratedFDeriv ℝ j f =ᶠ[𝓝 x] iteratedFDeriv ℝ j g := by
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      exact ih hy
    rw [hf.fderiv_eq]

lemma iteratedDeriv_eq_of_eventuallyEq {j : ℕ} {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    iteratedDeriv j f x = iteratedDeriv j g x := by
  induction j generalizing x with
  | zero => simpa [iteratedDeriv_zero] using h.eq_of_nhds
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have h' : iteratedDeriv j f =ᶠ[𝓝 x] iteratedDeriv j g := by
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      exact ih hy
    exact h'.deriv_eq

lemma hasDerivAt_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {t : ℝ} {y : E} (hF : DifferentiableAt ℝ F (t, y)) :
    HasDerivAt (fun s => F (s, y)) (fderiv ℝ F (t, y) (1, 0)) t := by
  have hc : HasFDerivAt (fun s : ℝ => (s, y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
  have h : HasFDerivAt (fun s : ℝ => F (s, y))
      ((fderiv ℝ F (t, y)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E))) t :=
    hF.hasFDerivAt.comp t hc
  have h' : HasDerivAt (fun s : ℝ => F (s, y))
      (((fderiv ℝ F (t, y)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E))) 1) t :=
    h.hasDerivAt
  exact h'.congr_deriv (by simp)

lemma deriv_fst_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {t : ℝ} {y : E} (hF : DifferentiableAt ℝ F (t, y)) :
    deriv (fun s => F (s, y)) t = fderiv ℝ F (t, y) (1, 0) :=
  (hasDerivAt_fst hF).deriv

lemma contDiffOn_iteratedDeriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {F : ℝ × E → ℝ}
    (hF : ∀ m : ℕ, ContDiffOn ℝ m F U) (k : ℕ) :
    ∀ m : ℕ, ContDiffOn ℝ m (fun p => iteratedDeriv k (fun s => F (s, p.2)) p.1) U := by
  induction k with
  | zero =>
    simpa [iteratedDeriv_zero] using hF
  | succ k ih =>
    intro m
    have hEq : EqOn (fun p => iteratedDeriv (k + 1) (fun s => F (s, p.2)) p.1)
        (fun p => fderiv ℝ (fun q => iteratedDeriv k (fun s => F (s, q.2)) q.1) p (1, 0)) U := by
      intro p hp
      dsimp only
      rw [iteratedDeriv_succ]
      have hdiff : DifferentiableAt ℝ (fun q => iteratedDeriv k (fun s => F (s, q.2)) q.1) p :=
        ((ih 1).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
      exact deriv_fst_eq hdiff
    have hfd : ContDiffOn ℝ m
        (fderiv ℝ (fun q => iteratedDeriv k (fun s => F (s, q.2)) q.1)) U :=
      (ih (m + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)
    exact (hfd.clm_apply contDiffOn_const).congr hEq

lemma contDiffOn_iteratedDeriv_real {s : Set ℝ} (hs : IsOpen s) {g : ℝ → ℝ}
    (hg : ∀ m : ℕ, ContDiffOn ℝ m g s) (k : ℕ) :
    ∀ m : ℕ, ContDiffOn ℝ m (iteratedDeriv k g) s := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ k ih =>
    intro m
    have hfd : ContDiffOn ℝ m (fderiv ℝ (iteratedDeriv k g)) s :=
      (ih (m + 1)).fderiv_of_isOpen hs (by exact_mod_cast le_rfl)
    have hEq : EqOn (iteratedDeriv (k + 1) g)
        (fun x => fderiv ℝ (iteratedDeriv k g) x 1) s := by
      intro x hx
      rw [iteratedDeriv_succ]
      have hd : DifferentiableAt ℝ (iteratedDeriv k g) x :=
        ((ih 1).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
      dsimp only
      rw [hd.hasDerivAt.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    exact (hfd.clm_apply contDiffOn_const).congr hEq

lemma iteratedDeriv_sub_smooth {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (hf : ∀ m : ℕ, ContDiffOn ℝ m f s) (hg : ∀ m : ℕ, ContDiffOn ℝ m g s)
    (j : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDeriv j (fun t => f t - g t) x = iteratedDeriv j f x - iteratedDeriv j g x := by
  induction j generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun t => f t - g t) =ᶠ[𝓝 x]
        fun t => iteratedDeriv j f t - iteratedDeriv j g t := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact ih hy
    rw [heq.deriv_eq]
    have hdf : DifferentiableAt ℝ (iteratedDeriv j f) x :=
      ((contDiffOn_iteratedDeriv_real hs hf j 1).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
    have hdg : DifferentiableAt ℝ (iteratedDeriv j g) x :=
      ((contDiffOn_iteratedDeriv_real hs hg j 1).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
    exact (hdf.hasDerivAt.fun_sub hdg.hasDerivAt).deriv

lemma iteratedDeriv_mul_id_smooth {s : Set ℝ} (hs : IsOpen s) {h : ℝ → ℝ}
    (hh : ∀ m : ℕ, ContDiffOn ℝ m h s) (j : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDeriv (j + 1) (fun t => t * h t) x =
      x * iteratedDeriv (j + 1) h x + ((j + 1 : ℕ) : ℝ) * iteratedDeriv j h x := by
  induction j generalizing x with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_zero]
    have hd : DifferentiableAt ℝ h x :=
      ((hh 1).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
    have h1 := ((hasDerivAt_id x).mul hd.hasDerivAt).deriv
    change deriv (fun t => t * h t) x = 1 * h x + x * deriv h x at h1
    rw [h1]; push_cast; ring
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (j + 1) (fun t => t * h t) =ᶠ[𝓝 x]
        fun y => y * iteratedDeriv (j + 1) h y + ((j + 1 : ℕ) : ℝ) * iteratedDeriv j h y := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact ih hy
    rw [heq.deriv_eq]
    have hd1 : DifferentiableAt ℝ (iteratedDeriv (j + 1) h) x :=
      ((contDiffOn_iteratedDeriv_real hs hh (j + 1) 1).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
    have hd0 : DifferentiableAt ℝ (iteratedDeriv j h) x :=
      ((contDiffOn_iteratedDeriv_real hs hh j 1).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
    have hderiv := (((hasDerivAt_id x).mul hd1.hasDerivAt).fun_add
      (hd0.hasDerivAt.const_mul ((j + 1 : ℕ) : ℝ))).deriv
    change deriv (fun y => y * iteratedDeriv (j + 1) h y + ((j + 1 : ℕ) : ℝ) * iteratedDeriv j h y) x = _ at hderiv
    rw [hderiv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    simp only [id_eq, one_mul]
    push_cast
    ring

lemma iteratedDeriv_euler_vanish {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    {g : ℝ → ℝ} (hg : ∀ m : ℕ, ContDiffOn ℝ m g s) (k : ℕ)
    (hvan : ∀ j < k, iteratedDeriv j g 0 = 0) :
    ∀ j < k + 1, iteratedDeriv j (fun t => t * deriv g t - (k : ℝ) * g t) 0 = 0 := by
  intro j hj
  have hdg : ∀ m : ℕ, ContDiffOn ℝ m (deriv g) s := by
    simpa [iteratedDeriv_one] using contDiffOn_iteratedDeriv_real hs hg 1
  have hmul : ∀ m : ℕ, ContDiffOn ℝ m (fun t => t * deriv g t) s :=
    fun m => contDiffOn_id.mul (hdg m)
  have hcmul : ∀ m : ℕ, ContDiffOn ℝ m (fun t => (k : ℝ) * g t) s :=
    fun m => contDiffOn_const.mul (hg m)
  rw [iteratedDeriv_sub_smooth hs hmul hcmul j h0, iteratedDeriv_const_mul_field]
  cases j with
  | zero =>
    simp only [iteratedDeriv_zero, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero]
    by_cases hk : k = 0
    · left; simp [hk]
    · right; exact hvan 0 (by omega)
  | succ j =>
    rw [iteratedDeriv_mul_id_smooth hs hdg j h0, zero_mul, zero_add]
    have hshift : iteratedDeriv j (deriv g) 0 = iteratedDeriv (j + 1) g 0 := by
      rw [iteratedDeriv_succ']
    rw [hshift]
    by_cases heq : j + 1 = k
    · rw [heq]; ring
    · rw [hvan (j + 1) (by omega)]; ring

lemma fderiv_clm_eval {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {p v : E} (w : F) (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun q => f q w) p v = fderiv ℝ f p v w := by
  have hc := ((ContinuousLinearMap.apply ℝ G w).hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  have h := congrArg (fun L => L v) hc
  simpa [Function.comp_def] using h

lemma iteratedDeriv_partial_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {F : ℝ × E → ℝ}
    (hF : ∀ m : ℕ, ContDiffOn ℝ m F U) (e : E) (l : ℕ) :
    ∀ {p : ℝ × E}, p ∈ U →
      iteratedDeriv l (fun s => fderiv ℝ F (s, p.2) (0, e)) p.1 =
        fderiv ℝ (fun q => iteratedDeriv l (fun s => F (s, q.2)) q.1) p (0, e) := by
  induction l with
  | zero =>
    intro p _
    simp [iteratedDeriv_zero]
  | succ l ih =>
    intro p hp
    rw [iteratedDeriv_succ]
    let G : ℝ × E → ℝ := fun q => iteratedDeriv l (fun s => F (s, q.2)) q.1
    have hG : ∀ m : ℕ, ContDiffOn ℝ m G U := contDiffOn_iteratedDeriv_fst hU hF l
    have hne : ∀ᶠ s in 𝓝 p.1, (s, p.2) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    have heq : iteratedDeriv l (fun s => fderiv ℝ F (s, p.2) (0, e)) =ᶠ[𝓝 p.1]
        fun s => fderiv ℝ G (s, p.2) (0, e) := by
      filter_upwards [hne] with s hs
      exact ih hs
    rw [heq.deriv_eq]
    have hdiff_fdG : DifferentiableAt ℝ (fderiv ℝ G) p :=
      (((hG 2).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).contDiffAt
        (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have hdiff_eval : DifferentiableAt ℝ (fun q => fderiv ℝ G q (0, e)) p :=
      hdiff_fdG.clm_apply (differentiableAt_const (0, e))
    rw [deriv_fst_eq hdiff_eval, fderiv_clm_eval (0, e) hdiff_fdG]
    have hsymm : IsSymmSndFDerivAt ℝ G p :=
      ((hG 2).contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)
    rw [hsymm (1, 0) (0, e), ← fderiv_clm_eval (1, 0) hdiff_fdG]
    have hEq2 : (fun q => fderiv ℝ G q (1, 0)) =ᶠ[𝓝 p]
        fun q => iteratedDeriv (l + 1) (fun s => F (s, q.2)) q.1 := by
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [iteratedDeriv_succ]
      exact (deriv_fst_eq (((hG 1).contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero)).symm
    rw [hEq2.fderiv_eq]

/-! ### 2. One-variable Cauchy MVT for iterated difference quotients -/

lemma exists_cauchy_step {a b t : ℝ} {g : ℝ → ℝ} (ha : a < 0) (hb : 0 < b)
    (ht : t ∈ Ioo a b) (ht0 : t ≠ 0) (k : ℕ)
    (hg : ∀ m : ℕ, ContDiffOn ℝ m g (Ioo a b)) (hg0 : g 0 = 0) :
    ∃ c ∈ Ioo a b, c ≠ 0 ∧ |c| < |t| ∧
      t ^ (k + 1) * deriv g c = g t * (((k + 1 : ℕ) : ℝ) * c ^ k) := by
  have hsub : uIcc 0 t ⊆ Ioo a b := by
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgc : ContinuousOn g (uIcc 0 t) := (hg 0).continuousOn.mono hsub
  have hpc : ContinuousOn (fun s : ℝ => s ^ (k + 1)) (uIcc 0 t) :=
    (continuous_pow (k + 1)).continuousOn
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hIcc : Icc t 0 = uIcc 0 t := by rw [uIcc_of_ge (le_of_lt hneg)]
    have hgd : DifferentiableOn ℝ g (Ioo t 0) := fun x hx =>
      (((hg 1).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [ht.1, hx.1], by linarith [hb, hx.2]⟩)).differentiableAt
        one_ne_zero).differentiableWithinAt
    have hpd : DifferentiableOn ℝ (fun s : ℝ => s ^ (k + 1)) (Ioo t 0) :=
      (differentiable_pow (k + 1)).differentiableOn
    obtain ⟨c, hc, heq⟩ := exists_ratio_deriv_eq_ratio_slope (f := g) (g := fun s => s ^ (k + 1))
      (a := t) (b := 0) (hab := hneg) (hfc := hgc.mono (by rw [hIcc])) (hgc := hpc.mono (by rw [hIcc])) (hfd := hgd) (hgd := hpd)
    have hdp : deriv (fun s : ℝ => s ^ (k + 1)) c = ((k + 1 : ℕ) : ℝ) * c ^ k := by
      simp [(hasDerivAt_pow (k + 1) c).deriv]
    rw [hdp, zero_pow (Nat.succ_ne_zero k), zero_sub, hg0, zero_sub] at heq
    refine ⟨c, hsub (hIcc ▸ Ioo_subset_Icc_self hc), ne_of_lt hc.2, ?_, by linarith⟩
    rw [abs_of_neg hc.2, abs_of_neg hneg]; linarith [hc.1]
  · have hIcc : Icc 0 t = uIcc 0 t := by rw [uIcc_of_le (le_of_lt hpos)]
    have hgd : DifferentiableOn ℝ g (Ioo 0 t) := fun x hx =>
      (((hg 1).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [ha, hx.1], by linarith [ht.2, hx.2]⟩)).differentiableAt
        one_ne_zero).differentiableWithinAt
    have hpd : DifferentiableOn ℝ (fun s : ℝ => s ^ (k + 1)) (Ioo 0 t) :=
      (differentiable_pow (k + 1)).differentiableOn
    obtain ⟨c, hc, heq⟩ := exists_ratio_deriv_eq_ratio_slope (f := g) (g := fun s => s ^ (k + 1))
      (a := 0) (b := t) (hab := hpos) (hfc := hgc.mono (by rw [hIcc])) (hgc := hpc.mono (by rw [hIcc])) (hfd := hgd) (hgd := hpd)
    have hdp : deriv (fun s : ℝ => s ^ (k + 1)) c = ((k + 1 : ℕ) : ℝ) * c ^ k := by
      simp [(hasDerivAt_pow (k + 1) c).deriv]
    rw [hdp, zero_pow (Nat.succ_ne_zero k), sub_zero, hg0, sub_zero] at heq
    refine ⟨c, hsub (hIcc ▸ Ioo_subset_Icc_self hc), ne_of_gt hc.1, ?_, heq⟩
    rw [abs_of_pos hc.1, abs_of_pos hpos]; exact hc.2

lemma exists_div_pow_eq_iteratedDeriv (k : ℕ) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∀ {g : ℝ → ℝ} {t : ℝ}, t ∈ Ioo a b → t ≠ 0 →
      (∀ m : ℕ, ContDiffOn ℝ m g (Ioo a b)) →
      (∀ j < k, iteratedDeriv j g 0 = 0) →
      ∃ ξ ∈ Ioo a b, |ξ| ≤ |t| ∧ g t / t ^ k = iteratedDeriv k g ξ / (k.factorial : ℝ) := by
  induction k with
  | zero =>
    intro g t ht _ _ _
    exact ⟨t, ht, le_rfl, by simp [iteratedDeriv_zero]⟩
  | succ k ih =>
    intro g t ht ht0 hg hvan
    have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using hvan 0 (Nat.zero_lt_succ k)
    obtain ⟨c, hc, hc0, hclt, heq⟩ := exists_cauchy_step ha hb ht ht0 k hg hg0
    have hdg : ∀ m : ℕ, ContDiffOn ℝ m (deriv g) (Ioo a b) := by
      simpa [iteratedDeriv_one] using contDiffOn_iteratedDeriv_real isOpen_Ioo hg 1
    have hvan' : ∀ j < k, iteratedDeriv j (deriv g) 0 = 0 := fun j hj => by
      rw [← iteratedDeriv_succ']
      exact hvan (j + 1) (by omega)
    obtain ⟨ξ, hξ, hξle, hξeq⟩ := ih hc hc0 hdg hvan'
    refine ⟨ξ, hξ, le_trans hξle (le_of_lt hclt), ?_⟩
    have htpow : t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht0
    have hcpow : c ^ k ≠ 0 := pow_ne_zero k hc0
    have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hstep : g t / t ^ (k + 1) = (deriv g c / c ^ k) / ((k + 1 : ℕ) : ℝ) := by
      field_simp [htpow, hcpow, hkpos]
      linarith
    rw [hstep, hξeq, ← iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp [hkpos, hfac]

/-! ### 3. Smoothness of the iterated difference quotient `divT k F` -/

noncomputable def divT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (F : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  if p.1 = 0 then iteratedDeriv k (fun s => F (s, p.2)) 0 / (k.factorial : ℝ)
  else F p / p.1 ^ k

lemma continuousOn_divT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {V : Set E} (hV : IsOpen V)
    {F : ℝ × E → ℝ} (k : ℕ)
    (hF : ∀ m : ℕ, ContDiffOn ℝ m F (Ioo a b ×ˢ V))
    (hvan : ∀ j < k, ∀ y ∈ V, iteratedDeriv j (fun s => F (s, y)) 0 = 0) :
    ContinuousOn (divT k F) (Ioo a b ×ˢ V) := by
  have hU : IsOpen (Ioo a b ×ˢ V) := isOpen_Ioo.prod hV
  have hGcont : ContinuousOn (fun p : ℝ × E =>
      iteratedDeriv k (fun s => F (s, p.2)) p.1 / (k.factorial : ℝ)) (Ioo a b ×ˢ V) :=
    ((contDiffOn_iteratedDeriv_fst hU hF k 0).continuousOn).div_const _
  intro p₀ hp₀
  by_cases ht0 : p₀.1 = 0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hp₀_eq : p₀ = (0, p₀.2) := Prod.ext ht0 rfl
    have h0mem : (0, p₀.2) ∈ Ioo a b ×ˢ V := hp₀_eq ▸ hp₀
    have hcAt : ContinuousAt (fun p : ℝ × E =>
        iteratedDeriv k (fun s => F (s, p.2)) p.1 / (k.factorial : ℝ)) (0, p₀.2) :=
      hGcont.continuousAt (hU.mem_nhds h0mem)
    rw [Metric.continuousAt_iff] at hcAt
    obtain ⟨δ, hδpos, hδ⟩ := hcAt ε hε
    refine ⟨δ, hδpos, fun p hp hdist => ?_⟩
    have hdiv0 : divT k F p₀ =
        iteratedDeriv k (fun s => F (s, p₀.2)) 0 / (k.factorial : ℝ) := by
      simp [divT, ht0]
    rw [hdiv0]
    have hdist' : dist p (0, p₀.2) < δ := hp₀_eq ▸ hdist
    have hpt : |p.1| < δ := by
      calc |p.1| = dist p.1 0 := by rw [Real.dist_eq, sub_zero]
        _ ≤ dist p (0, p₀.2) := le_max_left _ _
        _ < δ := hdist'
    have hpy : dist p.2 p₀.2 < δ :=
      lt_of_le_of_lt (le_max_right _ _) hdist'
    by_cases hpt0 : p.1 = 0
    · have hval : divT k F p =
          iteratedDeriv k (fun s => F (s, p.2)) 0 / (k.factorial : ℝ) := by
        simp [divT, hpt0]
      rw [hval]
      have hdist0 : dist ((0 : ℝ), p.2) (0, p₀.2) < δ := by
        simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hpy
      exact hδ (x := (0, p.2)) hdist0
    · have hslice : ∀ m : ℕ, ContDiffOn ℝ m (fun s => F (s, p.2)) (Ioo a b) := fun m =>
        (hF m).comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs => ⟨hs, hp.2⟩)
      obtain ⟨ξ, _, hξle, hξeq⟩ := exists_div_pow_eq_iteratedDeriv k ha hb hp.1 hpt0 hslice
        (fun j hj => hvan j hj p.2 hp.2)
      have hval : divT k F p = iteratedDeriv k (fun s => F (s, p.2)) ξ / (k.factorial : ℝ) := by
        simp only [divT, hpt0, ↓reduceIte]; exact hξeq
      rw [hval]
      have hdistξ : dist (ξ, p.2) (0, p₀.2) < δ := by
        simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
        exact ⟨lt_of_le_of_lt hξle hpt, by simpa [Real.dist_eq] using hpy⟩
      exact hδ hdistξ
  · have hopen_ne : IsOpen ((Ioo a b ×ˢ V) ∩ {p : ℝ × E | p.1 ≠ 0}) :=
      hU.inter (isOpen_ne.preimage continuous_fst)
    have hmem_ne : p₀ ∈ (Ioo a b ×ˢ V) ∩ {p : ℝ × E | p.1 ≠ 0} := ⟨hp₀, ht0⟩
    have hEq : divT k F =ᶠ[𝓝 p₀] fun p => F p / p.1 ^ k := by
      filter_upwards [hopen_ne.mem_nhds hmem_ne] with p hp
      simp only [divT, if_neg hp.2]
    have hcont : ContinuousAt (fun p => F p / p.1 ^ k) p₀ :=
      ((hF 0).continuousOn.continuousAt (hU.mem_nhds hp₀)).div
        (continuous_fst.continuousAt.pow k) (pow_ne_zero k ht0)
    exact (hcont.congr hEq.symm).continuousWithinAt

lemma hasDerivAt_divT_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {F : ℝ × E → ℝ} (k : ℕ)
    (hF : ∀ m : ℕ, ContDiffOn ℝ m F U) {p : ℝ × E} (hp : p ∈ U) (ht0 : p.1 ≠ 0) :
    HasDerivAt (fun s => divT k F (s, p.2))
      (divT (k + 1) (fun q => q.1 * fderiv ℝ F q (1, 0) - (k : ℝ) * F q) p) p.1 := by
  have hne : ∀ᶠ s in 𝓝 p.1, (s, p.2) ∈ U ∧ s ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝 p.1, (s, p.2) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    have h2 : ∀ᶠ s in 𝓝 p.1, s ≠ 0 := isOpen_ne.mem_nhds ht0
    exact h1.and h2
  have heq : (fun s => divT k F (s, p.2)) =ᶠ[𝓝 p.1] fun s => F (s, p.2) / s ^ k := by
    filter_upwards [hne] with s hs
    simp [divT, hs.2]
  have hdf : HasDerivAt (fun s => F (s, p.2)) (fderiv ℝ F p (1, 0)) p.1 :=
    hasDerivAt_fst (((hF 1).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
  have hpow : HasDerivAt (fun s : ℝ => s ^ k) ((k : ℝ) * p.1 ^ (k - 1)) p.1 := by
    simpa using hasDerivAt_pow k p.1
  have hq := (hdf.div hpow (pow_ne_zero k ht0)).congr_of_eventuallyEq heq
  refine hq.congr_deriv ?_
  simp only [divT, ht0, ↓reduceIte]
  have hpne : p.1 ≠ 0 := ht0
  cases k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, sub_zero, one_pow, div_one, zero_add, pow_one]
    ring_nf; field_simp [hpne]
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hpne]
    ring

lemma contDiffOn_divT {r : ℕ} :
    ∀ (m k : ℕ) {a b : ℝ} {V : Set (Fin r → ℝ)} {F : ℝ × (Fin r → ℝ) → ℝ},
      a < 0 → 0 < b → IsOpen V →
      (∀ M : ℕ, ContDiffOn ℝ M F (Ioo a b ×ˢ V)) →
      (∀ j < k, ∀ y ∈ V, iteratedDeriv j (fun s => F (s, y)) 0 = 0) →
      ContDiffOn ℝ m (divT k F) (Ioo a b ×ˢ V) := by
  intro m
  induction m with
  | zero =>
    intro k a b V F ha hb hV hF hvan
    exact contDiffOn_zero.mpr (continuousOn_divT ha hb hV k hF hvan)
  | succ m ih =>
    intro k a b V F ha hb hV hF hvan
    have hU : IsOpen (Ioo a b ×ˢ V) := isOpen_Ioo.prod hV
    let Ht : ℝ × (Fin r → ℝ) → ℝ := fun q => q.1 * fderiv ℝ F q (1, 0) - (k : ℝ) * F q
    let Hj : Fin r → ℝ × (Fin r → ℝ) → ℝ := fun j q => fderiv ℝ F q (0, Pi.single j 1)
    let Lt : ℝ × (Fin r → ℝ) → ℝ := divT (k + 1) Ht
    let Lj : Fin r → ℝ × (Fin r → ℝ) → ℝ := fun j => divT k (Hj j)
    let L : ℝ × (Fin r → ℝ) → (ℝ × (Fin r → ℝ)) →L[ℝ] ℝ := fun p =>
      Lt p • ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ) +
        ∑ j : Fin r, Lj j p •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)))
    have hHt_smooth : ∀ M : ℕ, ContDiffOn ℝ M Ht (Ioo a b ×ˢ V) := fun M =>
      (contDiffOn_fst.mul (((hF (M + 1)).fderiv_of_isOpen hU
        (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const)).sub
        (contDiffOn_const.mul (hF M))
    have hHt_van : ∀ j < k + 1, ∀ y ∈ V, iteratedDeriv j (fun s => Ht (s, y)) 0 = 0 := by
      intro j hj y hy
      have hslice : ∀ M : ℕ, ContDiffOn ℝ M (fun s => F (s, y)) (Ioo a b) := fun M =>
        (hF M).comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs => ⟨hs, hy⟩)
      have heq : (fun s => Ht (s, y)) =ᶠ[𝓝 0]
          fun s => s * deriv (fun u => F (u, y)) s - (k : ℝ) * F (s, y) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ha, hb⟩] with s hs
        dsimp only [Ht]
        rw [deriv_fst_eq (((hF 1).contDiffAt (hU.mem_nhds ⟨hs, hy⟩)).differentiableAt one_ne_zero)]
      rw [iteratedDeriv_eq_of_eventuallyEq heq]
      exact iteratedDeriv_euler_vanish isOpen_Ioo ⟨ha, hb⟩ hslice k
        (fun l hl => hvan l hl y hy) j hj
    have hHj_smooth : ∀ j : Fin r, ∀ M : ℕ, ContDiffOn ℝ M (Hj j) (Ioo a b ×ˢ V) := fun j M =>
      ((hF (M + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const
    have hHj_van : ∀ j : Fin r, ∀ l < k, ∀ y ∈ V,
        iteratedDeriv l (fun s => Hj j (s, y)) 0 = 0 := by
      intro j l hl y hy
      have h0y : ((0 : ℝ), y) ∈ Ioo a b ×ˢ V := ⟨⟨ha, hb⟩, hy⟩
      have hcomm := iteratedDeriv_partial_comm hU hF (Pi.single j 1) l h0y
      dsimp only [Hj]
      rw [hcomm]
      have hconst : (fun q : Fin r → ℝ =>
          iteratedDeriv l (fun s => F (s, q)) 0) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hV.mem_nhds hy] with q hq
        exact hvan l hl q hq
      have hc : HasFDerivAt (fun q : Fin r → ℝ => iteratedDeriv l (fun s => F (s, q)) 0)
          (0 : (Fin r → ℝ) →L[ℝ] ℝ) y :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hconst
      have hG1 : DifferentiableAt ℝ (fun p : ℝ × (Fin r → ℝ) =>
          iteratedDeriv l (fun s => F (s, p.2)) p.1) ((0 : ℝ), y) :=
        ((contDiffOn_iteratedDeriv_fst hU hF l 1).contDiffAt (hU.mem_nhds h0y)).differentiableAt
          one_ne_zero
      have hchain : HasFDerivAt (fun q : Fin r → ℝ => iteratedDeriv l (fun s => F (s, q)) 0)
          ((fderiv ℝ (fun p : ℝ × (Fin r → ℝ) =>
            iteratedDeriv l (fun s => F (s, p.2)) p.1) (0, y)).comp
              ((0 : (Fin r → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin r → ℝ)))) y :=
        HasFDerivAt.comp (𝕜 := ℝ) y hG1.hasFDerivAt ((hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y))
      have hzero := congrArg (fun M => M (Pi.single j 1)) (hchain.unique hc)
      simpa using hzero
    have hLt_cm : ContDiffOn ℝ m Lt (Ioo a b ×ˢ V) := ih (k + 1) ha hb hV hHt_smooth hHt_van
    have hLj_cm : ∀ j : Fin r, ContDiffOn ℝ m (Lj j) (Ioo a b ×ˢ V) :=
      fun j => ih k ha hb hV (hHj_smooth j) (hHj_van j)
    have hL_cm : ContDiffOn ℝ m L (Ioo a b ×ˢ V) :=
      (hLt_cm.smul contDiffOn_const).add
        (ContDiffOn.sum fun j _ => (hLj_cm j).smul contDiffOn_const)
    have hfd_eval : ∀ (p : ℝ × (Fin r → ℝ)) (hp : p ∈ Ioo a b ×ˢ V) (v : ℝ × (Fin r → ℝ)),
        fderiv ℝ F p v = v.1 * fderiv ℝ F p (1, 0) + ∑ j : Fin r, v.2 j * Hj j p := by
      intro p _ v
      have hv : v = v.1 • (1, (0 : Fin r → ℝ)) + ∑ j : Fin r, v.2 j • ((0 : ℝ), Pi.single j 1) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · ext i
          simp [Prod.snd_sum, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, Hj]
    have hhas : ∀ p ∈ Ioo a b ×ˢ V, HasFDerivAt (divT k F) (L p) p := by
      intro p hp
      by_cases ht0 : p.1 = 0
      · -- Case p = (0, y0)
        have hp_eq : p = (0, p.2) := Prod.ext ht0 rfl
        rw [hp_eq]
        have h0p : ((0 : ℝ), p.2) ∈ Ioo a b ×ˢ V := hp_eq ▸ hp
        let G : ℝ × (Fin r → ℝ) → ℝ := fun q =>
          iteratedDeriv k (fun s => F (s, q.2)) q.1 / (k.factorial : ℝ)
        have hG_smooth : ∀ M : ℕ, ContDiffOn ℝ M G (Ioo a b ×ˢ V) := fun M =>
          (contDiffOn_iteratedDeriv_fst hU hF k M).div_const _
        have hG_diff : DifferentiableAt ℝ G (0, p.2) :=
          ((hG_smooth 1).contDiffAt (hU.mem_nhds h0p)).differentiableAt one_ne_zero
        have hslice_fd : HasFDerivAt (fun h : ℝ × (Fin r → ℝ) => divT k F (0, p.2 + h.2))
            (∑ j : Fin r, Lj j (0, p.2) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).comp
                (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)))) (0 : ℝ × (Fin r → ℝ)) := by
          have hlin : HasFDerivAt (fun h : ℝ × (Fin r → ℝ) => ((0 : ℝ), p.2 + h.2))
              ((0 : (ℝ × (Fin r → ℝ)) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)))
              (0 : ℝ × (Fin r → ℝ)) :=
            (hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_snd.const_add p.2)
          have hcomp := (show DifferentiableAt ℝ G ((0 : ℝ), p.2 + (0 : Fin r → ℝ)) by simpa using hG_diff).hasFDerivAt.comp
            (0 : ℝ × (Fin r → ℝ)) hlin
          have hEqG : (fun h : ℝ × (Fin r → ℝ) => divT k F (0, p.2 + h.2)) =
              fun h => G (0, p.2 + h.2) := by
            ext h; simp [divT, G]
          rw [hEqG]
          refine hcomp.congr_fderiv ?_
          apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            zero_apply, ContinuousLinearMap.coe_snd',
            sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          have hdy : ((0 : ℝ), dy) = ∑ j : Fin r, dy j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
            apply Prod.ext
            · simp [Prod.fst_sum]
            · ext i; simp [Prod.snd_sum, Pi.single_apply]
          rw [hdy, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm (Lj j (0, p.2)) (dy j)]
          congr 1
          have hG0 : fderiv ℝ G (0, p.2) (0, Pi.single j 1) =
              fderiv ℝ (fun q => iteratedDeriv k (fun s => F (s, q.2)) q.1) (0, p.2)
                (0, Pi.single j 1) / (k.factorial : ℝ) := by
            have h1 : DifferentiableAt ℝ
                (fun q => iteratedDeriv k (fun s => F (s, q.2)) q.1) (0, p.2) :=
              ((contDiffOn_iteratedDeriv_fst hU hF k 1).contDiffAt
                (hU.mem_nhds h0p)).differentiableAt one_ne_zero
            change fderiv ℝ (fun q : ℝ × (Fin r → ℝ) =>
              iteratedDeriv k (fun s => F (s, q.2)) q.1 / (k.factorial : ℝ)) (0, p.2) (0, Pi.single j 1) = _
            have hfun_eq : (fun q : ℝ × (Fin r → ℝ) =>
                iteratedDeriv k (fun s => F (s, q.2)) q.1 / (k.factorial : ℝ)) =
              fun q => ((k.factorial : ℝ)⁻¹) * iteratedDeriv k (fun s => F (s, q.2)) q.1 :=
              funext fun q => by ring
            rw [hfun_eq]
            rw [fderiv_const_mul h1, smul_apply, smul_eq_mul]
            ring
          rw [add_zero, hG0, ← iteratedDeriv_partial_comm hU hF (Pi.single j 1) k h0p]
          simp [Lj, Hj, divT]
        have hTerm1_o : (fun h : ℝ × (Fin r → ℝ) =>
            divT k F (h.1, p.2 + h.2) - divT k F (0, p.2 + h.2) - h.1 * Lt (0, p.2)) =o[𝓝 0] id := by
          have hLt_cont : ContinuousAt Lt (0, p.2) :=
            (continuousOn_divT ha hb hV (k + 1) hHt_smooth hHt_van).continuousAt (hU.mem_nhds h0p)
          have hdiv_cont : ContinuousOn (divT k F) (Ioo a b ×ˢ V) :=
            continuousOn_divT ha hb hV k hF hvan
          rw [Asymptotics.isLittleO_iff]
          intro c hc
          obtain ⟨δ1, hδ1pos, hδ1⟩ := Metric.continuousAt_iff.mp hLt_cont c hc
          obtain ⟨δ2, hδ2pos, hδ2⟩ := Metric.isOpen_iff.mp hU (0, p.2) h0p
          refine Metric.eventually_nhds_iff.mpr ⟨min δ1 δ2, lt_min hδ1pos hδ2pos, fun h hdist => ?_⟩
          simp only [dist_zero_right] at hdist
          have hd1 : ‖h‖ < δ1 := lt_of_lt_of_le hdist (min_le_left _ _)
          have hd2 : ‖h‖ < δ2 := lt_of_lt_of_le hdist (min_le_right _ _)
          have hmem_h : (h.1, p.2 + h.2) ∈ Ioo a b ×ˢ V := by
            apply hδ2
            rw [Metric.mem_ball, dist_eq_norm]
            have : (h.1, p.2 + h.2) - (0, p.2) = h := by ext <;> simp
            rw [this]; exact hd2
          have hmem_0 : ((0 : ℝ), p.2 + h.2) ∈ Ioo a b ×ˢ V := by
            apply hδ2
            rw [Metric.mem_ball, dist_eq_norm]
            have : ((0 : ℝ), p.2 + h.2) - (0, p.2) = (0, h.2) := by ext <;> simp
            rw [this]
            calc ‖((0 : ℝ), h.2)‖ = ‖h.2‖ := by simp [Prod.norm_def]
              _ ≤ ‖h‖ := norm_snd_le h
              _ < δ2 := hd2
          by_cases hh1 : h.1 = 0
          · simp [hh1, mul_nonneg (le_of_lt hc) (norm_nonneg h)]
          · have hsub : uIcc 0 h.1 ⊆ Ioo a b := by
              intro s hs
              rw [mem_uIcc] at hs
              rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;>
                exact ⟨by linarith [hmem_h.1.1, hmem_0.1.1], by linarith [hmem_h.1.2, hmem_0.1.2]⟩
            have hfc : ContinuousOn (fun s => divT k F (s, p.2 + h.2)) (uIcc 0 h.1) :=
              hdiv_cont.comp (continuousOn_id.prodMk continuousOn_const)
                (fun s hs => ⟨hsub hs, hmem_h.2⟩)
            have hmvt : ∃ ξ : ℝ, |ξ| ≤ |h.1| ∧
                divT k F (h.1, p.2 + h.2) - divT k F (0, p.2 + h.2) = h.1 * Lt (ξ, p.2 + h.2) := by
              rcases lt_or_gt_of_ne hh1 with hneg | hpos
              · have hIcc : Icc h.1 0 = uIcc 0 h.1 := by rw [uIcc_of_ge (le_of_lt hneg)]
                have hfd_s : ∀ s ∈ Ioo h.1 0,
                    HasDerivAt (fun u => divT k F (u, p.2 + h.2)) (Lt (s, p.2 + h.2)) s := fun s hs =>
                  hasDerivAt_divT_ne hU k hF (p := (s, p.2 + h.2)) ⟨⟨by linarith [hmem_h.1.1, hs.1], by linarith [hmem_0.1.2, hs.2]⟩, hmem_h.2⟩ (ne_of_lt hs.2)
                obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_slope (fun s => divT k F (s, p.2 + h.2))
                  hneg (hIcc ▸ hfc) (fun s hs => (hfd_s s hs).differentiableAt.differentiableWithinAt)
                have hdξ : deriv (fun u => divT k F (u, p.2 + h.2)) ξ = Lt (ξ, p.2 + h.2) :=
                  (hfd_s ξ hξ).deriv
                rw [hdξ, zero_sub] at heq
                refine ⟨ξ, ?_, ?_⟩
                · rw [abs_of_neg hξ.2, abs_of_neg hneg]; linarith [hξ.1]
                · field_simp [hh1] at heq; linarith
              · have hIcc : Icc 0 h.1 = uIcc 0 h.1 := by rw [uIcc_of_le (le_of_lt hpos)]
                have hfd_s : ∀ s ∈ Ioo 0 h.1,
                    HasDerivAt (fun u => divT k F (u, p.2 + h.2)) (Lt (s, p.2 + h.2)) s := fun s hs =>
                  hasDerivAt_divT_ne hU k hF (p := (s, p.2 + h.2)) ⟨⟨by linarith [hmem_0.1.1, hs.1], by linarith [hmem_h.1.2, hs.2]⟩, hmem_h.2⟩ (ne_of_gt hs.1)
                obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_slope (fun s => divT k F (s, p.2 + h.2))
                  hpos (hIcc ▸ hfc) (fun s hs => (hfd_s s hs).differentiableAt.differentiableWithinAt)
                have hdξ : deriv (fun u => divT k F (u, p.2 + h.2)) ξ = Lt (ξ, p.2 + h.2) :=
                  (hfd_s ξ hξ).deriv
                rw [hdξ, sub_zero] at heq
                refine ⟨ξ, ?_, ?_⟩
                · rw [abs_of_pos hξ.1, abs_of_pos hpos]; exact le_of_lt hξ.2
                · field_simp [hh1] at heq; linarith
            obtain ⟨ξ, hξlt, hξeq⟩ := hmvt
            have hξdist : dist (ξ, p.2 + h.2) (0, p.2) < δ1 := by
              simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
              have h1 : |h.1| ≤ ‖h‖ := norm_fst_le h
              have h2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
              exact ⟨lt_of_le_of_lt (le_trans hξlt h1) hd1,
                lt_of_le_of_lt (by simpa [dist_eq_norm] using h2) hd1⟩
            have hLt_bd : |Lt (ξ, p.2 + h.2) - Lt (0, p.2)| ≤ c :=
              le_of_lt (by simpa [Real.dist_eq] using hδ1 hξdist)
            rw [hξeq, Real.norm_eq_abs, show h.1 * Lt (ξ, p.2 + h.2) - h.1 * Lt (0, p.2) =
              h.1 * (Lt (ξ, p.2 + h.2) - Lt (0, p.2)) by ring, abs_mul]
            calc |h.1| * |Lt (ξ, p.2 + h.2) - Lt (0, p.2)|
                ≤ ‖h‖ * c := mul_le_mul (norm_fst_le h) hLt_bd (abs_nonneg _) (norm_nonneg h)
              _ = c * ‖h‖ := mul_comm _ _
        have hsum_o : (fun h : ℝ × (Fin r → ℝ) =>
            divT k F ((0, p.2) + h) - divT k F (0, p.2) - L (0, p.2) h) =o[𝓝 0] id := by
          have h2_o : (fun h : ℝ × (Fin r → ℝ) =>
              divT k F (0, p.2 + h.2) - divT k F (0, p.2) -
                ∑ j : Fin r, h.2 j * Lj j (0, p.2)) =o[𝓝 0] id := by
            have h0o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hslice_fd
            simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] at h0o
            refine h0o.congr_left fun h => ?_
            simp only [zero_add, Prod.snd_zero, add_zero]
            have hsm : ∑ x : Fin r, h.2 x * Lj x (0, p.2) = ∑ x : Fin r, Lj x (0, p.2) * h.2 x :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
            rw [hsm]
          refine (hTerm1_o.add h2_o).congr_left fun h => ?_
          simp only [L, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul]
          have hfst : ((0 : ℝ), p.2) + h = (h.1, p.2 + h.2) := by ext <;> simp
          rw [hfst]
          have hsum_eq : ∑ x : Fin r, h.2 x * Lj x (0, p.2) = ∑ x : Fin r, Lj x (0, p.2) * h.2 x :=
            Finset.sum_congr rfl fun x _ => mul_comm _ _
          linarith [hsum_eq]
        exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr hsum_o
      · -- Case p.1 ≠ 0
        have hopen_ne : IsOpen ((Ioo a b ×ˢ V) ∩ {q : ℝ × (Fin r → ℝ) | q.1 ≠ 0}) :=
          hU.inter (isOpen_ne.preimage continuous_fst)
        have heq : divT k F =ᶠ[𝓝 p] fun q => F q / q.1 ^ k := by
          filter_upwards [hopen_ne.mem_nhds ⟨hp, ht0⟩] with q hq
          simp only [divT, if_neg hq.2]
        have hf : HasFDerivAt F (fderiv ℝ F p) p :=
          (((hF 1).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
        have hp' : HasFDerivAt (fun q : ℝ × (Fin r → ℝ) => q.1 ^ k)
            (((k : ℝ) * p.1 ^ (k - 1)) • ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)) p := by
          have := (hasDerivAt_pow k p.1).hasFDerivAt.comp p hasFDerivAt_fst
          refine this.congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro v
          simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
        have hinv : HasFDerivAt (fun q : ℝ × (Fin r → ℝ) => (q.1 ^ k)⁻¹)
            ((-((p.1 ^ k) ^ 2)⁻¹) • (((k : ℝ) * p.1 ^ (k - 1)) • ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ))) p :=
          (hasDerivAt_inv (pow_ne_zero k ht0)).hasFDerivAt.comp p hp' |>.congr_fderiv (by
            apply ContinuousLinearMap.ext; intro v
            simp [ContinuousLinearMap.toSpanSingleton_apply]; ring)
        have hq : HasFDerivAt (divT k F)
            (F p • ((-((p.1 ^ k) ^ 2)⁻¹) • (((k : ℝ) * p.1 ^ (k - 1)) • ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ))) +
              (p.1 ^ k)⁻¹ • fderiv ℝ F p) p :=
          ((hf.mul hinv).congr_of_eventuallyEq (heq.trans (Eventually.of_forall fun q => div_eq_mul_inv _ _)))
        refine hq.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro v
        simp only [L, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, Lt, Lj, divT, ht0, ↓reduceIte, Ht, Hj]
        rw [hfd_eval p hp v]
        cases k with
        | zero =>
          simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, sub_zero, one_pow, inv_one,
            zero_add, pow_one, Hj, div_eq_mul_inv]
          have hcancel : p.1 * (fderiv ℝ F p) (1, 0) * p.1⁻¹ = (fderiv ℝ F p) (1, 0) := by field_simp [ht0]
          rw [hcancel]
          have hsm : ∑ x : Fin r, v.2 x * (fderiv ℝ F p) (0, Pi.single x 1) =
              ∑ x : Fin r, (fderiv ℝ F p) (0, Pi.single x 1) * v.2 x :=
            Finset.sum_congr rfl fun x _ => mul_comm _ _
          linarith [hsm]
        | succ k =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Hj]
          have h1 : (p.1 * (fderiv ℝ F p) (1, 0) - ((k : ℝ) + 1) * F p) / p.1 ^ (k + 2) * v.1 =
              F p * (-((p.1 ^ (k + 1)) ^ 2)⁻¹ * (((k : ℝ) + 1) * p.1 ^ k * v.1)) +
              (p.1 ^ (k + 1))⁻¹ * (v.1 * (fderiv ℝ F p) (1, 0)) := by
            field_simp [ht0]; ring
          have h2 : ∑ x : Fin r, (fderiv ℝ F p) (0, Pi.single x 1) / p.1 ^ (k + 1) * v.2 x =
              (p.1 ^ (k + 1))⁻¹ * ∑ x : Fin r, v.2 x * (fderiv ℝ F p) (0, Pi.single x 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [ht0]
          rw [mul_add, h1, h2]; ring
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro p hp
    exact ⟨Ioo a b ×ˢ V, nhdsWithin_le_nhds (hU.mem_nhds hp), by simp, L,
      fun q hq => (hhas q hq).hasFDerivWithinAt, hL_cm⟩

/-! ### 4. Flatness cancellation for `x_i * h(x)` via symmetry of iterated Fréchet derivatives -/

lemma iteratedFDeriv_swap01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {h : E → ℝ} (hh : ∀ m : ℕ, ContDiffOn ℝ m h U)
    {n : ℕ} {x : E} (hx : x ∈ U) (v : Fin (n + 2) → E) :
    iteratedFDeriv ℝ (n + 2) h x (v ∘ Equiv.swap (0 : Fin (n + 2)) 1) =
      iteratedFDeriv ℝ (n + 2) h x v := by
  let g : E → ℝ := fun y => iteratedFDeriv ℝ n h y (Fin.tail (Fin.tail v))
  have hg_cd : ∀ m : ℕ, ContDiffOn ℝ m g U := fun m => by
    have hcm : ContDiffOn ℝ m (iteratedFDeriv ℝ n h) U := by
      have : ∀ (k : ℕ) (m : ℕ), ContDiffOn ℝ m (iteratedFDeriv ℝ k h) U := by
        intro k
        induction k with
        | zero =>
          intro m
          let hiso := (continuousMultilinearCurryFin0 ℝ E ℝ).symm
          exact (hiso.contDiff.comp_contDiffOn (hh m)).congr fun y _ => by
            ext a; simp only [Function.comp_apply, iteratedFDeriv_zero_apply, hiso,
              continuousMultilinearCurryFin0_symm_apply]; rfl
        | succ k ihk =>
          intro m
          have hfd : ContDiffOn ℝ m (fderiv ℝ (iteratedFDeriv ℝ k h)) U :=
            (ihk (m + 1)).fderiv_of_isOpen hU (by push_cast; rfl)
          have hcd : ContDiffOn ℝ m
              (fun y => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm
                (fderiv ℝ (iteratedFDeriv ℝ k h) y)) U :=
            let e : (E →L[ℝ] E [×k]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E [×k + 1]→L[ℝ] ℝ) :=
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm
            (e.contDiff.comp_contDiffOn hfd).congr fun y _ => rfl
          exact hcd.congr fun y _ => rfl
      exact this n m
    let heval : (E [×n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (Fin.tail (Fin.tail v))
    exact (heval.contDiff.comp_contDiffOn hcm).congr fun y _ => rfl
  have heq_f : ∀ u1 u2 : E,
      iteratedFDeriv ℝ (n + 2) h x (Fin.cons u1 (Fin.cons u2 (Fin.tail (Fin.tail v)))) =
        fderiv ℝ (fderiv ℝ g) x u1 u2 := by
    intro u1 u2
    have hdiff_n : ∀ y ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ n h) y := fun y hy =>
      ((hh (n + 1)).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self n)
    have hg_fd : (fun y => iteratedFDeriv ℝ (n + 1) h y (Fin.cons u2 (Fin.tail (Fin.tail v)))) =ᶠ[𝓝 x]
        fun y => fderiv ℝ g y u2 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [(hdiff_n y hy).iteratedFDeriv_succ_apply_left']
      rfl
    have hdiff_n1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) h) x :=
      ((hh (n + 2)).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (n + 1))
    rw [hdiff_n1.iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [hg_fd.fderiv_eq]
    have hdiff_fdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (((hg_cd 2).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).contDiffAt
        (hU.mem_nhds hx)).differentiableAt one_ne_zero
    exact fderiv_clm_eval u2 hdiff_fdg
  have hsymm : IsSymmSndFDerivAt ℝ g x :=
    ((hg_cd 2).contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hv1 : v = Fin.cons (v 0) (Fin.cons (v 1) (Fin.tail (Fin.tail v))) := by
    ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  have hv2 : v ∘ Equiv.swap (0 : Fin (n + 2)) 1 =
      Fin.cons (v 1) (Fin.cons (v 0) (Fin.tail (Fin.tail v))) := by
    ext i
    refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun k => ?_) j) i
    simp only [Function.comp_apply, Fin.cons_succ, Fin.tail]
    have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := by simp
    have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [hv2, heq_f, hsymm (v 1) (v 0), ← heq_f, ← hv1]

lemma iteratedFDeriv_swap_adj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {h : E → ℝ} (hh : ∀ m : ℕ, ContDiffOn ℝ m h U) :
    ∀ {j : ℕ} {x : E}, x ∈ U → ∀ (a : ℕ) (ha : a + 1 < j) (v : Fin j → E),
      iteratedFDeriv ℝ j h x (v ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) =
        iteratedFDeriv ℝ j h x v := by
  intro j
  induction j with
  | zero => intro _ _ _ ha _; omega
  | succ j ih =>
    intro x hx a ha v
    cases a with
    | zero =>
      cases j with
      | zero => omega
      | succ n =>
        exact iteratedFDeriv_swap01 hU hh hx v
    | succ a =>
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j h) x :=
        ((hh (j + 1)).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self j)
      have hsw0 : (v ∘ Equiv.swap ⟨a + 1, by omega⟩ ⟨a + 2, ha⟩) 0 = v 0 := by
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne] <;> (intro he; have := congrArg Fin.val he; simp at this)
      have htail : Fin.tail (v ∘ Equiv.swap ⟨a + 1, by omega⟩ ⟨a + 2, ha⟩) =
          (Fin.tail v) ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ := by
        ext i
        simp only [Fin.tail, Function.comp_apply]
        congr 1
        by_cases h1 : i = ⟨a, by omega⟩
        · subst h1
          have hi : (⟨a, by omega⟩ : Fin j).succ = ⟨a + 1, by omega⟩ := rfl
          rw [hi, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
        · by_cases h2 : i = ⟨a + 1, by omega⟩
          · subst h2
            have hi : (⟨a + 1, by omega⟩ : Fin j).succ = ⟨a + 2, ha⟩ := rfl
            rw [hi, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
            · intro he; apply h1; apply Fin.ext; have hv := congrArg Fin.val he; change i.1 + 1 = a + 1 at hv; change i.1 = a; omega
            · intro he; apply h2; apply Fin.ext; have hv := congrArg Fin.val he; change i.1 + 1 = a + 2 at hv; change i.1 = a + 1; omega
      rw [hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left', hsw0, htail]
      have heq : (fun y => iteratedFDeriv ℝ j h y
            ((Fin.tail v) ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩)) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ j h y (Fin.tail v) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy a (by omega) (Fin.tail v)
      rw [heq.fderiv_eq]

lemma inv_of_adj_swap {E : Type*} {j : ℕ} (M : (Fin j → E) → ℝ)
    (hadj : ∀ (a : ℕ) (ha : a + 1 < j) (v : Fin j → E),
      M (v ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) = M v) :
    ∀ (σ : Equiv.Perm (Fin j)) (v : Fin j → E), M (v ∘ σ) = M v := by
  have hswap_lt : ∀ d (a b : Fin j), b.1 - a.1 = d → a.1 < b.1 →
      ∀ v : Fin j → E, M (v ∘ Equiv.swap a b) = M v := by
    intro d
    induction d with
    | zero => intro a b hd hlt; omega
    | succ d ih =>
      intro a b hd hlt v
      cases d with
      | zero =>
        have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by change b.1 = a.1 + 1; omega)
        rw [hb]
        exact hadj a.1 (by omega) v
      | succ d =>
        let a1 : Fin j := ⟨a.1 + 1, by omega⟩
        have hdecomp : Equiv.swap a b = Equiv.swap a a1 * (Equiv.swap a1 b * Equiv.swap a a1) := by
          ext i
          simp only [Equiv.Perm.mul_apply]
          have ha_ne_a1 : a ≠ a1 := fun he => by have hv := congrArg Fin.val he; dsimp [a1] at hv; omega
          have ha_ne_b : a ≠ b := fun he => by have hv := congrArg Fin.val he; omega
          have ha1_ne_b : a1 ≠ b := fun he => by have hv := congrArg Fin.val he; dsimp [a1] at hv; omega
          by_cases h1 : i = a
          · subst h1
            rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne ha_ne_b.symm ha1_ne_b.symm]
          · by_cases h2 : i = a1
            · subst h2
              rw [Equiv.swap_apply_of_ne_of_ne ha_ne_a1.symm ha1_ne_b,
                Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne ha_ne_a1 ha_ne_b,
                Equiv.swap_apply_left]
            · by_cases h3 : i = b
              · subst h3
                rw [Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne ha_ne_b.symm ha1_ne_b.symm,
                  Equiv.swap_apply_right,
                  Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h3,
                  Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne h2 h3,
                  Equiv.swap_apply_of_ne_of_ne h1 h2]
        have h1 : ∀ w, M (w ∘ Equiv.swap a a1) = M w := fun w => hadj a.1 (by omega) w
        have h2 : ∀ w, M (w ∘ Equiv.swap a1 b) = M w :=
          fun w => ih a1 b (by dsimp [a1]; omega) (by dsimp [a1]; omega) w
        change M (v ∘ Equiv.swap a b) = M v
        rw [hdecomp]
        have hcomp : v ∘ (Equiv.swap a a1 * (Equiv.swap a1 b * Equiv.swap a a1)) =
            ((v ∘ Equiv.swap a a1) ∘ Equiv.swap a1 b) ∘ Equiv.swap a a1 := rfl
        rw [hcomp, h1, h2, h1]
  have hswap : ∀ (a b : Fin j) (v : Fin j → E), M (v ∘ Equiv.swap a b) = M v := by
    intro a b v
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact hswap_lt (b.1 - a.1) a b rfl hlt v
    · have : a = b := Fin.ext heq; subst this; simp
    · rw [Equiv.swap_comm]; exact hswap_lt (a.1 - b.1) b a rfl hgt v
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro v; rfl
  | swap_mul f a b _ ih =>
    intro v
    have : v ∘ (Equiv.swap a b * f) = (v ∘ Equiv.swap a b) ∘ f := rfl
    rw [this, ih, hswap]

lemma iteratedFDeriv_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {h : E → ℝ} (hh : ∀ m : ℕ, ContDiffOn ℝ m h U)
    {j : ℕ} {x : E} (hx : x ∈ U) (σ : Equiv.Perm (Fin j)) (v : Fin j → E) :
    iteratedFDeriv ℝ j h x (v ∘ σ) = iteratedFDeriv ℝ j h x v :=
  inv_of_adj_swap (fun w => iteratedFDeriv ℝ j h x w)
    (fun a ha w => iteratedFDeriv_swap_adj hU hh hx a ha w) σ v

lemma iteratedFDeriv_clm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (L : E →L[ℝ] ℝ) {h : E → ℝ}
    (hh : ∀ m : ℕ, ContDiffOn ℝ m h U) :
    ∀ (j : ℕ) {x : E}, x ∈ U → ∀ (v : Fin (j + 1) → E),
      iteratedFDeriv ℝ (j + 1) (fun y => L y * h y) x v =
        L x * iteratedFDeriv ℝ (j + 1) h x v +
          ∑ l : Fin (j + 1), L (v l) * iteratedFDeriv ℝ j h x (v ∘ l.succAbove) := by
  intro j
  induction j with
  | zero =>
    intro x hx v
    have hdh : DifferentiableAt ℝ h x :=
      ((hh 1).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hf : HasFDerivAt (fun y => L y * h y) (L x • fderiv ℝ h x + h x • L) x :=
      L.hasFDerivAt.mul hdh.hasFDerivAt
    have hd0 : DifferentiableAt ℝ (iteratedFDeriv ℝ 0 (fun y => L y * h y)) x :=
      ((L.contDiff.contDiffOn.mul (hh 1)).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.zero_lt_one)
    rw [hd0.iteratedFDeriv_succ_apply_left']
    have hfun : (fun y => iteratedFDeriv ℝ 0 (fun z => L z * h z) y (Fin.tail v)) = fun y => L y * h y := by
      ext y; simp [iteratedFDeriv_zero_apply]
    rw [hfun, hf.fderiv]
    simp only [iteratedFDeriv_zero_apply, add_apply, smul_apply, smul_eq_mul]
    have h0 : iteratedFDeriv ℝ (0 + 1) h x v = fderiv ℝ h x (v 0) := by
      have hdh0 : DifferentiableAt ℝ (iteratedFDeriv ℝ 0 h) x :=
        ((hh 1).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.zero_lt_one)
      rw [hdh0.iteratedFDeriv_succ_apply_left']
      have hfh : (fun y => iteratedFDeriv ℝ 0 h y (Fin.tail v)) = h := by
        ext y; simp [iteratedFDeriv_zero_apply]
      rw [hfh]
    rw [h0, Fin.sum_univ_one]; ring
  | succ j ih =>
    intro x hx v
    have hprod_cd : ∀ m : ℕ, ContDiffOn ℝ m (fun y => L y * h y) U :=
      fun m => L.contDiff.contDiffOn.mul (hh m)
    have hdiff_p : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) (fun y => L y * h y)) x :=
      ((hprod_cd (j + 2)).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self (j + 1))
    have hdiff_h : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) h) x :=
      ((hh (j + 2)).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self (j + 1))
    rw [hdiff_p.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℝ (j + 1) (fun z => L z * h z) y (Fin.tail v)) =ᶠ[𝓝 x]
        fun y => L y * iteratedFDeriv ℝ (j + 1) h y (Fin.tail v) +
          ∑ l : Fin (j + 1), L (Fin.tail v l) *
            iteratedFDeriv ℝ j h y ((Fin.tail v) ∘ l.succAbove) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy (Fin.tail v)
    rw [heq.fderiv_eq]
    have hd1 : HasFDerivAt (fun y => iteratedFDeriv ℝ (j + 1) h y (Fin.tail v))
        (fderiv ℝ (fun y => iteratedFDeriv ℝ (j + 1) h y (Fin.tail v)) x) x :=
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => E) ℝ (Fin.tail v)).hasFDerivAt.comp
        x hdiff_h.hasFDerivAt).differentiableAt).hasFDerivAt
    have hd_hj : DifferentiableAt ℝ (iteratedFDeriv ℝ j h) x :=
      ((hh (j + 1)).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self j)
    have hd_term : ∀ l : Fin (j + 1),
        HasFDerivAt (fun y => L (Fin.tail v l) * iteratedFDeriv ℝ j h y ((Fin.tail v) ∘ l.succAbove))
          (L (Fin.tail v l) •
            fderiv ℝ (fun y => iteratedFDeriv ℝ j h y ((Fin.tail v) ∘ l.succAbove)) x) x := by
      intro l
      have hd : DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ j h y ((Fin.tail v) ∘ l.succAbove)) x :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ
          ((Fin.tail v) ∘ l.succAbove)).hasFDerivAt.comp x hd_hj.hasFDerivAt).differentiableAt
      exact hd.hasFDerivAt.const_mul (L (Fin.tail v l))
    have hfd := ((L.hasFDerivAt.fun_mul hd1).fun_add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hd_term l)).fderiv
    rw [hfd]
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : v ∘ (0 : Fin (j + 2)).succAbove = Fin.tail v := by
      ext i; simp [Fin.succAbove_zero, Fin.tail]
    have hsucc : ∀ l : Fin (j + 1),
        fderiv ℝ (fun y => iteratedFDeriv ℝ j h y ((Fin.tail v) ∘ l.succAbove)) x (v 0) =
          iteratedFDeriv ℝ (j + 1) h x (v ∘ l.succ.succAbove) := by
      intro l
      rw [hd_hj.iteratedFDeriv_succ_apply_left']
      have hf0 : (v ∘ l.succ.succAbove) 0 = v 0 := by
        simp only [Function.comp_apply]
        rw [Fin.succAbove_of_castSucc_lt l.succ 0 (by simp [Fin.lt_def])]
        rfl
      have hft : Fin.tail (v ∘ l.succ.succAbove) = (Fin.tail v) ∘ l.succAbove := by
        ext i
        simp only [Fin.tail, Function.comp_apply]
        congr 1
        exact Fin.succ_succAbove_succ l i
      rw [hf0, hft]
    rw [h0, ← hdiff_h.iteratedFDeriv_succ_apply_left']
    have hsum_eq : ∑ l : Fin (j + 1),
        L (Fin.tail v l) *
          fderiv ℝ (fun y => iteratedFDeriv ℝ j h y ((Fin.tail v) ∘ l.succAbove)) x (v 0) =
        ∑ l : Fin (j + 1), L (v l.succ) * iteratedFDeriv ℝ (j + 1) h x (v ∘ l.succ.succAbove) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hsucc l]; rfl
    rw [hsum_eq]
    ring

lemma flat_of_coord_mul {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (h0U : (0 : Fin n → ℝ) ∈ U) (i : Fin n) {h : (Fin n → ℝ) → ℝ}
    (hh : ∀ m : ℕ, ContDiffOn ℝ m h U)
    (hvan : ∀ r ≤ k + 1, iteratedFDeriv ℝ r (fun x => x i * h x) 0 = 0) :
    ∀ j ≤ k, iteratedFDeriv ℝ j h 0 = 0 := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  let e : Fin n → ℝ := Pi.single i 1
  have hLe : L e = 1 := by simp [L, e]
  intro j hj
  ext v
  simp only [zero_apply]
  have hpure : ∀ (w : Fin j → (Fin n → ℝ)),
      (∀ a : Fin j, w a = e ∨ L (w a) = 0) → iteratedFDeriv ℝ j h 0 w = 0 := by
    intro w hw
    have heq0 : iteratedFDeriv ℝ (j + 1) (fun x => L x * h x) 0 (Fin.cons e w) = 0 := by
      change iteratedFDeriv ℝ (j + 1) (fun x => x i * h x) 0 (Fin.cons e w) = 0
      rw [hvan (j + 1) (by omega)]; simp
    rw [iteratedFDeriv_clm_mul hU L hh j h0U (Fin.cons e w)] at heq0
    have hL0 : L 0 = 0 := by simp [L]
    rw [hL0, zero_mul, zero_add] at heq0
    have hterm : ∀ l : Fin (j + 1),
        L (Fin.cons (α := fun _ => Fin n → ℝ) e w l) *
            iteratedFDeriv ℝ j h 0 ((Fin.cons (α := fun _ => Fin n → ℝ) e w) ∘ l.succAbove) =
          if (Fin.cons (α := fun _ => Fin n → ℝ) e w l = e) then iteratedFDeriv ℝ j h 0 w else 0 := by
      intro l
      refine Fin.cases ?_ ?_ l
      · simp only [Fin.cons_zero, hLe, one_mul, ↓reduceIte]
        congr 1
      · intro a
        simp only [Fin.cons_succ]
        rcases hw a with hwa | hwa
        · simp only [hwa, hLe, one_mul, ↓reduceIte]
          -- Define explicit permutation σ turning ((Fin.cons e w) ∘ a.succ.succAbove) into w
          let σfun : Fin j → Fin j := fun b =>
            if hb1 : b.1 < a.1 then ⟨b.1 + 1, by omega⟩
            else if hb2 : b.1 = a.1 then ⟨0, by omega⟩
            else b
          let σinv : Fin j → Fin j := fun b =>
            if hb1 : b.1 = 0 then a
            else if hb2 : b.1 ≤ a.1 then ⟨b.1 - 1, by omega⟩
            else b
          let σ : Equiv.Perm (Fin j) := ⟨σfun, σinv, by
            intro b; dsimp only [σfun, σinv]
            by_cases h1 : b.1 < a.1
            · rw [dif_pos h1, dif_neg (show ¬ (b.1 + 1 = 0) by omega), dif_pos (show b.1 + 1 ≤ a.1 by omega)]
              exact Fin.ext (Nat.add_sub_cancel b.1 1)
            · by_cases h2 : b.1 = a.1
              · rw [dif_neg h1, dif_pos h2, dif_pos rfl]
                exact Fin.ext h2.symm
              · rw [dif_neg h1, dif_neg h2, dif_neg (by omega), dif_neg (by omega)],
            by
            intro b; dsimp only [σfun, σinv]
            by_cases h1 : b.1 = 0
            · rw [dif_pos h1, dif_neg (show ¬ (a.1 < a.1) by omega), dif_pos rfl]
              exact Fin.ext (by change 0 = b.1; omega)
            · by_cases h2 : b.1 ≤ a.1
              · rw [dif_neg h1, dif_pos h2, dif_pos (show b.1 - 1 < a.1 by omega)]
                apply Fin.ext; change b.1 - 1 + 1 = b.1; omega
              · rw [dif_neg h1, dif_neg h2, dif_neg (by omega), dif_neg (by omega)]⟩
          have hcomp : ((Fin.cons e w) ∘ a.succ.succAbove) ∘ σ = w := by
            ext b
            dsimp only [Function.comp_apply, σ, Equiv.coe_fn_mk, σfun]
            by_cases h1 : b.1 < a.1
            · rw [dif_pos h1]
              have hlt : (⟨b.1 + 1, by omega⟩ : Fin j).castSucc < a.succ := by
                change b.1 + 1 < a.1 + 1; omega
              rw [Fin.succAbove_of_castSucc_lt a.succ _ hlt]
              rfl
            · by_cases h2 : b.1 = a.1
              · rw [dif_neg h1, dif_pos h2]
                have hlt : (⟨0, by omega⟩ : Fin j).castSucc < a.succ := by
                  change (0 : ℕ) < a.1 + 1; omega
                rw [Fin.succAbove_of_castSucc_lt a.succ _ hlt]
                have hb_eq : b = a := Fin.ext h2
                have heq_e : Fin.cons (α := fun _ => Fin n → ℝ) e w (⟨0, by omega⟩ : Fin j).castSucc = e := rfl
                rw [heq_e, hb_eq, hwa]
              · rw [dif_neg h1, dif_neg h2]
                have hle : a.succ ≤ b.castSucc := by
                  simp [Fin.le_def]; omega
                rw [Fin.succAbove_of_le_castSucc a.succ _ hle]
                rfl
          have hp := iteratedFDeriv_perm hU hh h0U σ ((Fin.cons (α := fun _ => Fin n → ℝ) e w) ∘ a.succ.succAbove)
          rw [hcomp] at hp
          exact hp.symm
        · have hne : w a ≠ e := by intro he; rw [he, hLe] at hwa; norm_num at hwa
          simp [hwa, hne]
    simp_rw [hterm] at heq0
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at heq0
    have h0mem : (0 : Fin (j + 1)) ∈ Finset.univ.filter (fun l : Fin (j + 1) => Fin.cons (α := fun _ => Fin n → ℝ) e w l = e) := by
      simp
    have hcard_pos : 0 < (Finset.univ.filter (fun l : Fin (j + 1) => Fin.cons (α := fun _ => Fin n → ℝ) e w l = e)).card :=
      Finset.card_pos.mpr ⟨0, h0mem⟩
    have hcast_ne : ((Finset.univ.filter (fun l : Fin (j + 1) => Fin.cons (α := fun _ => Fin n → ℝ) e w l = e)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos)
    exact (mul_eq_zero.mp heq0).resolve_left hcast_ne
  have hexpand : ∀ (m : ℕ), m ≤ j → ∀ (w : Fin j → (Fin n → ℝ)),
      (∀ a : Fin j, m ≤ a.1 → w a = e ∨ L (w a) = 0) → iteratedFDeriv ℝ j h 0 w = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ w hw; exact hpure w (fun a => hw a (Nat.zero_le _))
    | succ m ih =>
      intro hm w hw
      let idx : Fin j := ⟨m, by omega⟩
      have hdecomp : w idx = (w idx i) • e + (w idx - (w idx i) • e) := by abel
      have hupd : w = Function.update w idx ((w idx i) • e + (w idx - (w idx i) • e)) := by
        ext a; by_cases ha : a = idx
        · subst ha; rw [Function.update_self, ← hdecomp]
        · simp [ha]
      rw [hupd, (iteratedFDeriv ℝ j h 0).map_update_add, (iteratedFDeriv ℝ j h 0).map_update_smul]
      have h1 : iteratedFDeriv ℝ j h 0 (Function.update w idx e) = 0 := by
        apply ih (by omega)
        intro a ha
        by_cases hax : a = idx
        · subst hax; left; simp
        · simp only [Function.update_of_ne hax]
          exact hw a (by have : a.1 ≠ m := fun he => hax (Fin.ext he); omega)
      have h2 : iteratedFDeriv ℝ j h 0 (Function.update w idx (w idx - (w idx i) • e)) = 0 := by
        apply ih (by omega)
        intro a ha
        by_cases hax : a = idx
        · subst hax; right; simp [L, e]
        · simp only [Function.update_of_ne hax]
          exact hw a (by have : a.1 ≠ m := fun he => hax (Fin.ext he); omega)
      simp [h1, h2]
  exact hexpand j le_rfl v (fun a ha => absurd ha (not_le_of_gt a.2))

/-! ### 5. Coordinate projections and proof of `I^(k+1) = F_k` -/

noncomputable def projCLM (n : ℕ) (i : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x j => if j.1 < i.1 then x j else 0
      map_add' := fun x y => by ext j; dsimp; split_ifs <;> ring
      map_smul' := fun c x => by ext j; dsimp; split_ifs <;> ring }

lemma norm_projCLM_le (n : ℕ) (i : Fin (n + 1)) (x : Fin n → ℝ) :
    ‖projCLM n i x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => ?_
  change ‖if j.1 < i.1 then x j else 0‖ ≤ ‖x‖
  split_ifs
  · exact norm_le_pi_norm x j
  · simp [norm_nonneg]

lemma projCLM_zero (n : ℕ) (x : Fin n → ℝ) : projCLM n 0 x = 0 := by
  ext j; change (if j.1 < 0 then x j else 0) = 0; simp

lemma projCLM_last (n : ℕ) (x : Fin n → ℝ) : projCLM n (Fin.last n) x = x := by
  ext j; change (if j.1 < n then x j else 0) = x j; simp [j.2]

lemma projCLM_update_eq (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    Function.update (projCLM n i.castSucc x) i (x i) = projCLM n i.succ x := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    change x j = if j.1 < j.1 + 1 then x j else 0
    simp
  · rw [Function.update_of_ne hj]
    change (if j.1 < i.1 then x j else 0) = if j.1 < i.1 + 1 then x j else 0
    have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
    by_cases hlt : j.1 < i.1
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]

lemma projCLM_update_zero (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    Function.update (projCLM n i.castSucc x) i 0 = projCLM n i.castSucc x := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    change 0 = if j.1 < j.1 then x j else 0
    simp
  · rw [Function.update_of_ne hj]

lemma vanishIdeal_pow_le_flatIdeal (n k : ℕ) :
    OMA.S_mo_349112_c2.vanishIdeal n ^ (k + 1) ≤ OMA.S_mo_349112_c2.flatIdeal n k := by
  induction k with
  | zero =>
    rw [pow_one]
    intro x hx
    obtain ⟨f, hf, hxf, hf0⟩ := hx
    refine ⟨f, hf, hxf, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    ext m
    simp [iteratedFDeriv_zero_apply, hf0]
  | succ k ih =>
    rw [pow_succ']
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    obtain ⟨f, ⟨u, hu, h0u, hf⟩, haf, hf0⟩ := ha
    obtain ⟨g, ⟨v, hv, h0v, hg⟩, hbg, hg0⟩ := ih hb
    refine ⟨f * g, ⟨u ∩ v, hu.inter hv, ⟨h0u, h0v⟩,
      fun m => ((hf m).mono inter_subset_left).mul ((hg m).mono inter_subset_right)⟩,
      ?_, fun j hj => ?_⟩
    · change a.1 * b.1 = _
      rw [haf, hbg]; rfl
    · have hfu : ContDiffOn ℝ j f (u ∩ v) := (hf j).mono inter_subset_left
      have hgv : ContDiffOn ℝ j g (u ∩ v) := (hg j).mono inter_subset_right
      have hopen : IsOpen (u ∩ v) := hu.inter hv
      have h0uv : (0 : Fin n → ℝ) ∈ u ∩ v := ⟨h0u, h0v⟩
      have hle := norm_iteratedFDerivWithin_mul_le hfu hgv hopen.uniqueDiffOn h0uv (n := j) le_rfl
      have hfg_eq : iteratedFDerivWithin ℝ j (fun y => f y * g y) (u ∩ v) 0 =
          iteratedFDeriv ℝ j (f * g) 0 :=
        iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
          ((hfu.mul hgv).contDiffAt (hopen.mem_nhds h0uv)) h0uv
      have hsum : ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (u ∩ v) 0‖ *
            ‖iteratedFDerivWithin ℝ (j - i) g (u ∩ v) 0‖ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i = 0
        · subst hi
          have hfi : iteratedFDerivWithin ℝ 0 f (u ∩ v) 0 = iteratedFDeriv ℝ 0 f 0 :=
            iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
              ((hf 0).contDiffAt (hu.mem_nhds h0u)) h0uv
          have hf0' : iteratedFDeriv ℝ 0 f 0 = 0 := by
            ext m; simp [iteratedFDeriv_zero_apply, hf0]
          rw [hfi, hf0', norm_zero, mul_zero, zero_mul]
        · have hgi : iteratedFDerivWithin ℝ (j - i) g (u ∩ v) 0 =
              iteratedFDeriv ℝ (j - i) g 0 :=
            iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
              ((hg (j - i)).contDiffAt (hv.mem_nhds h0v)) h0uv
          rw [hgi, hg0 (j - i) (by omega), norm_zero, mul_zero]
      rw [hfg_eq, hsum] at hle
      exact norm_le_zero_iff.mp hle

lemma flatIdeal_le_vanishIdeal_pow (n k : ℕ) :
    OMA.S_mo_349112_c2.flatIdeal n k ≤ OMA.S_mo_349112_c2.vanishIdeal n ^ (k + 1) := by
  induction k with
  | zero =>
    rw [pow_one]
    intro x hx
    obtain ⟨f, hf, hxf, hf0⟩ := hx
    refine ⟨f, hf, hxf, ?_⟩
    have := congrArg (fun M => M Fin.elim0) (hf0 0 le_rfl)
    simpa [iteratedFDeriv_zero_apply] using this
  | succ k ih =>
    intro x hx
    obtain ⟨f, ⟨u, hu, h0u, hf⟩, hxf, hf0⟩ := hx
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hu 0 h0u
    let B : Set (Fin n → ℝ) := Metric.ball 0 ε
    have hBopen : IsOpen B := Metric.isOpen_ball
    have h0B : (0 : Fin n → ℝ) ∈ B := Metric.mem_ball_self hεpos
    let V : Set (ℝ × (Fin n → ℝ)) := Ioo (-ε) ε ×ˢ B
    have hVopen : IsOpen V := isOpen_Ioo.prod hBopen
    let Fi : Fin n → ℝ × (Fin n → ℝ) → ℝ := fun i p =>
      f (Function.update (projCLM n i.castSucc p.2) i p.1) - f (projCLM n i.castSucc p.2)
    have hFi_inB : ∀ i p, p ∈ V →
        Function.update (projCLM n i.castSucc p.2) i p.1 ∈ B ∧
        projCLM n i.castSucc p.2 ∈ B := by
      intro i p hp
      constructor
      · rw [Metric.mem_ball, dist_zero_right]
        refine (pi_norm_lt_iff hεpos).mpr fun j => ?_
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Real.norm_eq_abs]
          exact abs_lt.mpr hp.1
        · rw [Function.update_of_ne hj]
          have hnorm := norm_le_pi_norm (projCLM n i.castSucc p.2) j
          have hle := norm_projCLM_le n i.castSucc p.2
          have hlt : ‖p.2‖ < ε := by simpa [B, Metric.mem_ball, dist_zero_right] using hp.2
          exact lt_of_le_of_lt (le_trans hnorm hle) hlt
      · rw [Metric.mem_ball, dist_zero_right]
        have hlt : ‖p.2‖ < ε := by simpa [B, Metric.mem_ball, dist_zero_right] using hp.2
        exact lt_of_le_of_lt (norm_projCLM_le n i.castSucc p.2) hlt
    have hFi_smooth : ∀ i : Fin n, ∀ m : ℕ, ContDiffOn ℝ m (Fi i) V := by
      intro i m
      let map1 : (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun p => Function.update (projCLM n i.castSucc p.2) i p.1
            map_add' := fun p q => by
              ext j
              by_cases hj : j = i
              · subst hj; simp
              · simp only [Function.update_of_ne hj, Prod.snd_add, map_add, Pi.add_apply]
            map_smul' := fun c p => by
              ext j
              by_cases hj : j = i
              · subst hj; simp
              · simp only [Function.update_of_ne hj, Prod.smul_snd, map_smul, Pi.smul_apply,
                  smul_eq_mul, RingHom.id_apply] }
      let map2 : (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
        (projCLM n i.castSucc).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))
      exact ((hf m).comp map1.contDiff.contDiffOn (fun p hp => hball (hFi_inB i p hp).1)).sub
        ((hf m).comp map2.contDiff.contDiffOn (fun p hp => hball (hFi_inB i p hp).2))
    have hFi_van : ∀ i : Fin n, ∀ j < 1, ∀ y ∈ B,
        iteratedDeriv j (fun s => Fi i (s, y)) 0 = 0 := by
      intro i j hj y _
      have hj0 : j = 0 := by omega
      subst hj0
      simp [iteratedDeriv_zero, Fi, projCLM_update_zero]
    let hi : Fin n → (Fin n → ℝ) → ℝ := fun i x => divT 1 (Fi i) (x i, x)
    have hhi_smooth : ∀ i : Fin n, ∀ m : ℕ, ContDiffOn ℝ m (hi i) B := by
      intro i m
      have hd := contDiffOn_divT m 1 (by linarith) hεpos hBopen (hFi_smooth i) (hFi_van i)
      let embed : (Fin n → ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).prod
          (ContinuousLinearMap.id ℝ (Fin n → ℝ))
      refine hd.comp embed.contDiff.contDiffOn fun y hy => ?_
      have hlt : ‖y‖ < ε := by simpa [B, Metric.mem_ball, dist_zero_right] using hy
      exact ⟨abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm y i) hlt), hy⟩
    have hhi_mul : ∀ i : Fin n, ∀ y ∈ B,
        y i * hi i y = f (projCLM n i.succ y) - f (projCLM n i.castSucc y) := by
      intro i y _
      by_cases hyi : y i = 0
      · simp only [hyi, zero_mul]
        have hupd : projCLM n i.succ y = projCLM n i.castSucc y := by
          rw [← projCLM_update_eq, hyi, projCLM_update_zero]
        rw [hupd, sub_self]
      · simp only [hi, divT, hyi, ↓reduceIte, pow_one, Fi, projCLM_update_eq]
        field_simp [hyi]
    have hhi_flat : ∀ i : Fin n, ∀ j ≤ k, iteratedFDeriv ℝ j (hi i) 0 = 0 := by
      intro i
      refine flat_of_coord_mul hBopen h0B i (hhi_smooth i) ?_
      intro r hr
      have heq_f : (fun y => y i * hi i y) =ᶠ[𝓝 0]
          fun y => f (projCLM n i.succ y) - f (projCLM n i.castSucc y) := by
        filter_upwards [hBopen.mem_nhds h0B] with y hy
        exact hhi_mul i y hy
      rw [iteratedFDeriv_eq_of_eventuallyEq heq_f]
      have hproj_flat : ∀ a : Fin (n + 1), iteratedFDeriv ℝ r (f ∘ projCLM n a) 0 = 0 := by
        intro a
        let pre : Set (Fin n → ℝ) := (projCLM n a) ⁻¹' B
        have hpre_open : IsOpen pre := hBopen.preimage (projCLM n a).continuous
        have h0pre : (0 : Fin n → ℝ) ∈ pre := by show projCLM n a 0 ∈ B; rwa [map_zero]
        have hcomp_eq : iteratedFDerivWithin ℝ r (f ∘ projCLM n a) pre 0 =
            (iteratedFDerivWithin ℝ r f B (projCLM n a 0)).compContinuousLinearMap
              (fun _ => projCLM n a) :=
          (projCLM n a).iteratedFDerivWithin_comp_right ((hf r).mono hball)
            hBopen.uniqueDiffOn hpre_open.uniqueDiffOn h0pre le_rfl
        have hleft : iteratedFDerivWithin ℝ r (f ∘ projCLM n a) pre 0 =
            iteratedFDeriv ℝ r (f ∘ projCLM n a) 0 :=
          iteratedFDerivWithin_eq_iteratedFDeriv hpre_open.uniqueDiffOn
            ((((hf r).mono hball).comp (projCLM n a).contDiff.contDiffOn
              (fun y hy => hy)).contDiffAt (hpre_open.mem_nhds h0pre)) h0pre
        have hright : iteratedFDerivWithin ℝ r f B 0 = iteratedFDeriv ℝ r f 0 :=
          iteratedFDerivWithin_eq_iteratedFDeriv hBopen.uniqueDiffOn
            ((hf r).contDiffAt (hu.mem_nhds h0u)) h0B
        rw [← hleft, hcomp_eq, map_zero, hright, hf0 r hr]
        ext m; simp
      have h1_cd : ContDiffAt ℝ r (f ∘ projCLM n i.succ) 0 :=
        (((hf r).mono hball).comp (projCLM n i.succ).contDiff.contDiffOn
          (fun y hy => by
            rw [Metric.mem_ball, dist_zero_right]
            exact lt_of_le_of_lt (norm_projCLM_le n i.succ y)
              (by simpa [B, Metric.mem_ball, dist_zero_right] using hy))).contDiffAt (hBopen.mem_nhds h0B)
      have h2_cd : ContDiffAt ℝ r (f ∘ projCLM n i.castSucc) 0 :=
        (((hf r).mono hball).comp (projCLM n i.castSucc).contDiff.contDiffOn
          (fun y hy => by
            rw [Metric.mem_ball, dist_zero_right]
            exact lt_of_le_of_lt (norm_projCLM_le n i.castSucc y)
              (by simpa [B, Metric.mem_ball, dist_zero_right] using hy))).contDiffAt (hBopen.mem_nhds h0B)
      rw [show (fun y => f (projCLM n i.succ y) - f (projCLM n i.castSucc y)) =
        (f ∘ projCLM n i.succ) - (f ∘ projCLM n i.castSucc) from rfl]
      rw [iteratedFDeriv_sub_apply h1_cd h2_cd, hproj_flat i.succ, hproj_flat i.castSucc, sub_self]
    -- Represent each coordinate germ and each `hi` germ inside `smoothGerm n`
    let coordG : Fin n → OMA.S_mo_349112_c2.smoothGerm n := fun i =>
      ⟨((fun y : Fin n → ℝ => y i) : Filter.Germ _ ℝ),
        ⟨fun y => y i, ⟨univ, isOpen_univ, mem_univ 0,
          fun m => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.contDiffOn⟩,
          rfl⟩⟩
    let hiG : Fin n → OMA.S_mo_349112_c2.smoothGerm n := fun i =>
      ⟨((hi i) : Filter.Germ _ ℝ),
        ⟨hi i, ⟨B, hBopen, h0B, hhi_smooth i⟩, rfl⟩⟩
    have hx_eq : x = ∑ i : Fin n, coordG i * hiG i := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      have hsum_val : (∑ i : Fin n, (coordG i * hiG i).1) =
          ((fun y : Fin n → ℝ => ∑ i : Fin n, y i * hi i y) : Filter.Germ _ ℝ) := by
        change (∑ i : Fin n, ((fun y : Fin n → ℝ => y i * hi i y) : Filter.Germ (nhds (0 : Fin n → ℝ)) ℝ)) = _
        have : ∀ s : Finset (Fin n),
            ∑ i ∈ s, ((fun y : Fin n → ℝ => y i * hi i y) : Filter.Germ _ ℝ) =
              ((fun y : Fin n → ℝ => ∑ i ∈ s, y i * hi i y) : Filter.Germ (nhds (0 : Fin n → ℝ)) ℝ) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ihs =>
            rw [Finset.sum_cons, ihs]
            simp only [Finset.sum_cons]
            rfl
        exact this Finset.univ
      rw [hsum_val, hxf]
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [hBopen.mem_nhds h0B] with y hy
      have htelescope : ∑ i : Fin n, (f (projCLM n i.succ y) - f (projCLM n i.castSucc y)) =
          f (projCLM n (Fin.last n) y) - f (projCLM n 0 y) :=
        by
          have htel : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
              ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
            intro m
            induction m with
            | zero => intro g; simp
            | succ m ihm =>
              intro g
              rw [Fin.sum_univ_castSucc]
              have hrew : ∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc) =
                  ∑ i : Fin m, (g i.succ.castSucc - g i.castSucc.castSucc) :=
                Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
              rw [hrew, ihm (fun j => g j.castSucc)]
              simp only [Fin.castSucc_zero, Fin.succ_last]
              change g (Fin.last m).castSucc - g 0 + (g (Fin.last (m + 1)) - g (Fin.last m).castSucc) = _
              ring
          exact htel n (fun j => f (projCLM n j y))
      have hf0_val : f 0 = 0 := by
        have := congrArg (fun M => M Fin.elim0) (hf0 0 (Nat.zero_le _))
        simpa [iteratedFDeriv_zero_apply] using this
      calc f y = f (projCLM n (Fin.last n) y) - f (projCLM n 0 y) := by
            rw [projCLM_last, projCLM_zero, hf0_val, sub_zero]
        _ = ∑ i : Fin n, (f (projCLM n i.succ y) - f (projCLM n i.castSucc y)) := htelescope.symm
        _ = ∑ i : Fin n, y i * hi i y := Finset.sum_congr rfl fun i _ => (hhi_mul i y hy).symm
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hci : coordG i ∈ OMA.S_mo_349112_c2.vanishIdeal n :=
      ⟨fun y => y i, ⟨univ, isOpen_univ, mem_univ 0,
        fun m => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.contDiffOn⟩,
        rfl, rfl⟩
    have hhi_mem : hiG i ∈ OMA.S_mo_349112_c2.flatIdeal n k :=
      ⟨hi i, ⟨B, hBopen, h0B, hhi_smooth i⟩, rfl, hhi_flat i⟩
    have hpow : OMA.S_mo_349112_c2.vanishIdeal n ^ (k + 2) =
        OMA.S_mo_349112_c2.vanishIdeal n * OMA.S_mo_349112_c2.vanishIdeal n ^ (k + 1) := by
      rw [pow_succ']
    rw [hpow]
    exact Submodule.mul_mem_mul hci (ih hhi_mem)

lemma poly_div_X_pow :
    ∀ (p : Polynomial ℚ) (k : ℕ),
      (∀ j ≤ k, (Polynomial.derivative^[j] p).eval 0 = 0) →
      ∃ q : Polynomial ℚ, p = Polynomial.X ^ (k + 1) * q := by
  intro p k
  induction k generalizing p with
  | zero =>
    intro h
    have h0 : p.eval 0 = 0 := by simpa using h 0 le_rfl
    have hc0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
    exact ⟨q, by simpa using hq⟩
  | succ k ih =>
    intro h
    have h0 : p.eval 0 = 0 := by simpa using h 0 (Nat.zero_le _)
    have hc0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hr_van : ∀ j ≤ k, (Polynomial.derivative^[j] r).eval 0 = 0 := by
      intro j hj
      have hiter : ∀ (m : ℕ) (s : Polynomial ℚ),
          (Polynomial.derivative^[m + 1] (Polynomial.X * s)).eval 0 =
            ((m + 1 : ℕ) : ℚ) * (Polynomial.derivative^[m] s).eval 0 := by
        intro m
        induction m with
        | zero =>
          intro s; simp [Polynomial.derivative_mul]
        | succ m ihm =>
          intro s
          have hadd : ∀ (t : ℕ) (a b : Polynomial ℚ),
              Polynomial.derivative^[t] (a + b) =
                Polynomial.derivative^[t] a + Polynomial.derivative^[t] b := by
            intro t
            induction t with
            | zero => intro a b; rfl
            | succ t iht =>
              intro a b
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                Function.iterate_succ_apply', iht, map_add]
          have hder : Polynomial.derivative (Polynomial.X * s) =
              s + Polynomial.X * Polynomial.derivative s := by
            simp [Polynomial.derivative_mul]
          have hstep : Polynomial.derivative^[m + 2] (Polynomial.X * s) =
              Polynomial.derivative^[m + 1] s +
                Polynomial.derivative^[m + 1] (Polynomial.X * Polynomial.derivative s) := by
            rw [Function.iterate_succ_apply, hder, hadd]
          rw [hstep, Polynomial.eval_add, ihm (Polynomial.derivative s),
            Function.iterate_succ_apply (f := Polynomial.derivative) m s]
          push_cast; ring
      have heq0 : (Polynomial.derivative^[j + 1] (Polynomial.X * r)).eval 0 = 0 := by
        rw [← hr]; exact h (j + 1) (by omega)
      rw [hiter j r] at heq0
      have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp heq0).resolve_left hne
    obtain ⟨q, hq⟩ := ih r hr_van
    exact ⟨q, by rw [hr, hq, pow_succ']; ring⟩

end HadamardNoInt

theorem OMA.solution : type_of% @OMA.S_mo_349112_c2.main :=
  ⟨fun n k => le_antisymm
      (HadamardNoInt.vanishIdeal_pow_le_flatIdeal n k)
      (HadamardNoInt.flatIdeal_le_vanishIdeal_pow n k),
    HadamardNoInt.poly_div_X_pow⟩
