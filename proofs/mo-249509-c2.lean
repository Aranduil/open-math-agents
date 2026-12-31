import OMAStatements.S_mo_249509_c2

namespace OMA.P_mo_249509_c2
open OMA.S_mo_249509_c2 Set Filter Topology

abbrev P := Set.Ioi (0 : ℝ)

/-- The differential operator of the question. -/
noncomputable def L (F : ℝ → ℝ) (x : ℝ) : ℝ := F x - x * deriv F x - x ^ 2 * deriv (deriv F) x

/-- The function `a x + b / x`. -/
noncomputable def g (a b : ℝ) : P → ℝ := fun x => a * x + b * (x : ℝ)⁻¹

lemma hd {F : ℝ → ℝ} {n : WithTop ℕ∞} (h : ContDiffOn ℝ n F (Ioi 0)) (hn : n ≠ 0) {x : ℝ}
    (hx : 0 < x) : HasDerivAt F (deriv F x) x :=
  ((h.contDiffAt (Ioi_mem_nhds hx)).differentiableAt hn).hasDerivAt

lemma d1 {F : ℝ → ℝ} (h : ContDiffOn ℝ 2 F (Ioi 0)) : ContDiffOn ℝ 1 (deriv F) (Ioi 0) :=
  h.deriv_of_isOpen isOpen_Ioi le_rfl

lemma hi {n : WithTop ℕ∞} : ContDiffOn ℝ n (Inv.inv : ℝ → ℝ) (Ioi 0) :=
  (contDiffOn_inv ℝ).mono fun _ h => ne_of_gt h

lemma cont {F : ℝ → ℝ} (h : ContDiffOn ℝ 2 F (Ioi 0)) : ContinuousOn (L F) (Ioi 0) :=
  (h.continuousOn.sub (continuousOn_id.mul (d1 h).continuousOn)).sub
    ((continuousOn_id.pow 2).mul ((d1 h).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl))

lemma add1 {U V : ℝ → ℝ} (hU : ContDiffOn ℝ 1 U (Ioi 0)) (hV : ContDiffOn ℝ 1 V (Ioi 0))
    (s t : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y => s * U y + t * V y) x = s * deriv U x + t * deriv V x :=
  (((hd hU one_ne_zero hx).const_mul s).fun_add ((hd hV one_ne_zero hx).const_mul t)).deriv

lemma lin {U V : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioi 0)) (hV : ContDiffOn ℝ 2 V (Ioi 0))
    (s t : ℝ) {x : ℝ} (hx : 0 < x) : L (fun y => s * U y + t * V y) x = s * L U x + t * L V x := by
  have e : deriv (fun y => s * U y + t * V y) =ᶠ[𝓝 x] fun y => s * deriv U y + t * deriv V y :=
    eventually_of_mem (Ioi_mem_nhds hx) fun y hy =>
      add1 (hU.of_le one_le_two) (hV.of_le one_le_two) s t hy
  simp only [L, e.deriv_eq, e.eq_of_nhds, add1 (d1 hU) (d1 hV) s t hx]
  ring

lemma comb (a b : ℝ) {x : ℝ} (hx : 0 < x) : L (fun y => a * y + b * y⁻¹) x = 0 := by
  have h : deriv (deriv Inv.inv) x = _ := iter_deriv_inv 2 x
  refine (lin contDiffOn_id hi a b hx).trans ?_
  simp only [L, h]
  simp
  field_simp
  norm_num

lemma mem (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) : g a b ∈ cone := by
  refine ⟨fun x => ?_, fun y => a * y + b * y⁻¹, fun _ => rfl,
    (contDiffOn_const.mul contDiffOn_id).add (contDiffOn_const.mul hi),
    fun x hx => (comb a b hx).ge⟩
  have hx : (0:ℝ) < x := x.2
  rcases ha.eq_or_lt with rfl | _
  · rw [zero_add] at h
    simp only [g, zero_mul, zero_add]
    positivity
  · unfold g
    positivity

lemma const {f : ℝ → ℝ} (h : ∀ x : ℝ, 0 < x → HasDerivAt f 0 x) {x : ℝ} (hx : 0 < x) :
    f x = f 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h y hy).deriv) hx
    (mem_Ioi.2 one_pos)

lemma nn1 {a b : ℝ} (h : ∀ x : ℝ, 0 < x → 0 < a * x + b * x⁻¹) : 0 ≤ b := by
  refine ge_of_tendsto (f := fun x => a * x ^ 2 + b) (x := 𝓝[>] (0:ℝ))
    (((by fun_prop : Continuous fun x : ℝ => a * x ^ 2 + b).tendsto' 0 b (by simp)).mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
  have := mul_pos (h x hx) hx
  field_simp at this
  linarith

lemma nn {a b : ℝ} (h : ∀ x : ℝ, 0 < x → 0 < a * x + b * x⁻¹) : 0 ≤ a ∧ 0 ≤ b :=
  ⟨nn1 (a := b) fun x hx => by simpa [add_comm] using h x⁻¹ (inv_pos.2 hx), nn1 h⟩

/-- Positive solutions of the equation are nonnegative combinations of `x` and `1 / x`. -/
lemma ker {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Ioi 0)) (hp : ∀ x : ℝ, 0 < x → 0 < F x)
    (hD : ∀ x : ℝ, 0 < x → L F x = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ x : ℝ, 0 < x → F x = a * x + b * x⁻¹ := by
  have h1 := fun x (hx : (0:ℝ) < x) => hd hF two_ne_zero hx
  have A : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => (y * deriv F y + F y) / y) 0 x := fun x hx => by
    refine ((((hasDerivAt_id x).mul (hd (d1 hF) one_ne_zero hx)).add (h1 x hx)).div
      (hasDerivAt_id x) hx.ne').congr_deriv ?_
    have := hD x hx
    unfold L at this
    rw [div_eq_zero_iff]
    left
    simp only [id, Pi.add_apply, Pi.mul_apply]
    linear_combination -this
  set a := (deriv F 1 + F 1) / 2 with ha
  have B : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => y * F y - a * y ^ 2) 0 x := fun x hx => by
    have := const A hx
    rw [one_mul, div_one, div_eq_iff hx.ne'] at this
    refine (((hasDerivAt_id x).mul (h1 x hx)).sub ((hasDerivAt_pow 2 x).const_mul a)).congr_deriv ?_
    simp [ha]
    linear_combination this
  have e : ∀ x : ℝ, 0 < x → F x = a * x + (F 1 - a) * x⁻¹ := fun x hx => by
    have := const B hx
    field_simp
    linear_combination this
  obtain ⟨ha, hb⟩ := nn fun x hx => e x hx ▸ hp x hx
  exact ⟨_, _, ha, hb, e⟩

/-- If a positive combination of two members of the cone is `a x + b / x`, so is the first. -/
lemma fk {u v : P → ℝ} (hu : u ∈ cone) (hv : v ∈ cone) {s t a b : ℝ} (hs : 0 < s)
    (ht : 0 < t) (h : ∀ x : P, s * u x + t * v x = g a b x) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ s * p ≤ a ∧ s * q ≤ b ∧ u = g p q := by
  obtain ⟨pu, U, eU, hU, DU⟩ := hu
  obtain ⟨pv, V, eV, hV, DV⟩ := hv
  have z : ∀ x : ℝ, 0 < x → L U x = 0 := fun x hx => by
    have e : (fun y => s * U y + t * V y) =ᶠ[𝓝 x] fun y => a * y + b * y⁻¹ :=
      eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by
        have := h ⟨y, hy⟩
        rwa [← eU, ← eV] at this
    have : L (fun y => s * U y + t * V y) x = 0 := by
      refine .trans ?_ (comb a b hx)
      simp only [L, e.eq_of_nhds, e.deriv_eq, e.deriv.deriv_eq]
    rw [lin hU hV s t hx] at this
    have h1 : 0 ≤ L U x := DU x hx
    have h2 : 0 ≤ L V x := DV x hx
    have : s * L U x = 0 := by linarith [mul_nonneg hs.le h1, mul_nonneg ht.le h2]
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  obtain ⟨p, q, hp, hq, e⟩ := ker hU (fun x hx => eU ⟨x, hx⟩ ▸ pu _) z
  have eu : u = g p q := funext fun x => (eU x).symm.trans (e x x.2)
  obtain ⟨k1, k2⟩ := nn (a := a - s * p) (b := b - s * q) fun x hx => by
    have h1 := h ⟨x, hx⟩
    rw [eu] at h1
    have := mul_pos ht (pv ⟨x, hx⟩)
    simp only [g] at h1
    linarith
  exact ⟨p, q, hp, hq, by linarith, by linarith, eu⟩

lemma mid {f j k : P → ℝ} (hE : IsExtreme ℝ cone (ray f)) (hj : j ∈ cone) (hk : k ∈ cone)
    (e : ∀ x, j x + k x = 2 * f x) : j ∈ ray f :=
  hE.left_mem_of_mem_openSegment hj hk ⟨1, one_pos, (one_smul _ _).symm⟩
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext x
      simp
      linarith [e x]⟩

lemma sm (c a b : ℝ) : c • g a b = g (c * a) (c * b) := by
  ext x
  simp [g]
  ring

lemma ext (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) (h0 : a * b = 0) :
    IsExtremeRay cone (ray (g a b)) := by
  refine ⟨⟨_, mem a b ha hb h, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    rw [sm]
    exact mem _ _ (by positivity) (by positivity) (by rw [← mul_add]; positivity)
  · rintro u hu v hv _ ⟨c, hc, rfl⟩ ⟨s, t, hs, ht, -, e⟩
    rw [sm] at e
    obtain ⟨p, q, hp, hq, hpa, hqb, rfl⟩ := fk hu hv hs ht (congrFun e)
    have Z : ∀ p d e : ℝ, 0 ≤ p → 0 ≤ e → s * p ≤ c * d → d * e = 0 → p * e = 0 :=
      fun p d e hp he k k0 => by
        have := mul_le_mul_of_nonneg_right k he
        rw [mul_assoc c, k0, mul_zero] at this
        exact le_antisymm (by nlinarith) (mul_nonneg hp he)
    have pb := Z p a b hp hb hpa h0
    have qa := Z q b a hq ha hqb (by rwa [mul_comm])
    have u0 := hu.1 ⟨1, zero_lt_one' ℝ⟩
    simp [g] at u0
    refine ⟨(p + q) / (a + b), div_pos u0 h, funext fun x => ?_⟩
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff h.ne']
    linear_combination ((x:ℝ) - (x:ℝ)⁻¹) * (pb.trans qa.symm)

/-- An element of the cone that generates an extreme ray solves the equation. -/
lemma split {f : P → ℝ} (hE : IsExtreme ℝ cone (ray f)) {F : ℝ → ℝ} (eF : ∀ x : P, F x = f x)
    (hF : ContDiffOn ℝ 2 F (Ioi 0)) (hp : ∀ x : ℝ, 0 < x → 0 < F x)
    (hD : ∀ x : ℝ, 0 < x → 0 ≤ L F x) : ∀ x : ℝ, 0 < x → L F x = 0 := by
  intro x0 hx0
  by_contra hne
  have hpos := (hD x0 hx0).lt_of_ne' hne
  obtain ⟨φ, sub, K, φs, -, φ1⟩ := exists_contDiff_tsupport_subset (n := 2)
    (inter_mem (Ioo_mem_nhds hx0 (lt_add_one x0))
      (((cont hF).continuousAt (Ioi_mem_nhds hx0)).preimage_mem_nhds (Ioi_mem_nhds hpos)))
  have out : ∀ x ∉ tsupport φ, φ x = 0 ∧ L φ x = 0 := fun x hx => by
    have h1 := image_eq_zero_of_notMem_tsupport hx
    simp [L, h1, deriv_of_notMem_tsupport hx,
      deriv_of_notMem_tsupport (mt (tsupport_deriv_subset ·) hx)]
  have Ksub : tsupport φ ⊆ Ioi 0 := fun x hx => (sub hx).1.1
  obtain ⟨M, hM⟩ := K.isCompact.exists_bound_of_continuousOn
    (f := fun x => (φ x / F x, L φ x / L F x))
    ((φs.continuous.continuousOn.div (hF.continuousOn.mono Ksub)
      fun x hx => (hp x (Ksub hx)).ne').prodMk
      (((cont φs.contDiffOn).mono Ksub).div ((cont hF).mono Ksub) fun x hx => (sub hx).2.ne'))
  have B : ∀ x, |φ x / F x| ≤ |M| ∧ |L φ x / L F x| ≤ |M| := fun x => by
    by_cases hx : x ∈ tsupport φ
    · have := (hM x hx).trans (le_abs_self M)
      exact ⟨(norm_fst_le _).trans this, (norm_snd_le _).trans this⟩
    · simp [out x hx]
  have key : ∀ t G H : ℝ, |t| = (|M| + 1)⁻¹ → 0 < G → |H / G| ≤ |M| → 0 < G + t * H :=
    fun t G H ht hG h => by
      rw [abs_div, abs_of_pos hG, div_le_iff₀ hG] at h
      have : |t * H| < G := by
        rw [abs_mul, ht, inv_mul_lt_iff₀ (by positivity)]
        linarith
      linarith [neg_abs_le (t * H)]
  have memb : ∀ t : ℝ, |t| = (|M| + 1)⁻¹ → (fun x : P => 1 * F x + t * φ x) ∈ cone := fun t ht =>
    ⟨fun x => by simpa using key t _ _ ht (hp x x.2) (B x).1, _, fun _ => rfl,
      (contDiffOn_const.mul hF).add (contDiffOn_const.mul φs.contDiffOn), fun x hx => by
        refine .trans ?_ (lin hF φs.contDiffOn 1 t hx).ge
        rw [one_mul]
        by_cases h : x ∈ tsupport φ
        · exact (key t _ _ ht (sub h).2 (B x).2).le
        · simp [(out x h).2, hD x hx]⟩
  have e : |(|M| + 1)⁻¹| = (|M| + 1)⁻¹ := abs_of_pos (by positivity)
  obtain ⟨c, -, hc⟩ := mid hE (memb _ e) (memb (-(|M| + 1)⁻¹) (by rwa [abs_neg])) fun x => by
    rw [← eF]
    ring
  have g1 := congrFun hc ⟨x0 + 1, add_pos hx0 one_pos⟩
  have g2 := congrFun hc ⟨x0, hx0⟩
  simp [← eF, (out (x0 + 1) fun h => (sub h).1.2.false).1, φ1] at g1 g2
  have c1 : c = 1 := (mul_eq_right₀ (hp _ (add_pos hx0 one_pos)).ne').1 g1.symm
  rw [c1, one_mul, add_eq_left, inv_eq_zero] at g2
  linarith [abs_nonneg M]

lemma rays : {R | IsExtremeRay cone R} =
    {ray (fun x : P => (x : ℝ)), ray (fun x : P => 1 / (x : ℝ))} := by
  have x1 : (fun x : P => (x : ℝ)) = g 1 0 := by ext; simp [g]
  have x2 : (fun x : P => 1 / (x : ℝ)) = g 0 1 := by ext; simp [g]
  rw [x1, x2]
  refine Subset.antisymm ?_ (pair_subset (ext 1 0 zero_le_one le_rfl (by norm_num) (mul_zero _))
    (ext 0 1 le_rfl zero_le_one (by norm_num) (zero_mul _)))
  rintro _ ⟨⟨f, ⟨pf, F, eF, hF, hD⟩, rfl⟩, hE⟩
  have hp : ∀ x : ℝ, 0 < x → 0 < F x := fun x hx => eF ⟨x, hx⟩ ▸ pf _
  obtain ⟨a, b, ha, hb, e⟩ := ker hF hp (split hE eF hF hp hD)
  obtain rfl : f = g a b := funext fun x => (eF x).symm.trans (e x x.2)
  have rs : ∀ (h : P → ℝ) (c : ℝ), 0 < c → ray (c • h) = ray h := fun h c hc => by
    ext k
    exact ⟨fun ⟨d, hd, e⟩ => ⟨d * c, mul_pos hd hc, by rw [e, smul_smul]⟩,
      fun ⟨d, hd, e⟩ => ⟨d / c, div_pos hd hc, by rw [e, smul_smul, div_mul_cancel₀ d hc.ne']⟩⟩
  have h1 := pf ⟨1, zero_lt_one' ℝ⟩
  rcases ha.eq_or_lt with rfl | a0
  · simp [g] at h1
    exact Or.inr ((congrArg ray (by rw [sm]; simp)).trans (rs (g 0 1) b h1))
  rcases hb.eq_or_lt with rfl | b0
  · exact Or.inl ((congrArg ray (by rw [sm]; simp)).trans (rs (g 1 0) a a0))
  obtain ⟨c, hc, hcf⟩ := mid hE (mem (2 * a) 0 (by positivity) le_rfl (by positivity))
    (mem 0 (2 * b) le_rfl (by positivity) (by positivity)) fun x => by
      simp [g]
      ring
  have g1 := congrFun hcf ⟨1, zero_lt_one' ℝ⟩
  have g2 := congrFun hcf ⟨2, zero_lt_two' ℝ⟩
  simp [g] at g1 g2
  nlinarith [mul_pos hc b0]

/-- The function `x / (x² + 1)` is in the cone but not in the closed hull of the powers. -/
lemma wit : ∃ f ∈ cone, f ∉ closure
    (PointedCone.hull ℝ (power '' Set.Icc (-1) 1) : Set (P → ℝ)) := by
  have d1 : ∀ x : ℝ, HasDerivAt (fun y => y / (y ^ 2 + 1)) ((1 - x ^ 2) / (x ^ 2 + 1) ^ 2) x :=
    fun x => ((hasDerivAt_id x).div ((hasDerivAt_pow 2 x).add_const 1)
      (by positivity)).congr_deriv (by simp; ring)
  have d2 : ∀ x : ℝ, HasDerivAt (fun y => (1 - y ^ 2) / (y ^ 2 + 1) ^ 2)
      ((2 * x ^ 3 - 6 * x) / (x ^ 2 + 1) ^ 3) x := fun x =>
    (((hasDerivAt_pow 2 x).const_sub 1).div (((hasDerivAt_pow 2 x).add_const 1).pow 2)
      (by simp; positivity)).congr_deriv (by simp; field_simp; ring)
  refine ⟨fun x => x / ((x:ℝ) ^ 2 + 1), ⟨fun x => by have : (0:ℝ) < x := x.2; positivity,
    fun y => y / (y ^ 2 + 1), fun _ => rfl, (contDiff_id.div ((contDiff_id.pow 2).add contDiff_const)
      fun x => by positivity).contDiffOn, fun x hx => ?_⟩, fun h => ?_⟩
  · rw [funext fun y => (d1 y).deriv, (d2 x).deriv]
    refine (show (0:ℝ) ≤ 8 * x ^ 3 / (x ^ 2 + 1) ^ 3 by positivity).trans_eq ?_
    field_simp
    ring
  · let l : (P → ℝ) →L[ℝ] ℝ := .proj ⟨2, zero_lt_two' ℝ⟩
      + .proj ⟨1 / 2, by norm_num⟩ - (2:ℝ) • .proj ⟨1, zero_lt_one' ℝ⟩
    have H : PointedCone.hull ℝ (power '' Set.Icc (-1) 1) ≤
        (PointedCone.positive ℝ ℝ).comap l.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨t, -, rfl⟩
      change 0 ≤ (2:ℝ) ^ t + (1 / 2 : ℝ) ^ t - 2 * (1:ℝ) ^ t
      rw [Real.one_rpow, one_div, Real.inv_rpow two_pos.le]
      have y := Real.rpow_pos_of_pos two_pos t
      refine (div_nonneg (sq_nonneg ((2:ℝ) ^ t - 1)) y.le).trans_eq ?_
      field_simp
      ring
    have := closure_minimal (fun _ hx => H hx) (isClosed_Ici.preimage l.continuous) h
    norm_num [l] at this

end OMA.P_mo_249509_c2

theorem OMA.solution : type_of% @OMA.S_mo_249509_c2.main := by
  exact ⟨OMA.P_mo_249509_c2.rays, OMA.P_mo_249509_c2.wit⟩
