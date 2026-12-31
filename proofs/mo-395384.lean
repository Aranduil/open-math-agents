import OMAStatements.S_mo_395384

section
open OMA.S_mo_395384

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n m : ℕ}

lemma nsq_nn (u : ι → ℂ) : 0 ≤ nsq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nsq_z (u : ι → ℂ) : nsq u = 0 ↔ u = 0 := by
  simp [nsq, Finset.sum_eq_zero_iff_of_nonneg, funext_iff]

lemma nsq_s (c : ℂ) (u : ι → ℂ) : nsq (c • u) = ‖c‖ ^ 2 * nsq u := by
  simp [nsq, Finset.mul_sum, mul_pow]

lemma nsq_p (u : ι → ℂ) (h : u ≠ 0) : 0 < nsq u := (nsq_nn u).lt_of_ne' (mt (nsq_z u).1 h)

lemma nsq_c (f : ι → κ) : Continuous fun x : κ → ℂ => nsq (x ∘ f) :=
  continuous_finsetSum _ fun i _ => (continuous_apply (f i)).norm.pow 2

lemma pair_pos {u : ι → ℂ} {w : κ → ℂ} (h : u ≠ 0 ∨ w ≠ 0) : 0 < nsq u + nsq w :=
  h.elim (fun h => add_pos_of_pos_of_nonneg (nsq_p u h) (nsq_nn w))
    fun h => add_pos_of_nonneg_of_pos (nsq_nn u) (nsq_p w h)

lemma tt_z {u : ι → ℂ} {w : κ → ℂ} (h : u ≠ 0 ∨ w ≠ 0) : tt u w = 0 ↔ u = 0 := by
  simp [Subtype.ext_iff, tt, (pair_pos h).ne', nsq_z]

lemma tt_o {u : ι → ℂ} {w : κ → ℂ} (h : u ≠ 0 ∨ w ≠ 0) : tt u w = 1 ↔ w = 0 := by
  simp [Subtype.ext_iff, tt, div_eq_one_iff_eq (pair_pos h).ne', ← nsq_z]

noncomputable def kap [Nonempty ι] : (ι → ℂ) → Projectivization ℂ (ι → ℂ) :=
  Function.extend Subtype.val (Projectivization.mk' ℂ) fun _ => .mk ℂ 1 one_ne_zero

lemma kap_mk [Nonempty ι] (u : ι → ℂ) (hu : u ≠ 0) : kap u = .mk ℂ u hu :=
  Subtype.val_injective.extend_apply (Projectivization.mk' ℂ) _ ⟨u, hu⟩

lemma kap_smul [Nonempty ι] (u : ι → ℂ) {c : ℂ} (hc : c ≠ 0) : kap (c • u) = kap u := by
  obtain rfl | hu := eq_or_ne u 0
  · rw [smul_zero]
  rw [kap_mk u hu, kap_mk _ (smul_ne_zero hc hu)]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, rfl⟩

lemma kap_at [Nonempty ι] (f : ι → κ) (v : κ → ℂ) (h : v ∘ f ≠ 0) :
    ContinuousAt (fun x : κ → ℂ => kap (x ∘ f)) v :=
  .comp (g := kap) (f := (· ∘ f)) ((continuousOn_iff_continuous_domRestrict.2 (continuous_coinduced_rng.congr
    fun u : {u : ι → ℂ // u ≠ 0} => (kap_mk u.1 u.2).symm)).continuousAt (isOpen_ne.mem_nhds h))
    (Pi.continuous_precomp f).continuousAt

lemma kap_ex [Nonempty ι] {u u' : ι → ℂ} (h0 : u = 0 ↔ u' = 0) (h : u ≠ 0 → kap u = kap u') :
    ∃ α : ℂ, α ≠ 0 ∧ u' = α • u := by
  obtain rfl | hu := eq_or_ne u 0
  · exact ⟨1, one_ne_zero, by simp [h0.1 rfl]⟩
  have hu' := mt h0.2 hu
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hu' hu).1 (by rw [← kap_mk, ← kap_mk, h hu])
  exact ⟨a, a.ne_zero, ha.symm⟩

lemma kap_lift [Nonempty ι] (p : Projectivization ℂ (ι → ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ u : ι → ℂ, nsq u = s ∧ (s ≠ 0 → kap u = p) := by
  have h := nsq_p _ p.rep_nonzero
  refine ⟨(√(s / nsq p.rep) : ℂ) • p.rep, ?_, fun h0 => ?_⟩
  · rw [nsq_s, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg hs h.le), div_mul_cancel₀ _ h.ne']
  · rw [kap_smul, kap_mk _ p.rep_nonzero, p.mk_rep]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (div_pos (hs.lt_of_ne' h0) h))

instance [Nonempty ι] : CompactSpace (Projectivization ℂ (ι → ℂ)) :=
  Function.Surjective.compactSpace (f := fun x : Metric.sphere (0 : ι → ℂ) 1 =>
    Projectivization.mk ℂ x.1 (ne_zero_of_mem_unit_sphere x))
    (continuous_coinduced_rng.comp (continuous_subtype_val.subtype_mk _)) fun p => by
      refine ⟨⟨(‖p.rep‖⁻¹ : ℂ) • p.rep, by simp [norm_smul, p.rep_nonzero]⟩, ?_⟩
      conv_rhs => rw [← p.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, rfl⟩

lemma tube {X W : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace W] {V : Set (X × W)}
    (hV : IsOpen V) : IsOpen {y | ∀ x, (x, y) ∈ V} := by
  convert (isClosedMap_snd_of_compactSpace _ hV.isClosed_compl).isOpen_compl
  ext; simp

noncomputable def Psi (u : Fin (n + 1) → ℂ) (w : Fin (m + 1) → ℂ) : Y n m := (kap u, kap w, tt u w)

lemma psi_rel (u : Fin (n + 1) → ℂ) (w : Fin (m + 1) → ℂ) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hab : ‖α‖ = ‖β‖) : (collapse n m).r (Psi (α • u) (β • w)) (Psi u w) := by
  refine ⟨Subtype.ext ?_, .inr (kap_smul u hα), .inr (kap_smul w hβ)⟩
  simp only [Psi, tt, nsq_s, hab, ← mul_add]
  exact mul_div_mul_left _ _ (by simpa using hβ)

lemma nz (v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ) (hv : v ≠ 0) : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 :=
  not_and_or.1 fun h => hv (by rw [← Sum.elim_comp_inl_inr v, h.1, h.2, Sum.elim_zero_zero])

theorem OMA.solution : type_of% @OMA.S_mo_395384.main := by
  intro n m
  refine ⟨Projectivization.lift (fun v => Quotient.mk _ (Psi (v.1 ∘ Sum.inl) (v.1 ∘ Sum.inr))) ?_,
    ?_, ?_, fun u w hu hw _ => ?_, fun u hu _ b => ?_, fun w hw _ a => ?_, fun v v' hv hv' => ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, -⟩ t (rfl : a = t • b)
    have ht := left_ne_zero_of_smul ha
    exact Quotient.sound (psi_rel _ _ ht ht rfl)
  · refine continuous_coinduced_dom.2 (continuous_iff_continuousAt.2 fun ⟨v, hv⟩ => .comp
      (g := fun x => Quotient.mk (collapse n m) (Psi (x ∘ Sum.inl) (x ∘ Sum.inr))) ?_ continuous_subtype_val.continuousAt)
    refine tendsto_nhds.2 fun O hO hv0 => ?_
    have hV := hO.preimage (continuous_quotient_mk' (s := collapse n m))
    have sat y (h : (collapse n m).r (Psi (v ∘ Sum.inl) (v ∘ Sum.inr)) y) : Quotient.mk _ y ∈ O :=
      Quotient.sound h ▸ hv0
    have ht : ContinuousAt (fun x : Fin (n + 1) ⊕ Fin (m + 1) → ℂ => tt (x ∘ Sum.inl) (x ∘ Sum.inr)) v :=
      tendsto_subtype_rng.2 ((nsq_c _).continuousAt.div ((nsq_c _).add (nsq_c _)).continuousAt (pair_pos (nz v hv)).ne')
    by_cases hu0 : v ∘ Sum.inl = 0
    · have h0 := (tt_z (nz v hv)).2 hu0
      exact Filter.mem_of_superset (((kap_at _ v ((nz v hv).resolve_left (not_not_intro hu0))).prodMk ht).preimage_mem_nhds
        ((tube hV).mem_nhds fun a => sat (a, _) ⟨rfl, Or.inl h0, Or.inr rfl⟩)) fun x hx => hx _
    by_cases hw0 : v ∘ Sum.inr = 0
    · have h1 := (tt_o (nz v hv)).2 hw0
      exact Filter.mem_of_superset (((kap_at _ v hu0).prodMk ht).preimage_mem_nhds
        ((tube (hV.preimage (f := fun z : _ × _ × _ => (z.2.1, z.1, z.2.2)) (by fun_prop))).mem_nhds
          fun b => sat (_, b, _) ⟨rfl, Or.inr rfl, Or.inl h1⟩)) fun x hx => hx _
    exact ((kap_at _ v hu0).prodMk ((kap_at _ v hw0).prodMk ht)).preimage_mem_nhds (hV.mem_nhds hv0)
  · rintro ⟨⟨a, b, t⟩⟩
    obtain ⟨u, hu, hu'⟩ := kap_lift a t.2.1
    obtain ⟨w, hw, hw'⟩ := kap_lift b (sub_nonneg.2 t.2.2)
    have htt : tt u w = t := Subtype.ext (by simp [tt, hu, hw])
    have hv : Sum.elim u w ≠ 0 := fun h0 => by
      have h1 : u = 0 := congrArg (· ∘ Sum.inl) h0
      have h2 : w = 0 := congrArg (· ∘ Sum.inr) h0
      simp [h1, h2, nsq] at hu hw
      linarith
    exact ⟨.mk ℂ _ hv, Quotient.sound ⟨htt,
      (em _).imp (fun h => htt.trans (Subtype.ext h)) hu',
      (em _).imp (fun h => htt.trans (Subtype.ext (sub_eq_zero.1 h).symm)) hw'⟩⟩
  · rw [← kap_mk u hu, ← kap_mk w hw]; rfl
  · rw [← kap_mk u hu]
    refine Quotient.sound ⟨?_, .inr rfl, .inl ?_⟩ <;> exact (tt_o (.inl hu)).2 rfl
  · rw [← kap_mk w hw]
    refine Quotient.sound ⟨?_, .inl ?_, .inr rfl⟩ <;> exact (tt_z (.inr hw)).2 rfl
  · refine Quotient.eq.trans ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨θ, c, hθ, hc, h1, h2⟩ => ?_⟩
    · change tt _ _ = tt _ _ at h1
      have h := nz v hv
      have h' := nz v' hv'
      obtain ⟨α, hα, eα⟩ := kap_ex (by rw [← tt_z h, ← tt_z h', h1]) fun hu => h2.resolve_left (mt (tt_z h).1 hu)
      obtain ⟨β, hβ, eβ⟩ := kap_ex (by rw [← tt_o h, ← tt_o h', h1]) fun hw => h3.resolve_left (mt (tt_o h).1 hw)
      by_cases hu : v ∘ Sum.inl = 0
      · refine ⟨1, β, norm_one, hβ, ?_⟩
        simp_all [funext_iff]
      by_cases hw : v ∘ Sum.inr = 0
      · refine ⟨1, α, norm_one, hα, ?_⟩
        simp_all [funext_iff]
      have e := congrArg Subtype.val h1
      simp only [tt, eα, eβ, nsq_s] at e
      have := nsq_p _ hu
      have := nsq_p _ hw
      rw [div_eq_div_iff (by positivity) (by positivity)] at e
      have hn : ‖α‖ = ‖β‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        (mul_right_cancel₀ (mul_pos (nsq_p _ hu) (nsq_p _ hw)).ne' (by linear_combination -e))
      refine ⟨α / β, β, by simp [hn, hβ], hβ, fun a => ?_, congrFun eβ⟩
      rw [mul_div_cancel₀ _ hβ]
      exact congrFun eα a
    · obtain rfl : v' = Sum.elim ((c * θ) • (v ∘ Sum.inl)) (c • (v ∘ Sum.inr)) := funext (Sum.rec h1 h2)
      exact (collapse n m).symm (psi_rel _ _ (mul_ne_zero hc (norm_ne_zero_iff.1 (by simp [hθ]))) hc (by simp [hθ]))

end
