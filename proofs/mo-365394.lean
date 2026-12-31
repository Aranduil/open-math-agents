import OMAStatements.S_mo_365394

-- Source: https://mathoverflow.net/questions/365394 (algebraic part)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc7aa0533b1e9349cd7b43dab72d6ac7872f9999/proofs/mo-365394.lean
-- Background: Milnor, Introduction to Algebraic K-Theory, §5.

namespace OMA.P_mo_365394

open OMA.S_mo_365394 commutatorElement

/-- Perfectness passes to surjective images. -/
lemma perfect_of_surj {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (hA : commutator A = ⊤) : commutator B = ⊤ :=
  (@Group.IsPerfect.ofSurjective _ _ _ _ _ ⟨hA⟩ hf).1

/-- An endomorphism trivial modulo the centre fixes the derived subgroup pointwise. -/
lemma fixes_derived {X : Type} [Group X] (f : X →* X)
    (h : ∀ x, x⁻¹ * f x ∈ Subgroup.center X) : commutator X ≤ f.eqLocus (MonoidHom.id X) := by
  refine Subgroup.commutator_le.2 fun x _ y _ => ?_
  change f ⁅x, y⁆ = ⁅x, y⁆
  rw [map_commutatorElement, ← mul_inv_cancel_left x (f x), ← mul_inv_cancel_left y (f y),
    commutatorElement_mul_left_eq_conj_mul,
    commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.mem_center_iff.1 (h x) _).symm,
    commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.mem_center_iff.1 (h y) _)]
  group

/-- The source of a universal central extension is perfect. -/
lemma perfect_source {E P : Type} [Group E] [Group P] (u : E →* P)
    (hu : IsUniversalCentralExt u) : commutator E = ⊤ := by
  obtain ⟨h, -, hh⟩ := hu.2 (E × Abelianization E) (u.comp (MonoidHom.fst _ _))
    ⟨hu.1.1.comp Prod.fst_surjective, fun x hx => Subgroup.mem_center_iff.2 fun g =>
      Prod.ext (Subgroup.mem_center_iff.1 (hu.1.2 (show u x.1 = 1 from hx)) g.1) (mul_comm _ _)⟩
  have := (hh ((MonoidHom.id E).prod 1) rfl).trans
    (hh ((MonoidHom.id E).prod Abelianization.of) rfl).symm
  rw [eq_top_iff, ← Abelianization.ker_of]
  exact fun e _ => MonoidHom.mem_ker.2 (congrArg Prod.snd (DFunLike.congr_fun this e)).symm

/-- A lift from a universal central extension to itself is the identity. -/
lemma rigid {E P : Type} [Group E] [Group P] {u : E →* P} (hu : IsUniversalCentralExt u)
    {f : E →* E} (hf : u.comp f = u) : f = MonoidHom.id E :=
  (hu.2 E u hu.1).unique hf rfl

/-- Idempotence. -/
lemma idem {E P : Type} [Group E] [Group P] (u : E →* P) (hu : IsUniversalCentralExt u) :
    IsUniversalCentralExt (MonoidHom.id E) := by
  refine ⟨⟨fun e => ⟨e, rfl⟩, MonoidHom.ker_id.trans_le bot_le⟩, fun X _ ψ hψ => ?_⟩
  have central : IsCentralExt (u.comp ψ) := by
    refine ⟨hu.1.1.comp hψ.1, fun x hx => Subgroup.mem_center_iff.2 fun y => ?_⟩
    have hx' : ψ x ∈ Subgroup.center E := hu.1.2 hx
    have fixed := fixes_derived (MulAut.conj x).toMonoidHom fun a =>
      hψ.2 (by simp [← Subgroup.mem_center_iff.1 hx'])
    obtain ⟨c, hc, hcy⟩ : ψ y ∈ (commutator X).map ψ := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.2 hψ.1, ← commutator_def, perfect_source u hu]
      exact Subgroup.mem_top _
    rw [← Subgroup.mem_centralizer_singleton_iff, ← mul_inv_cancel_left c y]
    have he : x * c * x⁻¹ = c := fixed hc
    exact mul_mem (Subgroup.mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 he).symm)
      (Subgroup.center_le_centralizer _ (hψ.2 (by simp [hcy])))
  obtain ⟨h, hh, uniq⟩ := hu.2 X _ central
  exact ⟨h, rigid hu (f := ψ.comp h) hh, fun h' hh' => uniq h' (congrArg u.comp hh')⟩

end OMA.P_mo_365394

open OMA.S_mo_365394 OMA.P_mo_365394 commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_365394.main := by
  refine ⟨fun E P _ _ u hu => ⟨perfect_source u hu, perfect_of_surj u hu.1.1 (perfect_source u hu)⟩,
    fun E P _ _ u hu => idem u hu, fun E E' P _ _ _ u u' hu hu' => ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := hu.2 E' u' hu'.1
    obtain ⟨b, hb, -⟩ := hu'.2 E u hu.1
    exact ⟨a, ⟨ha, (a.toMulEquiv b
      (rigid hu (by rw [← MonoidHom.comp_assoc, hb, ha]))
      (rigid hu' (by rw [← MonoidHom.comp_assoc, ha, hb]))).bijective⟩, fun e he => h e he.1⟩
  rintro K _ h2 ⟨t, ht, ht2⟩
  have hP := Matrix.SL2.commutator_eq_top ht ht2
  have hext : IsCentralExt (QuotientGroup.mk' (Subgroup.center (G K))) :=
    ⟨QuotientGroup.mk'_surjective _, (QuotientGroup.ker_mk' _).le⟩
  have hc : (-1 : G K) ∈ Subgroup.center (G K) := Subgroup.mem_center_iff.2 fun g => by simp
  have hne : (-1 : G K) ≠ 1 := fun h => h2 (by
    have := congr($h 0 0)
    simp at this
    linear_combination -this)
  refine ⟨hP, perfect_of_surj _ (QuotientGroup.mk'_surjective _) hP, hext,
    fun h => hne (Subgroup.mem_bot.1 (h ▸ hc)), fun hu => ?_⟩
  obtain ⟨s, hs, -⟩ := hu.2 _ _ hext
  have key := fixes_derived (s.comp (QuotientGroup.mk' (Subgroup.center (G K)))) fun x =>
    QuotientGroup.eq.1 (DFunLike.congr_fun hs _).symm
  have e : s (QuotientGroup.mk' _ (-1)) = -1 := key (hP.ge (Subgroup.mem_top (-1 : G K)))
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 hc, map_one] at e
  exact hne e.symm
