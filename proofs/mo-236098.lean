import OMAStatements.S_mo_236098

namespace OMA
open Set Filter Cardinal Function Ultrafilter

lemma oma_thin {A : Set ℕ} (hA : A.Infinite) (f : ℕ → ℕ) :
    ∃ B ⊆ A, B.Infinite ∧ ((∃ k, ∀ x ∈ B, f x = k) ∨ InjOn f B) := by
  obtain ⟨k, hk⟩ | h := em (∃ k, (A ∩ f ⁻¹' {k}).Infinite)
  · exact ⟨_, inter_subset_left, hk, .inl ⟨k, fun x hx => hx.2⟩⟩
  obtain ⟨B, hB, h'⟩ := exists_subset_bijOn A f
  exact ⟨B, hB, fun hf => hA (.of_finite_fibers f (h'.image_eq ▸ hf.image f) fun k _ =>
    not_infinite.1 fun H => h ⟨k, H⟩), .inr h'.injOn⟩

lemma oma_neBot {ι : Type*} [LinearOrder ι] [Nonempty ι] {A : ι → Set ℕ}
    (hi : ∀ j, (A j).Infinite) (hd : ∀ i j, i < j → A j ≤ᶠ[cofinite] A i) :
    (⨅ i, cofinite ⊓ 𝓟 (A i)).NeBot :=
  iInf_neBot_of_directed' (Antitone.directed_ge (antitone_iff_forall_lt.2 fun i j h =>
      le_inf inf_le_left (le_principal_iff.2 (mem_inf_principal.2 (hd i j h)))))
    fun i => (hi i).cofinite_inf_principal_neBot

lemma oma_diag {ι : Type*} [LinearOrder ι] [Countable ι] (A : ι → Set ℕ)
    (hi : ∀ j, (A j).Infinite) (hd : ∀ i j, i < j → A j ≤ᶠ[cofinite] A i) :
    ∃ B : Set ℕ, B.Infinite ∧ ∀ i, B ≤ᶠ[cofinite] A i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨_, infinite_univ, isEmptyElim⟩
  have := oma_neBot hi hd
  rw [Nat.cofinite_eq_atTop] at this
  obtain ⟨x, hx⟩ := exists_seq_tendsto (⨅ i, atTop ⊓ 𝓟 (A i))
  simp only [tendsto_iInf, tendsto_inf, tendsto_principal, ← Nat.cofinite_eq_atTop] at hx
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨range x, fun h => ?_, fun i => eventually_cofinite.2
    (((eventually_cofinite.1 (hx i).2).image x).subset fun y hy => ?_)⟩
  · obtain ⟨n, hn⟩ := ((hx j).1.eventually h.compl_mem_cofinite).exists
    exact hn ⟨n, rfl⟩
  obtain ⟨⟨n, rfl⟩, hn⟩ := Classical.not_imp.1 hy
  exact ⟨n, hn, rfl⟩

def oma_sel (U : Ultrafilter ℕ) : Prop := ∀ f : ℕ → ℕ,
  ∃ B ∈ U, (∃ k, ∀ x ∈ B, f x = k) ∨ InjOn f B

lemma oma_ch_sel (h : continuum.{0} = ℵ_ 1) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧ oma_sel U := by
  obtain ⟨e⟩ : Nonempty ((ℵ_ 1).ord.ToType ≃ (ℕ → ℕ)) := Cardinal.eq.1 (by simp [h])
  have : Nonempty _ := ⟨e.symm id⟩
  let P i (a : Iio i → Set ℕ) (B : Set ℕ) :=
    (B.Infinite ∧ ∀ j, B ≤ᶠ[cofinite] a j) ∧ ((∃ k, ∀ x ∈ B, e i x = k) ∨ InjOn (e i) B)
  let A := WellFoundedLT.fix fun i a => Classical.epsilon (P i fun j => a j j.2)
  have H i : P i (fun j => A j) (A i) := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have : Countable (Iio i) := mk_le_aleph0_iff.1 (lt_aleph_one_iff.1 (mk_Iio_toType_ord_lt i))
      obtain ⟨B, hB, hBd⟩ := oma_diag (fun j : Iio i => A j) (fun j => (ih j j.2).1.1)
        fun j k h => (ih k k.2).1.2 ⟨j, h⟩
      obtain ⟨C, hCB, hC, hc⟩ := oma_thin hB (e i)
      rw [show A i = _ from WellFoundedLT.fix_eq _ i]
      exact Classical.epsilon_spec (p := P i fun j => A j)
        ⟨C, ⟨hC, fun j => (hBd j).mono fun x h hx => h (hCB hx)⟩, hc⟩
  have := oma_neBot (A := A) (fun i => (H i).1.1) fun i j h => (H j).1.2 ⟨i, h⟩
  have hU := of_le (⨅ i, cofinite ⊓ 𝓟 (A i))
  refine ⟨.of _, hU.trans (iInf_le_of_le (e.symm id) inf_le_left), fun f => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective f
  exact ⟨A i, hU (mem_iInf_of_mem i (mem_inf_of_right (mem_principal_self _))), (H i).2⟩

lemma oma_sel_map {U : Ultrafilter ℕ} (hU : oma_sel U) (f : ℕ → ℕ) : oma_sel (U.map f) := fun g =>
  let ⟨A, hA, h⟩ := hU (g ∘ f)
  ⟨f '' A, image_mem_map hA, h.imp (fun ⟨k, hk⟩ => ⟨k, forall_mem_image.2 hk⟩) InjOn.image_of_comp⟩

noncomputable def oma_square (U : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  U.bind fun i => U.map (Prod.mk i)

lemma oma_proj (U : Ultrafilter ℕ) : (oma_square U).map Prod.fst = U :=
  eq_of_le fun s (h : s ∈ U) =>
    mem_map'.2 (mem_bind.2 ⟨s, h, fun _ hi => mem_map'.2 (univ_mem' fun _ => hi)⟩)

lemma oma_pseudo {U : Ultrafilter ℕ} (hU : oma_sel U) (A : ℕ → Set ℕ)
    (hA : ∀ n, A n ∈ U) : ∃ B ∈ U, ∀ n, B ≤ᶠ[cofinite] A n := by
  obtain ⟨B, hB, ⟨k, hk⟩ | hi⟩ := hU fun x => sInf {n | x ∉ A n}
  · exact ⟨{x | ∀ n, x ∈ A n}, mem_of_superset (inter_mem hB (hA k)) fun x hx n =>
      by_contra fun h => (hk x hx.1 ▸ Nat.sInf_mem (⟨n, h⟩ : {n | x ∉ A n}.Nonempty)) hx.2,
      fun n => .of_forall fun x hx => hx n⟩
  refine ⟨B, hB, fun n => eventually_cofinite.2 ?_⟩
  have h : (B \ A n).Finite := .of_finite_image
    ((finite_Iic n).subset (image_subset_iff.2 fun x hx => Nat.sInf_le hx.2)) (hi.mono sdiff_subset)
  exact h.subset fun x hx => Classical.not_imp.1 hx

lemma oma_inverse {α β : Type*} [Nonempty α] {U : Ultrafilter α} {f : α → β}
    {A : Set α} (hA : A ∈ U) (hi : InjOn f A) : ∃ g : β → α, (U.map f).map g = U :=
  ⟨invFunOn f A, coe_injective <| Filter.map_map.trans <|
    (map_congr (mem_of_superset hA hi.leftInvOn_invFunOn)).trans Filter.map_id⟩

lemma oma_free {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {g : β → α} (h : V.map g = U)
    (hU : (U : Filter α) ≤ cofinite) : (V : Filter β) ≤ cofinite :=
  (map_le_iff_le_comap.1 (show (V.map g : Filter α) ≤ cofinite from h ▸ hU)).trans
    (comap_cofinite_le g)

lemma oma_classify {U : Ultrafilter ℕ} (hs : oma_sel U) (hf : (U : Filter ℕ) ≤ cofinite)
    (f : ℕ × ℕ → ℕ) : (∃ g : ℕ → ℕ, U.map g = (oma_square U).map f) ∨
      ∃ g : ℕ → ℕ × ℕ, ((oma_square U).map f).map g = oma_square U := by
  let V i := U.map (f.curry i)
  have hg (n) : V (invFun V (V n)) = V n := invFun_eq ⟨n, rfl⟩
  obtain ⟨C, hC, ⟨v, hv⟩ | hc⟩ := hs (invFun V ∘ V)
  · have hw (x) (hx : x ∈ C) : V x = V v := (hg x).symm.trans (congrArg V (hv x hx))
    obtain ⟨i, hi⟩ := U.nonempty_of_mem hC
    refine .inl ⟨f.curry i, eq_of_le fun s (h : ∀ᶠ k in ↑U, s ∈ V k) => ?_⟩
    obtain ⟨k, h, hk⟩ := (h.and hC).exists
    exact show s ∈ V i from (hw k hk).trans (hw i hi).symm ▸ h
  choose B hB hb using fun i => hs (f.curry i)
  let K : Set ℕ := {i | ∃ k, ∀ j ∈ B i, f (i, j) = k}
  by_cases hK : K ∈ U
  · choose! g hg using fun i (h : i ∈ K) => h
    refine .inl ⟨g, eq_of_le fun s (h : ∀ᶠ i in ↑U, ∀ᶠ j in ↑U, f (i, j) ∈ s) => ?_⟩
    refine mem_map'.2 ((h.and hK).mono fun i ⟨h, hi⟩ => ?_)
    obtain ⟨j, h, hj⟩ := (h.and (hB i)).exists
    exact hg i hi j hj ▸ h
  let E := C ∩ Kᶜ
  have hE : E ∈ U := inter_mem hC (compl_mem_iff_notMem.2 hK)
  have hi (i) (h : i ∈ E) : InjOn (f.curry i) (B i) := (hb i).resolve_left h.2
  have hfree (i) (h : i ∈ E) : (V i : Filter ℕ) ≤ cofinite :=
    let ⟨_, hg⟩ := oma_inverse (hB i) (hi i h)
    oma_free hg hf
  have hex (i j) : ∃ s ∈ V i, V i ≠ V j → sᶜ ∈ V j := by
    by_contra! h
    exact (h _ univ_mem).1.symm
      (eq_of_le fun s hs => compl_notMem_iff.1 (h s hs).2)
  choose S hS hSc using hex
  choose T hT hd using fun i => oma_pseudo (oma_sel_map hs (f.curry i)) (S i) (hS i)
  let D i := T i ∩ {x | ∀ j < i, j ∈ E → x ∉ T j}
  have hD (i) (h : i ∈ E) : D i ∈ V i :=
    inter_mem (hT i) ((finite_Iio i).eventually_all.2 fun j hj => eventually_imp_distrib_left.2 fun h' =>
      eventually_not.2 fun hb => compl_mem_iff_notMem.1
        (hSc j i fun e => ne_of_lt hj (hc.of_comp h'.1 h.1 e)) (hb.mp (hfree i h (hd j i))))
  let A := {p : ℕ × ℕ | p.1 ∈ E ∧ p.2 ∈ B p.1 ∧ f p ∈ D p.1}
  have hA : ∀ᶠ i in ↑U, ∀ᶠ j in ↑U, (i, j) ∈ A :=
    mem_of_superset hE fun i h =>
      mem_of_superset (inter_mem (hB i) (mem_map'.1 (hD i h))) fun j hj => ⟨h, hj⟩
  refine .inr (oma_inverse (A := A) hA ?_)
  rintro ⟨i, j⟩ ⟨h, hj, hd'⟩ ⟨k, l⟩ ⟨hk, hl, hd''⟩ heq
  have : i = k := by
    rcases lt_trichotomy i k with h' | h' | h'
    · exact (hd''.2 i h' h (heq ▸ hd'.1)).elim
    · exact h'
    · exact (hd'.2 k h' hk (heq ▸ hd''.1)).elim
  subst k
  exact Prod.ext rfl (hi i h hj hl heq)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_236098.main := by
  intro h
  obtain ⟨U, hU, hs⟩ := OMA.oma_ch_sel h
  let e := Nat.pairEquiv
  have hr : ((OMA.oma_square U).map e).map (Prod.fst ∘ e.symm) = U := by
    simp [Ultrafilter.map_map, Function.comp_def, OMA.oma_proj]
  refine ⟨1, .inl rfl, ⟨U, hU⟩, ⟨_, OMA.oma_free hr hU⟩, ⟨⟨_, trivial, hr⟩, fun ⟨f, _, hf⟩ => ?_⟩,
    fun ⟨W, ⟨_, hUW⟩, ⟨f, _, hf⟩, hVW⟩ => ?_⟩
  · obtain ⟨A, hA, hc⟩ := OMA.oma_sel_map hs f (Prod.fst ∘ e.symm)
    rw [show U.map f = _ from hf] at hA
    have hA' : ∀ᶠ i in ↑U, ∀ᶠ j in ↑U, e (i, j) ∈ A := hA
    obtain ⟨k, hk⟩ | hc := hc
    · obtain ⟨i, hi, hik⟩ := (hA'.and (hU (Set.finite_singleton k).compl_mem_cofinite)).exists
      obtain ⟨j, hj⟩ := hi.exists
      exact hik (show i = k by simpa using hk _ hj)
    · obtain ⟨i, hi⟩ := hA'.exists
      obtain ⟨j, hj⟩ := hi.exists
      obtain ⟨k, hk, hkj⟩ := (hi.and (hU (Set.finite_singleton j).compl_mem_cofinite)).exists
      exact hkj (show k = j by simpa using hc hk hj (by simp))
  · replace hf := (Ultrafilter.map_map _ _ _).symm.trans hf
    obtain ⟨g, hg⟩ | ⟨g, hg⟩ := OMA.oma_classify hs hU (f ∘ e)
    · exact hUW ⟨g, trivial, hg.trans hf⟩
    · exact hVW ⟨e ∘ g, trivial, by rw [← Ultrafilter.map_map, ← hf, hg]⟩
