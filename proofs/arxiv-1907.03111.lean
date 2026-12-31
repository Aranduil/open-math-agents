import OMAStatements.S_arxiv_1907_03111
open OMA.S_arxiv_1907_03111
open Cardinal Set
open scoped Cardinal
universe u

lemma arxiv_mk (c : Cardinal.{u}) : #(Idx c) = c := mk_ord_toType c

lemma arxiv_segment (c : Cardinal.{u}) (b : Idx c) : #{a : Idx c | a < b} < c := by
  have h := Ordinal.typein_lt_type ((· < ·) : Idx c → Idx c → Prop) b
  rw [Ordinal.type_toType] at h
  have h' := Cardinal.lt_ord.mp h
  rwa [Ordinal.card_typein] at h'

lemma arxiv_next (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (a : Idx c) : ∃ b : Idx c, a < b := by
  let r : Idx c → Idx c → Prop := (· < ·)
  have ha := Ordinal.typein_lt_type r a
  change Ordinal.typein r a < _ at ha
  change Ordinal.typein r a < Ordinal.type ((· < ·) : Idx c → Idx c → Prop) at ha
  rw [Ordinal.type_toType] at ha
  have hs := (Cardinal.isSuccLimit_ord hc).succ_lt ha
  have ht : c.ord = Ordinal.type r := (Ordinal.type_toType c.ord).symm
  obtain ⟨b, hb⟩ := Ordinal.typein_surj r (hs.trans_le ht.le)
  refine ⟨b, ?_⟩
  apply (Ordinal.typein r).map_rel_iff.mp
  rw [hb]
  exact Order.lt_succ_of_not_isMax (not_isMax _)

lemma arxiv_bound (c : Cardinal.{u}) (s : Set (Idx c)) (hs : #s < c.ord.cof) :
    ∃ b : Idx c, ∀ a ∈ s, a < b := by
  classical
  by_contra! h
  have hco : IsCofinal s := fun b => by
    obtain ⟨a, ha, hba⟩ := h b
    exact ⟨a, ha, hba⟩
  have hh := Order.cof_le hco
  rw [Ordinal.cof_toType] at hh
  exact (not_lt_of_ge hh) hs

lemma arxiv_attained {κ lam : Cardinal.{u}} (r : Maps κ lam → Maps κ lam → Prop)
    (hr : ∀ f, r f f) :
    ∃ F : Set (Maps κ lam), #F = dominatingNumber r ∧ ∀ f, ∃ g ∈ F, r f g := by
  let S : Set Cardinal.{u} := {c | ∃ F : Set (Maps κ lam), #F = c ∧ ∀ f, ∃ g ∈ F, r f g}
  have hs : S.Nonempty := ⟨#(Set.univ : Set (Maps κ lam)), Set.univ, rfl,
    fun f => ⟨f, Set.mem_univ _, hr f⟩⟩
  have hm : sInf S ∈ S := csInf_mem hs
  exact hm

lemma arxiv_upper {κ lam : Cardinal.{u}} {r : Maps κ lam → Maps κ lam → Prop}
    {F : Set (Maps κ lam)} (hF : ∀ f, ∃ g ∈ F, r f g) : dominatingNumber r ≤ #F := by
  unfold dominatingNumber
  exact csInf_le (OrderBot.bddBelow _) ⟨F, rfl, hF⟩

lemma arxiv_mono {κ lam : Cardinal.{u}} {r s : Maps κ lam → Maps κ lam → Prop}
    (hr : ∀ f, r f f) (hrs : ∀ {f g}, r f g → s f g) :
    dominatingNumber s ≤ dominatingNumber r := by
  obtain ⟨F, hcard, hF⟩ := arxiv_attained r hr
  rw [← hcard]
  apply arxiv_upper
  intro f
  obtain ⟨g, hg, hfg⟩ := hF f
  exact ⟨g, hg, hrs hfg⟩

lemma arxiv_projection (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) :
    ∃ p : Idx c → Idx c, ∀ a b, ∃ x, b ≤ x ∧ p x = a := by
  classical
  have he : Nonempty (Idx c × Idx c ≃ Idx c) := by
    apply Cardinal.eq.mp
    simp only [Cardinal.mk_prod, arxiv_mk, Cardinal.lift_id, Cardinal.mul_eq_self hc]
  let e := Classical.choice he
  refine ⟨fun x => (e.symm x).1, ?_⟩
  intro a b
  by_contra! h
  have hf (i : Idx c) : e (a, i) < b := by
    apply lt_of_not_ge
    intro hi
    have hh := h (e (a, i)) hi
    simp at hh
  have hj : Function.Injective (fun i : Idx c => (⟨e (a, i), hf i⟩ : {x : Idx c | x < b})) := by
    intro i j hij
    exact congrArg Prod.snd (e.injective (congrArg Subtype.val hij))
  have hk := Cardinal.mk_le_of_injective hj
  rw [arxiv_mk] at hk
  exact (not_lt_of_ge hk) (arxiv_segment c b)

lemma arxiv_large {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (p : Idx lam → Idx lam) (hp : ∀ a b, ∃ x, b ≤ x ∧ p x = a)
    {F : Set (Maps κ lam)} (hF : ∀ f, ∃ g ∈ F, tailLE f g) : lam ≤ #F := by
  classical
  by_contra! h
  have hi : #F ≤ #(Idx lam) := by rw [arxiv_mk]; exact h.le
  let e : F ↪ Idx lam := Classical.choice ((Cardinal.le_def _ _).mp hi)
  have hn : Nonempty (Idx κ) := by
    apply Cardinal.mk_ne_zero_iff.mp
    rw [arxiv_mk]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos hκ).ne'
  let next (a : Idx κ) : Idx κ := Classical.choose (arxiv_next κ hκ a)
  let f (x : Idx lam) : Idx κ :=
    if hx : ∃ g : F, e g = p x then next ((Classical.choose hx).val x)
    else Classical.choice hn
  obtain ⟨g, hg, b, hb⟩ := hF f
  obtain ⟨x, hbx, hx⟩ := hp (e ⟨g, hg⟩) b
  have hex : ∃ v : F, e v = p x := ⟨⟨g, hg⟩, hx.symm⟩
  have heq : Classical.choose hex = (⟨g, hg⟩ : F) :=
    e.injective ((Classical.choose_spec hex).trans hx)
  have hle := hb x hbx
  change f x ≤ g x at hle
  unfold f at hle
  rw [dif_pos hex, heq] at hle
  exact (not_lt_of_ge hle) (Classical.choose_spec (arxiv_next κ hκ (g x)))

lemma arxiv_pointwise {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hl : κ ≤ lam)
    (href : ∀ f : Maps κ lam, tailLE f f) :
    dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤
      dominatingNumber (κ := κ) (lam := lam) tailLE := by
  classical
  obtain ⟨F, hcard, hF⟩ := arxiv_attained (κ := κ) (lam := lam) tailLE href
  obtain ⟨p, hp⟩ := arxiv_projection lam (hκ.trans hl)
  have hlarge := arxiv_large hκ p hp hF
  let pick (b a : Idx lam) : Idx lam := Classical.choose (hp a b)
  let G (q : F × Idx lam) : Maps κ lam := fun a => q.1.val (pick q.2 a)
  have hdom (f : Maps κ lam) : ∃ g ∈ Set.range G, f ≤ g := by
    obtain ⟨g, hg, b, hb⟩ := hF (fun x => f (p x))
    refine ⟨G (⟨g, hg⟩, b), ⟨_, rfl⟩, ?_⟩
    intro a
    have hs := Classical.choose_spec (hp a b)
    have h := hb (pick b a) hs.1
    change f (p (pick b a)) ≤ g (pick b a) at h
    rw [hs.2] at h
    exact h
  refine (arxiv_upper hdom).trans ?_
  rw [← hcard]
  calc
    #(Set.range G) ≤ #(F × Idx lam) := Cardinal.mk_range_le
    _ = #F * lam := by simp only [Cardinal.mk_prod, arxiv_mk, Cardinal.lift_id]
    _ ≤ #F * #F := by gcongr
    _ = #F := Cardinal.mul_eq_self ((hκ.trans hl).trans hlarge)

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03111.main := by
  intro κ lam hreg hl
  have hκ : ℵ₀ ≤ κ := hreg.aleph0_le
  have hne : Nonempty (Idx lam) := by
    apply Cardinal.mk_ne_zero_iff.mp
    rw [arxiv_mk]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos (hκ.trans hl)).ne'
  have ht (f : Maps κ lam) : tailLE f f :=
    ⟨Classical.choice hne, fun _ _ => le_rfl⟩
  have hpt {f g : Maps κ lam} (h : f ≤ g) : tailLE f g :=
    ⟨Classical.choice hne, fun a _ => h a⟩
  have heq : dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) =
      dominatingNumber (tailLE (κ := κ) (lam := lam)) :=
    le_antisymm (arxiv_pointwise hκ hl ht) (arxiv_mono (fun _ => le_rfl) hpt)
  refine ⟨heq, fun hcof => le_antisymm ?_ ?_⟩
  · rw [← heq]
    apply arxiv_mono (fun _ => le_rfl)
    intro f g hfg
    have hempty : {a | g a < f a} = ∅ := by
      ext a
      simp [not_lt_of_ge (hfg a)]
    unfold smallLE
    rw [hempty]
    simpa using (lt_of_lt_of_le Cardinal.aleph0_pos hκ)
  · apply arxiv_mono (r := smallLE)
    · intro f
      unfold smallLE
      simpa using (lt_of_lt_of_le Cardinal.aleph0_pos hκ)
    · intro f g hfg
      obtain ⟨b, hb⟩ := arxiv_bound lam {a | g a < f a} (lt_of_lt_of_le hfg hcof)
      exact ⟨b, fun a ha => le_of_not_gt (fun h => (not_lt_of_ge ha) (hb a h))⟩
