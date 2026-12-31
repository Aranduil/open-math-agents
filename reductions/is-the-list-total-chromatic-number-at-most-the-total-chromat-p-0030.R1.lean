import OMAStatements.S_is_the_list_total_chromatic_number_at_most_the_total_chromat_p_0030

-- Reduction is-the-list-total-chromatic-number-at-most-the-total-chromat-p-0030.R1 of Is the list total chromatic number at most the total chromatic number plus one?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_is_the_list_total_chromatic_number_at_most_the_total_chromat_p_0030_R1

open OMA.S_is_the_list_total_chromatic_number_at_most_the_total_chromat_p_0030
open Finset
open scoped Classical

-- B is a star inside the selected set S. A f x lists the colours still
-- available at x after colouring the exterior T. The star is one colour
-- short in aggregate and already has representatives except at one point.
-- Seek just one more colour in the union after the small changes fail.
def H1 : Prop :=
  ∀ (V E : Type) [Finite V] [Finite E] (p : E → Sym2 V) (k : ℕ)
    (c : V ⊕ E → Fin k), (∀ e, ¬ (p e).IsDiag) → IsTotalColouring p c →
    let R : V ⊕ E → V ⊕ E → Prop := fun x y => match x,y with
      | .inl u, .inl v => ∃ e, p e = s(u,v)
      | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ p e ∧ v ∈ p f
      | .inl v, .inr e | .inr e, .inl v => v ∈ p e
    ∀ (S : Finset (V ⊕ E)) (L : V ⊕ E → Finset ℕ),
    (∀ x ∈ S, (L x).card = k+1) →
    (S.biUnion L).card < S.card →
    (∀ a ∈ S.biUnion L, ∀ b ∈ S.biUnion L, ∃ x ∈ S, a ∈ L x ∧ b ∈ L x) →
    (∀ x ∈ S, k+1 ≤ (S.filter (R x)).card ∧ ∀ a ∈ L x, ∃ y ∈ S, R x y ∧ a ∈ L y) →
    (∀ T ⊆ S, ∀ K : V ⊕ E → Finset ℕ,
      (T ≠ S ∨ (T.biUnion K).card < (S.biUnion L).card) → (∀ x ∈ T, (K x).card = k+1) →
      ∃ f : V ⊕ E → ℕ, (∀ x ∈ T, f x ∈ K x) ∧ ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y) →
    ∀ v : V,
    let B := S.filter (fun x => match x with
      | .inl u => u = v
      | .inr e => v ∈ p e)
    let T := S \ B
    let A := fun (f : V ⊕ E → ℕ) x => L x \ (T.filter (R x)).image f
    let ok := fun (f : V ⊕ E → ℕ) => (∀ x ∈ T, f x ∈ L x) ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y
    let size := fun f (D : Finset (V ⊕ E)) => (D.biUnion (A f)).card
    3 ≤ B.card → ∀ f, ok f → size f B + 1 = B.card →
    (∃ x ∈ B, (∀ y ∈ B.erase x, f y ∈ A f y) ∧ Set.InjOn f ↑(B.erase x)) →
    (∀ g, ok g → (T.filter fun x => g x ≠ f x).card ≤ 2 → size g B ≤ size f B) →
    ∃ g, ok g ∧ size f B < size g B

-- With the full union large enough, repair one smallest tight deficit D.
-- Keep the full union large and all previously passing inequalities of
-- size at most |D|. No other intermediate sizes are imposed.
def H2 : Prop :=
  ∀ (V E : Type) [Finite V] [Finite E] (p : E → Sym2 V) (k : ℕ)
    (c : V ⊕ E → Fin k), (∀ e, ¬ (p e).IsDiag) → IsTotalColouring p c →
    let R : V ⊕ E → V ⊕ E → Prop := fun x y => match x,y with
      | .inl u, .inl v => ∃ e, p e = s(u,v)
      | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ p e ∧ v ∈ p f
      | .inl v, .inr e | .inr e, .inl v => v ∈ p e
    ∀ (S : Finset (V ⊕ E)) (L : V ⊕ E → Finset ℕ),
    (∀ x ∈ S, (L x).card = k+1) →
    (S.biUnion L).card < S.card →
    (∀ a ∈ S.biUnion L, ∀ b ∈ S.biUnion L, ∃ x ∈ S, a ∈ L x ∧ b ∈ L x) →
    (∀ x ∈ S, k+1 ≤ (S.filter (R x)).card ∧ ∀ a ∈ L x, ∃ y ∈ S, R x y ∧ a ∈ L y) →
    (∀ T ⊆ S, ∀ K : V ⊕ E → Finset ℕ,
      (T ≠ S ∨ (T.biUnion K).card < (S.biUnion L).card) → (∀ x ∈ T, (K x).card = k+1) →
      ∃ f : V ⊕ E → ℕ, (∀ x ∈ T, f x ∈ K x) ∧ ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y) →
    ∀ v : V,
    let B := S.filter (fun x => match x with
      | .inl u => u = v
      | .inr e => v ∈ p e)
    let T := S \ B
    let A := fun (f : V ⊕ E → ℕ) x => L x \ (T.filter (R x)).image f
    let ok := fun (f : V ⊕ E → ℕ) => (∀ x ∈ T, f x ∈ L x) ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y
    let size := fun f (D : Finset (V ⊕ E)) => (D.biUnion (A f)).card
    ∀ f, ok f → B.card ≤ size f B → ∀ D ⊂ B, 3 ≤ D.card → size f D + 1 = D.card →
    (∀ x ∈ D, size f (D.erase x) = size f D) →
    (∀ C ⊆ B, C.card < D.card → C.card ≤ size f C) →
    let repair := fun g => ok g ∧ B.card ≤ size g B ∧ D.card ≤ size g D ∧
      ∀ C ⊆ B, C.card ≤ D.card → C.card ≤ size f C → C.card ≤ size g C
    (∀ g, (T.filter fun x => g x ≠ f x).card ≤ 2 → ¬ repair g) → ∃ g, repair g

section StarBounds

-- An injection makes the set defining the ordinary minimum nonempty, even at order zero.
private lemma hasOptimum {V E : Type} [Finite V] [Finite E] (ends : E → Sym2 V)
    (hl : ∀ e, ¬ (ends e).IsDiag) :
    ∃ c : V ⊕ E → Fin (totalChromaticNumber ends), IsTotalColouring ends c := by
  let _ := Fintype.ofFinite (V ⊕ E)
  apply Nat.sInf_mem (s := {k : ℕ | ∃ c : V ⊕ E → Fin k, IsTotalColouring ends c})
  let f := Fintype.equivFin (V ⊕ E)
  refine ⟨_, f, ?_, ?_, ?_⟩
  · intro e u v h he
    have huv : u = v := Sum.inl.inj (f.injective he)
    exact hl e (h.symm ▸ Sym2.mk_isDiag_iff.mpr huv)
  · intro e g h _ _ _ he
    exact h (Sum.inr.inj (f.injective he))
  · intro e v _ he
    cases f.injective he

-- The incident edges must avoid the centre colour.
private lemma starBound {V E : Type} (ends : E → Sym2 V) {k : ℕ}
    (c : V ⊕ E → Fin k) (hc : IsTotalColouring ends c) (v : V)
    (F : Finset E) (hf : ∀ e ∈ F, v ∈ ends e) :
    F.card + 1 ≤ k := by
  have hi : Set.InjOn (fun e => c (.inr e)) ↑F := by
    intro e he f hfe heq
    by_contra hne
    exact hc.2.1 e f hne v (hf e he) (hf f hfe) heq
  have hn : c (.inl v) ∉ F.image (fun e => c (.inr e)) := by
    rintro h
    obtain ⟨e,he,heq⟩ := mem_image.mp h
    exact hc.2.2 e v (hf e he) heq
  simpa only [card_insert_of_notMem hn, card_image_of_injOn hi, Fintype.card_fin] using
    card_le_univ (insert (c (.inl v)) (F.image (fun e => c (.inr e))))

-- A vertex has at most one outside neighbour per incident edge. An edge can
-- only meet outside elements at its other endpoint, where their colours
-- and the colour of the edge itself are all distinct.
private lemma exteriorBound {V E : Type} [Finite E] (p : E → Sym2 V) {k : ℕ}
    (c : V ⊕ E → Fin k) (hc : IsTotalColouring p c) (S : Finset (V ⊕ E)) (v : V) :
    let R : V ⊕ E → V ⊕ E → Prop := fun x y => match x,y with
      | .inl u, .inl v => ∃ e, p e = s(u,v)
      | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ p e ∧ v ∈ p f
      | .inl v, .inr e | .inr e, .inl v => v ∈ p e
    let B := S.filter (fun x => match x with
      | .inl u => u = v
      | .inr e => v ∈ p e)
    ∀ x ∈ B, ((S \ B).filter (R x)).card + 1 ≤ k := by
  intro R B x hx
  cases x with
  | inl u =>
    have hu : u = v := (mem_filter.mp hx).2
    subst u
    let _ := Fintype.ofFinite E
    let F := univ.filter (fun e : E => v ∈ p e)
    have hf : F.card + 1 ≤ k := starBound p c hc v F (fun _ h => (mem_filter.mp h).2)
    let g : E → V ⊕ E := fun e =>
      if h : v ∈ p e then .inl (Sym2.Mem.other h) else .inr e
    have hs : ((S \ B).filter (R (.inl v))) ⊆ F.image g := by
      intro z hz
      obtain ⟨ht,ha⟩ := mem_filter.mp hz
      obtain ⟨hzs,hzb⟩ := mem_sdiff.mp ht
      cases z with
      | inl w =>
        change ∃ e, p e = s(v,w) at ha
        obtain ⟨e,he⟩ := ha
        have hm : v ∈ p e := by rw [he]; simp
        refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,hm⟩, ?_⟩
        dsimp only [g]
        rw [dif_pos hm, Sym2.congr_right.mp ((Sym2.other_spec hm).trans he)]
      | inr e =>
        exact (hzb (mem_filter.mpr ⟨hzs,ha⟩)).elim
    exact le_trans (Nat.add_le_add_right ((card_le_card hs).trans card_image_le) 1) hf
  | inr e =>
    have hv : v ∈ p e := (mem_filter.mp hx).2
    let w := Sym2.Mem.other hv
    have he : p e = s(v,w) := (Sym2.other_spec hv).symm
    let U := (S \ B).filter (R (.inr e))
    have hw : ∀ z ∈ insert (Sum.inr e) U, (match z with
        | .inl u => u = w
        | .inr i => w ∈ p i) := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · change w ∈ p e
        rw [he]; simp
      obtain ⟨ht,ha⟩ := mem_filter.mp hz
      obtain ⟨hzs,hzb⟩ := mem_sdiff.mp ht
      cases z with
      | inl u =>
        change u ∈ p e at ha
        rw [he, Sym2.mem_iff] at ha
        exact ha.resolve_left (fun h => hzb (mem_filter.mpr ⟨hzs,h⟩))
      | inr i =>
        change e ≠ i ∧ ∃ a, a ∈ p e ∧ a ∈ p i at ha
        obtain ⟨_,a,h₁,h₂⟩ := ha
        rw [he, Sym2.mem_iff] at h₁
        rcases h₁ with rfl|rfl
        · exact (hzb (mem_filter.mpr ⟨hzs,h₂⟩)).elim
        · exact h₂
    have hi : Set.InjOn c ↑(insert (Sum.inr e) U) := by
      intro a ha b hb heq
      have h₁ := hw a ha
      have h₂ := hw b hb
      cases a with
      | inl u =>
        change u = w at h₁
        subst u
        cases b with
        | inl u => exact congrArg Sum.inl (Eq.symm h₂)
        | inr i => exact (hc.2.2 i w h₂ heq.symm).elim
      | inr i =>
        cases b with
        | inl u =>
          change u = w at h₂
          subst u
          exact (hc.2.2 i w h₁ heq).elim
        | inr j =>
          have hij : i = j := by
            by_contra hn
            exact hc.2.1 i j hn w h₁ h₂ heq
          exact congrArg Sum.inr hij
    have hn : Sum.inr e ∉ U :=
      fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hx
    simpa only [card_image_of_injOn hi, card_insert_of_notMem hn, Fintype.card_fin] using
      card_le_univ ((insert (Sum.inr e) U).image c)

end StarBounds

section Obstructions
variable {α : Type} (R : α → α → Prop) (S : Finset α) (L : α → Finset ℕ)

-- Finset form of Hall's theorem on a subset, with a total function as output.
private lemma chooseDistinct
    (h : ∀ U ⊆ S, U.card ≤ (U.biUnion L).card) :
    ∃ f : α → ℕ, Set.InjOn f ↑S ∧ ∀ x ∈ S, f x ∈ L x := by
  have hall : ∀ U : Finset S, U.card ≤ (U.biUnion fun x => L x.val).card := by
    intro U
    have he := h (U.image Subtype.val) (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact y.property)
    rw [card_image_of_injective _ Subtype.val_injective] at he
    refine he.trans (card_le_card ?_)
    intro a ha
    obtain ⟨x, hx, hax⟩ := mem_biUnion.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨y, hy, hax⟩
  obtain ⟨g, hi, hg⟩ :=
    (all_card_le_biUnion_card_iff_exists_injective fun x : S => L x.val).mp hall
  refine ⟨fun x => if h : x ∈ S then g ⟨x,h⟩ else 0, ?_, ?_⟩
  · intro x hx y hy eq
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [dif_pos hx, dif_pos hy] at eq
    exact congrArg Subtype.val (hi eq)
  · intro x hx
    simpa only [dif_pos hx] using hg ⟨x,hx⟩

-- Choose a largest Hall-deficient subset. Its complement can be coloured
-- injectively using only colours absent on the subset. Thus minimality
-- forces the subset to be the entire obstruction.
private lemma smallPot
    (bad : ¬ ∃ f : α → ℕ, (∀ x ∈ S, f x ∈ L x) ∧
      ∀ x ∈ S, ∀ y ∈ S, R x y → f x ≠ f y)
    (mini : ∀ T ⊂ S, ∃ f : α → ℕ, (∀ x ∈ T, f x ∈ L x) ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y)
    (irr : ∀ x, ¬ R x x) :
    (S.biUnion L).card < S.card := by
  have fail : ¬ ∀ U ⊆ S, U.card ≤ (U.biUnion L).card := by
    intro h
    obtain ⟨f, hf, hmem⟩ := chooseDistinct S L h
    exact bad ⟨f, hmem, fun x hx y hy hxy he ↦ irr x ((hf hx hy he).symm ▸ hxy)⟩
  push Not at fail
  let A := S.powerset.filter fun U => (U.biUnion L).card < U.card
  have ha : A.Nonempty := by
    obtain ⟨U, hU, hs⟩ := fail
    exact ⟨U, mem_filter.mpr ⟨mem_powerset.mpr hU, hs⟩⟩
  obtain ⟨U,hU,hm⟩ := A.exists_max_image Finset.card ha
  obtain ⟨hu, hlt⟩ := mem_filter.mp hU
  have hs := mem_powerset.mp hu
  by_cases heq : U = S
  · exact heq ▸ hlt
  obtain ⟨f,hf,hf'⟩ := mini U (Finset.ssubset_iff_subset_ne.mpr ⟨hs, heq⟩)
  let K := fun x => L x \ U.biUnion L
  have hall : ∀ T ⊆ S \ U, T.card ≤ (T.biUnion K).card := by
    intro T hT
    by_contra! he
    have hd : Disjoint U T := disjoint_left.mpr fun _ hu' ht => (mem_sdiff.mp (hT ht)).2 hu'
    have hsub : U ∪ T ⊆ S := union_subset hs fun x hx => (mem_sdiff.mp (hT hx)).1
    have hpu : (U ∪ T).biUnion L ⊆ (U.biUnion L) ∪ T.biUnion K := by
      intro a ha'
      obtain ⟨x,hx,hax⟩ := mem_biUnion.mp ha'
      by_cases hc : a ∈ U.biUnion L
      · exact mem_union_left _ hc
      have ht := (mem_union.mp hx).resolve_left (fun hu' => hc (mem_biUnion.mpr ⟨x,hu',hax⟩))
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,ht,mem_sdiff.mpr ⟨hax,hc⟩⟩)
    have hcard := (card_le_card hpu).trans (card_union_le _ _)
    have hh := card_union_of_disjoint hd
    have hmax := hm (U ∪ T) (mem_filter.mpr ⟨mem_powerset.mpr hsub, by omega⟩)
    omega
  obtain ⟨g, hg, hg'⟩ := chooseDistinct (S \ U) K hall
  have sep : ∀ x ∈ U, ∀ y ∈ S, y ∉ U → f x ≠ g y := by
    intro x hx y hy hy' he
    exact (mem_sdiff.mp (hg' y (mem_sdiff.mpr ⟨hy,hy'⟩))).2
      (he ▸ mem_biUnion.mpr ⟨x,hx,hf x hx⟩)
  exfalso
  apply bad
  refine ⟨fun x => if x ∈ U then f x else g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact hf x ‹_›
    · exact (mem_sdiff.mp (hg' x (mem_sdiff.mpr ⟨hx,‹_›⟩))).1
  · intro x hx y hy hxy
    dsimp only
    split <;> split
    · exact hf' x ‹_› y ‹_› hxy
    · exact sep x ‹_› y hy ‹_›
    · exact (sep y ‹_› x hx ‹_›).symm
    · intro he
      have h := hg (mem_sdiff.mpr ⟨hx,‹_›⟩) (mem_sdiff.mpr ⟨hy,‹_›⟩) he
      exact irr x (h.symm ▸ hxy)

-- In a colouring with one element deleted, its neighbours must block its whole list.
private lemma criticalStar
    (bad : ¬ ∃ f : α → ℕ, (∀ x ∈ S, f x ∈ L x) ∧
      ∀ x ∈ S, ∀ y ∈ S, R x y → f x ≠ f y)
    (mini : ∀ T ⊂ S, ∃ f : α → ℕ, (∀ x ∈ T, f x ∈ L x) ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y)
    (irr : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (x : α) (hx : x ∈ S) :
    ∃ f : α → ℕ, (∀ y ∈ S.erase x, f y ∈ L y) ∧
      (∀ y ∈ S.erase x, ∀ z ∈ S.erase x, R y z → f y ≠ f z) ∧
      L x ⊆ (S.filter (R x)).image f := by
  obtain ⟨f, hf, hg⟩ := mini _ (erase_ssubset hx)
  refine ⟨f,hf,hg,?_⟩
  intro a ha
  by_contra hn
  have havoid : ∀ y ∈ S, R x y → a ≠ f y := by
    intro y hy hxy he
    exact hn (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩,he.symm⟩)
  apply bad
  refine ⟨fun y => if y = x then a else f y, ?_, ?_⟩
  · intro y hy
    dsimp only
    split
    · subst y; exact ha
    · exact hf _ (mem_erase.mpr ⟨‹_›,hy⟩)
  · intro y hy z hz hyz
    dsimp only
    split <;> split
    · subst y; subst z; exact (irr x hyz).elim
    · subst y; exact havoid z hz hyz
    · subst z; exact (havoid y hy (sym _ _ hyz)).symm
    · exact hg _ (mem_erase.mpr ⟨‹_›,hy⟩) _ (mem_erase.mpr ⟨‹_›,hz⟩) hyz

-- Two colours that never occur on the same list can be identified.
-- Any solution after identification lifts by choosing a preimage in each list.
private lemma mergePair (a b : ℕ)
    (miss : ∀ x ∈ S, a ∈ L x → b ∉ L x)
    (bad : ¬ ∃ f : α → ℕ, (∀ x ∈ S, f x ∈ L x) ∧
      ∀ x ∈ S, ∀ y ∈ S, R x y → f x ≠ f y)
    (ha : a ∈ S.biUnion L) (hb : b ∈ S.biUnion L) (hne : a ≠ b) :
    ∃ K : α → Finset ℕ, (∀ x ∈ S, (K x).card = (L x).card) ∧
      (S.biUnion K).card < (S.biUnion L).card ∧
      ¬ ∃ f : α → ℕ, (∀ x ∈ S, f x ∈ K x) ∧
        ∀ x ∈ S, ∀ y ∈ S, R x y → f x ≠ f y := by
  let p := fun c : ℕ => if c = a then b else c
  refine ⟨fun x => (L x).image p, ?_, ?_, ?_⟩
  · intro x hx
    apply card_image_of_injOn
    intro u hu v hv he
    change u ∈ L x at hu
    change v ∈ L x at hv
    unfold p at he
    split at he <;> split at he <;> grind
  · apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,hux⟩ := mem_biUnion.mp hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hux
      unfold p
      split
      · exact hb
      · exact mem_biUnion.mpr ⟨x,hx,ht⟩
    · intro he
      rw [← he] at ha
      obtain ⟨x,_,hax⟩ := mem_biUnion.mp ha
      obtain ⟨t,_,ht⟩ := mem_image.mp hax
      unfold p at ht
      split at ht <;> grind
  · rintro ⟨f,hf,hc⟩
    have hex : ∀ x, ∃ c, x ∈ S → c ∈ L x ∧ p c = f x := by
      intro x
      by_cases h : x ∈ S
      · obtain ⟨c,hc',he⟩ := mem_image.mp (hf x h)
        exact ⟨c,fun _ => ⟨hc',he⟩⟩
      · exact ⟨0,fun hx => (h hx).elim⟩
    choose g hg using hex
    apply bad
    refine ⟨g, fun x hx => (hg x hx).1, ?_⟩
    intro x hx y hy hr he
    apply hc x hx y hy hr
    rw [← (hg x hx).2, ← (hg y hy).2, he]

-- Minimize the number of elements first, then the number of colours.
-- This yields induction hypotheses for every smaller set and every smaller palette.
private lemma criticalSet [Finite α]
    (irr : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (q : ℕ) (ex : ∃ K : α → Finset ℕ, (∀ x, (K x).card = q) ∧
      ¬ ∃ f : α → ℕ, (∀ x, f x ∈ K x) ∧ (∀ x y, R x y → f x ≠ f y)) :
    ∃ S : Finset α, ∃ L : α → Finset ℕ,
      (∀ x ∈ S, (L x).card = q) ∧
      (S.biUnion L).card < S.card ∧
      (∀ a ∈ S.biUnion L, ∀ b ∈ S.biUnion L, ∃ x ∈ S, a ∈ L x ∧ b ∈ L x) ∧
      (∀ T ⊆ S, ∀ K : α → Finset ℕ,
        (T ≠ S ∨ (T.biUnion K).card < (S.biUnion L).card) → (∀ x ∈ T, (K x).card = q) →
        ∃ f : α → ℕ, (∀ x ∈ T, f x ∈ K x) ∧ ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y) ∧
      (∀ x ∈ S, q ≤ (S.filter (R x)).card ∧
        ∀ a ∈ L x, ∃ y ∈ S, R x y ∧ a ∈ L y) ∧
      ¬ ∃ f : α → ℕ, (∀ x ∈ S, f x ∈ L x) ∧
        ∀ x ∈ S, ∀ y ∈ S, R x y → f x ≠ f y := by
  let _ := Fintype.ofFinite α
  let B := fun (T : Finset α) (K : α → Finset ℕ) =>
    (∀ x ∈ T, (K x).card = q) ∧
    ¬ ∃ f : α → ℕ, (∀ x ∈ T, f x ∈ K x) ∧ ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y
  let A : Finset (Finset α) := univ.filter fun T => ∃ K, B T K
  have ha : A.Nonempty := by
    obtain ⟨K,hq,hb⟩ := ex
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, K, fun x _ => hq x, ?_⟩⟩
    rintro ⟨f,hf,hg⟩
    exact hb ⟨f,fun x => hf _ (mem_univ x),fun x y => hg _ (mem_univ x) _ (mem_univ y)⟩
  obtain ⟨S,hs,hmin⟩ := A.exists_min_image Finset.card ha
  have hpal : ∃ n, ∃ L : α → Finset ℕ, B S L ∧ (S.biUnion L).card = n := by
    obtain ⟨K,hk⟩ := (mem_filter.mp hs).2
    exact ⟨_,K,hk,rfl⟩
  obtain ⟨L,⟨hl,bad⟩,hp⟩ := Nat.find_spec hpal
  have mini : ∀ T ⊆ S, ∀ K : α → Finset ℕ,
        (T ≠ S ∨ (T.biUnion K).card < (S.biUnion L).card) → (∀ x ∈ T, (K x).card = q) →
        ∃ f : α → ℕ, (∀ x ∈ T, f x ∈ K x) ∧ ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y := by
    intro T ht K hsm hk
    by_contra hn
    by_cases h : T = S
    · subst T
      have hlt := hsm.resolve_left (not_not.mpr rfl)
      have hle := Nat.find_min' hpal (m := (S.biUnion K).card) ⟨K,⟨hk,hn⟩,rfl⟩
      omega
    · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,h⟩)
      exact (not_le.mpr hlt) (hmin T (mem_filter.mpr ⟨mem_univ _,K,hk,hn⟩))
  have ml := fun T (ht : T ⊂ S) => mini T ht.1 L
    (Or.inl (Finset.ssubset_iff_subset_ne.mp ht).2) (fun x hx => hl x (ht.1 hx))
  refine ⟨S,L,hl,smallPot R S L bad ml irr,?_,mini,?_,bad⟩
  · intro a ha b hb
    by_contra! hm
    have hn : a ≠ b := by
      obtain ⟨x,hx,hax⟩ := mem_biUnion.mp ha
      exact fun e => hm x hx hax (e ▸ hax)
    obtain ⟨K,hk,hlt,hbad⟩ := mergePair R S L a b hm bad ha hb hn
    exact hbad (mini S (by rfl) K (Or.inr hlt) (fun x hx => (hk x hx).trans (hl x hx)))
  · intro x hx
    obtain ⟨f,hf,_,hsub⟩ := criticalStar R S L bad ml irr sym x hx
    refine ⟨(hl x hx).symm.le.trans ((card_le_card hsub).trans card_image_le), ?_⟩
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hsub ha)
    obtain ⟨hys,hxy⟩ := mem_filter.mp hy
    have hyx : y ≠ x := by rintro rfl; exact irr _ hxy
    exact ⟨y,hys,hxy,hf _ (mem_erase.mpr ⟨hyx,hys⟩)⟩

end Obstructions

-- A finite upper bound on the score suffices even for an infinite domain.
private lemma bestScore {ι : Type} (P : ι → Prop) (F : ι → ℕ) (n : ℕ)
    (hn : ∀ i, F i ≤ n) (ex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → F j ≤ F i := by
  let C := (range (n+1)).filter fun r => ∃ i, P i ∧ F i = r
  have hm : ∀ i, P i → F i ∈ C := by
    intro i h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hn i)),i,h,rfl⟩
  have h : C.Nonempty := by
    obtain ⟨i, hi⟩ := ex
    exact ⟨F i, hm i hi⟩
  obtain ⟨i, hi, he⟩ := (mem_filter.mp (max'_mem C h)).2
  refine ⟨i,hi,?_⟩
  intro j hj
  rw [he]
  exact le_max' C (F j) (hm j hj)

-- Start with distinct representatives for all but one star element.
-- Grow the union first. Then enforce Hall's inequalities by increasing
-- cardinality. At each size maximize the number of already passing tests.
-- A failing test would be tight after any deletion, and repairing it
-- would strictly increase this finite score. Finally glue in an SDR.
private lemma hallStar {α : Type} [DecidableEq α] (R : α → α → Prop) (S B : Finset α) (L : α → Finset ℕ)
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x) :
    let T := S \ B
    let A := fun (f : α → ℕ) x => L x \ (T.filter (R x)).image f
    let ok := fun (f : α → ℕ) => (∀ x ∈ T, f x ∈ L x) ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → f x ≠ f y
    let size := fun f (D : Finset α) => (D.biUnion (A f)).card
    (∃ f, ok f ∧ ∃ x ∈ B, (∀ y ∈ B.erase x, f y ∈ A f y) ∧ Set.InjOn f ↑(B.erase x)) →
    (∀ f, ∀ x ∈ B, 2 ≤ (A f x).card) →
    (3 ≤ B.card → ∀ f, ok f → size f B + 1 = B.card →
    (∃ x ∈ B, (∀ y ∈ B.erase x, f y ∈ A f y) ∧ Set.InjOn f ↑(B.erase x)) →
    (∀ g, ok g → (T.filter fun x => g x ≠ f x).card ≤ 2 → size g B ≤ size f B) →
    ∃ g, ok g ∧ size f B < size g B) →
    (∀ f, ok f → B.card ≤ size f B → ∀ D ⊂ B, 3 ≤ D.card → size f D + 1 = D.card →
    (∀ x ∈ D, size f (D.erase x) = size f D) →
    (∀ C ⊆ B, C.card < D.card → C.card ≤ size f C) →
    let repair := fun g => ok g ∧ B.card ≤ size g B ∧ D.card ≤ size g D ∧
      ∀ C ⊆ B, C.card ≤ D.card → C.card ≤ size f C → C.card ≤ size g C
    (∀ g, (T.filter fun x => g x ≠ f x).card ≤ 2 → ¬ repair g) → ∃ g, repair g) →
    ∃ f : α → ℕ, (∀ x ∈ S, f x ∈ L x) ∧ ∀ x ∈ S, ∀ y ∈ S, R x y → f x ≠ f y := by
  intro T A ok size init two grow improve
  have tiny : ∀ f, ∀ D ⊆ B, D.card ≤ 2 → D.card ≤ size f D := by
    intro f D hd hh
    by_cases h : D.Nonempty
    · obtain ⟨x,hx⟩ := h
      have hsub : A f x ⊆ D.biUnion (A f) :=
        fun _ ha => mem_biUnion.mpr ⟨x,hx,ha⟩
      exact hh.trans ((two f x (hd hx)).trans (card_le_card hsub))
    · simp [not_nonempty_iff_eq_empty.mp h]
  have good : ∃ f, ok f ∧ B.card ≤ size f B := by
    obtain ⟨f,hf,x,hx,hm,hi⟩ := init
    have hsub : (B.erase x).image f ⊆ B.biUnion (A f) := by
      intro a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨y, (mem_erase.mp hy).2, hm y hy⟩
    have hn : (B.erase x).card ≤ size f B := by
      rw [← card_image_of_injOn hi]
      exact card_le_card hsub
    have he := card_erase_add_one hx
    by_contra! none
    have hbad := none f hf
    have hb : 3 ≤ B.card := by
      by_contra! h
      exact (not_le.mpr hbad) (tiny f B (by rfl) (by omega))
    have one : size f B + 1 = B.card := by omega
    obtain ⟨g,hg,gt⟩ := grow hb f hf one ⟨x,hx,hm,hi⟩
      (fun g hg _ => by have := none g hg; omega)
    exact (not_le.mpr (none g hg)) (by omega)
  let P := fun (r : ℕ) f => ok f ∧ B.card ≤ size f B ∧
    ∀ D ⊆ B, D.card ≤ r → D.card ≤ size f D
  have all : ∀ r, ∃ f, P r f := by
    intro r
    induction r with
    | zero =>
      obtain ⟨f,hf,hb⟩ := good
      exact ⟨f,hf,hb,fun D hd h => tiny f D hd (by omega)⟩
    | succ r ih =>
      let tests := fun f => B.powerset.filter fun D =>
        D.card ≤ r+1 ∧ D.card ≤ size f D
      have bd : ∀ f, (tests f).card ≤ B.powerset.card :=
        fun _ => card_filter_le _ _
      obtain ⟨f,⟨hf,hb,hprev⟩,hmax⟩ :=
        bestScore (P r) (fun f => (tests f).card) _ bd ih
      refine ⟨f,hf,hb,?_⟩
      intro D hd hr
      by_contra! hbad
      have he : D.card = r+1 := by
        by_contra h
        exact (not_le.mpr hbad) (hprev D hd (by omega))
      have ht : D ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hd,by
        rintro rfl
        exact (not_le.mpr hbad) hb⟩
      have h3 : 3 ≤ D.card := by
        by_contra! h
        exact (not_le.mpr hbad) (tiny f D hd (by omega))
      let repair := fun g => ok g ∧ B.card ≤ size g B ∧ D.card ≤ size g D ∧
        ∀ C ⊆ B, C.card ≤ D.card → C.card ≤ size f C → C.card ≤ size g C
      have no : ∀ g, ¬ repair g := by
        rintro g ⟨hg,hgb,hgd,pres⟩
        have pg : P r g := ⟨hg,hgb, fun C hc h =>
          pres C hc (by omega) (hprev C hc h)⟩
        have hlt : tests f ⊂ tests g := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
          · intro C hc
            obtain ⟨hcb,hcr,hsat⟩ := mem_filter.mp hc
            exact mem_filter.mpr ⟨hcb,hcr,pres C (mem_powerset.mp hcb) (by omega) hsat⟩
          · intro h
            have hmem : D ∈ tests g := mem_filter.mpr ⟨mem_powerset.mpr hd,hr,hgd⟩
            rw [← h] at hmem
            exact (not_le.mpr hbad) (mem_filter.mp hmem).2.2
        exact (not_le.mpr (card_lt_card hlt)) (hmax g pg)
      have tight : ∀ x ∈ D, size f (D.erase x) = size f D ∧ size f D + 1 = D.card := by
        intro x hx
        have hcard := card_erase_add_one hx
        have hlo := hprev (D.erase x) ((erase_subset x D).trans hd) (by omega)
        have hhi : size f (D.erase x) ≤ size f D :=
          card_le_card (biUnion_subset_biUnion_of_subset_left _ (erase_subset x D))
        omega
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
      obtain ⟨g,hg⟩ := improve f hf hb D ht h3 (tight x hx).2 (fun y hy => (tight y hy).1)
        (fun C hc h => hprev C hc (by omega)) (fun g _ => no g)
      exact no g hg
  obtain ⟨f,⟨hf,hf'⟩,_,hh⟩ := all B.card
  obtain ⟨g,hi,hg⟩ := chooseDistinct B (A f) (fun D hd => hh D hd (card_le_card hd))
  have sep : ∀ x ∈ B, ∀ y ∈ T, R x y → g x ≠ f y := by
    intro x hx y hy hxy he
    exact (mem_sdiff.mp (hg x hx)).2 (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩,he.symm⟩)
  refine ⟨fun x => if x ∈ B then g x else f x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact (mem_sdiff.mp (hg x ‹_›)).1
    · exact hf x (mem_sdiff.mpr ⟨hx,‹_›⟩)
  · intro x hx y hy hxy
    dsimp only
    split <;> split
    · intro he
      have heq : x = y := hi ‹_› ‹_› he
      exact irr x (heq.symm ▸ hxy)
    · exact sep _ ‹_› _ (mem_sdiff.mpr ⟨hy,‹_›⟩) hxy
    · exact (sep _ ‹_› _ (mem_sdiff.mpr ⟨hx,‹_›⟩) (sym x y hxy)).symm
    · exact hf' _ (mem_sdiff.mpr ⟨hx,‹_›⟩) _ (mem_sdiff.mpr ⟨hy,‹_›⟩) hxy

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → type_of% @OMA.S_is_the_list_total_chromatic_number_at_most_the_total_chromat_p_0030.main := by
  intro h1 h2 V E _ _ p hl
  let k := totalChromaticNumber p
  obtain ⟨c,hc⟩ := hasOptimum p hl
  let R : V ⊕ E → V ⊕ E → Prop := fun x y => match x,y with
      | .inl u, .inl v => ∃ e, p e = s(u,v)
      | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ p e ∧ v ∈ p f
      | .inl v, .inr e | .inr e, .inl v => v ∈ p e
  have irr : ∀ x, ¬ R x x := by
    rintro (v|e)
    · rintro ⟨e, he⟩
      exact hl e (he.symm ▸ Sym2.mk_isDiag_iff.mpr rfl)
    · exact fun h => h.1 rfl
  have sym : ∀ x y, R x y → R y x := by
    rintro (u|e) (v|i) h
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,hj.trans Sym2.eq_swap⟩
    · exact h
    · exact h
    · obtain ⟨hne,v,hv,hi⟩ := h
      exact ⟨hne.symm,v,hi,hv⟩
  apply Nat.sInf_le (s := {m : ℕ | ∀ L : V ⊕ E → Finset ℕ, (∀ x, (L x).card = m) →
    IsTotallyListColourable p L})
  intro L hL
  by_contra bad
  have fail : ¬ ∃ f : V ⊕ E → ℕ, (∀ x, f x ∈ L x) ∧ ∀ x y, R x y → f x ≠ f y := by
    rintro ⟨f,hf,hr⟩
    exact bad ⟨f,⟨fun e u v h => hr (.inl u) (.inl v) ⟨e,h⟩,
      fun e i hn v h h' => hr (.inr e) (.inr i) ⟨hn,v,h,h'⟩,
      fun e v h => hr (.inr e) (.inl v) h⟩,hf⟩
  obtain ⟨S,K,hk,hpot,pair,mini,counts,hn⟩ :=
    criticalSet R irr sym (k+1) ⟨L,hL,fail⟩
  have hpos : S.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt hpot)
  have existsStar : ∃ v : V, ∃ x ∈ S, (match x with
      | .inl u => u = v
      | .inr e => v ∈ p e) := by
    obtain ⟨u|e,hx⟩ := hpos
    · exact ⟨u,.inl u,hx,rfl⟩
    · have hex : ∀ z : Sym2 V, ∃ v, v ∈ z := by
        intro z
        induction z using Sym2.ind with
        | _ a b =>
          exact ⟨a, by simp⟩
      obtain ⟨v,hv⟩ := hex (p e)
      exact ⟨v,.inr e,hx,hv⟩
  obtain ⟨v,x,hxs,hx⟩ := existsStar
  let B := S.filter (fun x => match x with
      | .inl u => u = v
      | .inr e => v ∈ p e)
  have hxb : x ∈ B := mem_filter.mpr ⟨hxs,hx⟩
  have clique : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → R y z := by
    intro y hy z hz hne
    have h₁ := (mem_filter.mp hy).2
    have h₂ := (mem_filter.mp hz).2
    cases y with
    | inl a =>
      change a = v at h₁
      subst a
      cases z with
      | inl b => exact (hne (congrArg Sum.inl (Eq.symm h₂))).elim
      | inr j => exact h₂
    | inr i =>
      cases z with
      | inl b =>
        change b = v at h₂
        subst b
        exact h₁
      | inr j => exact ⟨fun h => hne (congrArg Sum.inr h),v,h₁,h₂⟩
  apply hn
  apply hallStar R S B K sym irr
  · obtain ⟨f,hf,hr⟩ := mini _ (erase_subset x S) K
      (Or.inl (Finset.ssubset_iff_subset_ne.mp (erase_ssubset hxs)).2)
      (fun y hy => hk _ (mem_erase.mp hy).2)
    have ht : S \ B ⊆ S.erase x := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
      exact mem_erase.mpr ⟨by rintro rfl; exact h₂ hxb,h₁⟩
    have he : B.erase x ⊆ S.erase x := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨h₁,(mem_filter.mp h₂).1⟩
    refine ⟨f,⟨fun y hy => hf _ (ht hy), fun y hy z hz => hr _ (ht hy) _ (ht hz)⟩,
      x,hxb,?_,?_⟩
    · intro y hy
      refine mem_sdiff.mpr ⟨hf _ (he hy),?_⟩
      intro h
      obtain ⟨z,hz,hzy⟩ := mem_image.mp h
      obtain ⟨hzt,hyz⟩ := mem_filter.mp hz
      exact hr _ (he hy) _ (ht hzt) hyz hzy.symm
    · intro y hy z hz heq
      by_contra hne
      exact hr _ (he hy) _ (he hz)
        (clique y (mem_erase.mp hy).2 z (mem_erase.mp hz).2 hne) heq
  · intro f y hy
    have h₀ : (K y).card = k+1 := hk y (mem_filter.mp hy).1
    have h₁ : ((S \ B).filter (R y)).card + 1 ≤ k := exteriorBound p c hc S v y hy
    have h₂ : (((S \ B).filter (R y)).image f).card ≤ ((S \ B).filter (R y)).card :=
      card_image_le
    have h₃ := card_le_card_sdiff_add_card (s := K y) (t := ((S \ B).filter (R y)).image f)
    change 2 ≤ (K y \ ((S \ B).filter (R y)).image f).card
    omega
  · exact h1 V E p k c hl hc S K hk hpot pair counts mini v
  · exact h2 V E p k c hl hc S K hk hpot pair counts mini v

end OMA.R_is_the_list_total_chromatic_number_at_most_the_total_chromat_p_0030_R1
