import OMAReductions.R_mo_411865_R1
import Mathlib.Order.BooleanSubalgebra

/-! Credit: @bigdegenenergy. -/

open Cardinal Set
open OMA.S_mo_411865

namespace BoundedPartition

private def admissible {X I : Type} [LinearOrder X] (p : X → I) (s : Set X) : Prop :=
  ∃ b : X, ∃ t : Set I, ∀ x : X, ¬ x < b → (x ∈ s ↔ p x ∈ t)

private def algebra {X I : Type} [LinearOrder X] [Nonempty X] (p : X → I) :
    BooleanSubalgebra (Set X) where
  carrier := {s | admissible p s}
  bot_mem' := ⟨Classical.choice ‹Nonempty X›, ∅, fun _ _ => Iff.rfl⟩
  compl_mem' := by
    rintro s ⟨b, t, h⟩
    exact ⟨b, tᶜ, fun x hx => not_congr (h x hx)⟩
  supClosed' := by
    rintro s ⟨b, v, hb⟩ t ⟨c, w, hc⟩
    refine ⟨max b c, v ∪ w, fun x hx => ?_⟩
    exact (hb x (fun h => hx (h.trans_le (le_max_left _ _)))).or
      (hc x (fun h => hx (h.trans_le (le_max_right _ _))))
  infClosed' := by
    rintro s ⟨b, v, hb⟩ t ⟨c, w, hc⟩
    refine ⟨max b c, v ∩ w, fun x hx => ?_⟩
    exact (hb x (fun h => hx (h.trans_le (le_max_left _ _)))).and
      (hc x (fun h => hx (h.trans_le (le_max_right _ _))))

private theorem bounded_mem {X I : Type} [LinearOrder X] [Nonempty X] (p : X → I)
    {s : Set X} {b : X} (h : s ⊆ Iio b) : s ∈ algebra p :=
  ⟨b, ∅, fun x hx => ⟨fun hs => hx (h hs), False.elim⟩⟩

private theorem union_mem {X I : Type} [LinearOrder X] [Nonempty X] (p : X → I)
    (hc : ℵ₀ < Order.cof X) (f : ℕ → ↥(algebra p)) :
    (⋃ n, (f n).1) ∈ algebra p := by
  classical
  have hf : ∀ n, admissible p (f n).1 := fun n => (f n).2
  choose b t ht using hf
  have hn : ¬ IsCofinal (range b) := by
    intro h
    exact (not_le_of_gt hc) ((Order.cof_le h).trans (by simpa using (mk_range_le (f := b))))
  obtain ⟨c, hc⟩ := show ∃ c, ∀ n, b n < c by
    simpa [IsCofinal, not_le] using hn
  refine ⟨c, ⋃ n, t n, fun x hx => ?_⟩
  simp only [mem_iUnion]
  exact exists_congr fun n => ht n x (fun h => hx (h.trans (hc n)))

private theorem sigma {X I : Type} [LinearOrder X] [Nonempty X] (p : X → I)
    (hc : ℵ₀ < Order.cof X) : SigmaComplete ↥(algebra p) := by
  intro f
  refine ⟨⟨_, union_mem p hc f⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ x hx
    exact mem_iUnion.mpr ⟨n, hx⟩
  · intro s hs x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact hs (mem_range_self n) hn

private theorem glb_inter {X : Type} {A : BooleanSubalgebra (Set X)}
    (f : ℕ → ↥A) (a : ↥A) (h : a.1 = ⋂ n, (f n).1) : IsGLB (range f) a := by
  constructor
  · rintro _ ⟨n, rfl⟩ x hx
    rw [h] at hx
    exact mem_iInter.mp hx n
  · intro s hs x hx
    change x ∈ a.1
    rw [h]
    exact mem_iInter.mpr fun n => hs (mem_range_self n) hx

-- Restrict a filter along the preimage operation of a function defined on D.
private theorem select {X Y : Type} {A : BooleanSubalgebra (Set X)}
    (F : Order.PFilter ↥A) (hbot : (⊥ : ↥A) ∉ F)
    (hu : ∀ a : ↥A, a ∈ F ∨ aᶜ ∈ F)
    (hcc : ∀ (f : ℕ → ↥A) (a : ↥A), (∀ n, f n ∈ F) → IsGLB (range f) a → a ∈ F)
    (D : Set X) (r : D → Y)
    (hm : ∀ s : Set Y, {x | ∃ h : x ∈ D, r ⟨x, h⟩ ∈ s} ∈ A)
    (hD : (⟨D, by
      convert hm univ using 1
      ext x
      simp⟩ : ↥A) ∈ F)
    (hY : HasOnlyPrincipalCCUltrafilters (Set Y)) :
    ∃ y : Y, (⟨_, hm {y}⟩ : ↥A) ∈ F := by
  classical
  let g (s : Set Y) : ↥A := ⟨_, hm s⟩
  have hmono : Monotone g := by
    intro s t h x hx
    obtain ⟨hd, hs⟩ := hx
    exact ⟨hd, h hs⟩
  have gtop : g univ ∈ F := by
    convert hD using 1
    apply Subtype.ext
    ext x
    change (∃ h : x ∈ D, r ⟨x, h⟩ ∈ (univ : Set Y)) ↔ x ∈ D
    simp
  have gbot : g ∅ = ⊥ := by
    apply Subtype.ext
    ext x
    change (∃ h : x ∈ D, r ⟨x, h⟩ ∈ (∅ : Set Y)) ↔ x ∈ (∅ : Set X)
    simp
  let G : Order.PFilter (Set Y) := (Order.IsPFilter.of_def
    (F := {s : Set Y | g s ∈ F}) ⟨univ, gtop⟩ (by
      intro s hs t ht
      refine ⟨s ∩ t, ?_, inter_subset_left, inter_subset_right⟩
      apply F.mem_of_le _ (F.inf_mem hs ht)
      intro x hx
      obtain ⟨⟨hd, h₁⟩, ⟨_, h₂⟩⟩ := hx
      exact ⟨hd, h₁, h₂⟩) (fun h hs => F.mem_of_le (hmono h) hs)).toPFilter
  have hG (s : Set Y) : s ∈ G ↔ g s ∈ F := Iff.rfl
  obtain ⟨a, ha⟩ := hY G (by
    change g ∅ ∉ F
    rwa [gbot]) (by
    intro s
    change g s ∈ F ∨ g sᶜ ∈ F
    rcases hu (g s) with h | h
    · exact Or.inl h
    · right
      apply F.mem_of_le _ (F.inf_mem gtop h)
      intro x hx
      obtain ⟨⟨hd, _⟩, hn⟩ := hx
      exact ⟨hd, fun hs => hn ⟨hd, hs⟩⟩) (by
    intro f a hf ha
    have he : a = ⋂ n, f n := by
      apply le_antisymm
      · exact subset_iInter fun n => ha.1 (mem_range_self n)
      · apply ha.2
        rintro _ ⟨n, rfl⟩
        exact iInter_subset f n
    change g a ∈ F
    apply hcc (fun n => g (f n)) _ (fun n => (hG _).mp (hf n))
    apply glb_inter
    rw [he]
    ext x
    change (∃ h : x ∈ D, r ⟨x, h⟩ ∈ ⋂ n, f n) ↔ x ∈ ⋂ n, (g (f n)).1
    simp only [mem_iInter]
    constructor
    · rintro ⟨h, hh⟩ n
      exact ⟨h, hh n⟩
    · intro hh
      obtain ⟨hd, _⟩ := hh 0
      exact ⟨hd, fun n => by obtain ⟨_, hn⟩ := hh n; exact hn⟩)
  have hne : a.Nonempty := by
    by_contra hn
    have he : a = ∅ := not_nonempty_iff_eq_empty.mp hn
    exact hbot (gbot ▸ (hG ∅).mp ((ha ∅).mpr he.le))
  obtain ⟨y, hy⟩ := hne
  have hys : ({y} : Set Y) ∈ G := by
    rcases hu (g {y}) with h | h
    · exact (hG _).mpr h
    · exfalso
      have h' : g ({y} : Set Y)ᶜ ∈ F := by
        apply F.mem_of_le _ (F.inf_mem gtop h)
        intro x hx
        obtain ⟨⟨hd, _⟩, hn⟩ := hx
        exact ⟨hd, fun hs => hn ⟨hd, hs⟩⟩
      exact ((ha _).mp ((hG _).mpr h') hy) (mem_singleton y)
  exact ⟨y, (hG _).mp hys⟩

private theorem size {κ : Cardinal.{0}} [Nonempty κ.ord.ToType] (hκ : ℵ₀ ≤ κ) (hbig : κ < 2 ^< κ)
    {I : Type} (hI : #I < κ) (p : κ.ord.ToType → I) :
    #(↥(algebra p)) = 2 ^< κ := by
  classical
  let X := κ.ord.ToType
  let A := algebra p
  have hX : #X = κ := by simp [X]
  apply le_antisymm
  · let C := Σ b : X, Set (Iio b) × Set I
    let encode (c : C) : ↥A := ⟨Subtype.val '' c.2.1 ∪ {x | ¬ x < c.1 ∧ p x ∈ c.2.2},
      ⟨c.1, c.2.2, by
        intro x hx
        constructor
        · rintro (⟨y, _, rfl⟩ | h)
          · exact (hx y.property).elim
          · exact h.2
        · exact fun h => Or.inr ⟨hx, h⟩⟩⟩
    have hsurj : Function.Surjective encode := by
      intro s
      obtain ⟨b, t, ht⟩ := s.2
      refine ⟨⟨b, Subtype.val ⁻¹' s.1, t⟩, Subtype.ext (Set.ext fun x => ?_)⟩
      change (x ∈ Subtype.val '' (Subtype.val ⁻¹' s.1 : Set (Iio b)) ∨
        (¬ x < b ∧ p x ∈ t)) ↔ x ∈ s.1
      rw [Subtype.image_preimage_val]
      by_cases hx : x < b
      · simp [hx]
      · simp [hx, ht x hx]
    refine (mk_le_of_surjective hsurj).trans ?_
    have hω : ℵ₀ ≤ (2 : Cardinal) ^< κ := hκ.trans hbig.le
    have hmul : (2 : Cardinal) ^< κ * (2 ^< κ) = 2 ^< κ := by
      rw [mul_eq_max hω hω, max_self]
    change #C ≤ _
    rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ?_
    rw [← hmul]
    apply mul_le_mul'
    · exact hX.le.trans hbig.le
    · apply ciSup_le'
      intro b
      rw [mk_prod, mk_set, mk_set, lift_id, lift_id]
      exact (mul_le_mul' (le_powerlt 2 (mk_Iio_toType_ord_lt b)) (le_powerlt 2 hI)).trans hmul.le
  · apply powerlt_le.mpr
    intro c hc
    let e := Ordinal.principalSegToType (Cardinal.ord_lt_ord.mpr hc)
    let g (s : Set c.ord.ToType) : ↥A := ⟨e '' s, bounded_mem p (b := e.top) (by
      rintro x ⟨y, _, rfl⟩
      exact (e.mem_range_iff_rel' _).mp (mem_range_self y))⟩
    have hg : Function.Injective g := by
      intro s t h
      exact e.injective.image_injective (congrArg Subtype.val h)
    simpa only [mk_set, mk_ord_toType] using mk_le_of_injective hg

end BoundedPartition

open BoundedPartition

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_411865_R1.H1 := by
  classical
  intro κ hs hc hm hbig _
  let X := κ.ord.ToType
  have hX : #X = κ := by simp [X]
  have hcof : Order.cof X = κ.ord.cof := Ordinal.cof_toType _
  have hcnt : ℵ₀ < Order.cof X := hcof ▸ hc
  letI : Nonempty X := Cardinal.mk_ne_zero_iff.mp (hX ▸ (aleph0_pos.trans_le hs.aleph0_le).ne')
  letI : NoMaxOrder X := Cardinal.noMaxOrder hs.aleph0_le
  obtain ⟨I, hIcof, hI⟩ := Order.exists_cof_eq X
  have hIs : #I < κ := hI.trans_lt (hcof.trans_lt hs.cof_ord_lt)
  have hp' : ∀ x : X, ∃ i : I, x ≤ i.1 := by
    intro x
    obtain ⟨i, hi, hxi⟩ := hIcof x
    exact ⟨⟨i, hi⟩, hxi⟩
  choose p hp using hp'
  let A := algebra p
  refine ⟨↥A, inferInstance, size hs.aleph0_le hbig hIs p, sigma p hcnt, ?_⟩
  intro F hbot hu hcc
  have hpre (s : Set I) : {x | ∃ h : x ∈ (univ : Set X), p (⟨x,h⟩ : (univ : Set X)).1 ∈ s} ∈ A := by
    exact ⟨Classical.choice ‹Nonempty X›, s, fun x _ => by simp⟩
  obtain ⟨i, hi⟩ := select F hbot hu hcc univ (fun x => p x.1) hpre
    (show (⊤ : ↥A) ∈ F from F.top_mem) (hm I hIs.le)
  let D : Set X := p ⁻¹' {i}
  have he : {x | ∃ h : x ∈ (univ : Set X), p (⟨x,h⟩ : (univ : Set X)).1 ∈ ({i} : Set I)} = D := by
    ext x
    simp [D]
  have hDF : (⟨D, he ▸ hpre {i}⟩ : ↥A) ∈ F := by
    convert hi using 1
    exact Subtype.ext he.symm
  obtain ⟨b, hb⟩ := exists_gt i.1
  have hDb : D ⊆ Iio b := by
    intro x hx
    have heq : p x = i := hx
    exact (show x ≤ i.1 by simpa only [heq] using hp x).trans_lt hb
  have hDk : #D ≤ κ := (mk_subtype_le _).trans hX.le
  have hmD (s : Set D) : {x | ∃ h : x ∈ D, (⟨x,h⟩ : D) ∈ s} ∈ A :=
    bounded_mem p (fun _ ⟨h, _⟩ => hDb h)
  obtain ⟨x, hx⟩ := select F hbot hu hcc D id hmD hDF (hm D hDk)
  let a : ↥A := ⟨{x.1}, bounded_mem p (singleton_subset_iff.mpr (hDb x.2))⟩
  have hae : (⟨_, hmD {x}⟩ : ↥A) = a := by
    apply Subtype.ext
    ext y
    change (∃ h : y ∈ D, (⟨y,h⟩ : D) ∈ ({x} : Set D)) ↔ y ∈ ({x.1} : Set X)
    constructor
    · rintro ⟨h, he⟩
      exact congrArg Subtype.val (mem_singleton_iff.mp he)
    · intro hy
      have he := mem_singleton_iff.mp hy
      subst y
      exact ⟨x.2, mem_singleton x⟩
  have ha : a ∈ F := hae ▸ hx
  refine ⟨a, fun s => ⟨?_, fun h => F.mem_of_le h ha⟩⟩
  intro h
  change {x.1} ⊆ s.1
  apply singleton_subset_iff.mpr
  by_contra hn
  apply hbot
  have hz : a ⊓ s = ⊥ := by
    apply Subtype.ext
    ext y
    change (y ∈ ({x.1} : Set X) ∧ y ∈ s.1) ↔ y ∈ (∅ : Set X)
    simp only [mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hy⟩
    exact hn hy
  exact hz ▸ F.inf_mem ha h
