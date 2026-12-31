import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Relative simplicial approximation: bisect longest inner edges of the boundary of a simplex; one facet stays untouched.
open Finset Sum Function
namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H2
open Classical
/-! ### Part 1: directed collapses and matchings -/

private def Simp {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private def EC {Z : Type} (C C' : Finset (Finset Z)) : Prop :=
  Simp C ∧ ∃ σ τ, σ ∈ C ∧ τ ∈ C ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 ∧ (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) ∧
    C' = (C.erase σ).erase τ

private abbrev Red {Z : Type} : Finset (Finset Z) → Finset (Finset Z) → Prop := Relation.ReflTransGen EC

private lemma simp_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : Simp C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    Simp ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma EC.simp {Z : Type} {C C' : Finset (Finset Z)} (h : EC C C') : Simp C' := by
  obtain ⟨hC, σ, τ, _, _, h3, _, h5, rfl⟩ := h
  exact simp_collapse hC h3 h5

private lemma EC.sub {Z : Type} {C C' : Finset (Finset Z)} (h : EC C C') : C' ⊆ C := by
  obtain ⟨hC, σ, τ, _, _, h3, _, h5, rfl⟩ := h
  exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

private lemma Red.sub {Z : Type} {C C' : Finset (Finset Z)} (h : Red C C') : C' ⊆ C := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ h ih => exact h.sub.trans ih


private lemma batch_collapse {Z : Type}
    :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → Simp C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      Red C (C \ (S ∪ S.image (insert x))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    have h0 : C \ (∅ ∪ (∅ : Finset (Finset Z)).image (insert x)) = C := by simp
    rw [h0]
  | succ k ih =>
    intro C S x hk hC hSC hpair hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card hSne
    let σ := insert x τ
    have hxτ : x ∉ τ := (hpair τ hτS).1
    have hσC : σ ∈ C := (hpair τ hτS).2.1
    have hτC : τ ∈ C := hSC hτS
    have hτσ : τ ⊂ σ := Finset.ssubset_insert hxτ
    have hcard : σ.card = τ.card + 1 := Finset.card_insert_of_notMem hxτ
    have hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ := by
      intro ρ hρC hτρ
      rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
      · exfalso
        have hle := hτmax ρ hρS
        have hlt := Finset.card_lt_card hτρ
        omega
      · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
        have hτsub : τ ⊆ τ' := by
          intro a ha
          rcases Finset.mem_insert.mp (hτρ.1 ha) with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : Red C ((C.erase σ).erase τ) := Relation.ReflTransGen.single ⟨hC, σ, τ, hσC, hτC, hτσ, hcard, hfree, rfl⟩
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : Simp C' := simp_collapse hC hτσ hfree
    have hS'card : S'.card = k := by
      rw [Finset.card_erase_of_mem hτS, hk]; simp
    have hS'C' : S' ⊆ C' := by
      intro s hs
      have hs' := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨hs'.1, Finset.mem_erase.mpr ⟨?_, hSC hs'.2⟩⟩
      intro hsσ
      subst hsσ
      exact (hpair τ hτS).2.2 hs'.2
    have hpair' : ∀ t ∈ S', x ∉ t ∧ insert x t ∈ C' ∧ insert x t ∉ S' := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have hp := hpair t ht'.2
      refine ⟨hp.1, ?_, fun h => hp.2.2 (Finset.mem_of_mem_erase h)⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp.2.1⟩⟩
      · intro h; exact hxτ (h ▸ Finset.mem_insert_self x t)
      · intro h
        dsimp only [σ] at h
        apply ht'.1
        ext a
        constructor
        · intro ha
          rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem ha) with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          rcases Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_of_mem ha) with rfl | hat
          · exact absurd ha hxτ
          · exact hat
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · left; exact Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩
      · right
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hρT
        refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨?_, huS⟩, rfl⟩
        intro huτ
        subst huτ
        exact hρ''.1 rfl
    have hrec := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨u, huS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases huτ : u = τ
          · subst huτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨u, ⟨huτ, huS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        have hsτ : s ≠ τ := fun h => hnot (Or.inl (h ▸ hτS))
        have hsσ : s ≠ σ := fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩)
        refine ⟨⟨hsτ, hsσ, hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨u, ⟨_, huS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨u, huS, rfl⟩)
    rw [hset] at hrec
    exact hstep.trans hrec

/-- Removing an upward closed family `R` with a toggling vertex `x (κ s)`. -/
private lemma matching {A ι : Type} [PartialOrder ι]
    (κ : Finset A → ι) (x : ι → A) :
    ∀ (n : ℕ) (Z R : Finset (Finset A)), R.card ≤ n → Simp Z → R ⊆ Z →
      (∀ s ∈ R, ∀ s' ∈ Z, s ⊂ s' → s' ∈ R ∧ κ s' ≤ κ s) →
      (∀ s ∈ R, insert (x (κ s)) s ∈ R ∧ κ (insert (x (κ s)) s) = κ s) →
      (∀ s ∈ R, s.erase (x (κ s)) ∈ R ∧ κ (s.erase (x (κ s))) = κ s) →
      Red Z (Z \ R) := by
  intro n
  induction n with
  | zero =>
    intro Z R hR _ _ _ _ _
    have : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; rw [Finset.sdiff_empty]
  | succ n ih =>
    intro Z R hR hZ hRZ hup hins hers
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · rw [Finset.sdiff_empty]
    obtain ⟨k, hk⟩ := (R.image κ).exists_minimal (hRne.image κ)
    obtain ⟨s0, hs0R, hs0k⟩ := Finset.mem_image.mp hk.1
    have hmin : ∀ s ∈ R, κ s ≤ k → κ s = k := fun s hs h =>
      le_antisymm h (hk.2 (Finset.mem_image_of_mem κ hs) h)
    let S := R.filter fun s => κ s = k ∧ x k ∉ s
    let Rk := R.filter fun s => κ s = k
    have hSmem : ∀ s, s ∈ S ↔ s ∈ R ∧ κ s = k ∧ x k ∉ s := fun s => Finset.mem_filter
    have hRkmem : ∀ s, s ∈ Rk ↔ s ∈ R ∧ κ s = k := fun s => Finset.mem_filter
    have hset : S ∪ S.image (insert (x k)) = Rk := by
      ext s
      rw [Finset.mem_union, Finset.mem_image, hRkmem]
      constructor
      · rintro (h | ⟨t, ht, rfl⟩)
        · exact ⟨((hSmem s).mp h).1, ((hSmem s).mp h).2.1⟩
        · obtain ⟨h1, h2, _⟩ := (hSmem t).mp ht
          have := hins t h1; rw [h2] at this; exact this
      · rintro ⟨h1, h2⟩
        by_cases hx : x k ∈ s
        · right
          have := hers s h1; rw [h2] at this
          exact ⟨s.erase (x k), (hSmem _).mpr ⟨this.1, this.2, Finset.notMem_erase _ _⟩, Finset.insert_erase hx⟩
        · exact Or.inl ((hSmem s).mpr ⟨h1, h2, hx⟩)
    have hupk : ∀ s ∈ Rk, ∀ s' ∈ Z, s ⊂ s' → s' ∈ Rk := by
      intro s hs s' hs' hss
      obtain ⟨h1, h2⟩ := (hRkmem s).mp hs
      obtain ⟨h3, h4⟩ := hup s h1 s' hs' hss
      exact (hRkmem s').mpr ⟨h3, hmin s' h3 (h2 ▸ h4)⟩
    have hb := batch_collapse S.card Z S (x k) rfl hZ (fun s hs => hRZ ((hSmem s).mp hs).1)
      (by
        intro τ hτ
        obtain ⟨h1, h2, h3⟩ := (hSmem τ).mp hτ
        have h4 := hins τ h1; rw [h2] at h4
        exact ⟨h3, hRZ h4.1, fun h => ((hSmem _).mp h).2.2 (Finset.mem_insert_self _ _)⟩)
      (by
        intro τ hτ ρ hρ hτρ
        have hτk : τ ∈ Rk := by rw [← hset]; exact Finset.mem_union_left _ hτ
        have := hupk τ hτk ρ hρ hτρ
        rw [← hset] at this; exact Finset.mem_union.mp this)
    rw [hset] at hb
    have hRkR : Rk ⊆ R := Finset.filter_subset _ _
    have hs0Rk : s0 ∈ Rk := (hRkmem s0).mpr ⟨hs0R, hs0k⟩
    have hcard : (R \ Rk).card ≤ n := by
      have h1 : (R \ Rk).card < R.card := Finset.card_lt_card
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hs0R)).2 hs0Rk⟩
      omega
    have hrec := ih (Z \ Rk) (R \ Rk) hcard
      (by
        intro s hs
        obtain ⟨hsZ, hsk⟩ := Finset.mem_sdiff.mp hs
        refine ⟨(hZ s hsZ).1, fun t hts ht => Finset.mem_sdiff.mpr ⟨(hZ s hsZ).2 t hts ht, fun htk => hsk ?_⟩⟩
        rcases eq_or_ssubset_of_subset hts with rfl | hss
        · exact htk
        · exact hupk t htk s hsZ hss)
      (Finset.sdiff_subset_sdiff hRZ (Finset.Subset.refl _))
      (by
        intro s hs s' hs' hss
        obtain ⟨h1, h2⟩ := hup s (Finset.mem_sdiff.mp hs).1 s' (Finset.mem_sdiff.mp hs').1 hss
        exact ⟨Finset.mem_sdiff.mpr ⟨h1, (Finset.mem_sdiff.mp hs').2⟩, h2⟩)
      (by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨h3, h4⟩ := hins s h1
        exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hRkmem s).mpr ⟨h1, h4 ▸ ((hRkmem _).mp h).2⟩)⟩, h4⟩)
      (by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨h3, h4⟩ := hers s h1
        exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hRkmem s).mpr ⟨h1, h4 ▸ ((hRkmem _).mp h).2⟩)⟩, h4⟩)
    have hfin : (Z \ Rk) \ (R \ Rk) = Z \ R := by
      ext s; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun h => h3 ⟨h, h2⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (hRkR h)⟩, fun h => h2 h.1⟩
    rw [hfin] at hrec
    exact hb.trans hrec

/-- The two closure properties of the class `P`. -/

private lemma matchRed {A ι : Type} [inst : DecidableEq A] [PartialOrder ι] {Z B : Finset (Finset A)}
    (hZ : Simp Z) (hB : Simp B) (hBZ : B ⊆ Z)
    (κ : Finset A → ι) (x : ι → A) (hmono : ∀ s s', s ⊆ s' → κ s' ≤ κ s)
    (hins : ∀ s ∈ Z, s ∉ B → insert (x (κ s)) s ∈ Z ∧ κ (insert (x (κ s)) s) = κ s)
    (hers : ∀ s ∈ Z, s ∉ B → (s.erase (x (κ s))).Nonempty ∧ s.erase (x (κ s)) ∉ B ∧
      κ (s.erase (x (κ s))) = κ s) : Red Z B := by
  have hinst : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hinst
  have h := matching κ x _ Z (Z \ B) le_rfl hZ Finset.sdiff_subset
    (fun s hs s' hs' hss => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      exact ⟨Finset.mem_sdiff.mpr ⟨hs', fun h => h2 ((hB s' h).2 s hss.subset (hZ s h1).1)⟩, hmono _ _ hss.subset⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨h3, h4⟩ := hins s h1 h2
      exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hB _ h).2 s (Finset.subset_insert _ _) (hZ s h1).1)⟩, h4⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨h3, h4, h5⟩ := hers s h1 h2
      exact ⟨Finset.mem_sdiff.mpr ⟨(hZ s h1).2 _ (Finset.erase_subset _ _) h3, h4⟩, h5⟩)
  rwa [Finset.sdiff_sdiff_eq_self hBZ] at h

private lemma EC_mk {Z : Type} [inst : DecidableEq Z] {C C' : Finset (Finset Z)} (hC : Simp C) (σ τ : Finset Z) (h1 : σ ∈ C) (h2 : τ ∈ C)
    (h3 : τ ⊂ σ) (h4 : σ.card = τ.card + 1) (h5 : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) (h6 : ∀ s, s ∈ C' ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ C) : EC C C' := by
  have hinst : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hinst
  refine ⟨hC, σ, τ, h1, h2, h3, h4, h5, ?_⟩
  ext s
  rw [Finset.mem_erase, Finset.mem_erase, h6]

private lemma EC_mem {Z : Type} {C D : Finset (Finset Z)} {σ τ : Finset Z} (h : D = (C.erase σ).erase τ) :
    ∀ s, s ∈ D ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ C := by
  intro s; rw [h, Finset.mem_erase, Finset.mem_erase]


abbrev BaseO (n : ℕ) := Option (Fin (n + 1))

abbrev BaseV (n r : ℕ) := Option (Fin r × Fin (n + 1))

abbrev simpB (n : ℕ) : Set (BaseO n → ℝ) :=
  {x | x ∈ stdSimplex ℝ (BaseO n) ∧ ∃ a, x a = 0}

private def RealC {N : ℕ} (T : Finset (Finset (Fin N))) : Set (Fin N → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin N) ∧ ∃ σ ∈ T, ∀ u, 0 < x u → u ∈ σ}


private def IsSimp {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C


private noncomputable def stellarBig {N : ℕ} (T : Finset (Finset (Fin N))) (α : Finset (Fin N)) :
    Finset (Finset (Fin (N + 1))) :=
  let T_emb := T.image (Finset.image Fin.castSucc)
  let α_emb := α.image Fin.castSucc
  univ.filter fun ρ => ρ.Nonempty ∧
    ((Fin.last N ∉ ρ ∧ ρ ∈ T_emb) ∨
     (Fin.last N ∈ ρ ∧ (ρ.erase (Fin.last N) ∪ α_emb) ∈ T_emb))

private noncomputable def stellarSubdiv {N : ℕ} (T : Finset (Finset (Fin N))) (α : Finset (Fin N)) :
    Finset (Finset (Fin (N + 1))) :=
  let T_emb := T.image (Finset.image Fin.castSucc)
  let α_emb := α.image Fin.castSucc
  univ.filter fun ρ => ρ.Nonempty ∧
    ((Fin.last N ∉ ρ ∧ ρ ∈ T_emb ∧ ¬ α_emb ⊆ ρ) ∨
     (Fin.last N ∈ ρ ∧ ¬ α_emb ⊆ ρ.erase (Fin.last N) ∧ (ρ.erase (Fin.last N) ∪ α_emb) ∈ T_emb))

private lemma mem_stellarSubdiv {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    {ρ : Finset (Fin (N + 1))} :
    ρ ∈ stellarSubdiv T α ↔ ρ.Nonempty ∧
      ((Fin.last N ∉ ρ ∧ ρ ∈ T.image (Finset.image Fin.castSucc) ∧ ¬ α.image Fin.castSucc ⊆ ρ) ∨
       (Fin.last N ∈ ρ ∧ ¬ α.image Fin.castSucc ⊆ ρ.erase (Fin.last N) ∧
        (ρ.erase (Fin.last N) ∪ α.image Fin.castSucc) ∈ T.image (Finset.image Fin.castSucc))) := by
  simp only [stellarSubdiv, mem_filter, mem_univ, true_and]

private lemma last_notMem_image_castSucc {N : ℕ} (σ : Finset (Fin N)) :
    Fin.last N ∉ σ.image Fin.castSucc := by
  intro h; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
  exact (Fin.castSucc_lt_last u).ne hu

private lemma isSimp_image_castSucc {N : ℕ} {T : Finset (Finset (Fin N))} (hT : IsSimp T) :
    IsSimp (T.image (Finset.image Fin.castSucc)) := by
  intro ρ hρ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hρ
  refine ⟨(hT σ hσ).1.image _, fun τ hτ hτne => ?_⟩
  let σ' := σ.filter fun u => Fin.castSucc u ∈ τ
  have hσ'img : σ'.image Fin.castSucc = τ := by
    ext w; simp only [Finset.mem_image, σ', Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
    · intro hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hτ hw); exact ⟨u, ⟨hu, hw⟩, rfl⟩
  have hσ'ne : σ'.Nonempty := by
    obtain ⟨w, hw⟩ := hτne; rw [← hσ'img] at hw
    obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hw; exact ⟨u, hu⟩
  exact Finset.mem_image.mpr ⟨σ', (hT σ hσ).2 σ' (Finset.filter_subset _ _) hσ'ne, hσ'img⟩

private lemma isSimp_stellarSubdiv {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hT : IsSimp T) (hαne : α.Nonempty) : IsSimp (stellarSubdiv T α) := by
  have hTe := isSimp_image_castSucc hT
  intro ρ hρ
  simp only [stellarSubdiv, mem_filter, mem_univ, true_and] at hρ
  refine ⟨hρ.1, fun τ hτρ hτne => ?_⟩
  simp only [stellarSubdiv, mem_filter, mem_univ, true_and]
  refine ⟨hτne, ?_⟩
  rcases hρ.2 with ⟨hv, hρT, hna⟩ | ⟨hv, hna, hρT⟩
  · left
    exact ⟨fun h => hv (hτρ h), (hTe ρ hρT).2 τ hτρ hτne, fun h => hna (h.trans hτρ)⟩
  · by_cases hvτ : Fin.last N ∈ τ
    · right
      have her : τ.erase (Fin.last N) ⊆ ρ.erase (Fin.last N) := Finset.erase_subset_erase _ hτρ
      refine ⟨hvτ, fun h => hna (h.trans her),
        (hTe _ hρT).2 _ (Finset.union_subset_union_left her)
          (Finset.Nonempty.mono Finset.subset_union_right (hαne.image _))⟩
    · left
      have hτsub : τ ⊆ ρ.erase (Fin.last N) := fun a ha =>
        Finset.mem_erase.mpr ⟨fun h => hvτ (h ▸ ha), hτρ ha⟩
      exact ⟨hvτ, (hTe _ hρT).2 τ (hτsub.trans Finset.subset_union_left) hτne, fun h => hna (h.trans hτsub)⟩

private noncomputable def stellarFwdFun {N : ℕ} (α : Finset (Fin N)) (x' : Fin (N + 1) → ℝ) (u : Fin N) : ℝ :=
  x' (Fin.castSucc u) + if u ∈ α then x' (Fin.last N) / (#α : ℝ) else 0

private noncomputable def stellarBwdFun {N : ℕ} (α : Finset (Fin N)) (hαne : α.Nonempty)
    (x : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  let lam := α.inf' hαne x
  Fin.snoc (fun u => if u ∈ α then x u - lam else x u) ((#α : ℝ) * lam)

private lemma stellarFwd_mem {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hαne : α.Nonempty) {x' : Fin (N + 1) → ℝ} (hx' : x' ∈ RealC (stellarSubdiv T α)) :
    stellarFwdFun α x' ∈ RealC T := by
  have hcard_pos : (0 : ℝ) < (#α : ℝ) := Nat.cast_pos.mpr hαne.card_pos
  have hcard_ne : (#α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  obtain ⟨hx's, ρ, hρS, hρx⟩ := hx'
  refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
  · unfold stellarFwdFun
    refine add_nonneg (hx's.1 _) ?_
    split_ifs
    · exact div_nonneg (hx's.1 _) (le_of_lt hcard_pos)
    · exact le_rfl
  · simp only [stellarFwdFun, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have hmul : (#α : ℝ) * (x' (Fin.last N) / (#α : ℝ)) = x' (Fin.last N) := by field_simp [hcard_ne]
    rw [hmul, ← Fin.sum_univ_castSucc]
    exact hx's.2
  · simp only [stellarSubdiv, mem_filter, mem_univ, true_and] at hρS
    rcases hρS.2 with ⟨hv, hρT, _⟩ | ⟨_, _, hρT⟩
    · obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hρT
      refine ⟨σ, hσT, fun u hu => ?_⟩
      have hlast0 : x' (Fin.last N) = 0 :=
        le_antisymm (not_lt.mp fun h => hv (hρx _ h)) (hx's.1 _)
      unfold stellarFwdFun at hu
      rw [hlast0, zero_div, ite_self, add_zero] at hu
      obtain ⟨u', hu'σ, heq⟩ := Finset.mem_image.mp (hρx _ hu)
      exact (Fin.castSucc_injective N heq) ▸ hu'σ
    · obtain ⟨σ, hσT, hσeq⟩ := Finset.mem_image.mp hρT
      refine ⟨σ, hσT, fun u hu => ?_⟩
      have hmem : Fin.castSucc u ∈ ρ.erase (Fin.last N) ∪ α.image Fin.castSucc := by
        unfold stellarFwdFun at hu
        by_cases huα : u ∈ α
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ huα)
        · rw [if_neg huα, add_zero] at hu
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last u).ne, hρx _ hu⟩)
      rw [← hσeq] at hmem
      obtain ⟨u', hu'σ, heq⟩ := Finset.mem_image.mp hmem
      exact (Fin.castSucc_injective N heq) ▸ hu'σ

private lemma stellarBwd_mem {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hT : IsSimp T) (hαne : α.Nonempty) {x : Fin N → ℝ} (hx : x ∈ RealC T) :
    stellarBwdFun α hαne x ∈ RealC (stellarSubdiv T α) := by
  obtain ⟨hxs, σ, hσT, hσx⟩ := hx
  let lam := α.inf' hαne x
  have hlam0 : 0 ≤ lam := Finset.le_inf' _ _ fun u _ => hxs.1 u
  have hlam_le : ∀ u ∈ α, lam ≤ x u := fun u hu => Finset.inf'_le _ hu
  refine ⟨⟨fun w => ?_, ?_⟩, ?_⟩
  · refine Fin.lastCases ?_ ?_ w
    · simp only [stellarBwdFun, Fin.snoc_last]
      exact mul_nonneg (Nat.cast_nonneg _) hlam0
    · intro u; simp only [stellarBwdFun, Fin.snoc_castSucc]
      split_ifs with hu
      · linarith [hlam_le u hu]
      · exact hxs.1 u
  · rw [Fin.sum_univ_castSucc]
    simp only [stellarBwdFun, Fin.snoc_castSucc, Fin.snoc_last]
    have hsplit : ∑ u : Fin N, (if u ∈ α then x u - lam else x u) =
        (∑ u : Fin N, x u) - (#α : ℝ) * lam := by
      have h1 : ∀ u : Fin N, (if u ∈ α then x u - lam else x u) = x u - if u ∈ α then lam else 0 := by
        intro u; split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, hxs.2]; ring
  · obtain ⟨u0, hu0α, hu0eq⟩ := Finset.exists_mem_eq_inf' hαne x
    by_cases hlam_pos : 0 < lam
    · have hασ : α ⊆ σ := fun u hu => hσx u (lt_of_lt_of_le hlam_pos (hlam_le u hu))
      let ρ := insert (Fin.last N) ((σ.erase u0).image Fin.castSucc)
      refine ⟨ρ, ?_, fun w hw => ?_⟩
      · simp only [stellarSubdiv, mem_filter, mem_univ, true_and]
        refine ⟨Finset.insert_nonempty _ _, Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩⟩
        · rw [Finset.erase_insert (last_notMem_image_castSucc _)]
          intro hsub
          have hmem := hsub (Finset.mem_image_of_mem Fin.castSucc hu0α)
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
          exact (Finset.ne_of_mem_erase hu) (Fin.castSucc_injective N heq)
        · rw [Finset.erase_insert (last_notMem_image_castSucc _)]
          have hun : (σ.erase u0).image Fin.castSucc ∪ α.image Fin.castSucc = σ.image Fin.castSucc := by
            rw [← Finset.image_union]; congr 1
            ext u; simp only [Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (⟨_, hu⟩ | hu); exact hu; exact hασ hu
            · intro hu; by_cases h : u = u0; exact Or.inr (h ▸ hu0α); exact Or.inl ⟨h, hu⟩
          rw [hun]; exact Finset.mem_image_of_mem _ hσT
      · refine Fin.lastCases (fun _ => Finset.mem_insert_self _ _) (fun u hu => ?_) w hw
        simp only [stellarBwdFun, Fin.snoc_castSucc] at hu
        have hu_ne : u ≠ u0 := by
          intro h; subst h; rw [if_pos hu0α, hu0eq] at hu; linarith
        have hxu : 0 < x u := by
          by_cases huα : u ∈ α
          · rw [if_pos huα] at hu; linarith
          · rw [if_neg huα] at hu; exact hu
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu_ne, hσx u hxu⟩))
    · have hlam_z : lam = 0 := le_antisymm (not_lt.mp hlam_pos) hlam0
      have hxu0 : x u0 = 0 := hu0eq.symm.trans hlam_z
      let σ' := σ.filter fun u => 0 < x u
      have hσ'ne : σ'.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : ∀ u : Fin N, x u = 0 := fun u => by
          by_contra hne
          have hpos : 0 < x u := lt_of_le_of_ne (hxs.1 u) (Ne.symm hne)
          have hmem : u ∈ σ' := Finset.mem_filter.mpr ⟨hσx u hpos, hpos⟩
          rw [hempty] at hmem; simp at hmem
        have : ∑ u : Fin N, x u = 0 := Finset.sum_eq_zero fun u _ => hzero u
        linarith [hxs.2]
      have hσ'T : σ' ∈ T := (hT σ hσT).2 σ' (Finset.filter_subset _ _) hσ'ne
      refine ⟨σ'.image Fin.castSucc, ?_, fun w hw => ?_⟩
      · simp only [stellarSubdiv, mem_filter, mem_univ, true_and]
        refine ⟨hσ'ne.image _, Or.inl ⟨last_notMem_image_castSucc _, Finset.mem_image_of_mem _ hσ'T, ?_⟩⟩
        intro hsub
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem Fin.castSucc hu0α))
        have hu' := Finset.mem_filter.mp hu
        have : u = u0 := Fin.castSucc_injective N heq
        subst this; linarith
      · refine Fin.lastCases (fun hl => ?_) (fun u hu => ?_) w hw
        · simp only [stellarBwdFun, Fin.snoc_last] at hl; linarith [show (#α : ℝ) * lam = 0 by rw [hlam_z, mul_zero]]
        · simp only [stellarBwdFun, Fin.snoc_castSucc] at hu
          have hxu : 0 < x u := by
            by_cases huα : u ∈ α
            · rw [if_pos huα] at hu; linarith
            · rw [if_neg huα] at hu; exact hu
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hσx u hxu, hxu⟩)

private lemma stellarFwd_bwd {N : ℕ} (α : Finset (Fin N)) (hαne : α.Nonempty) (x : Fin N → ℝ) :
    stellarFwdFun α (stellarBwdFun α hαne x) = x := by
  have hcard_ne : (#α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hαne.card_pos)
  funext u
  simp only [stellarFwdFun, stellarBwdFun, Fin.snoc_castSucc, Fin.snoc_last]
  split_ifs
  · field_simp [hcard_ne]; ring
  · ring

private lemma stellarBwd_fwd {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hαne : α.Nonempty) {x' : Fin (N + 1) → ℝ} (hx' : x' ∈ RealC (stellarSubdiv T α)) :
    stellarBwdFun α hαne (stellarFwdFun α x') = x' := by
  have hcard_ne : (#α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hαne.card_pos)
  obtain ⟨hx's, ρ, hρS, hρx⟩ := hx'
  have hna : ¬ α.image Fin.castSucc ⊆ ρ := by
    simp only [stellarSubdiv, mem_filter, mem_univ, true_and] at hρS
    rcases hρS.2 with ⟨_, _, h⟩ | ⟨_, h, _⟩
    · exact h
    · intro hsub; apply h; intro a ha
      exact Finset.mem_erase.mpr ⟨fun heq => last_notMem_image_castSucc α (heq ▸ ha), hsub ha⟩
  obtain ⟨w0, hw0α, hw0ρ⟩ := Finset.not_subset.mp hna
  obtain ⟨u0, hu0α, rfl⟩ := Finset.mem_image.mp hw0α
  have hx'u0 : x' (Fin.castSucc u0) = 0 :=
    le_antisymm (not_lt.mp fun h => hw0ρ (hρx _ h)) (hx's.1 _)
  have hlam : α.inf' hαne (stellarFwdFun α x') = x' (Fin.last N) / (#α : ℝ) := by
    apply le_antisymm
    · refine (Finset.inf'_le (f := stellarFwdFun α x') hu0α).trans_eq ?_
      simp [stellarFwdFun, hu0α, hx'u0]
    · refine Finset.le_inf' _ _ fun u hu => ?_
      simp only [stellarFwdFun, if_pos hu]
      linarith [hx's.1 (Fin.castSucc u)]
  funext w
  refine Fin.lastCases ?_ (fun u => ?_) w
  · simp only [stellarBwdFun, Fin.snoc_last, hlam]; field_simp [hcard_ne]
  · simp only [stellarBwdFun, Fin.snoc_castSucc, hlam, stellarFwdFun]
    split_ifs <;> ring

private lemma stellarFwd_bij {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)}
    (hT : IsSimp T) (hαne : α.Nonempty) :
    Bijective (fun x' : ↥(RealC (stellarSubdiv T α)) =>
      (⟨stellarFwdFun α x'.1, stellarFwd_mem hαne x'.2⟩ : ↥(RealC T))) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => ⟨stellarBwdFun α hαne x.1, stellarBwd_mem hT hαne x.2⟩,
     fun x' => Subtype.ext (stellarBwd_fwd hαne x'.2),
     fun x => Subtype.ext (stellarFwd_bwd α hαne x.1)⟩

private noncomputable def baryPsi {n N : ℕ} (ψ : Fin N → BaseO n → ℝ) (α : Finset (Fin N)) (a : BaseO n) : ℝ :=
  (1 / (#α : ℝ)) * ∑ u ∈ α, ψ u a

private lemma stellar_hPsi_eq {n N : ℕ} (α : Finset (Fin N)) (ψ : Fin N → BaseO n → ℝ)
    (x' : Fin (N + 1) → ℝ) (a : BaseO n) :
    ∑ w : Fin (N + 1), x' w * (Fin.snoc ψ (baryPsi ψ α) : Fin (N + 1) → BaseO n → ℝ) w a =
    ∑ u : Fin N, stellarFwdFun α x' u * ψ u a := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, baryPsi, stellarFwdFun, add_mul, Finset.sum_add_distrib]
  congr 1
  have h1 : ∑ u : Fin N, (if u ∈ α then x' (Fin.last N) / (#α : ℝ) else 0) * ψ u a =
      ∑ u ∈ α, (x' (Fin.last N) / (#α : ℝ)) * ψ u a := by
    rw [← Finset.sum_subset (subset_univ α)]
    · exact Finset.sum_congr rfl fun u hu => by rw [if_pos hu]
    · intro u _ hu; rw [if_neg hu, zero_mul]
  rw [h1, ← Finset.mul_sum]; ring


def dn {N : ℕ} (s : Finset (Fin (N + 1))) : Finset (Fin N) := univ.filter fun u => Fin.castSucc u ∈ s

theorem mem_dn {N : ℕ} {s : Finset (Fin (N + 1))} {u : Fin N} : u ∈ dn s ↔ Fin.castSucc u ∈ s := by simp [dn]

theorem dn_img {N : ℕ} {s : Finset (Fin (N + 1))} (h : Fin.last N ∉ s) : (dn s).image Fin.castSucc = s := by
  ext w
  refine Fin.lastCases ?_ (fun u => ?_) w
  · simp [h, Fin.ext_iff]; intro x _; exact (Nat.ne_of_lt x.2)
  · simp [mem_dn]

theorem img_dn {N : ℕ} (s : Finset (Fin N)) : dn (s.image Fin.castSucc) = s := by
  ext w; simp [mem_dn]

theorem mem_img_iff {N : ℕ} {T : Finset (Finset (Fin N))} {s : Finset (Fin (N + 1))} (h : Fin.last N ∉ s) :
    s ∈ T.image (Finset.image Fin.castSucc) ↔ dn s ∈ T := by
  constructor
  · intro hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs; rwa [img_dn]
  · intro hs; exact Finset.mem_image.mpr ⟨dn s, hs, dn_img h⟩

theorem mem_sd {N : ℕ} {T : Finset (Finset (Fin N))} {α : Finset (Fin N)} {s : Finset (Fin (N + 1))} :
    s ∈ stellarSubdiv T α ↔ s.Nonempty ∧ ¬ α ⊆ dn s ∧ ((Fin.last N ∉ s ∧ dn s ∈ T) ∨ (Fin.last N ∈ s ∧ dn s ∪ α ∈ T)) := by
  have h1 : α.image Fin.castSucc ⊆ s ↔ α ⊆ dn s := by
    simp only [Finset.image_subset_iff]; exact forall₂_congr fun u _ => mem_dn.symm
  have h2 : α.image Fin.castSucc ⊆ s.erase (Fin.last N) ↔ α ⊆ dn s := by
    rw [← h1]
    exact ⟨fun h => h.trans (Finset.erase_subset _ _), fun h a ha => Finset.mem_erase.mpr ⟨fun e => last_notMem_image_castSucc _ (e ▸ ha), h ha⟩⟩
  have h3 : Fin.last N ∉ s.erase (Fin.last N) ∪ α.image Fin.castSucc := by
    rw [Finset.mem_union]; rintro (h | h)
    · exact Finset.notMem_erase _ _ h
    · exact last_notMem_image_castSucc _ h
  have h4 : dn (s.erase (Fin.last N) ∪ α.image Fin.castSucc) = dn s ∪ α := by
    ext u; simp [mem_dn, (Fin.castSucc_lt_last u).ne]
  rw [mem_stellarSubdiv, h1, h2, mem_img_iff h3, h4]
  by_cases h : Fin.last N ∈ s
  · simp only [h, not_true, false_and, true_and, false_or]
  · simp only [h, not_false_iff, true_and, false_and, or_false, mem_img_iff h]; tauto

theorem dn_ic {N : ℕ} (s : Finset (Fin (N + 1))) (v : Fin N) : dn (insert (Fin.castSucc v) s) = insert v (dn s) := by
  ext u; simp [mem_dn]
theorem dn_il {N : ℕ} (s : Finset (Fin (N + 1))) : dn (insert (Fin.last N) s) = dn s := by
  ext u; simp [mem_dn, (Fin.castSucc_lt_last u).ne]
theorem dn_ec {N : ℕ} (s : Finset (Fin (N + 1))) (v : Fin N) : dn (s.erase (Fin.castSucc v)) = (dn s).erase v := by
  ext u; simp [mem_dn]
theorem dn_el {N : ℕ} (s : Finset (Fin (N + 1))) : dn (s.erase (Fin.last N)) = dn s := by
  ext u; simp [mem_dn, (Fin.castSucc_lt_last u).ne]
theorem ne_dn {N : ℕ} {s : Finset (Fin (N + 1))} (h : (dn s).Nonempty) : s.Nonempty := by
  obtain ⟨u, hu⟩ := h; exact ⟨_, mem_dn.mp hu⟩
theorem l_ic {N : ℕ} (s : Finset (Fin (N + 1))) (v : Fin N) : Fin.last N ∈ insert (Fin.castSucc v) s ↔ Fin.last N ∈ s := by
  simp [(Fin.castSucc_lt_last v).ne']
theorem l_ec {N : ℕ} (s : Finset (Fin (N + 1))) (v : Fin N) : Fin.last N ∈ s.erase (Fin.castSucc v) ↔ Fin.last N ∈ s := by
  simp [(Fin.castSucc_lt_last v).ne']

theorem red_sd1 {N : ℕ} {C C' : Finset (Finset (Fin N))} {α : Finset (Fin N)} (hα : α.Nonempty) (h : EC C C') :
    Red (stellarSubdiv C α) (stellarSubdiv C' α) := by
  obtain ⟨hC, σ, τ, hσ, hτ, hts, hcard, hfree, hD⟩ := h
  have hm := EC_mem hD
  have hC' : Simp C' := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := (hm s).mp hs
    refine ⟨(hC s h3).1, fun t ht hn => (hm t).mpr ⟨?_, ?_, (hC s h3).2 t ht hn⟩⟩
    · rintro rfl
      exact h2 (hfree s h3 (Finset.ssubset_iff_subset_ne.mpr ⟨ht, fun e => h1 e.symm⟩))
    · rintro rfl
      exact h2 (hfree s h3 (hts.trans_subset ht))
  obtain ⟨v, hv⟩ : ∃ v, σ \ τ = {v} := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hts.subset]; omega)
  have hvσ : v ∈ σ ∧ v ∉ τ := by have : v ∈ σ \ τ := by rw [hv]; simp
                                 simpa using this
  have hστ : σ = insert v τ := by
    ext u
    have : u ∈ σ \ τ ↔ u = v := by rw [hv]; simp
    have h2 : u ∈ τ → u ∈ σ := fun h => hts.subset h
    by_cases hu : u ∈ τ
    · simp [hu, h2 hu]
    · simp only [Finset.mem_sdiff, hu, not_false_iff, and_true] at this; simp [hu, this]
  have hτn := (hC τ hτ).1
  have hsub : stellarSubdiv C' α ⊆ stellarSubdiv C α := by
    intro s hs
    rw [mem_sd] at hs ⊢
    exact ⟨hs.1, hs.2.1, hs.2.2.imp (fun h => ⟨h.1, ((hm _).mp h.2).2.2⟩) (fun h => ⟨h.1, ((hm _).mp h.2).2.2⟩)⟩
  have hZ : Simp (stellarSubdiv C α) := isSimp_stellarSubdiv hC hα
  have hB : Simp (stellarSubdiv C' α) := isSimp_stellarSubdiv hC' hα
  have hdiff : ∀ s, s ∈ stellarSubdiv C α → s ∉ stellarSubdiv C' α → ¬ α ⊆ dn s ∧
      ((Fin.last N ∉ s ∧ (dn s = τ ∨ dn s = σ)) ∨ (Fin.last N ∈ s ∧ (dn s ∪ α = τ ∨ dn s ∪ α = σ))) := by
    intro s h1 h2
    rw [mem_sd] at h1 h2
    refine ⟨h1.2.1, ?_⟩
    rcases h1.2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; refine ⟨h3, ?_⟩
      by_contra hn; push Not at hn
      exact h2 ⟨h1.1, h1.2.1, Or.inl ⟨h3, (hm _).mpr ⟨hn.1, hn.2, h4⟩⟩⟩
    · right; refine ⟨h3, ?_⟩
      by_contra hn; push Not at hn
      exact h2 ⟨h1.1, h1.2.1, Or.inr ⟨h3, (hm _).mpr ⟨hn.1, hn.2, h4⟩⟩⟩
  have inZ1 : ∀ s, Fin.last N ∉ s → ¬ α ⊆ dn s → (dn s = τ ∨ dn s = σ) → s ∈ stellarSubdiv C α ∧ s ∉ stellarSubdiv C' α := by
    intro s h1 h2 h3
    have h4 : dn s ∈ C := by rcases h3 with h | h <;> rw [h] <;> assumption
    refine ⟨mem_sd.mpr ⟨ne_dn (hC _ h4).1, h2, Or.inl ⟨h1, h4⟩⟩, fun h => ?_⟩
    rcases (mem_sd.mp h).2.2 with h5 | h5
    · have := (hm _).mp h5.2; tauto
    · exact h1 h5.1
  have inZ2 : ∀ s, Fin.last N ∈ s → ¬ α ⊆ dn s → (dn s ∪ α = τ ∨ dn s ∪ α = σ) → s ∈ stellarSubdiv C α ∧ s ∉ stellarSubdiv C' α := by
    intro s h1 h2 h3
    have h4 : dn s ∪ α ∈ C := by rcases h3 with h | h <;> rw [h] <;> assumption
    refine ⟨mem_sd.mpr ⟨⟨_, h1⟩, h2, Or.inr ⟨h1, h4⟩⟩, fun h => ?_⟩
    rcases (mem_sd.mp h).2.2 with h5 | h5
    · exact h5.1 h1
    · have := (hm _).mp h5.2; tauto
  by_cases hασ : α ⊆ σ
  · by_cases hvα : v ∈ α
    · let κ : Finset (Fin (N + 1)) → ℕ := fun s => if α.erase v ⊆ dn s then 0 else 1
      let x : ℕ → Fin (N + 1) := fun n => if n = 0 then Fin.last N else Fin.castSucc v
      refine matchRed hZ hB hsub κ x ?_ ?_ ?_
      · intro s s' hs
        have : dn s ⊆ dn s' := fun u hu => mem_dn.mpr (hs (mem_dn.mp hu))
        by_cases h : α.erase v ⊆ dn s
        · simp [κ, h, h.trans this]
        · simp only [κ, h, if_false]; split_ifs <;> omega
      · intro s h1 h2
        obtain ⟨h3, h4⟩ := hdiff s h1 h2
        by_cases h : α.erase v ⊆ dn s
        · have e : κ s = 0 := if_pos h
          have hv1 : v ∉ dn s := fun hh => h3 fun u hu => by
            by_cases e : u = v
            · rwa [e]
            · exact h (Finset.mem_erase.mpr ⟨e, hu⟩)
          have hd : dn s = τ := by grind
          rw [e]
          refine ⟨(inZ2 (insert (Fin.last N) s) (Finset.mem_insert_self _ _) (by rwa [dn_il]) (Or.inr ?_)).1, ?_⟩
          · rw [dn_il]; grind
          · change (if α.erase v ⊆ dn (insert (Fin.last N) s) then 0 else 1) = 0; rw [dn_il, if_pos h]
        · have e : κ s = 1 := if_neg h
          have hl : Fin.last N ∈ s := by by_contra hl; grind
          rw [e]
          refine ⟨(inZ2 (insert (Fin.castSucc v) s) ((l_ic _ _).mpr hl) (by rw [dn_ic]; grind) (Or.inr ?_)).1, ?_⟩
          · rw [dn_ic]; grind
          · change (if α.erase v ⊆ dn (insert (Fin.castSucc v) s) then 0 else 1) = 1; rw [dn_ic, if_neg]; grind
      · intro s h1 h2
        obtain ⟨h3, h4⟩ := hdiff s h1 h2
        by_cases h : α.erase v ⊆ dn s
        · have e : κ s = 0 := if_pos h
          have hv1 : v ∉ dn s := fun hh => h3 fun u hu => by
            by_cases e : u = v
            · rwa [e]
            · exact h (Finset.mem_erase.mpr ⟨e, hu⟩)
          have hd : dn s = τ := by grind
          rw [e]
          refine ⟨ne_dn (by change (dn (s.erase (Fin.last N))).Nonempty; rw [dn_el, hd]; exact hτn),
            (inZ1 (s.erase (Fin.last N)) (Finset.notMem_erase _ _) (by rwa [dn_el]) (Or.inl (by rw [dn_el, hd]))).2, ?_⟩
          change (if α.erase v ⊆ dn (s.erase (Fin.last N)) then 0 else 1) = 0; rw [dn_el, if_pos h]
        · have e : κ s = 1 := if_neg h
          have hl : Fin.last N ∈ s := by by_contra hl; grind
          rw [e]
          refine ⟨⟨_, (l_ec s v).mpr hl⟩, (inZ2 (s.erase (Fin.castSucc v)) ((l_ec _ _).mpr hl) (by rw [dn_ec]; grind) (Or.inr ?_)).2, ?_⟩
          · rw [dn_ec]; grind
          · change (if α.erase v ⊆ dn (s.erase (Fin.castSucc v)) then 0 else 1) = 1; rw [dn_ec, if_neg]; grind
    · refine matchRed (ι := Unit) hZ hB hsub (fun _ => ()) (fun _ => Fin.castSucc v) (fun _ _ _ => le_rfl) ?_ ?_
      · intro s h1 h2
        obtain ⟨h3, h4⟩ := hdiff s h1 h2
        have hl : Fin.last N ∈ s := by by_contra hl; grind
        exact ⟨(inZ2 _ ((l_ic _ _).mpr hl) (by rw [dn_ic]; grind) (Or.inr (by rw [dn_ic]; grind))).1, rfl⟩
      · intro s h1 h2
        obtain ⟨h3, h4⟩ := hdiff s h1 h2
        have hl : Fin.last N ∈ s := by by_contra hl; grind
        exact ⟨⟨_, (l_ec s v).mpr hl⟩, (inZ2 _ ((l_ec _ _).mpr hl) (by rw [dn_ec]; grind) (Or.inl (by rw [dn_ec]; grind))).2, rfl⟩
  · refine matchRed (ι := Unit) hZ hB hsub (fun _ => ()) (fun _ => Fin.castSucc v) (fun _ _ _ => le_rfl) ?_ ?_
    · intro s h1 h2
      obtain ⟨h3, h4⟩ := hdiff s h1 h2
      have hl : Fin.last N ∉ s := by intro hl; grind
      exact ⟨(inZ1 _ (fun h => hl ((l_ic _ _).mp h)) (by rw [dn_ic]; grind) (Or.inr (by rw [dn_ic]; grind))).1, rfl⟩
    · intro s h1 h2
      obtain ⟨h3, h4⟩ := hdiff s h1 h2
      have hl : Fin.last N ∉ s := by intro hl; grind
      have h5 : (dn s).erase v = τ := by grind
      exact ⟨ne_dn (by rw [dn_ec, h5]; exact hτn), (inZ1 _ (fun h => hl ((l_ec _ _).mp h)) (by rw [dn_ec]; grind) (Or.inl (by rw [dn_ec]; exact h5))).2, rfl⟩

theorem red_sd {N : ℕ} {C C' : Finset (Finset (Fin N))} {α : Finset (Fin N)} (hα : α.Nonempty) (h : Red C C') :
    Red (stellarSubdiv C α) (stellarSubdiv C' α) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.trans (red_sd1 hα h2)

def OO (k N : ℕ) : Finset (Fin N) := univ.filter fun u => u.val < k + 2

def Core (k N : ℕ) (T : Finset (Finset (Fin N))) (ψ : Fin N → Option (Fin (k + 1 + 1)) → ℝ) : Prop :=
  IsSimp T ∧ k + 3 ≤ N ∧ (∀ σ ∈ T, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧
  (∃ h : ↥(RealC T) → ↥(simpB (k + 1)), Bijective h ∧ ∀ x a, (h x).1 a = ∑ u, x.1 u * ψ u a) ∧
  OO k N ∈ T ∧ (∀ θ ∈ T, OO k N ⊆ θ → θ = OO k N) ∧ ∃ v, Red (T.erase (OO k N)) {{v}}

theorem OO_last {k N : ℕ} (h : k + 3 ≤ N) : Fin.last N ∉ OO k (N + 1) := by simp [OO]; omega
theorem OO_dn {k N : ℕ} : dn (OO k (N + 1)) = OO k N := by ext u; simp [mem_dn, OO]

theorem core_step {k N : ℕ} {T : Finset (Finset (Fin N))} {ψ : Fin N → Option (Fin (k + 1 + 1)) → ℝ} (h : Core k N T ψ)
    {α : Finset (Fin N)} (hα : α ∈ T) (h2 : 2 ≤ α.card) {v₀ : Fin N} (hv : v₀ ∈ α) (hv0 : k + 2 ≤ v₀.val) :
    Core k (N + 1) (stellarSubdiv T α) (Fin.snoc ψ (baryPsi ψ α)) := by
  obtain ⟨hT, hN, h0, ⟨g, hg, hgl⟩, hO, hOm, v, hr⟩ := h
  have hαn : α.Nonempty := ⟨v₀, hv⟩
  have hvO : v₀ ∉ OO k N := by simp [OO]; omega
  have hαO : ¬ α ⊆ OO k N := fun h => hvO (h hv)
  refine ⟨isSimp_stellarSubdiv hT hαn, by omega, ?_, ⟨fun x => g ⟨stellarFwdFun α x.1, stellarFwd_mem hαn x.2⟩, hg.comp (stellarFwd_bij hT hαn), fun x a => ?_⟩, ?_, ?_, Fin.castSucc v, ?_⟩
  · intro s hs
    have key : ∀ t ∈ T, dn s ⊆ t → (Fin.last N ∈ s → α ⊆ t) → ∃ a, ∀ u ∈ s, (Fin.snoc ψ (baryPsi ψ α) : Fin (N + 1) → Option (Fin (k + 1 + 1)) → ℝ) u a = 0 := by
      intro t ht h3 h4
      obtain ⟨a, ha⟩ := h0 t ht
      refine ⟨a, fun u => Fin.lastCases (fun hu => ?_) (fun u hu => ?_) u⟩
      · rw [Fin.snoc_last]; unfold baryPsi; rw [Finset.sum_eq_zero fun u hu' => ha u (h4 hu hu')]; simp
      · rw [Fin.snoc_castSucc]; exact ha u (h3 (mem_dn.mpr hu))
    rcases (mem_sd.mp hs).2.2 with h | h
    · exact key _ h.2 le_rfl fun h' => absurd h' h.1
    · exact key _ h.2 Finset.subset_union_left fun _ => Finset.subset_union_right
  · rw [hgl]; exact (stellar_hPsi_eq α ψ x.1 a).symm
  · exact mem_sd.mpr ⟨ne_dn (by rw [OO_dn]; exact (hT _ hO).1), by rwa [OO_dn], Or.inl ⟨OO_last hN, by rwa [OO_dn]⟩⟩
  · intro θ hθ hs
    have h3 : OO k N ⊆ dn θ := by rw [← OO_dn]; exact fun u hu => mem_dn.mpr (hs (mem_dn.mp hu))
    rcases (mem_sd.mp hθ).2.2 with h | h
    · have h4 := hOm _ h.2 h3
      rw [← dn_img h.1, h4, ← OO_dn, dn_img (OO_last hN)]
    · have h4 := hOm _ h.2 (h3.trans Finset.subset_union_left)
      exact absurd (h4 ▸ Finset.mem_union_right _ hv) hvO
  · have h3 := red_sd hαn hr
    have h4 : (stellarSubdiv T α).erase (OO k (N + 1)) = stellarSubdiv (T.erase (OO k N)) α := by
      ext s
      rw [Finset.mem_erase, mem_sd, mem_sd, Finset.mem_erase, Finset.mem_erase]
      have h5 : dn s ∪ α ≠ OO k N := fun h => hvO (h ▸ Finset.mem_union_right _ hv)
      have h6 : Fin.last N ∉ s → (s ≠ OO k (N + 1) ↔ dn s ≠ OO k N) := fun hl => by
        rw [not_iff_not]
        exact ⟨fun h => by rw [h, OO_dn], fun h => by rw [← dn_img hl, h, ← OO_dn, dn_img (OO_last hN)]⟩
      have h7 : Fin.last N ∈ s → s ≠ OO k (N + 1) := fun hl h => OO_last hN (h ▸ hl)
      tauto
    have h5 : stellarSubdiv {{v}} α = {{Fin.castSucc v}} := by
      ext s
      rw [mem_sd, Finset.mem_singleton, Finset.mem_singleton, Finset.mem_singleton]
      constructor
      · rintro ⟨-, -, h | h⟩
        · rw [← dn_img h.1, h.2]; simp
        · have := Finset.card_le_card (Finset.subset_union_right (s₁ := dn s) (s₂ := α)); rw [h.2] at this; simp at this; omega
      · rintro rfl
        have : dn ({Fin.castSucc v} : Finset (Fin (N + 1))) = {v} := by ext u; simp [mem_dn]
        rw [this]
        exact ⟨by simp, fun h => by have := Finset.card_le_card h; simp at this; omega, Or.inl ⟨by simp [(Fin.castSucc_lt_last v).ne'], rfl⟩⟩
    rw [h5] at h3
    convert h3 using 1

def Ph1 (k i N : ℕ) (T : Finset (Finset (Fin N))) (ψ : Fin N → Option (Fin (k + 1 + 1)) → ℝ) (P : Fin N → Fin (k + 2) → ℝ) : Prop :=
  Core k N T ψ ∧ (∀ u, P u ∈ stdSimplex ℝ (Fin (k + 2))) ∧
  (∀ σ ∈ T, σ ≠ OO k N → ∃ j : Fin (k + 2), (∀ u ∈ σ, u.val ≠ j.val) ∧ ∀ u ∈ σ, k + 3 ≤ u.val → P u j = 0) ∧
  (∀ σ ∈ T, ∀ u ∈ σ, u.val < i → ∀ w ∈ σ, w.val ≠ k + 2) ∧
  ∀ u c : Fin N, i ≤ u.val → u.val < k + 2 → c.val = k + 2 → {u, c} ∈ T

def Ph2 (k N : ℕ) (T : Finset (Finset (Fin N))) (ψ : Fin N → Option (Fin (k + 1 + 1)) → ℝ) (P : Fin N → Fin (k + 2) → ℝ) : Prop :=
  Core k N T ψ ∧ (∀ u, P u ∈ stdSimplex ℝ (Fin (k + 2))) ∧
  ∀ σ ∈ T, σ ≠ OO k N → (∃ u ∈ σ, u.val < k + 2) →
    ∃ j : Fin (k + 2), (∀ u ∈ σ, u.val ≠ j.val) ∧ ∀ u ∈ σ, k + 2 ≤ u.val → P u j = 0

theorem single_mem {n : ℕ} (i : Fin n) : (fun j => if i = j then (1 : ℝ) else 0) ∈ stdSimplex ℝ (Fin n) :=
  ⟨fun j => by dsimp only; split_ifs <;> norm_num, by simp⟩

theorem ph1_step {k i N : ℕ} (hi : i < k + 2) {T ψ P} (h : Ph1 k i N T ψ P) :
    ∃ T' ψ' P', Ph1 k (i + 1) (N + 1) T' ψ' P' := by
  obtain ⟨hc, hP, hA, hB, hD⟩ := h
  have hN := hc.2.1
  let u : Fin N := ⟨i, by omega⟩
  let c : Fin N := ⟨k + 2, by omega⟩
  have huc : u ≠ c := by simp [u, c, Fin.ext_iff]; omega
  have hα := hD u c le_rfl hi rfl
  have hcO : c ∉ OO k N := by simp [OO, c]
  refine ⟨stellarSubdiv T {u, c}, _, Fin.snoc P (fun j => if (⟨i, hi⟩ : Fin (k + 2)) = j then (1 : ℝ) else 0),
    core_step hc hα (Finset.card_pair huc).ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) le_rfl, ?_, ?_, ?_, ?_⟩
  · intro w
    refine Fin.lastCases ?_ (fun w => ?_) w
    · rw [Fin.snoc_last]; exact single_mem _
    · rw [Fin.snoc_castSucc]; exact hP w
  · intro s hs hsO
    have hm := (mem_sd.mp hs).2
    have key : ∀ t ∈ T, t ≠ OO k N → dn s ⊆ t → (Fin.last N ∈ s → u ∈ t) → ∃ j : Fin (k + 2), (∀ u ∈ s, u.val ≠ j.val) ∧
        ∀ w ∈ s, k + 3 ≤ w.val → (Fin.snoc P (fun j => if (⟨i, hi⟩ : Fin (k + 2)) = j then (1 : ℝ) else 0) : Fin (N + 1) → Fin (k + 2) → ℝ) w j = 0 := by
      intro t ht htO h1 h2
      obtain ⟨j, h3, h4⟩ := hA t ht htO
      refine ⟨j, fun w => Fin.lastCases (fun _ => ?_) (fun w hw => ?_) w, fun w => Fin.lastCases (fun hw _ => ?_) (fun w hw hk => ?_) w⟩
      · have := j.2; simp; omega
      · exact h3 w (h1 (mem_dn.mpr hw))
      · rw [Fin.snoc_last]
        have := h3 u (h2 hw)
        exact if_neg fun e => this (by rw [← e])
      · rw [Fin.snoc_castSucc]; exact h4 w (h1 (mem_dn.mpr hw)) hk
    rcases hm.2 with h | h
    · exact key _ h.2 (fun e => hsO (by rw [← dn_img h.1, e, ← OO_dn, dn_img (OO_last hN)])) le_rfl fun h' => absurd h' h.1
    · exact key _ h.2 (fun e => hcO (e ▸ Finset.mem_union_right _ (by simp))) Finset.subset_union_left fun _ => Finset.mem_union_right _ (by simp)
  · intro s hs w hw hwi w' hw' hk
    have hm := (mem_sd.mp hs).2
    have h1 : w ≠ Fin.last N := by rintro rfl; simp at hwi; omega
    have h2 : w' ≠ Fin.last N := by rintro rfl; simp at hk; omega
    obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.mpr h1
    obtain ⟨w', rfl⟩ := Fin.exists_castSucc_eq.mpr h2
    have h3 : w' = c := Fin.ext hk
    have h4 : ∃ t ∈ T, dn s ⊆ t := by
      rcases hm.2 with h | h
      · exact ⟨_, h.2, le_rfl⟩
      · exact ⟨_, h.2, Finset.subset_union_left⟩
    obtain ⟨t, ht, h5⟩ := h4
    by_cases h6 : w.val < i
    · exact hB t ht w (h5 (mem_dn.mpr hw)) h6 w' (h5 (mem_dn.mpr hw')) hk
    · have h7 : w = u := Fin.ext (by simp at hwi; simp [u]; omega)
      apply hm.1
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [← h7]; exact mem_dn.mpr hw
      · rw [Finset.mem_singleton.mp hx, ← h3]; exact mem_dn.mpr hw'
  · intro w w' h1 h2 h3
    have h4 : w ≠ Fin.last N := by rintro rfl; simp at h2; omega
    have h5 : w' ≠ Fin.last N := by rintro rfl; simp at h3; omega
    obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.mpr h4
    obtain ⟨w', rfl⟩ := Fin.exists_castSucc_eq.mpr h5
    have h6 : dn ({Fin.castSucc w, Fin.castSucc w'} : Finset (Fin (N + 1))) = {w, w'} := by ext x; simp [mem_dn]
    have hwc := hD w w' (by simp at h1; omega) h2 h3
    rw [mem_sd, h6]
    refine ⟨by simp, fun h => ?_, Or.inl ⟨by simp [(Fin.castSucc_lt_last _).ne'], hwc⟩⟩
    have := h (Finset.mem_insert_self u _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp at h1 h3
    rcases this with e | e <;> [skip; skip] <;> (have := congrArg Fin.val e; simp [u] at this; omega)

theorem ph1_all {k : ℕ} : ∀ i ≤ k + 2, (∃ T ψ P, Ph1 k 0 (k + 3) T ψ P) → ∃ N T ψ P, Ph1 k i N T ψ P := by
  intro i
  induction i with
  | zero => rintro - ⟨T, ψ, P, h⟩; exact ⟨_, T, ψ, P, h⟩
  | succ i ih =>
    intro hi h
    obtain ⟨N, T, ψ, P, h1⟩ := ih (by omega) h
    exact ⟨_, ph1_step (by omega) h1⟩

theorem ph1_ph2 {k N : ℕ} {T ψ P} (h : Ph1 k (k + 2) N T ψ P) : Ph2 k N T ψ P := by
  obtain ⟨hc, hP, hA, hB, -⟩ := h
  refine ⟨hc, hP, fun σ hσ hO ⟨u, hu, huk⟩ => ?_⟩
  obtain ⟨j, h1, h2⟩ := hA σ hσ hO
  exact ⟨j, h1, fun w hw hk => h2 w hw (by have := hB σ hσ u hu huk w hw; omega)⟩

theorem ph1_init (k : ℕ) : ∃ T ψ P, Ph1 k 0 (k + 3) T ψ P := by
  let T : Finset (Finset (Fin (k + 3))) := univ.filter fun s => s.Nonempty ∧ s ≠ univ
  have hTm : ∀ s, s ∈ T ↔ s.Nonempty ∧ s ≠ univ := fun s => by simp [T]
  let e : Fin (k + 1 + 1 + 1) ≃ Option (Fin (k + 1 + 1)) := finSuccEquivLast
  have hmiss : ∀ s ∈ T, ∃ u, u ∉ s := fun s hs => by
    by_contra hn; push Not at hn; exact ((hTm s).mp hs).2 (Finset.eq_univ_iff_forall.mpr hn)
  have hT : IsSimp T := fun s hs => ⟨((hTm s).mp hs).1, fun t ht hn => (hTm t).mpr ⟨hn, fun h => by
    obtain ⟨u, hu⟩ := hmiss s hs; exact hu (ht (h ▸ Finset.mem_univ u))⟩⟩
  have hOl : ∀ u : Fin (k + 3), u ∉ OO k (k + 3) ↔ u = Fin.last (k + 2) := fun u => by
    simp [OO, Fin.ext_iff]; have := u.2; omega
  have hOT : OO k (k + 3) ∈ T := (hTm _).mpr ⟨⟨⟨0, by omega⟩, by simp [OO]⟩, fun h => (hOl (Fin.last _)).mpr rfl (h ▸ Finset.mem_univ _)⟩
  have hOm : ∀ θ ∈ T, OO k (k + 3) ⊆ θ → θ = OO k (k + 3) := by
    intro θ hθ h
    refine Finset.Subset.antisymm (fun u hu => ?_) h
    by_contra hn
    apply ((hTm θ).mp hθ).2
    refine Finset.eq_univ_iff_forall.mpr fun w => ?_
    by_cases hw : w ∈ OO k (k + 3)
    · exact h hw
    · rw [(hOl w).mp hw, ← (hOl u).mp hn]; exact hu
  refine ⟨T, fun u a => if e u = a then 1 else 0, fun u j => if h : u.val < k + 2 then (if (⟨u.val, h⟩ : Fin (k + 2)) = j then 1 else 0) else 1 / ((k : ℝ) + 2),
    ⟨hT, le_rfl, ?_, ⟨fun x => ⟨fun a => x.1 (e.symm a), ⟨fun a => x.2.1.1 _, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩, hOT, hOm, Fin.last _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨w, hw⟩ := hmiss σ hσ
    exact ⟨e w, fun u hu => if_neg fun h => by have h' := e.injective h; subst h'; exact hw hu⟩
  · rw [← x.2.1.2]; exact Equiv.sum_comp e.symm x.1
  · obtain ⟨σ, hσ, h⟩ := x.2.2
    obtain ⟨w, hw⟩ := hmiss σ hσ
    exact ⟨e w, by change x.1 (e.symm (e w)) = 0; rw [Equiv.symm_apply_apply]; exact le_antisymm (not_lt.mp fun hh => hw (h w hh)) (x.2.1.1 w)⟩
  · intro x y hxy
    apply Subtype.ext; funext u
    have := congrFun (congrArg Subtype.val hxy) (e u)
    simpa using this
  · rintro ⟨y, ⟨hy0, hy1⟩, a, ha⟩
    refine ⟨⟨fun u => y (e u), ⟨fun u => hy0 _, by rw [← hy1]; exact Equiv.sum_comp e y⟩, univ.erase (e.symm a), (hTm _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨b, -, hb⟩ : ∃ b ∈ univ, y b ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hy1]; exact one_ne_zero)
      exact ⟨e.symm b, Finset.mem_erase.mpr ⟨fun h => hb (by rw [e.symm.injective h, ha]), Finset.mem_univ _⟩⟩
    · exact fun h => Finset.notMem_erase (e.symm a) univ (by rw [h]; exact Finset.mem_univ _)
    · intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl; simp [ha] at hu
    · apply Subtype.ext; funext b; simp
  · intro x a
    change x.1 (e.symm a) = _
    rw [Finset.sum_eq_single (e.symm a)]
    · simp
    · intro u _ hu
      change x.1 u * (if e u = a then 1 else 0) = 0
      rw [if_neg, mul_zero]; rintro rfl; simp at hu
    · simp
  · have hl : Fin.last (k + 2) ∉ OO k (k + 3) := (hOl _).mpr rfl
    have hEr : ∀ s, s ∈ T.erase (OO k (k + 3)) ↔ s ≠ OO k (k + 3) ∧ s.Nonempty ∧ s ≠ univ := fun s => by rw [Finset.mem_erase, hTm]
    have hins : insert (Fin.last (k + 2)) (OO k (k + 3)) = univ := Finset.eq_univ_iff_forall.mpr fun w => by
      by_cases hw : w ∈ OO k (k + 3)
      · exact Finset.mem_insert_of_mem hw
      · rw [(hOl w).mp hw]; exact Finset.mem_insert_self _ _
    refine matchRed (ι := Unit) ?_ ?_ ?_ (fun _ => ()) (fun _ => Fin.last (k + 2)) (fun _ _ _ => le_rfl) ?_ ?_
    · intro s hs
      have h1 := Finset.mem_erase.mp hs
      exact ⟨(hT s h1.2).1, fun t ht hn => Finset.mem_erase.mpr ⟨fun h => h1.1 (hOm s h1.2 (h ▸ ht)), (hT s h1.2).2 t ht hn⟩⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs; subst hs
      exact ⟨Finset.singleton_nonempty _, fun t ht hn => Finset.mem_singleton.mpr (Finset.Nonempty.subset_singleton_iff hn |>.mp ht)⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs; subst hs
      refine (hEr _).mpr ⟨fun h => hl (h ▸ Finset.mem_singleton_self _), Finset.singleton_nonempty _, fun h => ?_⟩
      have := congrArg Finset.card h; simp at this
    · intro s hs _
      obtain ⟨h1, h2, h3⟩ := (hEr s).mp hs
      refine ⟨(hEr _).mpr ⟨fun h => hl (h ▸ Finset.mem_insert_self _ _), Finset.insert_nonempty _ _, fun h => ?_⟩, rfl⟩
      by_cases h4 : Fin.last (k + 2) ∈ s
      · rw [Finset.insert_eq_of_mem h4] at h; exact h3 h
      · apply h1
        rw [← Finset.erase_insert h4, h, ← hins, Finset.erase_insert hl]
    · intro s hs hsB
      obtain ⟨h1, h2, h3⟩ := (hEr s).mp hs
      refine ⟨?_, fun h => ?_, rfl⟩
      · by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hn
        rcases hn with h | h
        · exact h2.ne_empty h
        · exact hsB (by rw [h]; exact Finset.mem_singleton_self _)
      · exact Finset.notMem_erase (Fin.last (k + 2)) s (by rw [Finset.mem_singleton.mp h]; exact Finset.mem_singleton_self _)
  · intro u
    by_cases h : u.val < k + 2
    · simp only [h, dif_pos]; exact single_mem _
    · simp only [h, dif_neg, not_false_iff]
      refine ⟨fun _ => by positivity, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  · intro σ hσ hO
    have : ¬ OO k (k + 3) ⊆ σ := fun h => hO (hOm σ hσ h)
    obtain ⟨w, hw, hw2⟩ := Finset.not_subset.mp this
    refine ⟨⟨w.val, by simpa [OO] using hw⟩, fun u hu h => hw2 (Fin.ext h ▸ hu), fun u _ h => ?_⟩
    have := u.2; omega
  · intro σ _ u _ h; omega
  · intro u c _ h1 h2
    refine (hTm _).mpr ⟨by simp, fun h => ?_⟩
    have := congrArg Finset.card h
    have h3 := Finset.card_le_two (a := u) (b := c)
    simp only [Finset.card_univ, Fintype.card_fin] at this; omega

def qd {k N : ℕ} (P : Fin N → Fin (k + 2) → ℝ) (u v : Fin N) : ℝ := ∑ j, (P u j - P v j) ^ 2

def Bd (k N : ℕ) (T : Finset (Finset (Fin N))) (P : Fin N → Fin (k + 2) → ℝ) (D : ℝ) : Prop :=
  ∀ u v : Fin N, k + 2 ≤ u.val → k + 2 ≤ v.val → {u, v} ∈ T → qd P u v ≤ D

noncomputable def big (k N : ℕ) (T : Finset (Finset (Fin N))) (P : Fin N → Fin (k + 2) → ℝ) (D : ℝ) : Finset (Fin N × Fin N) :=
  univ.filter fun p => k + 2 ≤ p.1.val ∧ k + 2 ≤ p.2.val ∧ {p.1, p.2} ∈ T ∧ D < qd P p.1 p.2

theorem qd_comm {k N : ℕ} (P : Fin N → Fin (k + 2) → ℝ) (u v : Fin N) : qd P u v = qd P v u :=
  Finset.sum_congr rfl fun j _ => by ring

theorem ph2_step {k N : ℕ} {T ψ P} (h : Ph2 k N T ψ P) {u v : Fin N} (hu : k + 2 ≤ u.val) (hv : k + 2 ≤ v.val) (huv : u ≠ v)
    (hT : {u, v} ∈ T) :
    Ph2 k (N + 1) (stellarSubdiv T {u, v}) (Fin.snoc ψ (baryPsi ψ {u, v})) (Fin.snoc P fun j => (P u j + P v j) / 2) := by
  obtain ⟨hc, hP, hA⟩ := h
  refine ⟨core_step hc hT (Finset.card_pair huv).ge (Finset.mem_insert_self u _) hu, fun w => ?_, fun s hs hO ⟨w, hw, hwk⟩ => ?_⟩
  · refine Fin.lastCases ?_ (fun w => ?_) w
    · rw [Fin.snoc_last]
      refine ⟨fun j => by have := (hP u).1 j; have := (hP v).1 j; dsimp only; linarith, ?_⟩
      rw [← Finset.sum_div, Finset.sum_add_distrib, (hP u).2, (hP v).2]; norm_num
    · rw [Fin.snoc_castSucc]; exact hP w
  · have hN := hc.2.1
    have hwl : w ≠ Fin.last N := by rintro rfl; simp at hwk; omega
    obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.mpr hwl
    have key : ∀ t ∈ T, t ≠ OO k N → dn s ⊆ t → (Fin.last N ∈ s → u ∈ t ∧ v ∈ t) → ∃ j : Fin (k + 2), (∀ u ∈ s, u.val ≠ j.val) ∧
        ∀ w ∈ s, k + 2 ≤ w.val → (Fin.snoc P (fun j => (P u j + P v j) / 2) : Fin (N + 1) → Fin (k + 2) → ℝ) w j = 0 := by
      intro t ht htO h1 h2
      obtain ⟨j, h3, h4⟩ := hA t ht htO ⟨w, h1 (mem_dn.mpr hw), hwk⟩
      refine ⟨j, fun w => Fin.lastCases (fun _ => ?_) (fun w hw => ?_) w, fun w => Fin.lastCases (fun hw _ => ?_) (fun w hw hk => ?_) w⟩
      · have := j.2; simp; omega
      · exact h3 w (h1 (mem_dn.mpr hw))
      · rw [Fin.snoc_last, h4 u (h2 hw).1 hu, h4 v (h2 hw).2 hv]; norm_num
      · rw [Fin.snoc_castSucc]; exact h4 w (h1 (mem_dn.mpr hw)) hk
    rcases (mem_sd.mp hs).2.2 with h | h
    · exact key _ h.2 (fun e => hO (by rw [← dn_img h.1, e, ← OO_dn, dn_img (OO_last hN)])) le_rfl fun h' => absurd h' h.1
    · refine key _ h.2 (fun e => ?_) Finset.subset_union_left fun _ => ⟨Finset.mem_union_right _ (by simp), Finset.mem_union_right _ (by simp)⟩
      have : u ∈ OO k N := e ▸ Finset.mem_union_right _ (by simp)
      simp [OO] at this; omega

theorem bis {k : ℕ} {D : ℝ} (hD : 0 < D) : ∀ (n N : ℕ) (T : Finset (Finset (Fin N))) (ψ : Fin N → Option (Fin (k + 1 + 1)) → ℝ) (P : Fin N → Fin (k + 2) → ℝ),
    Ph2 k N T ψ P → Bd k N T P D → (big k N T P (3 / 4 * D)).card ≤ n → ∃ N T ψ P, Ph2 k N T ψ P ∧ Bd k N T P (3 / 4 * D) := by
  intro n
  induction n with
  | zero =>
    intro N T ψ P h hB hn
    refine ⟨N, T, ψ, P, h, fun u v hu hv hT => ?_⟩
    by_contra hc
    have : (u, v) ∈ big k N T P (3 / 4 * D) := by simp only [big, mem_filter, mem_univ, true_and]; exact ⟨hu, hv, hT, not_le.mp hc⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hn)] at this
    exact Finset.notMem_empty _ this
  | succ n ih =>
    intro N T ψ P h hB hn
    rcases (big k N T P (3 / 4 * D)).eq_empty_or_nonempty with he | hne
    · exact ih N T ψ P h hB (by rw [he]; simp)
    obtain ⟨⟨u, v⟩, hp, hmax⟩ := Finset.exists_max_image _ (fun p => qd P p.1 p.2) hne
    have hp' := hp
    simp only [big, mem_filter, mem_univ, true_and] at hp'
    obtain ⟨hu, hv, hT, hL⟩ := hp'
    have huv : u ≠ v := by
      rintro rfl
      simp [qd] at hL; linarith
    have hle : ∀ a b : Fin N, k + 2 ≤ a.val → k + 2 ≤ b.val → {a, b} ∈ T → qd P a b ≤ qd P u v := by
      intro a b ha hb hab
      by_contra hc
      have : (a, b) ∈ big k N T P (3 / 4 * D) := by
        simp only [big, mem_filter, mem_univ, true_and]; exact ⟨ha, hb, hab, by linarith [not_le.mp hc]⟩
      exact hc (hmax _ this)
    have hS := h.1.1
    have hN := h.1.2.1
    let P' : Fin (N + 1) → Fin (k + 2) → ℝ := Fin.snoc P fun j => (P u j + P v j) / 2
    have hcc : ∀ a b : Fin N, qd P' (Fin.castSucc a) (Fin.castSucc b) = qd P a b := fun a b => by simp [qd, P']
    have hlc : ∀ b : Fin N, qd P' (Fin.last N) (Fin.castSucc b) = (qd P u b + qd P v b) / 2 - qd P u v / 4 := fun b => by
      simp only [qd, P', Fin.snoc_last, Fin.snoc_castSucc]
      rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hTc : ∀ a b : Fin N, {Fin.castSucc a, Fin.castSucc b} ∈ stellarSubdiv T {u, v} → {a, b} ∈ T ∧ ¬ ({u, v} : Finset (Fin N)) ⊆ {a, b} := by
      intro a b hab
      have h6 : dn ({Fin.castSucc a, Fin.castSucc b} : Finset (Fin (N + 1))) = {a, b} := by ext x; simp [mem_dn]
      rw [mem_sd, h6] at hab
      rcases hab.2.2 with h7 | h7
      · exact ⟨h7.2, hab.2.1⟩
      · have := h7.1; simp [(Fin.castSucc_lt_last _).ne'] at this
    have hTl : ∀ b : Fin N, k + 2 ≤ b.val → {Fin.last N, Fin.castSucc b} ∈ stellarSubdiv T {u, v} → qd P' (Fin.last N) (Fin.castSucc b) ≤ 3 / 4 * D := by
      intro b hb hs
      have h6 : dn ({Fin.last N, Fin.castSucc b} : Finset (Fin (N + 1))) = {b} := by ext x; simp [mem_dn, (Fin.castSucc_lt_last x).ne]
      rw [mem_sd, h6] at hs
      rcases hs.2.2 with h7 | h7
      · exact absurd (Finset.mem_insert_self _ _) h7.1
      · have h8 : ∀ a, a ∈ ({u, v} : Finset (Fin N)) → {a, b} ∈ T := fun a ha => (hS _ h7.2).2 _ (by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_union_right _ ha
          · exact Finset.mem_union_left _ hx) (Finset.insert_nonempty _ _)
        have h9 := hle u b hu hb (h8 u (by simp))
        have h10 := hle v b hv hb (h8 v (by simp))
        have h11 := hB u v hu hv hT
        rw [hlc]; linarith
    have h34 : 3 / 4 * D ≤ D := by linarith
    refine ih (N + 1) _ _ _ (ph2_step h hu hv huv hT) ?_ ?_
    · intro a b
      refine Fin.lastCases (Fin.lastCases (fun _ _ _ => ?_) (fun b hb hb' hs => ?_) b) (fun a => Fin.lastCases (fun ha ha' hs => ?_) (fun b ha hb hs => ?_) b) a
      · simp [qd]; exact hD.le
      · exact (hTl b hb' hs).trans h34
      · rw [qd_comm]; exact (hTl a ha (by rw [Finset.pair_comm (Fin.last N) (Fin.castSucc a)]; exact hs)).trans h34
      · exact (hcc a b).le.trans (hB a b ha hb (hTc a b hs).1)
    · have hsub : big k (N + 1) (stellarSubdiv T {u, v}) P' (3 / 4 * D) ⊆
          ((big k N T P (3 / 4 * D)).erase (u, v)).image fun p => (Fin.castSucc p.1, Fin.castSucc p.2) := by
        rintro ⟨a, b⟩ hab
        simp only [big, mem_filter, mem_univ, true_and] at hab
        obtain ⟨ha, hb, hs, hq⟩ := hab
        have hal : a ≠ Fin.last N := by
          rintro rfl
          by_cases e : b = Fin.last N
          · subst e; simp [qd] at hq; linarith
          · obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.mpr e
            exact absurd (hTl b hb hs) (not_le.mpr hq)
        obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hal
        have hbl : b ≠ Fin.last N := by
          rintro rfl
          exact absurd (hTl a ha (by rw [Finset.pair_comm (Fin.last N) (Fin.castSucc a)]; exact hs)) (not_le.mpr (by rwa [qd_comm]))
        obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.mpr hbl
        have h1 := hTc a b hs
        refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_erase.mpr ⟨fun e => ?_, ?_⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h1.2 le_rfl
        · simp only [big, mem_filter, mem_univ, true_and]; exact ⟨ha, hb, h1.1, by rwa [hcc] at hq⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_erase_of_mem hp] at h1
      exact h1.trans (by omega)

theorem fine (k : ℕ) (h0 : ∃ N T ψ P, Ph2 k N T ψ P) (ε : ℝ) (hε : 0 < ε) : ∃ N T ψ P, Ph2 k N T ψ P ∧ Bd k N T P ε := by
  have key : ∀ p : ℕ, ∃ N T ψ P, Ph2 k N T ψ P ∧ Bd k N T P ((3 / 4) ^ p * ((k : ℝ) + 2)) := by
    intro p
    induction p with
    | zero =>
      obtain ⟨N, T, ψ, P, h⟩ := h0
      refine ⟨N, T, ψ, P, h, fun u v _ _ _ => ?_⟩
      have h1 : ∀ w j, 0 ≤ P w j ∧ P w j ≤ 1 := fun w j => ⟨(h.2.1 w).1 j, by
        rw [← (h.2.1 w).2]; exact Finset.single_le_sum (fun i _ => (h.2.1 w).1 i) (Finset.mem_univ j)⟩
      calc qd P u v ≤ ∑ _j : Fin (k + 2), (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            have := h1 u j; have := h1 v j; nlinarith
        _ = _ := by simp
    | succ p ih =>
      obtain ⟨N, T, ψ, P, h, hB⟩ := ih
      have := bis (by positivity) _ N T ψ P h hB le_rfl
      have e : (3 / 4 : ℝ) ^ (p + 1) * ((k : ℝ) + 2) = 3 / 4 * ((3 / 4) ^ p * ((k : ℝ) + 2)) := by rw [pow_succ]; ring
      rw [e]; exact this
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (show 0 < ε / ((k : ℝ) + 2) by positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨N, T, ψ, P, h, hB⟩ := key p
  exact ⟨N, T, ψ, P, h, fun u v hu hv hT => (hB u v hu hv hT).trans ((lt_div_iff₀ (by positivity)).mp hp).le⟩

theorem rr {N : ℕ} (s : Finset (Fin N)) : (s.image Fin.rev).image Fin.rev = s := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
  · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩

theorem mrr {N : ℕ} {s : Finset (Fin N)} {u : Fin N} : u ∈ s.image Fin.rev ↔ Fin.rev u ∈ s := by
  constructor
  · intro h; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h; simpa using hw
  · intro h; exact Finset.mem_image.mpr ⟨_, h, by simp⟩

theorem red_Q {N : ℕ} {C D : Finset (Finset (Fin N))} (h : Red C D) (Q : Finset (Finset (Fin N)) → Prop)
    (hQ : ∀ (C : Finset (Finset (Fin N))) (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → Q ((C.erase σ).erase τ) → Q C)
    (hD : Q (D.image (Finset.image Fin.rev))) : Q (C.image (Finset.image Fin.rev)) := by
  have hm : ∀ (C : Finset (Finset (Fin N))) (s : Finset (Fin N)), s ∈ C.image (Finset.image Fin.rev) ↔ s.image Fin.rev ∈ C := fun C s => by
    constructor
    · intro h; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h; rwa [rr]
    · intro h; exact Finset.mem_image.mpr ⟨_, h, rr s⟩
  have hc : ∀ s : Finset (Fin N), (s.image Fin.rev).card = s.card := fun s => Finset.card_image_of_injective _ Fin.rev_injective
  have hss : ∀ s t : Finset (Fin N), s ⊂ t → s.image Fin.rev ⊂ t.image Fin.rev := fun s t h => by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image h.subset, fun e => h.ne ?_⟩
    rw [← rr s, e, rr]
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hD
  | head h1 _ ih =>
    obtain ⟨hC, σ, τ, hσ, hτ, hts, hcard, hfree, hD'⟩ := h1
    have he := EC_mem hD'
    refine hQ _ (σ.image Fin.rev) (τ.image Fin.rev) (fun s hs => ?_) (Finset.mem_image_of_mem _ hσ) (Finset.mem_image_of_mem _ hτ)
      (hss _ _ hts) (by rw [hc, hc, hcard]) (fun ρ hρ h => ?_) ?_
    · have h2 := hC _ ((hm _ _).mp hs)
      exact ⟨by simpa using h2.1, fun t ht hn => (hm _ _).mpr (h2.2 _ (Finset.image_subset_image ht) (hn.image _))⟩
    · rw [← hfree _ ((hm _ _).mp hρ) (by have := hss _ _ h; rwa [rr] at this), rr]
    · convert ih using 1
      ext s
      rw [Finset.mem_erase, Finset.mem_erase, hm, hm, he]
      have h3 : ∀ t : Finset (Fin N), s ≠ t.image Fin.rev ↔ s.image Fin.rev ≠ t := fun t => by
        rw [not_iff_not]; exact ⟨fun h => by rw [h, rr], fun h => by rw [← h, rr]⟩
      rw [h3, h3]

theorem h2 (k N : ℕ) (X : Finset (Finset (Fin N))) (E : Finset (Fin N))
    (hX : ∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X) (hEc : E.card = k + 2)
    (hEX : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X)
    (G : C(↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E},
        ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}))
    (hG : ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1) :
    ∃ (m : ℕ) (T : Finset (Finset (Fin m))) (ψ : Fin m → Option (Fin (k + 1 + 1)) → ℝ) (f : Fin m → Fin N), Core k m T ψ ∧
      (∀ u ∈ OO k m, ∀ w ∈ OO k m, f u = f w → u = w) ∧ (OO k m).image f = E ∧ ∀ θ ∈ T, θ ≠ OO k m → θ.image f ∈ X := by
  let e := E.orderEmbOfFin hEc
  have heE : ∀ j, e j ∈ E := fun j => Finset.orderEmbOfFin_mem E hEc j
  have hes : ∀ w ∈ E, ∃ j, e j = w := fun w hw => by
    have : w ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hw
    exact this
  let L : ↥(stdSimplex ℝ (Fin (k + 2))) → ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E} := fun p =>
    ⟨fun w => ∑ j, if e j = w then p.1 j else 0, ⟨fun w => Finset.sum_nonneg fun j _ => by split_ifs; exacts [p.2.1 j, le_rfl], by
      rw [Finset.sum_comm, ← p.2.2]; exact Finset.sum_congr rfl fun j _ => by simp⟩, fun w hw => by
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw.ne'
      by_cases h : e j = w
      · exact h ▸ heE j
      · exact absurd (if_neg h) hj⟩
  have hL : Continuous L := Continuous.subtype_mk (continuous_pi fun w => continuous_finsetSum _ fun j _ => by
    split_ifs
    · exact (continuous_apply j).comp continuous_subtype_val
    · exact continuous_const) _
  have hLe : ∀ p j, (L p).1 (e j) = p.1 j := fun p j => by
    change ∑ i, (if e i = e j then p.1 i else 0) = _
    simp [e.injective.eq_iff]
  have hNpos : 0 < N := by have := (e 0).2; omega
  have hη : (0 : ℝ) < 1 / N := by positivity
  have hcs : CompactSpace ↥(stdSimplex ℝ (Fin (k + 2))) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (G.continuous.comp hL)) _ hη
  obtain ⟨m, T, ψ, P, ⟨hc, hP, hA⟩, hB⟩ := fine k (by
    obtain ⟨N, T, ψ, P, h⟩ := ph1_all (k := k) (k + 2) le_rfl (ph1_init k)
    exact ⟨N, T, ψ, P, ph1_ph2 h⟩) ((δ / 2) ^ 2) (by positivity)
  let g : Fin m → Fin N → ℝ := fun u => (G (L ⟨P u, hP u⟩)).1
  have hex : ∀ u, ∃ w, 1 / (N : ℝ) ≤ g u w := by
    intro u
    by_contra hn; push Not at hn
    have h1 : ∑ w, g u w = 1 := (G (L ⟨P u, hP u⟩)).2.1.2
    have h2 : ∑ w, g u w < ∑ _w : Fin N, 1 / (N : ℝ) := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ fun w _ => hn w
    have h3 : (N : ℝ) ≠ 0 := by positivity
    simp [h1, h3] at h2
  choose c hc' using hex
  let f : Fin m → Fin N := fun u => if h : u.val < k + 2 then e ⟨u.val, h⟩ else c u
  have hf1 : ∀ u (h : u.val < k + 2), f u = e ⟨u.val, h⟩ := fun u h => dif_pos h
  have hf2 : ∀ u, k + 2 ≤ u.val → f u = c u := fun u h => dif_neg (not_lt.mpr h)
  have hOO : ∀ u : Fin m, u ∈ OO k m ↔ u.val < k + 2 := fun u => by simp [OO]
  refine ⟨m, T, ψ, f, hc, fun u hu w hw h => ?_, ?_, fun θ hθ hO => ?_⟩
  · rw [hOO] at hu hw
    rw [hf1 u hu, hf1 w hw] at h
    have := congrArg Fin.val (e.injective h)
    exact Fin.ext this
  · ext w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; rw [hf1 u ((hOO u).mp hu)]; exact heE _
    · intro hw
      obtain ⟨j, rfl⟩ := hes w hw
      have := hc.2.1
      exact ⟨⟨j.val, by have := j.2; omega⟩, (hOO _).mpr j.2, hf1 _ j.2⟩
  · have hθn := (hc.1 θ hθ).1
    by_cases h : ∃ u ∈ θ, u.val < k + 2
    · obtain ⟨j, h1, h2⟩ := hA θ hθ hO h
      have h3 : θ.image f ⊆ E.erase (e j) := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        by_cases hk : u.val < k + 2
        · rw [hf1 u hk]
          exact Finset.mem_erase.mpr ⟨fun h => h1 u hu (congrArg Fin.val (e.injective h)), heE _⟩
        · have hk := not_lt.mp hk
          have h4 := h2 u hu hk
          have h5 : g u = (L ⟨P u, hP u⟩).1 := hG _ ⟨e j, heE j, by rw [hLe]; exact h4⟩
          have h6 : 0 < (L ⟨P u, hP u⟩).1 (c u) := by rw [← h5]; exact hη.trans_le (hc' u)
          rw [hf2 u hk]
          refine Finset.mem_erase.mpr ⟨fun h => ?_, (L ⟨P u, hP u⟩).2.2 _ h6⟩
          rw [h, hLe] at h6; change 0 < P u j at h6; rw [h4] at h6; exact lt_irrefl _ h6
      exact hEX _ (h3.trans (Finset.erase_subset _ _)) (hθn.image _) fun h => Finset.notMem_erase (e j) E (h3 (h ▸ heE j))
    · push Not at h
      obtain ⟨u0, hu0⟩ := hθn
      obtain ⟨-, σ, hσ, hs⟩ := (G (L ⟨P u0, hP u0⟩)).2
      refine (hX σ hσ).2 _ (fun w hw => ?_) (Finset.Nonempty.image ⟨u0, hu0⟩ _)
      obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp hw
      rw [hf2 u (h u hu')]
      apply hs
      have h4 := hB u u0 (h u hu') (h u0 hu0) ((hc.1 θ hθ).2 _ (Finset.insert_subset hu' (Finset.singleton_subset_iff.mpr hu0)) (Finset.insert_nonempty _ _))
      have h5 : dist (⟨P u, hP u⟩ : ↥(stdSimplex ℝ (Fin (k + 2)))) ⟨P u0, hP u0⟩ < δ := by
        refine lt_of_le_of_lt ?_ (half_lt_self hδ)
        change dist (P u) (P u0) ≤ _
        rw [dist_pi_le_iff (by positivity)]
        intro j
        rw [Real.dist_eq]
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        exact (Finset.single_le_sum (f := fun j => (P u j - P u0 j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans h4
      have h6 : dist (g u) (g u0) < 1 / N := hu h5
      have h7 := lt_of_le_of_lt (dist_le_pi_dist (g u) (g u0) (c u)) h6
      rw [Real.dist_eq] at h7
      have h8 := (abs_lt.mp h7).2
      have h9 := hc' u
      change 0 < g u0 (c u)
      linarith

theorem fin : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro k N X E _ hX hEc _ hEX ⟨G, hG⟩
  obtain ⟨m, T, ψ, f, ⟨hT, hm, h0, ⟨g, hg, hgl⟩, hO, hOm, v, hr⟩, hf1, hf2, hf3⟩ := h2 k N X E hX hEc hEX G hG
  let S : Finset (Finset (Fin m)) := T.image (Finset.image Fin.rev)
  have hS : ∀ s, s ∈ S ↔ s.image Fin.rev ∈ T := fun s => by
    constructor
    · intro h; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h; rwa [rr]
    · intro h; exact Finset.mem_image.mpr ⟨_, h, rr s⟩
  have hOO : ∀ u : Fin m, u ∈ (OO k m).image Fin.rev ↔ (Fin.rev u).val < k + 2 := fun u => by rw [mrr]; simp [OO]
  have hff : ∀ s : Finset (Fin m), s.image (f ∘ Fin.rev) = (s.image Fin.rev).image f := fun s => Finset.image_image.symm
  have hSs : ∀ s ∈ S, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ S := fun s hs => by
    have h2 := hT _ ((hS s).mp hs)
    exact ⟨by simpa using h2.1, fun t ht hn => (hS t).mpr (h2.2 _ (Finset.image_subset_image ht) (hn.image _))⟩
  have hrs : ∀ (x : Fin m → ℝ), ∑ u, x (Fin.rev u) = ∑ u, x u := fun x => Equiv.sum_comp Fin.revPerm x
  let ρ : ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} → ↥(RealC T) := fun x =>
    ⟨fun u => x.1 (Fin.rev u), ⟨fun u => x.2.1.1 _, by rw [hrs]; exact x.2.1.2⟩, by
      obtain ⟨σ, hσ, h⟩ := x.2.2
      exact ⟨_, (hS σ).mp hσ, fun u hu => mrr.mpr (h _ hu)⟩⟩
  have hρb : Bijective ρ := by
    constructor
    · intro x y hxy
      apply Subtype.ext; funext u
      have := congrFun (congrArg Subtype.val hxy) (Fin.rev u)
      simpa [ρ] using this
    · intro y
      obtain ⟨⟨h1, h2⟩, σ, hσ, h3⟩ := y.2
      refine ⟨⟨fun u => y.1 (Fin.rev u), ⟨fun u => h1 _, by rw [hrs]; exact h2⟩, σ.image Fin.rev, Finset.mem_image_of_mem _ hσ, fun u hu => mrr.mpr (h3 _ hu)⟩, ?_⟩
      apply Subtype.ext; funext u; simp [ρ]
  have hval : ∀ x a, (g (ρ x)).1 a = ∑ u, x.1 u * ψ (Fin.rev u) a := fun x a => by
    rw [hgl, ← hrs]; exact Finset.sum_congr rfl fun u _ => by simp [ρ]
  have hcont : Continuous fun x => g (ρ x) := by
    refine Continuous.subtype_mk (f := fun x => (g (ρ x)).1) (continuous_pi fun a => ?_) _
    simp only [hval]
    exact continuous_finsetSum _ fun u _ => ((continuous_apply u).comp continuous_subtype_val).mul continuous_const
  have hEr : S.erase ((OO k m).image Fin.rev) = (T.erase (OO k m)).image (Finset.image Fin.rev) := by
    ext s
    rw [Finset.mem_erase, hS]
    constructor
    · rintro ⟨h1, h2⟩
      exact Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨fun h => h1 (by rw [← h, rr]), h2⟩, rr s⟩
    · intro h
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hw
      rw [rr]; exact ⟨fun h => h1 (by rw [← rr w, h, rr]), h2⟩
  refine ⟨m, S, f ∘ Fin.rev, (OO k m).image Fin.rev, Fin.rev v, hSs, Finset.mem_image_of_mem _ hO, fun θ hθ h => ?_, fun u hu w huw => ?_, fun u hu w hw h => ?_, ?_, fun θ hθ h => ?_,
    ⟨fun u => ψ (Fin.rev u), ⟨fun x => g (ρ x), hcont⟩, fun σ hσ => ?_, hval, hg.comp hρb⟩, fun Q h1 h2 => ?_⟩
  · have := hOm _ ((hS θ).mp hθ) (by have := Finset.image_subset_image (f := Fin.rev) h; rwa [rr] at this)
    rw [← this, rr]
  · rw [hOO] at hu ⊢
    have h3 : u.val ≤ w.val := huw
    rw [Fin.val_rev] at hu ⊢; omega
  · exact Fin.rev_injective (hf1 _ (mrr.mp hu) _ (mrr.mp hw) h)
  · rw [hff, rr]; convert hf2
  · have := hf3 _ ((hS θ).mp hθ) fun e => h (by rw [← e, rr])
    rw [← hff] at this; convert this
  · obtain ⟨a, ha⟩ := h0 _ ((hS σ).mp hσ)
    exact ⟨a, fun u hu => ha _ (Finset.mem_image_of_mem _ hu)⟩
  · have := red_Q hr Q h2 (by simpa using h1)
    rw [← hEr] at this
    convert this
end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1.H2 := OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H2.fin
