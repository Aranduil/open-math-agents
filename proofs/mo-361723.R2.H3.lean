import OMAReductions.R_mo_361723_R2
import Mathlib

/- 构造初始胞腔塔及提升底层。
   由 lefttosolve2/open-math-agents 中 mo-361723.R1 系列改编，Apache-2.0。
   原证明与归约作者 @bigdegenenergy。本文件重组了声明、依赖和证明。 -/

section
open Finset Sum Function

namespace Aux361723.Tower
open Classical
private def Claim1 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ} →
    let Tw k D r := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
      (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
        (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P F
    ∃ D r, 3 ≤ D ∧ Tw 1 D r

end Aux361723.Tower
end

section
open Finset Sum Function

namespace Aux361723.Tower
open Classical
private def Claim3 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    let Tw k D r := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
      (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
        (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P F
    ∀ k D, 1 ≤ k → k + 2 ≤ D → Tw k D 0 → ∃ r', Tw (k + 1) D r'

end Aux361723.Tower
end

section
open Finset Sum Function

namespace Aux361723.Start

open Classical

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private lemma facePoset_iso_of_inj {Z Y : Type} [DecidableEq Z] [DecidableEq Y]
    {C : Finset (Finset Z)} {D : Finset (Finset Y)} (φ : Z → Y) (hφ : Function.Injective φ)
    (hmap : ∀ s ∈ C, s.image φ ∈ D) (hsurj : ∀ t ∈ D, ∃ s ∈ C, s.image φ = t) :
    ∃ e : {s : Finset Z // s ∈ C} ≃ {t : Finset Y // t ∈ D},
      ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1 := by
  have hinj : Function.Injective (fun a : {s : Finset Z // s ∈ C} =>
      (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    intro a b hab
    apply Subtype.ext
    exact Finset.image_injective hφ (congrArg Subtype.val hab)
  have hsurj' : Function.Surjective (fun a : {s : Finset Z // s ∈ C} =>
      (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact ⟨⟨s, hs⟩, rfl⟩
  let e := Equiv.ofBijective _ ⟨hinj, hsurj'⟩
  refine ⟨e, fun a b => ?_⟩
  change a.1 ⊆ b.1 ↔ a.1.image φ ⊆ b.1.image φ
  exact (Finset.image_subset_image_iff hφ).symm

private lemma isSimpComplex_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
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

private lemma batch_collapse {Z : Type} [DecidableEq Z]
    (P : Finset (Finset Z) → Prop)
    (hcol : ∀ {C : Finset (Finset Z)} (σ τ : Finset Z), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → IsSimpComplex C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (P C ↔ P (C \ (S ∪ S.image (insert x)))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp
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
    have hstep : P C ↔ P ((C.erase σ).erase τ) := hcol σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτσ hfree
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

private def mergeVert {Z : Type} [DecidableEq Z] (u v : Z) : Z → Z :=
  fun x => if x = v then u else x

private noncomputable def contractEdge {Z : Type} [DecidableEq Z]
    (K : Finset (Finset Z)) (u v : Z) : Finset (Finset Z) :=
  K.image (Finset.image (mergeVert u v))

private lemma isSimpComplex_contractEdge {Z : Type} [DecidableEq Z] {K : Finset (Finset Z)}
    (hK : IsSimpComplex K) (u v : Z) : IsSimpComplex (contractEdge K u v) := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
  refine ⟨(hK s0 hs0).1.image _, fun t hts ht => ?_⟩
  let t0 := s0.filter fun x => mergeVert u v x ∈ t
  have ht0_img : t0.image (mergeVert u v) = t := by
    ext y
    simp only [Finset.mem_image, t0, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxt⟩, rfl⟩; exact hxt
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have ht0_ne : t0.Nonempty := by
    obtain ⟨y, hy⟩ := ht
    rw [← ht0_img] at hy
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx⟩
  exact Finset.mem_image.mpr ⟨t0, (hK s0 hs0).2 t0 (Finset.filter_subset _ _) ht0_ne, ht0_img⟩

private lemma P_contractEdge_iff {Z : Type} [Fintype Z] [DecidableEq Z]
    (P : Finset (Finset Z) → Prop)
    (hcol : ∀ {C : Finset (Finset Z)} (σ τ : Finset Z), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)))
    {K : Finset (Finset Z)} (hK : IsSimpComplex K)
    {u v : Z} (huv : u ≠ v)
    (hlink : ∀ ρ : Finset Z, u ∉ ρ → v ∉ ρ → insert u ρ ∈ K → insert v ρ ∈ K →
      insert u (insert v ρ) ∈ K) :
    P K ↔ P (contractEdge K u v) := by
  let M : Finset (Finset Z) := univ.filter fun t =>
    t.Nonempty ∧ (t ∈ K ∨ (u ∈ t ∧ insert v ((t.erase u).erase v) ∈ K))
  have hM : IsSimpComplex M := by
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    refine ⟨hs'.1, fun t hts ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, ?_⟩⟩
    rcases hs'.2 with hsK | ⟨hus, hρK⟩
    · exact Or.inl ((hK s hsK).2 t hts ht)
    · by_cases hut : u ∈ t
      · right
        refine ⟨hut, (hK _ hρK).2 (insert v ((t.erase u).erase v)) ?_ (Finset.insert_nonempty _ _)⟩
        exact Finset.insert_subset_insert v (Finset.erase_subset_erase v (Finset.erase_subset_erase u hts))
      · left
        refine (hK _ hρK).2 t ?_ ht
        intro a ha
        by_cases hav : a = v
        · subst hav; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hav, Finset.mem_erase.mpr ⟨fun h => hut (h ▸ ha), hts ha⟩⟩)
  let S1 := M.filter fun t => v ∈ t ∧ u ∉ t
  have hMC : P M ↔ P (contractEdge K u v) := by
    have h1 := batch_collapse P hcol S1.card M S1 u rfl hM (Finset.filter_subset _ _) ?_ ?_
    · have heq : M \ (S1 ∪ S1.image (insert u)) = contractEdge K u v := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, S1, Finset.mem_filter, contractEdge]
        constructor
        · rintro ⟨hsM, hnot⟩
          have hvs : v ∉ s := by
            intro hvs
            by_cases hus : u ∈ s
            · apply hnot; right
              refine ⟨s.erase u, ⟨?_, Finset.mem_erase.mpr ⟨huv.symm, hvs⟩, Finset.notMem_erase u s⟩,
                Finset.insert_erase hus⟩
              exact (hM s hsM).2 (s.erase u) (Finset.erase_subset u s) ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hvs⟩⟩
            · exact hnot (Or.inl ⟨hsM, hvs, hus⟩)
          have hsM' := (Finset.mem_filter.mp hsM).2
          rcases hsM'.2 with hsK | ⟨hus, hρK⟩
          · refine ⟨s, hsK, ?_⟩
            ext a; simp only [Finset.mem_image, mergeVert]
            constructor
            · rintro ⟨x, hx, rfl⟩; rw [if_neg (by intro h; subst h; exact hvs hx)]; exact hx
            · intro ha; exact ⟨a, ha, if_neg (by intro h; subst h; exact hvs ha)⟩
          · refine ⟨insert v ((s.erase u).erase v), hρK, ?_⟩
            ext a; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, mergeVert]
            constructor
            · rintro ⟨x, rfl | ⟨hxv, hxu, hxs⟩, rfl⟩
              · simp [hus]
              · rw [if_neg hxv]; exact hxs
            · intro ha
              by_cases hau : a = u
              · subst hau; exact ⟨v, Or.inl rfl, by simp⟩
              · exact ⟨a, Or.inr ⟨by intro h; subst h; exact hvs ha, hau, ha⟩, if_neg (by intro h; subst h; exact hvs ha)⟩
        · rintro ⟨s0, hs0K, rfl⟩
          have hvn : v ∉ s0.image (mergeVert u v) := by
            intro hv
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hv
            dsimp only [mergeVert] at hx
            split_ifs at hx with hxv
            · exact huv hx
            · exact hxv hx
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hK s0 hs0K).1.image _, ?_⟩, ?_⟩
          · by_cases hvs0 : v ∈ s0
            · right
              have huin : u ∈ s0.image (mergeVert u v) :=
                Finset.mem_image.mpr ⟨v, hvs0, by simp [mergeVert]⟩
              refine ⟨huin, (hK s0 hs0K).2 _ ?_ (Finset.insert_nonempty _ _)⟩
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hvs0
              · have hx1 := Finset.mem_erase.mp hx'
                have hx2 := Finset.mem_erase.mp hx1.2
                obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx2.2
                dsimp only [mergeVert] at hyx
                split_ifs at hyx with hyv
                · exact absurd hyx.symm hx2.1
                · exact hyx ▸ hy
            · left
              have himg : s0.image (mergeVert u v) = s0 := by
                ext a; simp only [Finset.mem_image, mergeVert]
                constructor
                · rintro ⟨x, hx, rfl⟩; rw [if_neg (by intro h; subst h; exact hvs0 hx)]; exact hx
                · intro ha; exact ⟨a, ha, if_neg (by intro h; subst h; exact hvs0 ha)⟩
              rw [himg]; exact hs0K
          · rintro (⟨_, hv, _⟩ | ⟨t, ⟨_, hv, _⟩, heq⟩)
            · exact hvn hv
            · exact hvn (heq ▸ Finset.mem_insert_of_mem hv)
      rw [heq] at h1; exact h1
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      refine ⟨ht'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self u t)⟩
      have htM := (Finset.mem_filter.mp ht'.1).2
      rcases htM.2 with htK | ⟨hut, _⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty u t, Or.inr ⟨Finset.mem_insert_self u t, ?_⟩⟩
        rw [Finset.erase_insert ht'.2.2, Finset.insert_erase ht'.2.1]
        exact htK
      · exact absurd hut ht'.2.2
    · intro t ht ρ hρ htρ
      have hvρ : v ∈ ρ := htρ.1 (Finset.mem_filter.mp ht).2.1
      by_cases huρ : u ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase u, Finset.mem_filter.mpr ⟨?_, Finset.mem_erase.mpr ⟨huv.symm, hvρ⟩, Finset.notMem_erase u ρ⟩,
          Finset.insert_erase huρ⟩
        exact (hM ρ hρ).2 (ρ.erase u) (Finset.erase_subset u ρ) ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hvρ⟩⟩
      · left; exact Finset.mem_filter.mpr ⟨hρ, hvρ, huρ⟩
  let S2 := M.filter fun t => t ∉ K ∧ v ∉ t
  have hMK : P M ↔ P K := by
    have h2 := batch_collapse P hcol S2.card M S2 v rfl hM (Finset.filter_subset _ _) ?_ ?_
    · have heq : M \ (S2 ∪ S2.image (insert v)) = K := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, S2, Finset.mem_filter]
        constructor
        · rintro ⟨hsM, hnot⟩
          by_contra hsK
          have hsM' := (Finset.mem_filter.mp hsM).2
          rcases hsM'.2 with h | ⟨hus, hρK⟩
          · exact hsK h
          · by_cases hvs : v ∈ s
            · apply hnot; right
              have herase_nK : s.erase v ∉ K := by
                intro hmem
                let ρ := (s.erase u).erase v
                have huρ : u ∉ ρ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
                have hvρ : v ∉ ρ := Finset.notMem_erase v _
                have h1 : insert u ρ = s.erase v := by
                  ext a; simp only [ρ, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro (rfl | ⟨hav, _, has⟩)
                    · exact ⟨huv, hus⟩
                    · exact ⟨hav, has⟩
                  · rintro ⟨hav, has⟩
                    by_cases hau : a = u
                    · exact Or.inl hau
                    · exact Or.inr ⟨hav, hau, has⟩
                have h2 : insert u (insert v ρ) = s := by
                  ext a; simp only [ρ, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro (rfl | rfl | ⟨_, _, has⟩)
                    · exact hus
                    · exact hvs
                    · exact has
                  · intro has
                    by_cases hau : a = u
                    · exact Or.inl hau
                    · by_cases hav : a = v
                      · exact Or.inr (Or.inl hav)
                      · exact Or.inr (Or.inr ⟨hav, hau, has⟩)
                exact hsK (h2 ▸ hlink ρ huρ hvρ (h1 ▸ hmem) hρK)
              refine ⟨s.erase v, ⟨?_, herase_nK, Finset.notMem_erase v s⟩, Finset.insert_erase hvs⟩
              exact (hM s hsM).2 (s.erase v) (Finset.erase_subset v s) ⟨u, Finset.mem_erase.mpr ⟨huv, hus⟩⟩
            · exact hnot (Or.inl ⟨hsM, hsK, hvs⟩)
        · intro hsK
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, (hK s hsK).1, Or.inl hsK⟩, ?_⟩
          rintro (⟨_, hnK, _⟩ | ⟨t, ⟨htM, hnK, _⟩, rfl⟩)
          · exact hnK hsK
          · exact hnK ((hK _ hsK).2 t (Finset.subset_insert v t) (hM t htM).1)
      rw [heq] at h2; exact h2
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      refine ⟨ht'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self v t)⟩
      have htM := (Finset.mem_filter.mp ht'.1).2
      rcases htM.2 with htK | ⟨hut, hρK⟩
      · exact absurd htK ht'.2.1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty v t, Or.inr ⟨Finset.mem_insert_of_mem hut, ?_⟩⟩
        have herase : ((insert v t).erase u).erase v = (t.erase u).erase v := by
          ext a; simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hav, hau, rfl | hat⟩
            · exact absurd rfl hav
            · exact ⟨hav, hau, hat⟩
          · rintro ⟨hav, hau, hat⟩
            exact ⟨hav, hau, Or.inr hat⟩
        rw [herase]; exact hρK
    · intro t ht ρ hρ htρ
      have ht' := Finset.mem_filter.mp ht
      have hρnK : ρ ∉ K := fun h => ht'.2.1 ((hK ρ h).2 t htρ.1 (hM t ht'.1).1)
      by_cases hvρ : v ∈ ρ
      · right
        have hρM := (Finset.mem_filter.mp hρ).2
        rcases hρM.2 with h | ⟨huρ, hbaseK⟩
        · exact absurd h hρnK
        · have herase_nK : ρ.erase v ∉ K := by
            intro hmem
            let τ := (ρ.erase u).erase v
            have huτ : u ∉ τ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
            have hvτ : v ∉ τ := Finset.notMem_erase v _
            have h1 : insert u τ = ρ.erase v := by
              ext a; simp only [τ, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨hav, _, haρ⟩)
                · exact ⟨huv, huρ⟩
                · exact ⟨hav, haρ⟩
              · rintro ⟨hav, haρ⟩
                by_cases hau : a = u
                · exact Or.inl hau
                · exact Or.inr ⟨hav, hau, haρ⟩
            have h2 : insert u (insert v τ) = ρ := by
              ext a; simp only [τ, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | rfl | ⟨_, _, haρ⟩)
                · exact huρ
                · exact hvρ
                · exact haρ
              · intro haρ
                by_cases hau : a = u
                · exact Or.inl hau
                · by_cases hav : a = v
                  · exact Or.inr (Or.inl hav)
                  · exact Or.inr (Or.inr ⟨hav, hau, haρ⟩)
            exact hρnK (h2 ▸ hlink τ huτ hvτ (h1 ▸ hmem) hbaseK)
          refine Finset.mem_image.mpr ⟨ρ.erase v, Finset.mem_filter.mpr ⟨?_, herase_nK, Finset.notMem_erase v ρ⟩,
            Finset.insert_erase hvρ⟩
          exact (hM ρ hρ).2 (ρ.erase v) (Finset.erase_subset v ρ) ⟨u, Finset.mem_erase.mpr ⟨huv, huρ⟩⟩
      · left; exact Finset.mem_filter.mpr ⟨hρ, hρnK, hvρ⟩
  exact hMK.symm.trans hMC

private lemma exists_spanning_order {N : ℕ} (F : Finset (Finset (Fin N)))
    (hF : IsSimpComplex F)
    (hcontr : ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ}) :
    let V0 := univ.filter fun v : Fin N => ({v} : Finset (Fin N)) ∈ F
    ∃ (k0 : ℕ) (hk0 : 0 < k0) (vTree : Fin k0 ≃ V0)
      (parent : ∀ i : Fin k0, 0 < i.1 → Fin k0),
      (∀ i hi, (parent i hi).1 < i.1) ∧
      (∀ i hi, ({(vTree (parent i hi)).1, (vTree i).1} : Finset (Fin N)) ∈ F) := by
  intro V0
  let R := {x : Fin N → ℝ | x ∈ stdSimplex ℝ (Fin N) ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ}
  let : ContractibleSpace ↥R := hcontr
  have hneR : Nonempty ↥R := inferInstance
  have hconnR : ConnectedSpace ↥R := inferInstance
  have hV0_ne : V0.Nonempty := by
    obtain ⟨⟨x, hx_simp, σ, hσF, hsupp⟩⟩ := hneR
    have hex : ∃ u : Fin N, 0 < x u := by
      by_contra hno
      push Not at hno
      have hz : ∀ u, x u = 0 := fun u => le_antisymm (hno u) (hx_simp.1 u)
      have hsum : ∑ u : Fin N, x u = 0 := Finset.sum_eq_zero fun u _ => hz u
      linarith [hx_simp.2]
    obtain ⟨u, hu⟩ := hex
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    exact (hF σ hσF).2 {u} (Finset.singleton_subset_iff.mpr (hsupp u hu)) (Finset.singleton_nonempty u)
  have hcut : ∀ C : Finset (Fin N), C.Nonempty → C ⊂ V0 →
      ∃ u ∈ C, ∃ v ∈ V0 \ C, ({u, v} : Finset (Fin N)) ∈ F := by
    intro C hCne hCsub
    by_contra hno
    push Not at hno
    let g : ↥R → ℝ := fun x => ∑ u ∈ C, x.1 u
    have hg_cont : Continuous g :=
      continuous_finsetSum C fun u _ => (continuous_apply u).comp continuous_subtype_val
    have hg_val : ∀ x : ↥R, g x = 0 ∨ g x = 1 := by
      intro ⟨x, hx_simp, σ, hσF, hsupp⟩
      by_cases hhit : ∃ u ∈ σ, u ∈ C
      · obtain ⟨u0, hu0σ, hu0C⟩ := hhit
        right
        have hσC : σ ⊆ C := by
          intro v hvσ
          by_contra hvC
          have hvV0 : v ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            (hF σ hσF).2 {v} (Finset.singleton_subset_iff.mpr hvσ) (Finset.singleton_nonempty v)⟩
          have hedge : ({u0, v} : Finset (Fin N)) ∈ F := by
            refine (hF σ hσF).2 {u0, v} ?_ (Finset.insert_nonempty _ _)
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact hu0σ
            · exact (Finset.mem_singleton.mp ha') ▸ hvσ
          exact hno u0 hu0C v (Finset.mem_sdiff.mpr ⟨hvV0, hvC⟩) hedge
        have hzero : ∀ u : Fin N, u ∉ C → x u = 0 := by
          intro u huC
          by_contra hne
          have hpos : 0 < x u := lt_of_le_of_ne (hx_simp.1 u) (Ne.symm hne)
          exact huC (hσC (hsupp u hpos))
        calc ∑ u ∈ C, x u = ∑ u : Fin N, x u :=
              Finset.sum_subset (Finset.subset_univ C) fun u _ hu => hzero u hu
          _ = 1 := hx_simp.2
      · push Not at hhit
        left
        refine Finset.sum_eq_zero fun u huC => ?_
        by_contra hne
        have hpos : 0 < x u := lt_of_le_of_ne (hx_simp.1 u) (Ne.symm hne)
        exact hhit u (hsupp u hpos) huC
    obtain ⟨u0, hu0C⟩ := hCne
    obtain ⟨v0, hv0V0, hv0C⟩ := Finset.exists_of_ssubset hCsub
    have hpt : ∀ w ∈ V0, (fun a : Fin N => if a = w then (1 : ℝ) else 0) ∈ R := by
      intro w hw
      refine ⟨⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩, {w}, (Finset.mem_filter.mp hw).2, ?_⟩
      intro a ha
      by_cases haw : a = w
      · subst haw; exact Finset.mem_singleton_self a
      · simp [haw] at ha
    let xu : ↥R := ⟨fun a => if a = u0 then 1 else 0, hpt u0 (hCsub.1 hu0C)⟩
    let xv : ↥R := ⟨fun a => if a = v0 then 1 else 0, hpt v0 hv0V0⟩
    have hgu : g xu = 1 := by
      dsimp only [g, xu]
      rw [Finset.sum_eq_single u0]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd hu0C h
    have hgv : g xv = 0 := by
      dsimp only [g, xv]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hav : a ≠ v0 := fun h => hv0C (h ▸ ha)
      simp [hav]
    have hpre : IsClopen (g ⁻¹' {1}) := by
      constructor
      · exact isClosed_singleton.preimage hg_cont
      · have heq : g ⁻¹' {1} = g ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi]
          rcases hg_val x with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
        rw [heq]
        exact isOpen_Ioi.preimage hg_cont
    rcases isClopen_iff.mp hpre with hemp | huniv
    · have : xu ∈ (∅ : Set ↥R) := hemp ▸ (show g xu = 1 from hgu)
      exact this
    · have : g xv = 1 := by
        have hmem : xv ∈ g ⁻¹' {1} := huniv ▸ Set.mem_univ xv
        exact hmem
      linarith
  have hbuild : ∀ m : ℕ, ∀ (k : ℕ) (hk : 0 < k) (C : Finset (Fin N)),
      C ⊆ V0 → C.card = k → V0.card - k = m →
      (∃ (f : Fin k ≃ C) (par : ∀ i : Fin k, 0 < i.1 → Fin k),
        (∀ i hi, (par i hi).1 < i.1) ∧ (∀ i hi, ({(f (par i hi)).1, (f i).1} : Finset (Fin N)) ∈ F)) →
      ∃ (vTree : Fin V0.card ≃ V0) (parent : ∀ i : Fin V0.card, 0 < i.1 → Fin V0.card),
        (∀ i hi, (parent i hi).1 < i.1) ∧
        (∀ i hi, ({(vTree (parent i hi)).1, (vTree i).1} : Finset (Fin N)) ∈ F) := by
    intro m
    induction m with
    | zero =>
      intro k hk C hCV hCcard hsub ⟨f, par, hparlt, hparedge⟩
      have hle : C.card ≤ V0.card := Finset.card_le_card hCV
      have hkeq : k = V0.card := by omega
      have hCeq : C = V0 := Finset.eq_of_subset_of_card_le hCV (by omega)
      subst hkeq; subst hCeq
      exact ⟨f, par, hparlt, hparedge⟩
    | succ m ih =>
      intro k hk C hCV hCcard hsub ⟨f, par, hparlt, hparedge⟩
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      have hCss : C ⊂ V0 := Finset.ssubset_iff_subset_ne.mpr ⟨hCV, fun h => by rw [h] at hCcard; omega⟩
      obtain ⟨u, huC, v, hvDiff, huvF⟩ := hcut C hCne hCss
      have hvV0 : v ∈ V0 := (Finset.mem_sdiff.mp hvDiff).1
      have hvC : v ∉ C := (Finset.mem_sdiff.mp hvDiff).2
      let C' := insert v C
      have hC'V : C' ⊆ V0 := Finset.insert_subset hvV0 hCV
      have hC'card : C'.card = k + 1 := by rw [Finset.card_insert_of_notMem hvC, hCcard]
      let f' : Fin (k + 1) ≃ C' :=
        { toFun := fun i =>
            if hi : i.1 < k then ⟨(f ⟨i.1, hi⟩).1, Finset.mem_insert_of_mem (f ⟨i.1, hi⟩).2⟩
            else ⟨v, Finset.mem_insert_self v C⟩
          invFun := fun x =>
            if hx : x.1 = v then ⟨k, Nat.lt_succ_self k⟩
            else ⟨(f.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1,
              Nat.lt_succ_of_lt (f.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).2⟩
          left_inv := fun i => by
            by_cases hi : i.1 < k
            · have hne : (f ⟨i.1, hi⟩).1 ≠ v := fun h => hvC (h ▸ (f ⟨i.1, hi⟩).2)
              simp only [hi, ↓reduceDIte, hne]
              ext; simp
            · have hik : i.1 = k := by omega
              simp only [hi, ↓reduceDIte]
              ext; exact hik.symm
          right_inv := fun x => by
            by_cases hx : x.1 = v
            · simp [hx]; exact Subtype.ext hx.symm
            · have hlt : (f.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1 < k :=
                (f.symm _).2
              simp [hx, hlt] }
      let uIdx : Fin k := f.symm ⟨u, huC⟩
      let par' : ∀ i : Fin (k + 1), 0 < i.1 → Fin (k + 1) := fun i hi =>
        if hik : i.1 < k then ⟨(par ⟨i.1, hik⟩ hi).1, Nat.lt_succ_of_lt (par ⟨i.1, hik⟩ hi).2⟩
        else ⟨uIdx.1, Nat.lt_succ_of_lt uIdx.2⟩
      refine ih (k + 1) (Nat.succ_pos k) C' hC'V hC'card (by omega) ⟨f', par', ?_, ?_⟩
      · intro i hi
        dsimp only [par']
        split_ifs with hik
        · exact hparlt ⟨i.1, hik⟩ hi
        · dsimp only
          have : i.1 = k := by omega
          have hu := uIdx.2
          omega
      · intro i hi
        by_cases hik : i.1 < k
        · have h1 : (f' (par' i hi)).1 = (f (par ⟨i.1, hik⟩ hi)).1 := by simp [f', par', hik]
          have h2 : (f' i).1 = (f ⟨i.1, hik⟩).1 := by simp [f', hik]
          rw [h1, h2]
          exact hparedge ⟨i.1, hik⟩ hi
        · have hfu : (f uIdx).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, huC⟩)
          have h1 : (f' (par' i hi)).1 = u := by rw [← hfu]; simp [f', par', hik]
          have h2 : (f' i).1 = v := by simp [f', hik]
          rw [h1, h2]
          exact huvF
  obtain ⟨v0, hv0⟩ := hV0_ne
  have hk0 : 0 < V0.card := Finset.card_pos.mpr ⟨v0, hv0⟩
  let f0 : Fin 1 ≃ ({v0} : Finset (Fin N)) :=
    { toFun := fun _ => ⟨v0, Finset.mem_singleton_self v0⟩
      invFun := fun _ => 0
      left_inv := fun i => Fin.ext (by omega)
      right_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm }
  obtain ⟨vTree, parent, hplt, hpedge⟩ :=
    hbuild (V0.card - 1) 1 (Nat.zero_lt_one) {v0} (Finset.singleton_subset_iff.mpr hv0)
      (Finset.card_singleton v0) rfl
      ⟨f0, fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega)⟩
  exact ⟨V0.card, hk0, vTree, parent, hplt, hpedge⟩

private def baseWEquiv (r : ℕ) : Fin (1 + 2 * r) ≃ Option (Fin r × Fin 2) where
  toFun x :=
    if hx : x.1 = 0 then none
    else some (⟨(x.1 - 1) / 2, by omega⟩, ⟨(x.1 - 1) % 2, by omega⟩)
  invFun
    | none => ⟨0, by omega⟩
    | some (i, b) => ⟨1 + 2 * i.1 + b.1, by omega⟩
  left_inv x := by
    by_cases hx : x.1 = 0
    · simp only [hx, ↓reduceDIte]; ext; exact hx.symm
    · simp only [hx, ↓reduceDIte]; ext; dsimp only; omega
  right_inv y := by
    rcases y with _ | ⟨i, b⟩
    · simp
    · have hne : 1 + 2 * i.1 + b.1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega

private def sumOptEquiv (a r' m : ℕ) : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin (a + r' * (m + 1)) where
  toFun
    | inl x => ⟨x.1, by omega⟩
    | inr (i, none) =>
      ⟨a + i.1 * (m + 1), by
        have hi : i.1 + 1 ≤ r' := i.2
        have : (i.1 + 1) * (m + 1) ≤ r' * (m + 1) := Nat.mul_le_mul_right _ hi
        have h2 : (i.1 + 1) * (m + 1) = i.1 * (m + 1) + (m + 1) := by ring
        omega⟩
    | inr (i, some u) =>
      ⟨a + i.1 * (m + 1) + (u.1 + 1), by
        have hi : i.1 + 1 ≤ r' := i.2
        have : (i.1 + 1) * (m + 1) ≤ r' * (m + 1) := Nat.mul_le_mul_right _ hi
        have hu : u.1 < m := u.2
        nlinarith⟩
  invFun y :=
    if hy : y.1 < a then inl ⟨y.1, hy⟩
    else
      let d := y.1 - a
      let q := d / (m + 1)
      let rem := d % (m + 1)
      have hq : q < r' := by
        have hd : d < r' * (m + 1) := by omega
        exact Nat.div_lt_of_lt_mul (by linarith)
      if hrem : rem = 0 then inr (⟨q, hq⟩, none)
      else inr (⟨q, hq⟩, some ⟨rem - 1, by
        have : rem < m + 1 := Nat.mod_lt d (Nat.succ_pos m)
        omega⟩)
  left_inv x := by
    rcases x with u | ⟨i, none | u⟩
    · simp [u.2]
    · have hge : ¬ (a + i.1 * (m + 1) < a) := by omega
      simp only [hge, ↓reduceDIte]
      have hd : a + i.1 * (m + 1) - a = i.1 * (m + 1) := by omega
      have hdiv : i.1 * (m + 1) / (m + 1) = i.1 := Nat.mul_div_cancel i.1 (Nat.succ_pos m)
      have hmod : i.1 * (m + 1) % (m + 1) = 0 := Nat.mul_mod_left i.1 (m + 1)
      simp [hd, hmod, hdiv]
    · have hge : ¬ (a + i.1 * (m + 1) + (u.1 + 1) < a) := by omega
      simp only [hge, ↓reduceDIte]
      have hd : a + i.1 * (m + 1) + (u.1 + 1) - a = (u.1 + 1) + (m + 1) * i.1 := by ring_nf; omega
      have hu : u.1 + 1 < m + 1 := by omega
      have hdiv : ((u.1 + 1) + (m + 1) * i.1) / (m + 1) = i.1 := by
        rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt hu, zero_add]
      have hmod : ((u.1 + 1) + (m + 1) * i.1) % (m + 1) = u.1 + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      have hne : u.1 + 1 ≠ 0 := by omega
      simp [hd, hmod, hne, hdiv]
  right_inv y := by
    by_cases hy : y.1 < a
    · simp only [hy, ↓reduceDIte]
    · simp only [hy, ↓reduceDIte]
      have hdm : (y.1 - a) / (m + 1) * (m + 1) + (y.1 - a) % (m + 1) = y.1 - a := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (y.1 - a) (m + 1)
      split_ifs with hrem
      · ext; dsimp only; omega
      · ext; dsimp only; omega

private noncomputable def ksSimp {mBase r' m : ℕ}
    (Base : Finset (Finset (Fin mBase)))
    (S : Fin r' → Finset (Finset (Fin m)))
    (f : Fin r' → Fin m → Fin mBase) :
    Finset (Finset (Fin mBase ⊕ Fin r' × Option (Fin m))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ Base.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
      s ⊆ insert (inr (i, none)) (σ.image g) ∨
      ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))

private lemma image_symm_image' {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ≃ B) (s : Finset B) :
    (s.image e.symm).image e = s := by
  rw [Finset.image_image]; simp

private lemma mem_ksSimp {mBase r' m : ℕ}
    {Base : Finset (Finset (Fin mBase))}
    {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin mBase} {s : Finset (Fin mBase ⊕ Fin r' × Option (Fin m))} :
    s ∈ ksSimp Base S f ↔ s.Nonempty ∧
      (s ∈ Base.image (image inl) ∨ ∃ i, ∃ σ ∈ S i,
        s ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) ∨
        ∃ t, s ⊆ (σ.filter (· ≤ t)).image (fun u => inr (i, some u)) ∪
          (σ.filter (t ≤ ·)).image (inl ∘ f i)) := by
  unfold ksSimp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isSimpComplex_ksSimp {mBase r' m : ℕ}
    {Base : Finset (Finset (Fin mBase))} (hBase : IsSimpComplex Base)
    {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin mBase} :
    IsSimpComplex (ksSimp Base S f) := by
  intro s hs
  have hs' := (Finset.mem_filter.mp hs).2
  refine ⟨hs'.1, fun t hts ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, ?_⟩⟩
  rcases hs'.2 with hBin | ⟨i, σ, hσ, hcone | ⟨k, hcyl⟩⟩
  · left
    obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.mp hBin
    let w' := w.filter fun v => inl v ∈ t
    have hw'img : w'.image inl = t := by
      ext x; simp only [Finset.mem_image, w', Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx); exact ⟨v, ⟨hv, hx⟩, rfl⟩
    have hw'ne : w'.Nonempty := by
      obtain ⟨x, hx⟩ := ht; rw [← hw'img] at hx
      obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx; exact ⟨v, hv⟩
    exact Finset.mem_image.mpr ⟨w', (hBase w hwB).2 w' (Finset.filter_subset _ _) hw'ne, hw'img⟩
  · exact Or.inr ⟨i, σ, hσ, Or.inl (hts.trans hcone)⟩
  · exact Or.inr ⟨i, σ, hσ, Or.inr ⟨k, hts.trans hcyl⟩⟩

private lemma link_step_ksSimp {tLen mJ mNext r' : ℕ}
    (htLen_le : tLen ≤ mJ) (hmJ_le : mJ ≤ mNext)
    (SubJ : Finset (Finset (Fin mJ)))
    (hSubJ_simp : IsSimpComplex SubJ)
    (SubNext : Finset (Finset (Fin mNext)))
    (S : Fin r' → Finset (Finset (Fin mJ)))
    (eSub : (Fin mJ ⊕ Fin r' × Option (Fin mJ)) ≃ Fin mNext)
    (heSub_inl : ∀ u : Fin mJ, (eSub (inl u)).1 = u.1)
    (hS_sub : ∀ i, ∀ σ ∈ S i, σ ∈ SubJ)
    (hSubNext : ∀ s, s ∈ SubNext ↔ s.image eSub.symm ∈ ksSimp SubJ S (fun _ => id))
    (ih : ∀ (k : ℕ) (hk : k < tLen) (ρ : Finset (Fin mJ)),
      ρ.Nonempty → (∀ x ∈ ρ, k < x.1) →
      (∃ U : Finset (Fin mJ), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ ρ ∪ U ∈ SubJ) →
      insert ⟨k, by omega⟩ ρ ∈ SubJ →
      ∃ U : Finset (Fin mJ), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ insert ⟨k, by omega⟩ (ρ ∪ U) ∈ SubJ) :
    ∀ (k : ℕ) (hk : k < tLen) (ρ : Finset (Fin mNext)),
      ρ.Nonempty → (∀ x ∈ ρ, k < x.1) →
      (∃ U : Finset (Fin mNext), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ ρ ∪ U ∈ SubNext) →
      insert ⟨k, by omega⟩ ρ ∈ SubNext →
      ∃ U : Finset (Fin mNext), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧
        insert ⟨k, by omega⟩ (ρ ∪ U) ∈ SubNext := by
  intro k hk ρ hρne hρgt ⟨U1, hU1ne, hU1lt, hρU1⟩ hρq
  have heSub_inr_ge : ∀ y : Fin r' × Option (Fin mJ), mJ ≤ (eSub (inr y)).1 := by
    intro y
    by_contra hlt; push Not at hlt
    have h1 : eSub (inl ⟨(eSub (inr y)).1, hlt⟩) = eSub (inr y) :=
      Fin.ext (heSub_inl ⟨(eSub (inr y)).1, hlt⟩)
    have := eSub.injective h1
    simp at this
  have hq_eq : (⟨k, by omega⟩ : Fin mNext) = eSub (inl ⟨k, by omega⟩) :=
    Fin.ext (heSub_inl ⟨k, by omega⟩).symm
  have hU1_inl : ∀ a ∈ U1, ∃ u : Fin mJ, u.1 < k ∧ eSub (inl u) = a := by
    intro a ha
    have halt : a.1 < k := hU1lt a ha
    refine ⟨⟨a.1, by omega⟩, halt, Fin.ext (heSub_inl ⟨a.1, by omega⟩)⟩

  have hρU1' : (ρ ∪ U1).image eSub.symm ∈ ksSimp SubJ S (fun _ => id) := (hSubNext _).mp hρU1
  have hρq' : (insert ⟨k, by omega⟩ ρ).image eSub.symm ∈ ksSimp SubJ S (fun _ => id) := (hSubNext _).mp hρq
  by_cases hnew : ∃ x ∈ ρ, ∃ y, eSub.symm x = inr y
  ·
    obtain ⟨x0, hx0ρ, y0, hy0⟩ := hnew
    have hρq_ks := (mem_ksSimp.mp hρq').2
    have hρU1_ks := (mem_ksSimp.mp hρU1').2
    have hnotBase_q : (insert ⟨k, by omega⟩ ρ).image eSub.symm ∉ SubJ.image (image inl) := by
      intro hB
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hB
      have hmem : inr y0 ∈ w.image inl := hw ▸ Finset.mem_image.mpr ⟨x0, Finset.mem_insert_of_mem hx0ρ, hy0⟩
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hmem; simp at h
    have hnotBase_U1 : (ρ ∪ U1).image eSub.symm ∉ SubJ.image (image inl) := by
      intro hB
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hB
      have hmem : inr y0 ∈ w.image inl := hw ▸ Finset.mem_image.mpr ⟨x0, Finset.mem_union_left _ hx0ρ, hy0⟩
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hmem; simp at h
    rcases hρq_ks with hB | ⟨i2, σ2, hσ2, hcone2 | ⟨t2, hcyl2⟩⟩
    · exact absurd hB hnotBase_q
    ·
      exfalso
      have hinl : inl ⟨k, by omega⟩ ∈ (insert ⟨k, by omega⟩ ρ).image eSub.symm :=
        Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_insert_self _ _, by rw [hq_eq, Equiv.symm_apply_apply]⟩
      rcases Finset.mem_insert.mp (hcone2 hinl) with h | h
      · simp at h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
    · rcases hρU1_ks with hB | ⟨i1, σ1, hσ1, hcone1 | ⟨t1, hcyl1⟩⟩
      · exact absurd hB hnotBase_U1
      · exfalso
        obtain ⟨a1, ha1⟩ := hU1ne
        obtain ⟨u1, _, hu1eq⟩ := hU1_inl a1 ha1
        have hinl : inl u1 ∈ (ρ ∪ U1).image eSub.symm :=
          Finset.mem_image.mpr ⟨a1, Finset.mem_union_right _ ha1, by rw [← hu1eq, Equiv.symm_apply_apply]⟩
        rcases Finset.mem_insert.mp (hcone1 hinl) with h | h
        · simp at h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
      ·
        have hy0_mem2 : inr y0 ∈ (σ2.filter (· ≤ t2)).image (fun u => inr (i2, some u)) ∪
            (σ2.filter (t2 ≤ ·)).image (inl ∘ id) :=
          hcyl2 (Finset.mem_image.mpr ⟨x0, Finset.mem_insert_of_mem hx0ρ, hy0⟩)
        have hy0_mem1 : inr y0 ∈ (σ1.filter (· ≤ t1)).image (fun u => inr (i1, some u)) ∪
            (σ1.filter (t1 ≤ ·)).image (inl ∘ id) :=
          hcyl1 (Finset.mem_image.mpr ⟨x0, Finset.mem_union_left _ hx0ρ, hy0⟩)
        rcases Finset.mem_union.mp hy0_mem2 with hy2 | hy2
        · obtain ⟨u0, hu0_2, hy0_eq2⟩ := Finset.mem_image.mp hy2
          rcases Finset.mem_union.mp hy0_mem1 with hy1 | hy1
          · obtain ⟨u0', hu0_1, hy0_eq1⟩ := Finset.mem_image.mp hy1
            have hi_eq : i1 = i2 := by
              have h := hy0_eq1.trans hy0_eq2.symm
              exact (Prod.mk.inj (Sum.inr.inj h)).1
            subst hi_eq

            let A : Finset (Fin mJ) := univ.filter fun u => eSub (inr (i1, some u)) ∈ ρ
            have hAne : A.Nonempty := by
              refine ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have h1 : y0 = (i1, some u0) := Sum.inr.inj hy0_eq2.symm
              rw [← h1, ← hy0, Equiv.apply_symm_apply]; exact hx0ρ
            let amax : Fin mJ := A.max' hAne
            have hamaxA : amax ∈ A := Finset.max'_mem A hAne
            have hamax_ρ : eSub (inr (i1, some amax)) ∈ ρ := (Finset.mem_filter.mp hamaxA).2

            obtain ⟨a1, ha1⟩ := hU1ne
            obtain ⟨u1, hu1lt, hu1eq⟩ := hU1_inl a1 ha1
            have hamax_le_t1 : amax ≤ t1 := by
              have hm := hcyl1 (Finset.mem_image.mpr ⟨eSub (inr (i1, some amax)),
                Finset.mem_union_left _ hamax_ρ, Equiv.symm_apply_apply _ _⟩)
              rcases Finset.mem_union.mp hm with h1 | h2
              · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h1
                have : u = amax := Option.some.inj (Prod.mk.inj (Sum.inr.inj heq)).2
                exact this ▸ (Finset.mem_filter.mp hu).2
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
            have ht1_le_u1 : t1 ≤ u1 := by
              have hm := hcyl1 (Finset.mem_image.mpr ⟨a1, Finset.mem_union_right _ ha1,
                by rw [← hu1eq, Equiv.symm_apply_apply]⟩)
              rcases Finset.mem_union.mp hm with h1 | h2
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp at h
              · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
                have : u = u1 := Sum.inl.inj heq
                exact this ▸ (Finset.mem_filter.mp hu).2
            have hamax_lt_k : amax.1 < k := lt_of_le_of_lt (hamax_le_t1.trans ht1_le_u1) hu1lt

            have hamax_2 : amax ∈ σ2 ∧ amax ≤ t2 := by
              have hm := hcyl2 (Finset.mem_image.mpr ⟨eSub (inr (i1, some amax)),
                Finset.mem_insert_of_mem hamax_ρ, Equiv.symm_apply_apply _ _⟩)
              rcases Finset.mem_union.mp hm with h1 | h2
              · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h1
                have : u = amax := Option.some.inj (Prod.mk.inj (Sum.inr.inj heq)).2
                exact this ▸ Finset.mem_filter.mp hu
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h

            refine ⟨{eSub (inl amax)}, Finset.singleton_nonempty _, ?_, ?_⟩
            · intro a ha
              rw [Finset.mem_singleton.mp ha, heSub_inl]; exact hamax_lt_k
            · rw [hSubNext]
              refine mem_ksSimp.mpr ⟨(Finset.insert_nonempty _ _).image _,
                Or.inr ⟨i1, σ2, hσ2, Or.inr ⟨amax, ?_⟩⟩⟩
              intro z hz
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
              rcases Finset.mem_insert.mp hx with rfl | hx'
              ·
                have hq_in2 := hcyl2 (Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_insert_self _ _,
                  by rw [hq_eq, Equiv.symm_apply_apply]⟩)
                rcases Finset.mem_union.mp hq_in2 with h1 | h2
                · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp at h
                · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
                  have huf := Finset.mem_filter.mp hu
                  rw [hq_eq, Equiv.symm_apply_apply]
                  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huf.1, hamax_2.2.trans huf.2⟩, heq⟩)
              · rcases Finset.mem_union.mp hx' with hxρ | hxU
                · have hxm := hcyl2 (Finset.mem_image.mpr ⟨x, Finset.mem_insert_of_mem hxρ, rfl⟩)
                  rcases Finset.mem_union.mp hxm with h1 | h2
                  · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h1
                    have huf := Finset.mem_filter.mp hu
                    have huA : u ∈ A := by
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
                      have : x = eSub (inr (i1, some u)) := by
                        rw [← Equiv.apply_symm_apply eSub x, ← heq]
                      exact this ▸ hxρ
                    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,
                      Finset.mem_filter.mpr ⟨huf.1, Finset.le_max' A u huA⟩, heq⟩)
                  · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
                    have huf := Finset.mem_filter.mp hu
                    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
                      Finset.mem_filter.mpr ⟨huf.1, hamax_2.2.trans huf.2⟩, heq⟩)
                · rw [Finset.mem_singleton.mp hxU, Equiv.symm_apply_apply]
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨amax,
                    Finset.mem_filter.mpr ⟨hamax_2.1, le_rfl⟩, rfl⟩)
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy1; simp at h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy2; simp at h
  ·
    push Not at hnew
    have hρ_inl : ∀ x ∈ ρ, ∃ u : Fin mJ, eSub (inl u) = x := by
      intro x hx
      cases h : eSub.symm x with
      | inl u => exact ⟨u, by rw [← h, Equiv.apply_symm_apply]⟩
      | inr y => exact absurd h (hnew x hx y)

    have hpull_sub : ∀ s : Finset (Fin mJ), s.Nonempty → s.image (eSub ∘ inl) ∈ SubNext → s ∈ SubJ := by
      intro s hsne hsNext
      have hsKs := (hSubNext _).mp hsNext
      have himg : (s.image (eSub ∘ inl)).image eSub.symm = s.image inl := by
        rw [Finset.image_image]; refine Finset.image_congr fun u _ => by simp
      rw [himg] at hsKs
      rcases (mem_ksSimp.mp hsKs).2 with hB | ⟨i, σ, hσ, hcone | ⟨t, hcyl⟩⟩
      · obtain ⟨w, hwJ, hweq⟩ := Finset.mem_image.mp hB
        have : w = s := Finset.image_injective Sum.inl_injective hweq
        exact this ▸ hwJ
      · exfalso
        obtain ⟨u, hu⟩ := hsne
        rcases Finset.mem_insert.mp (hcone (Finset.mem_image_of_mem inl hu)) with h | h
        · simp at h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
      · have hs_sub : s ⊆ σ := by
          intro u hu
          rcases Finset.mem_union.mp (hcyl (Finset.mem_image_of_mem inl hu)) with h1 | h2
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp at h
          · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp h2
            exact (Sum.inl.inj heq) ▸ (Finset.mem_filter.mp hu').1
        exact (hSubJ_simp σ (hS_sub i σ hσ)).2 s hs_sub hsne
    let ρ0 : Finset (Fin mJ) := univ.filter fun u => eSub (inl u) ∈ ρ
    let U0 : Finset (Fin mJ) := univ.filter fun u => eSub (inl u) ∈ U1
    have hρ0_img : ρ0.image (eSub ∘ inl) = ρ := by
      ext x; simp only [Finset.mem_image, ρ0, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx; obtain ⟨u, rfl⟩ := hρ_inl x hx; exact ⟨u, hx, rfl⟩
    have hU0_img : U0.image (eSub ∘ inl) = U1 := by
      ext x; simp only [Finset.mem_image, U0, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx; obtain ⟨u, _, rfl⟩ := hU1_inl x hx; exact ⟨u, hx, rfl⟩
    have hρ0_ne : ρ0.Nonempty := by
      obtain ⟨x, hx⟩ := hρne; rw [← hρ0_img] at hx; obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hx; exact ⟨u, hu⟩
    have hU0_ne : U0.Nonempty := by
      obtain ⟨x, hx⟩ := hU1ne; rw [← hU0_img] at hx; obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hx; exact ⟨u, hu⟩
    have hρ0_gt : ∀ u ∈ ρ0, k < u.1 := by
      intro u hu
      have := hρgt (eSub (inl u)) (Finset.mem_filter.mp hu).2
      rw [heSub_inl u] at this; exact this
    have hU0_lt : ∀ u ∈ U0, u.1 < k := by
      intro u hu
      have := hU1lt (eSub (inl u)) (Finset.mem_filter.mp hu).2
      rw [heSub_inl u] at this; exact this
    have hρ0U0 : ρ0 ∪ U0 ∈ SubJ := by
      refine hpull_sub (ρ0 ∪ U0) (hρ0_ne.mono Finset.subset_union_left) ?_
      rw [Finset.image_union, hρ0_img, hU0_img]; exact hρU1
    have hρ0q : insert ⟨k, by omega⟩ ρ0 ∈ SubJ := by
      refine hpull_sub (insert ⟨k, by omega⟩ ρ0) (Finset.insert_nonempty _ _) ?_
      rw [Finset.image_insert, hρ0_img]
      change insert (eSub (inl ⟨k, by omega⟩)) ρ ∈ SubNext
      rw [← hq_eq]; exact hρq
    obtain ⟨U', hU'ne, hU'lt, hU'mem⟩ := ih k hk ρ0 hρ0_ne hρ0_gt ⟨U0, hU0_ne, hU0_lt, hρ0U0⟩ hρ0q
    refine ⟨U'.image (eSub ∘ inl), hU'ne.image _, ?_, ?_⟩
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      dsimp only [Function.comp_apply]; rw [heSub_inl u]; exact hU'lt u hu
    · rw [hSubNext]
      have heq : (insert ⟨k, by omega⟩ (ρ ∪ U'.image (eSub ∘ inl))).image eSub.symm =
          (insert ⟨k, by omega⟩ (ρ0 ∪ U')).image inl := by
        have h2 : insert ⟨k, by omega⟩ (ρ ∪ U'.image (eSub ∘ inl)) =
            (insert ⟨k, by omega⟩ (ρ0 ∪ U')).image (eSub ∘ inl) := by
          rw [Finset.image_insert, Finset.image_union, hρ0_img, hq_eq]; rfl
        rw [h2, Finset.image_image]
        exact Finset.image_congr fun u _ => by simp
      rw [heq]
      exact mem_ksSimp.mpr ⟨(Finset.insert_nonempty _ _).image _,
        Or.inl (Finset.mem_image_of_mem _ hU'mem)⟩

private def collapsePrefix {m : ℕ} (k : ℕ) (hm : 0 < m) : Fin m → Fin m :=
  fun x => if x.1 < k then ⟨0, hm⟩ else x

private lemma collapsePrefix_succ {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    ∀ x : Fin m,
      mergeVert ⟨0, by omega⟩ ⟨k, hkm⟩ (collapsePrefix k (by omega) x) =
        collapsePrefix (k + 1) (by omega) x := by
  intro x
  dsimp only [mergeVert, collapsePrefix]
  by_cases hx : x.1 < k
  · have hlt1 : x.1 < k + 1 := by omega
    have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨k, hkm⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [hx, hlt1, hne]
  · by_cases hxk : x.1 = k
    · have hlt1 : x.1 < k + 1 := by omega
      have hxeq : x = ⟨k, hkm⟩ := Fin.ext hxk
      simp [hxeq]
    · have hnot1 : ¬ (x.1 < k + 1) := by omega
      have hne : x ≠ ⟨k, hkm⟩ := fun h => hxk (congrArg Fin.val h)
      simp [hx, hnot1, hne]

private lemma P_contract_prefix {m : ℕ} (tLen : ℕ) (htLen : 1 ≤ tLen) (htLe : tLen ≤ m)
    (K : Finset (Finset (Fin m))) (hK : IsSimpComplex K)
    (htree : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen),
      ∃ p : Fin m, p.1 < k ∧ ({p, ⟨k, by omega⟩} : Finset (Fin m)) ∈ K)
    (hlink : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen) (ρ : Finset (Fin m)),
      ρ.Nonempty → (∀ x ∈ ρ, k < x.1) →
      (∃ U : Finset (Fin m), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ ρ ∪ U ∈ K) →
      insert ⟨k, by omega⟩ ρ ∈ K →
      ∃ U : Finset (Fin m), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ insert ⟨k, by omega⟩ (ρ ∪ U) ∈ K)
    (P : Finset (Finset (Fin m)) → Prop)
    (hcol : ∀ {C : Finset (Finset (Fin m))} (σ τ : Finset (Fin m)), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    P K ↔ P (K.image (Finset.image (collapsePrefix tLen (by omega)))) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ tLen →
      (P K ↔ P (K.image (Finset.image (collapsePrefix k (by omega))))) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hkle
      by_cases hk0 : k = 0
      · subst hk0
        have hid : collapsePrefix 1 (by omega : 0 < m) = id := by
          funext x; dsimp only [collapsePrefix, id_eq]
          split_ifs with hx
          · ext; dsimp only; omega
          · rfl
        have hKeq : K.image (Finset.image (collapsePrefix 1 (by omega))) = K := by
          rw [hid]; ext s; simp
        rw [hKeq]
      · have hk1 : 1 ≤ k := by omega
        have hkt : k < tLen := by omega
        have hkm : k < m := by omega
        let Kk := K.image (Finset.image (collapsePrefix k (by omega)))
        have hKk_simp : IsSimpComplex Kk := by
          intro s hs
          obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
          refine ⟨(hK s0 hs0).1.image _, fun t hts ht => ?_⟩
          let t0 := s0.filter fun x => collapsePrefix k (by omega) x ∈ t
          have ht0_img : t0.image (collapsePrefix k (by omega)) = t := by
            ext y; simp only [Finset.mem_image, t0, Finset.mem_filter]
            constructor
            · rintro ⟨x, ⟨_, hxt⟩, rfl⟩; exact hxt
            · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy); exact ⟨x, ⟨hx, hy⟩, rfl⟩
          have ht0_ne : t0.Nonempty := by
            obtain ⟨y, hy⟩ := ht; rw [← ht0_img] at hy
            obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩
          exact Finset.mem_image.mpr ⟨t0, (hK s0 hs0).2 t0 (Finset.filter_subset _ _) ht0_ne, ht0_img⟩
        have hne0k : (⟨0, by omega⟩ : Fin m) ≠ ⟨k, hkm⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hnext : contractEdge Kk ⟨0, by omega⟩ ⟨k, hkm⟩ =
            K.image (Finset.image (collapsePrefix (k + 1) (by omega))) := by
          dsimp only [contractEdge, Kk]
          rw [Finset.image_image]
          refine Finset.image_congr fun s _ => ?_
          dsimp only [Function.comp_apply]
          rw [Finset.image_image]
          exact Finset.image_congr fun x _ => collapsePrefix_succ k hk1 hkm x
        have hP_step : P Kk ↔ P (contractEdge Kk ⟨0, by omega⟩ ⟨k, hkm⟩) := by
          refine P_contractEdge_iff P @hcol hKk_simp hne0k ?_
          intro ρ h0ρ hkρ h0in hkin
          by_cases hρemp : ρ = ∅
          · subst hρemp
            obtain ⟨p, hplt, hpk⟩ := htree k hk1 hkt
            refine Finset.mem_image.mpr ⟨{p, ⟨k, hkm⟩}, hpk, ?_⟩
            ext a; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, collapsePrefix, Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨x, rfl | rfl, rfl⟩
              · left; simp [hplt]
              · right; simp
            · rintro (rfl | rfl)
              · exact ⟨p, Or.inl rfl, by simp [hplt]⟩
              · exact ⟨⟨k, hkm⟩, Or.inr rfl, by simp⟩
          · have hρne : ρ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hρemp

            obtain ⟨s2, hs2K, hs2eq⟩ := Finset.mem_image.mp hkin
            have hρgt : ∀ x ∈ ρ, k < x.1 := by
              intro x hx
              have hx_in : x ∈ s2.image (collapsePrefix k (by omega)) := hs2eq.symm ▸ Finset.mem_insert_of_mem hx
              obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx_in
              by_cases hy : y.1 < k
              · exact absurd (by simpa [collapsePrefix, hy] using hx) h0ρ
              · have he : collapsePrefix k (by omega) y = y := by simp [collapsePrefix, hy]
                rw [he] at hx ⊢
                have hne : y.1 ≠ k := fun h => hkρ ((Fin.ext h : y = ⟨k, hkm⟩) ▸ hx)
                omega
            have hs2_eq_ρk : s2 = insert ⟨k, hkm⟩ ρ := by
              ext x
              constructor
              · intro hxs2
                have himg : collapsePrefix k (by omega) x ∈ insert ⟨k, hkm⟩ ρ :=
                  hs2eq ▸ Finset.mem_image_of_mem _ hxs2
                dsimp only [collapsePrefix] at himg
                split_ifs at himg with hxlt
                · rcases Finset.mem_insert.mp himg with h | h
                  · exact absurd h hne0k
                  · exact absurd h h0ρ
                · exact himg
              · intro hx
                have himg : x ∈ s2.image (collapsePrefix k (by omega)) := hs2eq.symm ▸ hx
                obtain ⟨y, hys2, hyx⟩ := Finset.mem_image.mp himg
                dsimp only [collapsePrefix] at hyx
                split_ifs at hyx with hylt
                · rcases Finset.mem_insert.mp hx with rfl | hxρ
                  · exact absurd hyx hne0k
                  · exact absurd (hyx ▸ hxρ) h0ρ
                · exact hyx ▸ hys2
            have hρkK : insert ⟨k, hkm⟩ ρ ∈ K := hs2_eq_ρk ▸ hs2K
            obtain ⟨s1, hs1K, hs1eq⟩ := Finset.mem_image.mp h0in
            let U1 := s1.filter fun a : Fin m => a.1 < k
            have hU1_lt : ∀ a ∈ U1, a.1 < k := fun a ha => (Finset.mem_filter.mp ha).2
            have hU1_ne : U1.Nonempty := by
              have h0m : (⟨0, by omega⟩ : Fin m) ∈ s1.image (collapsePrefix k (by omega)) :=
                hs1eq.symm ▸ Finset.mem_insert_self _ _
              obtain ⟨a, has1, ha0⟩ := Finset.mem_image.mp h0m
              dsimp only [collapsePrefix] at ha0
              split_ifs at ha0 with halt
              · exact ⟨a, Finset.mem_filter.mpr ⟨has1, halt⟩⟩
              · exfalso; have := congrArg Fin.val ha0; dsimp only at this; omega
            have hs1_eq : s1 = ρ ∪ U1 := by
              ext a
              constructor
              · intro has1
                by_cases halt : a.1 < k
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨has1, halt⟩)
                · have himg : collapsePrefix k (by omega) a ∈ insert ⟨0, by omega⟩ ρ :=
                    hs1eq ▸ Finset.mem_image_of_mem _ has1
                  dsimp only [collapsePrefix] at himg
                  rw [if_neg halt] at himg
                  rcases Finset.mem_insert.mp himg with h | h
                  · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
                  · exact Finset.mem_union_left _ h
              · intro ha
                rcases Finset.mem_union.mp ha with haρ | haU
                · have himg : a ∈ s1.image (collapsePrefix k (by omega)) :=
                    hs1eq.symm ▸ Finset.mem_insert_of_mem haρ
                  obtain ⟨y, hys1, hya⟩ := Finset.mem_image.mp himg
                  dsimp only [collapsePrefix] at hya
                  split_ifs at hya with hylt
                  · exact absurd (hya ▸ haρ) h0ρ
                  · exact hya ▸ hys1
                · exact (Finset.mem_filter.mp haU).1
            obtain ⟨U, hUne, hUlt, hUmem⟩ := hlink k hk1 hkt ρ hρne hρgt ⟨U1, hU1_ne, hU1_lt, hs1_eq ▸ hs1K⟩ hρkK
            refine Finset.mem_image.mpr ⟨insert ⟨k, hkm⟩ (ρ ∪ U), hUmem, ?_⟩
            ext a
            simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨x, rfl | hxρ | hxU, rfl⟩
              · right; left; simp [collapsePrefix]
              · right; right
                have hxgt := hρgt x hxρ
                have hnot : ¬ (x.1 < k) := by omega
                simp [collapsePrefix, hnot, hxρ]
              · left; simp [collapsePrefix, hUlt x hxU]
            · rintro (rfl | rfl | haρ)
              · obtain ⟨u, hu⟩ := hUne
                exact ⟨u, Or.inr (Or.inr hu), by simp [collapsePrefix, hUlt u hu]⟩
              · exact ⟨⟨k, hkm⟩, Or.inl rfl, by simp [collapsePrefix]⟩
              · have hagt := hρgt a haρ
                have hnot : ¬ (a.1 < k) := by omega
                exact ⟨a, Or.inr (Or.inl haρ), by simp [collapsePrefix, hnot]⟩
        rw [hnext] at hP_step
        exact (ih hk1 (by omega)).trans hP_step
  exact hstep tLen htLen le_rfl

private structure QState (mj : ℕ) where
  mX : ℕ
  X : Finset (Finset (Fin mX))
  q : Fin mj → Fin mX

private lemma build_quotient_tower
    (tLen r D : ℕ) (htLen1 : 1 ≤ tLen) (hD3 : 3 ≤ D)
    (Sub1 : Finset (Finset (Fin (tLen + 2 * r))))
    (hSub1_simp : IsSimpComplex Sub1)
    (hSub1_dim1 : ∀ s ∈ Sub1, s.card ≤ 2)
    (hSub1_tree_edge : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen),
      ∃ p : Fin (tLen + 2 * r), p.1 < k ∧ ({p, ⟨k, by omega⟩} : Finset (Fin (tLen + 2 * r))) ∈ Sub1)
    (hSub1_unique_lt : ∀ (y a b : Fin (tLen + 2 * r)),
      a.1 < y.1 → b.1 < y.1 → a.1 < tLen → b.1 < tLen →
      ({a, y} : Finset (Fin (tLen + 2 * r))) ∈ Sub1 →
      ({b, y} : Finset (Fin (tLen + 2 * r))) ∈ Sub1 → a = b)
    (q1 : Fin (tLen + 2 * r) → Fin (1 + 2 * r))
    (hq1_def : ∀ x : Fin (tLen + 2 * r), q1 x = if hx : x.1 < tLen then ⟨0, by omega⟩ else ⟨1 + (x.1 - tLen), by omega⟩)
    (hSub1_W : ∀ s : Finset (Fin (1 + 2 * r)),
      s ∈ Sub1.image (Finset.image q1) ↔
        s.image (baseWEquiv r) ∈ univ.filter fun t : Finset (Option (Fin r × Fin 2)) =>
          t.Nonempty ∧ t.card ≤ 2 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1)
    (M : ℕ → ℕ) (SubF : ∀ j, Finset (Finset (Fin (M j))))
    (e1 : Fin (M 1) ≃ Fin (tLen + 2 * r)) (he1_val : ∀ x, (e1 x).1 = x.1)
    (hSubF1 : ∀ s, s ∈ SubF 1 ↔ s.image e1 ∈ Sub1)
    (rStep : ∀ j, 1 ≤ j ∧ j < D → ℕ)
    (eSubStep : ∀ j (h : 1 ≤ j ∧ j < D), (Fin (M j) ⊕ Fin (rStep j h) × Option (Fin (M j))) ≃ Fin (M (j + 1)))
    (SStep : ∀ j (h : 1 ≤ j ∧ j < D), Fin (rStep j h) → Finset (Finset (Fin (M j))))
    (hStepSpec : ∀ j (h : 1 ≤ j ∧ j < D),
      (∀ u : Fin (M j), (eSubStep j h (inl u)).1 = u.1) ∧
      (∀ i, ∀ σ ∈ SStep j h i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ SStep j h i) ∧ σ ∈ SubF j) ∧
      (∀ s, s ∈ SubF (j + 1) ↔ s.image (eSubStep j h).symm ∈ ksSimp (SubF j) (SStep j h) (fun _ => id)) ∧
      (∃ (ψ : Fin (rStep j h) → Fin (M j) → Option (Fin (j + 1)) → ℝ)
        (hΨ : ∀ i, C(↥{x : Fin (M j) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ SStep j h i, ∀ u, 0 < x u → u ∈ σ},
          ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
        (∀ i, ∀ σ ∈ SStep j h i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧
        (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧
        ∀ i, Bijective (hΨ i))) :
    ∃ (MX : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (MX j)))),
      (∃ e : Fin (MX 1) ≃ Option (Fin r × Fin 2), ∀ s, s ∈ X 1 ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ 2 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, 1 ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (MX j))
        (e' : (Fin (MX j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (MX (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (MX j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P (SubF D) := by
  let qRec : ∀ j : ℕ, QState (M j) := Nat.rec
    ⟨1, ∅, fun _ => ⟨0, Nat.zero_lt_one⟩⟩
    fun j prev =>
      if hj0 : j = 0 then
        let q1' : Fin (M (j + 1)) → Fin (1 + 2 * r) := fun x => q1 (e1 (Fin.cast (by rw [hj0]) x))
        ⟨1 + 2 * r, (SubF (j + 1)).image (Finset.image q1'), q1'⟩
      else if h : 1 ≤ j ∧ j < D then
        let eX := sumOptEquiv prev.mX (rStep j h) (M j)
        let Xnext := (ksSimp prev.X (SStep j h) (fun _ => prev.q)).image (Finset.image eX)
        let qnext : Fin (M (j + 1)) → Fin (prev.mX + rStep j h * (M j + 1)) :=
          fun x => eX (Sum.map prev.q id ((eSubStep j h).symm x))
        ⟨prev.mX + rStep j h * (M j + 1), Xnext, qnext⟩
      else
        ⟨1, ∅, fun _ => ⟨0, Nat.zero_lt_one⟩⟩
  have hInv : ∀ j : ℕ, 1 ≤ j → j ≤ D →
      ∃ _ : tLen ≤ M j,
      IsSimpComplex (SubF j) ∧
      (qRec j).X = (SubF j).image (Finset.image (qRec j).q) ∧
      (∀ x y : Fin (M j), (qRec j).q x = (qRec j).q y ↔ (x.1 < tLen ∧ y.1 < tLen) ∨ x = y) ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen),
        ∃ p : Fin (M j), p.1 < k ∧ ({p, ⟨k, by omega⟩} : Finset (Fin (M j))) ∈ SubF j) ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen) (ρ : Finset (Fin (M j))),
        ρ.Nonempty → (∀ x ∈ ρ, k < x.1) →
        (∃ U : Finset (Fin (M j)), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ ρ ∪ U ∈ SubF j) →
        insert ⟨k, by omega⟩ ρ ∈ SubF j →
        ∃ U : Finset (Fin (M j)), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧
          insert ⟨k, by omega⟩ (ρ ∪ U) ∈ SubF j) := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j ih =>
      intro _ hjD
      by_cases hj0 : j = 0
      · subst hj0
        have hM1 : M 1 = tLen + 2 * r := by
          have := Fintype.card_congr e1; simpa using this
        have htLe1 : tLen ≤ M 1 := by omega
        have htLe1' : tLen ≤ M (0 + 1) := htLe1
        have hSubF1_simp : IsSimpComplex (SubF 1) := by
          intro s hs
          have hs1 := (hSubF1 s).mp hs
          refine ⟨by obtain ⟨x, hx⟩ := (hSub1_simp _ hs1).1; obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx; exact ⟨y, hy⟩,
            fun t hts ht => (hSubF1 t).mpr ((hSub1_simp _ hs1).2 (t.image e1) (Finset.image_subset_image hts) (ht.image _))⟩
        refine ⟨htLe1, hSubF1_simp, rfl, ?_, ?_, ?_⟩
        · intro x y
          change q1 (e1 x) = q1 (e1 y) ↔ (x.1 < tLen ∧ y.1 < tLen) ∨ x = y
          have hx0 := he1_val x
          have hy0 := he1_val y
          rw [hq1_def (e1 x), hq1_def (e1 y)]
          constructor
          · intro h
            split_ifs at h with hx hy hy
            · exact Or.inl ⟨by omega, by omega⟩
            · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
            · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
            · right; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
          · rintro (⟨hx, hy⟩ | rfl)
            · simp [he1_val, hx, hy]
            · rfl
        · intro k hk1 hkt
          obtain ⟨p, hplt, hpSub1⟩ := hSub1_tree_edge k hk1 hkt
          refine ⟨e1.symm p, ?_, (hSubF1 _).mpr ?_⟩
          · have := he1_val (e1.symm p); rw [Equiv.apply_symm_apply] at this; omega
          · rw [Finset.image_insert, Finset.image_singleton, Equiv.apply_symm_apply]
            have hek : e1 ⟨k, by omega⟩ = ⟨k, by omega⟩ := Fin.ext (he1_val ⟨k, by omega⟩)
            rw [hek]; exact hpSub1
        · intro k hk1 hkt ρ hρne hρgt ⟨U1, hU1ne, hU1lt, hρU1⟩ hρq
          exfalso
          have hρq1 : (insert ⟨k, by omega⟩ ρ).image e1 ∈ Sub1 := (hSubF1 _).mp hρq
          have hcard2 : (insert ⟨k, by omega⟩ ρ).card ≤ 2 := by
            rw [← Finset.card_image_of_injective _ e1.injective]; exact hSub1_dim1 _ hρq1
          have hknρ : (⟨k, by omega⟩ : Fin (M 1)) ∉ ρ := fun h => lt_irrefl k (hρgt _ h)
          rw [Finset.card_insert_of_notMem hknρ] at hcard2
          have hρcard1 : ρ.card = 1 := by
            have := Finset.card_pos.mpr hρne; omega
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hρcard1
          have hygt : k < y.1 := hρgt y (Finset.mem_singleton_self y)
          obtain ⟨a, haU1⟩ := hU1ne
          have halt : a.1 < k := hU1lt a haU1
          have hya_sub : ({a, y} : Finset (Fin (M 1))) ⊆ {y} ∪ U1 := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | h
            · exact Finset.mem_union_right _ haU1
            · exact Finset.mem_union_left _ h
          have hya_mem : ({a, y} : Finset (Fin (M 1))) ∈ SubF 1 :=
            (hSubF1_simp _ hρU1).2 _ hya_sub (Finset.insert_nonempty _ _)
          have hya1 : ({e1 a, e1 y} : Finset (Fin (tLen + 2 * r))) ∈ Sub1 := by
            have := (hSubF1 _).mp hya_mem
            rwa [Finset.image_insert, Finset.image_singleton] at this
          have hyk1 : ({e1 ⟨k, by omega⟩, e1 y} : Finset (Fin (tLen + 2 * r))) ∈ Sub1 := by
            rwa [Finset.image_insert, Finset.image_singleton] at hρq1
          have heq := hSub1_unique_lt (e1 y) (e1 a) (e1 ⟨k, by omega⟩)
            (by rw [he1_val, he1_val]; omega) (by rw [he1_val, he1_val]; omega)
            (by rw [he1_val]; omega) (by rw [he1_val]; omega) hya1 hyk1
          have : a = ⟨k, by omega⟩ := e1.injective heq
          rw [this] at halt; exact lt_irrefl k halt
      · have hj1 : 1 ≤ j := by omega
        have hjlt : j < D := by omega
        have hpair : 1 ≤ j ∧ j < D := ⟨hj1, hjlt⟩
        obtain ⟨htLeJ, hSubFJ_simp, hXJ_eq, hqJ_iff, htreeJ, hlinkJ⟩ := ih hj1 (by omega)
        obtain ⟨heSub_inl, hS_spec, hSubFnext, _⟩ := hStepSpec j hpair
        have hM_le : M j ≤ M (j + 1) := by
          by_contra hlt; push Not at hlt
          have h1 : (eSubStep j hpair (inl ⟨M (j + 1), hlt⟩)).1 = M (j + 1) := heSub_inl ⟨M (j + 1), hlt⟩
          have h2 := (eSubStep j hpair (inl ⟨M (j + 1), hlt⟩)).2
          omega
        have htLeNext : tLen ≤ M (j + 1) := le_trans htLeJ hM_le
        have hSubFnext_simp : IsSimpComplex (SubF (j + 1)) := by
          intro s hs
          have hks := isSimpComplex_ksSimp hSubFJ_simp (S := SStep j hpair) (f := fun _ => id)
          have hs' := (hSubFnext s).mp hs
          refine ⟨by obtain ⟨x, hx⟩ := (hks _ hs').1; obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx; exact ⟨y, hy⟩,
            fun t hts ht => (hSubFnext t).mpr ((hks _ hs').2 (t.image (eSubStep j hpair).symm)
              (Finset.image_subset_image hts) (ht.image _))⟩
        have hqRec_step : qRec (j + 1) =
            ⟨(qRec j).mX + rStep j hpair * (M j + 1),
             (ksSimp (qRec j).X (SStep j hpair) (fun _ => (qRec j).q)).image
               (Finset.image (sumOptEquiv (qRec j).mX (rStep j hpair) (M j))),
             fun x => sumOptEquiv (qRec j).mX (rStep j hpair) (M j)
               (Sum.map (qRec j).q id ((eSubStep j hpair).symm x))⟩ := by
          change (if hj0' : j = 0 then _ else if h' : 1 ≤ j ∧ j < D then _ else _) = _
          rw [dif_neg hj0, dif_pos hpair]
        refine ⟨htLeNext, hSubFnext_simp, ?_, ?_, ?_, ?_⟩
        · rw [hqRec_step]; dsimp only
          ext t
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨s, hsKs, rfl⟩
            have hs' := mem_ksSimp.mp hsKs
            have hlift : ∃ s0 : Finset (Fin (M j) ⊕ Fin (rStep j hpair) × Option (Fin (M j))),
                s0 ∈ ksSimp (SubF j) (SStep j hpair) (fun _ => id) ∧
                s0.image (Sum.map (qRec j).q id) = s := by
              rcases hs'.2 with hXin | ⟨i, σ, hσ, hcone | ⟨k, hcyl⟩⟩
              · obtain ⟨w, hwX, rfl⟩ := Finset.mem_image.mp hXin
                rw [hXJ_eq] at hwX
                obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hwX
                refine ⟨w0.image inl, mem_ksSimp.mpr ⟨(hSubFJ_simp w0 hw0).1.image _,
                  Or.inl (Finset.mem_image_of_mem _ hw0)⟩, ?_⟩
                rw [Finset.image_image, Finset.image_image]; rfl
              · have h1 : s ⊆ (insert (inr (i, none)) (σ.image fun u => inr (i, some u)) :
                    Finset (Fin (M j) ⊕ Fin (rStep j hpair) × Option (Fin (M j)))).image
                      (Sum.map (qRec j).q id) := by
                  rw [Finset.image_insert, Finset.image_image]; exact hcone
                obtain ⟨s0, hs0sub, hs0img⟩ := Finset.subset_image_iff.mp h1
                have hne : s0.Nonempty := by
                  have := hs'.1; rw [← hs0img] at this; exact Finset.image_nonempty.mp this
                exact ⟨s0, mem_ksSimp.mpr ⟨hne, Or.inr ⟨i, σ, hσ, Or.inl hs0sub⟩⟩, hs0img⟩
              · have h1 : s ⊆ ((σ.filter (· ≤ k)).image (fun u => inr (i, some u)) ∪
                    (σ.filter (k ≤ ·)).image (inl ∘ id) :
                    Finset (Fin (M j) ⊕ Fin (rStep j hpair) × Option (Fin (M j)))).image
                      (Sum.map (qRec j).q id) := by
                  rw [Finset.image_union, Finset.image_image, Finset.image_image]; exact hcyl
                obtain ⟨s0, hs0sub, hs0img⟩ := Finset.subset_image_iff.mp h1
                have hne : s0.Nonempty := by
                  have := hs'.1; rw [← hs0img] at this; exact Finset.image_nonempty.mp this
                exact ⟨s0, mem_ksSimp.mpr ⟨hne, Or.inr ⟨i, σ, hσ, Or.inr ⟨k, hs0sub⟩⟩⟩, hs0img⟩
            obtain ⟨s0, hs0Ks, hs0img⟩ := hlift
            refine ⟨s0.image (eSubStep j hpair), (hSubFnext _).mpr ?_, ?_⟩
            · have himg : (s0.image (eSubStep j hpair)).image (eSubStep j hpair).symm = s0 := by
                rw [Finset.image_image]; simp
              rw [himg]; exact hs0Ks
            · rw [Finset.image_image, ← hs0img, Finset.image_image]
              exact Finset.image_congr fun x _ => by simp
          · rintro ⟨s0, hs0, rfl⟩
            have hs0Ks := (hSubFnext s0).mp hs0
            have hs0' := mem_ksSimp.mp hs0Ks
            refine ⟨(s0.image (eSubStep j hpair).symm).image (Sum.map (qRec j).q id), ?_, ?_⟩
            · refine mem_ksSimp.mpr ⟨hs0'.1.image _, ?_⟩
              rcases hs0'.2 with hBin | ⟨i, σ, hσ, hcone | ⟨k, hcyl⟩⟩
              · left
                obtain ⟨w, hwJ, hwimg⟩ := Finset.mem_image.mp hBin
                rw [← hwimg, Finset.image_image]
                refine Finset.mem_image.mpr ⟨w.image (qRec j).q, ?_, ?_⟩
                · rw [hXJ_eq]; exact Finset.mem_image_of_mem _ hwJ
                · rw [Finset.image_image]; rfl
              · right
                refine ⟨i, σ, hσ, Or.inl ?_⟩
                intro z hz
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
                rcases Finset.mem_insert.mp (hcone hx) with rfl | hx'
                · exact Finset.mem_insert_self _ _
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
                  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
              · right
                refine ⟨i, σ, hσ, Or.inr ⟨k, ?_⟩⟩
                intro z hz
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
                rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
            · rw [Finset.image_image, Finset.image_image]; rfl
        · intro x y
          rw [hqRec_step]; dsimp only
          rw [(sumOptEquiv (qRec j).mX (rStep j hpair) (M j)).injective.eq_iff]
          cases hx : (eSubStep j hpair).symm x with
          | inl ux =>
            have hxv : x.1 = ux.1 := by
              have h1 : x = eSubStep j hpair (inl ux) := by rw [← hx, Equiv.apply_symm_apply]
              rw [h1, heSub_inl]
            cases hy : (eSubStep j hpair).symm y with
            | inl uy =>
              have hyv : y.1 = uy.1 := by
                have h1 : y = eSubStep j hpair (inl uy) := by rw [← hy, Equiv.apply_symm_apply]
                rw [h1, heSub_inl]
              simp only [Sum.map_inl, Sum.inl.injEq, hqJ_iff, hxv, hyv]
              constructor
              · rintro (h | rfl)
                · exact Or.inl h
                · right; exact (eSubStep j hpair).symm.injective (hx.trans hy.symm)
              · rintro (h | rfl)
                · exact Or.inl h
                · right; exact Sum.inl.inj (hx.symm.trans hy)
            | inr ry =>
              have hyv : M j ≤ y.1 := by
                by_contra hlt; push Not at hlt
                have h1 : eSubStep j hpair (inl ⟨y.1, hlt⟩) = y := Fin.ext (heSub_inl ⟨y.1, hlt⟩)
                have := congrArg (eSubStep j hpair).symm h1
                rw [Equiv.symm_apply_apply, hy] at this; simp at this
              simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, false_iff, not_or, not_and, not_lt]
              exact ⟨fun _ => le_trans htLeJ hyv, fun hxy => by subst hxy; exact absurd (hx.symm.trans hy) (by simp)⟩
          | inr rx =>
            have hxv : M j ≤ x.1 := by
              by_contra hlt; push Not at hlt
              have h1 : eSubStep j hpair (inl ⟨x.1, hlt⟩) = x := Fin.ext (heSub_inl ⟨x.1, hlt⟩)
              have := congrArg (eSubStep j hpair).symm h1
              rw [Equiv.symm_apply_apply, hx] at this; simp at this
            cases hy : (eSubStep j hpair).symm y with
            | inl uy =>
              simp only [Sum.map_inr, Sum.map_inl, reduceCtorEq, false_iff, not_or, not_and, not_lt]
              exact ⟨fun hlt => absurd hlt (not_lt_of_ge (le_trans htLeJ hxv)),
                fun hxy => by subst hxy; exact absurd (hx.symm.trans hy) (by simp)⟩
            | inr ry =>
              simp only [Sum.map_inr, id_eq, Sum.inr.injEq]
              constructor
              · intro h; right; exact (eSubStep j hpair).symm.injective (hx.trans (h ▸ hy.symm))
              · rintro (⟨hlt, _⟩ | rfl)
                · exact absurd hlt (not_lt_of_ge (le_trans htLeJ hxv))
                · exact Sum.inr.inj (hx.symm.trans hy)
        · intro k hk1 hkt
          obtain ⟨p, hplt, hpk⟩ := htreeJ k hk1 hkt
          refine ⟨eSubStep j hpair (inl p), by rw [heSub_inl]; exact hplt, (hSubFnext _).mpr ?_⟩
          have hk_eq : (⟨k, by omega⟩ : Fin (M (j + 1))) = eSubStep j hpair (inl ⟨k, by omega⟩) :=
            Fin.ext (heSub_inl ⟨k, by omega⟩).symm
          rw [hk_eq, Finset.image_insert, Finset.image_singleton, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          refine mem_ksSimp.mpr ⟨Finset.insert_nonempty _ _, Or.inl ?_⟩
          refine Finset.mem_image.mpr ⟨{p, ⟨k, by omega⟩}, hpk, ?_⟩
          rw [Finset.image_insert, Finset.image_singleton]
        · intro k hk1 hkt ρ hρne hρgt hU1 hρq
          exact link_step_ksSimp htLeJ hM_le (SubF j) hSubFJ_simp (SubF (j + 1)) (SStep j hpair)
            (eSubStep j hpair) heSub_inl (fun i σ hσ => (hS_spec i σ hσ).2.2) hSubFnext
            (fun k' hk' => by
              by_cases hk'0 : k' = 0
              · intro ρ' _ _ ⟨U', hU'ne, hU'lt, _⟩ _
                obtain ⟨a, ha⟩ := hU'ne; have := hU'lt a ha; omega
              · exact hlinkJ k' (by omega) hk')
            k hkt ρ hρne hρgt hU1 hρq
  refine ⟨fun j => (qRec j).mX, fun j => (qRec j).X, ?_, ?_, ?_⟩
  · have hqRec_one : qRec 1 = ⟨1 + 2 * r, (SubF 1).image (Finset.image fun x => q1 (e1 x)), fun x => q1 (e1 x)⟩ := by
      change (if hj0' : 0 = 0 then _ else if h' : 1 ≤ 0 ∧ 0 < D then _ else _) = _
      rw [dif_pos rfl]
      rfl
    have hX1_eq : (SubF 1).image (Finset.image fun x => q1 (e1 x)) = Sub1.image (Finset.image q1) := by
      ext t; simp only [Finset.mem_image]
      constructor
      · rintro ⟨s0, hs0, rfl⟩
        refine ⟨s0.image e1, (hSubF1 s0).mp hs0, ?_⟩
        rw [Finset.image_image]; rfl
      · rintro ⟨s1, hs1, rfl⟩
        refine ⟨s1.image e1.symm, (hSubF1 _).mpr ?_, ?_⟩
        · have : (s1.image e1.symm).image e1 = s1 := by rw [Finset.image_image]; simp
          rw [this]; exact hs1
        · rw [Finset.image_image]
          exact Finset.image_congr fun x _ => by simp
    have hb : ∃ e : Fin (qRec 1).mX ≃ Option (Fin r × Fin 2), ∀ s : Finset (Fin (qRec 1).mX),
        s ∈ (qRec 1).X ↔ s.image e ∈ univ.filter fun t : Finset (Option (Fin r × Fin 2)) =>
          t.Nonempty ∧ t.card ≤ 2 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1 := by
      rw [hqRec_one]
      refine ⟨baseWEquiv r, fun s => ?_⟩
      dsimp only
      rw [hX1_eq]
      exact hSub1_W s
    exact hb
  · intro j hj1 hjD
    have hpair : 1 ≤ j ∧ j < D := ⟨hj1, hjD⟩
    have hj0 : j ≠ 0 := by omega
    obtain ⟨_, hS_spec, _, hPL⟩ := hStepSpec j hpair
    obtain ⟨_, _, hXJ_eq, _⟩ := hInv j hj1 (by omega)
    let eX := sumOptEquiv (qRec j).mX (rStep j hpair) (M j)
    have hqRec_step : qRec (j + 1) =
        ⟨(qRec j).mX + rStep j hpair * (M j + 1),
         (ksSimp (qRec j).X (SStep j hpair) (fun _ => (qRec j).q)).image (Finset.image eX),
         fun x => eX (Sum.map (qRec j).q id ((eSubStep j hpair).symm x))⟩ := by
      change (if hj0' : j = 0 then _ else if h' : 1 ≤ j ∧ j < D then _ else _) = _
      rw [dif_neg hj0, dif_pos hpair]
    have hstepEx : ∃ e' : (Fin (qRec j).mX ⊕ Fin (rStep j hpair) × Option (Fin (M j))) ≃ Fin (qRec (j + 1)).mX,
        ∀ s, s ∈ (qRec (j + 1)).X ↔
          s.image e'.symm ∈ ksSimp (qRec j).X (SStep j hpair) (fun _ => (qRec j).q) := by
      rw [hqRec_step]
      refine ⟨eX, fun s => ?_⟩
      dsimp only
      constructor
      · intro hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        have : (t.image eX).image eX.symm = t := by rw [Finset.image_image]; simp
        rw [this]; exact ht
      · intro hs
        refine Finset.mem_image.mpr ⟨s.image eX.symm, hs, ?_⟩
        rw [Finset.image_image]; simp
    obtain ⟨e', he'⟩ := hstepEx
    refine ⟨rStep j hpair, M j, SStep j hpair, fun _ => (qRec j).q, e', ?_, hPL, he'⟩
    intro i σ hσ
    have hs := hS_spec i σ hσ
    refine ⟨hs.1, hs.2.1, ?_⟩
    have h1 := Finset.mem_image_of_mem (Finset.image (qRec j).q) hs.2.2
    rw [← hXJ_eq] at h1
    exact h1
  · intro P hiso hcol hPXD
    obtain ⟨htLeD, hSubFD_simp, hXD_eq, hqD_iff, htreeD, hlinkD⟩ := hInv D (by omega) le_rfl
    have hcolD : ∀ {C : Finset (Finset (Fin (M D)))} (σ τ : Finset (Fin (M D))), IsSimpComplex C →
        σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
        (P C ↔ P ((C.erase σ).erase τ)) := fun {C} σ τ hC h2 h3 h4 h5 h6 => by
      convert hcol (C := C) σ τ hC h2 h3 h4 h5 h6
    have hP_pref := P_contract_prefix tLen htLen1 htLeD (SubF D) hSubFD_simp htreeD hlinkD (P (Z := Fin (M D))) @hcolD
    let Kcol := (SubF D).image (Finset.image (collapsePrefix tLen (by omega)))
    have hq_comp : ∀ x : Fin (M D), (qRec D).q (collapsePrefix tLen (by omega) x) = (qRec D).q x := by
      intro x
      dsimp only [collapsePrefix]
      split_ifs with hx
      · exact (hqD_iff _ _).mpr (Or.inl ⟨by change 0 < tLen; omega, hx⟩)
      · rfl
    have hq_inj_on : ∀ a b : Fin (M D), (a.1 = 0 ∨ tLen ≤ a.1) → (b.1 = 0 ∨ tLen ≤ b.1) →
        (qRec D).q a = (qRec D).q b → a = b := by
      intro a b ha hb heq
      rcases (hqD_iff a b).mp heq with ⟨halt, hblt⟩ | hab
      · rcases ha with ha0 | hage
        · rcases hb with hb0 | hbge
          · exact Fin.ext (ha0.trans hb0.symm)
          · omega
        · omega
      · exact hab
    have hmap : ∀ s ∈ Kcol, s.image (qRec D).q ∈ (qRec D).X := by
      intro s hs
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
      rw [hXD_eq, Finset.image_image]
      refine Finset.mem_image.mpr ⟨s0, hs0, Finset.image_congr fun x _ => (hq_comp x).symm⟩
    have hsurj : ∀ t ∈ (qRec D).X, ∃ s ∈ Kcol, s.image (qRec D).q = t := by
      intro t ht
      rw [hXD_eq] at ht
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp ht
      refine ⟨s0.image (collapsePrefix tLen (by omega)), Finset.mem_image_of_mem _ hs0, ?_⟩
      rw [Finset.image_image]
      exact Finset.image_congr fun x _ => hq_comp x
    have hinj_sub : ∀ s1 ∈ Kcol, ∀ s2 ∈ Kcol, s1.image (qRec D).q ⊆ s2.image (qRec D).q → s1 ⊆ s2 := by
      intro s1 hs1 s2 hs2 hsub x hx1
      have hok : ∀ s ∈ Kcol, ∀ z ∈ s, z.1 = 0 ∨ tLen ≤ z.1 := by
        intro s hs z hz
        obtain ⟨s0, _, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
        dsimp only [collapsePrefix]; split_ifs with hw
        · exact Or.inl rfl
        · exact Or.inr (by omega)
      have hx2 := hsub (Finset.mem_image_of_mem (qRec D).q hx1)
      obtain ⟨y, hy2, hyx⟩ := Finset.mem_image.mp hx2
      have : y = x := hq_inj_on y x (hok s2 hs2 y hy2) (hok s1 hs1 x hx1) hyx
      exact this ▸ hy2
    have hbij_face : Function.Bijective (fun a : {s : Finset (Fin (M D)) // s ∈ Kcol} =>
        (⟨a.1.image (qRec D).q, hmap a.1 a.2⟩ : {t : Finset (Fin (qRec D).mX) // t ∈ (qRec D).X})) := by
      constructor
      · intro a b hab
        have heq : a.1.image (qRec D).q = b.1.image (qRec D).q := congrArg Subtype.val hab
        exact Subtype.ext (Finset.Subset.antisymm (hinj_sub a.1 a.2 b.1 b.2 (heq ▸ Finset.Subset.rfl))
          (hinj_sub b.1 b.2 a.1 a.2 (heq.symm ▸ Finset.Subset.rfl)))
      · rintro ⟨t, ht⟩
        obtain ⟨s, hs, rfl⟩ := hsurj t ht
        exact ⟨⟨s, hs⟩, rfl⟩
    let eFace := Equiv.ofBijective _ hbij_face
    have heFace : ∀ a b : {t : Finset (Fin (qRec D).mX) // t ∈ (qRec D).X},
        a.1 ⊆ b.1 ↔ (eFace.symm a).1 ⊆ (eFace.symm b).1 := by
      intro a b
      have ha : (eFace.symm a).1.image (qRec D).q = a.1 := congrArg Subtype.val (eFace.apply_symm_apply a)
      have hb : (eFace.symm b).1.image (qRec D).q = b.1 := congrArg Subtype.val (eFace.apply_symm_apply b)
      constructor
      · intro h; exact hinj_sub _ (eFace.symm a).2 _ (eFace.symm b).2 (ha ▸ hb ▸ h)
      · intro h; rw [← ha, ← hb]; exact Finset.image_subset_image h
    exact hP_pref.mpr (hiso eFace.symm heFace hPXD)

set_option maxHeartbeats 1000000 in
private lemma stepSpec_of_cells
    {N m1 D : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {Sub1 : Finset (Finset (Fin m1))} (hSub1_simp : IsSimpComplex Sub1)
    {M : ℕ → ℕ} {subCell : ∀ j, Finset (Fin N) → Finset (Finset (Fin (M j)))}
    {e1 : Fin (M 1) ≃ Fin m1}
    (SubF : ∀ j, Finset (Finset (Fin (M j))))
    (hSubF_def : ∀ j, SubF j = (F.filter fun σ => σ.card ≤ j + 1).biUnion (subCell j))
    (hSubF1 : ∀ s, s ∈ SubF 1 ↔ s.image e1 ∈ Sub1)
    (hSteps : ∀ j, 1 ≤ j → j < D → ∃ (r' : ℕ) (eC : Fin r' ≃ F.filter (·.card = j + 2))
      (eS : (Fin (M j) ⊕ Fin r' × Option (Fin (M j))) ≃ Fin (M (j + 1))),
      let S i := ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (subCell j)
      let cc i := univ.filter fun s : Finset _ => s.Nonempty ∧
        (s ∈ (S i).image (image inl) ∨ ∃ σ ∈ S i, let g u := inr (i, some u)
          s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)
      let B := {x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
      let R i := {x : Fin (M j) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
      (∀ u, (eS (inl u)).1 = u.1) ∧ (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧
      (∀ σ ∈ F, σ.card ≤ j + 1 → subCell (j + 1) σ = (subCell j σ).image (image (eS ∘ inl))) ∧
      (∀ i, subCell (j + 1) (eC i).1 = (cc i).image (image eS)) ∧
      ∃ (ψ : Fin r' → Fin (M j) → Option (Fin (j + 1)) → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
        (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) :
    let rStep : ∀ j, 1 ≤ j ∧ j < D → ℕ := fun j h => Classical.choose (hSteps j h.1 h.2)
    let eCellStep : ∀ j (h : 1 ≤ j ∧ j < D), Fin (rStep j h) ≃ F.filter (fun σ => σ.card = j + 2) :=
      fun j h => Classical.choose (Classical.choose_spec (hSteps j h.1 h.2))
    let eSubStep : ∀ j (h : 1 ≤ j ∧ j < D),
        (Fin (M j) ⊕ Fin (rStep j h) × Option (Fin (M j))) ≃ Fin (M (j + 1)) :=
      fun j h => Classical.choose (Classical.choose_spec (Classical.choose_spec (hSteps j h.1 h.2)))
    let SStep : ∀ j (h : 1 ≤ j ∧ j < D), Fin (rStep j h) → Finset (Finset (Fin (M j))) :=
      fun j h i => (((eCellStep j h i).1).powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (subCell j)
    ∀ j (h : 1 ≤ j ∧ j < D),
      (∀ u : Fin (M j), (eSubStep j h (inl u)).1 = u.1) ∧
      (∀ i, ∀ σ ∈ SStep j h i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ SStep j h i) ∧ σ ∈ SubF j) ∧
      (∀ s, s ∈ SubF (j + 1) ↔ s.image (eSubStep j h).symm ∈ ksSimp (SubF j) (SStep j h) (fun _ => id)) ∧
      (∃ (ψ : Fin (rStep j h) → Fin (M j) → Option (Fin (j + 1)) → ℝ)
        (hΨ : ∀ i, C(↥{x : Fin (M j) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ SStep j h i, ∀ u, 0 < x u → u ∈ σ},
          ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
        (∀ i, ∀ σ ∈ SStep j h i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧
        (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧
        ∀ i, Bijective (hΨ i)) := by
  intro rStep eCellStep eSubStep SStep
  have hSubF_ne : ∀ j : ℕ, 1 ≤ j → j ≤ D → ∀ s ∈ SubF j, s.Nonempty := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j ih =>
      intro _ hjD s hs
      by_cases hj0 : j = 0
      · subst hj0
        have hs1 := (hSubF1 s).mp hs
        obtain ⟨x, hx⟩ := (hSub1_simp _ hs1).1
        obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx
        exact ⟨y, hy⟩
      · have hj1 : 1 ≤ j := by omega
        have hjlt : j < D := by omega
        have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hSteps j hj1 hjlt)))
        dsimp only at hsp
        rw [hSubF_def (j + 1)] at hs
        obtain ⟨σ, hσfilt, hsσ⟩ := Finset.mem_biUnion.mp hs
        have hσ' := Finset.mem_filter.mp hσfilt
        by_cases hle : σ.card ≤ j + 1
        · rw [hsp.2.2.1 σ hσ'.1 hle] at hsσ
          obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hsσ
          have hs0_in : s0 ∈ SubF j := by
            rw [hSubF_def j]; exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ'.1, hle⟩, hs0⟩
          exact (ih hj1 (by omega) s0 hs0_in).image _
        · have heq : σ.card = j + 2 := by omega
          let i := (eCellStep j ⟨hj1, hjlt⟩).symm ⟨σ, Finset.mem_filter.mpr ⟨hσ'.1, heq⟩⟩
          have hi_eq : (eCellStep j ⟨hj1, hjlt⟩ i).1 = σ :=
            congrArg Subtype.val ((eCellStep j ⟨hj1, hjlt⟩).apply_symm_apply _)
          rw [← hi_eq, hsp.2.2.2.1 i] at hsσ
          obtain ⟨t, htcc, rfl⟩ := Finset.mem_image.mp hsσ
          exact (Finset.mem_filter.mp htcc).2.1.image _
  intro j h
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hSteps j h.1 h.2)))
  dsimp only at hsp
  have hS_sub : ∀ i, ∀ s ∈ SStep j h i, s ∈ SubF j := by
    intro i s hs
    obtain ⟨τ, hτfilt, hsτ⟩ := Finset.mem_biUnion.mp hs
    have hτ' := Finset.mem_filter.mp hτfilt
    have hσF : (eCellStep j h i).1 ∈ F := (Finset.mem_filter.mp (eCellStep j h i).2).1
    have hτF : τ ∈ F := (hF _ hσF).2 τ (Finset.mem_powerset.mp hτ'.1) hτ'.2.1
    rw [hSubF_def j]
    exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτF, hτ'.2.2⟩, hsτ⟩
  refine ⟨hsp.1, fun i σ hσ => ⟨(hsp.2.1 i σ hσ).1, (hsp.2.1 i σ hσ).2, hS_sub i σ hσ⟩, ?_, hsp.2.2.2.2⟩
  intro s
  have hle_split : ∀ σ ∈ F, σ.card ≤ j + 2 ↔ σ.card ≤ j + 1 ∨ σ.card = j + 2 := fun _ _ => by omega
  constructor
  · intro hs
    rw [hSubF_def (j + 1)] at hs
    obtain ⟨σ, hσfilt, hsσ⟩ := Finset.mem_biUnion.mp hs
    have hσ' := Finset.mem_filter.mp hσfilt
    rcases (hle_split σ hσ'.1).mp hσ'.2 with hle | heq
    · rw [hsp.2.2.1 σ hσ'.1 hle] at hsσ
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hsσ
      have hs0_SubF : s0 ∈ SubF j := by
        rw [hSubF_def j]; exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ'.1, hle⟩, hs0⟩
      have himg : (s0.image (eSubStep j h ∘ inl)).image (eSubStep j h).symm = s0.image inl := by
        rw [Finset.image_image]; exact Finset.image_congr fun u _ => by simp
      rw [himg]
      have hs0ne : s0.Nonempty := hSubF_ne j h.1 (by omega) s0 hs0_SubF
      exact mem_ksSimp.mpr ⟨hs0ne.image _, Or.inl (Finset.mem_image_of_mem _ hs0_SubF)⟩
    · let i := (eCellStep j h).symm ⟨σ, Finset.mem_filter.mpr ⟨hσ'.1, heq⟩⟩
      have hi_eq : (eCellStep j h i).1 = σ := congrArg Subtype.val ((eCellStep j h).apply_symm_apply _)
      rw [← hi_eq, hsp.2.2.2.1 i] at hsσ
      obtain ⟨t, htcc, rfl⟩ := Finset.mem_image.mp hsσ
      have himg : (t.image (eSubStep j h)).image (eSubStep j h).symm = t := by rw [Finset.image_image]; simp
      rw [himg]
      have ht' := (Finset.mem_filter.mp htcc).2
      refine mem_ksSimp.mpr ⟨ht'.1, ?_⟩
      rcases ht'.2 with hSin | hrest
      · left
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hSin
        exact Finset.mem_image_of_mem _ (hS_sub i w hwS)
      · exact Or.inr ⟨i, hrest⟩
  · intro hsKs
    have hs' := mem_ksSimp.mp hsKs
    rw [hSubF_def (j + 1)]
    rcases hs'.2 with hSubin | ⟨i, σ, hσS, hrest⟩
    · obtain ⟨w, hwSub, hwimg⟩ := Finset.mem_image.mp hSubin
      rw [hSubF_def j] at hwSub
      obtain ⟨τ, hτfilt, hwτ⟩ := Finset.mem_biUnion.mp hwSub
      have hτ' := Finset.mem_filter.mp hτfilt
      refine Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ'.1, by omega⟩, ?_⟩
      rw [hsp.2.2.1 τ hτ'.1 hτ'.2]
      refine Finset.mem_image.mpr ⟨w, hwτ, ?_⟩
      have h1 : s = (s.image (eSubStep j h).symm).image (eSubStep j h) := (image_symm_image' _ _).symm
      exact Finset.image_image.symm.trans ((congrArg (Finset.image (eSubStep j h)) hwimg).trans h1.symm)
    · have hσF : (eCellStep j h i).1 ∈ F := (Finset.mem_filter.mp (eCellStep j h i).2).1
      have hσc : (eCellStep j h i).1.card = j + 2 := (Finset.mem_filter.mp (eCellStep j h i).2).2
      refine Finset.mem_biUnion.mpr ⟨(eCellStep j h i).1, Finset.mem_filter.mpr ⟨hσF, by omega⟩, ?_⟩
      rw [hsp.2.2.2.1 i]
      refine Finset.mem_image.mpr ⟨s.image (eSubStep j h).symm, ?_, image_symm_image' _ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'.1, Or.inr ⟨σ, hσS, hrest⟩⟩

private def Claim1 : Prop :=
  ∀ N (F : Finset (Finset (Fin N))), (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
  ∀ m1 (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1),
  let dom : Fin N ⊕ Finset (Fin N) × Fin 2 → Prop | inl v => ({v} : Finset _) ∈ F | inr (e, _) => e ∈ F ∧ e.card = 2
  (∀ x y, dom x → dom y → φ x = φ y → x = y) →
  let c1 (σ : Finset (Fin N)) : Finset (Finset (Fin m1)) :=
    if h1 : σ.Nonempty ∧ σ.card = 1 then {{φ (inl (σ.min' h1.1))}}
    else if h2 : σ.Nonempty ∧ σ.card = 2 then
      let a := φ (inl (σ.min' h2.1)); let b := φ (inr (σ, 0)); let c := φ (inr (σ, 1)); let d := φ (inl (σ.max' h2.1))
      {{a}, {b}, {c}, {d}, {a, b}, {b, c}, {c, d}} else ∅
  ∃ (M : ℕ → ℕ) (C : ∀ j, Finset (Fin N) → Finset (Finset (Fin (M j)))),
  (∃ e1 : Fin (M 1) ≃ Fin m1, (∀ x, (e1 x).1 = x.1) ∧ ∀ σ s, s ∈ C 1 σ ↔ s.image e1 ∈ c1 σ) ∧
  ∀ j, 1 ≤ j → j < max 3 N → ∃ (r' : ℕ) (eC : Fin r' ≃ F.filter (·.card = j + 2))
    (eS : (Fin (M j) ⊕ Fin r' × Option (Fin (M j))) ≃ Fin (M (j + 1))),
  let S i := ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (C j)
  let cc i := univ.filter fun s : Finset _ => s.Nonempty ∧
    (s ∈ (S i).image (image inl) ∨ ∃ σ ∈ S i, let g u := inr (i, some u)
      s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)
  let B := {x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let R i := {x : Fin (M j) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
  (∀ u, (eS (inl u)).1 = u.1) ∧ (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧
  (∀ σ ∈ F, σ.card ≤ j + 1 → C (j + 1) σ = (C j σ).image (image (eS ∘ inl))) ∧
  (∀ i, C (j + 1) (eC i).1 = (cc i).image (image eS)) ∧
  ∃ (ψ : Fin r' → Fin (M j) → Option (Fin (j + 1)) → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
    (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)

private def Claim2 : Prop :=
  let ic {Z : Type} (A : Finset (Finset Z)) := ∀ s ∈ A, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ A
  ∀ N (F : Finset (Finset (Fin N))), ic F →
  ∀ m1 (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1),
  let dom : Fin N ⊕ Finset (Fin N) × Fin 2 → Prop | inl v => ({v} : Finset _) ∈ F | inr (e, _) => e ∈ F ∧ e.card = 2
  (∀ x y, dom x → dom y → φ x = φ y → x = y) →
  let c1 (σ : Finset (Fin N)) : Finset (Finset (Fin m1)) :=
    if h1 : σ.Nonempty ∧ σ.card = 1 then {{φ (inl (σ.min' h1.1))}}
    else if h2 : σ.Nonempty ∧ σ.card = 2 then
      let a := φ (inl (σ.min' h2.1)); let b := φ (inr (σ, 0)); let c := φ (inr (σ, 1)); let d := φ (inl (σ.max' h2.1))
      {{a}, {b}, {c}, {d}, {a, b}, {b, c}, {c, d}} else ∅
  ∀ (M : ℕ → ℕ) (C : ∀ j, Finset (Fin N) → Finset (Finset (Fin (M j)))),
  (∃ e1 : Fin (M 1) ≃ Fin m1, (∀ x, (e1 x).1 = x.1) ∧ ∀ σ s, s ∈ C 1 σ ↔ s.image e1 ∈ c1 σ) →
  (∀ j, 1 ≤ j → j < max 3 N → ∃ (r' : ℕ) (eC : Fin r' ≃ F.filter (·.card = j + 2))
    (eS : (Fin (M j) ⊕ Fin r' × Option (Fin (M j))) ≃ Fin (M (j + 1))),
  let S i := ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (C j)
  let cc i := univ.filter fun s : Finset _ => s.Nonempty ∧
    (s ∈ (S i).image (image inl) ∨ ∃ σ ∈ S i, let g u := inr (i, some u)
      s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)
  (∀ u, (eS (inl u)).1 = u.1) ∧ (∀ σ ∈ F, σ.card ≤ j + 1 → C (j + 1) σ = (C j σ).image (image (eS ∘ inl))) ∧
  ∀ i, C (j + 1) (eC i).1 = (cc i).image (image eS)) →
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
  (∀ {Z Y : Type} {A : Finset (Finset Z)} {B : Finset (Finset Y)} (e : A ≃ B), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P A → P B) →
  (∀ {Z : Type} {A : Finset (Finset Z)} (σ τ), ic A → σ ∈ A → τ ∈ A → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ A, τ ⊂ ρ → ρ = σ) → (P A ↔ P ((A.erase σ).erase τ))) →
  P (F.biUnion (C (max 3 N))) → P F

private theorem assemble : Claim1 → Claim2 → Aux361723.Tower.Claim1 := by
  intro h1 h2
  unfold Aux361723.Tower.Claim1
  intro N F hF hcontr

  obtain ⟨k0, hk0, vTree, parent, hplt, hpedge⟩ := exists_spanning_order F hF hcontr
  let V0 : Finset (Fin N) := univ.filter fun v : Fin N => ({v} : Finset (Fin N)) ∈ F
  let tLen : ℕ := 3 * k0 - 2
  have htLen1 : 1 ≤ tLen := by omega
  let treeEdge : ∀ i : Fin k0, 0 < i.1 → Finset (Fin N) := fun i hi =>
    {(vTree (parent i hi)).1, (vTree i).1}
  have htreeEdge_ne : ∀ i hi, (vTree (parent i hi)).1 ≠ (vTree i).1 := by
    intro i hi h
    have heq : parent i hi = i := vTree.injective (Subtype.ext h)
    have := hplt i hi
    rw [heq] at this; exact lt_irrefl _ this
  have htreeEdge_card : ∀ i hi, (treeEdge i hi).card = 2 := by
    intro i hi; exact Finset.card_pair (htreeEdge_ne i hi)
  have htreeEdge_uniq : ∀ (i1 i2 : Fin k0) (hi1 : 0 < i1.1) (hi2 : 0 < i2.1),
      treeEdge i1 hi1 = treeEdge i2 hi2 → i1 = i2 := by
    intro i1 i2 hi1 hi2 heq
    have hmem1 : (vTree i1).1 ∈ treeEdge i2 hi2 := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmem2 : (vTree i2).1 ∈ treeEdge i1 hi1 := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem1 with h1 | h1
    · rcases Finset.mem_insert.mp hmem2 with h2 | h2
      · have hp1 : i1 = parent i2 hi2 := vTree.injective (Subtype.ext h1)
        have hp2 : i2 = parent i1 hi1 := vTree.injective (Subtype.ext h2)
        have := hplt i1 hi1; have := hplt i2 hi2
        rw [← hp1] at this; rw [← hp2] at ‹(parent i1 hi1).1 < i1.1›; omega
      · exact (vTree.injective (Subtype.ext (Finset.mem_singleton.mp h2))).symm
    · exact vTree.injective (Subtype.ext (Finset.mem_singleton.mp h1))
  let T_edges : Finset (Finset (Fin N)) :=
    (univ.filter fun i : Fin k0 => 0 < i.1).attach.image fun x =>
      treeEdge x.1 (Finset.mem_filter (p := fun i : Fin k0 => 0 < i.1) |>.mp x.2).2
  have hmem_T_edges : ∀ e, e ∈ T_edges ↔ ∃ (i : Fin k0) (hi : 0 < i.1), treeEdge i hi = e := by
    intro e; simp only [T_edges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ]
  let E_non : Finset (Finset (Fin N)) := (F.filter fun s => s.card = 2) \ T_edges
  let r : ℕ := E_non.card
  let eNon : Fin r ≃ E_non := (Fintype.equivFinOfCardEq (Fintype.card_coe E_non)).symm
  let m1 : ℕ := tLen + 2 * r
  have hm1_pos : 0 < m1 := by omega

  let eVerts : Fin N → Fin m1 := fun v =>
    if hv : ({v} : Finset (Fin N)) ∈ F then
      ⟨3 * (vTree.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).1, by
        have := (vTree.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).2; omega⟩
    else ⟨0, hm1_pos⟩
  let eMid : Finset (Fin N) → Fin 2 → Fin m1 := fun e b =>
    if hT : ∃ (i : Fin k0) (hi : 0 < i.1), treeEdge i hi = e then
      let i := Classical.choose hT
      let hi := Classical.choose (Classical.choose_spec hT)
      have he_eq : treeEdge i hi = e := Classical.choose_spec (Classical.choose_spec hT)
      have he_ne : e.Nonempty := he_eq ▸ Finset.insert_nonempty _ _
      if e.min' he_ne = (vTree (parent i hi)).1 then
        if b.1 = 0 then ⟨3 * i.1 - 2, by have := i.2; omega⟩
        else ⟨3 * i.1 - 1, by have := i.2; omega⟩
      else
        if b.1 = 0 then ⟨3 * i.1 - 1, by have := i.2; omega⟩
        else ⟨3 * i.1 - 2, by have := i.2; omega⟩
    else if hN : e ∈ E_non then
      ⟨tLen + 2 * (eNon.symm ⟨e, hN⟩).1 + b.1, by
        have := (eNon.symm ⟨e, hN⟩).2; have := b.2; omega⟩
    else ⟨0, hm1_pos⟩

  have heVerts_tree : ∀ i : Fin k0, eVerts (vTree i).1 = ⟨3 * i.1, by have := i.2; omega⟩ := by
    intro i
    have hv : ({(vTree i).1} : Finset (Fin N)) ∈ F := (Finset.mem_filter.mp (vTree i).2).2
    dsimp only [eVerts]
    rw [dif_pos hv]
    ext; dsimp only
    have hsym : vTree.symm ⟨(vTree i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩ = i :=
      vTree.symm_apply_apply i
    rw [hsym]

  have heVerts_inj : ∀ u v : Fin N, ({u} : Finset (Fin N)) ∈ F → ({v} : Finset (Fin N)) ∈ F →
      eVerts u = eVerts v → u = v := by
    intro u v hu hv heq
    dsimp only [eVerts] at heq
    rw [dif_pos hu, dif_pos hv] at heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hidx : vTree.symm ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩ =
        vTree.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (vTree.symm.injective hidx)
  have heMid_tree_spec : ∀ (i : Fin k0) (hi : 0 < i.1) (b : Fin 2),
      let e := treeEdge i hi
      let he_ne : e.Nonempty := Finset.insert_nonempty _ _
      eMid e b =
        if e.min' he_ne = (vTree (parent i hi)).1 then
          if b.1 = 0 then ⟨3 * i.1 - 2, by have := i.2; omega⟩
          else ⟨3 * i.1 - 1, by have := i.2; omega⟩
        else
          if b.1 = 0 then ⟨3 * i.1 - 1, by have := i.2; omega⟩
          else ⟨3 * i.1 - 2, by have := i.2; omega⟩ := by
    intro i hi b
    have hT : ∃ (i' : Fin k0) (hi' : 0 < i'.1), treeEdge i' hi' = treeEdge i hi := ⟨i, hi, rfl⟩
    dsimp only [eMid]
    rw [dif_pos hT]
    have hi_eq : Classical.choose hT = i :=
      htreeEdge_uniq _ i (Classical.choose (Classical.choose_spec hT)) hi
        (Classical.choose_spec (Classical.choose_spec hT))
    simp only [hi_eq]
  have heMid_non_spec : ∀ (e : Finset (Fin N)) (hN : e ∈ E_non) (b : Fin 2),
      eMid e b = ⟨tLen + 2 * (eNon.symm ⟨e, hN⟩).1 + b.1, by have := (eNon.symm ⟨e, hN⟩).2; have := b.2; omega⟩ := by
    intro e hN b
    have hnT : ¬ ∃ (i : Fin k0) (hi : 0 < i.1), treeEdge i hi = e := by
      rw [← hmem_T_edges]; exact (Finset.mem_sdiff.mp hN).2
    dsimp only [eMid]
    rw [dif_neg hnT, dif_pos hN]
  have heMid_inj : ∀ e1 e2 : Finset (Fin N), ∀ b1 b2 : Fin 2,
      e1 ∈ F → e1.card = 2 → e2 ∈ F → e2.card = 2 →
      eMid e1 b1 = eMid e2 b2 → e1 = e2 ∧ b1 = b2 := by
    intro e1 e2 b1 b2 he1 hc1 he2 hc2 heq
    have hval := congrArg Fin.val heq
    by_cases hT1 : e1 ∈ T_edges <;> by_cases hT2 : e2 ∈ T_edges
    · obtain ⟨i1, hi1, rfl⟩ := (hmem_T_edges e1).mp hT1
      obtain ⟨i2, hi2, rfl⟩ := (hmem_T_edges e2).mp hT2
      rw [heMid_tree_spec i1 hi1 b1, heMid_tree_spec i2 hi2 b2] at hval
      have hi_eq : i1 = i2 := by
        apply Fin.ext
        split_ifs at hval <;> (dsimp only at hval; omega)
      subst hi_eq
      refine ⟨rfl, Fin.ext ?_⟩
      split_ifs at hval <;> (dsimp only at hval; have := b1.2; have := b2.2; omega)
    · obtain ⟨i1, hi1, rfl⟩ := (hmem_T_edges e1).mp hT1
      have hN2 : e2 ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he2, hc2⟩, hT2⟩
      rw [heMid_tree_spec i1 hi1 b1, heMid_non_spec e2 hN2 b2] at hval
      exfalso; have := i1.2; split_ifs at hval <;> (dsimp only [tLen] at hval; omega)
    · have hN1 : e1 ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he1, hc1⟩, hT1⟩
      obtain ⟨i2, hi2, rfl⟩ := (hmem_T_edges e2).mp hT2
      rw [heMid_non_spec e1 hN1 b1, heMid_tree_spec i2 hi2 b2] at hval
      exfalso; have := i2.2; split_ifs at hval <;> (dsimp only [tLen] at hval; omega)
    · have hN1 : e1 ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he1, hc1⟩, hT1⟩
      have hN2 : e2 ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he2, hc2⟩, hT2⟩
      rw [heMid_non_spec e1 hN1 b1, heMid_non_spec e2 hN2 b2] at hval
      dsimp only at hval
      have hj : eNon.symm ⟨e1, hN1⟩ = eNon.symm ⟨e2, hN2⟩ := Fin.ext (by have := b1.2; have := b2.2; omega)
      have he_eq : e1 = e2 := congrArg Subtype.val (eNon.symm.injective hj)
      have hb_eq : b1 = b2 := Fin.ext (by have := b1.2; have := b2.2; omega)
      exact ⟨he_eq, hb_eq⟩
  have heVerts_ne_eMid : ∀ v : Fin N, ({v} : Finset (Fin N)) ∈ F →
      ∀ e ∈ F, e.card = 2 → ∀ b : Fin 2, eVerts v ≠ eMid e b := by
    intro v hv e he hc b heq
    have hval := congrArg Fin.val heq
    dsimp only [eVerts] at hval
    rw [dif_pos hv] at hval
    by_cases hT : e ∈ T_edges
    · obtain ⟨i, hi, rfl⟩ := (hmem_T_edges e).mp hT
      rw [heMid_tree_spec i hi b] at hval
      split_ifs at hval <;> (dsimp only at hval; omega)
    · have hN : e ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he, hc⟩, hT⟩
      rw [heMid_non_spec e hN b] at hval
      dsimp only [tLen] at hval
      have := (vTree.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).2
      omega

  let φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1
    | inl v => eVerts v
    | inr (e, b) => eMid e b
  have hφ_inj : ∀ x y : Fin N ⊕ Finset (Fin N) × Fin 2,
      (match x with | inl v => ({v} : Finset _) ∈ F | inr (e, _) => e ∈ F ∧ e.card = 2) →
      (match y with | inl v => ({v} : Finset _) ∈ F | inr (e, _) => e ∈ F ∧ e.card = 2) →
      φ x = φ y → x = y := by
    intro x y hx hy heq
    rcases x with u | ⟨e1, b1⟩ <;> rcases y with v | ⟨e2, b2⟩
    · exact congrArg inl (heVerts_inj u v hx hy heq)
    · exact absurd heq (heVerts_ne_eMid u hx e2 hy.1 hy.2 b2)
    · exact absurd heq.symm (heVerts_ne_eMid v hy e1 hx.1 hx.2 b1)
    · obtain ⟨he, hb⟩ := heMid_inj e1 e2 b1 b2 hx.1 hx.2 hy.1 hy.2 heq
      rw [he, hb]

  let subCell1 : Finset (Fin N) → Finset (Finset (Fin m1)) := fun σ =>
    if h1' : σ.Nonempty ∧ σ.card = 1 then {{eVerts (σ.min' h1'.1)}}
    else if h2' : σ.Nonempty ∧ σ.card = 2 then
      let u := σ.min' h2'.1; let v := σ.max' h2'.1
      {{eVerts u}, {eMid σ 0}, {eMid σ 1}, {eVerts v},
       {eVerts u, eMid σ 0}, {eMid σ 0, eMid σ 1}, {eMid σ 1, eVerts v}}
    else ∅
  let Sub1 : Finset (Finset (Fin m1)) := (F.filter fun σ => σ.card ≤ 2).biUnion subCell1
  let D : ℕ := max 3 N
  have hD3 : 3 ≤ D := le_max_left 3 N

  obtain ⟨M, subCell, ⟨e1, he1_val, hsubCell1⟩, hSteps⟩ := h1 N F hF m1 φ hφ_inj
  let SubF : ∀ j, Finset (Finset (Fin (M j))) := fun j =>
    (F.filter fun σ => σ.card ≤ j + 1).biUnion (subCell j)
  have hSubF1 : ∀ s, s ∈ SubF 1 ↔ s.image e1 ∈ Sub1 := by
    intro s
    simp only [SubF, Sub1, Finset.mem_biUnion]
    constructor
    · rintro ⟨σ, hσ, hs⟩; exact ⟨σ, hσ, (hsubCell1 σ s).mp hs⟩
    · rintro ⟨σ, hσ, hs⟩; exact ⟨σ, hσ, (hsubCell1 σ s).mpr hs⟩
  have hSubFD_eq : SubF D = F.biUnion (subCell D) := by
    dsimp only [SubF]
    congr 1; ext σ
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    have hcard : σ.card ≤ N := by
      simpa using Finset.card_le_univ σ
    have hND : N ≤ D := le_max_right 3 N
    omega
  have hSubF_to_F : ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
      (∀ {Z Y : Type} {A : Finset (Finset Z)} {B : Finset (Finset Y)} (e : A ≃ B),
        (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P A → P B) →
      (∀ {Z : Type} {A : Finset (Finset Z)} (σ τ),
        (∀ s ∈ A, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ A) →
        σ ∈ A → τ ∈ A → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ A, τ ⊂ ρ → ρ = σ) →
        (P A ↔ P ((A.erase σ).erase τ))) →
      P (SubF D) → P F := by
    intro P hiso hcol hPD
    rw [hSubFD_eq] at hPD
    unfold Claim2 at h2
    exact h2 N F hF m1 φ hφ_inj M subCell ⟨e1, he1_val, hsubCell1⟩ (fun j hj1 hjD => by
      obtain ⟨r', eCell, eSub, h1', _, h3', h4', _⟩ := hSteps j hj1 hjD
      exact ⟨r', eCell, eSub, h1', h3', h4'⟩) P hiso hcol hPD

  have hpair_minmax : ∀ {e : Finset (Fin N)} (hne : e.Nonempty) (hc : e.card = 2) {a b : Fin N},
      a ≠ b → e = {a, b} →
      (e.min' hne = a ∧ e.max' hne = b) ∨ (e.min' hne = b ∧ e.max' hne = a) := by
    intro e hne hc a b hab heq
    have ha : a ∈ e := heq ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ e := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hmin_mem : e.min' hne ∈ ({a, b} : Finset (Fin N)) := heq ▸ Finset.min'_mem e hne
    have hmax_mem : e.max' hne ∈ ({a, b} : Finset (Fin N)) := heq ▸ Finset.max'_mem e hne
    have hlt : e.min' hne < e.max' hne := by
      have hle := Finset.min'_le e (e.max' hne) (Finset.max'_mem e hne)
      refine lt_of_le_of_ne hle fun heq_mm => ?_
      have hall : ∀ x ∈ e, x = e.min' hne := fun x hx =>
        le_antisymm (heq_mm ▸ Finset.le_max' e x hx) (Finset.min'_le e x hx)
      exact hab ((hall a ha).trans (hall b hb).symm)
    rcases Finset.mem_insert.mp hmin_mem with hmin | hmin
    · rcases Finset.mem_insert.mp hmax_mem with hmax | hmax
      · exact absurd (hmin.trans hmax.symm) (ne_of_lt hlt)
      · exact Or.inl ⟨hmin, Finset.mem_singleton.mp hmax⟩
    · rcases Finset.mem_insert.mp hmax_mem with hmax | hmax
      · exact Or.inr ⟨Finset.mem_singleton.mp hmin, hmax⟩
      · exact absurd ((Finset.mem_singleton.mp hmin).trans (Finset.mem_singleton.mp hmax).symm) (ne_of_lt hlt)
  have hSub1_simp : IsSimpComplex Sub1 := by
    intro s hs
    obtain ⟨σ, hσfilt, hsσ⟩ := Finset.mem_biUnion.mp hs
    have hσF := (Finset.mem_filter.mp hσfilt).1
    have hσne := (hF σ hσF).1
    have hσle := (Finset.mem_filter.mp hσfilt).2
    dsimp only [subCell1] at hsσ
    split_ifs at hsσ with h1' h2'
    · rw [Finset.mem_singleton] at hsσ; subst hsσ
      refine ⟨Finset.singleton_nonempty _, fun t hts ht => ?_⟩
      have hteq : t = {eVerts (σ.min' h1'.1)} :=
        Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
      rw [hteq]; exact hs
    · refine ⟨?_, fun t hts ht => Finset.mem_biUnion.mpr ⟨σ, hσfilt, ?_⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hsσ
        rcases hsσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · dsimp only [subCell1]; rw [dif_neg h1', dif_pos h2']
        have hsub_pair : ∀ (a b : Fin m1), t ⊆ {a, b} → t = {a} ∨ t = {b} ∨ t = {a, b} := by
          intro a b htab
          by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
          · right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; exact Finset.mem_insert.mp (htab hx) |>.imp id Finset.mem_singleton.mp
            · rintro (rfl | rfl) <;> assumption
          · left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => by
              rcases Finset.mem_insert.mp (htab hx) with rfl | h
              · rfl
              · exact absurd ((Finset.mem_singleton.mp h) ▸ hx) hb⟩
          · right; left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => by
              rcases Finset.mem_insert.mp (htab hx) with rfl | h
              · exact absurd hx ha
              · exact Finset.mem_singleton.mp h⟩
          · exfalso; obtain ⟨x, hx⟩ := ht
            rcases Finset.mem_insert.mp (htab hx) with rfl | h
            · exact ha hx
            · exact hb ((Finset.mem_singleton.mp h) ▸ hx)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsσ ⊢
        rcases hsσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
        · right; left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
        · right; right; left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
        · right; right; right; left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
        · rcases hsub_pair _ _ hts with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases hsub_pair _ _ hts with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rcases hsub_pair _ _ hts with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · simp at hsσ
  have hSub1_dim1 : ∀ s ∈ Sub1, s.card ≤ 2 := by
    intro s hs
    obtain ⟨σ, _, hsσ⟩ := Finset.mem_biUnion.mp hs
    dsimp only [subCell1] at hsσ
    split_ifs at hsσ with h1' h2'
    · rw [Finset.mem_singleton] at hsσ; subst hsσ; simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hsσ
      rcases hsσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp
      · exact Finset.card_le_two
      · exact Finset.card_le_two
      · exact Finset.card_le_two
    · simp at hsσ

  have hSub1_tree_edge : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen),
      ∃ p : Fin m1, p.1 < k ∧ ({p, ⟨k, by omega⟩} : Finset (Fin m1)) ∈ Sub1 := by
    intro k hk1 hkt
    let iVal := (k + 2) / 3
    have hi_pos : 0 < iVal := by omega
    have hi_lt : iVal < k0 := by omega
    let i : Fin k0 := ⟨iVal, hi_lt⟩
    let e := treeEdge i hi_pos
    have heF : e ∈ F := hpedge i hi_pos
    have hec : e.card = 2 := htreeEdge_card i hi_pos
    have he_ne : e.Nonempty := Finset.insert_nonempty _ _
    have he_in_filt : e ∈ F.filter fun σ => σ.card ≤ 2 := Finset.mem_filter.mpr ⟨heF, by omega⟩
    have hsub_e : subCell1 e ⊆ Sub1 := fun s hs => Finset.mem_biUnion.mpr ⟨e, he_in_filt, hs⟩
    have he1_neg : ¬ (e.Nonempty ∧ e.card = 1) := by omega
    have he2_pos : e.Nonempty ∧ e.card = 2 := ⟨he_ne, hec⟩
    have hmid0 := heMid_tree_spec i hi_pos 0
    have hmid1 := heMid_tree_spec i hi_pos 1
    dsimp only at hmid0 hmid1
    have hpar_eq := heVerts_tree (parent i hi_pos)
    have hi_eq := heVerts_tree i
    have hpar_lt := hplt i hi_pos
    rcases hpair_minmax he_ne hec (htreeEdge_ne i hi_pos) rfl with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
    ·
      rw [if_pos hmin] at hmid0 hmid1
      have hm0 : eMid e 0 = ⟨3 * i.1 - 2, by have := i.2; omega⟩ := by simpa using hmid0
      have hm1 : eMid e 1 = ⟨3 * i.1 - 1, by have := i.2; omega⟩ := by simpa using hmid1
      have hsc : subCell1 e = {{⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩},
          {⟨3 * i.1 - 2, by have := i.2; omega⟩}, {⟨3 * i.1 - 1, by have := i.2; omega⟩},
          {⟨3 * i.1, by have := i.2; omega⟩},
          {⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩, ⟨3 * i.1 - 2, by have := i.2; omega⟩},
          {⟨3 * i.1 - 2, by have := i.2; omega⟩, ⟨3 * i.1 - 1, by have := i.2; omega⟩},
          {⟨3 * i.1 - 1, by have := i.2; omega⟩, ⟨3 * i.1, by have := i.2; omega⟩}} := by
        dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos, hmin, hmax, hpar_eq, hi_eq, hm0, hm1]
      have hmod : k = 3 * i.1 - 2 ∨ k = 3 * i.1 - 1 ∨ k = 3 * i.1 := by dsimp only [i, iVal]; omega
      rcases hmod with hk_eq | hk_eq | hk_eq
      · refine ⟨⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1 - 2, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp
      · refine ⟨⟨3 * i.1 - 2, by have := i.2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1 - 1, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp
      · refine ⟨⟨3 * i.1 - 1, by have := i.2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp
    ·
      have hne_min : e.min' he_ne ≠ (vTree (parent i hi_pos)).1 := hmin ▸ (htreeEdge_ne i hi_pos).symm
      rw [if_neg hne_min] at hmid0 hmid1
      have hm0 : eMid e 0 = ⟨3 * i.1 - 1, by have := i.2; omega⟩ := by simpa using hmid0
      have hm1 : eMid e 1 = ⟨3 * i.1 - 2, by have := i.2; omega⟩ := by simpa using hmid1
      have hsc : subCell1 e = {{⟨3 * i.1, by have := i.2; omega⟩},
          {⟨3 * i.1 - 1, by have := i.2; omega⟩}, {⟨3 * i.1 - 2, by have := i.2; omega⟩},
          {⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩},
          {⟨3 * i.1, by have := i.2; omega⟩, ⟨3 * i.1 - 1, by have := i.2; omega⟩},
          {⟨3 * i.1 - 1, by have := i.2; omega⟩, ⟨3 * i.1 - 2, by have := i.2; omega⟩},
          {⟨3 * i.1 - 2, by have := i.2; omega⟩, ⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩}} := by
        dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos, hmin, hmax, hpar_eq, hi_eq, hm0, hm1]
      have hmod : k = 3 * i.1 - 2 ∨ k = 3 * i.1 - 1 ∨ k = 3 * i.1 := by dsimp only [i, iVal]; omega
      rcases hmod with hk_eq | hk_eq | hk_eq
      · refine ⟨⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1 - 2, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton]
        iterate 6 right
        exact Finset.pair_comm _ _
      · refine ⟨⟨3 * i.1 - 2, by have := i.2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1 - 1, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton]
        iterate 5 right
        left; exact Finset.pair_comm _ _
      · refine ⟨⟨3 * i.1 - 1, by have := i.2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this, Finset.pair_comm]; simp

  have hSub1_unique_lt : ∀ (y a b : Fin m1), a.1 < y.1 → b.1 < y.1 → a.1 < tLen → b.1 < tLen →
      ({a, y} : Finset (Fin m1)) ∈ Sub1 → ({b, y} : Finset (Fin m1)) ∈ Sub1 → a = b := by

    have hpred : ∀ (x y : Fin m1), x.1 < y.1 → x.1 < tLen → ({x, y} : Finset (Fin m1)) ∈ Sub1 →
        (∃ (i : Fin k0) (hi : 0 < i.1),
          (y.1 = 3 * i.1 - 2 ∧ x.1 = 3 * (parent i hi).1) ∨
          (y.1 = 3 * i.1 - 1 ∧ x.1 = 3 * i.1 - 2) ∨
          (y.1 = 3 * i.1 ∧ x.1 = 3 * i.1 - 1)) ∨
        (∃ (j : Fin r),
          (y.1 = tLen + 2 * j.1 ∧ x = eVerts ((eNon j).1.min' (hF _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eNon j).2).1).1).1)) ∨
          (y.1 = tLen + 2 * j.1 + 1 ∧ x = eVerts ((eNon j).1.max' (hF _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eNon j).2).1).1).1))) := by
      intro x y hxy hxt hmem
      have hxy_ne : x ≠ y := fun h => by subst h; exact lt_irrefl _ hxy
      obtain ⟨σ, hσfilt, hσmem⟩ := Finset.mem_biUnion.mp hmem
      have hσF := (Finset.mem_filter.mp hσfilt).1
      dsimp only [subCell1] at hσmem
      split_ifs at hσmem with h1' h2'
      · rw [Finset.mem_singleton] at hσmem
        exfalso; have := congrArg Finset.card hσmem; rw [Finset.card_pair hxy_ne, Finset.card_singleton] at this; omega
      · have hpair_eq : ∀ {p q : Fin m1}, ({x, y} : Finset (Fin m1)) = {p, q} →
            (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
          intro p q hpq
          have hx : x ∈ ({p, q} : Finset (Fin m1)) := hpq ▸ Finset.mem_insert_self x {y}
          have hy : y ∈ ({p, q} : Finset (Fin m1)) := hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases Finset.mem_insert.mp hy with h | hy'
            · exact absurd h.symm hxy_ne
            · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hy'⟩
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Or.inr ⟨Finset.mem_singleton.mp hx', rfl⟩
            · exact absurd ((Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm) hxy_ne
        have hnot_sing : ∀ p : Fin m1, ({x, y} : Finset (Fin m1)) ≠ {p} := by
          intro p h; have := congrArg Finset.card h; rw [Finset.card_pair hxy_ne, Finset.card_singleton] at this; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσmem
        rcases hσmem with h | h | h | h | h | h | h
        · exact absurd h (hnot_sing _)
        · exact absurd h (hnot_sing _)
        · exact absurd h (hnot_sing _)
        · exact absurd h (hnot_sing _)
        ·
          by_cases hT : σ ∈ T_edges
          · left
            obtain ⟨i, hi, rfl⟩ := (hmem_T_edges σ).mp hT
            have hmid0 := heMid_tree_spec i hi 0; dsimp only at hmid0
            have hpar_eq := heVerts_tree (parent i hi)
            have hi_eq := heVerts_tree i
            have hpar_lt := hplt i hi
            rcases hpair_minmax h2'.1 h2'.2 (htreeEdge_ne i hi) rfl with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
            · rw [if_pos hmin] at hmid0; replace hmid0 := hmid0.trans (if_pos rfl)
              rw [hmin, hpar_eq, hmid0] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
              · exfalso; dsimp only at hxy; omega
            · have hne_min : (treeEdge i hi).min' h2'.1 ≠ (vTree (parent i hi)).1 :=
                hmin ▸ (htreeEdge_ne i hi).symm
              rw [if_neg hne_min] at hmid0; replace hmid0 := hmid0.trans (if_pos rfl)
              rw [hmin, hi_eq, hmid0] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso; dsimp only at hxy; omega
              · exact ⟨i, hi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · right
            have hN : σ ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hσF, h2'.2⟩, hT⟩
            let j := eNon.symm ⟨σ, hN⟩
            have hj_eq : (eNon j).1 = σ := congrArg Subtype.val (eNon.apply_symm_apply ⟨σ, hN⟩)
            have hmid0 := heMid_non_spec σ hN 0
            rw [hmid0] at h
            rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨j, Or.inl ⟨by dsimp only [j]; omega, ?_⟩⟩
              congr 1; simp [hj_eq]
            · exfalso; dsimp only at hxt; omega
        ·
          by_cases hT : σ ∈ T_edges
          · left
            obtain ⟨i, hi, rfl⟩ := (hmem_T_edges σ).mp hT
            have hmid0 := heMid_tree_spec i hi 0; dsimp only at hmid0
            have hmid1 := heMid_tree_spec i hi 1; dsimp only at hmid1
            rcases hpair_minmax h2'.1 h2'.2 (htreeEdge_ne i hi) rfl with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [if_pos hmin] at hmid0 hmid1; replace hmid0 := hmid0.trans (if_pos rfl); replace hmid1 := hmid1.trans (if_neg (by decide))
              rw [hmid0, hmid1] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              · exfalso; dsimp only at hxy; omega
            · have hne_min : (treeEdge i hi).min' h2'.1 ≠ (vTree (parent i hi)).1 :=
                hmin ▸ (htreeEdge_ne i hi).symm
              rw [if_neg hne_min] at hmid0 hmid1; replace hmid0 := hmid0.trans (if_pos rfl); replace hmid1 := hmid1.trans (if_neg (by decide))
              rw [hmid0, hmid1] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso; dsimp only at hxy; omega
              · exact ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exfalso
            have hN : σ ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hσF, h2'.2⟩, hT⟩
            rw [heMid_non_spec σ hN 0, heMid_non_spec σ hN 1] at h
            rcases hpair_eq h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (dsimp only at hxt; omega)
        ·
          by_cases hT : σ ∈ T_edges
          · left
            obtain ⟨i, hi, rfl⟩ := (hmem_T_edges σ).mp hT
            have hmid1 := heMid_tree_spec i hi 1; dsimp only at hmid1
            have hpar_eq := heVerts_tree (parent i hi)
            have hi_eq := heVerts_tree i
            have hpar_lt := hplt i hi
            rcases hpair_minmax h2'.1 h2'.2 (htreeEdge_ne i hi) rfl with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
            · rw [if_pos hmin] at hmid1; replace hmid1 := hmid1.trans (if_neg (by decide))
              rw [hmax, hi_eq, hmid1] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨i, hi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
              · exfalso; dsimp only at hxy; omega
            · have hne_min : (treeEdge i hi).min' h2'.1 ≠ (vTree (parent i hi)).1 :=
                hmin ▸ (htreeEdge_ne i hi).symm
              rw [if_neg hne_min] at hmid1; replace hmid1 := hmid1.trans (if_neg (by decide))
              rw [hmax, hpar_eq, hmid1] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso; dsimp only at hxy; omega
              · exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
          · right
            have hN : σ ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hσF, h2'.2⟩, hT⟩
            let j := eNon.symm ⟨σ, hN⟩
            have hj_eq : (eNon j).1 = σ := congrArg Subtype.val (eNon.apply_symm_apply ⟨σ, hN⟩)
            have hmid1 := heMid_non_spec σ hN 1
            rw [hmid1] at h
            rcases hpair_eq h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · exfalso; dsimp only at hxt; omega
            · refine ⟨j, Or.inr ⟨by dsimp only [j]; omega, ?_⟩⟩
              congr 1; simp [hj_eq]
      · simp at hσmem
    intro y a b hay hby hat hbt ha hb
    rcases hpred a y hay hat ha with ⟨i1, hi1, ha1 | ha2 | ha3⟩ | ⟨j1, ha1 | ha2⟩ <;>
    rcases hpred b y hby hbt hb with ⟨i2, hi2, hb1 | hb2 | hb3⟩ | ⟨j2, hb1 | hb2⟩
    · have : i1 = i2 := Fin.ext (by omega); subst this; exact Fin.ext (by omega)
    · omega
    · omega
    · exfalso; have := i1.2; omega
    · exfalso; have := i1.2; omega
    · omega
    · exact Fin.ext (by omega)
    · omega
    · exfalso; have := i1.2; omega
    · exfalso; have := i1.2; omega
    · omega
    · omega
    · exact Fin.ext (by omega)
    · exfalso; have := i1.2; omega
    · exfalso; have := i1.2; omega
    · exfalso; have := i2.2; omega
    · exfalso; have := i2.2; omega
    · exfalso; have := i2.2; omega
    · have : j1 = j2 := Fin.ext (by omega); subst this; exact ha1.2.trans hb1.2.symm
    · omega
    · exfalso; have := i2.2; omega
    · exfalso; have := i2.2; omega
    · exfalso; have := i2.2; omega
    · omega
    · have : j1 = j2 := Fin.ext (by omega); subst this; exact ha2.2.trans hb2.2.symm

  let q1 : Fin m1 → Fin (1 + 2 * r) := fun x =>
    if hx : x.1 < tLen then ⟨0, by omega⟩
    else ⟨1 + (x.1 - tLen), by omega⟩
  have hSub1_W : ∀ s : Finset (Fin (1 + 2 * r)),
      s ∈ Sub1.image (Finset.image q1) ↔
        s.image (baseWEquiv r) ∈ univ.filter fun t : Finset (Option (Fin r × Fin 2)) =>
          t.Nonempty ∧ t.card ≤ 2 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1 := by
    intro s
    constructor
    · intro hs
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨σ, hσfilt, hs0σ⟩ := Finset.mem_biUnion.mp hs0
      have hσF := (Finset.mem_filter.mp hσfilt).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hSub1_simp s0 hs0).1.image _).image _, ?_, ?_⟩
      · exact (Finset.card_image_le).trans ((Finset.card_image_le).trans (hSub1_dim1 s0 hs0))
      ·
        intro a b ha hb
        obtain ⟨y1, hy1, hya⟩ := Finset.mem_image.mp ha
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨y2, hy2, hyb⟩ := Finset.mem_image.mp hb
        obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hy2
        have hx_ge : ∀ x : Fin m1, ∀ c : Fin r × Fin 2, baseWEquiv r (q1 x) = some c →
            tLen ≤ x.1 ∧ c.1.1 = (x.1 - tLen) / 2 := by
          intro x c hc
          dsimp only [q1] at hc
          split_ifs at hc with hlt
          · simp [baseWEquiv] at hc
          · have hne : 1 + (x.1 - tLen) ≠ 0 := by omega
            simp only [baseWEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte] at hc
            have h1 := Option.some.inj hc
            refine ⟨by omega, ?_⟩
            have h2 := congrArg (fun p : Fin r × Fin 2 => p.1.1) h1
            dsimp only at h2
            omega
        obtain ⟨hx1ge, ha1⟩ := hx_ge x1 a hya
        obtain ⟨hx2ge, hb1⟩ := hx_ge x2 b hyb

        dsimp only [subCell1] at hs0σ
        split_ifs at hs0σ with h1' h2'
        · rw [Finset.mem_singleton] at hs0σ; subst hs0σ
          have hv := (hF σ hσF).2 {σ.min' h1'.1} (Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _)) (Finset.singleton_nonempty _)
          have hx1eq := Finset.mem_singleton.mp hx1
          rw [hx1eq] at hx1ge; dsimp only [eVerts] at hx1ge; rw [dif_pos hv] at hx1ge
          dsimp only at hx1ge; have := (vTree.symm ⟨σ.min' h1'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).2; omega
        · have hv_lt : ∀ w ∈ σ, (eVerts w).1 < tLen := by
            intro w hw
            have hwf : ({w} : Finset (Fin N)) ∈ F := (hF σ hσF).2 {w} (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
            dsimp only [eVerts]; rw [dif_pos hwf]; dsimp only
            have := (vTree.symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwf⟩⟩).2; omega
          by_cases hT : σ ∈ T_edges
          · exfalso
            obtain ⟨i, hi, rfl⟩ := (hmem_T_edges σ).mp hT
            have hm0_lt : (eMid (treeEdge i hi) 0).1 < tLen := by
              rw [heMid_tree_spec i hi 0]; have := i.2; split_ifs <;> (dsimp only [tLen]; omega)
            have hm1_lt : (eMid (treeEdge i hi) 1).1 < tLen := by
              rw [heMid_tree_spec i hi 1]; have := i.2; split_ifs <;> (dsimp only [tLen]; omega)
            have hu_lt := hv_lt _ (Finset.min'_mem _ h2'.1)
            have hv_lt' := hv_lt _ (Finset.max'_mem _ h2'.1)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs0σ
            rcases hs0σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [Finset.mem_singleton.mp hx1] at hx1ge; omega
            · rw [Finset.mem_singleton.mp hx1] at hx1ge; omega
            · rw [Finset.mem_singleton.mp hx1] at hx1ge; omega
            · rw [Finset.mem_singleton.mp hx1] at hx1ge; omega
            · rcases Finset.mem_insert.mp hx1 with rfl | h
              · omega
              · rw [Finset.mem_singleton.mp h] at hx1ge; omega
            · rcases Finset.mem_insert.mp hx1 with rfl | h
              · omega
              · rw [Finset.mem_singleton.mp h] at hx1ge; omega
            · rcases Finset.mem_insert.mp hx1 with rfl | h
              · omega
              · rw [Finset.mem_singleton.mp h] at hx1ge; omega
          · have hN : σ ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hσF, h2'.2⟩, hT⟩
            have hm0 := heMid_non_spec σ hN 0
            have hm1 := heMid_non_spec σ hN 1
            have hu_lt := hv_lt _ (Finset.min'_mem _ h2'.1)
            have hv_lt' := hv_lt _ (Finset.max'_mem _ h2'.1)
            have hmid_div : ∀ x ∈ s0, tLen ≤ x.1 → (x.1 - tLen) / 2 = (eNon.symm ⟨σ, hN⟩).1 := by
              intro x hx hxge
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs0σ
              rcases hs0σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [Finset.mem_singleton.mp hx] at hxge; omega
              · rw [Finset.mem_singleton.mp hx, hm0]; dsimp only; omega
              · rw [Finset.mem_singleton.mp hx, hm1]; dsimp only; omega
              · rw [Finset.mem_singleton.mp hx] at hxge; omega
              · rcases Finset.mem_insert.mp hx with rfl | h
                · omega
                · rw [Finset.mem_singleton.mp h, hm0]; dsimp only; omega
              · rcases Finset.mem_insert.mp hx with rfl | h
                · rw [hm0]; dsimp only; omega
                · rw [Finset.mem_singleton.mp h, hm1]; dsimp only; omega
              · rcases Finset.mem_insert.mp hx with rfl | h
                · rw [hm1]; dsimp only; omega
                · rw [Finset.mem_singleton.mp h] at hxge; omega
            exact Fin.ext (by rw [ha1, hb1, hmid_div x1 hx1 hx1ge, hmid_div x2 hx2 hx2ge])
        · simp at hs0σ
    · intro hs
      have hs' := (Finset.mem_filter.mp hs).2

      have h0_mem : ({⟨0, by omega⟩} : Finset (Fin (1 + 2 * r))) ∈ Sub1.image (Finset.image q1) := by
        let v0 := (vTree ⟨0, hk0⟩).1
        have hv0F : ({v0} : Finset (Fin N)) ∈ F := (Finset.mem_filter.mp (vTree ⟨0, hk0⟩).2).2
        have hs0 : ({eVerts v0} : Finset (Fin m1)) ∈ Sub1 := by
          refine Finset.mem_biUnion.mpr ⟨{v0}, Finset.mem_filter.mpr ⟨hv0F, by simp⟩, ?_⟩
          dsimp only [subCell1]
          rw [dif_pos ⟨Finset.singleton_nonempty v0, Finset.card_singleton v0⟩]
          simp
        refine Finset.mem_image.mpr ⟨{eVerts v0}, hs0, ?_⟩
        rw [Finset.image_singleton, heVerts_tree ⟨0, hk0⟩]
        simp [q1]; omega
      have hedge_i : ∀ i : Fin r,
          let a0 : Fin (1 + 2 * r) := ⟨0, by omega⟩
          let a1 : Fin (1 + 2 * r) := ⟨1 + 2 * i.1, by have := i.2; omega⟩
          let a2 : Fin (1 + 2 * r) := ⟨1 + 2 * i.1 + 1, by have := i.2; omega⟩
          ({a0, a1} : Finset _) ∈ Sub1.image (Finset.image q1) ∧
          ({a1, a2} : Finset _) ∈ Sub1.image (Finset.image q1) ∧
          ({a2, a0} : Finset _) ∈ Sub1.image (Finset.image q1) := by
        intro i a0 a1 a2
        let e := (eNon i).1
        have heN : e ∈ E_non := (eNon i).2
        have heF : e ∈ F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heN).1).1
        have hec : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heN).1).2
        have he_ne : e.Nonempty := (hF e heF).1
        have he1_neg : ¬ (e.Nonempty ∧ e.card = 1) := by omega
        have he2_pos : e.Nonempty ∧ e.card = 2 := ⟨he_ne, hec⟩
        have hsub : subCell1 e ⊆ Sub1 := fun t ht =>
          Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, by omega⟩, ht⟩
        have hsym : eNon.symm ⟨e, heN⟩ = i := eNon.symm_apply_apply i
        have hm0 : eMid e 0 = ⟨tLen + 2 * i.1, by have := i.2; omega⟩ := by
          rw [heMid_non_spec e heN 0]; ext; dsimp only; rw [hsym]; omega
        have hm1 : eMid e 1 = ⟨tLen + 2 * i.1 + 1, by have := i.2; omega⟩ := by
          rw [heMid_non_spec e heN 1]; ext; dsimp only; rw [hsym]; omega
        have hq_vert : ∀ w ∈ e, q1 (eVerts w) = a0 := by
          intro w hw
          have hwf : ({w} : Finset (Fin N)) ∈ F := (hF e heF).2 {w} (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
          have hlt : (eVerts w).1 < tLen := by
            dsimp only [eVerts]; rw [dif_pos hwf]; dsimp only
            have := (vTree.symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwf⟩⟩).2; omega
          dsimp only [q1, a0]; rw [dif_pos hlt]
        have hq_m0 : q1 (eMid e 0) = a1 := by
          rw [hm0]; dsimp only [q1, a1]
          have hge : ¬ (tLen + 2 * i.1 < tLen) := by omega
          rw [dif_neg hge]; ext; dsimp only; omega
        have hq_m1 : q1 (eMid e 1) = a2 := by
          rw [hm1]; dsimp only [q1, a2]
          have hge : ¬ (tLen + 2 * i.1 + 1 < tLen) := by omega
          rw [dif_neg hge]; ext; dsimp only; omega
        refine ⟨?_, ?_, ?_⟩
        · refine Finset.mem_image.mpr ⟨{eVerts (e.min' he_ne), eMid e 0}, hsub ?_, ?_⟩
          · dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos]; simp
          · rw [Finset.image_insert, Finset.image_singleton, hq_vert _ (Finset.min'_mem _ _), hq_m0]
        · refine Finset.mem_image.mpr ⟨{eMid e 0, eMid e 1}, hsub ?_, ?_⟩
          · dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos]; simp
          · rw [Finset.image_insert, Finset.image_singleton, hq_m0, hq_m1]
        · refine Finset.mem_image.mpr ⟨{eMid e 1, eVerts (e.max' he_ne)}, hsub ?_, ?_⟩
          · dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos]; simp
          · rw [Finset.image_insert, Finset.image_singleton, hq_m1, hq_vert _ (Finset.max'_mem _ _)]
      have hIm_simp : IsSimpComplex (Sub1.image (Finset.image q1)) := by
        intro t ht
        obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp ht
        refine ⟨(hSub1_simp t0 ht0).1.image _, fun u hut hu => ?_⟩
        let u0 := t0.filter fun x => q1 x ∈ u
        have hu0_img : u0.image q1 = u := by
          ext y; simp only [Finset.mem_image, u0, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hut hy); exact ⟨x, ⟨hx, hy⟩, rfl⟩
        have hu0_ne : u0.Nonempty := by
          obtain ⟨y, hy⟩ := hu; rw [← hu0_img] at hy
          obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩
        exact Finset.mem_image.mpr ⟨u0, (hSub1_simp t0 ht0).2 u0 (Finset.filter_subset _ _) hu0_ne, hu0_img⟩
      have hs_ne : s.Nonempty := by
        obtain ⟨y, hy⟩ := hs'.1; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩
      have hs_card : s.card ≤ 2 := by
        rw [← Finset.card_image_of_injective s (baseWEquiv r).injective]; exact hs'.2.1
      by_cases hex : ∃ x ∈ s, x.1 ≠ 0
      · obtain ⟨x0, hx0s, hx0ne⟩ := hex
        let i : Fin r := ⟨(x0.1 - 1) / 2, by omega⟩
        let a0 : Fin (1 + 2 * r) := ⟨0, by omega⟩
        let a1 : Fin (1 + 2 * r) := ⟨1 + 2 * i.1, by have := i.2; omega⟩
        let a2 : Fin (1 + 2 * r) := ⟨1 + 2 * i.1 + 1, by have := i.2; omega⟩
        have hs_sub : s ⊆ {a0, a1, a2} := by
          intro y hy
          by_cases hy0 : y.1 = 0
          · have hya0 : y = a0 := Fin.ext hy0
            rw [hya0]; exact Finset.mem_insert_self _ _
          · have hbi : baseWEquiv r x0 = some (i, ⟨(x0.1 - 1) % 2, by omega⟩) := by
              simp only [baseWEquiv, Equiv.coe_fn_mk, hx0ne, ↓reduceDIte, i]
            have hby : baseWEquiv r y = some (⟨(y.1 - 1) / 2, by omega⟩, ⟨(y.1 - 1) % 2, by omega⟩) := by
              simp only [baseWEquiv, Equiv.coe_fn_mk, hy0, ↓reduceDIte]
            have hi_eq := hs'.2.2 _ _ (Finset.mem_image.mpr ⟨y, hy, hby⟩) (Finset.mem_image.mpr ⟨x0, hx0s, hbi⟩)
            dsimp only at hi_eq
            have hdiv : (y.1 - 1) / 2 = i.1 := congrArg Fin.val hi_eq
            have hcases : y = a1 ∨ y = a2 := by
              rcases Nat.mod_two_eq_zero_or_one (y.1 - 1) with hm | hm
              · left; exact Fin.ext (by dsimp only [a1]; omega)
              · right; exact Fin.ext (by dsimp only [a2]; omega)
            rcases hcases with rfl | rfl <;> simp

        obtain ⟨he01, he12, he20⟩ := hedge_i i
        by_cases h0 : a0 ∈ s
        · by_cases h1 : a1 ∈ s
          · have hsub01 : s ⊆ {a0, a1} := by
              intro y hy
              by_contra hnot
              have hy2 : y = a2 := by
                rcases Finset.mem_insert.mp (hs_sub hy) with rfl | h
                · exact absurd (Finset.mem_insert_self _ _) hnot
                · rcases Finset.mem_insert.mp h with rfl | h'
                  · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hnot
                  · exact Finset.mem_singleton.mp h'
              have h3 : ({a0, a1, a2} : Finset (Fin (1 + 2 * r))) ⊆ s := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact hy2 ▸ hy
              have hc3 : ({a0, a1, a2} : Finset (Fin (1 + 2 * r))).card = 3 := by
                have h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp only [a0, a1] at this; omega
                have h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp only [a0, a2] at this; omega
                have h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp only [a1, a2] at this; omega
                rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
              have := Finset.card_le_card h3; omega
            exact (hIm_simp _ he01).2 s hsub01 hs_ne
          · have hsub20 : s ⊆ {a2, a0} := by
              intro y hy
              rcases Finset.mem_insert.mp (hs_sub hy) with rfl | h
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · rcases Finset.mem_insert.mp h with rfl | h'
                · exact absurd hy h1
                · exact (Finset.mem_singleton.mp h') ▸ Finset.mem_insert_self _ _
            exact (hIm_simp _ he20).2 s hsub20 hs_ne
        · have hsub12 : s ⊆ {a1, a2} := by
            intro y hy
            rcases Finset.mem_insert.mp (hs_sub hy) with rfl | h
            · exact absurd hy h0
            · exact h
          exact (hIm_simp _ he12).2 s hsub12 hs_ne
      · push Not at hex
        have hseq : s = {⟨0, by omega⟩} :=
          Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hs_ne, fun x hx => Fin.ext (hex x hx)⟩
        rw [hseq]; exact h0_mem

  let rStep : ∀ j, 1 ≤ j ∧ j < D → ℕ := fun j h => Classical.choose (hSteps j h.1 h.2)
  let eCellStep : ∀ j (h : 1 ≤ j ∧ j < D),
      Fin (rStep j h) ≃ F.filter (fun σ => σ.card = j + 2) := fun j h =>
    Classical.choose (Classical.choose_spec (hSteps j h.1 h.2))
  let eSubStep : ∀ j (h : 1 ≤ j ∧ j < D),
      (Fin (M j) ⊕ Fin (rStep j h) × Option (Fin (M j))) ≃ Fin (M (j + 1)) := fun j h =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hSteps j h.1 h.2)))
  let SStep : ∀ j (h : 1 ≤ j ∧ j < D), Fin (rStep j h) → Finset (Finset (Fin (M j))) := fun j h i =>
    (((eCellStep j h i).1).powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (subCell j)
  have hStepSpec := stepSpec_of_cells hF hSub1_simp SubF (fun _ => rfl) hSubF1 hSteps
  obtain ⟨MX, X, hBaseX, hStepsX, hEquivX⟩ := build_quotient_tower tLen r D htLen1 hD3 Sub1
    hSub1_simp hSub1_dim1 hSub1_tree_edge hSub1_unique_lt q1 (fun _ => rfl) hSub1_W
    M SubF e1 he1_val hSubF1 rStep eSubStep SStep hStepSpec
  exact ⟨D, r, hD3, MX, X, hBaseX, hStepsX, fun P hiso hcol hPXD =>
    hSubF_to_F P hiso hcol (hEquivX P hiso hcol hPXD)⟩

end Aux361723.Start
end

section
open Finset Sum Function

namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H1

open Classical

def W {U : Type} [Fintype U] (S : Finset (Finset U)) : Set (U → ℝ) :=
  {x | x ∈ stdSimplex ℝ U ∧ ∃ s ∈ S, ∀ u, 0 < x u → u ∈ s}

def ev {U V : Type} [Fintype U] (pos : U → V → ℝ) (w : U → ℝ) : V → ℝ :=
  fun a => ∑ u, w u * pos u a

def Dl {V : Type} [Fintype V] (σ : Finset V) : Set (V → ℝ) :=
  {y | y ∈ stdSimplex ℝ V ∧ ∀ a, a ∉ σ → y a = 0}

def Bd {V : Type} [Fintype V] (σ : Finset V) : Set (V → ℝ) :=
  {y | y ∈ Dl σ ∧ ∃ a ∈ σ, y a = 0}

noncomputable def bary {V : Type} (σ : Finset V) : V → ℝ :=
  fun a => if a ∈ σ then (σ.card : ℝ)⁻¹ else 0

lemma bary_sum {V : Type} [Fintype V] {σ : Finset V} (hσ : σ.Nonempty) : ∑ a, bary σ a = 1 := by
  have hc : (σ.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hσ).ne'
  simp [bary, Finset.sum_ite_mem, hc]

lemma ev_smul {U V : Type} [Fintype U] (pos : U → V → ℝ) (v : U → ℝ) (c : ℝ) (a : V) :
    ev pos (fun u => c * v u) a = c * ev pos v a := by
  simp only [ev, Finset.mul_sum, mul_assoc]

lemma norm_mem {U : Type} [Fintype U] {S : Finset (Finset U)} {v : U → ℝ}
    (hv : ∀ u, 0 ≤ v u) (hs : ∃ s ∈ S, ∀ u, 0 < v u → u ∈ s) (hpos : 0 < ∑ u, v u) :
    (fun u => (∑ u, v u)⁻¹ * v u) ∈ W S := by
  obtain ⟨s, hsS, hs⟩ := hs
  refine ⟨⟨fun u => mul_nonneg (inv_nonneg.mpr hpos.le) (hv u), ?_⟩, s, hsS, fun u hu => hs u ?_⟩
  · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hpos.ne'
  · exact (pos_iff_pos_of_mul_pos hu).mp (inv_pos.mpr hpos)

lemma sum_eq_zero_all {U : Type} [Fintype U] {v : U → ℝ} (hv : ∀ u, 0 ≤ v u)
    (h : ∑ u, v u = 0) : ∀ u, v u = 0 := fun u =>
  (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hv u)).mp h u (Finset.mem_univ u)

lemma ev_nonneg {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} {pos : U → V → ℝ}
    {σ : Finset V} (h : Set.BijOn (ev pos) (W S) (Bd σ)) {v : U → ℝ}
    (hv : ∀ u, 0 ≤ v u) (hs : ∃ s ∈ S, ∀ u, 0 < v u → u ∈ s) (a : V) : 0 ≤ ev pos v a := by
  rcases (Finset.sum_nonneg fun u _ => hv u : 0 ≤ ∑ u, v u).eq_or_lt with h0 | hpos
  · have hz := sum_eq_zero_all hv h0.symm
    simp [ev, hz]
  · have h1 := (h.mapsTo (norm_mem hv hs hpos)).1.1.1 a
    rw [ev_smul] at h1
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hpos)).mp h1

lemma radial_le {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} {pos : U → V → ℝ}
    {σ : Finset V} (h : Set.BijOn (ev pos) (W S) (Bd σ)) {v1 v2 : U → ℝ}
    (hv1 : ∀ u, 0 ≤ v1 u) (hs1 : ∃ s ∈ S, ∀ u, 0 < v1 u → u ∈ s)
    (hv2 : ∀ u, 0 ≤ v2 u) (hs2 : ∃ s ∈ S, ∀ u, 0 < v2 u → u ∈ s)
    (heq : ∀ a, ev pos v1 a + (1 - ∑ u, v1 u) * bary σ a = ev pos v2 a + (1 - ∑ u, v2 u) * bary σ a) :
    ∑ u, v1 u ≤ ∑ u, v2 u := by
  by_contra hlt
  push Not at hlt
  have h20 : 0 ≤ ∑ u, v2 u := Finset.sum_nonneg fun u _ => hv2 u
  have hpos : 0 < ∑ u, v1 u := lt_of_le_of_lt h20 hlt
  obtain ⟨a, haσ, ha0⟩ := (h.mapsTo (norm_mem hv1 hs1 hpos)).2
  rw [ev_smul] at ha0
  have hz : ev pos v1 a = 0 := (mul_eq_zero.mp ha0).resolve_left (inv_pos.mpr hpos).ne'
  have h2 := ev_nonneg h hv2 hs2 a
  have hb : 0 < bary σ a := by
    simp only [bary, haσ, if_true]
    exact inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr ⟨a, haσ⟩)
  have h3 := heq a
  rw [hz] at h3
  nlinarith

lemma radial_inj {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} {pos : U → V → ℝ}
    {σ : Finset V} (h : Set.BijOn (ev pos) (W S) (Bd σ)) {v1 v2 : U → ℝ}
    (hv1 : ∀ u, 0 ≤ v1 u) (hs1 : ∃ s ∈ S, ∀ u, 0 < v1 u → u ∈ s)
    (hv2 : ∀ u, 0 ≤ v2 u) (hs2 : ∃ s ∈ S, ∀ u, 0 < v2 u → u ∈ s)
    (heq : ∀ a, ev pos v1 a + (1 - ∑ u, v1 u) * bary σ a = ev pos v2 a + (1 - ∑ u, v2 u) * bary σ a) :
    v1 = v2 := by
  have hsum : ∑ u, v1 u = ∑ u, v2 u :=
    le_antisymm (radial_le h hv1 hs1 hv2 hs2 heq) (radial_le h hv2 hs2 hv1 hs1 fun a => (heq a).symm)
  rcases (Finset.sum_nonneg fun u _ => hv1 u : 0 ≤ ∑ u, v1 u).eq_or_lt with h0 | hpos
  · funext u
    rw [sum_eq_zero_all hv1 h0.symm u, sum_eq_zero_all hv2 (hsum ▸ h0.symm) u]
  · have hpos2 : 0 < ∑ u, v2 u := hsum ▸ hpos
    have h1 := h.injOn (norm_mem hv1 hs1 hpos) (norm_mem hv2 hs2 hpos2) (by
      funext a
      rw [ev_smul, ev_smul, hsum]
      have := heq a
      rw [hsum] at this
      rw [add_right_cancel this])
    funext u
    have h2 := congrFun h1 u
    rw [hsum] at h2
    exact mul_left_cancel₀ (inv_pos.mpr hpos2).ne' h2

lemma radial_surj {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} {pos : U → V → ℝ}
    {σ : Finset V} (hσ : σ.Nonempty) (hS : S.Nonempty)
    (h : Set.BijOn (ev pos) (W S) (Bd σ)) {y : V → ℝ} (hy : y ∈ Dl σ) :
    ∃ v : U → ℝ, (∀ u, 0 ≤ v u) ∧ (∃ s ∈ S, ∀ u, 0 < v u → u ∈ s) ∧ ∑ u, v u ≤ 1 ∧
      ∀ a, ev pos v a + (1 - ∑ u, v u) * bary σ a = y a := by
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image σ y hσ
  have hn : (0 : ℝ) < σ.card := by exact_mod_cast Finset.card_pos.mpr hσ
  have hsumσ : ∑ a ∈ σ, y a = 1 := by
    rw [← hy.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy.2 a ha
  let l : ℝ := σ.card * y a0
  have hl0 : 0 ≤ l := mul_nonneg hn.le (hy.1.1 a0)
  have hl1 : l ≤ 1 := by
    have := Finset.card_nsmul_le_sum σ y (y a0) hmin
    rw [nsmul_eq_mul, hsumσ] at this; exact this
  have hlb : ∀ a ∈ σ, l * bary σ a = y a0 := by
    intro a ha
    simp only [l, bary, ha, if_true]; field_simp
  have hge : ∀ a, 0 ≤ y a - l * bary σ a := by
    intro a
    by_cases ha : a ∈ σ
    · rw [hlb a ha]; linarith [hmin a ha]
    · simp [bary, ha, hy.2 a ha]
  have hsumd : ∑ a, (y a - l * bary σ a) = 1 - l := by
    rw [Finset.sum_sub_distrib, hy.1.2, ← Finset.mul_sum, bary_sum hσ, mul_one]
  rcases hl1.eq_or_lt with h1 | hlt
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, by simp, fun a => ?_⟩
    · obtain ⟨s, hs⟩ := hS; exact ⟨s, hs, fun u hu => absurd hu (lt_irrefl _)⟩
    · have hz := sum_eq_zero_all hge (by rw [hsumd, h1, sub_self]) a
      rw [h1] at hz
      simp only [ev, zero_mul, Finset.sum_const_zero, zero_add, sub_zero]
      linarith
  · have hl : 0 < 1 - l := by linarith
    have hz : (fun a => (1 - l)⁻¹ * (y a - l * bary σ a)) ∈ Bd σ := by
      refine ⟨⟨⟨fun a => mul_nonneg (inv_nonneg.mpr hl.le) (hge a), ?_⟩, ?_⟩, a0, ha0, ?_⟩
      · rw [← Finset.mul_sum, hsumd]; exact inv_mul_cancel₀ hl.ne'
      · intro a ha; simp [bary, ha, hy.2 a ha]
      · dsimp only; rw [hlb a0 ha0, sub_self, mul_zero]
    obtain ⟨w, ⟨hw, s, hsS, hs⟩, hwz⟩ := h.surjOn hz
    have hsumv : ∑ u, (1 - l) * w u = 1 - l := by rw [← Finset.mul_sum, hw.2, mul_one]
    refine ⟨fun u => (1 - l) * w u, fun u => mul_nonneg hl.le (hw.1 u), ⟨s, hsS, fun u hu => hs u ?_⟩, ?_, ?_⟩
    · exact (pos_iff_pos_of_mul_pos hu).mp hl
    · rw [hsumv]; linarith
    · intro a
      rw [hsumv, ev_smul, hwz]
      field_simp
      ring

lemma staircase {U : Type} [Fintype U] [LinearOrder U] {v : U → ℝ} (hv : ∀ u, 0 ≤ v u) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l < ∑ u, v u) :
    ∃ (t : U) (b : U → ℝ), (∀ u, 0 ≤ b u) ∧ (∀ u, b u ≤ v u) ∧ ∑ u, b u = l ∧
      (∀ u, 0 < b u → u ≤ t) ∧ (∀ u, 0 < v u - b u → t ≤ u) := by
  let T : Finset U := univ.filter fun u => l ≤ ∑ u' ∈ univ.filter (· ≤ u), v u'
  have hUne : (univ : Finset U).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hl; linarith
  have hT : T.Nonempty := by
    refine ⟨univ.max' hUne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have : (univ.filter (· ≤ univ.max' hUne)) = (univ : Finset U) :=
      Finset.filter_true_of_mem fun u hu => Finset.le_max' _ u hu
    rw [this]; exact hl.le
  let t := T.min' hT
  have htT : l ≤ ∑ u' ∈ univ.filter (· ≤ t), v u' := (Finset.mem_filter.mp (T.min'_mem hT)).2
  have hsplit : ∑ u' ∈ univ.filter (· ≤ t), v u' = ∑ u' ∈ univ.filter (· < t), v u' + v t := by
    have : univ.filter (· ≤ t) = insert t (univ.filter (· < t)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; exact le_iff_eq_or_lt
    rw [this, Finset.sum_insert (by simp)]; ring
  have hlow : ∑ u' ∈ univ.filter (· < t), v u' ≤ l := by
    by_cases hne : (univ.filter (· < t)).Nonempty
    · let p := (univ.filter (· < t)).max' hne
      have hpt : p < t := (Finset.mem_filter.mp ((univ.filter (· < t)).max'_mem hne)).2
      have heq : univ.filter (· < t) = univ.filter (· ≤ p) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hu => Finset.le_max' _ u (by simp [hu]), fun hu => lt_of_le_of_lt hu hpt⟩
      have hpT : p ∉ T := fun hp => absurd (T.min'_le p hp) (not_le.mpr hpt)
      have : ¬ l ≤ ∑ u' ∈ univ.filter (· ≤ p), v u' := fun hh => hpT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      rw [heq]; exact (not_le.mp this).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hl0
  let e : ℝ := l - ∑ u' ∈ univ.filter (· < t), v u'
  refine ⟨t, fun u => if u < t then v u else if u = t then e else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; dsimp only; split_ifs
    · exact hv u
    · simp only [e]; linarith
    · exact le_rfl
  · intro u; dsimp only; split_ifs with h1 h2
    · exact le_rfl
    · subst h2; simp only [e]; linarith
    · exact hv u
  · have : ∀ u, (if u < t then v u else if u = t then e else 0) =
        (if u < t then v u else 0) + (if u = t then e else 0) := by
      intro u; by_cases h1 : u < t
      · simp [h1, h1.ne]
      · simp [h1]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.sum_filter]
    simp only [e]; ring
  · intro u; dsimp only; split_ifs with h1 h2
    · exact fun _ => h1.le
    · exact fun _ => h2.le
    · exact fun h => absurd h (lt_irrefl _)
  · intro u; dsimp only; split_ifs with h1 h2
    · intro h; simp at h
    · exact fun _ => h2.ge
    · exact fun _ => not_lt.mp h1

def Ty {U : Type} [LinearOrder U] (S : Finset (Finset U)) (a c : U → ℝ) (d : ℝ) : Prop :=
  ((∀ u, c u = 0) ∧ ∃ s ∈ S, ∀ u, 0 < a u → u ∈ s) ∨
  (d = 0 ∧ ∃ s ∈ S, ∃ t, (∀ u, 0 < a u → u ∈ s ∧ u ≤ t) ∧ ∀ u, 0 < c u → u ∈ s ∧ t ≤ u)

lemma stair_le {U : Type} [Fintype U] [LinearOrder U] {a1 c1 a2 c2 : U → ℝ}
    (ha1 : ∀ u, 0 ≤ a1 u) (hc1 : ∀ u, 0 ≤ c1 u) (ha2 : ∀ u, 0 ≤ a2 u) (hc2 : ∀ u, 0 ≤ c2 u)
    (hv : ∀ u, a1 u / 2 + c1 u = a2 u / 2 + c2 u) (hs : ∑ u, a1 u = ∑ u, a2 u) {t1 t2 : U}
    (h1a : ∀ u, 0 < a1 u → u ≤ t1) (h2c : ∀ u, 0 < c2 u → t2 ≤ u)
    (h2a : ∀ u, 0 < a2 u → u ≤ t2) (h1c : ∀ u, 0 < c1 u → t1 ≤ u) (ht : t1 ≤ t2) : a1 = a2 := by
  have hoff : ∀ u, u ≠ t2 → a1 u ≤ a2 u := by
    intro u hu
    rcases lt_or_gt_of_ne hu with h | h
    · have : c2 u = 0 := le_antisymm (not_lt.mp fun hh => absurd (h2c u hh) (not_le.mpr h)) (hc2 u)
      have := hv u; have := hc1 u; linarith
    · have : a1 u = 0 := le_antisymm (not_lt.mp fun hh => absurd (h1a u hh) (not_le.mpr (lt_of_le_of_lt ht h))) (ha1 u)
      rw [this]; exact ha2 u
  by_cases hle : a1 t2 ≤ a2 t2
  · have hall : ∀ u ∈ univ, a1 u ≤ a2 u := fun u _ => by
      by_cases hu : u = t2
      · subst hu; exact hle
      · exact hoff u hu
    funext u; exact (Finset.sum_eq_sum_iff_of_le hall).mp hs u (Finset.mem_univ u)
  · push Not at hle
    have h12 : t1 = t2 := le_antisymm ht (h1a t2 (lt_of_le_of_lt (ha2 t2) hle))
    subst h12
    have hge : ∀ u ∈ univ, a2 u ≤ a1 u := fun u _ => by
      by_cases hu : u = t1
      · subst hu; exact hle.le
      · rcases lt_or_gt_of_ne hu with h | h
        · have : c1 u = 0 := le_antisymm (not_lt.mp fun hh => absurd (h1c u hh) (not_le.mpr h)) (hc1 u)
          have := hv u; have := hc2 u; linarith
        · have : a2 u = 0 := le_antisymm (not_lt.mp fun hh => absurd (h2a u hh) (not_le.mpr h)) (ha2 u)
          rw [this]; exact ha1 u
    funext u; exact ((Finset.sum_eq_sum_iff_of_le hge).mp hs.symm u (Finset.mem_univ u)).symm

lemma split_inj {U : Type} [Fintype U] [LinearOrder U] {S : Finset (Finset U)} {a1 c1 a2 c2 : U → ℝ} {d1 d2 : ℝ}
    (ha1 : ∀ u, 0 ≤ a1 u) (hc1 : ∀ u, 0 ≤ c1 u) (ha2 : ∀ u, 0 ≤ a2 u) (hc2 : ∀ u, 0 ≤ c2 u)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (h1 : ∑ u, c1 u + d1 + ∑ u, a1 u = 1) (h2 : ∑ u, c2 u + d2 + ∑ u, a2 u = 1)
    (hT1 : Ty S a1 c1 d1) (hT2 : Ty S a2 c2 d2)
    (hv : ∀ u, a1 u / 2 + c1 u = a2 u / 2 + c2 u) : a1 = a2 ∧ c1 = c2 ∧ d1 = d2 := by
  have hvs : (∑ u, a1 u) / 2 + ∑ u, c1 u = (∑ u, a2 u) / 2 + ∑ u, c2 u := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => hv u
  have hA1 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset U)) => hc1 u
  have hA2 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset U)) => hc2 u
  have fin : a1 = a2 → a1 = a2 ∧ c1 = c2 ∧ d1 = d2 := by
    intro h
    subst h
    have hc : c1 = c2 := by funext u; linarith [hv u]
    subst hc
    exact ⟨rfl, rfl, by linarith⟩
  have czero : (∀ u, c1 u = 0) → (∀ u, c2 u = 0) → a1 = a2 := by
    intro h h'; funext u; have := hv u; rw [h u, h' u] at this; linarith
  apply fin
  rcases hT1 with ⟨hz1, _⟩ | ⟨hz1, s1, _, t1, h1a, h1c⟩
  · have e1 : ∑ u, c1 u = 0 := Finset.sum_eq_zero fun u _ => hz1 u
    rcases hT2 with ⟨hz2, _⟩ | ⟨hz2, _⟩
    · exact czero hz1 hz2
    · exact czero hz1 (sum_eq_zero_all hc2 (by linarith))
  · rcases hT2 with ⟨hz2, _⟩ | ⟨hz2, s2, _, t2, h2a, h2c⟩
    · have e2 : ∑ u, c2 u = 0 := Finset.sum_eq_zero fun u _ => hz2 u
      exact czero (sum_eq_zero_all hc1 (by linarith)) hz2
    · have hs : ∑ u, a1 u = ∑ u, a2 u := by linarith
      rcases le_total t1 t2 with ht | ht
      · exact stair_le ha1 hc1 ha2 hc2 hv hs (fun u h => (h1a u h).2) (fun u h => (h2c u h).2)
          (fun u h => (h2a u h).2) (fun u h => (h1c u h).2) ht
      · exact (stair_le ha2 hc2 ha1 hc1 (fun u => (hv u).symm) hs.symm (fun u h => (h2a u h).2)
          (fun u h => (h1c u h).2) (fun u h => (h1a u h).2) (fun u h => (h2c u h).2) ht).symm

lemma split_surj {U : Type} [Fintype U] [LinearOrder U] {S : Finset (Finset U)} {v : U → ℝ}
    (hv : ∀ u, 0 ≤ v u) (hs : ∃ s ∈ S, ∀ u, 0 < v u → u ∈ s) (h1 : ∑ u, v u ≤ 1) :
    ∃ (a c : U → ℝ) (d : ℝ), (∀ u, 0 ≤ a u) ∧ (∀ u, 0 ≤ c u) ∧ 0 ≤ d ∧
      ∑ u, c u + d + ∑ u, a u = 1 ∧ Ty S a c d ∧ ∀ u, a u / 2 + c u = v u := by
  obtain ⟨s, hsS, hs⟩ := hs
  by_cases hhalf : ∑ u, v u ≤ 1 / 2
  · refine ⟨fun u => 2 * v u, fun _ => 0, 1 - 2 * ∑ u, v u, fun u => by have := hv u; positivity, fun _ => le_rfl,
      by linarith, ?_, Or.inl ⟨fun _ => rfl, s, hsS, fun u hu => hs u (by linarith)⟩, fun u => by ring⟩
    rw [← Finset.mul_sum]; simp
  · push Not at hhalf
    obtain ⟨t, b, hb0, hbv, hbs, hbt, hct⟩ := staircase hv (l := 1 - ∑ u, v u) (by linarith) (by linarith)
    refine ⟨fun u => 2 * b u, fun u => v u - b u, 0, fun u => by have := hb0 u; positivity,
      fun u => by linarith [hbv u], le_rfl, ?_, Or.inr ⟨rfl, s, hsS, t, ?_, ?_⟩, fun u => by ring⟩
    · rw [← Finset.mul_sum, Finset.sum_sub_distrib, hbs]; ring
    · intro u hu
      have hu' : 0 < b u := by linarith
      exact ⟨hs u (lt_of_lt_of_le hu' (hbv u)), hbt u hu'⟩
    · intro u hu
      exact ⟨hs u (by linarith [hb0 u]), hct u hu⟩

noncomputable def cc {m r : ℕ} (S : Finset (Finset (Fin m))) (i : Fin r) :
    Finset (Finset (Fin m ⊕ Fin r × Option (Fin m))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ S.image (image inl) ∨ ∃ σ ∈ S,
      s ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) ∨
      ∃ t, s ⊆ (σ.filter (· ≤ t)).image (fun u => inr (i, some u)) ∪ (σ.filter (t ≤ ·)).image inl)

lemma mem_cc {m r : ℕ} {S : Finset (Finset (Fin m))} {i : Fin r}
    {s : Finset (Fin m ⊕ Fin r × Option (Fin m))} :
    s ∈ cc S i ↔ s.Nonempty ∧
    (s ∈ S.image (image inl) ∨ ∃ σ ∈ S,
      s ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) ∨
      ∃ t, s ⊆ (σ.filter (· ≤ t)).image (fun u => inr (i, some u)) ∪ (σ.filter (t ≤ ·)).image inl) := by
  unfold cc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma sum_cell {m r : ℕ} (i : Fin r) (g : Fin m ⊕ Fin r × Option (Fin m) → ℝ)
    (h : ∀ i' o, i' ≠ i → g (inr (i', o)) = 0) :
    ∑ p, g p = ∑ u, g (inl u) + g (inr (i, none)) + ∑ u, g (inr (i, some u)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i, Fintype.sum_option, add_assoc]
  · intro i' _ hi'; exact Finset.sum_eq_zero fun o _ => h i' o hi'
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma mem_W_cc {m r : ℕ} {S : Finset (Finset (Fin m))} (hS : ∀ s ∈ S, s.Nonempty) {i : Fin r}
    {x : Fin m ⊕ Fin r × Option (Fin m) → ℝ} :
    x ∈ W (cc S i) ↔ (∀ p, 0 ≤ x p) ∧ (∀ i' o, i' ≠ i → x (inr (i', o)) = 0) ∧
      ∑ u, x (inl u) + x (inr (i, none)) + ∑ u, x (inr (i, some u)) = 1 ∧
      Ty S (fun u => x (inr (i, some u))) (fun u => x (inl u)) (x (inr (i, none))) := by
  have z : ∀ {p}, (∀ p, 0 ≤ x p) → ¬ 0 < x p → x p = 0 := fun h0 h => le_antisymm (not_lt.mp h) (h0 _)
  constructor
  · rintro ⟨⟨h0, hsum⟩, s, hs, hsupp⟩
    have hs' := (mem_cc.mp hs).2
    have hoff : ∀ i' o, i' ≠ i → x (inr (i', o)) = 0 := by
      intro i' o hi'
      refine z h0 fun hp => hi' ?_
      have hm := hsupp _ hp
      rcases hs' with hB | ⟨σ, _, hc | ⟨t, hc⟩⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hB; simp at hm
      · have := hc hm; simp at this; tauto
      · have := hc hm; simp at this; tauto
    refine ⟨h0, hoff, by rw [← sum_cell i x hoff]; exact hsum, ?_⟩
    rcases hs' with hB | ⟨σ, hσ, hc | ⟨t, hc⟩⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hB
      right
      refine ⟨z h0 fun hp => by simpa using hsupp _ hp, w, hw, w.min' (hS w hw), ?_, ?_⟩
      · intro u hu; exact absurd (hsupp _ hu) (by simp)
      · intro u hu
        have hm : u ∈ w := by simpa using hsupp _ hu
        exact ⟨hm, Finset.min'_le w u hm⟩
    · left
      refine ⟨fun u => z h0 fun hp => by simpa using hc (hsupp _ hp), σ, hσ, fun u hu => ?_⟩
      simpa using hc (hsupp _ hu)
    · right
      refine ⟨z h0 fun hp => by simpa using hc (hsupp _ hp), σ, hσ, t, fun u hu => ?_, fun u hu => ?_⟩
      · simpa using hc (hsupp _ hu)
      · simpa using hc (hsupp _ hu)
  · rintro ⟨h0, hoff, hsum, hT⟩
    have hsum' : ∑ p, x p = 1 := by rw [sum_cell i x hoff]; exact hsum
    refine ⟨⟨h0, hsum'⟩, ?_⟩
    let s : Finset (Fin m ⊕ Fin r × Option (Fin m)) := univ.filter fun p => 0 < x p
    have hsne : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ∑ p, x p = 0 := Finset.sum_eq_zero fun p _ => z h0 fun hp => by
        have : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        rw [hne] at this; simp at this
      linarith
    refine ⟨s, mem_cc.mpr ⟨hsne, Or.inr ?_⟩, fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    rcases hT with ⟨hc, σ, hσ, ha⟩ | ⟨hd, σ, hσ, t, ha, hc⟩
    · refine ⟨σ, hσ, Or.inl ?_⟩
      intro p hp
      have hp' : 0 < x p := (Finset.mem_filter.mp hp).2
      rcases p with u | ⟨i', _ | u⟩
      · have hcu : x (inl u) = 0 := hc u
        rw [hcu] at hp'; exact absurd hp' (lt_irrefl _)
      · by_cases hi : i' = i
        · subst hi; simp
        · rw [hoff i' _ hi] at hp'; exact absurd hp' (lt_irrefl _)
      · by_cases hi : i' = i
        · subst hi; simpa using ha u hp'
        · rw [hoff i' _ hi] at hp'; exact absurd hp' (lt_irrefl _)
    · refine ⟨σ, hσ, Or.inr ⟨t, ?_⟩⟩
      intro p hp
      have hp' : 0 < x p := (Finset.mem_filter.mp hp).2
      rcases p with u | ⟨i', _ | u⟩
      · simpa using hc u hp'
      · by_cases hi : i' = i
        · subst hi; rw [hd] at hp'; exact absurd hp' (lt_irrefl _)
        · rw [hoff i' _ hi] at hp'; exact absurd hp' (lt_irrefl _)
      · by_cases hi : i' = i
        · subst hi; simpa using ha u hp'
        · rw [hoff i' _ hi] at hp'; exact absurd hp' (lt_irrefl _)

noncomputable def posC {m r : ℕ} {V : Type} (pos : Fin m → V → ℝ) (σ : Fin r → Finset V) :
    Fin m ⊕ Fin r × Option (Fin m) → V → ℝ
  | inl u => pos u
  | inr (i, none) => bary (σ i)
  | inr (i, some u) => fun a => (pos u a + bary (σ i) a) / 2

lemma ev_posC {m r : ℕ} {V : Type} (pos : Fin m → V → ℝ) (σ : Fin r → Finset V) (i : Fin r)
    {x : Fin m ⊕ Fin r × Option (Fin m) → ℝ} (hoff : ∀ i' o, i' ≠ i → x (inr (i', o)) = 0)
    (hsum : ∑ u, x (inl u) + x (inr (i, none)) + ∑ u, x (inr (i, some u)) = 1) (a : V) :
    ev (posC pos σ) x a = ev pos (fun u => x (inr (i, some u)) / 2 + x (inl u)) a +
      (1 - ∑ u, (x (inr (i, some u)) / 2 + x (inl u))) * bary (σ i) a := by
  have h1 := sum_cell i (fun p => x p * posC pos σ p a) (fun i' o hi' => by simp [hoff i' o hi'])
  have h2 : ∑ u, x (inr (i, some u)) * ((pos u a + bary (σ i) a) / 2) =
      ∑ u, x (inr (i, some u)) / 2 * pos u a + (∑ u, x (inr (i, some u))) / 2 * bary (σ i) a := by
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have h3 : ev pos (fun u => x (inr (i, some u)) / 2 + x (inl u)) a =
      ∑ u, x (inr (i, some u)) / 2 * pos u a + ∑ u, x (inl u) * pos u a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have h4 : ∑ u, (x (inr (i, some u)) / 2 + x (inl u)) = (∑ u, x (inr (i, some u))) / 2 + ∑ u, x (inl u) := by
    rw [Finset.sum_add_distrib, Finset.sum_div]
  have h5 : x (inr (i, none)) = 1 - ∑ u, x (inl u) - ∑ u, x (inr (i, some u)) := by linarith
  rw [h3, h4]
  unfold ev
  rw [h1]
  simp only [posC]
  rw [h2, h5]
  ring

lemma ty_supp {m : ℕ} {S : Finset (Finset (Fin m))} {a c : Fin m → ℝ} {d : ℝ}
    (ha : ∀ u, 0 ≤ a u) (hT : Ty S a c d) : ∃ s ∈ S, ∀ u, 0 < a u / 2 + c u → u ∈ s := by
  rcases hT with ⟨hc, s, hs, h⟩ | ⟨_, s, hs, t, h1, h2⟩
  · exact ⟨s, hs, fun u hu => h u (by rw [hc u] at hu; linarith)⟩
  · refine ⟨s, hs, fun u hu => ?_⟩
    by_cases h' : 0 < a u
    · exact (h1 u h').1
    · exact (h2 u (by linarith)).1

theorem cell_bij {m r : ℕ} {V : Type} [Fintype V] {S : Finset (Finset (Fin m))}
    (hS : ∀ s ∈ S, s.Nonempty) (hSne : S.Nonempty) {pos : Fin m → V → ℝ} {σ : Fin r → Finset V} {i : Fin r}
    (hσ : (σ i).Nonempty) (h : Set.BijOn (ev pos) (W S) (Bd (σ i))) :
    Set.BijOn (ev (posC pos σ)) (W (cc S i)) (Dl (σ i)) := by
  have hvn : ∀ {x : Fin m ⊕ Fin r × Option (Fin m) → ℝ}, (∀ p, 0 ≤ x p) →
      ∀ u, 0 ≤ x (inr (i, some u)) / 2 + x (inl u) := fun h0 u => by
    have := h0 (inr (i, some u)); have := h0 (inl u); linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h0, hoff, hsum, hT⟩ := (mem_W_cc hS).mp hx
    have hev := ev_posC pos σ i hoff hsum
    have hsupp := ty_supp (fun u => h0 (inr (i, some u))) hT
    have hv1 : ∑ u, (x (inr (i, some u)) / 2 + x (inl u)) ≤ 1 := by
      have e1 : ∑ u, (x (inr (i, some u)) / 2 + x (inl u)) = (∑ u, x (inr (i, some u))) / 2 + ∑ u, x (inl u) := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
      have e2 : 0 ≤ ∑ u, x (inr (i, some u)) := Finset.sum_nonneg fun u _ => h0 _
      have e3 := h0 (inr (i, none))
      rw [e1]; linarith
    have hb0 : ∀ a, 0 ≤ bary (σ i) a := fun a => by unfold bary; split_ifs <;> positivity
    rcases (Finset.sum_nonneg fun u _ => hvn h0 u : 0 ≤ ∑ u, (x (inr (i, some u)) / 2 + x (inl u))).eq_or_lt with hz | hpos
    · have hall := sum_eq_zero_all (hvn h0) hz.symm
      have he : ev (posC pos σ) x = bary (σ i) := by
        funext a; rw [hev a, ← hz]; simp [ev, hall]
      rw [he]
      exact ⟨⟨hb0, bary_sum hσ⟩, fun a ha => by simp [bary, ha]⟩
    · have hB := (h.mapsTo (norm_mem (hvn h0) hsupp hpos)).1
      have hz : ∀ a, ev pos (fun u => x (inr (i, some u)) / 2 + x (inl u)) a =
          (∑ u, (x (inr (i, some u)) / 2 + x (inl u))) *
            ev pos (fun u => (∑ u, (x (inr (i, some u)) / 2 + x (inl u)))⁻¹ * (x (inr (i, some u)) / 2 + x (inl u))) a := by
        intro a; rw [ev_smul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      refine ⟨⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
      · rw [hev a, hz a]
        exact add_nonneg (mul_nonneg hpos.le (hB.1.1 a)) (mul_nonneg (by linarith) (hb0 a))
      · rw [Finset.sum_congr rfl fun a _ => hev a, Finset.sum_add_distrib, ← Finset.mul_sum, bary_sum hσ,
          Finset.sum_congr rfl fun a _ => hz a, ← Finset.mul_sum, hB.1.2]; ring
      · rw [hev a, hz a, hB.2 a ha]; simp [bary, ha]
  · intro x hx y hy hxy
    obtain ⟨h0, hoff, hsum, hT⟩ := (mem_W_cc hS).mp hx
    obtain ⟨h0', hoff', hsum', hT'⟩ := (mem_W_cc hS).mp hy
    have hv := radial_inj h (hvn h0) (ty_supp (fun u => h0 (inr (i, some u))) hT)
      (hvn h0') (ty_supp (fun u => h0' (inr (i, some u))) hT') (fun a => by
        rw [← ev_posC pos σ i hoff hsum a, ← ev_posC pos σ i hoff' hsum' a, hxy])
    obtain ⟨e1, e2, e3⟩ := split_inj (fun u => h0 (inr (i, some u))) (fun u => h0 (inl u))
      (fun u => h0' (inr (i, some u))) (fun u => h0' (inl u)) (h0 _) (h0' _) hsum hsum' hT hT' (fun u => congrFun hv u)
    funext p
    rcases p with u | ⟨i', o⟩
    · exact congrFun e2 u
    · by_cases hi : i' = i
      · subst hi
        rcases o with _ | u
        · exact e3
        · exact congrFun e1 u
      · rw [hoff i' o hi, hoff' i' o hi]
  · intro y hy
    obtain ⟨v, hv0, hvs, hv1, hvy⟩ := radial_surj hσ hSne h hy
    obtain ⟨a, c, d, ha, hc, hd, hsum, hT, hacv⟩ := split_surj hv0 hvs hv1
    let x : Fin m ⊕ Fin r × Option (Fin m) → ℝ := fun
      | inl u => c u
      | inr (i', none) => if i' = i then d else 0
      | inr (i', some u) => if i' = i then a u else 0
    have hx1 : ∀ u, x (inr (i, some u)) = a u := fun u => by simp [x]
    have hx2 : ∀ u, x (inl u) = c u := fun u => rfl
    have hx3 : x (inr (i, none)) = d := by simp [x]
    have hoff : ∀ i' o, i' ≠ i → x (inr (i', o)) = 0 := by
      intro i' o hi; rcases o with _ | u <;> simp [x, hi]
    have hsum' : ∑ u, x (inl u) + x (inr (i, none)) + ∑ u, x (inr (i, some u)) = 1 := by
      simp only [hx1, hx2, hx3]; exact hsum
    refine ⟨x, (mem_W_cc hS).mpr ⟨?_, hoff, hsum', by simp only [hx1, hx2, hx3]; exact hT⟩, ?_⟩
    · rintro (u | ⟨i', _ | u⟩)
      · exact hc u
      · simp only [x]; split_ifs; exacts [hd, le_rfl]
      · simp only [x]; split_ifs; exacts [ha u, le_rfl]
    · funext b
      rw [ev_posC pos σ i hoff hsum' b]
      simp only [hx1, hx2, hacv]
      exact hvy b

theorem relabel_bij {U B V : Type} [Fintype U] [Fintype B] [DecidableEq B] {S : Finset (Finset U)} {f : U → B}
    (hf : Function.Injective f) {pos : U → V → ℝ} {posB : B → V → ℝ} (hpos : ∀ u, posB (f u) = pos u)
    {Y : Set (V → ℝ)} (h : Set.BijOn (ev pos) (W S) Y) :
    Set.BijOn (ev posB) (W (S.image (Finset.image f))) Y := by
  have hsum : ∀ {x : B → ℝ}, (∀ b, b ∉ Set.range f → x b = 0) → ∀ a, ev posB x a = ev pos (x ∘ f) a := by
    intro x hx a
    symm
    refine Fintype.sum_of_injective f hf _ _ (fun b hb => by simp [hx b hb]) (fun u => by simp [hpos])
  have hrange : ∀ {x : B → ℝ}, x ∈ W (S.image (Finset.image f)) → ∀ b, b ∉ Set.range f → x b = 0 := by
    rintro x ⟨hx, s, hs, hsupp⟩ b hb
    obtain ⟨s0, _, rfl⟩ := Finset.mem_image.mp hs
    refine le_antisymm (not_lt.mp fun hp => hb ?_) (hx.1 b)
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hsupp b hp); exact ⟨u, hu⟩
  have hpull : ∀ {x : B → ℝ}, x ∈ W (S.image (Finset.image f)) → x ∘ f ∈ W S := by
    intro x hx
    have hr := hrange hx
    obtain ⟨hx, s, hs, hsupp⟩ := hx
    obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨⟨fun u => hx.1 _, ?_⟩, s0, hs0, fun u hu => ?_⟩
    · rw [← hx.2]
      exact Fintype.sum_of_injective f hf _ _ (fun b hb => hr b hb) (fun u => rfl)
    · obtain ⟨u', hu', he⟩ := Finset.mem_image.mp (hsupp _ hu); exact hf he ▸ hu'
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [show ev posB x = ev pos (x ∘ f) from funext (hsum (hrange hx))]
    exact h.mapsTo (hpull hx)
  · intro x hx y hy hxy
    have := h.injOn (hpull hx) (hpull hy) (by
      rw [← show ev posB x = ev pos (x ∘ f) from funext (hsum (hrange hx)),
        ← show ev posB y = ev pos (y ∘ f) from funext (hsum (hrange hy))]; exact hxy)
    funext b
    by_cases hb : b ∈ Set.range f
    · obtain ⟨u, rfl⟩ := hb; exact congrFun this u
    · rw [hrange hx b hb, hrange hy b hb]
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := h.surjOn hy
    let x : B → ℝ := Function.extend f w 0
    have hxf : x ∘ f = w := funext fun u => hf.extend_apply w 0 u
    have hx0 : ∀ b, b ∉ Set.range f → x b = 0 := fun b hb => Function.extend_apply' w (0 : B → ℝ) b (by simpa using hb)
    obtain ⟨hw1, s, hs, hsupp⟩ := hw
    refine ⟨x, ⟨⟨fun b => ?_, ?_⟩, s.image f, Finset.mem_image_of_mem _ hs, fun b hb => ?_⟩, ?_⟩
    · by_cases hb : b ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hb; rw [show x (f u) = w u from congrFun hxf u]; exact hw1.1 u
      · rw [hx0 b hb]
    · rw [← hw1.2]; symm
      exact Fintype.sum_of_injective f hf _ _ hx0 (fun u => (congrFun hxf u).symm)
    · by_cases hb' : b ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hb'
        rw [show x (f u) = w u from congrFun hxf u] at hb
        exact Finset.mem_image_of_mem _ (hsupp u hb)
      · rw [hx0 b hb'] at hb; exact absurd hb (lt_irrefl _)
    · rw [show ev posB x = ev pos (x ∘ f) from funext (hsum hx0), hxf]

lemma W_mono {U : Type} [Fintype U] {S T : Finset (Finset U)} (h : S ⊆ T) : W S ⊆ W T := by
  rintro x ⟨hx, s, hs, hsupp⟩; exact ⟨hx, s, h hs, hsupp⟩

theorem glue_bij {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] {pos : U → V → ℝ} (C : Finset V → Finset (Finset U))
    {j : ℕ} {σ : Finset V} (hσ : σ.card = j + 2)
    (hmono : ∀ τ ρ, τ ⊆ ρ → ρ ⊆ σ → ρ.card ≤ j + 1 → τ.Nonempty → C τ ⊆ C ρ)
    (hb : ∀ τ, τ ⊆ σ → τ.Nonempty → τ.card ≤ j + 1 → Set.BijOn (ev pos) (W (C τ)) (Dl τ)) :
    Set.BijOn (ev pos) (W ((σ.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion C)) (Bd σ) := by
  have hget : ∀ {w : U → ℝ}, w ∈ W ((σ.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion C) →
      ∃ τ, τ ⊆ σ ∧ τ.Nonempty ∧ τ.card ≤ j + 1 ∧ w ∈ W (C τ) := by
    rintro w ⟨hw, s, hs, hsupp⟩
    obtain ⟨τ, hτ, hsτ⟩ := Finset.mem_biUnion.mp hs
    have hτ' := Finset.mem_filter.mp hτ
    exact ⟨τ, Finset.mem_powerset.mp hτ'.1, hτ'.2.1, hτ'.2.2, hw, s, hsτ, hsupp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨τ, hτσ, hτne, hτc, hwτ⟩ := hget hw
    have hy := (hb τ hτσ hτne hτc).mapsTo hwτ
    refine ⟨⟨hy.1, fun a ha => hy.2 a fun h => ha (hτσ h)⟩, ?_⟩
    obtain ⟨a, haσ, haτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := τ) (t := σ) (by omega)
    exact ⟨a, haσ, hy.2 a haτ⟩
  · intro w1 hw1 w2 hw2 heq
    obtain ⟨τ1, h1σ, h1ne, h1c, hw1'⟩ := hget hw1
    obtain ⟨τ2, h2σ, h2ne, h2c, hw2'⟩ := hget hw2
    have hy1 := (hb τ1 h1σ h1ne h1c).mapsTo hw1'
    have hy2 := (hb τ2 h2σ h2ne h2c).mapsTo hw2'
    rw [← heq] at hy2
    have hy : ev pos w1 ∈ Dl (τ1 ∩ τ2) := by
      refine ⟨hy1.1, fun a ha => ?_⟩
      by_cases h : a ∈ τ1
      · exact hy2.2 a fun h' => ha (Finset.mem_inter.mpr ⟨h, h'⟩)
      · exact hy1.2 a h
    have hne : (τ1 ∩ τ2).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ∑ a, ev pos w1 a = 0 := Finset.sum_eq_zero fun a _ => hy.2 a (by simp [hne])
      rw [hy1.1.2] at this; exact one_ne_zero this
    have hsub1 : τ1 ∩ τ2 ⊆ τ1 := Finset.inter_subset_left
    have hsub2 : τ1 ∩ τ2 ⊆ τ2 := Finset.inter_subset_right
    obtain ⟨w, hw, hwy⟩ := (hb _ (hsub1.trans h1σ) hne ((Finset.card_le_card hsub1).trans h1c)).surjOn hy
    have e1 : w = w1 := (hb τ1 h1σ h1ne h1c).injOn (W_mono (hmono _ _ hsub1 h1σ h1c hne) hw) hw1' hwy
    have e2 : w = w2 := (hb τ2 h2σ h2ne h2c).injOn (W_mono (hmono _ _ hsub2 h2σ h2c hne) hw) hw2' (hwy.trans heq)
    rw [← e1, e2]
  · rintro y ⟨hy, a, haσ, ha0⟩
    have hc : (σ.erase a).card = j + 1 := by rw [Finset.card_erase_of_mem haσ, hσ]; rfl
    have hne : (σ.erase a).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw, hwy⟩ := (hb (σ.erase a) (Finset.erase_subset _ _) hne hc.le).surjOn (a := y) ⟨hy.1, fun b hb => by
      by_cases h : b = a
      · subst h; exact ha0
      · exact hy.2 b fun h' => hb (Finset.mem_erase.mpr ⟨h, h'⟩)⟩
    exact ⟨w, W_mono (Finset.subset_biUnion_of_mem C (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _), hne, hc.le⟩)) hw, hwy⟩

def Cx {U : Type} (S : Finset (Finset U)) : Prop :=
  ∀ s ∈ S, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ S

lemma cx_image {U B : Type} [DecidableEq B] {S : Finset (Finset U)} (hS : Cx S) (f : U → B) :
    Cx (S.image (Finset.image f)) := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
  refine ⟨(hS s0 hs0).1.image _, fun t hts ht => ?_⟩
  obtain ⟨t0, ht0, rfl⟩ := Finset.subset_image_iff.mp hts
  exact Finset.mem_image_of_mem _ ((hS s0 hs0).2 t0 ht0 (Finset.image_nonempty.mp ht))

lemma cx_cc {m r : ℕ} {S : Finset (Finset (Fin m))} (hS : Cx S) (i : Fin r) : Cx (cc S i) := by
  intro s hs
  obtain ⟨hne, h⟩ := mem_cc.mp hs
  refine ⟨hne, fun t hts ht => mem_cc.mpr ⟨ht, ?_⟩⟩
  rcases h with hB | ⟨σ, hσ, hc | ⟨k, hc⟩⟩
  · exact Or.inl (cx_image hS inl s hB |>.2 t hts ht)
  · exact Or.inr ⟨σ, hσ, Or.inl (hts.trans hc)⟩
  · exact Or.inr ⟨σ, hσ, Or.inr ⟨k, hts.trans hc⟩⟩

lemma cx_biUnion {U V : Type} [DecidableEq U] {T : Finset V} {C : V → Finset (Finset U)} (h : ∀ τ ∈ T, Cx (C τ)) :
    Cx (T.biUnion C) := by
  intro s hs
  obtain ⟨τ, hτ, hsτ⟩ := Finset.mem_biUnion.mp hs
  exact ⟨(h τ hτ s hsτ).1, fun t hts ht => Finset.mem_biUnion.mpr ⟨τ, hτ, (h τ hτ s hsτ).2 t hts ht⟩⟩

def Inv {N m : ℕ} (F : Finset (Finset (Fin N))) (k : ℕ) (C : Finset (Fin N) → Finset (Finset (Fin m)))
    (pos : Fin m → Fin N → ℝ) : Prop :=
  (∀ σ ∈ F, σ.card ≤ k → Cx (C σ) ∧ Set.BijOn (ev pos) (W (C σ)) (Dl σ)) ∧
  ∀ ρ ∈ F, ρ.card ≤ k → ∀ τ ⊆ ρ, τ.Nonempty → C τ ⊆ C ρ

noncomputable def bdS {N m : ℕ} (C : Finset (Fin N) → Finset (Finset (Fin m))) (j : ℕ) (σ : Finset (Fin N)) :
    Finset (Finset (Fin m)) :=
  (σ.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion C

lemma pos_zero {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} (hS : Cx S)
    {pos : U → V → ℝ} {τ : Finset V} (h : Set.BijOn (ev pos) (W S) (Dl τ)) {s : Finset U} (hs : s ∈ S)
    {u : U} (hu : u ∈ s) {a : V} (ha : a ∉ τ) : pos u a = 0 := by
  have hu1 : ({u} : Finset U) ∈ S := (hS s hs).2 {u} (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
  have hw : (Pi.single u (1 : ℝ) : U → ℝ) ∈ W S := by
    refine ⟨single_mem_stdSimplex ℝ u, {u}, hu1, fun v hv => ?_⟩
    by_contra hne
    rw [Pi.single_eq_of_ne (by simpa using hne)] at hv; exact lt_irrefl _ hv
  have := (h.mapsTo hw).2 a ha
  simpa [ev, Pi.single_apply] using this

def Rel {N : ℕ} (F : Finset (Finset (Fin N))) (j m m' : ℕ) (C : Finset (Fin N) → Finset (Finset (Fin m)))
    (C' : Finset (Fin N) → Finset (Finset (Fin m'))) : Prop :=
  ∃ (r' : ℕ) (eC : Fin r' ≃ F.filter (·.card = j + 2)) (eS : (Fin m ⊕ Fin r' × Option (Fin m)) ≃ Fin m'),
  (∀ u, (eS (inl u)).1 = u.1) ∧ (∀ i, ∀ σ ∈ bdS C j (eC i).1, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ bdS C j (eC i).1) ∧
  (∀ σ ∈ F, σ.card ≤ j + 1 → C' σ = (C σ).image (image (eS ∘ inl))) ∧
  (∀ i, C' (eC i).1 = (cc (bdS C j (eC i).1) i).image (image eS)) ∧
  ∃ (ψ : Fin r' → Fin m → Option (Fin (j + 1)) → ℝ)
    (hΨ : ∀ i, C(↥(W (bdS C j (eC i).1)), ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
    (∀ i, ∀ σ ∈ bdS C j (eC i).1, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧
    (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)

lemma psi_exists {N m j : ℕ} {S : Finset (Finset (Fin m))} {pos : Fin m → Fin N → ℝ} {σ : Finset (Fin N)}
    (hσ : σ.card = j + 2) (h : Set.BijOn (ev pos) (W S) (Bd σ))
    (hz : ∀ s ∈ S, ∃ a ∈ σ, ∀ u ∈ s, pos u a = 0) :
    ∃ (ψ : Fin m → Option (Fin (j + 1)) → ℝ)
      (hΨ : C(↥(W S), ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
      (∀ s ∈ S, ∃ a, ∀ u ∈ s, ψ u a = 0) ∧ (∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective hΨ := by
  have hcard : Fintype.card (Option (Fin (j + 1))) = Fintype.card σ := by simp [hσ]
  let g : Option (Fin (j + 1)) ≃ σ := Fintype.equivOfCardEq hcard
  have hmem : ∀ y ∈ Bd σ, (fun o => y (g o).1) ∈ {x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0} := by
    rintro y ⟨⟨hy, hy0⟩, a, ha, hya⟩
    refine ⟨⟨fun o => hy.1 _, ?_⟩, g.symm ⟨a, ha⟩, by dsimp only; rw [g.apply_symm_apply]; exact hya⟩
    rw [Equiv.sum_comp g (fun x : σ => y x.1), Finset.sum_coe_sort σ y, ← hy.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy0 a ha
  refine ⟨fun u o => pos u (g o).1,
    ⟨fun x => ⟨fun o => ev pos x.1 (g o).1, hmem _ (h.mapsTo x.2)⟩, ?_⟩, ?_, fun x a => rfl, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun o => ?_) _
    exact continuous_finset_sum _ fun u _ => ((continuous_apply u).comp continuous_subtype_val).mul continuous_const
  · intro s hs
    obtain ⟨a, ha, hu⟩ := hz s hs
    exact ⟨g.symm ⟨a, ha⟩, fun u hus => by
      change pos u (g (g.symm ⟨a, ha⟩)).1 = 0
      rw [g.apply_symm_apply]; exact hu u hus⟩
  · intro x y hxy
    apply Subtype.ext
    refine h.injOn x.2 y.2 (funext fun a => ?_)
    by_cases ha : a ∈ σ
    · have := congrFun (congrArg Subtype.val hxy) (g.symm ⟨a, ha⟩)
      change ev pos x.1 (g (g.symm ⟨a, ha⟩)).1 = ev pos y.1 (g (g.symm ⟨a, ha⟩)).1 at this
      rwa [g.apply_symm_apply] at this
    · rw [(h.mapsTo x.2).1.2 a ha, (h.mapsTo y.2).1.2 a ha]
  · rintro ⟨z, hz, o, ho⟩
    let y : Fin N → ℝ := fun a => if ha : a ∈ σ then z (g.symm ⟨a, ha⟩) else 0
    have hyg : ∀ o, y (g o).1 = z o := fun o => by simp [y]
    have hy0 : ∀ a, a ∉ σ → y a = 0 := fun a ha => by simp [y, ha]
    have hy : y ∈ Bd σ := by
      refine ⟨⟨⟨fun a => ?_, ?_⟩, hy0⟩, (g o).1, (g o).2, by rw [hyg]; exact ho⟩
      · simp only [y]; split_ifs
        · exact hz.1 _
        · exact le_rfl
      · rw [← hz.2, ← Finset.sum_congr rfl fun o _ => hyg o, Equiv.sum_comp g (fun x : σ => y x.1),
          Finset.sum_coe_sort σ y]
        exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy0 a ha).symm
    obtain ⟨w, hw, hwy⟩ := h.surjOn hy
    refine ⟨⟨w, hw⟩, Subtype.ext (funext fun o' => ?_)⟩
    change ev pos w (g o').1 = z o'
    rw [hwy, hyg]

set_option maxHeartbeats 1000000 in
theorem step {N : ℕ} {F : Finset (Finset (Fin N))} (hF : Cx F) (j m : ℕ)
    (C : Finset (Fin N) → Finset (Finset (Fin m))) (pos : Fin m → Fin N → ℝ) (hI : Inv F (j + 1) C pos) :
    ∃ (m' : ℕ) (C' : Finset (Fin N) → Finset (Finset (Fin m'))) (pos' : Fin m' → Fin N → ℝ),
      Inv F (j + 2) C' pos' ∧ Rel F j m m' C C' := by
  obtain ⟨hI1, hI2⟩ := hI
  let r' := Fintype.card (F.filter (·.card = j + 2))
  let eC : Fin r' ≃ F.filter (·.card = j + 2) := (Fintype.equivFin _).symm
  let eS : (Fin m ⊕ Fin r' × Option (Fin m)) ≃ Fin (m + Fintype.card (Fin r' × Option (Fin m))) :=
    (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv
  have heS : ∀ u, (eS (inl u)).1 = u.1 := fun u => by simp [eS]
  have heCF : ∀ i, (eC i).1 ∈ F := fun i => (Finset.mem_filter.mp (eC i).2).1
  have heCc : ∀ i, (eC i).1.card = j + 2 := fun i => (Finset.mem_filter.mp (eC i).2).2
  have hface : ∀ {σ}, σ ∈ F → ∀ {τ}, τ ∈ σ.powerset.filter (fun τ => τ.Nonempty ∧ τ.card ≤ j + 1) →
      τ ∈ F ∧ τ ⊆ σ ∧ τ.Nonempty ∧ τ.card ≤ j + 1 := by
    intro σ hσ τ hτ
    have h := Finset.mem_filter.mp hτ
    exact ⟨(hF σ hσ).2 τ (Finset.mem_powerset.mp h.1) h.2.1, Finset.mem_powerset.mp h.1, h.2⟩
  have hbdcx : ∀ i, Cx (bdS C j (eC i).1) := fun i =>
    cx_biUnion fun τ hτ => (hI1 τ (hface (heCF i) hτ).1 (hface (heCF i) hτ).2.2.2).1
  have hbd : ∀ i, Set.BijOn (ev pos) (W (bdS C j (eC i).1)) (Bd (eC i).1) := fun i =>
    glue_bij C (heCc i) (fun τ ρ hτρ hρ hρc hτ => hI2 ρ ((hF _ (heCF i)).2 ρ hρ (hτ.mono hτρ)) hρc τ hτρ hτ)
      (fun τ hτ hne hc => (hI1 τ ((hF _ (heCF i)).2 τ hτ hne) hc).2)
  have hne : ∀ i, (eC i).1.Nonempty := fun i => (hF _ (heCF i)).1
  have hbdne : ∀ i, (bdS C j (eC i).1).Nonempty := by
    intro i
    obtain ⟨a, ha⟩ := hne i
    have h1 : ({a} : Finset (Fin N)) ⊆ (eC i).1 := Finset.singleton_subset_iff.mpr ha
    have hbij := (hI1 {a} ((hF _ (heCF i)).2 _ h1 (Finset.singleton_nonempty a)) (by simp)).2
    obtain ⟨w, ⟨_, s, hs, _⟩, _⟩ := hbij.surjOn (a := Pi.single a 1) ⟨single_mem_stdSimplex ℝ a, fun b hb =>
      Pi.single_eq_of_ne (by simpa using hb) _⟩
    exact ⟨s, Finset.mem_biUnion.mpr ⟨{a}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr h1, Finset.singleton_nonempty a, by simp⟩, hs⟩⟩
  let C' : Finset (Fin N) → Finset (Finset (Fin (m + Fintype.card (Fin r' × Option (Fin m))))) := fun σ =>
    if h : σ ∈ F.filter (·.card = j + 2) then (cc (bdS C j σ) (eC.symm ⟨σ, h⟩)).image (image eS)
    else (C σ).image (image (eS ∘ inl))
  have hCold : ∀ σ, σ.card ≤ j + 1 → C' σ = (C σ).image (image (eS ∘ inl)) := by
    intro σ hc
    have : σ ∉ F.filter (·.card = j + 2) := fun h => by have := (Finset.mem_filter.mp h).2; omega
    simp only [C', dif_neg this]
  have hCnew : ∀ i, C' (eC i).1 = (cc (bdS C j (eC i).1) i).image (image eS) := by
    intro i
    simp only [C', dif_pos (eC i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hinj : Function.Injective (eS ∘ (inl : Fin m → Fin m ⊕ Fin r' × Option (Fin m))) :=
    eS.injective.comp Sum.inl_injective
  let posA := posC pos (fun i => (eC i).1)
  have hidx : ∀ σ ∈ F, σ.card = j + 2 → ∃ i, (eC i).1 = σ := fun σ hσ hc =>
    ⟨eC.symm ⟨σ, Finset.mem_filter.mpr ⟨hσ, hc⟩⟩, by rw [Equiv.apply_symm_apply]⟩
  refine ⟨_, C', posA ∘ eS.symm, ⟨?_, ?_⟩, r', eC, eS, heS, hbdcx, fun σ _ hc => hCold σ hc, hCnew, ?_⟩
  · intro σ hσ hc
    rcases Nat.lt_or_ge σ.card (j + 2) with hlt | hge
    · rw [hCold σ (by omega)]
      obtain ⟨h1, h2⟩ := hI1 σ hσ (by omega)
      exact ⟨cx_image h1 _, relabel_bij hinj (fun u => by simp [posA, posC]) h2⟩
    · obtain ⟨i, rfl⟩ := hidx σ hσ (by omega)
      rw [hCnew i]
      exact ⟨cx_image (cx_cc (hbdcx i) i) _, relabel_bij eS.injective (fun u => by simp [posA])
        (cell_bij (σ := fun i => (eC i).1) (fun s hs => (hbdcx i s hs).1) (hbdne i) (hne i) (hbd i))⟩
  · intro ρ hρ hc τ hτρ hτ
    rcases Nat.lt_or_ge ρ.card (j + 2) with hlt | hge
    · rw [hCold ρ (by omega), hCold τ (by have := Finset.card_le_card hτρ; omega)]
      exact Finset.image_subset_image (hI2 ρ hρ (by omega) τ hτρ hτ)
    · by_cases heq : τ = ρ
      · rw [heq]
      · have hlt : τ.card < ρ.card := Finset.card_lt_card (lt_of_le_of_ne hτρ heq)
        obtain ⟨i, rfl⟩ := hidx ρ hρ (by omega)
        rw [hCnew i, hCold τ (by omega)]
        intro s hs
        obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
        have hs0b : s0 ∈ bdS C j (eC i).1 := Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hτρ, hτ, by omega⟩, hs0⟩
        refine Finset.mem_image.mpr ⟨s0.image inl, mem_cc.mpr ⟨(hbdcx i s0 hs0b).1.image _,
          Or.inl (Finset.mem_image_of_mem _ hs0b)⟩, ?_⟩
        rw [Finset.image_image]
  · have hz : ∀ i, ∀ s ∈ bdS C j (eC i).1, ∃ a ∈ (eC i).1, ∀ u ∈ s, pos u a = 0 := by
      intro i s hs
      obtain ⟨τ, hτ, hsτ⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨hτF, _, _, hτc⟩ := hface (heCF i) hτ
      obtain ⟨a, ha, haτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := τ) (t := (eC i).1) (by rw [heCc i]; omega)
      obtain ⟨h1, h2⟩ := hI1 τ hτF hτc
      exact ⟨a, ha, fun u hu => pos_zero h1 h2 hsτ hu haτ⟩
    choose ψ hΨ h1 h2 h3 using fun i => psi_exists (heCc i) (hbd i) (hz i)
    exact ⟨ψ, hΨ, h1, h2, h3⟩

def S4 : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}}

lemma mem_W_S4 {w : Fin 4 → ℝ} : w ∈ W S4 ↔ (∀ u, 0 ≤ w u) ∧ w 0 + w 1 + w 2 + w 3 = 1 ∧
    ((w 2 = 0 ∧ w 3 = 0) ∨ (w 0 = 0 ∧ w 3 = 0) ∨ (w 0 = 0 ∧ w 1 = 0)) := by
  constructor
  · rintro ⟨⟨h0, h1⟩, s, hs, hsupp⟩
    have hz : ∀ u, u ∉ s → w u = 0 := fun u hu => le_antisymm (not_lt.mp fun hp => hu (hsupp u hp)) (h0 u)
    refine ⟨h0, by rw [← h1, Fin.sum_univ_four], ?_⟩
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hz 2 (by decide), hz 3 (by decide)⟩
    · exact Or.inl ⟨hz 2 (by decide), hz 3 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hz 0 (by decide), hz 3 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hz 0 (by decide), hz 1 (by decide)⟩)
    · exact Or.inl ⟨hz 2 (by decide), hz 3 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hz 0 (by decide), hz 3 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hz 0 (by decide), hz 1 (by decide)⟩)
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨h0, by rw [Fin.sum_univ_four]; exact h1⟩, ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨{0, 1}, by simp [S4], fun u hu => ?_⟩
      fin_cases u
      · simp
      · simp
      · exact absurd hu (by simp [ha])
      · exact absurd hu (by simp [hb])
    · refine ⟨{1, 2}, by simp [S4], fun u hu => ?_⟩
      fin_cases u
      · exact absurd hu (by simp [ha])
      · simp
      · simp
      · exact absurd hu (by simp [hb])
    · refine ⟨{2, 3}, by simp [S4], fun u hu => ?_⟩
      fin_cases u
      · exact absurd hu (by simp [ha])
      · exact absurd hu (by simp [hb])
      · simp
      · simp

noncomputable def pos4 {V : Type} (p q : V) : Fin 4 → V → ℝ := fun u a =>
  (![1, 2/3, 1/3, 0] : Fin 4 → ℝ) u * (if a = p then 1 else 0) + (![0, 1/3, 2/3, 1] : Fin 4 → ℝ) u * (if a = q then 1 else 0)

lemma edge_bij {V : Type} [Fintype V] [DecidableEq V] {p q : V} (hpq : p ≠ q) :
    Set.BijOn (ev (pos4 p q)) (W S4) (Dl {p, q}) := by
  have hev : ∀ w : Fin 4 → ℝ, ∀ a, ev (pos4 p q) w a =
      (w 0 + 2/3 * w 1 + 1/3 * w 2) * (if a = p then 1 else 0) + (1/3 * w 1 + 2/3 * w 2 + w 3) * (if a = q then 1 else 0) := by
    intro w a
    simp only [ev, pos4, Fin.sum_univ_four]
    simp
    split_ifs <;> ring
  have hp : ∀ w : Fin 4 → ℝ, ev (pos4 p q) w p = w 0 + 2/3 * w 1 + 1/3 * w 2 := fun w => by rw [hev]; simp [hpq]
  have hq : ∀ w : Fin 4 → ℝ, ev (pos4 p q) w q = 1/3 * w 1 + 2/3 * w 2 + w 3 := fun w => by rw [hev]; simp [hpq.symm]
  have hsumD : ∀ y : V → ℝ, (∀ a, a ∉ ({p, q} : Finset V) → y a = 0) → ∑ a, y a = y p + y q := by
    intro y hy
    rw [← Finset.sum_pair hpq]
    exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy a ha).symm
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨h0, h1, _⟩ := mem_W_S4.mp hw
    have hz : ∀ a, a ∉ ({p, q} : Finset V) → ev (pos4 p q) w a = 0 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [hev]; simp [ha.1, ha.2]
    refine ⟨⟨fun a => ?_, ?_⟩, hz⟩
    · have := h0 0; have := h0 1; have := h0 2; have := h0 3
      rw [hev]; split_ifs <;> linarith
    · rw [hsumD _ hz, hp, hq]; linarith
  · intro w hw w' hw' heq
    obtain ⟨h0, h1, h⟩ := mem_W_S4.mp hw
    obtain ⟨h0', h1', h'⟩ := mem_W_S4.mp hw'
    have e : 1/3 * w 1 + 2/3 * w 2 + w 3 = 1/3 * w' 1 + 2/3 * w' 2 + w' 3 := by rw [← hq, ← hq, heq]
    have a0 := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3
    have b0 := h0' 0; have b1 := h0' 1; have b2 := h0' 2; have b3 := h0' 3
    have : w 0 = w' 0 ∧ w 1 = w' 1 ∧ w 2 = w' 2 ∧ w 3 = w' 3 := by
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    funext u
    fin_cases u
    exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
  · rintro y ⟨hy, hy0⟩
    have hs : y p + y q = 1 := by rw [← hsumD y hy0]; exact hy.2
    have hyp := hy.1 p; have hyq := hy.1 q
    have key : ∃ w ∈ W S4, 1/3 * w 1 + 2/3 * w 2 + w 3 = y q := by
      by_cases h1 : y q ≤ 1/3
      · refine ⟨![1 - 3 * y q, 3 * y q, 0, 0], mem_W_S4.mpr ⟨fun u => ?_, by simp, Or.inl ⟨by simp, by simp⟩⟩, by simp⟩
        fin_cases u <;> simp <;> linarith
      · push Not at h1
        by_cases h2 : y q ≤ 2/3
        · refine ⟨![0, 2 - 3 * y q, 3 * y q - 1, 0], mem_W_S4.mpr ⟨fun u => ?_, by simp; ring, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩, by simp; ring⟩
          fin_cases u <;> simp <;> linarith
        · push Not at h2
          refine ⟨![0, 0, 3 - 3 * y q, 3 * y q - 2], mem_W_S4.mpr ⟨fun u => ?_, by simp; ring, Or.inr (Or.inr ⟨by simp, by simp⟩)⟩, by simp; ring⟩
          fin_cases u <;> simp <;> linarith
    obtain ⟨w, hw, hwq⟩ := key
    obtain ⟨_, h1, _⟩ := mem_W_S4.mp hw
    refine ⟨w, hw, funext fun a => ?_⟩
    by_cases hap : a = p
    · subst hap; rw [hp]; linarith
    · by_cases haq : a = q
      · subst haq; rw [hq, hwq]
      · rw [hev, hy0 a (by simp [hap, haq])]; simp [hap, haq]

lemma vertex_bij {V : Type} [Fintype V] (p : V) :
    Set.BijOn (ev (fun (_ : Fin 1) a => if a = p then (1 : ℝ) else 0)) (W {{0}}) (Dl {p}) := by
  have hW : ∀ w : Fin 1 → ℝ, w ∈ W {{0}} → w = fun _ => 1 := by
    rintro w ⟨⟨_, h1⟩, _⟩
    funext u; fin_cases u; simpa using h1
  have hD : ∀ y : V → ℝ, y ∈ Dl {p} → y = fun a => if a = p then 1 else 0 := by
    rintro y ⟨hy, hy0⟩
    have h1 : y p = 1 := by
      rw [← hy.2, ← Finset.sum_singleton y p]
      exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy0 a ha
    funext a
    by_cases ha : a = p
    · subst ha; simp [h1]
    · simp [ha, hy0 a (by simpa using ha)]
  have h1W : (fun _ => 1 : Fin 1 → ℝ) ∈ W {{0}} :=
    ⟨⟨fun _ => zero_le_one, by simp⟩, {0}, by simp, fun u _ => by fin_cases u; simp⟩
  have he : ev (fun (_ : Fin 1) a => if a = p then (1 : ℝ) else 0) (fun _ => 1) = fun a => if a = p then 1 else 0 := by
    funext a; simp [ev]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [hW w hw, he]
    refine ⟨⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩, fun a ha => ?_⟩
    have : a ≠ p := by simpa using ha
    simp [this]
  · intro w hw w' hw' _; rw [hW w hw, hW w' hw']
  · intro y hy; exact ⟨_, h1W, by rw [he, hD y hy]⟩

def dom {N : ℕ} (F : Finset (Finset (Fin N))) : Fin N ⊕ Finset (Fin N) × Fin 2 → Prop
  | inl v => ({v} : Finset _) ∈ F
  | inr (e, _) => e ∈ F ∧ e.card = 2

noncomputable def c1 {N m1 : ℕ} (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1) (σ : Finset (Fin N)) :
    Finset (Finset (Fin m1)) :=
  if h1 : σ.Nonempty ∧ σ.card = 1 then {{φ (inl (σ.min' h1.1))}}
  else if h2 : σ.Nonempty ∧ σ.card = 2 then
    let a := φ (inl (σ.min' h2.1)); let b := φ (inr (σ, 0)); let c := φ (inr (σ, 1)); let d := φ (inl (σ.max' h2.1))
    {{a}, {b}, {c}, {d}, {a, b}, {b, c}, {c, d}} else ∅

noncomputable def posφ {N : ℕ} : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin N → ℝ
  | inl v => fun a => if a = v then 1 else 0
  | inr (e, b) => if h : e.Nonempty then pos4 (e.min' h) (e.max' h) (if b = 0 then 1 else 2) else 0

noncomputable def pos1 {N m1 : ℕ} (F : Finset (Finset (Fin N))) (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1) :
    Fin m1 → Fin N → ℝ := fun x => if h : ∃ z, dom F z ∧ φ z = x then posφ (Classical.choose h) else 0

lemma pos1_eq {N m1 : ℕ} {F : Finset (Finset (Fin N))} {φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1}
    (hφ : ∀ x y, dom F x → dom F y → φ x = φ y → x = y) {z} (hz : dom F z) : pos1 F φ (φ z) = posφ z := by
  have h : ∃ z', dom F z' ∧ φ z' = φ z := ⟨z, hz, rfl⟩
  have h2 := Classical.choose_spec h
  simp only [pos1, dif_pos h]
  rw [hφ _ _ h2.1 hz h2.2]

lemma c1_one {N m1 : ℕ} (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1) (v : Fin N) : c1 φ {v} = {{φ (inl v)}} := by
  simp [c1]

lemma c1_two {N m1 : ℕ} (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1) {σ : Finset (Fin N)} (h : σ.Nonempty)
    (h2 : σ.card = 2) : c1 φ σ = S4.image (Finset.image
      (![φ (inl (σ.min' h)), φ (inr (σ, 0)), φ (inr (σ, 1)), φ (inl (σ.max' h))] : Fin 4 → Fin m1)) := by
  simp [c1, h, h2, S4, Finset.image_insert]

lemma cx_S4 : Cx S4 := by unfold Cx S4; decide

set_option maxHeartbeats 1000000 in
theorem base_inv {N m1 : ℕ} {F : Finset (Finset (Fin N))} (hF : Cx F)
    {φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1}
    (hφ : ∀ x y, dom F x → dom F y → φ x = φ y → x = y) : Inv F 2 (c1 φ) (pos1 F φ) := by
  constructor
  · intro σ hσ hc
    have hne := (hF σ hσ).1
    have hpos := Finset.card_pos.mpr hne
    rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have hdv : dom F (inl v) := hσ
      have he : c1 φ {v} = ({{0}} : Finset (Finset (Fin 1))).image (Finset.image fun _ => φ (inl v)) := by
        rw [c1_one]; simp
      rw [he]
      refine ⟨cx_image (fun s hs => ?_) _, relabel_bij (fun a b _ => Subsingleton.elim a b) (fun u => ?_) (vertex_bij v)⟩
      · rw [Finset.mem_singleton] at hs; subst hs
        exact ⟨Finset.singleton_nonempty _, fun t ht hne => Finset.mem_singleton.mpr
          ((Finset.subset_singleton_iff.mp ht).resolve_left hne.ne_empty)⟩
      · rw [pos1_eq hφ hdv]
        funext a; by_cases h : a = v <;> simp [posφ, h]
    · rw [c1_two φ hne h2]
      have hpq : σ.min' hne ≠ σ.max' hne := (Finset.min'_lt_max'_of_card σ (by omega)).ne
      have hσpq : σ = {σ.min' hne, σ.max' hne} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [h2, Finset.card_pair hpq])
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact σ.min'_mem hne
        · rw [Finset.mem_singleton.mp hx]; exact σ.max'_mem hne
      have dv : ∀ v ∈ σ, dom F (inl v) := fun v hv =>
        (hF σ hσ).2 {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      have da := dv _ (σ.min'_mem hne)
      have dd := dv _ (σ.max'_mem hne)
      have db : ∀ b : Fin 2, dom F (inr (σ, b)) := fun b => ⟨hσ, h2⟩
      let z : Fin 4 → Fin N ⊕ Finset (Fin N) × Fin 2 :=
        ![inl (σ.min' hne), inr (σ, 0), inr (σ, 1), inl (σ.max' hne)]
      have hz : ∀ u, dom F (z u) := by
        intro u; fin_cases u
        exacts [da, db 0, db 1, dd]
      have hfz : (![φ (inl (σ.min' hne)), φ (inr (σ, 0)), φ (inr (σ, 1)), φ (inl (σ.max' hne))] : Fin 4 → Fin m1) = φ ∘ z := by
        funext u; fin_cases u <;> rfl
      have hzinj : Function.Injective z := by
        intro u v huv
        fin_cases u <;> fin_cases v <;>
          first
          | rfl
          | exact absurd (Sum.inl.inj huv) hpq
          | exact absurd (Sum.inl.inj huv) hpq.symm
          | (exfalso; simp [z] at huv)
      rw [hfz]
      refine ⟨cx_image cx_S4 _, ?_⟩
      have hb := edge_bij hpq
      rw [← hσpq] at hb
      refine relabel_bij (fun u v huv => hzinj (hφ _ _ (hz u) (hz v) huv)) (fun u => ?_) hb
      change pos1 F φ (φ (z u)) = _
      rw [pos1_eq hφ (hz u)]
      fin_cases u
      · funext a; simp [z, posφ, pos4]
      · simp [z, posφ, hne]
      · simp [z, posφ, hne]
      · funext a; simp [z, posφ, pos4]
  · intro ρ hρ hc τ hτρ hτ
    by_cases heq : τ = ρ
    · rw [heq]
    · have hlt : τ.card < ρ.card := Finset.card_lt_card (lt_of_le_of_ne hτρ heq)
      have hτ1 := Finset.card_pos.mpr hτ
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
      have hρ2 : ρ.card = 2 := by omega
      have hne := (hF ρ hρ).1
      have hpq : ρ.min' hne ≠ ρ.max' hne := (Finset.min'_lt_max'_of_card ρ (by omega)).ne
      have hvρ : v ∈ ρ := Finset.singleton_subset_iff.mp hτρ
      have hv : v = ρ.min' hne ∨ v = ρ.max' hne := by
        have hsub : ({ρ.min' hne, ρ.max' hne} : Finset (Fin N)) = ρ := by
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hρ2, Finset.card_pair hpq])
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ρ.min'_mem hne
          · rw [Finset.mem_singleton.mp hx]; exact ρ.max'_mem hne
        rw [← hsub] at hvρ
        simpa using hvρ
      rw [c1_one]
      have h1 : ¬ (ρ.Nonempty ∧ ρ.card = 1) := by omega
      simp only [c1, dif_neg h1, dif_pos (show ρ.Nonempty ∧ ρ.card = 2 from ⟨hne, hρ2⟩)]
      rw [Finset.singleton_subset_iff]
      rcases hv with hv | hv <;> rw [hv] <;> simp

structure Lev (N : ℕ) where
  m : ℕ
  C : Finset (Fin N) → Finset (Finset (Fin m))
  pos : Fin m → Fin N → ℝ

theorem tower {N m1 : ℕ} {F : Finset (Finset (Fin N))} (hF : Cx F)
    {φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1}
    (hφ : ∀ x y, dom F x → dom F y → φ x = φ y → x = y) :
    ∃ L : ℕ → Lev N, L 0 = ⟨m1, c1 φ, pos1 F φ⟩ ∧
      ∀ n, Rel F (n + 1) (L n).m (L (n + 1)).m (L n).C (L (n + 1)).C := by
  have hstep : ∀ (n : ℕ) (L : {L : Lev N // Inv F (n + 2) L.C L.pos}),
      ∃ L' : {L : Lev N // Inv F (n + 1 + 2) L.C L.pos}, Rel F (n + 1) L.1.m L'.1.m L.1.C L'.1.C := by
    intro n L
    obtain ⟨m', C', pos', h1, h2⟩ := step hF (n + 1) L.1.m L.1.C L.1.pos L.2
    exact ⟨⟨⟨m', C', pos'⟩, h1⟩, h2⟩
  let seq : ∀ n, {L : Lev N // Inv F (n + 2) L.C L.pos} := fun n =>
    Nat.rec (motive := fun n => {L : Lev N // Inv F (n + 2) L.C L.pos})
      ⟨⟨m1, c1 φ, pos1 F φ⟩, base_inv hF hφ⟩ (fun n L => Classical.choose (hstep n L)) n
  exact ⟨fun n => (seq n).1, rfl, fun n => Classical.choose_spec (hstep n (seq n))⟩

end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H1

open OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H1 in
private theorem startOne : Aux361723.Start.Claim1 := by
  unfold Aux361723.Start.Claim1
  intro N F hF m1 φ dom' hφ c1'
  have hφ' : ∀ x y, dom F x → dom F y → φ x = φ y → x = y := by
    intro x y hx hy
    refine hφ x y ?_ ?_
    · rcases x with v | ⟨e, b⟩ <;> exact hx
    · rcases y with v | ⟨e, b⟩ <;> exact hy
  obtain ⟨L, hL0, hL⟩ := tower (F := F) hF hφ'
  refine ⟨fun j => (L (j - 1)).m, fun j => (L (j - 1)).C, ?_, ?_⟩
  · change ∃ e1 : Fin (L 0).m ≃ Fin m1, (∀ x, (e1 x).1 = x.1) ∧ ∀ σ s, s ∈ (L 0).C σ ↔ s.image e1 ∈ c1' σ
    rw [hL0]
    refine ⟨Equiv.refl _, fun x => rfl, fun σ s => ?_⟩
    have : s.image (Equiv.refl (Fin m1)) = s := by ext; simp
    rw [this]; rfl
  · intro j hj1 _
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact hL n
end

section
open Finset Sum Function

namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H2

open Classical

def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

lemma isSimpComplex_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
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

lemma batch_collapse {Z : Type} [DecidableEq Z]
    (P : Finset (Finset Z) → Prop)
    (hcol : ∀ {C : Finset (Finset Z)} (σ τ : Finset Z), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → IsSimpComplex C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (P C ↔ P (C \ (S ∪ S.image (insert x)))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp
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
    have hstep : P C ↔ P ((C.erase σ).erase τ) := hcol σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτσ hfree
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

lemma matching {A ι : Type} [DecidableEq A] [PartialOrder ι]
    (P : Finset (Finset A) → Prop)
    (hcol : ∀ {C : Finset (Finset A)} (σ τ : Finset A), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)))
    (κ : Finset A → ι) (x : ι → A) :
    ∀ (n : ℕ) (Z R : Finset (Finset A)), R.card ≤ n → IsSimpComplex Z → R ⊆ Z →
      (∀ s ∈ R, ∀ s' ∈ Z, s ⊂ s' → s' ∈ R ∧ κ s' ≤ κ s) →
      (∀ s ∈ R, insert (x (κ s)) s ∈ R ∧ κ (insert (x (κ s)) s) = κ s) →
      (∀ s ∈ R, s.erase (x (κ s)) ∈ R ∧ κ (s.erase (x (κ s))) = κ s) →
      (P Z ↔ P (Z \ R)) := by
  intro n
  induction n with
  | zero =>
    intro Z R hR _ _ _ _ _
    have : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; simp
  | succ n ih =>
    intro Z R hR hZ hRZ hup hins hers
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · simp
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
    have hb := batch_collapse P hcol S.card Z S (x k) rfl hZ (fun s hs => hRZ ((hSmem s).mp hs).1)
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

def Iso (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z Y : Type} {A : Finset (Finset Z)} {B : Finset (Finset Y)} (e : A ≃ B),
    (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P A → P B

def Col (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z : Type} {A : Finset (Finset Z)} (σ τ), IsSimpComplex A → σ ∈ A → τ ∈ A → τ ⊂ σ →
    σ.card = τ.card + 1 → (∀ ρ ∈ A, τ ⊂ ρ → ρ = σ) → (P A ↔ P ((A.erase σ).erase τ))

lemma matchP {A ι : Type} [Fintype A] [DecidableEq A] [PartialOrder ι] {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P)
    (κ : Finset A → ι) (x : ι → A) {pZ pR : Finset A → Prop} [DecidablePred pZ] [DecidablePred fun s => pZ s ∧ ¬ pR s]
    (hZne : ∀ s, pZ s → s.Nonempty) (hZ : ∀ s t, pZ s → t ⊆ s → t.Nonempty → pZ t)
    (hup : ∀ s s', pZ s → pR s → pZ s' → s ⊂ s' → pR s' ∧ κ s' ≤ κ s)
    (hins : ∀ s, pZ s → pR s → pZ (insert (x (κ s)) s) ∧ pR (insert (x (κ s)) s) ∧ κ (insert (x (κ s)) s) = κ s)
    (hers : ∀ s, pZ s → pR s → pR (s.erase (x (κ s))) ∧ (s.erase (x (κ s))).Nonempty ∧ κ (s.erase (x (κ s))) = κ s) :
    P (univ.filter pZ) ↔ P (univ.filter fun s => pZ s ∧ ¬ pR s) := by
  have h := matching (P (Z := A)) (fun {C} σ τ h1 h2 h3 h4 h5 h6 => by convert hcol (A := C) σ τ h1 h2 h3 h4 h5 h6)
    κ x _ (univ.filter pZ) (univ.filter fun s => pZ s ∧ pR s) le_rfl
    (fun s hs => ⟨hZne s (Finset.mem_filter.mp hs).2, fun t hts ht => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hZ s t (Finset.mem_filter.mp hs).2 hts ht⟩⟩)
    (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩)
    (fun s hs s' hs' hss => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
      have h3 := (Finset.mem_filter.mp hs').2
      obtain ⟨h4, h5⟩ := hup s s' h1 h2 h3 hss
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4⟩, h5⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨h3, h4, h5⟩ := hins s h1 h2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4⟩, h5⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨h3, h4, h5⟩ := hers s h1 h2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ s _ h1 (Finset.erase_subset _ _) h4, h3⟩, h5⟩)
  have he : (univ.filter pZ) \ (univ.filter fun s => pZ s ∧ pR s) = univ.filter fun s => pZ s ∧ ¬ pR s := by
    ext s; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [he] at h
  exact h

lemma P_iso {A B : Type} [DecidableEq B] {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P)
    {K : Finset (Finset A)} {L : Finset (Finset B)} (f : A → B)
    (hmap : ∀ s ∈ K, s.image f ∈ L) (hsurj : ∀ t ∈ L, ∃ s ∈ K, s.image f = t)
    (hinj : ∀ s ∈ K, ∀ t ∈ K, ∀ a ∈ s, ∀ b ∈ t, f a = f b → a = b) : P K ↔ P L := by
  have hsub : ∀ s ∈ K, ∀ t ∈ K, s.image f ⊆ t.image f → s ⊆ t := by
    intro s hs t ht h a ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f ha))
    exact hinj t ht s hs b hb a ha hab ▸ hb
  let g : K → L := fun s => ⟨s.1.image f, hmap s.1 s.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have h : a.1.image f = b.1.image f := congrArg Subtype.val hab
      exact Subtype.ext (Finset.Subset.antisymm (hsub _ a.2 _ b.2 h.subset) (hsub _ b.2 _ a.2 h.symm.subset))
    · rintro ⟨t, ht⟩
      obtain ⟨s, hs, rfl⟩ := hsurj t ht; exact ⟨⟨s, hs⟩, rfl⟩
  let e := Equiv.ofBijective g hg
  have he : ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1 := fun a b =>
    ⟨fun h => Finset.image_subset_image h, fun h => hsub _ a.2 _ b.2 h⟩
  refine ⟨hiso e he, hiso e.symm fun a b => ?_⟩
  have := he (e.symm a) (e.symm b)
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  exact this.symm

def Chain {N : ℕ} (p : Finset (Fin N) → Prop) : Prop := ∀ σ σ', p σ → p σ' → σ ⊆ σ' ∨ σ' ⊆ σ

def Sd {N : ℕ} (F : Finset (Finset (Fin N))) (s : Finset (Finset (Fin N))) : Prop :=
  s.Nonempty ∧ (∀ σ ∈ s, σ ∈ F) ∧ Chain (· ∈ s)

def Wp {N : ℕ} (F : Finset (Finset (Fin N))) (s : Finset (Finset (Fin N) ⊕ Fin N)) : Prop :=
  s.Nonempty ∧ (∀ σ, inl σ ∈ s → σ ∈ F) ∧ Chain (fun σ => inl σ ∈ s) ∧
    (∀ v σ, inr v ∈ s → inl σ ∈ s → v ∈ σ) ∧ ((∀ v, inr v ∉ s) ∨ ∃ ρ ∈ F, ∀ v, inr v ∈ s → v ∈ ρ)

lemma chain_inf {N : ℕ} {t : Finset (Finset (Fin N))} (ht : t.Nonempty) (hc : Chain (· ∈ t)) : t.inf id ∈ t := by
  obtain ⟨σ0, h0, hmin⟩ := Finset.exists_min_image t Finset.card ht
  have hle : ∀ σ ∈ t, σ0 ⊆ σ := by
    intro σ hσ
    rcases hc σ0 σ h0 hσ with h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h (hmin σ hσ)]
  have : t.inf id = σ0 := le_antisymm (Finset.inf_le h0) (Finset.le_inf hle)
  rw [this]; exact h0

theorem sd_iff {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) (hcol : Col P) :
    P (univ.filter (Sd F)) ↔ P F := by
  have hZ : ∀ s t, Wp F s → t ⊆ s → t.Nonempty → Wp F t := by
    rintro s t ⟨_, h1, h2, h3, h4⟩ hts ht
    refine ⟨ht, fun σ h => h1 σ (hts h), fun σ σ' h h' => h2 σ σ' (hts h) (hts h'),
      fun v σ h h' => h3 v σ (hts h) (hts h'), ?_⟩
    rcases h4 with h4 | ⟨ρ, hρ, h4⟩
    · exact Or.inl fun v h => h4 v (hts h)
    · exact Or.inr ⟨ρ, hρ, fun v h => h4 v (hts h)⟩
  let vs : Finset (Finset (Fin N) ⊕ Fin N) → Finset (Fin N) := fun s => univ.filter fun v => inr v ∈ s
  have hvs : ∀ s v, v ∈ vs s ↔ inr v ∈ s := fun s v => by simp [vs]
  let fs : Finset (Finset (Fin N) ⊕ Fin N) → Finset (Finset (Fin N)) := fun s => univ.filter fun σ => inl σ ∈ s
  have hfs : ∀ s σ, σ ∈ fs s ↔ inl σ ∈ s := fun s σ => by simp [fs]

  have hA := matchP hcol (ι := (Finset (Fin N))ᵒᵈ) (fun s => OrderDual.toDual (vs s)) (fun ρ => inl (OrderDual.ofDual ρ))
    (pZ := Wp F) (pR := fun s => ∃ v, inr v ∈ s) (fun s h => h.1) hZ
    (by
      rintro s s' _ ⟨v, hv⟩ _ hss
      exact ⟨⟨v, hss.1 hv⟩, fun u hu => (hvs s' u).mpr (hss.1 ((hvs s u).mp hu))⟩)
    (by
      rintro s ⟨h0, h1, h2, h3, h4⟩ ⟨v, hv⟩
      have hvsF : vs s ∈ F := by
        rcases h4 with h4 | ⟨ρ, hρ, h4⟩
        · exact absurd hv (h4 v)
        · exact (hF ρ hρ).2 _ (fun u hu => h4 u ((hvs s u).mp hu)) ⟨v, (hvs s v).mpr hv⟩
      have hsub : ∀ σ, inl σ ∈ s → vs s ⊆ σ := fun σ hσ u hu => h3 u σ ((hvs s u).mp hu) hσ
      refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, ?_, Or.inr ⟨vs s, hvsF, ?_⟩⟩, ⟨v, Finset.mem_insert_of_mem hv⟩, ?_⟩
      · intro σ hσ
        rcases Finset.mem_insert.mp hσ with h | h
        · rw [Sum.inl.inj h]; exact hvsF
        · exact h1 σ h
      · intro σ σ' hσ hσ'
        rcases Finset.mem_insert.mp hσ with h | h <;> rcases Finset.mem_insert.mp hσ' with h' | h'
        · rw [Sum.inl.inj h, Sum.inl.inj h']; exact Or.inl (Finset.Subset.refl _)
        · rw [Sum.inl.inj h]; exact Or.inl (hsub σ' h')
        · rw [Sum.inl.inj h']; exact Or.inr (hsub σ h)
        · exact h2 σ σ' h h'
      · intro u σ hu hσ
        have hu' : inr u ∈ s := by simpa using hu
        rcases Finset.mem_insert.mp hσ with h | h
        · rw [Sum.inl.inj h]; exact (hvs s u).mpr hu'
        · exact h3 u σ hu' h
      · intro u hu; exact (hvs s u).mpr (by simpa using hu)
      · apply congrArg OrderDual.toDual
        ext u; rw [hvs, hvs]; simp)
    (by
      rintro s _ ⟨v, hv⟩
      have hv' : inr v ∈ s.erase (inl (vs s)) := Finset.mem_erase.mpr ⟨by simp, hv⟩
      refine ⟨⟨v, hv'⟩, ⟨_, hv'⟩, ?_⟩
      apply congrArg OrderDual.toDual
      ext u; rw [hvs, hvs]; simp)

  have hB := matchP hcol (ι := Finset (Fin N)) (fun s => (fs s).inf id)
    (fun σ => if h : σ.Nonempty then inr (σ.min' h) else inl ∅)
    (pZ := Wp F) (pR := fun s => ∃ σ, inl σ ∈ s) (fun s h => h.1) hZ
    (by
      rintro s s' _ ⟨σ, hσ⟩ _ hss
      exact ⟨⟨σ, hss.1 hσ⟩, Finset.inf_mono fun u hu => (hfs s' u).mpr (hss.1 ((hfs s u).mp hu))⟩)
    (by
      rintro s ⟨h0, h1, h2, h3, h4⟩ ⟨σ, hσ⟩
      have hm := chain_inf (t := fs s) ⟨σ, (hfs s σ).mpr hσ⟩ (fun a b ha hb => h2 a b ((hfs s a).mp ha) ((hfs s b).mp hb))
      have hm' := (hfs s _).mp hm
      have hne := (hF _ (h1 _ hm')).1
      have hle : ∀ σ, inl σ ∈ s → (fs s).inf id ⊆ σ := fun σ hσ => Finset.inf_le (f := id) ((hfs s σ).mpr hσ)
      simp only [dif_pos hne]
      refine ⟨⟨Finset.insert_nonempty _ _, fun σ h => h1 σ (by simpa using h),
        fun σ σ' h h' => h2 σ σ' (by simpa using h) (by simpa using h'), ?_,
        Or.inr ⟨_, h1 _ hm', ?_⟩⟩, ⟨σ, Finset.mem_insert_of_mem hσ⟩, ?_⟩
      · intro u σ hu hσ
        have hσ' : inl σ ∈ s := by simpa using hσ
        rcases Finset.mem_insert.mp hu with h | h
        · rw [Sum.inr.inj h]; exact hle σ hσ' (Finset.min'_mem _ hne)
        · exact h3 u σ h hσ'
      · intro u hu
        rcases Finset.mem_insert.mp hu with h | h
        · rw [Sum.inr.inj h]; exact Finset.min'_mem _ hne
        · exact h3 u _ h hm'
      · congr 1; ext1 u; rw [hfs, hfs]; simp)
    (by
      rintro s ⟨h0, h1, h2, h3, h4⟩ ⟨σ, hσ⟩
      have hm := chain_inf (t := fs s) ⟨σ, (hfs s σ).mpr hσ⟩ (fun a b ha hb => h2 a b ((hfs s a).mp ha) ((hfs s b).mp hb))
      have hne := (hF _ (h1 _ ((hfs s _).mp hm))).1
      simp only [dif_pos hne]
      have hσ' : inl σ ∈ s.erase (inr (((fs s).inf id).min' hne)) := Finset.mem_erase.mpr ⟨by simp, hσ⟩
      refine ⟨⟨σ, hσ'⟩, ⟨_, hσ'⟩, ?_⟩
      congr 1; ext1 u; rw [hfs, hfs]; simp)
  have hC : P (univ.filter (Sd F)) ↔ P (univ.filter fun s => Wp F s ∧ ¬ ∃ v, inr v ∈ s) := by
    refine P_iso hiso inl ?_ ?_ (fun _ _ _ _ a _ b _ h => Sum.inl.inj h)
    · intro s hs
      obtain ⟨h0, h1, h2⟩ := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h0.image _, fun σ h => h1 σ (by simpa using h),
        fun σ σ' h h' => h2 σ σ' (by simpa using h) (by simpa using h'), fun v σ h => ?_, Or.inl fun v h => ?_⟩, ?_⟩
      · simp at h
      · simp at h
      · rintro ⟨v, h⟩; simp at h
    · intro t ht
      obtain ⟨⟨h0, h1, h2, _⟩, h3⟩ := (Finset.mem_filter.mp ht).2
      have him : (fs t).image inl = t := by
        ext a; rcases a with σ | v
        · simp [hfs]
        · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
          exact fun h => h3 ⟨v, h⟩
      refine ⟨fs t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun σ h => h1 σ ((hfs t σ).mp h),
        fun σ σ' h h' => h2 σ σ' ((hfs t σ).mp h) ((hfs t σ').mp h')⟩, him⟩
      rw [← him] at h0; exact Finset.image_nonempty.mp h0
  have hD : P F ↔ P (univ.filter fun s => Wp F s ∧ ¬ ∃ σ, inl σ ∈ s) := by
    refine P_iso hiso inr ?_ ?_ (fun _ _ _ _ a _ b _ h => Sum.inr.inj h)
    · intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(hF s hs).1.image _, fun σ h => ?_,
        fun σ σ' h => ?_, fun v σ _ h => ?_, Or.inr ⟨s, hs, fun v h => by simpa using h⟩⟩, ?_⟩
      · simp at h
      · simp at h
      · simp at h
      · rintro ⟨v, h⟩; simp at h
    · intro t ht
      obtain ⟨⟨h0, h1, h2, _, h4⟩, h3⟩ := (Finset.mem_filter.mp ht).2
      have him : (vs t).image inr = t := by
        ext a; rcases a with σ | v
        · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
          exact fun h => h3 ⟨σ, h⟩
        · simp [hvs]
      have hne : (vs t).Nonempty := by rw [← him] at h0; exact Finset.image_nonempty.mp h0
      refine ⟨vs t, ?_, him⟩
      rcases h4 with h4 | ⟨ρ, hρ, h4⟩
      · obtain ⟨v, hv⟩ := hne; exact absurd ((hvs t v).mp hv) (h4 v)
      · exact (hF ρ hρ).2 _ (fun v hv => h4 v ((hvs t v).mp hv)) hne
  refine hC.trans (Iff.trans ?_ (hB.trans (Iff.trans ?_ hD.symm)))
  · convert hA.symm
  · exact Iff.of_eq (by congr!)

lemma P_iso' {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P)
    (f : A → B) {K : Finset A → Prop} {L : Finset B → Prop} [DecidablePred K] [DecidablePred L] (vA : A → Prop)
    (hK : ∀ s, K s → ∀ a ∈ s, vA a) (hinj : ∀ a b, vA a → vA b → f a = f b → a = b)
    (hL : ∀ t, L t → ∀ b ∈ t, ∃ a, vA a ∧ f a = b)
    (h : ∀ s, (∀ a ∈ s, vA a) → (K s ↔ L (s.image f))) : P (univ.filter K) ↔ P (univ.filter L) := by
  refine P_iso hiso f ?_ ?_ ?_
  · intro s hs
    have h1 := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h s (hK s h1)).mp h1⟩
  · intro t ht
    have h1 := (Finset.mem_filter.mp ht).2
    let s : Finset A := univ.filter fun a => vA a ∧ f a ∈ t
    have hs : ∀ a, a ∈ s ↔ vA a ∧ f a ∈ t := fun a => by simp [s]
    have him : s.image f = t := by
      ext b; rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ((hs a).mp ha).2
      · intro hb; obtain ⟨a, ha, rfl⟩ := hL t h1 b hb; exact ⟨a, (hs a).mpr ⟨ha, hb⟩, rfl⟩
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h s fun a ha => ((hs a).mp ha).1).mpr (him ▸ h1)⟩, him⟩
  · intro s hs t ht a ha b hb hab
    exact hinj a b (hK s (Finset.mem_filter.mp hs).2 a ha) (hK t (Finset.mem_filter.mp ht).2 b hb) hab

lemma cc_iff {m r : ℕ} {S : Finset (Finset (Fin m))} (hS : IsSimpComplex S) (hne : S.Nonempty) (i : Fin r)
    (T : Finset (Fin m ⊕ Fin r × Option (Fin m))) :
    (T.Nonempty ∧ (T ∈ S.image (image inl) ∨ ∃ σ ∈ S, let g u := inr (i, some u)
      T ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, T ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)) ↔
    T.Nonempty ∧ (∀ i' x, inr (i', x) ∈ T → i' = i) ∧ (∀ u w, inr (i, some u) ∈ T → inl w ∈ T → u ≤ w) ∧
      (inr (i, none) ∈ T → ∀ w, inl w ∉ T) ∧
      ((∀ u, ¬ (inl u ∈ T ∨ inr (i, some u) ∈ T)) ∨ univ.filter (fun u => inl u ∈ T ∨ inr (i, some u) ∈ T) ∈ S) := by
  have hV : ∀ σ ∈ S, (∀ u, (inl u ∈ T ∨ inr (i, some u) ∈ T) → u ∈ σ) →
      ((∀ u, ¬ (inl u ∈ T ∨ inr (i, some u) ∈ T)) ∨ univ.filter (fun u => inl u ∈ T ∨ inr (i, some u) ∈ T) ∈ S) := by
    intro σ hσ h
    by_cases he : ∀ u, ¬ (inl u ∈ T ∨ inr (i, some u) ∈ T)
    · exact Or.inl he
    · push Not at he
      obtain ⟨u, hu⟩ := he
      exact Or.inr ((hS σ hσ).2 _ (fun w hw => h w (Finset.mem_filter.mp hw).2)
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩⟩)
  constructor
  · rintro ⟨h0, h | ⟨σ, hσ, h | ⟨t, h⟩⟩⟩
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
      refine ⟨h0, ?_, ?_, ?_, hV σ hσ ?_⟩ <;> simp
    · refine ⟨h0, ?_, ?_, ?_, hV σ hσ ?_⟩
      · intro i' x hx; have := h hx; simp at this; aesop
      · intro u w _ hw; have := h hw; simp at this
      · intro _ w hw; have := h hw; simp at this
      · rintro u (hu | hu)
        · have := h hu; simp at this
        · have := h hu; simpa using this
    · refine ⟨h0, ?_, ?_, ?_, hV σ hσ ?_⟩
      · intro i' x hx; have := h hx; simp at this; aesop
      · intro u w hu hw
        have h1 := h hu; have h2 := h hw; simp at h1 h2; exact h1.2.trans h2.2
      · intro hn; have := h hn; simp at this
      · rintro u (hu | hu)
        · have := h hu; simp at this; exact this.1
        · have := h hu; simp at this; exact this.1
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, Or.inr ?_⟩
    by_cases hn : inr (i, none) ∈ T
    · have hcov : ∀ σ : Finset (Fin m), (∀ u, inr (i, some u) ∈ T → u ∈ σ) →
          T ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) := by
        rintro σ hσ (w | ⟨i', _ | u⟩) hx
        · exact absurd hx (h3 hn w)
        · rw [h1 _ _ hx]; exact Finset.mem_insert_self _ _
        · obtain rfl := h1 _ _ hx
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hσ u hx))
      rcases h4 with h4 | h4
      · obtain ⟨σ, hσ⟩ := hne
        exact ⟨σ, hσ, Or.inl (hcov σ fun u hu => absurd (Or.inr hu) (h4 u))⟩
      · exact ⟨_, h4, Or.inl (hcov _ fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hu⟩)⟩
    · have hex : ∃ u, inl u ∈ T ∨ inr (i, some u) ∈ T := by
        obtain ⟨(w | ⟨i', _ | u⟩), hx⟩ := h0
        · exact ⟨w, Or.inl hx⟩
        · obtain rfl := h1 _ _ hx; exact absurd hx hn
        · obtain rfl := h1 _ _ hx; exact ⟨u, Or.inr hx⟩
      have h5 := h4.resolve_left (by push Not; obtain ⟨u, hu⟩ := hex; exact ⟨u, by tauto⟩)
      have hmem : ∀ u, (inl u ∈ T ∨ inr (i, some u) ∈ T) →
        u ∈ univ.filter (fun u => inl u ∈ T ∨ inr (i, some u) ∈ T) := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have ht : ∃ t, (∀ u, inr (i, some u) ∈ T → u ≤ t) ∧ ∀ w, inl w ∈ T → t ≤ w := by
        by_cases htop : ∃ u, inr (i, some u) ∈ T
        · obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (univ.filter fun u => inr (i, some u) ∈ T) id
            (by obtain ⟨u, hu⟩ := htop; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩)
          exact ⟨t, fun u hu => hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
            fun w hw => h2 t w (Finset.mem_filter.mp ht).2 hw⟩
        · obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (univ.filter fun u => inl u ∈ T) id
            (by obtain ⟨u, hu⟩ := hex; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.resolve_right fun h => htop ⟨u, h⟩⟩⟩)
          exact ⟨t, fun u hu => absurd ⟨u, hu⟩ htop, fun w hw => hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
      obtain ⟨t, ht1, ht2⟩ := ht
      refine ⟨_, h5, Or.inr ⟨t, ?_⟩⟩
      rintro (w | ⟨i', _ | u⟩) hx
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hmem w (Or.inl hx), ht2 w hx⟩))
      · obtain rfl := h1 _ _ hx; exact absurd hx hn
      · obtain rfl := h1 _ _ hx
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hmem u (Or.inr hx), ht1 u hx⟩, rfl⟩)

def W {N : ℕ} (F : Finset (Finset (Fin N))) (j : ℕ) {m : ℕ} (c : Finset (Fin N) → Finset (Finset (Fin m)))
    (s : Finset (Fin m ⊕ Finset (Fin N))) : Prop :=
  s.Nonempty ∧ (∀ σ, inr σ ∈ s → σ ∈ F ∧ j + 2 ≤ σ.card) ∧ Chain (fun σ => inr σ ∈ s) ∧
    ((∀ u, inl u ∉ s) ∨ ∃ τ ∈ F, τ.card ≤ j + 1 ∧ (∀ σ, inr σ ∈ s → τ ⊆ σ) ∧ univ.filter (fun u => inl u ∈ s) ∈ c τ)

def vv {N m : ℕ} (s : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))) (u : Fin m) : Prop :=
  inl u ∈ s ∨ ∃ σ, inr (σ, some u) ∈ s

def Zb {N : ℕ} (F : Finset (Finset (Fin N))) (j : ℕ) {m : ℕ} (c : Finset (Fin N) → Finset (Finset (Fin m)))
    (s : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))) : Prop :=
  s.Nonempty ∧ (∀ σ x, inr (σ, x) ∈ s → σ ∈ F ∧ j + 2 ≤ σ.card) ∧ (∀ σ u, inr (σ, some u) ∈ s → σ.card = j + 2) ∧
    (∀ σ x σ' y, inr (σ, x) ∈ s → inr (σ', y) ∈ s → σ ⊆ σ' ∨ σ' ⊆ σ) ∧
    (∀ σ u w, inr (σ, some u) ∈ s → inl w ∈ s → u ≤ w) ∧
    ((∀ u, ¬ vv s u) ∨ ∃ τ ∈ F, τ.card ≤ j + 1 ∧ (∀ σ x, inr (σ, x) ∈ s → τ ⊆ σ) ∧ univ.filter (vv s) ∈ c τ)

def Good {N : ℕ} (F : Finset (Finset (Fin N))) (j : ℕ) {m : ℕ} (c : Finset (Fin N) → Finset (Finset (Fin m))) : Prop :=
  ∀ τ ∈ F, τ.card ≤ j + 1 → (c τ).Nonempty ∧ IsSimpComplex (c τ)

lemma Zb_down {N : ℕ} {F : Finset (Finset (Fin N))} {j m : ℕ} {c : Finset (Fin N) → Finset (Finset (Fin m))} (hc : Good F j c) :
    ∀ s t, Zb F j c s → t ⊆ s → t.Nonempty → Zb F j c t := by
  rintro s t ⟨_, h1, h2, h3, h4, h5⟩ hts ht
  refine ⟨ht, fun σ x h => h1 σ x (hts h), fun σ u h => h2 σ u (hts h), fun σ x σ' y h h' => h3 σ x σ' y (hts h) (hts h'),
    fun σ u w h h' => h4 σ u w (hts h) (hts h'), ?_⟩
  have hv : ∀ u, vv t u → vv s u := fun u hu => hu.imp (fun h => hts h) fun ⟨σ, h⟩ => ⟨σ, hts h⟩
  by_cases he : ∀ u, ¬ vv t u
  · exact Or.inl he
  push Not at he
  obtain ⟨u, hu⟩ := he
  obtain ⟨τ, hτ, hτc, h6, h7⟩ := h5.resolve_left fun h => h u (hv u hu)
  refine Or.inr ⟨τ, hτ, hτc, fun σ x h => h6 σ x (hts h), ((hc τ hτ hτc).2 _ h7).2 _ ?_ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩⟩
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv w (Finset.mem_filter.mp hw).2⟩

def Top {N m : ℕ} (s : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))) : Prop := ∃ σ u, inr (σ, some u) ∈ s

def Apx {N m : ℕ} (j : ℕ) (s : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))) : Prop :=
  (∃ σ : Finset (Fin N), σ.card = j + 2 ∧ inr (σ, none) ∈ s) ∧ ∃ w, inl w ∈ s

lemma filter_vv_congr {N m : ℕ} {s t : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))} (h : ∀ u, vv s u ↔ vv t u) :
    univ.filter (vv s) = univ.filter (vv t) := by
  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

theorem remove_top {N : ℕ} {F : Finset (Finset (Fin N))} {j m : ℕ} {c : Finset (Fin N) → Finset (Finset (Fin m))} (hc : Good F j c)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P) :
    P (univ.filter (Zb F j c)) ↔ P (univ.filter fun s => Zb F j c s ∧ ¬ Top s) := by
  let T : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m)) → Finset (Fin m) := fun s => univ.filter fun u => ∃ σ, inr (σ, some u) ∈ s
  have hT : ∀ s u, u ∈ T s ↔ ∃ σ, inr (σ, some u) ∈ s := fun s u => by simp [T]
  have hTi : ∀ s w, T (insert (inl w) s) = T s := fun s w => by ext u; rw [hT, hT]; simp
  have hTe : ∀ s w, T (s.erase (inl w)) = T s := fun s w => by ext u; rw [hT, hT]; simp
  let x : (WithBot (Fin m))ᵒᵈ → Fin m ⊕ Finset (Fin N) × Option (Fin m) := fun k =>
    match OrderDual.ofDual k with
    | ⊥ => inr (∅, none)
    | (t : Fin m) => inl t
  have hx : ∀ s, Top s → ∃ t ∈ T s, (∀ u ∈ T s, u ≤ t) ∧ x (OrderDual.toDual (T s).max) = inl t := by
    rintro s ⟨σ, u, hu⟩
    obtain ⟨t, ht⟩ := Finset.max_of_mem ((hT s u).mpr ⟨σ, hu⟩)
    exact ⟨t, Finset.mem_of_max ht, fun w hw => Finset.le_max_of_eq hw ht, by rw [ht]; rfl⟩
  refine matchP hcol (fun s => OrderDual.toDual (T s).max) x (fun s h => h.1) (Zb_down hc) ?_ ?_ ?_
  · rintro s s' _ ⟨σ, u, hu⟩ _ hss
    exact ⟨⟨σ, u, hss.1 hu⟩, OrderDual.toDual_le_toDual.mpr (Finset.max_mono fun w hw => by
      obtain ⟨σ, h⟩ := (hT s w).mp hw; exact (hT s' w).mpr ⟨σ, hss.1 h⟩)⟩
  · rintro s ⟨h0, h1, h2, h3, h4, h5⟩ htop
    obtain ⟨t, ht, hmax, hxt⟩ := hx s htop
    simp only [hxt]
    obtain ⟨σt, hσt⟩ := (hT s t).mp ht
    have hvv : ∀ u, vv (insert (inl t) s) u ↔ vv s u := by
      intro u; unfold vv
      constructor
      · rintro (h | ⟨σ, h⟩)
        · rcases Finset.mem_insert.mp h with h | h
          · rw [Sum.inl.inj h]; exact Or.inr ⟨σt, hσt⟩
          · exact Or.inl h
        · exact Or.inr ⟨σ, by simpa using h⟩
      · exact fun h => h.imp (fun h => Finset.mem_insert_of_mem h) fun ⟨σ, h⟩ => ⟨σ, Finset.mem_insert_of_mem h⟩
    refine ⟨⟨Finset.insert_nonempty _ _, fun σ x h => h1 σ x (by simpa using h), fun σ u h => h2 σ u (by simpa using h),
      fun σ x σ' y h h' => h3 σ x σ' y (by simpa using h) (by simpa using h'), ?_, ?_⟩, ?_, by rw [hTi]⟩
    · intro σ u w hu hw
      have hu' : inr (σ, some u) ∈ s := by simpa using hu
      rcases Finset.mem_insert.mp hw with h | h
      · rw [Sum.inl.inj h]; exact hmax u ((hT s u).mpr ⟨σ, hu'⟩)
      · exact h4 σ u w hu' h
    · rw [filter_vv_congr hvv]
      refine h5.imp (fun h u => by rw [hvv]; exact h u) ?_
      rintro ⟨τ, a, b, d, e⟩; exact ⟨τ, a, b, fun σ x h => d σ x (by simpa using h), e⟩
    · obtain ⟨σ, u, hu⟩ := htop; exact ⟨σ, u, Finset.mem_insert_of_mem hu⟩
  · intro s _ htop
    obtain ⟨t, ht, hmax, hxt⟩ := hx s htop
    simp only [hxt]
    obtain ⟨σ, u, hu⟩ := htop
    have : inr (σ, some u) ∈ s.erase (inl t) := Finset.mem_erase.mpr ⟨by simp, hu⟩
    exact ⟨⟨σ, u, this⟩, ⟨_, this⟩, by rw [hTe]⟩

theorem remove_apx {N : ℕ} {F : Finset (Finset (Fin N))} {j m : ℕ} {c : Finset (Fin N) → Finset (Finset (Fin m))} (hc : Good F j c)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P) :
    P (univ.filter (Zb F j c)) ↔ P (univ.filter fun s => Zb F j c s ∧ ¬ Apx j s) := by
  let B : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m)) → Finset (Fin m) := fun s => univ.filter fun u => inl u ∈ s
  have hB : ∀ s u, u ∈ B s ↔ inl u ∈ s := fun s u => by simp [B]
  let A : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m)) → Finset (Finset (Fin N)) := fun s =>
    univ.filter fun σ => σ.card = j + 2 ∧ inr (σ, none) ∈ s
  have hA : ∀ s σ, σ ∈ A s ↔ σ.card = j + 2 ∧ inr (σ, none) ∈ s := fun s σ => by simp [A]
  have hA1 : ∀ s, Zb F j c s → ∀ σ, σ.card = j + 2 → inr (σ, none) ∈ s → A s = {σ} := by
    rintro s ⟨_, _, _, h3, _⟩ σ hσ hs
    ext σ'; rw [hA, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h'⟩
      rcases h3 _ _ _ _ h' hs with h6 | h6
      · exact Finset.eq_of_subset_of_card_le h6 (by omega)
      · exact (Finset.eq_of_subset_of_card_le h6 (by omega)).symm
    · rintro rfl; exact ⟨hσ, hs⟩
  let x : Finset (Fin N) × WithTop (Fin m) → Fin m ⊕ Finset (Fin N) × Option (Fin m) := fun k =>
    match k.2 with
    | ⊤ => inr (∅, none)
    | (t : Fin m) => inr (k.1, some t)
  have hx : ∀ s, Zb F j c s → Apx j s → ∃ σ : Finset (Fin N), ∃ t, σ.card = j + 2 ∧ inr (σ, none) ∈ s ∧ t ∈ B s ∧ (∀ u ∈ B s, t ≤ u) ∧
      x ((A s).sup id, (B s).min) = inr (σ, some t) := by
    rintro s hs ⟨⟨σ, hσ, h⟩, w, hw⟩
    obtain ⟨t, ht⟩ := Finset.min_of_mem ((hB s w).mpr hw)
    refine ⟨σ, t, hσ, h, Finset.mem_of_min ht, fun w hw => Finset.min_le_of_eq hw ht, ?_⟩
    rw [ht, hA1 s hs σ hσ h, Finset.sup_singleton]; rfl
  refine matchP hcol (fun s => ((A s).sup id, (B s).min)) x (fun s h => h.1) (Zb_down hc) ?_ ?_ ?_
  · rintro s s' hs ⟨⟨σ, hσ, h⟩, w, hw⟩ hs' hss
    refine ⟨⟨⟨σ, hσ, hss.1 h⟩, w, hss.1 hw⟩, ?_⟩
    simp only [hA1 s hs σ hσ h, hA1 s' hs' σ hσ (hss.1 h)]
    exact Prod.mk_le_mk.mpr ⟨le_rfl, Finset.min_mono fun u hu => (hB s' u).mpr (hss.1 ((hB s u).mp hu))⟩
  · rintro s hs hap
    obtain ⟨σ, t, hσ, hn, ht, hmin, hxt⟩ := hx s hs hap
    simp only [hxt]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    have ht' := (hB s t).mp ht
    have hvv : ∀ u, vv (insert (inr (σ, some t)) s) u ↔ vv s u := by
      intro u; unfold vv
      constructor
      · rintro (h | ⟨σ', h⟩)
        · exact Or.inl (by simpa using h)
        · rcases Finset.mem_insert.mp h with h | h
          · have : u = t := by simpa using (congrArg (fun p => p) (Sum.inr.inj h) |> Prod.mk.inj).2
            rw [this]; exact Or.inl ht'
          · exact Or.inr ⟨σ', h⟩
      · exact fun h => h.imp (fun h => Finset.mem_insert_of_mem h) fun ⟨σ, h⟩ => ⟨σ, Finset.mem_insert_of_mem h⟩
    have key : ∀ σ' y, inr (σ', y) ∈ insert (inr (σ, some t)) s → ∃ y', inr (σ', y') ∈ s := by
      intro σ' y h
      rcases Finset.mem_insert.mp h with h | h
      · rw [(Prod.mk.inj (Sum.inr.inj h)).1]; exact ⟨_, hn⟩
      · exact ⟨y, h⟩
    refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro σ' y h; obtain ⟨y', h'⟩ := key σ' y h; exact h1 _ _ h'
    · intro σ' u h
      rcases Finset.mem_insert.mp h with h | h
      · rw [(Prod.mk.inj (Sum.inr.inj h)).1]; exact hσ
      · exact h2 _ _ h
    · intro σ' y σ'' y' h h'
      obtain ⟨_, h⟩ := key _ _ h; obtain ⟨_, h'⟩ := key _ _ h'; exact h3 _ _ _ _ h h'
    · intro σ' u w h hw
      have hw' : inl w ∈ s := by simpa using hw
      rcases Finset.mem_insert.mp h with h | h
      · rw [Option.some.inj (Prod.mk.inj (Sum.inr.inj h)).2]; exact hmin w ((hB s w).mpr hw')
      · exact h4 _ _ _ h hw'
    · rw [filter_vv_congr hvv]
      refine h5.imp (fun h u => by rw [hvv]; exact h u) ?_
      rintro ⟨τ, a, b, d, e⟩; exact ⟨τ, a, b, fun σ' y h => by obtain ⟨_, h⟩ := key _ _ h; exact d _ _ h, e⟩
    · obtain ⟨_, w, hw⟩ := hap; exact ⟨⟨σ, hσ, Finset.mem_insert_of_mem hn⟩, w, Finset.mem_insert_of_mem hw⟩
    · congr 1
      · congr 1; ext σ'; rw [hA, hA]; simp
      · congr 1; ext u; rw [hB, hB]; simp
  · rintro s hs hap
    obtain ⟨σ, t, hσ, hn, ht, hmin, hxt⟩ := hx s hs hap
    simp only [hxt]
    have h1 : inr (σ, none) ∈ s.erase (inr (σ, some t)) := Finset.mem_erase.mpr ⟨by simp, hn⟩
    refine ⟨⟨⟨σ, hσ, h1⟩, t, Finset.mem_erase.mpr ⟨by simp, (hB s t).mp ht⟩⟩, ⟨_, h1⟩, ?_⟩
    congr 1
    · congr 1; ext σ'; rw [hA, hA]; simp
    · congr 1; ext u; rw [hB, hB]; simp

theorem iso_low {N : ℕ} {F : Finset (Finset (Fin N))} {j m : ℕ} {c : Finset (Fin N) → Finset (Finset (Fin m))}
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) :
    P (univ.filter (W F j c)) ↔ P (univ.filter fun s => Zb F j c s ∧ ¬ Top s) := by
  let f : Fin m ⊕ Finset (Fin N) → Fin m ⊕ Finset (Fin N) × Option (Fin m) := Sum.map id fun σ => (σ, none)
  have f1 : ∀ s u, inl u ∈ image f s ↔ inl u ∈ s := fun s u => by simp [f]
  have f2 : ∀ s σ, inr (σ, none) ∈ image f s ↔ inr σ ∈ s := fun s σ => by simp [f]
  have f3 : ∀ s σ u, inr (σ, some u) ∉ image f s := fun s σ u => by simp [f]
  refine P_iso' hiso f (fun _ => True) (fun _ _ _ _ => trivial) ?_ ?_ ?_
  · rintro (a | a) (b | b) _ _ h <;> simp_all [f]
  · rintro t ⟨_, ht⟩ (u | ⟨σ, _ | u⟩) hb
    · exact ⟨inl u, trivial, rfl⟩
    · exact ⟨inr σ, trivial, rfl⟩
    · exact absurd ⟨σ, u, hb⟩ ht
  · intro s _
    have hv : ∀ u, vv (image f s) u ↔ inl u ∈ s := fun u => by
      unfold vv; rw [f1]; exact ⟨fun h => h.elim id fun ⟨σ, h⟩ => absurd h (f3 _ _ _), Or.inl⟩
    have hv' : univ.filter (vv (image f s)) = univ.filter (fun u => inl u ∈ s) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv]
    have key : ∀ σ x, inr (σ, x) ∈ image f s ↔ x = none ∧ inr σ ∈ s := by
      rintro σ (_ | u)
      · rw [f2]; simp
      · simp [f3]
    unfold W Zb Top Chain
    simp only [key, hv, hv', Finset.image_nonempty]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨⟨h0, fun σ x h => h1 σ h.2, by simp, fun σ x σ' y h h' => h2 _ _ h.2 h'.2, by simp, ?_⟩, by simp⟩
      exact h3.imp id fun ⟨τ, a, b, d, e⟩ => ⟨τ, a, b, fun σ x h => d σ h.2, e⟩
    · rintro ⟨⟨h0, h1, _, h2, _, h3⟩, _⟩
      refine ⟨h0, fun σ h => h1 σ none ⟨rfl, h⟩, fun σ σ' h h' => h2 σ none σ' none ⟨rfl, h⟩ ⟨rfl, h'⟩, ?_⟩
      exact h3.imp id fun ⟨τ, a, b, d, e⟩ => ⟨τ, a, b, fun σ h => d σ none ⟨rfl, h⟩, e⟩

set_option maxHeartbeats 1000000 in
theorem iso_up {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F) {j m m' r : ℕ}
    {c : Finset (Fin N) → Finset (Finset (Fin m))} {c' : Finset (Fin N) → Finset (Finset (Fin m'))} (hc : Good F j c)
    (eC : Fin r ≃ F.filter (·.card = j + 2)) (eS : (Fin m ⊕ Fin r × Option (Fin m)) ≃ Fin m')
    (hC1 : ∀ σ ∈ F, σ.card ≤ j + 1 → c' σ = (c σ).image (image (eS ∘ inl)))
    (hC2 : ∀ i (T : Finset (Fin m ⊕ Fin r × Option (Fin m))), T.image eS ∈ c' (eC i).1 ↔
      T.Nonempty ∧ (∀ i' x, inr (i', x) ∈ T → i' = i) ∧ (∀ u w, inr (i, some u) ∈ T → inl w ∈ T → u ≤ w) ∧
      (inr (i, none) ∈ T → ∀ w, inl w ∉ T) ∧
      ((∀ u, ¬ (inl u ∈ T ∨ inr (i, some u) ∈ T)) ∨
        univ.filter (fun u => inl u ∈ T ∨ inr (i, some u) ∈ T) ∈
          ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion c))
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) :
    P (univ.filter fun s => Zb F j c s ∧ ¬ Apx j s) ↔ P (univ.filter (W F (j + 1) c')) := by
  have heC : ∀ i, (eC i).1 ∈ F ∧ (eC i).1.card = j + 2 := fun i => Finset.mem_filter.mp (eC i).2
  let g : Fin m ⊕ Finset (Fin N) × Option (Fin m) → Fin m' ⊕ Finset (Fin N) := fun z => match z with
    | inl u => inl (eS (inl u))
    | inr (σ, x) => if h : σ ∈ F.filter (·.card = j + 2) then inl (eS (inr (eC.symm ⟨σ, h⟩, x))) else inr σ
  let vA : Fin m ⊕ Finset (Fin N) × Option (Fin m) → Prop := fun z => match z with
    | inl u => True
    | inr (σ, x) => σ ∈ F ∧ j + 2 ≤ σ.card ∧ (x ≠ none → σ.card = j + 2)
  have g1 : ∀ u, g (inl u) = inl (eS (inl u)) := fun u => rfl
  have g2 : ∀ i x, g (inr ((eC i).1, x)) = inl (eS (inr (i, x))) := by
    intro i x
    change (if h : (eC i).1 ∈ F.filter (·.card = j + 2) then _ else _) = _
    rw [dif_pos (eC i).2]
    have : eC.symm ⟨(eC i).1, (eC i).2⟩ = i := eC.symm_apply_apply i
    rw [this]
  have g3 : ∀ σ x, j + 3 ≤ σ.card → g (inr (σ, x)) = inr σ := by
    intro σ x h
    exact dif_neg fun h' => by have := (Finset.mem_filter.mp h').2; omega
  have hcase : ∀ σ x, vA (inr (σ, x)) → (∃ i, (eC i).1 = σ) ∨ (j + 3 ≤ σ.card ∧ x = none) := by
    rintro σ x ⟨h1, h2, h3⟩
    by_cases h : σ.card = j + 2
    · exact Or.inl ⟨eC.symm ⟨σ, Finset.mem_filter.mpr ⟨h1, h⟩⟩, by rw [Equiv.apply_symm_apply]⟩
    · exact Or.inr ⟨by omega, by by_contra hx; exact h (h3 hx)⟩
  have hinj : ∀ a b, vA a → vA b → g a = g b → a = b := by
    rintro (u | ⟨σ, x⟩) (w | ⟨σ', y⟩) ha hb hab
    · rw [g1, g1] at hab; exact congrArg inl (Sum.inl.inj (eS.injective (Sum.inl.inj hab)))
    · rcases hcase _ _ hb with ⟨i, rfl⟩ | ⟨h, rfl⟩
      · rw [g1, g2] at hab; exact absurd (eS.injective (Sum.inl.inj hab)) (by simp)
      · rw [g1, g3 _ _ h] at hab; exact absurd hab (by simp)
    · rcases hcase _ _ ha with ⟨i, rfl⟩ | ⟨h, rfl⟩
      · rw [g1, g2] at hab; exact absurd (eS.injective (Sum.inl.inj hab)) (by simp)
      · rw [g1, g3 _ _ h] at hab; exact absurd hab (by simp)
    · rcases hcase _ _ ha with ⟨i, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcase _ _ hb with ⟨i', rfl⟩ | ⟨h', rfl⟩
      · rw [g2, g2] at hab
        have := Prod.mk.inj (Sum.inr.inj (eS.injective (Sum.inl.inj hab)))
        rw [this.1, this.2]
      · rw [g2, g3 _ _ h'] at hab; exact absurd hab (by simp)
      · rw [g2, g3 _ _ h] at hab; exact absurd hab (by simp)
      · rw [g3 _ _ h, g3 _ _ h'] at hab; rw [Sum.inr.inj hab]
  have hvi : ∀ i x, vA (inr ((eC i).1, x)) := fun i x => ⟨(heC i).1, (heC i).2.ge, fun _ => (heC i).2⟩
  refine P_iso' hiso g vA ?_ hinj ?_ ?_
  · rintro s ⟨⟨_, h1, h2, _⟩, _⟩ (u | ⟨σ, x⟩) ha
    · trivial
    · refine ⟨(h1 σ x ha).1, (h1 σ x ha).2, fun hx => ?_⟩
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.mp hx
      exact h2 σ u ha
  · rintro t ⟨_, h1, _⟩ (y | σ) hb
    · rcases h : eS.symm y with u | ⟨i, x⟩
      · exact ⟨inl u, trivial, by rw [g1, ← h, Equiv.apply_symm_apply]⟩
      · exact ⟨inr ((eC i).1, x), hvi i x, by rw [g2, ← h, Equiv.apply_symm_apply]⟩
    · obtain ⟨h2, h3⟩ := h1 σ hb
      exact ⟨inr (σ, none), ⟨h2, by omega, fun h => absurd rfl h⟩, g3 _ _ (by omega)⟩
  intro s hs
  have hm : ∀ a, vA a → (g a ∈ s.image g ↔ a ∈ s) := by
    intro a ha
    refine ⟨fun h => ?_, Finset.mem_image_of_mem g⟩
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h
    exact hinj b a (hs b hb) ha hab ▸ hb
  have G1 : ∀ u, inl (eS (inl u)) ∈ s.image g ↔ inl u ∈ s := fun u => hm (inl u) trivial
  have G2 : ∀ i x, inl (eS (inr (i, x))) ∈ s.image g ↔ inr ((eC i).1, x) ∈ s := fun i x => by
    rw [← g2]; exact hm (inr ((eC i).1, x)) (hvi i x)
  have G3 : ∀ σ, inr σ ∈ s.image g ↔ inr (σ, none) ∈ s ∧ j + 3 ≤ σ.card := by
    intro σ
    constructor
    · intro h
      obtain ⟨(u | ⟨σ', x⟩), hb, hab⟩ := Finset.mem_image.mp h
      · exact absurd hab (by rw [g1]; simp)
      · rcases hcase _ _ (hs _ hb) with ⟨i, rfl⟩ | ⟨h', rfl⟩
        · exact absurd hab (by rw [g2]; simp)
        · rw [g3 _ _ h'] at hab; obtain rfl := Sum.inr.inj hab; exact ⟨hb, h'⟩
    · rintro ⟨h, h'⟩; rw [← g3 σ none h']; exact Finset.mem_image_of_mem g h
  let T : Finset (Fin m ⊕ Fin r × Option (Fin m)) := univ.filter fun z => inl (eS z) ∈ s.image g
  have T1 : ∀ u, inl u ∈ T ↔ inl u ∈ s := fun u => by rw [← G1]; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have T2 : ∀ i x, inr (i, x) ∈ T ↔ inr ((eC i).1, x) ∈ s := fun i x => by
    rw [← G2]; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL : univ.filter (fun y => inl y ∈ s.image g) = T.image eS := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T]
    constructor
    · intro h; exact ⟨eS.symm y, by rwa [Equiv.apply_symm_apply], eS.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  have hLe : (∀ y, inl y ∉ s.image g) ↔ T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h z hz; exact h (eS z) (Finset.mem_filter.mp hz).2
    · intro h y hy; exact h (eS.symm y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Equiv.apply_symm_apply]⟩)
  have hlow : ∀ τ ∈ F, τ.card ≤ j + 1 → (T.image eS ∈ c' τ ↔ ∃ ρ ∈ c τ, T = ρ.image inl) := by
    intro τ hτ hτc
    rw [hC1 τ hτ hτc, Finset.mem_image]
    constructor
    · rintro ⟨ρ, hρ, h⟩
      refine ⟨ρ, hρ, Finset.image_injective eS.injective ?_⟩
      rw [← h, Finset.image_image]
    · rintro ⟨ρ, hρ, h⟩; exact ⟨ρ, hρ, by rw [h, Finset.image_image]⟩
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩
    refine ⟨h0.image g, fun σ h => ⟨(h1 σ none ((G3 σ).mp h).1).1, by have := ((G3 σ).mp h).2; omega⟩,
      fun σ σ' h h' => h3 _ _ _ _ ((G3 σ).mp h).1 ((G3 σ').mp h').1, ?_⟩
    rw [hLe, hL]
    by_cases hTe : T = ∅
    · exact Or.inl hTe
    right
    by_cases hsm : ∃ i x, inr ((eC i).1, x) ∈ s
    · obtain ⟨i, x, hx⟩ := hsm
      have hi : ∀ i' y, inr (i', y) ∈ T → i' = i := by
        intro i' y hy
        apply eC.injective; apply Subtype.ext
        rcases h3 _ _ _ _ ((T2 i' y).mp hy) hx with h | h
        · exact Finset.eq_of_subset_of_card_le h (by rw [(heC i).2, (heC i').2])
        · exact (Finset.eq_of_subset_of_card_le h (by rw [(heC i).2, (heC i').2])).symm
      have hvT : ∀ u, vv s u ↔ (inl u ∈ T ∨ inr (i, some u) ∈ T) := by
        intro u; rw [T1, T2]; unfold vv
        refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, h⟩⟩
        rintro ⟨σ, h⟩
        have hh := hs _ h
        rcases hcase _ _ hh with ⟨i', rfl⟩ | ⟨_, h'⟩
        · rw [← hi i' _ ((T2 _ _).mpr h)]; exact h
        · exact absurd h' (by simp)
      refine ⟨(eC i).1, (heC i).1, (heC i).2.le, ?_, (hC2 i T).mpr ⟨Finset.nonempty_iff_ne_empty.mpr hTe, hi, ?_, ?_, ?_⟩⟩
      · intro σ hσ
        obtain ⟨h7, h8⟩ := (G3 σ).mp hσ
        rcases h3 _ _ _ _ hx h7 with h | h
        · exact h
        · have := Finset.card_le_card h; rw [(heC i).2] at this; omega
      · intro u w hu hw; exact h4 _ u w ((T2 _ _).mp hu) ((T1 w).mp hw)
      · intro hn w hw; exact h6 ⟨⟨_, (heC i).2, (T2 _ _).mp hn⟩, w, (T1 w).mp hw⟩
      · refine h5.imp (fun h u hu => h u ((hvT u).mpr hu)) ?_
        rintro ⟨τ, hτ, hτc, h7, h8⟩
        refine Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h7 _ _ hx), (hF τ hτ).1, hτc⟩, ?_⟩
        convert h8 using 1
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvT]
    · have hT3 : ∀ i x, inr (i, x) ∉ T := fun i x h => hsm ⟨i, x, (T2 i x).mp h⟩
      have hvT : ∀ u, vv s u ↔ inl u ∈ T := by
        intro u; rw [T1]; unfold vv
        refine ⟨fun h => h.elim id ?_, Or.inl⟩
        rintro ⟨σ, h⟩
        rcases hcase _ _ (hs _ h) with ⟨i', rfl⟩ | ⟨_, h'⟩
        · exact absurd ⟨i', _, h⟩ hsm
        · exact absurd h' (by simp)
      obtain ⟨(u | ⟨i, x⟩), hu⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      swap
      · exact absurd hu (hT3 i x)
      obtain ⟨τ, hτ, hτc, h7, h8⟩ := h5.resolve_left fun h => h u ((hvT u).mpr hu)
      refine ⟨τ, hτ, by omega, fun σ hσ => h7 _ _ ((G3 σ).mp hσ).1, (hlow τ hτ hτc).mpr ⟨_, h8, ?_⟩⟩
      ext z; rcases z with w | ⟨i, x⟩
      · simp [hvT]
      · simp [hT3]
  · rintro ⟨h0, h1, h2, h3⟩
    rw [hLe, hL] at h3
    have hsm : ∀ σ x, inr (σ, x) ∈ s → (∃ i, (eC i).1 = σ ∧ inr (i, x) ∈ T) ∨ (j + 3 ≤ σ.card ∧ x = none ∧ inr σ ∈ s.image g) := by
      intro σ x h
      rcases hcase _ _ (hs _ h) with ⟨i, rfl⟩ | ⟨h', rfl⟩
      · exact Or.inl ⟨i, rfl, (T2 i x).mpr h⟩
      · exact Or.inr ⟨h', rfl, (G3 σ).mpr ⟨h, h'⟩⟩
    have hs0 : s.Nonempty := Finset.image_nonempty.mp h0
    have hsF : ∀ σ x, inr (σ, x) ∈ s → σ ∈ F ∧ j + 2 ≤ σ.card := fun σ x h => ⟨(hs _ h).1, (hs _ h).2.1⟩
    have hsC : ∀ σ u, inr (σ, some u) ∈ s → σ.card = j + 2 := fun σ u h => (hs _ h).2.2 (by simp)

    have hno : (∀ i x, inr (i, x) ∉ T) → ((∀ u, inl u ∉ T) ∨ ∃ τ ∈ F, τ.card ≤ j + 1 ∧ (∀ σ, inr σ ∈ s.image g → τ ⊆ σ) ∧
        univ.filter (fun u => inl u ∈ T) ∈ c τ) → Zb F j c s ∧ ¬ Apx j s := by
      intro hT h
      have hbig : ∀ σ x, inr (σ, x) ∈ s → x = none ∧ inr σ ∈ s.image g := fun σ x h => by
        rcases hsm σ x h with ⟨i, _, h'⟩ | h'
        · exact absurd h' (hT _ _)
        · exact h'.2
      have hvT : ∀ u, vv s u ↔ inl u ∈ T := by
        intro u; rw [T1]; unfold vv
        exact ⟨fun h => h.elim id fun ⟨σ, h⟩ => absurd (hbig _ _ h).1 (by simp), Or.inl⟩
      refine ⟨⟨hs0, hsF, hsC, fun σ x σ' y h h' => h2 _ _ (hbig _ _ h).2 (hbig _ _ h').2,
        fun σ u w h => absurd (hbig _ _ h).1 (by simp), ?_⟩, ?_⟩
      · refine h.imp (fun h u hu => h u ((hvT u).mp hu)) ?_
        rintro ⟨τ, a, b, d, e⟩
        refine ⟨τ, a, b, fun σ x h => d σ (hbig _ _ h).2, ?_⟩
        convert e using 1
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvT]
      · rintro ⟨⟨σ, hσ, h⟩, _⟩
        have := ((G3 σ).mp (hbig _ _ h).2).2; omega
    rcases h3 with h3 | ⟨τ, hτ, hτc, h4, h5⟩
    · exact hno (fun i x h => by rw [h3] at h; simp at h) (Or.inl fun u h => by rw [h3] at h; simp at h)
    by_cases hτ1 : τ.card ≤ j + 1
    · obtain ⟨ρ, hρ, hTρ⟩ := (hlow τ hτ hτ1).mp h5
      refine hno (fun i x h => by rw [hTρ] at h; simp at h) (Or.inr ⟨τ, hτ, hτ1, h4, ?_⟩)
      convert hρ using 1
      ext u; rw [hTρ]; simp
    · obtain ⟨i, rfl⟩ : ∃ i, (eC i).1 = τ :=
        ⟨eC.symm ⟨τ, Finset.mem_filter.mpr ⟨hτ, by omega⟩⟩, by rw [Equiv.apply_symm_apply]⟩
      obtain ⟨_, h6, h7, h8, h9⟩ := (hC2 i T).mp h5
      have hsub : ∀ σ x, inr (σ, x) ∈ s → (σ = (eC i).1 ∧ inr (i, x) ∈ T) ∨ (x = none ∧ inr σ ∈ s.image g) := by
        intro σ x h
        rcases hsm σ x h with ⟨i', rfl, h'⟩ | h'
        · obtain rfl := h6 _ _ h'; exact Or.inl ⟨rfl, h'⟩
        · exact Or.inr h'.2
      have hvT : ∀ u, vv s u ↔ (inl u ∈ T ∨ inr (i, some u) ∈ T) := by
        intro u; rw [T1, T2]; unfold vv
        refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, h⟩⟩
        rintro ⟨σ, h⟩
        rcases hsub _ _ h with ⟨rfl, _⟩ | ⟨h', _⟩
        · exact h
        · exact absurd h' (by simp)
      have hle : ∀ σ x, inr (σ, x) ∈ s → (eC i).1 ⊆ σ := by
        intro σ x h
        rcases hsub _ _ h with ⟨rfl, _⟩ | ⟨_, h'⟩
        · exact Finset.Subset.refl _
        · exact h4 σ h'
      refine ⟨⟨hs0, hsF, hsC, ?_, ?_, ?_⟩, ?_⟩
      · intro σ x σ' y h h'
        rcases hsub _ _ h with ⟨rfl, _⟩ | ⟨_, h10⟩
        · exact Or.inl (hle _ _ h')
        · rcases hsub _ _ h' with ⟨rfl, _⟩ | ⟨_, h11⟩
          · exact Or.inr (hle _ _ h)
          · exact h2 _ _ h10 h11
      · intro σ u w h hw
        rcases hsub _ _ h with ⟨_, h10⟩ | ⟨h', _⟩
        · exact h7 u w h10 ((T1 w).mpr hw)
        · exact absurd h' (by simp)
      · refine h9.imp (fun h u hu => h u ((hvT u).mp hu)) ?_
        intro h
        obtain ⟨τ', hτ', h10⟩ := Finset.mem_biUnion.mp h
        obtain ⟨h11, h12, h13⟩ := Finset.mem_filter.mp hτ'
        have h14 := Finset.mem_powerset.mp h11
        refine ⟨τ', (hF _ hτ).2 _ h14 h12, h13, fun σ x h => h14.trans (hle _ _ h), ?_⟩
        convert h10 using 1
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvT]
      · rintro ⟨⟨σ, hσ, h⟩, w, hw⟩
        rcases hsub _ _ h with ⟨_, h10⟩ | ⟨_, h10⟩
        · exact h8 h10 w ((T1 w).mpr hw)
        · have := ((G3 σ).mp h10).2; omega

def Zo {N : ℕ} (F : Finset (Finset (Fin N))) (s : Finset (Finset (Fin N) ⊕ Finset (Fin N))) : Prop :=
  s.Nonempty ∧ (∀ σ, inl σ ∈ s → σ ∈ F) ∧ Chain (fun σ => inl σ ∈ s) ∧ (∀ e, inr e ∈ s → e ∈ F ∧ e.card = 2) ∧
    (∀ e e', inr e ∈ s → inr e' ∈ s → e = e') ∧
    ∀ e σ, inr e ∈ s → inl σ ∈ s → e ⊆ σ ∨ ∃ h : e.Nonempty, σ = {e.min' h}

def Dg {N : ℕ} (s : Finset (Finset (Fin N) ⊕ Finset (Fin N))) : Prop :=
  ∃ e, ∃ h : e.Nonempty, e.card = 2 ∧ inl e ∈ s ∧ inl {e.min' h} ∈ s

lemma Zo_down {N : ℕ} {F : Finset (Finset (Fin N))} : ∀ s t, Zo F s → t ⊆ s → t.Nonempty → Zo F t := by
  rintro s t ⟨_, h1, h2, h3, h4, h5⟩ hts ht
  exact ⟨ht, fun σ h => h1 σ (hts h), fun σ σ' h h' => h2 σ σ' (hts h) (hts h'), fun e h => h3 e (hts h),
    fun e e' h h' => h4 e e' (hts h) (hts h'), fun e σ h h' => h5 e σ (hts h) (hts h')⟩

theorem remove_mid {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P) :
    P (univ.filter (Zo F)) ↔ P (univ.filter fun s => Zo F s ∧ ¬ ∃ e, inr e ∈ s) := by
  let E : Finset (Finset (Fin N) ⊕ Finset (Fin N)) → Finset (Finset (Fin N)) := fun s => univ.filter fun e => inr e ∈ s
  have hE : ∀ s e, e ∈ E s ↔ inr e ∈ s := fun s e => by simp [E]
  have hE1 : ∀ s, Zo F s → ∀ e, inr e ∈ s → (E s).sup id = e := by
    intro s hs e he
    have : E s = {e} := by
      ext e'; rw [hE, Finset.mem_singleton]
      exact ⟨fun h => hs.2.2.2.2.1 _ _ h he, fun h => h ▸ he⟩
    rw [this, Finset.sup_singleton]; rfl
  let x : Finset (Fin N) → Finset (Fin N) ⊕ Finset (Fin N) := fun e => if h : e.Nonempty then inl {e.min' h} else inl ∅
  refine matchP hcol (fun s => (E s).sup id) x (fun s h => h.1) Zo_down ?_ ?_ ?_
  · rintro s s' hs ⟨e, he⟩ hs' hss
    exact ⟨⟨e, hss.1 he⟩, by rw [hE1 s hs e he, hE1 s' hs' e (hss.1 he)]⟩
  · rintro s hs ⟨e, he⟩
    have hEe := hE1 s hs e he
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    have hne := (hF e (h3 e he).1).1
    have hxe : x ((E s).sup id) = inl {e.min' hne} := by rw [hEe]; exact dif_pos hne
    simp only [hxe]
    have hcmp : ∀ σ, inl σ ∈ s → {e.min' hne} ⊆ σ := by
      intro σ hσ
      rcases h5 e σ he hσ with h | ⟨_, h⟩
      · exact Finset.singleton_subset_iff.mpr (h (Finset.min'_mem _ _))
      · rw [h]
    refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, fun e' h => h3 e' (by simpa using h),
      fun e' e'' h h' => h4 e' e'' (by simpa using h) (by simpa using h'), ?_⟩, ⟨e, Finset.mem_insert_of_mem he⟩, ?_⟩
    · intro σ h
      rcases Finset.mem_insert.mp h with h | h
      · rw [Sum.inl.inj h]
        exact (hF e (h3 e he).1).2 _ (Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _)) (Finset.singleton_nonempty _)
      · exact h1 σ h
    · intro σ σ' h h'
      rcases Finset.mem_insert.mp h with h | h <;> rcases Finset.mem_insert.mp h' with h' | h'
      · rw [Sum.inl.inj h, Sum.inl.inj h']; exact Or.inl (Finset.Subset.refl _)
      · rw [Sum.inl.inj h]; exact Or.inl (hcmp σ' h')
      · rw [Sum.inl.inj h']; exact Or.inr (hcmp σ h)
      · exact h2 σ σ' h h'
    · intro e' σ h h'
      have he' : inr e' ∈ s := by simpa using h
      rcases Finset.mem_insert.mp h' with h' | h'
      · obtain rfl := h4 _ _ he' he
        exact Or.inr ⟨hne, Sum.inl.inj h'⟩
      · exact h5 e' σ he' h'
    · congr 1; ext1 e'; rw [hE, hE]; simp
  · rintro s hs ⟨e, he⟩
    have hEe := hE1 s hs e he
    have hne := (hF e (hs.2.2.2.1 e he).1).1
    have hxe : x ((E s).sup id) = inl {e.min' hne} := by rw [hEe]; exact dif_pos hne
    simp only [hxe]
    have : inr e ∈ s.erase (inl {e.min' hne}) := Finset.mem_erase.mpr ⟨by simp, he⟩
    exact ⟨⟨e, this⟩, ⟨_, this⟩, by congr 1; ext1 e'; rw [hE, hE]; simp⟩

theorem remove_diag {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P) :
    P (univ.filter (Zo F)) ↔ P (univ.filter fun s => Zo F s ∧ ¬ Dg s) := by
  let E : Finset (Finset (Fin N) ⊕ Finset (Fin N)) → Finset (Finset (Fin N)) := fun s => univ.filter fun e => e.card = 2 ∧ inl e ∈ s
  have hE : ∀ s e, e ∈ E s ↔ e.card = 2 ∧ inl e ∈ s := fun s e => by simp [E]
  have hE1 : ∀ s, Zo F s → ∀ e, e.card = 2 → inl e ∈ s → (E s).sup id = e := by
    intro s hs e hc he
    have : E s = {e} := by
      ext e'; rw [hE, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h'⟩
        rcases hs.2.2.1 _ _ h' he with h6 | h6
        · exact Finset.eq_of_subset_of_card_le h6 (by omega)
        · exact (Finset.eq_of_subset_of_card_le h6 (by omega)).symm
      · rintro rfl; exact ⟨hc, he⟩
    rw [this, Finset.sup_singleton]; rfl
  refine matchP hcol (fun s => (E s).sup id) (fun e => inr e) (fun s h => h.1) Zo_down ?_ ?_ ?_
  · rintro s s' hs ⟨e, hne, hc, he, hm⟩ hs' hss
    exact ⟨⟨e, hne, hc, hss.1 he, hss.1 hm⟩, by rw [hE1 s hs e hc he, hE1 s' hs' e hc (hss.1 he)]⟩
  · rintro s hs ⟨e, hne, hc, he, hm⟩
    simp only [hE1 s hs e hc he]
    have hEe := hE1 s hs e hc he
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    have huniq : ∀ e', inr e' ∈ s → e' = e := by
      intro e' h
      rcases h5 e' e h he with h6 | ⟨h7, h6⟩
      · exact Finset.eq_of_subset_of_card_le h6 (by have := (h3 e' h).2; omega)
      · rw [h6, Finset.card_singleton] at hc; omega
    have hall : ∀ e', inr e' ∈ insert (inr e) s → e' = e := by
      intro e' h
      rcases Finset.mem_insert.mp h with h | h
      · exact Sum.inr.inj h
      · exact huniq e' h
    refine ⟨⟨Finset.insert_nonempty _ _, fun σ h => h1 σ (by simpa using h), fun σ σ' h h' => h2 σ σ' (by simpa using h) (by simpa using h'),
      fun e' h => by rw [hall e' h]; exact ⟨h1 e he, hc⟩, fun e' e'' h h' => (hall e' h).trans (hall e'' h').symm, ?_⟩,
      ⟨e, hne, hc, Finset.mem_insert_of_mem he, Finset.mem_insert_of_mem hm⟩, ?_⟩
    · intro e' σ h h'
      obtain rfl := hall e' h
      have hσ : inl σ ∈ s := by simpa using h'
      rcases h2 _ _ hσ he with h6 | h6
      · by_cases hσe : σ = e'
        · exact Or.inl hσe.symm.subset
        · right; refine ⟨hne, ?_⟩
          have hσne := (hF σ (h1 σ hσ)).1
          have hlt : σ.card < e'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h6, hσe⟩)
          have h7 : σ.card = 1 := by have := hσne.card_pos; omega
          rcases h2 _ _ hσ hm with h8 | h8
          · exact Finset.eq_of_subset_of_card_le h8 (by rw [h7, Finset.card_singleton])
          · exact (Finset.eq_of_subset_of_card_le h8 (by rw [h7, Finset.card_singleton])).symm
      · exact Or.inl h6
    · rw [← hEe]; congr 1; ext1 e'; rw [hE, hE]; simp
  · rintro s hs ⟨e, hne, hc, he, hm⟩
    simp only [hE1 s hs e hc he]
    have hEe := hE1 s hs e hc he
    have h1 : inl e ∈ s.erase (inr e) := Finset.mem_erase.mpr ⟨by simp, he⟩
    exact ⟨⟨e, hne, hc, h1, Finset.mem_erase.mpr ⟨by simp, hm⟩⟩, ⟨_, h1⟩,
      by rw [← hEe]; congr 1; ext1 e'; rw [hE, hE]; simp⟩

theorem mid_iff {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) (hcol : Col P) :
    P (univ.filter fun s => Zo F s ∧ ¬ Dg s) ↔ P (univ.filter (Sd F)) := by
  refine (remove_diag hF hcol).symm.trans ((remove_mid hF hcol).trans (Iff.symm ?_))
  refine P_iso' hiso inl (fun _ => True) (fun _ _ _ _ => trivial) (fun a b _ _ h => Sum.inl.inj h) ?_ ?_
  · rintro t ⟨_, ht⟩ (σ | e) hb
    · exact ⟨σ, trivial, rfl⟩
    · exact absurd ⟨e, hb⟩ ht
  · intro s _
    unfold Sd Zo Chain
    simp

def pth {A : Type} [DecidableEq A] (a b c d : A) : Finset (Finset A) := {{a}, {b}, {c}, {d}, {a, b}, {b, c}, {c, d}}

set_option maxHeartbeats 1000000 in
lemma mem_pth {A : Type} [DecidableEq A] {a b c d : A} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (s : Finset A) : s ∈ pth a b c d ↔ s.Nonempty ∧ (∀ x ∈ s, x = a ∨ x = b ∨ x = c ∨ x = d) ∧
      ¬ (a ∈ s ∧ c ∈ s) ∧ ¬ (b ∈ s ∧ d ∈ s) ∧ ¬ (a ∈ s ∧ d ∈ s) := by
  unfold pth
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]
  · rintro ⟨h0, h, h7, h8, h9⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hs : ∀ t : Finset A, (a ∈ s ↔ a ∈ t) → (b ∈ s ↔ b ∈ t) → (c ∈ s ↔ c ∈ t) → (d ∈ s ↔ d ∈ t) →
        (∀ x ∈ t, x = a ∨ x = b ∨ x = c ∨ x = d) → s = t := by
      intro t ha hb hc hd ht
      have key : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → (x ∈ s ↔ x ∈ t) := by
        intro x hx
        rcases hx with h | h | h | h <;> rw [h] <;> assumption
      ext x; exact ⟨fun hx => (key x (h x hx)).mp hx, fun hx => (key x (ht x hx)).mpr hx⟩
    have n1 := h1.symm; have n2 := h2.symm; have n3 := h3.symm; have n4 := h4.symm; have n5 := h5.symm; have n6 := h6.symm
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s <;> by_cases hd : d ∈ s
    all_goals try (first | exact (h7 ⟨by assumption, by assumption⟩).elim | exact (h8 ⟨by assumption, by assumption⟩).elim | exact (h9 ⟨by assumption, by assumption⟩).elim)
    · have := hs {a, b} (by simp [ha]) (by simp [hb]) (by simp [hc, n2, n4]) (by simp [hd, n3, n5]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this))))
    · have := hs {a} (by simp [ha]) (by simp [hb, n1]) (by simp [hc, n2]) (by simp [hd, n3]) (by intro x hx; simp at hx; tauto)
      exact Or.inl this
    · have := hs {b, c} (by simp [ha, h1, h2]) (by simp [hb]) (by simp [hc]) (by simp [hd, n5, n6]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this)))))
    · have := hs {b} (by simp [ha, h1]) (by simp [hb]) (by simp [hc, n4]) (by simp [hd, n5]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inl this)
    · have := hs {c, d} (by simp [ha, h2, h3]) (by simp [hb, h4, h5]) (by simp [hc]) (by simp [hd]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (this))))))
    · have := hs {c} (by simp [ha, h2]) (by simp [hb, h4]) (by simp [hc]) (by simp [hd, n6]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inl this))
    · have := hs {d} (by simp [ha, h3]) (by simp [hb, h5]) (by simp [hc, h6]) (by simp [hd]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inr (Or.inl this)))
    · obtain ⟨x, hx⟩ := h0
      rcases h x hx with h | h | h | h <;> rw [h] at hx <;> contradiction

lemma two_minmax {N : ℕ} {e : Finset (Fin N)} (h : e.Nonempty) (hc : e.card = 2) :
    e.min' h ≠ e.max' h ∧ ∀ σ ⊆ e, σ.card = 1 → σ = {e.min' h} ∨ σ = {e.max' h} := by
  have hlt : e.min' h < e.max' h := Finset.min'_lt_max'_of_card e (by omega)
  refine ⟨hlt.ne, ?_⟩
  have he : ({e.min' h, e.max' h} : Finset (Fin N)) = e := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hlt.ne, hc])
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.min'_mem _ _
    · exact Finset.max'_mem _ _
  intro σ hσ h1
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
  have hx := hσ (Finset.mem_singleton_self x)
  rw [← he] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx
  · exact Or.inl (congrArg _ hx)
  · exact Or.inr (congrArg _ hx)

def Qv {N : ℕ} (F : Finset (Finset (Fin N))) : Finset (Fin N) ⊕ Finset (Fin N) → Prop
  | inl σ => σ ∈ F ∧ σ.card ≤ 2
  | inr e => e ∈ F ∧ e.card = 2

set_option maxHeartbeats 1000000 in
theorem iso_base {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F) {m : ℕ}
    {c : Finset (Fin N) → Finset (Finset (Fin m))} (α : Finset (Fin N) ⊕ Finset (Fin N) → Fin m)
    (hα : ∀ p q, Qv F p → Qv F q → α p = α q → p = q)
    (hc1 : ∀ σ ∈ F, σ.card = 1 → c σ = {{α (inl σ)}})
    (hc2 : ∀ e ∈ F, ∀ h : e.Nonempty, e.card = 2 → c e = pth (α (inl {e.min' h})) (α (inr e)) (α (inl e)) (α (inl {e.max' h})))
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) :
    P (univ.filter fun s => Zo F s ∧ ¬ Dg s) ↔ P (univ.filter (W F 1 c)) := by
  let g : Finset (Fin N) ⊕ Finset (Fin N) → Fin m ⊕ Finset (Fin N) := fun z => match z with
    | inl σ => if σ.card ≤ 2 then inl (α (inl σ)) else inr σ
    | inr e => inl (α (inr e))
  let vA : Finset (Fin N) ⊕ Finset (Fin N) → Prop := fun z => match z with
    | inl σ => σ ∈ F
    | inr e => e ∈ F ∧ e.card = 2
  have gQ : ∀ q, Qv F q → g q = inl (α q) := by
    rintro (σ | e) h
    · exact if_pos h.2
    · rfl
  have gB : ∀ σ, 3 ≤ σ.card → g (inl σ) = inr σ := fun σ h => if_neg (by omega)
  have hcase : ∀ q, vA q → Qv F q ∨ ∃ σ, q = inl σ ∧ 3 ≤ σ.card ∧ σ ∈ F := by
    rintro (σ | e) h
    · by_cases h2 : σ.card ≤ 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨σ, rfl, by omega, h⟩
    · exact Or.inl h
  have hQv : ∀ q, Qv F q → vA q := by
    rintro (σ | e) h
    · exact h.1
    · exact h
  have hsing : ∀ e ∈ F, ∀ x ∈ e, ({x} : Finset (Fin N)) ∈ F := fun e he x hx =>
    (hF e he).2 _ (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
  have hinj : ∀ a b, vA a → vA b → g a = g b → a = b := by
    intro a b ha hb hab
    rcases hcase a ha with h | ⟨σ, rfl, h, _⟩ <;> rcases hcase b hb with h' | ⟨σ', rfl, h', _⟩
    · rw [gQ a h, gQ b h'] at hab; exact hα a b h h' (Sum.inl.inj hab)
    · rw [gQ a h, gB _ h'] at hab; exact absurd hab (by simp)
    · rw [gB _ h, gQ b h'] at hab; exact absurd hab (by simp)
    · rw [gB _ h, gB _ h'] at hab; rw [Sum.inr.inj hab]

  have hpt : ∀ e ∈ F, ∀ h : e.Nonempty, e.card = 2 → Qv F (inl {e.min' h}) ∧ Qv F (inr e) ∧ Qv F (inl e) ∧ Qv F (inl {e.max' h}) := by
    intro e he h hc
    exact ⟨⟨hsing e he _ (Finset.min'_mem _ _), by simp⟩, ⟨he, hc⟩, ⟨he, hc.le⟩, ⟨hsing e he _ (Finset.max'_mem _ _), by simp⟩⟩
  have hmp : ∀ e (he : e ∈ F) (h : e.Nonempty) (hc : e.card = 2) (s : Finset (Fin m)), s ∈ c e ↔ s.Nonempty ∧
      (∀ x ∈ s, x = α (inl {e.min' h}) ∨ x = α (inr e) ∨ x = α (inl e) ∨ x = α (inl {e.max' h})) ∧
      ¬ (α (inl {e.min' h}) ∈ s ∧ α (inl e) ∈ s) ∧ ¬ (α (inr e) ∈ s ∧ α (inl {e.max' h}) ∈ s) ∧
      ¬ (α (inl {e.min' h}) ∈ s ∧ α (inl {e.max' h}) ∈ s) := by
    intro e he h hc s
    obtain ⟨q1, q2, q3, q4⟩ := hpt e he h hc
    have hmm := (two_minmax h hc).1
    have hcs : ∀ x : Fin N, ({x} : Finset (Fin N)) ≠ e := fun x hx => by rw [← hx, Finset.card_singleton] at hc; omega
    rw [hc2 e he h hc]
    refine mem_pth ?_ ?_ ?_ ?_ ?_ ?_ s
    · exact fun h => absurd (hα _ _ q1 q2 h) (by simp)
    · exact fun h => hcs _ (Sum.inl.inj (hα _ _ q1 q3 h))
    · exact fun h => hmm (Finset.singleton_injective (Sum.inl.inj (hα _ _ q1 q4 h)))
    · exact fun h => absurd (hα _ _ q2 q3 h) (by simp)
    · exact fun h => absurd (hα _ _ q2 q4 h) (by simp)
    · exact fun h => hcs _ (Sum.inl.inj (hα _ _ q3 q4 h)).symm
  have hcard : ∀ τ ∈ F, τ.card ≤ 1 + 1 → τ.card = 1 ∨ τ.card = 2 := fun τ hτ h => by
    have := (hF τ hτ).1.card_pos; omega
  refine P_iso' hiso g vA ?_ hinj ?_ ?_
  · rintro s ⟨⟨_, h1, _, h2, _⟩, _⟩ (σ | e) ha
    · exact h1 σ ha
    · exact h2 e ha
  · rintro t ⟨_, h1, _, h3⟩ (y | σ) hb
    · obtain ⟨τ, hτ, hτc, _, h5⟩ := h3.resolve_left fun h => h y hb
      have hy : y ∈ univ.filter (fun u => inl u ∈ t) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      suffices ∃ q, Qv F q ∧ y = α q by
        obtain ⟨q, hq, rfl⟩ := this; exact ⟨q, hQv q hq, gQ q hq⟩
      rcases hcard τ hτ hτc with hc | hc
      · rw [hc1 τ hτ hc, Finset.mem_singleton] at h5
        rw [h5, Finset.mem_singleton] at hy
        exact ⟨inl τ, ⟨hτ, by omega⟩, hy⟩
      · have hne := (hF τ hτ).1
        obtain ⟨q1, q2, q3, q4⟩ := hpt τ hτ hne hc
        rcases ((hmp τ hτ hne hc _).mp h5).2.1 y hy with h | h | h | h
        · exact ⟨_, q1, h⟩
        · exact ⟨_, q2, h⟩
        · exact ⟨_, q3, h⟩
        · exact ⟨_, q4, h⟩
    · exact ⟨inl σ, (h1 σ hb).1, gB σ (h1 σ hb).2⟩
  intro s hs
  have hm : ∀ a, vA a → (g a ∈ s.image g ↔ a ∈ s) := by
    intro a ha
    refine ⟨fun h => ?_, Finset.mem_image_of_mem g⟩
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h
    exact hinj b a (hs b hb) ha hab ▸ hb
  have G1 : ∀ q, Qv F q → (α q ∈ univ.filter (fun u => inl u ∈ s.image g) ↔ q ∈ s) := by
    intro q hq
    rw [Finset.mem_filter, ← gQ q hq, hm q (hQv q hq)]; simp
  have G2 : ∀ y, inl y ∈ s.image g → ∃ q, Qv F q ∧ q ∈ s ∧ y = α q := by
    intro y hy
    obtain ⟨q, hq, h⟩ := Finset.mem_image.mp hy
    rcases hcase q (hs q hq) with h' | ⟨σ, rfl, h', _⟩
    · rw [gQ q h'] at h; exact ⟨q, h', hq, (Sum.inl.inj h).symm⟩
    · rw [gB σ h'] at h; exact absurd h (by simp)
  have G3 : ∀ σ, inr σ ∈ s.image g ↔ inl σ ∈ s ∧ 3 ≤ σ.card := by
    intro σ
    constructor
    · intro hy
      obtain ⟨q, hq, h⟩ := Finset.mem_image.mp hy
      rcases hcase q (hs q hq) with h' | ⟨σ', rfl, h', _⟩
      · rw [gQ q h'] at h; exact absurd h (by simp)
      · rw [gB σ' h'] at h; obtain rfl := Sum.inr.inj h; exact ⟨hq, h'⟩
    · rintro ⟨h, h'⟩; rw [← gB σ h']; exact Finset.mem_image_of_mem g h
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩
    refine ⟨h0.image g, fun σ h => ⟨h1 σ ((G3 σ).mp h).1, ((G3 σ).mp h).2⟩,
      fun σ σ' h h' => h2 _ _ ((G3 σ).mp h).1 ((G3 σ').mp h').1, ?_⟩
    by_cases hemp : ∀ u, inl u ∉ s.image g
    · exact Or.inl hemp
    right
    push Not at hemp
    obtain ⟨y0, hy0⟩ := hemp
    have hne0 : (univ.filter fun u => inl u ∈ s.image g).Nonempty := ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩⟩
    by_cases hex : ∃ e, e ∈ F ∧ e.card = 2 ∧ (inr e ∈ s ∨ inl e ∈ s)
    · obtain ⟨e, he, hc, hes⟩ := hex
      have hne := (hF e he).1
      obtain ⟨q1, q2, q3, q4⟩ := hpt e he hne hc
      have hmm := two_minmax hne hc
      have hbig : ∀ σ, inl σ ∈ s → 2 ≤ σ.card → e ⊆ σ := by
        intro σ hσ h
        rcases hes with hes | hes
        · rcases h5 e σ hes hσ with h7 | ⟨_, h7⟩
          · exact h7
          · rw [h7, Finset.card_singleton] at h; omega
        · rcases h2 _ _ hes hσ with h7 | h7
          · exact h7
          · exact (Finset.eq_of_subset_of_card_le h7 (by omega)).symm.subset
      refine ⟨e, he, hc.le, fun σ h => hbig σ ((G3 σ).mp h).1 (by have := ((G3 σ).mp h).2; omega), (hmp e he hne hc _).mpr ⟨hne0, ?_, ?_, ?_, ?_⟩⟩
      · intro y hy
        obtain ⟨q, hq, hqs, rfl⟩ := G2 y (Finset.mem_filter.mp hy).2
        rcases q with σ | e'
        · obtain ⟨hσF, hσc⟩ := hq
          rcases hcard σ hσF hσc with h | h
          · rcases hes with hes | hes
            · rcases h5 e σ hes hqs with h7 | ⟨_, h7⟩
              · have := Finset.card_le_card h7; omega
              · exact Or.inl (by rw [h7])
            · have h8 : σ ⊆ e := by
                rcases h2 _ _ hes hqs with h7 | h7
                · have := Finset.card_le_card h7; omega
                · exact h7
              rcases hmm.2 σ h8 h with h9 | h9
              · exact Or.inl (by rw [h9])
              · exact Or.inr (Or.inr (Or.inr (by rw [h9])))
          · have := Finset.eq_of_subset_of_card_le (hbig σ hqs h.ge) (by omega)
            exact Or.inr (Or.inr (Or.inl (by rw [this])))
        · right; left
          rcases hes with hes | hes
          · rw [h4 _ _ hqs hes]
          · rcases h5 e' e hqs hes with h7 | ⟨_, h7⟩
            · rw [Finset.eq_of_subset_of_card_le h7 (by rw [hc, hq.2])]
            · rw [h7, Finset.card_singleton] at hc; omega
      · rw [G1 _ q1, G1 _ q3]; rintro ⟨h, h'⟩; exact h6 ⟨e, hne, hc, h', h⟩
      · rw [G1 _ q2, G1 _ q4]; rintro ⟨h, h'⟩
        rcases h5 _ _ h h' with h7 | ⟨_, h7⟩
        · have := Finset.card_le_card h7; rw [hc, Finset.card_singleton] at this; omega
        · exact hmm.1 (Finset.singleton_injective h7).symm
      · rw [G1 _ q1, G1 _ q4]; rintro ⟨h, h'⟩
        rcases h2 _ _ h h' with h7 | h7
        · exact hmm.1 (Finset.mem_singleton.mp (h7 (Finset.mem_singleton_self _)))
        · exact hmm.1 (Finset.mem_singleton.mp (h7 (Finset.mem_singleton_self _))).symm
    · have hone : ∀ q, Qv F q → q ∈ s → ∃ σ, q = inl σ ∧ σ ∈ F ∧ σ.card = 1 := by
        rintro (σ | e) hq hqs
        · rcases hcard σ hq.1 hq.2 with h | h
          · exact ⟨σ, rfl, hq.1, h⟩
          · exact absurd ⟨σ, hq.1, h, Or.inr hqs⟩ hex
        · exact absurd ⟨e, hq.1, hq.2, Or.inl hqs⟩ hex
      obtain ⟨q, hq, hqs, rfl⟩ := G2 y0 hy0
      obtain ⟨σ, rfl, hσF, hσc⟩ := hone q hq hqs
      refine ⟨σ, hσF, by omega, ?_, ?_⟩
      · intro σ' h
        obtain ⟨h7, h8⟩ := (G3 σ').mp h
        rcases h2 _ _ hqs h7 with h9 | h9
        · exact h9
        · have := Finset.card_le_card h9; omega
      · rw [hc1 σ hσF hσc, Finset.mem_singleton]
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨(G1 _ hq).mpr hqs, ?_⟩
        intro y hy
        obtain ⟨q', hq', hqs', rfl⟩ := G2 y (Finset.mem_filter.mp hy).2
        obtain ⟨σ', rfl, _, hσc'⟩ := hone q' hq' hqs'
        rcases h2 _ _ hqs hqs' with h9 | h9
        · rw [Finset.eq_of_subset_of_card_le h9 (by omega)]
        · rw [Finset.eq_of_subset_of_card_le h9 (by omega)]
  · rintro ⟨h0, h1, h2, h3⟩
    have hs0 : s.Nonempty := Finset.image_nonempty.mp h0
    have hsF : ∀ σ, inl σ ∈ s → σ ∈ F := fun σ h => hs _ h
    have hsE : ∀ e, inr e ∈ s → e ∈ F ∧ e.card = 2 := fun e h => hs _ h
    have hflag : ∀ σ, inl σ ∈ s → 3 ≤ σ.card → inr σ ∈ s.image g := fun σ h h' => (G3 σ).mpr ⟨h, h'⟩

    have main : ∀ (τ : Finset (Fin N)), (∀ σ, inr σ ∈ s.image g → τ ⊆ σ) → (∀ σ, inl σ ∈ s → σ.card ≤ 2 → σ ⊆ τ) →
        (∀ σ σ', inl σ ∈ s → inl σ' ∈ s → σ.card ≤ 2 → σ'.card ≤ 2 → σ ⊆ σ' ∨ σ' ⊆ σ) → (∀ e, inr e ∈ s → e = τ) →
        (∀ e σ, inr e ∈ s → inl σ ∈ s → σ.card ≤ 2 → e ⊆ σ ∨ ∃ h : e.Nonempty, σ = {e.min' h}) → ¬ Dg s → Zo F s ∧ ¬ Dg s := by
      intro τ a1 a2 a3 a4 a5 a6
      refine ⟨⟨hs0, hsF, ?_, hsE, fun e e' h h' => (a4 e h).trans (a4 e' h').symm, ?_⟩, a6⟩
      · intro σ σ' h h'
        by_cases hc : σ.card ≤ 2 <;> by_cases hc' : σ'.card ≤ 2
        · exact a3 σ σ' h h' hc hc'
        · exact Or.inl ((a2 σ h hc).trans (a1 σ' (hflag σ' h' (by omega))))
        · exact Or.inr ((a2 σ' h' hc').trans (a1 σ (hflag σ h (by omega))))
        · exact h2 _ _ (hflag σ h (by omega)) (hflag σ' h' (by omega))
      · intro e σ h h'
        by_cases hc : σ.card ≤ 2
        · exact a5 e σ h h' hc
        · exact Or.inl (a4 e h ▸ a1 σ (hflag σ h' (by omega)))
    have hlowmem : ∀ q, Qv F q → q ∈ s → α q ∈ univ.filter (fun u => inl u ∈ s.image g) := fun q hq h => (G1 q hq).mpr h
    rcases h3 with h3 | ⟨τ, hτ, hτc, h4, h5⟩
    · have hno : ∀ q, Qv F q → q ∉ s := fun q hq h => h3 _ (Finset.mem_filter.mp (hlowmem q hq h)).2
      have hno1 : ∀ σ, inl σ ∈ s → ¬ σ.card ≤ 2 := fun σ h h' => hno (inl σ) ⟨hsF σ h, h'⟩ h
      have hno2 : ∀ e, inr e ∉ s := fun e h => hno (inr e) (hsE e h) h
      exact main ∅ (fun σ _ => Finset.empty_subset σ) (fun σ h h' => absurd h' (hno1 σ h)) (fun σ _ h _ h' => absurd h' (hno1 σ h))
        (fun e h => absurd h (hno2 e)) (fun e _ h => absurd h (hno2 e))
        (by rintro ⟨e, _, hc, h, _⟩; exact hno1 e h hc.le)
    rcases hcard τ hτ hτc with hc | hc
    · rw [hc1 τ hτ hc, Finset.mem_singleton] at h5
      have honly : ∀ q, Qv F q → q ∈ s → q = inl τ := by
        intro q hq h
        have := hlowmem q hq h
        rw [h5, Finset.mem_singleton] at this
        exact hα _ _ hq ⟨hτ, by omega⟩ this
      have ho1 : ∀ σ, inl σ ∈ s → σ.card ≤ 2 → σ = τ := fun σ h h' => Sum.inl.inj (honly (inl σ) ⟨hsF σ h, h'⟩ h)
      have ho2 : ∀ e, inr e ∉ s := fun e h => absurd (honly (inr e) (hsE e h) h) (by simp)
      exact main τ h4 (fun σ h h' => (ho1 σ h h').subset) (fun σ σ' h h' a b => Or.inl (by rw [ho1 σ h a, ho1 σ' h' b]))
        (fun e h => absurd h (ho2 e)) (fun e _ h => absurd h (ho2 e))
        (by rintro ⟨e, _, hc', h, _⟩; have := ho1 e h hc'.le; rw [this] at hc'; omega)
    · have hne := (hF τ hτ).1
      obtain ⟨q1, q2, q3, q4⟩ := hpt τ hτ hne hc
      have hmm := two_minmax hne hc
      obtain ⟨_, b1, b2, b3, b4⟩ := (hmp τ hτ hne hc _).mp h5
      rw [G1 _ q1, G1 _ q3] at b2; rw [G1 _ q2, G1 _ q4] at b3; rw [G1 _ q1, G1 _ q4] at b4
      have honly : ∀ q, Qv F q → q ∈ s → q = inl {τ.min' hne} ∨ q = inr τ ∨ q = inl τ ∨ q = inl {τ.max' hne} := by
        intro q hq h
        rcases b1 _ (hlowmem q hq h) with h' | h' | h' | h'
        · exact Or.inl (hα _ _ hq q1 h')
        · exact Or.inr (Or.inl (hα _ _ hq q2 h'))
        · exact Or.inr (Or.inr (Or.inl (hα _ _ hq q3 h')))
        · exact Or.inr (Or.inr (Or.inr (hα _ _ hq q4 h')))
      have ho1 : ∀ σ, inl σ ∈ s → σ.card ≤ 2 → σ = {τ.min' hne} ∨ σ = τ ∨ σ = {τ.max' hne} := by
        intro σ h h'
        rcases honly (inl σ) ⟨hsF σ h, h'⟩ h with a | a | a | a
        · exact Or.inl (Sum.inl.inj a)
        · exact absurd a (by simp)
        · exact Or.inr (Or.inl (Sum.inl.inj a))
        · exact Or.inr (Or.inr (Sum.inl.inj a))
      have ho2 : ∀ e, inr e ∈ s → e = τ := by
        intro e h
        rcases honly (inr e) (hsE e h) h with a | a | a | a
        · exact absurd a (by simp)
        · exact Sum.inr.inj a
        · exact absurd a (by simp)
        · exact absurd a (by simp)
      have hs1 : ∀ σ, inl σ ∈ s → σ.card ≤ 2 → σ ⊆ τ := by
        intro σ h h'
        rcases ho1 σ h h' with a | a | a
        · rw [a]; exact Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _)
        · exact a.subset
        · rw [a]; exact Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _)
      refine main τ h4 hs1 ?_ ho2 ?_ ?_
      · intro σ σ' h h' a b
        rcases ho1 σ h a with d | d | d
        · rcases ho1 σ' h' b with d' | d' | d'
          · exact Or.inl (by rw [d, d'])
          · rw [d']; exact Or.inl (hs1 σ h a)
          · rw [d] at h; rw [d'] at h'; exact absurd ⟨h, h'⟩ b4
        · rw [d]; exact Or.inr (hs1 σ' h' b)
        · rcases ho1 σ' h' b with d' | d' | d'
          · rw [d] at h; rw [d'] at h'; exact absurd ⟨h', h⟩ b4
          · rw [d']; exact Or.inl (hs1 σ h a)
          · exact Or.inl (by rw [d, d'])
      · intro e σ h h' a
        obtain rfl := ho2 e h
        rcases ho1 σ h' a with d | d | d
        · exact Or.inr ⟨hne, d⟩
        · exact Or.inl d.symm.subset
        · rw [d] at h'; exact absurd ⟨h, h'⟩ b3
      · rintro ⟨e, he, hc', h, h'⟩
        rcases ho1 e h hc'.le with d | d | d
        · rw [d, Finset.card_singleton] at hc'; omega
        · subst d; exact b2 ⟨h', h⟩
        · rw [d, Finset.card_singleton] at hc'; omega

lemma isSimp_image {A B : Type} [DecidableEq A] [DecidableEq B] {K : Finset (Finset A)} (hK : IsSimpComplex K) (f : A → B) :
    IsSimpComplex (K.image (image f)) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨(hK s hs).1.image f, fun u hu hne => ?_⟩
  obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.mp hu
  exact Finset.mem_image_of_mem _ ((hK s hs).2 s' hs' (Finset.image_nonempty.mp hne))

theorem stage {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F) {j m m' r : ℕ}
    {c : Finset (Fin N) → Finset (Finset (Fin m))} {c' : Finset (Fin N) → Finset (Finset (Fin m'))} (hc : Good F j c)
    (eC : Fin r ≃ F.filter (·.card = j + 2)) (eS : (Fin m ⊕ Fin r × Option (Fin m)) ≃ Fin m')
    (hC1 : ∀ σ ∈ F, σ.card ≤ j + 1 → c' σ = (c σ).image (image (eS ∘ inl)))
    (hC2 : let S i := ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion c
      let cc i := univ.filter fun s : Finset _ => s.Nonempty ∧
        (s ∈ (S i).image (image inl) ∨ ∃ σ ∈ S i, let g u := inr (i, some u)
          s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)
      ∀ i, c' (eC i).1 = (cc i).image (image eS))
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) (hcol : Col P) :
    Good F (j + 1) c' ∧ (P (univ.filter (W F (j + 1) c')) ↔ P (univ.filter (W F j c))) := by
  have heC : ∀ i, (eC i).1 ∈ F ∧ (eC i).1.card = j + 2 := fun i => Finset.mem_filter.mp (eC i).2
  have hτ : ∀ i, ∀ τ ∈ ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1), τ ∈ F ∧ τ.card ≤ j + 1 := by
    intro i τ h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp h
    exact ⟨(hF _ (heC i).1).2 τ (Finset.mem_powerset.mp h1) h2, h3⟩
  have hS : ∀ i, IsSimpComplex (((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion c) := by
    intro i s hs
    obtain ⟨τ, h1, h2⟩ := Finset.mem_biUnion.mp hs
    have h3 := (hc τ (hτ i τ h1).1 (hτ i τ h1).2).2 s h2
    exact ⟨h3.1, fun t ht hne => Finset.mem_biUnion.mpr ⟨τ, h1, h3.2 t ht hne⟩⟩
  have hSne : ∀ i, (((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion c).Nonempty := by
    intro i
    obtain ⟨a, ha⟩ := (hF _ (heC i).1).1
    have h1 : ({a} : Finset (Fin N)) ∈ ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha), Finset.singleton_nonempty a, by simp⟩
    obtain ⟨s, hs⟩ := (hc _ (hτ i _ h1).1 (hτ i _ h1).2).1
    exact ⟨s, Finset.mem_biUnion.mpr ⟨_, h1, hs⟩⟩
  have hgood : Good F (j + 1) c' := by
    intro τ hτF hτc
    by_cases h : τ.card ≤ j + 1
    · rw [hC1 τ hτF h]
      exact ⟨(hc τ hτF h).1.image _, isSimp_image (hc τ hτF h).2 _⟩
    · obtain ⟨i, rfl⟩ : ∃ i, (eC i).1 = τ :=
        ⟨eC.symm ⟨τ, Finset.mem_filter.mpr ⟨hτF, by omega⟩⟩, by rw [Equiv.apply_symm_apply]⟩
      rw [hC2 i]
      constructor
      · obtain ⟨σ, hσ⟩ := hSne i
        exact Finset.Nonempty.image ⟨σ.image inl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hS i) σ hσ).1.image _,
          Or.inl (Finset.mem_image_of_mem _ hσ)⟩⟩ _
      · refine isSimp_image ?_ _
        intro s hs
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
        refine ⟨h1, fun t ht hne => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_⟩⟩
        rcases h2 with h2 | ⟨σ, hσ, h2 | ⟨t', h2⟩⟩
        · exact Or.inl ((isSimp_image (hS i) inl s h2).2 t ht hne)
        · exact Or.inr ⟨σ, hσ, Or.inl (ht.trans h2)⟩
        · exact Or.inr ⟨σ, hσ, Or.inr ⟨t', ht.trans h2⟩⟩
  refine ⟨hgood, ?_⟩
  have hup := iso_up hF hc eC eS hC1 (by
    intro i T
    rw [← cc_iff (hS i) (hSne i) i T, hC2 i, Finset.mem_image]
    constructor
    · rintro ⟨T', hT', h⟩
      rw [← Finset.image_injective eS.injective h]; exact (Finset.mem_filter.mp hT').2
    · intro h; exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩) (P := P) hiso
  exact hup.symm.trans ((remove_apx hc hcol).symm.trans ((remove_top hc hcol).trans (iso_low hiso).symm))

end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H2

open OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H2 in
set_option maxHeartbeats 1000000 in
private theorem startTwo : Aux361723.Start.Claim2 := by
  unfold Aux361723.Start.Claim2
  intro ic N F hF m1 φ dom hφ c1 M C hbase hstep P hiso hcol hP
  obtain ⟨e1, _, hC1⟩ := hbase
  have hiso' : Iso P := hiso
  have hcol' : Col P := hcol
  have hF' : IsSimpComplex F := hF
  classical
  let α : Finset (Fin N) ⊕ Finset (Fin N) → Fin (M 1) := fun z =>
    if hN : Nonempty (Fin N) then
      match z with
      | inl σ => if h : σ.Nonempty ∧ σ.card = 1 then e1.symm (φ (inl (σ.min' h.1))) else e1.symm (φ (inr (σ, 1)))
      | inr e => e1.symm (φ (inr (e, 0)))
    else e1.symm (φ (inr (∅, 0)))
  have hα0 : ∀ e : Finset (Fin N), e.Nonempty → α (inr e) = e1.symm (φ (inr (e, 0))) := fun e h => dif_pos ⟨h.choose⟩
  have hα1 : ∀ σ : Finset (Fin N), ∀ h : σ.Nonempty, σ.card = 1 → α (inl σ) = e1.symm (φ (inl (σ.min' h))) := fun σ h h1 => by
    change (if hN : Nonempty (Fin N) then _ else _) = _
    rw [dif_pos ⟨h.choose⟩]; exact dif_pos ⟨h, h1⟩
  have hα2 : ∀ σ : Finset (Fin N), σ.Nonempty → σ.card = 2 → α (inl σ) = e1.symm (φ (inr (σ, 1))) := fun σ h h1 => by
    change (if hN : Nonempty (Fin N) then _ else _) = _
    rw [dif_pos ⟨h.choose⟩]; exact dif_neg (by omega)
  have hmin1 : ∀ σ : Finset (Fin N), ∀ h : σ.Nonempty, σ.card = 1 → {σ.min' h} = σ := by
    intro σ h h1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    simp
  have hsg : ∀ x : Fin N, α (inl {x}) = e1.symm (φ (inl x)) := fun x => by
    rw [hα1 {x} (Finset.singleton_nonempty x) (Finset.card_singleton x)]; simp

  have hsrc : ∀ q, Qv F q → ∃ z, dom z ∧ α q = e1.symm (φ z) ∧
      ((∃ v, z = inl v ∧ q = inl {v}) ∨ (∃ e : Finset (Fin N), z = inr (e, 1) ∧ q = inl e) ∨ ∃ e, z = inr (e, 0) ∧ q = inr e) := by
    rintro (σ | e) hq
    · have hne := (hF' σ hq.1).1
      by_cases h1 : σ.card = 1
      · refine ⟨inl (σ.min' hne), ?_, hα1 σ hne h1, Or.inl ⟨_, rfl, by rw [hmin1 σ hne h1]⟩⟩
        change ({σ.min' hne} : Finset (Fin N)) ∈ F
        rw [hmin1 σ hne h1]; exact hq.1
      · have h2 : σ.card = 2 := by have := hne.card_pos; have := hq.2; omega
        exact ⟨inr (σ, 1), ⟨hq.1, h2⟩, hα2 σ hne h2, Or.inr (Or.inl ⟨σ, rfl, rfl⟩)⟩
    · exact ⟨inr (e, 0), hq, hα0 e (hF' e hq.1).1, Or.inr (Or.inr ⟨e, rfl, rfl⟩)⟩
  have hα : ∀ p q, Qv F p → Qv F q → α p = α q → p = q := by
    intro p q hp hq h
    obtain ⟨z, hz, h1, h2⟩ := hsrc p hp
    obtain ⟨w, hw, h3, h4⟩ := hsrc q hq
    rw [h1, h3] at h
    have hzw := hφ z w hz hw (e1.symm.injective h)
    subst hzw
    rcases h2 with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
      rcases h4 with ⟨v', h5, rfl⟩ | ⟨e', h5, rfl⟩ | ⟨e', h5, rfl⟩
    · rw [Sum.inl.inj h5]
    · exact absurd h5 (by simp)
    · exact absurd h5 (by simp)
    · exact absurd h5 (by simp)
    · rw [(Prod.mk.inj (Sum.inr.inj h5)).1]
    · exact absurd (Prod.mk.inj (Sum.inr.inj h5)).2 (by decide)
    · exact absurd h5 (by simp)
    · exact absurd (Prod.mk.inj (Sum.inr.inj h5)).2 (by decide)
    · rw [(Prod.mk.inj (Sum.inr.inj h5)).1]
  have hC1' : ∀ σ, C 1 σ = (c1 σ).image (image e1.symm) := by
    intro σ; ext s; rw [hC1, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h, by rw [Finset.image_image]; simp⟩
    · rintro ⟨t, ht, rfl⟩; rw [Finset.image_image]; simpa using ht
  have hc1 : ∀ σ ∈ F, σ.card = 1 → C 1 σ = {{α (inl σ)}} := by
    intro σ hσ h1
    have hne := (hF' σ hσ).1
    have h2 : c1 σ = {{φ (inl (σ.min' hne))}} := dif_pos ⟨hne, h1⟩
    rw [hC1', h2, hα1 σ hne h1]; simp
  have hc2 : ∀ e ∈ F, ∀ h : e.Nonempty, e.card = 2 →
      C 1 e = pth (α (inl {e.min' h})) (α (inr e)) (α (inl e)) (α (inl {e.max' h})) := by
    intro e he hne h2
    have h3 : c1 e = pth (φ (inl (e.min' hne))) (φ (inr (e, 0))) (φ (inr (e, 1))) (φ (inl (e.max' hne))) := by
      refine (dif_neg (by omega)).trans ((dif_pos ⟨hne, h2⟩).trans ?_)
      rfl
    rw [hC1', h3, hsg, hsg, hα0 e hne, hα2 e hne h2]
    unfold pth
    simp only [Finset.image_insert, Finset.image_singleton]
  have hG1 : Good F 1 (C 1) := by
    intro τ hτ hτc
    have hne := (hF' τ hτ).1
    by_cases h1 : τ.card = 1
    · rw [hc1 τ hτ h1]
      refine ⟨Finset.singleton_nonempty _, ?_⟩
      intro s hs
      rw [Finset.mem_singleton] at hs; subst hs
      exact ⟨Finset.singleton_nonempty _, fun t ht htn => Finset.mem_singleton.mpr ((Finset.Nonempty.subset_singleton_iff htn).mp ht)⟩
    · have h2 : τ.card = 2 := by have := hne.card_pos; omega
      have hs1 : ∀ x ∈ τ, Qv F (inl {x}) := fun x hx =>
        ⟨(hF' τ hτ).2 _ (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x), by simp⟩
      have q1 := hs1 _ (Finset.min'_mem τ hne)
      have q4 := hs1 _ (Finset.max'_mem τ hne)
      have q2 : Qv F (inr τ) := ⟨hτ, h2⟩
      have q3 : Qv F (inl τ) := ⟨hτ, h2.le⟩
      have hcs : ∀ x : Fin N, ({x} : Finset (Fin N)) ≠ τ := fun x hx => by rw [← hx, Finset.card_singleton] at h2; omega
      have hmm := (two_minmax hne h2).1
      rw [hc2 τ hτ hne h2]
      refine ⟨⟨{α (inl {τ.min' hne})}, by unfold pth; simp⟩, ?_⟩
      have hmp := mem_pth (a := α (inl {τ.min' hne})) (b := α (inr τ)) (c := α (inl τ)) (d := α (inl {τ.max' hne}))
        (fun h => absurd (hα _ _ q1 q2 h) (by simp)) (fun h => hcs _ (Sum.inl.inj (hα _ _ q1 q3 h)))
        (fun h => hmm (Finset.singleton_injective (Sum.inl.inj (hα _ _ q1 q4 h)))) (fun h => absurd (hα _ _ q2 q3 h) (by simp))
        (fun h => absurd (hα _ _ q2 q4 h) (by simp)) (fun h => hcs _ (Sum.inl.inj (hα _ _ q3 q4 h)).symm)
      intro s hs
      obtain ⟨a0, a1, a2, a3, a4⟩ := (hmp s).mp hs
      exact ⟨a0, fun t ht htn => (hmp t).mpr ⟨htn, fun x hx => a1 x (ht hx), fun h => a2 ⟨ht h.1, ht h.2⟩,
        fun h => a3 ⟨ht h.1, ht h.2⟩, fun h => a4 ⟨ht h.1, ht h.2⟩⟩⟩
  have hB : P (univ.filter (W F 1 (C 1))) ↔ P F :=
    (iso_base hF' α hα hc1 hc2 (P := P) hiso').symm.trans ((mid_iff hF' (P := P) hiso' hcol').trans (sd_iff hF' (P := P) hiso' hcol'))
  have hind : ∀ j, 1 ≤ j → j ≤ max 3 N → Good F j (C j) ∧ (P (univ.filter (W F j (C j))) ↔ P F) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact ⟨hG1, hB⟩
    | succ j hj ih =>
      intro hjD
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨r', eC, eS, _, h4, h5⟩ := hstep j hj (by omega)
      obtain ⟨h6, h7⟩ := stage hF' h1 eC eS h4 h5 (P := P) hiso' hcol'
      exact ⟨h6, h7.trans h2⟩
  obtain ⟨hGD, hD⟩ := hind (max 3 N) (by omega) le_rfl
  refine hD.mp ((P_iso hiso' (K := F.biUnion (C (max 3 N))) (L := univ.filter (W F (max 3 N) (C (max 3 N)))) inl ?_ ?_ ?_).mp hP)
  · intro s hs
    obtain ⟨τ, hτ, h1⟩ := Finset.mem_biUnion.mp hs
    have hτN : τ.card ≤ N := by simpa using Finset.card_le_univ τ
    have hτc : τ.card ≤ max 3 N + 1 := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hGD τ hτ hτc).2 s h1).1.image _, fun σ h => ?_, fun σ σ' h => ?_, Or.inr ⟨τ, hτ, hτc, fun σ h => ?_, ?_⟩⟩
    · simp at h
    · simp at h
    · simp at h
    · convert h1 using 1; ext u; simp
  · intro t ht
    obtain ⟨h0, h1, _, h3⟩ := (Finset.mem_filter.mp ht).2
    have hno : ∀ σ, inr σ ∉ t := by
      intro σ h
      have h4 := (h1 σ h).2
      have h5 : σ.card ≤ N := by simpa using Finset.card_le_univ σ
      omega
    obtain ⟨(u | σ), hu⟩ := h0
    · obtain ⟨τ, hτ, _, _, h4⟩ := h3.resolve_left fun h => h u hu
      refine ⟨_, Finset.mem_biUnion.mpr ⟨τ, hτ, h4⟩, ?_⟩
      ext z; rcases z with w | σ
      · simp
      · simp [hno]
    · exact absurd hu (hno σ)
  · intro _ _ _ _ a _ b _ h; exact Sum.inl.inj h
end

section
open Finset Sum Function

namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H3

section CombinatorialEngine

variable {V : Type} [DecidableEq V] (W : Finset (Finset V))
variable (Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop)

private def IsSimpMap {α : Type*} (W : Finset (Finset V))
    (T : Finset (Finset α)) (F : α → V) : Prop :=
  ∀ σ ∈ T, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ T) ∧ σ.image F ∈ W

private def QClosed (W : Finset (Finset V))
    (Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop) : Prop :=
  (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T F1 F2,
    (∀ σ ∈ T, σ.image F1 ∈ W) → (∀ u, F2 (ι u) = F1 u) →
    (Q N1 T F1 ↔ Q N2 (T.image (image ι)) F2)) ∧
  (∀ {N} T F (σ τ : Finset (Fin N)),
    IsSimpMap W T F →
    σ ∈ T → τ ∈ T → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
    (Q N T F ↔ Q N ((T.erase σ).erase τ) F))

private lemma isSimpMap_collapse {α : Type*} [DecidableEq α] {W : Finset (Finset V)}
    {T : Finset (Finset α)} {F : α → V}
    (hT : IsSimpMap W T F) {σ τ : Finset α}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) :
    IsSimpMap W ((T.erase σ).erase τ) F := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hT s hs''.2).1, fun t hts ht => ?_, (hT s hs''.2).2.2⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hT s hs''.2).2.1 t hts ht⟩⟩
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

private lemma batch_collapse_fin {W : Finset (Finset V)}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q) {N : ℕ} (F : Fin N → V) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset (Fin N))) (x : Fin N),
      S.card = k → IsSimpMap W C F → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (Q N C F ↔ Q N (C \ (S ∪ S.image (insert x))) F) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp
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
          have ha' := hτρ.1 ha
          rcases Finset.mem_insert.mp ha' with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : Q N C F ↔ Q N ((C.erase σ).erase τ) F :=
      hQ.2 C F σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpMap W C' F := isSimpMap_collapse hC hτσ hfree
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
          have : a ∈ insert x τ := h ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | hmem
          · exact absurd ha hp.1
          · exact hmem
        · intro ha
          have : a ∈ insert x t := h.symm ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · exact Or.inl (Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩)
      · obtain ⟨t', ht'S, rfl⟩ := Finset.mem_image.mp hρT
        refine Or.inr (Finset.mem_image.mpr ⟨t', Finset.mem_erase.mpr ⟨?_, ht'S⟩, rfl⟩)
        intro h
        subst h
        exact hρ''.1 rfl
    have hih := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨t, htS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases htτ : t = τ
          · subst htτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨t, ⟨htτ, htS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        refine ⟨⟨fun h => hnot (Or.inl (h ▸ hτS)), fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩), hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨t, ⟨_, htS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨t, htS, rfl⟩)
    rw [hset] at hih
    exact hstep.trans hih

private lemma prism_gen_fin {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {N1 N2 : ℕ} (e : Fin N1 ↪ Fin N2)
    (T : Finset (Finset (Fin N1))) (F1 : Fin N1 → V) (F2 : Fin N2 → V)
    (hT : IsSimpMap W T F1)
    (hcontig : ∀ σ ∈ T, σ.image F1 ∪ (σ.image e).image F2 ∈ W) :
    Q N1 T F1 ↔ Q N2 (T.image (image e)) F2 := by
  let M := N1 + N2
  let ιL : Fin N1 ↪o Fin M :=
    ⟨⟨Fin.castAdd N2, Fin.castAdd_injective N1 N2⟩, by intro a b; exact Iff.rfl⟩
  let ιR : Fin N2 ↪o Fin M :=
    ⟨⟨Fin.natAdd N1, Fin.natAdd_injective N2 N1⟩, by
      intro a b; change N1 + a.1 ≤ N1 + b.1 ↔ a.1 ≤ b.1; omega⟩
  let gL : Fin N1 → Fin M := fun u => ιL u
  let gR : Fin N1 → Fin M := fun u => ιR (e u)
  have hgL_inj : Injective gL := ιL.injective
  have hgR_inj : Injective gR := ιR.injective.comp e.injective
  have hLR_disj : ∀ u v : Fin N1, gL u ≠ gR v := by
    intro u v h
    have hv : (gL u).1 = (gR v).1 := congrArg Fin.val h
    change u.1 = N1 + (e v).1 at hv
    omega
  let FM : Fin M → V := fun x =>
    if h : x.1 < N1 then F1 ⟨x.1, h⟩ else F2 ⟨x.1 - N1, by omega⟩
  have hFM_L : ∀ u : Fin N1, FM (ιL u) = F1 u := by
    intro u
    have hval : (ιL u).1 = u.1 := rfl
    dsimp only [FM]
    rw [dif_pos (by rw [hval]; exact u.2)]
    rfl
  have hFM_R : ∀ w : Fin N2, FM (ιR w) = F2 w := by
    intro w
    have hval : (ιR w).1 = N1 + w.1 := rfl
    have hnot : ¬ ((ιR w).1 < N1) := by rw [hval]; omega
    dsimp only [FM]
    rw [dif_neg hnot]
    congr 1; apply Fin.ext; dsimp; rw [hval]; omega
  let pface (σ : Finset (Fin N1)) (k : Fin N1) : Finset (Fin M) :=
    (σ.filter (· ≤ k)).image gL ∪ (σ.filter (k ≤ ·)).image gR
  let Prism : Finset (Finset (Fin M)) :=
    univ.filter fun s => s.Nonempty ∧ ∃ σ ∈ T, ∃ k : Fin N1, s ⊆ pface σ k
  have hPrism_simp : IsSimpMap W Prism FM := by
    intro s hs
    simp only [Prism, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hsne, σ, hσ, k, hsub⟩ := hs
    refine ⟨hsne, fun t hts ht => ?_, ?_⟩
    · simp only [Prism, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, σ, hσ, k, hts.trans hsub⟩
    · refine hW_dc _ (hcontig σ hσ) (s.image FM) ?_ (hsne.image FM)
      intro v hv
      obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hv
      rcases Finset.mem_union.mp (hsub hxs) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        rw [hFM_L u]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem F1 (Finset.mem_filter.mp hu).1)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        rw [hFM_R (e u)]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem F2
          (Finset.mem_image_of_mem e (Finset.mem_filter.mp hu).1))

  let stageR (t : ℕ) : Finset (Finset (Fin M)) :=
    Prism.filter fun s => ∀ u : Fin N1, t ≤ u.1 → gL u ∉ s
  have hstageR_simp : ∀ t, IsSimpMap W (stageR t) FM := by
    intro t s hs
    have hs' := Finset.mem_filter.mp hs
    have hsm := hPrism_simp s hs'.1
    refine ⟨hsm.1, fun a has ha => Finset.mem_filter.mpr ⟨hsm.2.1 a has ha, fun u hu hmem => hs'.2 u hu (has hmem)⟩, hsm.2.2⟩
  have hstepR : ∀ k : Fin N1, Q M (stageR (k.1 + 1)) FM ↔ Q M (stageR k.1) FM := by
    intro k
    let C := stageR (k.1 + 1)
    let x := gR k
    let S := C.filter fun s => gL k ∈ s ∧ x ∉ s
    have hSC : S ⊆ C := Finset.filter_subset _ _
    have hpair : ∀ s ∈ S, x ∉ s ∧ insert x s ∈ C ∧ insert x s ∉ S := by
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hsC := Finset.mem_filter.mp hs'.1
      have hsP := Finset.mem_filter.mp hsC.1
      obtain ⟨_, σ, hσ, k0, hsub⟩ := hsP.2
      have hkσ : k ∈ σ := by
        rcases Finset.mem_union.mp (hsub hs'.2.1) with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
          exact hgL_inj hu_eq ▸ (Finset.mem_filter.mp hu).1
        · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h2
          exact absurd hu_eq.symm (hLR_disj k u)
      have hk_le_k0 : k ≤ k0 := by
        rcases Finset.mem_union.mp (hsub hs'.2.1) with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
          exact hgL_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
        · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h2
          exact absurd hu_eq.symm (hLR_disj k u)
      refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self x s)⟩
      refine Finset.mem_filter.mpr ⟨?_, fun u hu hmem => ?_⟩
      · simp only [Prism, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.insert_nonempty _ _, σ, hσ, k, Finset.insert_subset ?_ ?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkσ, le_rfl⟩, rfl⟩)
        · intro y hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            have huk : u ≤ k := by
              by_contra hgt; push Not at hgt
              exact hsC.2 u (by change k.1 + 1 ≤ u.1; omega) hy
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, huk⟩, rfl⟩)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans hk_le_k0 (Finset.mem_filter.mp hu).2⟩, rfl⟩)
      · rcases Finset.mem_insert.mp hmem with heq | hmem'
        · exact hLR_disj u k heq
        · exact hsC.2 u hu hmem'
    have hclosed : ∀ s ∈ S, ∀ ρ ∈ C, s ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
      intro s hs ρ hρ hlt
      have hs' := Finset.mem_filter.mp hs
      have hgkρ : gL k ∈ ρ := hlt.1 hs'.2.1
      by_cases hxρ : x ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
        have hgk_er : gL k ∈ ρ.erase x := Finset.mem_erase.mpr ⟨hLR_disj k k, hgkρ⟩
        have herC : ρ.erase x ∈ C := (hstageR_simp (k.1 + 1) ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨gL k, hgk_er⟩
        exact Finset.mem_filter.mpr ⟨herC, hgk_er, Finset.notMem_erase _ _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hgkρ, hxρ⟩)
    have hbatch := batch_collapse_fin hQ FM S.card C S x rfl (hstageR_simp (k.1 + 1)) hSC hpair hclosed
    have hset : C \ (S ∪ S.image (insert x)) = stageR k.1 := by
      ext s
      simp only [C, S, stageR, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
      constructor
      · rintro ⟨⟨hsP, hno⟩, hnotS, hnotT⟩
        refine ⟨hsP, fun u hu hmem => ?_⟩
        by_cases huk : u.1 = k.1
        · have hueq : u = k := Fin.ext huk
          subst hueq
          by_cases hxs : x ∈ s
          · apply hnotT
            refine ⟨s.erase x, ⟨⟨?_, ?_⟩, ?_, Finset.notMem_erase _ _⟩, Finset.insert_erase hxs⟩
            · exact (hPrism_simp s hsP).2.1 _ (Finset.erase_subset _ _)
                ⟨gL u, Finset.mem_erase.mpr ⟨hLR_disj u u, hmem⟩⟩
            · intro v hv hvm; exact hno v hv (Finset.mem_of_mem_erase hvm)
            · exact Finset.mem_erase.mpr ⟨hLR_disj u u, hmem⟩
          · exact hnotS ⟨⟨hsP, hno⟩, hmem, hxs⟩
        · exact hno u (by omega) hmem
      · rintro ⟨hsP, hno⟩
        refine ⟨⟨hsP, fun u hu => hno u (by omega)⟩, fun h => hno k le_rfl h.2.1, ?_⟩
        rintro ⟨t, ⟨_, hgt, _⟩, rfl⟩
        exact hno k le_rfl (Finset.mem_insert_of_mem hgt)
    rw [hset] at hbatch
    exact hbatch
  have hcolR : Q M Prism FM ↔ Q M (stageR 0) FM := by
    have hfull : stageR N1 = Prism := by
      ext s; simp only [stageR, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ u hu; omega
    rw [← hfull]
    have hind : ∀ t : ℕ, t ≤ N1 → (Q M (stageR t) FM ↔ Q M (stageR 0) FM) := by
      intro t
      induction t with
      | zero => intro _; exact Iff.rfl
      | succ t ih =>
        intro ht
        exact (hstepR ⟨t, ht⟩).trans (ih (by omega))
    exact hind N1 le_rfl

  let stageL (t : ℕ) : Finset (Finset (Fin M)) :=
    Prism.filter fun s => ∀ u : Fin N1, u.1 < t → gR u ∉ s
  have hstageL_simp : ∀ t, IsSimpMap W (stageL t) FM := by
    intro t s hs
    have hs' := Finset.mem_filter.mp hs
    have hsm := hPrism_simp s hs'.1
    refine ⟨hsm.1, fun a has ha => Finset.mem_filter.mpr ⟨hsm.2.1 a has ha, fun u hu hmem => hs'.2 u hu (has hmem)⟩, hsm.2.2⟩
  have hstepL : ∀ k : Fin N1, Q M (stageL k.1) FM ↔ Q M (stageL (k.1 + 1)) FM := by
    intro k
    let C := stageL k.1
    let x := gL k
    let S := C.filter fun s => gR k ∈ s ∧ x ∉ s
    have hSC : S ⊆ C := Finset.filter_subset _ _
    have hpair : ∀ s ∈ S, x ∉ s ∧ insert x s ∈ C ∧ insert x s ∉ S := by
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hsC := Finset.mem_filter.mp hs'.1
      have hsP := Finset.mem_filter.mp hsC.1
      obtain ⟨_, σ, hσ, k0, hsub⟩ := hsP.2
      have hkσ : k ∈ σ := by
        rcases Finset.mem_union.mp (hsub hs'.2.1) with h1 | h2
        · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h1
          exact absurd hu_eq (hLR_disj u k)
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          exact hgR_inj hu_eq ▸ (Finset.mem_filter.mp hu).1
      have hk0_le_k : k0 ≤ k := by
        rcases Finset.mem_union.mp (hsub hs'.2.1) with h1 | h2
        · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h1
          exact absurd hu_eq (hLR_disj u k)
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          exact hgR_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
      refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self x s)⟩
      refine Finset.mem_filter.mpr ⟨?_, fun u hu hmem => ?_⟩
      · simp only [Prism, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.insert_nonempty _ _, σ, hσ, k, Finset.insert_subset ?_ ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkσ, le_rfl⟩, rfl⟩)
        · intro y hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans (Finset.mem_filter.mp hu).2 hk0_le_k⟩, rfl⟩)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            have hku : k ≤ u := by
              by_contra hlt; push Not at hlt
              exact hsC.2 u hlt hy
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hku⟩, rfl⟩)
      · rcases Finset.mem_insert.mp hmem with heq | hmem'
        · exact hLR_disj k u heq.symm
        · exact hsC.2 u hu hmem'
    have hclosed : ∀ s ∈ S, ∀ ρ ∈ C, s ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
      intro s hs ρ hρ hlt
      have hs' := Finset.mem_filter.mp hs
      have hgkρ : gR k ∈ ρ := hlt.1 hs'.2.1
      by_cases hxρ : x ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
        have hgk_er : gR k ∈ ρ.erase x := Finset.mem_erase.mpr ⟨(hLR_disj k k).symm, hgkρ⟩
        have herC : ρ.erase x ∈ C := (hstageL_simp k.1 ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨gR k, hgk_er⟩
        exact Finset.mem_filter.mpr ⟨herC, hgk_er, Finset.notMem_erase _ _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hgkρ, hxρ⟩)
    have hbatch := batch_collapse_fin hQ FM S.card C S x rfl (hstageL_simp k.1) hSC hpair hclosed
    have hset : C \ (S ∪ S.image (insert x)) = stageL (k.1 + 1) := by
      ext s
      simp only [C, S, stageL, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
      constructor
      · rintro ⟨⟨hsP, hno⟩, hnotS, hnotT⟩
        refine ⟨hsP, fun u hu hmem => ?_⟩
        by_cases huk : u.1 = k.1
        · have hueq : u = k := Fin.ext huk
          subst hueq
          by_cases hxs : x ∈ s
          · apply hnotT
            refine ⟨s.erase x, ⟨⟨?_, ?_⟩, ?_, Finset.notMem_erase _ _⟩, Finset.insert_erase hxs⟩
            · exact (hPrism_simp s hsP).2.1 _ (Finset.erase_subset _ _)
                ⟨gR u, Finset.mem_erase.mpr ⟨(hLR_disj u u).symm, hmem⟩⟩
            · intro v hv hvm; exact hno v hv (Finset.mem_of_mem_erase hvm)
            · exact Finset.mem_erase.mpr ⟨(hLR_disj u u).symm, hmem⟩
          · exact hnotS ⟨⟨hsP, hno⟩, hmem, hxs⟩
        · exact hno u (by omega) hmem
      · rintro ⟨hsP, hno⟩
        refine ⟨⟨hsP, fun u hu => hno u (by omega)⟩, fun h => hno k (Nat.lt_succ_self _) h.2.1, ?_⟩
        rintro ⟨t, ⟨_, hgt, _⟩, rfl⟩
        exact hno k (Nat.lt_succ_self _) (Finset.mem_insert_of_mem hgt)
    rw [hset] at hbatch
    exact hbatch
  have hcolL : Q M Prism FM ↔ Q M (stageL N1) FM := by
    have hzero : stageL 0 = Prism := by
      ext s; simp only [stageL, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ u hu; omega
    rw [← hzero]
    have hind : ∀ t : ℕ, t ≤ N1 → (Q M (stageL 0) FM ↔ Q M (stageL t) FM) := by
      intro t
      induction t with
      | zero => intro _; exact Iff.rfl
      | succ t ih =>
        intro ht
        exact (ih (by omega)).trans (hstepL ⟨t, ht⟩)
    exact hind N1 le_rfl

  have hL_eq : stageL N1 = T.image (image ιL) := by
    ext s
    simp only [stageL, Prism, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsne, σ, hσ, k, hsub⟩, hnoR⟩
      let τ := σ.filter fun u => gL u ∈ s
      have hs_eq : τ.image ιL = s := by
        ext y
        simp only [Finset.mem_image, τ, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
        · intro hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            exact ⟨u, ⟨(Finset.mem_filter.mp hu).1, hy⟩, rfl⟩
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
            exact absurd hy (hnoR u u.2)
      have hτne : τ.Nonempty := by
        obtain ⟨y, hy⟩ := hsne
        rw [← hs_eq] at hy
        obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hy
        exact ⟨u, hu⟩
      exact ⟨τ, (hT σ hσ).2.1 τ (Finset.filter_subset _ _) hτne, hs_eq⟩
    · rintro ⟨σ, hσ, rfl⟩
      have hσne : σ.Nonempty := (hT σ hσ).1
      refine ⟨⟨hσne.image _, σ, hσ, σ.max' hσne, ?_⟩, fun u _ hmem => ?_⟩
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨hu, Finset.le_max' σ u hu⟩, rfl⟩)
      · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
        exact hLR_disj v u hv
  have hR_eq : stageR 0 = (T.image (image e)).image (image ιR) := by
    ext s
    simp only [stageR, Prism, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsne, σ, hσ, k, hsub⟩, hnoL⟩
      let τ := σ.filter fun u => gR u ∈ s
      have hs_eq : (τ.image e).image ιR = s := by
        ext y
        simp only [Finset.mem_image, τ, Finset.mem_filter]
        constructor
        · rintro ⟨w, ⟨u, ⟨_, hu⟩, rfl⟩, rfl⟩; exact hu
        · intro hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
            exact absurd hy (hnoL u (Nat.zero_le _))
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            exact ⟨e u, ⟨u, ⟨(Finset.mem_filter.mp hu).1, hy⟩, rfl⟩, rfl⟩
      have hτne : τ.Nonempty := by
        obtain ⟨y, hy⟩ := hsne
        rw [← hs_eq] at hy
        obtain ⟨w, hw, _⟩ := Finset.mem_image.mp hy
        obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hw
        exact ⟨u, hu⟩
      exact ⟨τ.image e, ⟨τ, (hT σ hσ).2.1 τ (Finset.filter_subset _ _) hτne, rfl⟩, hs_eq⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      have hσne : σ.Nonempty := (hT σ hσ).1
      refine ⟨⟨(hσne.image e).image ιR, σ, hσ, σ.min' hσne, ?_⟩, fun u _ hmem => ?_⟩
      · intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨hu, Finset.min'_le σ u hu⟩, rfl⟩)
      · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hmem
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
        exact hLR_disj u v hw_eq.symm
  have hQ_L : Q N1 T F1 ↔ Q M (stageL N1) FM := by
    rw [hL_eq]
    exact hQ.1 ιL T F1 FM (fun σ hσ => (hT σ hσ).2.2) hFM_L
  have hQ_R : Q N2 (T.image (image e)) F2 ↔ Q M (stageR 0) FM := by
    rw [hR_eq]
    refine hQ.1 ιR (T.image (image e)) F2 FM ?_ hFM_R
    intro t ht
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
    exact hW_dc _ (hcontig σ hσ) _ Finset.subset_union_right (((hT σ hσ).1.image e).image F2)
  exact hQ_L.trans (hcolL.symm.trans (hcolR.trans hQ_R.symm))

private noncomputable def QType (Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop)
    {α : Type*} [Fintype α] (T : Finset (Finset α)) (F : α → V) : Prop :=
  Q (Fintype.card α) (T.image (image (Fintype.equivFin α))) (F ∘ (Fintype.equivFin α).symm)

private lemma QType_of_inj {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (T : Finset (Finset α)) (F1 : α → V) (F2 : β → V)
    (hT : IsSimpMap W T F1)
    (hF : ∀ a, F2 (e a) = F1 a) :
    QType Q T F1 ↔ QType Q (T.image (image e)) F2 := by
  let eA := Fintype.equivFin α
  let eB := Fintype.equivFin β
  let eFin : Fin (Fintype.card α) ↪ Fin (Fintype.card β) :=
    (eA.symm.toEmbedding.trans e).trans eB.toEmbedding
  let T1 := T.image (image eA)
  have hT1 : IsSimpMap W T1 (F1 ∘ eA.symm) := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(hT σ hσ).1.image _, fun t hts ht => ?_, ?_⟩
    · let τ := t.image eA.symm
      have hτsub : τ ⊆ σ := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp (hts hi)
        rw [← hbi, Equiv.symm_apply_apply]; exact hb
      refine Finset.mem_image.mpr ⟨τ, (hT σ hσ).2.1 τ hτsub (ht.image _), ?_⟩
      rw [Finset.image_image]; ext i; simp [Function.comp]
    · have himg : (σ.image eA).image (F1 ∘ eA.symm) = σ.image F1 := by
        rw [Finset.image_image]; ext v; simp [Function.comp]
      rw [himg]; exact (hT σ hσ).2.2
  have hcontig : ∀ s ∈ T1, s.image (F1 ∘ eA.symm) ∪ (s.image eFin).image (F2 ∘ eB.symm) ∈ W := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    have h1 : (σ.image eA).image (F1 ∘ eA.symm) = σ.image F1 := by
      rw [Finset.image_image]; ext v; simp [Function.comp]
    have h2 : ((σ.image eA).image eFin).image (F2 ∘ eB.symm) = σ.image F1 := by
      rw [Finset.image_image, Finset.image_image]
      ext v; simp [eFin, hF]
    rw [h1, h2, Finset.union_idempotent]
    exact (hT σ hσ).2.2
  have hEq : T1.image (image eFin) = (T.image (image e)).image (image eB) := by
    ext s
    simp only [T1, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      refine ⟨σ.image e, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [Finset.image_image, Finset.image_image]
      ext x; simp [eFin]
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      refine ⟨σ.image eA, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [Finset.image_image, Finset.image_image]
      ext x; simp [eFin]
  dsimp only [QType]
  rw [← hEq]
  exact prism_gen_fin hW_dc hQ eFin T1 (F1 ∘ eA.symm) (F2 ∘ eB.symm) hT1 hcontig

private lemma QType_iff_Q {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {N : ℕ} (T : Finset (Finset (Fin N))) (F : Fin N → V)
    (hT : IsSimpMap W T F) :
    QType Q T F ↔ Q N T F := by
  let e := Fintype.equivFin (Fin N)
  dsimp only [QType]
  have h1 : Q N T F ↔ Q (Fintype.card (Fin N)) (T.image (image e.toEmbedding)) (F ∘ e.symm) := by
    refine prism_gen_fin hW_dc hQ e.toEmbedding T F (F ∘ e.symm) hT ?_
    intro σ hσ
    have heq : (σ.image e.toEmbedding).image (F ∘ e.symm) = σ.image F := by
      rw [Finset.image_image]; ext v; simp [Function.comp]
    rw [heq, Finset.union_idempotent]
    exact (hT σ hσ).2.2
  exact h1.symm

private lemma QType_contiguity {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) (F1 F2 : α → V)
    (hT : IsSimpMap W T F1)
    (hcontig : ∀ σ ∈ T, σ.image F1 ∪ σ.image F2 ∈ W) :
    QType Q T F1 ↔ QType Q T F2 := by
  let eA := Fintype.equivFin α
  let T1 := T.image (image eA)
  have hT1 : IsSimpMap W T1 (F1 ∘ eA.symm) := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(hT σ hσ).1.image _, fun t hts ht => ?_, ?_⟩
    · let τ := t.image eA.symm
      have hτsub : τ ⊆ σ := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp (hts hi)
        rw [← hbi, Equiv.symm_apply_apply]; exact hb
      refine Finset.mem_image.mpr ⟨τ, (hT σ hσ).2.1 τ hτsub (ht.image _), ?_⟩
      rw [Finset.image_image]; ext i; simp [Function.comp]
    · have himg : (σ.image eA).image (F1 ∘ eA.symm) = σ.image F1 := by
        rw [Finset.image_image]; ext v; simp [Function.comp]
      rw [himg]; exact (hT σ hσ).2.2
  have hc1 : ∀ s ∈ T1, s.image (F1 ∘ eA.symm) ∪ (s.image (Embedding.refl _)).image (F2 ∘ eA.symm) ∈ W := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    have h1 : (σ.image eA).image (F1 ∘ eA.symm) = σ.image F1 := by
      rw [Finset.image_image]; ext v; simp [Function.comp]
    have h2 : ((σ.image eA).image (Embedding.refl _)).image (F2 ∘ eA.symm) = σ.image F2 := by
      rw [Finset.image_image, Finset.image_image]; ext v; simp [Function.comp]
    rw [h1, h2]; exact hcontig σ hσ
  have h := prism_gen_fin hW_dc hQ (Embedding.refl _) T1 (F1 ∘ eA.symm) (F2 ∘ eA.symm) hT1 hc1
  have hT1_id : T1.image (image (Embedding.refl _)) = T1 := by
    ext s
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      convert ha; ext x; simp
    · intro hs
      refine ⟨s, hs, ?_⟩; ext x; simp
  rw [hT1_id] at h
  exact h

private lemma QType_batch_collapse {W : Finset (Finset V)}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α : Type*} [Fintype α] [DecidableEq α] (C S : Finset (Finset α)) (F : α → V) (x : α)
    (hC : IsSimpMap W C F) (hSC : S ⊆ C)
    (hpair : ∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S)
    (hclosed : ∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) :
    QType Q C F ↔ QType Q (C \ (S ∪ S.image (insert x))) F := by
  let e := Fintype.equivFin α
  let C1 := C.image (image e)
  let S1 := S.image (image e)
  have himg_inj : Injective (image e : Finset α → Finset (Fin (Fintype.card α))) := by
    intro a b hab
    ext u
    have := Finset.ext_iff.mp hab (e u)
    simpa using this
  have hC1 : IsSimpMap W C1 (F ∘ e.symm) := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(hC σ hσ).1.image _, fun t hts ht => ?_, ?_⟩
    · let τ := t.image e.symm
      have hτsub : τ ⊆ σ := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp (hts hi)
        rw [← hbi, Equiv.symm_apply_apply]; exact hb
      refine Finset.mem_image.mpr ⟨τ, (hC σ hσ).2.1 τ hτsub (ht.image _), ?_⟩
      rw [Finset.image_image]; ext i; simp [Function.comp]
    · have himg : (σ.image e).image (F ∘ e.symm) = σ.image F := by
        rw [Finset.image_image]; ext v; simp [Function.comp]
      rw [himg]; exact (hC σ hσ).2.2
  have hS1C1 : S1 ⊆ C1 := Finset.image_subset_image hSC
  have hpair1 : ∀ t ∈ S1, e x ∉ t ∧ insert (e x) t ∈ C1 ∧ insert (e x) t ∉ S1 := by
    intro t ht
    obtain ⟨τ, hτS, rfl⟩ := Finset.mem_image.mp ht
    have hp := hpair τ hτS
    refine ⟨by simpa using hp.1, ?_, ?_⟩
    · rw [← Finset.image_insert]; exact Finset.mem_image_of_mem _ hp.2.1
    · rw [← Finset.image_insert]
      intro hmem
      obtain ⟨τ', hτ'S, heq⟩ := Finset.mem_image.mp hmem
      exact hp.2.2 (himg_inj heq ▸ hτ'S)
  have hclosed1 : ∀ t ∈ S1, ∀ r ∈ C1, t ⊂ r → r ∈ S1 ∨ r ∈ S1.image (insert (e x)) := by
    intro t ht r hr htr
    obtain ⟨τ, hτS, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ρ, hρC, rfl⟩ := Finset.mem_image.mp hr
    have hτρ : τ ⊂ ρ := by
      rw [Finset.ssubset_iff_subset_ne] at htr ⊢
      refine ⟨fun a ha => ?_, fun h => htr.2 (congrArg _ h)⟩
      have := htr.1 (Finset.mem_image_of_mem e ha)
      simpa using this
    rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
    · exact Or.inl (Finset.mem_image_of_mem _ hρS)
    · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
      refine Or.inr (Finset.mem_image.mpr ⟨τ'.image e, Finset.mem_image_of_mem _ hτ'S, ?_⟩)
      rw [Finset.image_insert]
  have hbatch := batch_collapse_fin hQ (F ∘ e.symm) S1.card C1 S1 (e x) rfl hC1 hS1C1 hpair1 hclosed1
  have hset : C1 \ (S1 ∪ S1.image (insert (e x))) = (C \ (S ∪ S.image (insert x))).image (image e) := by
    ext s
    simp only [C1, S1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨σ, hσC, rfl⟩, hnot⟩
      refine ⟨σ, ⟨hσC, ?_⟩, rfl⟩
      rintro (hσS | ⟨τ, hτS, rfl⟩)
      · exact hnot (Or.inl ⟨σ, hσS, rfl⟩)
      · exact hnot (Or.inr ⟨τ.image e, ⟨τ, hτS, rfl⟩, (Finset.image_insert _ _ _).symm⟩)
    · rintro ⟨σ, ⟨hσC, hnot⟩, rfl⟩
      refine ⟨⟨σ, hσC, rfl⟩, ?_⟩
      rintro (⟨τ, hτS, heq⟩ | ⟨_, ⟨τ, hτS, rfl⟩, heq⟩)
      · exact hnot (Or.inl (himg_inj heq ▸ hτS))
      · rw [← Finset.image_insert] at heq
        exact hnot (Or.inr ⟨τ, hτS, himg_inj heq⟩)
  rw [hset] at hbatch
  exact hbatch

private lemma stellar_subdiv_Q {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) (F : α → V)
    (σ : Finset α) (u0 : α) (hT : IsSimpMap W T F) (hσ : σ ∈ T) (hu0 : u0 ∈ σ) :
    let clStar := T.filter fun ρ => ∃ ρ' ∈ T, σ ⊆ ρ' ∧ ρ ⊆ ρ'
    let T' : Finset (Finset (α ⊕ Unit)) :=
      (T.filter fun ρ => ¬ σ ⊆ ρ).image (image inl) ∪
      {{inr ()}} ∪
      (clStar.filter fun ρ => ¬ σ ⊆ ρ).image (fun ρ => insert (inr ()) (ρ.image inl))
    let F' : α ⊕ Unit → V := Sum.elim F (fun _ => F u0)
    QType Q T F ↔ QType Q T' F' := by
  intro clStar T' F'
  let M : Finset (Finset (α ⊕ Unit)) :=
    T.image (image inl) ∪ {{inr ()}} ∪ clStar.image (fun ρ => insert (inr ()) (ρ.image inl))
  have hM_simp : IsSimpMap W M F' := by
    intro s hs
    simp only [M, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, clStar, Finset.mem_filter] at hs
    rcases hs with (⟨ρ, hρ, rfl⟩ | rfl) | ⟨ρ, ⟨hρ, ρ', hρ', hσρ', hρρ'⟩, rfl⟩
    · refine ⟨(hT ρ hρ).1.image _, fun t hts ht => ?_, ?_⟩
      · let τ := ρ.filter fun a => inl a ∈ t
        have ht_eq : τ.image inl = t := by
          ext x; simp only [Finset.mem_image, τ, Finset.mem_filter]
          constructor
          · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
          · intro hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hts hx); exact ⟨a, ⟨ha, hx⟩, rfl⟩
        have hτne : τ.Nonempty := by
          obtain ⟨x, hx⟩ := ht; rw [← ht_eq] at hx
          obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx; exact ⟨a, ha⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨τ, (hT ρ hρ).2.1 τ (Finset.filter_subset _ _) hτne, ht_eq⟩))
      · rw [Finset.image_image]; simpa [F'] using (hT ρ hρ).2.2
    · refine ⟨Finset.singleton_nonempty _, fun t hts ht => ?_, ?_⟩
      · have : t = {inr ()} := (Finset.subset_singleton_iff.mp hts).resolve_left (Finset.nonempty_iff_ne_empty.mp ht)
        rw [this]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · rw [Finset.image_singleton]
        exact hW_dc _ (hT σ hσ).2.2 {F u0} (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem F hu0))
          (Finset.singleton_nonempty _)
    · refine ⟨Finset.insert_nonempty _ _, fun t hts ht => ?_, ?_⟩
      · by_cases hw : inr () ∈ t
        · let τ := ρ.filter fun a => inl a ∈ t
          have ht_eq : insert (inr ()) (τ.image inl) = t := by
            ext x; simp only [Finset.mem_insert, Finset.mem_image, τ, Finset.mem_filter]
            constructor
            · rintro (rfl | ⟨a, ⟨_, ha⟩, rfl⟩); exact hw; exact ha
            · intro hx
              rcases Finset.mem_insert.mp (hts hx) with rfl | hx2
              · exact Or.inl rfl
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx2; exact Or.inr ⟨a, ⟨ha, hx⟩, rfl⟩
          by_cases hτne : τ.Nonempty
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨τ, ?_, ht_eq⟩)
            exact Finset.mem_filter.mpr ⟨(hT ρ hρ).2.1 τ (Finset.filter_subset _ _) hτne,
              ρ', hρ', hσρ', (Finset.filter_subset _ _).trans hρρ'⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hτne
            rw [hτne, Finset.image_empty] at ht_eq
            rw [← ht_eq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · let τ := ρ.filter fun a => inl a ∈ t
          have ht_eq : τ.image inl = t := by
            ext x; simp only [Finset.mem_image, τ, Finset.mem_filter]
            constructor
            · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
            · intro hx
              rcases Finset.mem_insert.mp (hts hx) with rfl | hx2
              · exact absurd hx hw
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx2; exact ⟨a, ⟨ha, hx⟩, rfl⟩
          have hτne : τ.Nonempty := by
            obtain ⟨x, hx⟩ := ht; rw [← ht_eq] at hx
            obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx; exact ⟨a, ha⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨τ, (hT ρ hρ).2.1 τ (Finset.filter_subset _ _) hτne, ht_eq⟩))
      · refine hW_dc _ (hT ρ' hρ').2.2 _ ?_ ((Finset.insert_nonempty _ _).image F')
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_image_of_mem F (hσρ' hu0)
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx2
          exact Finset.mem_image_of_mem F (hρρ' ha)

  let S1 := M.filter fun s => inr () ∈ s ∧ inl u0 ∉ s
  have hcol1 : QType Q M F' ↔ QType Q (M \ (S1 ∪ S1.image (insert (inl u0)))) F' := by
    refine QType_batch_collapse hQ M S1 F' (inl u0) hM_simp (Finset.filter_subset _ _) ?_ ?_
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
      simp only [M, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, clStar, Finset.mem_filter] at hs' ⊢
      rcases hs'.1 with (⟨ρ, _, rfl⟩ | rfl) | ⟨ρ, ⟨hρ, ρ', hρ', hσρ', hρρ'⟩, rfl⟩
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hs'.2.1; simp at h
      · right
        refine ⟨{u0}, ⟨(hT σ hσ).2.1 {u0} (Finset.singleton_subset_iff.mpr hu0) (Finset.singleton_nonempty _),
          σ, hσ, le_rfl, Finset.singleton_subset_iff.mpr hu0⟩, ?_⟩
        ext x; simp [or_comm]
      · right
        refine ⟨insert u0 ρ, ⟨(hT ρ' hρ').2.1 (insert u0 ρ) (Finset.insert_subset (hσρ' hu0) hρρ')
          (Finset.insert_nonempty _ _), ρ', hρ', hσρ', Finset.insert_subset (hσρ' hu0) hρρ'⟩, ?_⟩
        rw [Finset.image_insert, Finset.insert_comm]
    · intro s hs ρ hρ hlt
      have hs' := Finset.mem_filter.mp hs
      have hwρ : inr () ∈ ρ := hlt.1 hs'.2.1
      by_cases huρ : inl u0 ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase (inl u0), ?_, Finset.insert_erase huρ⟩
        have hw_er : inr () ∈ ρ.erase (inl u0) := Finset.mem_erase.mpr ⟨by simp, hwρ⟩
        exact Finset.mem_filter.mpr ⟨(hM_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr (), hw_er⟩,
          hw_er, Finset.notMem_erase _ _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hwρ, huρ⟩)
  have hset1 : M \ (S1 ∪ S1.image (insert (inl u0))) = T.image (image inl) := by
    ext s
    simp only [S1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
    constructor
    · rintro ⟨hsM, hnot1, hnot2⟩
      have hnw : inr () ∉ s := by
        intro hw
        by_cases hu : inl u0 ∈ s
        · apply hnot2
          have hw_er : inr () ∈ s.erase (inl u0) := Finset.mem_erase.mpr ⟨by simp, hw⟩
          exact ⟨s.erase (inl u0), ⟨(hM_simp s hsM).2.1 _ (Finset.erase_subset _ _) ⟨inr (), hw_er⟩,
            hw_er, Finset.notMem_erase _ _⟩, Finset.insert_erase hu⟩
        · exact hnot1 ⟨hsM, hw, hu⟩
      simp only [M, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hsM
      rcases hsM with (hTimg | rfl) | ⟨ρ, _, rfl⟩
      · exact hTimg
      · exact absurd (Finset.mem_singleton_self _) hnw
      · exact absurd (Finset.mem_insert_self _ _) hnw
    · rintro ⟨ρ, hρ, rfl⟩
      have hnw : inr () ∉ ρ.image inl := by simp
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ)),
        fun h => hnw h.2.1, ?_⟩
      rintro ⟨t, ⟨_, hwt, _⟩, heq⟩
      exact hnw (heq ▸ Finset.mem_insert_of_mem hwt)
  rw [hset1] at hcol1

  let S2 := M.filter fun s => σ.image inl ⊆ s ∧ inr () ∉ s
  have hcol2 : QType Q M F' ↔ QType Q (M \ (S2 ∪ S2.image (insert (inr ())))) F' := by
    refine QType_batch_collapse hQ M S2 F' (inr ()) hM_simp (Finset.filter_subset _ _) ?_ ?_
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
      have hsT : s ∈ T.image (image inl) := by
        simp only [M, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hs'
        rcases hs'.1 with (h1 | rfl) | ⟨_, _, rfl⟩
        · exact Finset.mem_image.mpr h1
        · exact absurd (Finset.mem_singleton_self _) hs'.2.2
        · exact absurd (Finset.mem_insert_self _ _) hs'.2.2
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hsT
      have hσρ : σ ⊆ ρ := fun a ha => by
        have := hs'.2.1 (Finset.mem_image_of_mem inl ha)
        simpa using this
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨ρ, Finset.mem_filter.mpr ⟨hρ, ρ, hρ, hσρ, le_rfl⟩, rfl⟩)
    · intro s hs ρ hρ hlt
      have hs' := Finset.mem_filter.mp hs
      have hsubρ : σ.image inl ⊆ ρ := hs'.2.1.trans hlt.1
      by_cases hwρ : inr () ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase (inr ()), ?_, Finset.insert_erase hwρ⟩
        have hsub_er : σ.image inl ⊆ ρ.erase (inr ()) := fun x hx =>
          Finset.mem_erase.mpr ⟨by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; simp, hsubρ hx⟩
        have her_ne : (ρ.erase (inr ())).Nonempty := ((hT σ hσ).1.image inl).mono hsub_er
        exact Finset.mem_filter.mpr ⟨(hM_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) her_ne,
          hsub_er, Finset.notMem_erase _ _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hsubρ, hwρ⟩)
  have hset2 : M \ (S2 ∪ S2.image (insert (inr ()))) = T' := by
    ext s
    simp only [S2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
    constructor
    · rintro ⟨hsM, hnot1, hnot2⟩
      have hnsub : ¬ σ.image inl ⊆ s := by
        intro hsub
        by_cases hw : inr () ∈ s
        · apply hnot2
          have hsub_er : σ.image inl ⊆ s.erase (inr ()) := fun x hx =>
            Finset.mem_erase.mpr ⟨by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; simp, hsub hx⟩
          have her_ne : (s.erase (inr ())).Nonempty := ((hT σ hσ).1.image inl).mono hsub_er
          exact ⟨s.erase (inr ()), ⟨(hM_simp s hsM).2.1 _ (Finset.erase_subset _ _) her_ne,
            hsub_er, Finset.notMem_erase _ _⟩, Finset.insert_erase hw⟩
        · exact hnot1 ⟨hsM, hsub, hw⟩
      simp only [M, T', Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_filter] at hsM ⊢
      rcases hsM with (⟨ρ, hρ, rfl⟩ | rfl) | ⟨ρ, hρc, rfl⟩
      · left; left
        refine ⟨ρ, ⟨hρ, fun hσρ => hnsub (Finset.image_subset_image hσρ)⟩, rfl⟩
      · left; right; rfl
      · right
        refine ⟨ρ, ⟨hρc, fun hσρ => hnsub ((Finset.image_subset_image hσρ).trans (Finset.subset_insert _ _))⟩, rfl⟩
    · intro hsT'
      have hsM : s ∈ M := by
        simp only [M, T', Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_filter] at hsT' ⊢
        rcases hsT' with (⟨ρ, hρ, rfl⟩ | rfl) | ⟨ρ, hρ, rfl⟩
        · exact Or.inl (Or.inl ⟨ρ, hρ.1, rfl⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨ρ, hρ.1, rfl⟩
      have hnsub : ¬ σ.image inl ⊆ s := by
        simp only [T', Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_filter] at hsT'
        rcases hsT' with (⟨ρ, hρ, rfl⟩ | rfl) | ⟨ρ, hρ, rfl⟩
        · intro hsub; apply hρ.2; intro a ha; simpa using hsub (Finset.mem_image_of_mem inl ha)
        · intro hsub
          have := hsub (Finset.mem_image_of_mem inl hu0)
          simp at this
        · intro hsub; apply hρ.2; intro a ha
          have := hsub (Finset.mem_image_of_mem inl ha)
          rcases Finset.mem_insert.mp this with h | h
          · simp at h
          · simpa using h
      refine ⟨hsM, fun h => hnsub h.2.1, ?_⟩
      rintro ⟨t, ⟨_, hsubt, _⟩, rfl⟩
      exact hnsub (hsubt.trans (Finset.subset_insert _ _))
  rw [hset2] at hcol2
  have hQ_inl : QType Q T F ↔ QType Q (T.image (image inl)) F' :=
    QType_of_inj hW_dc hQ ⟨inl, Sum.inl_injective⟩ T F F' hT (fun _ => rfl)
  exact hQ_inl.trans (hcol1.symm.trans hcol2)

private noncomputable def orderComplex {α : Type*} [Fintype α] [PartialOrder α] : Finset (Finset α) :=
  @Finset.filter _ (fun s => s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a)
    (fun _ => Classical.propDecidable _) univ

private lemma mem_orderComplex {α : Type*} [Fintype α] [PartialOrder α] {s : Finset α} :
    s ∈ orderComplex (α := α) ↔ s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a := by
  dsimp only [orderComplex]
  exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).trans (and_iff_right (Finset.mem_univ _))

private lemma barycentric_subdiv_Q {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) (F : α → V)
    (hT : IsSimpMap W T F)
    (pick : ∀ σ : {s : Finset α // s ∈ T}, α)
    (hpick : ∀ σ : {s : Finset α // s ∈ T}, pick σ ∈ σ.1) :
    QType Q T F ↔ QType Q (orderComplex (α := {s : Finset α // s ∈ T})) (fun σ => F (pick σ)) := by
  classical
  let Vert := α ⊕ {s : Finset α // s ∈ T}
  let Fmix : Vert → V := Sum.elim F (fun σ => F (pick σ))
  let tauOf (s : Finset Vert) : Finset α := univ.filter fun a => inl a ∈ s
  let chOf (s : Finset Vert) : Finset {s : Finset α // s ∈ T} := univ.filter fun x => inr x ∈ s
  have mem_tauOf : ∀ s a, a ∈ tauOf s ↔ inl a ∈ s := fun s a => by simp [tauOf]
  have mem_chOf : ∀ s x, x ∈ chOf s ↔ inr x ∈ s := fun s x => by simp [chOf]
  let IsChain (D : Finset (Finset α)) (ch : Finset {s : Finset α // s ∈ T}) : Prop :=
    (∀ x ∈ ch, x.1 ∈ D) ∧ ∀ x ∈ ch, ∀ y ∈ ch, x.1 ⊆ y.1 ∨ y.1 ⊆ x.1
  let Mixed (D : Finset (Finset α)) : Finset (Finset Vert) :=
    univ.filter fun s => s.Nonempty ∧
      IsChain D (chOf s) ∧
      ((tauOf s).Nonempty → tauOf s ∉ D) ∧
      (chOf s = ∅ → tauOf s ∈ T) ∧
      (∀ x ∈ chOf s, tauOf s ⊂ x.1)
  have mem_Mixed : ∀ D s, s ∈ Mixed D ↔ s.Nonempty ∧
      IsChain D (chOf s) ∧
      ((tauOf s).Nonempty → tauOf s ∉ D) ∧
      (chOf s = ∅ → tauOf s ∈ T) ∧
      (∀ x ∈ chOf s, tauOf s ⊂ x.1) := fun D s => by
    dsimp only [Mixed]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hMixed_simp : ∀ D : Finset (Finset α),
      (∀ σ ∈ D, σ ∈ T ∧ 2 ≤ σ.card ∧ ∀ ρ ∈ T, σ ⊆ ρ → ρ ∈ D) →
      IsSimpMap W (Mixed D) Fmix := by
    intro D hD s hs
    obtain ⟨hsne, hch, hτnotD, hch0, hssub⟩ := (mem_Mixed D s).mp hs
    refine ⟨hsne, fun t hts ht => ?_, ?_⟩
    · rw [mem_Mixed]
      have hτsub : tauOf t ⊆ tauOf s := fun a ha => (mem_tauOf s a).mpr (hts ((mem_tauOf t a).mp ha))
      have hchsub : chOf t ⊆ chOf s := fun x hx => (mem_chOf s x).mpr (hts ((mem_chOf t x).mp hx))
      refine ⟨ht, ⟨fun x hx => hch.1 x (hchsub hx), fun x hx y hy => hch.2 x (hchsub hx) y (hchsub hy)⟩,
        ?_, ?_, fun x hx => lt_of_le_of_lt hτsub (hssub x (hchsub hx))⟩
      · intro hτ'ne hτ'D
        by_cases hch_emp : chOf s = ∅
        · exact hτnotD (hτ'ne.mono hτsub) ((hD _ hτ'D).2.2 (tauOf s) (hch0 hch_emp) hτsub)
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hch_emp
          exact hτnotD (hτ'ne.mono hτsub)
            ((hD _ hτ'D).2.2 (tauOf s) ((hT x.1 x.2).2.1 _ (hssub x hx).1 (hτ'ne.mono hτsub)) hτsub)
      · intro hch'0
        have hτ'ne : (tauOf t).Nonempty := by
          obtain ⟨v, hv⟩ := ht
          cases v with
          | inl a => exact ⟨a, (mem_tauOf t a).mpr hv⟩
          | inr x =>
            have : x ∈ chOf t := (mem_chOf t x).mpr hv
            rw [hch'0] at this; simp at this
        by_cases hch_emp : chOf s = ∅
        · exact (hT _ (hch0 hch_emp)).2.1 _ hτsub hτ'ne
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hch_emp
          exact (hT x.1 x.2).2.1 _ (hτsub.trans (hssub x hx).1) hτ'ne
    · by_cases hch_emp : chOf s = ∅
      · refine hW_dc _ (hT _ (hch0 hch_emp)).2.2 (s.image Fmix) ?_ (hsne.image _)
        intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        cases z with
        | inl a => exact Finset.mem_image_of_mem F ((mem_tauOf s a).mpr hz)
        | inr x =>
          have : x ∈ chOf s := (mem_chOf s x).mpr hz
          rw [hch_emp] at this; simp at this
      · have hch_ne : (chOf s).Nonempty := Finset.nonempty_iff_ne_empty.mpr hch_emp
        obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image (chOf s) (fun x => x.1.card) hch_ne
        refine hW_dc _ (hT xmax.1 xmax.2).2.2 (s.image Fmix) ?_ (hsne.image _)
        intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        cases z with
        | inl a => exact Finset.mem_image_of_mem F ((hssub xmax hxmax).1 ((mem_tauOf s a).mpr hz))
        | inr x =>
          have hx : x ∈ chOf s := (mem_chOf s x).mpr hz
          have hxsub : x.1 ⊆ xmax.1 := by
            rcases hch.2 x hx xmax hxmax with h1 | h2
            · exact h1
            · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
          exact Finset.mem_image_of_mem F (hxsub (hpick x))
  have hstep : ∀ k : ℕ, ∀ D : Finset (Finset α),
      (∀ σ ∈ D, σ ∈ T ∧ 2 ≤ σ.card ∧ ∀ ρ ∈ T, σ ⊆ ρ → ρ ∈ D) →
      (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D).card = k →
      (QType Q (Mixed D) Fmix ↔ QType Q (Mixed (T.filter fun σ => 2 ≤ σ.card)) Fmix) := by
    intro k
    induction k with
    | zero =>
      intro D hD hk
      have heq : D = T.filter fun σ => 2 ≤ σ.card := by
        ext σ; simp only [Finset.mem_filter]
        constructor
        · intro h; exact ⟨(hD σ h).1, (hD σ h).2.1⟩
        · rintro ⟨hσT, h2⟩
          by_contra hnot
          have hpos : 0 < (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D).card :=
            Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσT, h2, hnot⟩⟩
          omega
      rw [heq]
    | succ k ih =>
      intro D hD hk
      let Rem := T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D
      have hRem_ne : Rem.Nonempty := Finset.card_pos.mp (by dsimp only [Rem]; omega)
      obtain ⟨σ0, hσ0Rem, hσ0max⟩ := Finset.exists_max_image Rem Finset.card hRem_ne
      have hσ0' := Finset.mem_filter.mp hσ0Rem
      have hσ0T : σ0 ∈ T := hσ0'.1
      have hσ0_2 : 2 ≤ σ0.card := hσ0'.2.1
      have hσ0_nD : σ0 ∉ D := hσ0'.2.2
      let x0 : {s : Finset α // s ∈ T} := ⟨σ0, hσ0T⟩
      let D' := insert σ0 D
      have hD' : ∀ σ ∈ D', σ ∈ T ∧ 2 ≤ σ.card ∧ ∀ ρ ∈ T, σ ⊆ ρ → ρ ∈ D' := by
        intro σ hσ
        rcases Finset.mem_insert.mp hσ with rfl | hσD
        · refine ⟨hσ0T, hσ0_2, fun ρ hρT hsub => ?_⟩
          rcases eq_or_ssubset_of_subset hsub with rfl | hss
          · exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_contra hnot
            have hle := hσ0max ρ (Finset.mem_filter.mpr ⟨hρT, le_trans hσ0_2 (Finset.card_le_card hsub), hnot⟩)
            have hlt := Finset.card_lt_card hss
            omega
        · exact ⟨(hD σ hσD).1, (hD σ hσD).2.1, fun ρ hρT hsub => Finset.mem_insert_of_mem ((hD σ hσD).2.2 ρ hρT hsub)⟩
      have hσ0_in_MD : σ0.image inl ∈ Mixed D := by
        rw [mem_Mixed]
        have hτeq : tauOf (σ0.image inl) = σ0 := by ext a; simp [mem_tauOf]
        have hcheq : chOf (σ0.image inl) = ∅ := by ext x; simp [mem_chOf]
        rw [hτeq, hcheq]
        exact ⟨(hT σ0 hσ0T).1.image _, ⟨by simp, by simp⟩, fun _ => hσ0_nD, fun _ => hσ0T, by simp⟩
      have hst := stellar_subdiv_Q hW_dc hQ (Mixed D) Fmix (σ0.image inl) (inl (pick x0))
        (hMixed_simp D hD) hσ0_in_MD (Finset.mem_image_of_mem inl (hpick x0))
      have hx0_unused : ∀ s ∈ Mixed D, inr x0 ∉ s := fun s hs hmem =>
        hσ0_nD (((mem_Mixed D s).mp hs).2.1.1 x0 ((mem_chOf s x0).mpr hmem))
      let φ : Vert ↪ Vert ⊕ Unit :=
        ⟨fun z => if z = inr x0 then inr () else inl z, by
          intro a b hab
          by_cases ha : a = inr x0 <;> by_cases hb : b = inr x0
          · rw [ha, hb]
          · simp [ha, hb] at hab
          · simp [ha, hb] at hab
          · simp [ha, hb] at hab; exact hab⟩
      have hφ_apply : ∀ z : Vert, φ z = if z = inr x0 then inr () else inl z := fun _ => rfl
      have hφ_F : ∀ z : Vert, (Sum.elim Fmix (fun _ => Fmix (inl (pick x0)))) (φ z) = Fmix z := by
        intro z; rw [hφ_apply]; by_cases hz : z = inr x0
        · subst hz; simp [Fmix]
        · simp [hz]
      have hφ_eq : (Mixed D').image (image φ) =
          (((Mixed D).filter fun ρ => ¬ σ0.image inl ⊆ ρ).image (image inl) ∪
          {{inr ()}} ∪
          (((Mixed D).filter fun ρ => ∃ ρ' ∈ Mixed D, σ0.image inl ⊆ ρ' ∧ ρ ⊆ ρ').filter
            fun ρ => ¬ σ0.image inl ⊆ ρ).image (fun ρ => insert (inr ()) (ρ.image inl))) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_filter]
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨htne, hch, hτnotD', hch0, hssub⟩ := (mem_Mixed D' t).mp ht
          by_cases hx0t : inr x0 ∈ t
          · let t' := t.erase (inr x0)
            have ht'_φ : t.image φ = insert (inr ()) (t'.image inl) := by
              ext y; simp only [Finset.mem_image, Finset.mem_insert, t', Finset.mem_erase]
              constructor
              · rintro ⟨z, hz, rfl⟩
                rw [hφ_apply]
                by_cases hzx : z = inr x0
                · simp [hzx]
                · right; exact ⟨z, ⟨hzx, hz⟩, by simp [hzx]⟩
              · rintro (rfl | ⟨z, ⟨hzx, hz⟩, rfl⟩)
                · exact ⟨inr x0, hx0t, by rw [hφ_apply]; simp⟩
                · exact ⟨z, hz, by rw [hφ_apply]; simp [hzx]⟩
            by_cases ht'ne : t'.Nonempty
            · right
              have hτt' : tauOf t' = tauOf t := by ext a; simp [mem_tauOf, t']
              have hcht' : chOf t' = (chOf t).erase x0 := by ext x; simp [mem_chOf, t']
              refine ⟨t', ⟨⟨?_, ?_⟩, ?_⟩, ht'_φ.symm⟩
              · rw [mem_Mixed, hτt', hcht']
                refine ⟨ht'ne, ⟨fun x hx => ?_, fun x hx y hy =>
                  hch.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩,
                  fun hne hDmem => hτnotD' hne (Finset.mem_insert_of_mem hDmem), ?_,
                  fun x hx => hssub x (Finset.mem_of_mem_erase hx)⟩
                · have hx' := Finset.mem_erase.mp hx
                  rcases Finset.mem_insert.mp (hch.1 x hx'.2) with h | h
                  · exact absurd (Subtype.ext h) hx'.1
                  · exact h
                · intro hch_emp
                  have hτne : (tauOf t).Nonempty := by
                    obtain ⟨z, hz⟩ := ht'ne
                    cases z with
                    | inl a => exact ⟨a, (mem_tauOf t a).mpr (Finset.mem_of_mem_erase hz)⟩
                    | inr x =>
                      have : x ∈ (chOf t).erase x0 := hcht' ▸ (mem_chOf t' x).mpr hz
                      rw [hch_emp] at this; simp at this
                  exact (hT σ0 hσ0T).2.1 _ (hssub x0 ((mem_chOf t x0).mpr hx0t)).1 hτne
              · let ρ' := t' ∪ σ0.image inl
                refine ⟨ρ', ?_, Finset.subset_union_right, Finset.subset_union_left⟩
                have hτ_ρ' : tauOf ρ' = σ0 := by
                  ext a; simp only [mem_tauOf, ρ', Finset.mem_union, Finset.mem_image, t', Finset.mem_erase]
                  constructor
                  · rintro (⟨_, ha⟩ | ⟨b, hb, hab⟩)
                    · exact (hssub x0 ((mem_chOf t x0).mpr hx0t)).1 ((mem_tauOf t a).mpr ha)
                    · exact (Sum.inl.inj hab) ▸ hb
                  · intro ha; exact Or.inr ⟨a, ha, rfl⟩
                have hch_ρ' : chOf ρ' = (chOf t).erase x0 := by ext x; simp [mem_chOf, ρ', t']
                rw [mem_Mixed, hτ_ρ', hch_ρ']
                refine ⟨((hT σ0 hσ0T).1.image inl).mono Finset.subset_union_right,
                  ⟨fun x hx => ?_, fun x hx y hy =>
                    hch.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩,
                  fun _ => hσ0_nD, fun _ => hσ0T, fun x hx => ?_⟩
                · have hx' := Finset.mem_erase.mp hx
                  rcases Finset.mem_insert.mp (hch.1 x hx'.2) with h | h
                  · exact absurd (Subtype.ext h) hx'.1
                  · exact h
                · have hx' := Finset.mem_erase.mp hx
                  have hxD : x.1 ∈ D := by
                    rcases Finset.mem_insert.mp (hch.1 x hx'.2) with h | h
                    · exact absurd (Subtype.ext h) hx'.1
                    · exact h
                  rcases hch.2 x hx'.2 x0 ((mem_chOf t x0).mpr hx0t) with hle | hge
                  · exact absurd ((hD x.1 hxD).2.2 σ0 hσ0T hle) hσ0_nD
                  · exact Finset.ssubset_iff_subset_ne.mpr ⟨hge, fun h => hx'.1 (Subtype.ext h.symm)⟩
              · intro hsub_σ0
                have hss := hssub x0 ((mem_chOf t x0).mpr hx0t)
                have hge : σ0 ⊆ tauOf t := fun a ha =>
                  (mem_tauOf t a).mpr (Finset.mem_of_mem_erase (hsub_σ0 (Finset.mem_image_of_mem inl ha)))
                exact hss.not_subset hge
            · rw [Finset.not_nonempty_iff_eq_empty] at ht'ne
              rw [ht'ne, Finset.image_empty] at ht'_φ
              left; right; exact ht'_φ
          · left; left
            have himg_eq : t.image φ = t.image inl := by
              ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨z, hz, rfl⟩
                have hne : z ≠ inr x0 := fun h => hx0t (h ▸ hz)
                exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
              · rintro ⟨z, hz, rfl⟩
                have hne : z ≠ inr x0 := fun h => hx0t (h ▸ hz)
                exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
            refine ⟨t, ⟨?_, ?_⟩, himg_eq.symm⟩
            · rw [mem_Mixed]
              refine ⟨htne, ⟨fun x hx => ?_, hch.2⟩,
                fun hne hDmem => hτnotD' hne (Finset.mem_insert_of_mem hDmem), hch0, hssub⟩
              rcases Finset.mem_insert.mp (hch.1 x hx) with h | h
              · have hxeq : x = x0 := Subtype.ext h
                exact absurd (hxeq ▸ (mem_chOf t x).mp hx) hx0t
              · exact h
            · intro hsub_σ0
              have hσ0τ : σ0 ⊆ tauOf t := fun a ha =>
                (mem_tauOf t a).mpr (hsub_σ0 (Finset.mem_image_of_mem inl ha))
              have hτne : (tauOf t).Nonempty := (hT σ0 hσ0T).1.mono hσ0τ
              by_cases hch_emp : chOf t = ∅
              · exact hτnotD' hτne ((hD' σ0 (Finset.mem_insert_self _ _)).2.2 _ (hch0 hch_emp) hσ0τ)
              · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hch_emp
                exact hτnotD' hτne ((hD' σ0 (Finset.mem_insert_self _ _)).2.2 _
                  ((hT x.1 x.2).2.1 _ (hssub x hx).1 hτne) hσ0τ)
        · rintro ((⟨t, ⟨htMD, hnsub⟩, rfl⟩ | rfl) | ⟨t, ⟨⟨htMD, ρ', hρ'MD, hσ0ρ', htρ'⟩, hnsub⟩, rfl⟩)
          · have hno : inr x0 ∉ t := hx0_unused t htMD
            obtain ⟨htne, hch, hτnotD, hch0, hssub⟩ := (mem_Mixed D t).mp htMD
            refine ⟨t, ?_, ?_⟩
            · rw [mem_Mixed]
              refine ⟨htne, ⟨fun x hx => Finset.mem_insert_of_mem (hch.1 x hx), hch.2⟩,
                ?_, hch0, hssub⟩
              intro hτne hτD'
              rcases Finset.mem_insert.mp hτD' with hτeq | hτD
              · apply hnsub; intro y hy
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
                exact (mem_tauOf t a).mp (hτeq ▸ ha)
              · exact hτnotD hτne hτD
            · ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨z, hz, rfl⟩
                have hne : z ≠ inr x0 := fun h => hno (h ▸ hz)
                exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
              · rintro ⟨z, hz, rfl⟩
                have hne : z ≠ inr x0 := fun h => hno (h ▸ hz)
                exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
          · refine ⟨{inr x0}, ?_, ?_⟩
            · rw [mem_Mixed]
              have hτ0 : tauOf {inr x0} = ∅ := by ext a; simp [mem_tauOf]
              have hch0' : chOf {inr x0} = {x0} := by ext x; simp [mem_chOf]
              rw [hτ0, hch0']
              refine ⟨Finset.singleton_nonempty _, ⟨by simp [D', x0], by simp⟩, by simp, by simp, ?_⟩
              intro x hx; rw [Finset.mem_singleton.mp hx]
              exact Finset.empty_ssubset.mpr (hT σ0 hσ0T).1
            · rw [Finset.image_singleton, hφ_apply]; simp
          · have hno : inr x0 ∉ t := hx0_unused t htMD
            obtain ⟨htne, hch, hτnotD, _, hssub⟩ := (mem_Mixed D t).mp htMD
            obtain ⟨_, _, hτ'notD, hch0', hssub'⟩ := (mem_Mixed D ρ').mp hρ'MD
            have hσ0_sub_τ' : σ0 ⊆ tauOf ρ' := fun a ha =>
              (mem_tauOf ρ' a).mpr (hσ0ρ' (Finset.mem_image_of_mem inl ha))
            have hτ'_eq : tauOf ρ' = σ0 := by
              by_contra hne
              have hss : σ0 ⊂ tauOf ρ' := Finset.ssubset_iff_subset_ne.mpr ⟨hσ0_sub_τ', Ne.symm hne⟩
              have hτ'ne : (tauOf ρ').Nonempty := (hT σ0 hσ0T).1.mono hσ0_sub_τ'
              have hτ'T : tauOf ρ' ∈ T := by
                by_cases he : chOf ρ' = ∅
                · exact hch0' he
                · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
                  exact (hT x.1 x.2).2.1 _ (hssub' x hx).1 hτ'ne
              have hτ'D : tauOf ρ' ∈ D := by
                by_contra hnot
                have hle := hσ0max _ (Finset.mem_filter.mpr ⟨hτ'T, le_trans hσ0_2 (Finset.card_le_card hσ0_sub_τ'), hnot⟩)
                have hlt := Finset.card_lt_card hss
                omega
              exact hτ'notD hτ'ne hτ'D
            have hτ_sub_σ0 : tauOf t ⊆ σ0 := by
              rw [← hτ'_eq]
              exact fun a ha => (mem_tauOf ρ' a).mpr (htρ' ((mem_tauOf t a).mp ha))
            have hτ_ssub_σ0 : tauOf t ⊂ σ0 := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hτ_sub_σ0, fun heq => hnsub ?_⟩
              intro y hy
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
              exact (mem_tauOf t a).mp (heq.symm ▸ ha)
            refine ⟨insert (inr x0) t, ?_, ?_⟩
            · rw [mem_Mixed]
              have hτ_eq : tauOf (insert (inr x0) t) = tauOf t := by ext a; simp [mem_tauOf]
              have hch_eq : chOf (insert (inr x0) t) = insert x0 (chOf t) := by ext x; simp [mem_chOf]
              rw [hτ_eq, hch_eq]
              refine ⟨Finset.insert_nonempty _ _, ⟨fun x hx => ?_, fun x hx y hy => ?_⟩,
                ?_, fun h => absurd h (Finset.insert_ne_empty _ _), fun x hx => ?_⟩
              · rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hch.1 x hx')
              · rcases Finset.mem_insert.mp hx with rfl | hx'
                · rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact Or.inl le_rfl
                  · left
                    have hyρ' : y ∈ chOf ρ' := (mem_chOf ρ' y).mpr (htρ' ((mem_chOf t y).mp hy'))
                    have hsuby := (hssub' y hyρ').1
                    rw [hτ'_eq] at hsuby; exact hsuby
                · rcases Finset.mem_insert.mp hy with rfl | hy'
                  · right
                    have hxρ' : x ∈ chOf ρ' := (mem_chOf ρ' x).mpr (htρ' ((mem_chOf t x).mp hx'))
                    have hsubx := (hssub' x hxρ').1
                    rw [hτ'_eq] at hsubx; exact hsubx
                  · exact hch.2 x hx' y hy'
              · intro hτne hτD'
                rcases Finset.mem_insert.mp hτD' with hτeq | hτD
                · exact hτ_ssub_σ0.ne hτeq
                · exact hτnotD hτne hτD
              · rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hτ_ssub_σ0
                · exact hssub x hx'
            · ext y; simp only [Finset.mem_image, Finset.mem_insert]
              constructor
              · rintro ⟨z, rfl | hz, rfl⟩
                · left; rw [hφ_apply]; simp
                · right
                  have hne : z ≠ inr x0 := fun h => hno (h ▸ hz)
                  exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
              · rintro (rfl | ⟨z, hz, rfl⟩)
                · exact ⟨inr x0, Or.inl rfl, by rw [hφ_apply]; simp⟩
                · have hne : z ≠ inr x0 := fun h => hno (h ▸ hz)
                  exact ⟨z, Or.inr hz, by rw [hφ_apply]; simp [hne]⟩
      have hQ_φ := QType_of_inj hW_dc hQ φ (Mixed D') Fmix
        (Sum.elim Fmix (fun _ => Fmix (inl (pick x0)))) (hMixed_simp D' hD') hφ_F
      rw [hφ_eq] at hQ_φ
      have hRem' : (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D').card = k := by
        have heq : (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D') = Rem.erase σ0 := by
          ext σ; simp only [Rem, D', Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [heq, Finset.card_erase_of_mem hσ0Rem, hk]; simp
      exact hst.trans (hQ_φ.symm.trans (ih D' hD' hRem'))
  have hD0 : ∀ σ ∈ (∅ : Finset (Finset α)), σ ∈ T ∧ 2 ≤ σ.card ∧ ∀ ρ ∈ T, σ ⊆ ρ → ρ ∈ (∅ : Finset (Finset α)) := by
    simp
  have hwalk := hstep (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ (∅ : Finset (Finset α))).card ∅ hD0 rfl
  have hT_to_M0 : QType Q T F ↔ QType Q (Mixed ∅) Fmix := by
    have heq : Mixed ∅ = T.image (image (inl : α → Vert)) := by
      ext s
      rw [mem_Mixed, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨hchD, _⟩, _, hch0, _⟩
        have hch_emp : chOf s = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; exact Finset.notMem_empty _ (hchD x hx)
        refine ⟨tauOf s, hch0 hch_emp, ?_⟩
        ext z; simp only [Finset.mem_image]
        cases z with
        | inl a => simp [mem_tauOf]
        | inr x =>
          constructor
          · rintro ⟨_, _, h⟩; simp at h
          · intro hx; have : x ∈ chOf s := (mem_chOf s x).mpr hx; rw [hch_emp] at this; simp at this
      · rintro ⟨σ, hσ, rfl⟩
        have hτ : tauOf (σ.image inl) = σ := by ext a; simp [mem_tauOf]
        have hch : chOf (σ.image inl) = ∅ := by ext x; simp [mem_chOf]
        rw [hτ, hch]
        exact ⟨(hT σ hσ).1.image _, ⟨by simp, by simp⟩, by simp, fun _ => hσ, by simp⟩
    rw [heq]
    exact QType_of_inj hW_dc hQ ⟨inl, Sum.inl_injective⟩ T F Fmix hT (fun _ => rfl)
  let Dfull := T.filter fun σ => 2 ≤ σ.card
  let ψ : {s : Finset α // s ∈ T} ↪ Vert :=
    ⟨fun x => if x.1.card = 1 then inl (pick x) else inr x, by
      intro x y hxy
      by_cases hx : x.1.card = 1 <;> by_cases hy : y.1.card = 1
      · simp only [if_pos hx, if_pos hy, Sum.inl.injEq] at hxy
        have hxeq : x.1 = {pick x} := (Finset.card_eq_one.mp hx).elim fun a ha => by
          have : pick x = a := Finset.mem_singleton.mp (ha ▸ hpick x)
          rw [ha, this]
        have hyeq : y.1 = {pick y} := (Finset.card_eq_one.mp hy).elim fun a ha => by
          have : pick y = a := Finset.mem_singleton.mp (ha ▸ hpick y)
          rw [ha, this]
        exact Subtype.ext (by rw [hxeq, hyeq, Sum.inl.inj hxy])
      · simp [hx, hy] at hxy
      · simp [hx, hy] at hxy
      · simp [hx, hy] at hxy; exact Sum.inr.inj hxy⟩
  have hψ_apply : ∀ x : {s : Finset α // s ∈ T}, ψ x = if x.1.card = 1 then inl (pick x) else inr x := fun _ => rfl
  have hψ_F : ∀ x : {s : Finset α // s ∈ T}, Fmix (ψ x) = F (pick x) := by
    intro x; rw [hψ_apply]; split_ifs <;> rfl
  have hOC_simp : IsSimpMap W (orderComplex (α := {s : Finset α // s ∈ T})) (fun σ => F (pick σ)) := by
    intro s hs
    simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨hs.1, fun t hts ht => ?_, ?_⟩
    · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩
    · obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s (fun x => x.1.card) hs.1
      refine hW_dc _ (hT xmax.1 xmax.2).2.2 (s.image fun σ => F (pick σ)) ?_ (hs.1.image _)
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have hxsub : x.1 ⊆ xmax.1 := by
        rcases hs.2 x hx xmax hxmax with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
      exact Finset.mem_image_of_mem F (hxsub (hpick x))
  have hψ_img : (orderComplex (α := {s : Finset α // s ∈ T})).image (image ψ) = Mixed Dfull := by
    ext s
    rw [Finset.mem_image, mem_Mixed]
    constructor
    · rintro ⟨C, hC, rfl⟩
      simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨hCne, hCchain⟩ := hC
      have hτ_le1 : (tauOf (C.image ψ)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨x, hxC, hxa⟩ := Finset.mem_image.mp ((mem_tauOf _ a).mp ha)
        obtain ⟨y, hyC, hyb⟩ := Finset.mem_image.mp ((mem_tauOf _ b).mp hb)
        rw [hψ_apply] at hxa hyb
        have hx1 : x.1.card = 1 := by by_contra h; simp [h] at hxa
        have hy1 : y.1.card = 1 := by by_contra h; simp [h] at hyb
        have hxpa : pick x = a := by simpa [hx1] using hxa
        have hypb : pick y = b := by simpa [hy1] using hyb
        have hxeq : x.1 = {a} := (Finset.card_eq_one.mp hx1).elim fun c hc => by
          have : a = c := Finset.mem_singleton.mp (hc ▸ hxpa ▸ hpick x); rw [hc, this]
        have hyeq : y.1 = {b} := (Finset.card_eq_one.mp hy1).elim fun c hc => by
          have : b = c := Finset.mem_singleton.mp (hc ▸ hypb ▸ hpick y); rw [hc, this]
        rcases hCchain x hxC y hyC with hle | hge
        · have : a ∈ ({b} : Finset α) := hyeq ▸ hle (hxeq ▸ Finset.mem_singleton_self a)
          exact hab (Finset.mem_singleton.mp this)
        · have : b ∈ ({a} : Finset α) := hxeq ▸ hge (hyeq ▸ Finset.mem_singleton_self b)
          exact hab (Finset.mem_singleton.mp this).symm
      refine ⟨hCne.image _, ⟨fun x hx => ?_, fun x hx y hy => ?_⟩, ?_, ?_, ?_⟩
      · obtain ⟨x', hx'C, heq⟩ := Finset.mem_image.mp ((mem_chOf _ x).mp hx)
        rw [hψ_apply] at heq
        have hx'ne1 : x'.1.card ≠ 1 := by intro h; simp [h] at heq
        have hx'eq : x' = x := by simpa [hx'ne1] using heq
        subst x'
        have hpos := Finset.card_pos.mpr (hT x.1 x.2).1
        exact Finset.mem_filter.mpr ⟨x.2, by omega⟩
      · obtain ⟨x', hx'C, hx'eq⟩ := Finset.mem_image.mp ((mem_chOf _ x).mp hx)
        obtain ⟨y', hy'C, hy'eq⟩ := Finset.mem_image.mp ((mem_chOf _ y).mp hy)
        rw [hψ_apply] at hx'eq hy'eq
        have hx'ne1 : x'.1.card ≠ 1 := by intro h; simp [h] at hx'eq
        have hy'ne1 : y'.1.card ≠ 1 := by intro h; simp [h] at hy'eq
        have h1 : x' = x := by simpa [hx'ne1] using hx'eq
        have h2 : y' = y := by simpa [hy'ne1] using hy'eq
        subst x'; subst y'
        exact hCchain x hx'C y hy'C
      · intro _ hD; have := (Finset.mem_filter.mp hD).2; omega
      · intro hch_emp
        obtain ⟨x, hxC⟩ := hCne
        have hx1 : x.1.card = 1 := by
          by_contra h
          have : x ∈ chOf (C.image ψ) := (mem_chOf _ x).mpr (Finset.mem_image.mpr ⟨x, hxC, by rw [hψ_apply]; simp [h]⟩)
          rw [hch_emp] at this; simp at this
        have hxeq : x.1 = {pick x} := (Finset.card_eq_one.mp hx1).elim fun c hc => by
          have : pick x = c := Finset.mem_singleton.mp (hc ▸ hpick x); rw [hc, this]
        have hτ_eq : tauOf (C.image ψ) = x.1 := by
          have hmem : pick x ∈ tauOf (C.image ψ) :=
            (mem_tauOf _ _).mpr (Finset.mem_image.mpr ⟨x, hxC, by rw [hψ_apply]; simp [hx1]⟩)
          rw [hxeq]
          exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by simpa using hτ_le1)).symm
        rw [hτ_eq]; exact x.2
      · intro x hx
        obtain ⟨x', hx'C, hx'eq⟩ := Finset.mem_image.mp ((mem_chOf _ x).mp hx)
        rw [hψ_apply] at hx'eq
        have hx'ne1 : x'.1.card ≠ 1 := by intro h; simp [h] at hx'eq
        have h1 : x' = x := by simpa [hx'ne1] using hx'eq
        subst x'
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha => ?_, fun heq => ?_⟩
        · obtain ⟨y', hy'C, hy'eq⟩ := Finset.mem_image.mp ((mem_tauOf _ a).mp ha)
          rw [hψ_apply] at hy'eq
          have hy'1 : y'.1.card = 1 := by by_contra h; simp [h] at hy'eq
          have hypa : pick y' = a := by simpa [hy'1] using hy'eq
          have hy'eq_set : y'.1 = {a} := (Finset.card_eq_one.mp hy'1).elim fun c hc => by
            have : a = c := Finset.mem_singleton.mp (hc ▸ hypa ▸ hpick y'); rw [hc, this]
          rcases hCchain x hx'C y' hy'C with hle | hge
          · exfalso; have hcard := Finset.card_le_card hle; have hpos := Finset.card_pos.mpr (hT x.1 x.2).1; omega
          · exact hge (hy'eq_set ▸ Finset.mem_singleton_self a)
        · have hpos := Finset.card_pos.mpr (hT x.1 x.2).1
          have hcard := congrArg Finset.card heq
          omega
    · rintro ⟨hsne, hch, hτnotD, hch0, hssub⟩
      by_cases hτne : (tauOf s).Nonempty
      · have hτT : tauOf s ∈ T := by
          by_cases he : chOf s = ∅
          · exact hch0 he
          · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
            exact (hT x.1 x.2).2.1 _ (hssub x hx).1 hτne
        have hτ1 : (tauOf s).card = 1 := by
          have hnot2 : ¬ 2 ≤ (tauOf s).card := fun h2 => hτnotD hτne (Finset.mem_filter.mpr ⟨hτT, h2⟩)
          have hpos := Finset.card_pos.mpr hτne
          omega
        let xτ : {s : Finset α // s ∈ T} := ⟨tauOf s, hτT⟩
        refine ⟨insert xτ (chOf s), ?_, ?_⟩
        · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Or.inl le_rfl
            · exact Or.inl (hssub y hy').1
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Or.inr (hssub x hx').1
            · exact hch.2 x hx' y hy'
        · ext z; simp only [Finset.mem_image, Finset.mem_insert]
          have hτeq : tauOf s = {pick xτ} := (Finset.card_eq_one.mp hτ1).elim fun a ha => by
            have : pick xτ = a := Finset.mem_singleton.mp (ha ▸ hpick xτ)
            rw [ha, this]
          constructor
          · rintro ⟨x, rfl | hx, rfl⟩
            · rw [hψ_apply, if_pos hτ1]
              exact (mem_tauOf s (pick xτ)).mp (hpick xτ)
            · have hx2 : 2 ≤ x.1.card := (Finset.mem_filter.mp (hch.1 x hx)).2
              have hxne1 : x.1.card ≠ 1 := by omega
              rw [hψ_apply, if_neg hxne1]
              exact (mem_chOf s x).mp hx
          · intro hz
            cases z with
            | inl a =>
              have haτ : a ∈ tauOf s := (mem_tauOf s a).mpr hz
              have ha_eq : a = pick xτ := Finset.mem_singleton.mp (hτeq ▸ haτ)
              exact ⟨xτ, Or.inl rfl, by rw [hψ_apply, if_pos hτ1, ha_eq]⟩
            | inr x =>
              have hxch : x ∈ chOf s := (mem_chOf s x).mpr hz
              have hx2 : 2 ≤ x.1.card := (Finset.mem_filter.mp (hch.1 x hxch)).2
              have hxne1 : x.1.card ≠ 1 := by omega
              exact ⟨x, Or.inr hxch, by rw [hψ_apply, if_neg hxne1]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hτne
        have hch_ne : (chOf s).Nonempty := by
          obtain ⟨z, hz⟩ := hsne
          cases z with
          | inl a =>
            have : a ∈ tauOf s := (mem_tauOf s a).mpr hz
            rw [hτne] at this; simp at this
          | inr x => exact ⟨x, (mem_chOf s x).mpr hz⟩
        refine ⟨chOf s, ?_, ?_⟩
        · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hch_ne, hch.2⟩
        · ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx2 : 2 ≤ x.1.card := (Finset.mem_filter.mp (hch.1 x hx)).2
            have hxne1 : x.1.card ≠ 1 := by omega
            rw [hψ_apply, if_neg hxne1]
            exact (mem_chOf s x).mp hx
          · intro hz
            cases z with
            | inl a =>
              have : a ∈ tauOf s := (mem_tauOf s a).mpr hz
              rw [hτne] at this; simp at this
            | inr x =>
              have hxch : x ∈ chOf s := (mem_chOf s x).mpr hz
              have hx2 : 2 ≤ x.1.card := (Finset.mem_filter.mp (hch.1 x hxch)).2
              have hxne1 : x.1.card ≠ 1 := by omega
              exact ⟨x, hxch, by rw [hψ_apply, if_neg hxne1]⟩
  have hQ_ψ := QType_of_inj hW_dc hQ ψ (orderComplex (α := {s : Finset α // s ∈ T}))
    (fun σ => F (pick σ)) Fmix hOC_simp hψ_F
  rw [hψ_img] at hQ_ψ
  exact hT_to_M0.trans (hwalk.trans hQ_ψ.symm)

end CombinatorialEngine

section PosetSliceCollapse

variable {V : Type} [DecidableEq V]

private lemma poset_slice_Q {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {C' C : Type*} [Fintype C'] [Fintype C] [DecidableEq C'] [DecidableEq C]
    [PartialOrder C'] [PartialOrder C]
    (π : C' → C) (hπ_mono : Monotone π)
    (FC' : C' → V) (FC : C → V)
    (hMapW : ∀ s : Finset (C' ⊕ C), s.Nonempty →
      (∀ x ∈ s, ∀ y ∈ s,
        (∃ a b, x = inl a ∧ y = inl b ∧ (a ≤ b ∨ b ≤ a)) ∨
        (∃ a b, x = inr a ∧ y = inr b ∧ (a ≤ b ∨ b ≤ a)) ∨
        (∃ a b, x = inl a ∧ y = inr b ∧ π a ≤ b) ∨
        (∃ a b, x = inr b ∧ y = inl a ∧ π a ≤ b)) →
      s.image (Sum.elim FC' FC) ∈ W)
    (hFiber : ∀ P : C,
      (∃ Qmax : C', π Qmax ≤ P ∧ ∀ q : C', π q ≤ P → q ≤ Qmax) ∨
      (∃ Q0 Qm Qp : C', π Q0 ≤ P ∧ π Qm ≤ P ∧ π Qp ≤ P ∧
        Q0 < Qm ∧ Q0 < Qp ∧ ¬ Qp ≤ Qm ∧
        (∀ q : C', π q ≤ P → q ≤ Qm ∨ q ≤ Qp) ∧
        (∀ q : C', π q ≤ P → q ≤ Qm → q ≤ Qp → q ≤ Q0))) :
    QType Q (orderComplex (α := C)) FC ↔ QType Q (orderComplex (α := C')) FC' := by
  classical
  let leM : C' ⊕ C → C' ⊕ C → Prop
    | inl a, inl b => a ≤ b
    | inr a, inr b => a ≤ b
    | inl a, inr b => π a ≤ b
    | inr _, inl _ => False
  let FM : C' ⊕ C → V := Sum.elim FC' FC
  let DeltaM : Finset (Finset (C' ⊕ C)) :=
    univ.filter fun s => s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, leM x y ∨ leM y x
  have hDM_simp : IsSimpMap W DeltaM FM := by
    intro s hs
    simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨hs.1, fun t hts ht => ?_, hMapW s hs.1 ?_⟩
    · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, fun x hx y hy => hs.2 x (hts hx) y (hts hy)⟩
    · intro x hx y hy
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          rcases hs.2 _ hx _ hy with h | h
          · exact Or.inl ⟨a, b, rfl, rfl, Or.inl h⟩
          · exact Or.inl ⟨a, b, rfl, rfl, Or.inr h⟩
        | inr b =>
          rcases hs.2 _ hx _ hy with h | h
          · exact Or.inr (Or.inr (Or.inl ⟨a, b, rfl, rfl, h⟩))
          · exact False.elim h
      | inr a =>
        cases y with
        | inl b =>
          rcases hs.2 _ hx _ hy with h | h
          · exact False.elim h
          · exact Or.inr (Or.inr (Or.inr ⟨b, a, rfl, rfl, h⟩))
        | inr b =>
          rcases hs.2 _ hx _ hy with h | h
          · exact Or.inr (Or.inl ⟨a, b, rfl, rfl, Or.inl h⟩)
          · exact Or.inr (Or.inl ⟨a, b, rfl, rfl, Or.inr h⟩)

  have hcol_to_C : ∀ k : ℕ, ∀ rem : Finset C', rem.card = k →
      let cur := DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ rem
      QType Q cur FM ↔ QType Q (DeltaM.filter fun s => ∀ q : C', inl q ∉ s) FM := by
    intro k
    induction k with
    | zero =>
      intro rem hk
      have hrem : rem = ∅ := Finset.card_eq_zero.mp hk
      subst hrem
      have heq : (DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ (∅ : Finset C')) =
          (DeltaM.filter fun s => ∀ q : C', inl q ∉ s) := by
        ext s; simp
      rw [heq]
    | succ k ih =>
      intro rem hk
      have hne : rem.Nonempty := Finset.card_pos.mp (by omega)

      obtain ⟨q0, hq0rem, hq0max⟩ := Finset.exists_max_image rem
        (fun q => (rem.filter (· ≤ q)).card) hne
      have hq0_maximal : ∀ q ∈ rem, ¬ q0 < q := by
        intro q hq hlt
        have hsub : rem.filter (· ≤ q0) ⊂ rem.filter (· ≤ q) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · have hz' := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hz'.1, le_trans hz'.2 hlt.le⟩
          · have hmem : q ∈ rem.filter (· ≤ q0) := heq ▸ Finset.mem_filter.mpr ⟨hq, le_rfl⟩
            exact not_le_of_gt hlt (Finset.mem_filter.mp hmem).2
        have hcardlt := Finset.card_lt_card hsub
        have hle := hq0max q hq
        omega
      let cur := DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ rem
      have hcur_simp : IsSimpMap W cur FM := by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hsm := hDM_simp s hs'.1
        refine ⟨hsm.1, fun t hts ht => Finset.mem_filter.mpr ⟨hsm.2.1 t hts ht, fun q hq => hs'.2 q (hts hq)⟩, hsm.2.2⟩
      let x : C' ⊕ C := inr (π q0)
      let S := cur.filter fun s => inl q0 ∈ s ∧ x ∉ s
      have hbatch : QType Q cur FM ↔ QType Q (cur \ (S ∪ S.image (insert x))) FM := by
        refine QType_batch_collapse hQ cur S FM x hcur_simp (Finset.filter_subset _ _) ?_ ?_
        · intro s hs
          have hs' := Finset.mem_filter.mp hs
          have hsC := Finset.mem_filter.mp hs'.1
          have hsD := Finset.mem_filter.mp hsC.1
          refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
          refine Finset.mem_filter.mpr ⟨?_, fun q hq => ?_⟩
          · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact Or.inl le_rfl
            · cases b with
              | inl q =>
                have hqrem : q ∈ rem := hsC.2 q hb'
                have hcmp := hsD.2.2 (inl q0) hs'.2.1 (inl q) hb'
                have hqle : q ≤ q0 := by
                  rcases hcmp with h1 | h2
                  · rcases eq_or_lt_of_le h1 with rfl | hlt
                    · exact le_rfl
                    · exact absurd hlt (hq0_maximal q hqrem)
                  · exact h2
                exact Or.inr (hπ_mono hqle)
              | inr P =>
                have hcmp := hsD.2.2 (inl q0) hs'.2.1 (inr P) hb'
                rcases hcmp with h1 | h2
                · exact Or.inl h1
                · exact False.elim h2
            · cases a with
              | inl q =>
                have hqrem : q ∈ rem := hsC.2 q ha'
                have hcmp := hsD.2.2 (inl q0) hs'.2.1 (inl q) ha'
                have hqle : q ≤ q0 := by
                  rcases hcmp with h1 | h2
                  · rcases eq_or_lt_of_le h1 with rfl | hlt
                    · exact le_rfl
                    · exact absurd hlt (hq0_maximal q hqrem)
                  · exact h2
                exact Or.inl (hπ_mono hqle)
              | inr P =>
                have hcmp := hsD.2.2 (inl q0) hs'.2.1 (inr P) ha'
                rcases hcmp with h1 | h2
                · exact Or.inr h1
                · exact False.elim h2
            · exact hsD.2.2 a ha' b hb'
          · rcases Finset.mem_insert.mp hq with h | h
            · simp [x] at h
            · exact hsC.2 q h
        · intro s hs ρ hρ hlt
          have hs' := Finset.mem_filter.mp hs
          have hqρ : inl q0 ∈ ρ := hlt.1 hs'.2.1
          by_cases hxρ : x ∈ ρ
          · right
            refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
            have hq_er : inl q0 ∈ ρ.erase x := Finset.mem_erase.mpr ⟨by simp [x], hqρ⟩
            exact Finset.mem_filter.mpr ⟨(hcur_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inl q0, hq_er⟩,
              hq_er, Finset.notMem_erase _ _⟩
          · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hqρ, hxρ⟩)
      let rem' := rem.erase q0
      have hset : cur \ (S ∪ S.image (insert x)) =
          DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ rem' := by
        ext s
        simp only [cur, S, rem', Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          Finset.mem_erase, not_or]
        constructor
        · rintro ⟨⟨hsD, hrem⟩, hnot1, hnot2⟩
          refine ⟨hsD, fun q hq => ⟨?_, hrem q hq⟩⟩
          intro hqq0
          subst hqq0
          by_cases hxs : x ∈ s
          · apply hnot2
            have hq_er : inl q ∈ s.erase x := Finset.mem_erase.mpr ⟨by simp [x], hq⟩
            exact ⟨s.erase x, ⟨⟨(hDM_simp s hsD).2.1 _ (Finset.erase_subset _ _) ⟨inl q, hq_er⟩,
              fun q' hq' => hrem q' (Finset.mem_of_mem_erase hq')⟩, hq_er, Finset.notMem_erase _ _⟩,
              Finset.insert_erase hxs⟩
          · exact hnot1 ⟨⟨hsD, hrem⟩, hq, hxs⟩
        · rintro ⟨hsD, hrem'⟩
          refine ⟨⟨hsD, fun q hq => (hrem' q hq).2⟩, fun h => (hrem' q0 h.2.1).1 rfl, ?_⟩
          rintro ⟨t, ⟨_, hqt, _⟩, rfl⟩
          exact (hrem' q0 (Finset.mem_insert_of_mem hqt)).1 rfl
      rw [hset] at hbatch
      have hrem'_card : rem'.card = k := by rw [Finset.card_erase_of_mem hq0rem, hk]; simp
      exact hbatch.trans (ih rem' hrem'_card)

  have hcol_to_C' : ∀ k : ℕ, ∀ rem : Finset C, rem.card = k →
      let cur := DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ rem
      QType Q cur FM ↔ QType Q (DeltaM.filter fun s => ∀ P : C, inr P ∉ s) FM := by
    intro k
    induction k with
    | zero =>
      intro rem hk
      have hrem : rem = ∅ := Finset.card_eq_zero.mp hk
      subst hrem
      have heq : (DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ (∅ : Finset C)) =
          (DeltaM.filter fun s => ∀ P : C, inr P ∉ s) := by
        ext s; simp
      rw [heq]
    | succ k ih =>
      intro rem hk
      have hne : rem.Nonempty := Finset.card_pos.mp (by omega)

      obtain ⟨P0, hP0rem, hP0min⟩ := Finset.exists_min_image rem
        (fun P => (rem.filter (· ≤ P)).card) hne
      have hP0_minimal : ∀ P ∈ rem, ¬ P < P0 := by
        intro P hP hlt
        have hsub : rem.filter (· ≤ P) ⊂ rem.filter (· ≤ P0) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · have hz' := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hz'.1, le_trans hz'.2 hlt.le⟩
          · have hmem : P0 ∈ rem.filter (· ≤ P) := heq.symm ▸ Finset.mem_filter.mpr ⟨hP0rem, le_rfl⟩
            exact not_le_of_gt hlt (Finset.mem_filter.mp hmem).2
        have hcardlt := Finset.card_lt_card hsub
        have hle := hP0min P hP
        omega
      let cur := DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ rem
      let rem' := rem.erase P0
      let cur' := DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ rem'
      have hcur_simp : IsSimpMap W cur FM := by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hsm := hDM_simp s hs'.1
        refine ⟨hsm.1, fun t hts ht => Finset.mem_filter.mpr ⟨hsm.2.1 t hts ht, fun P hP => hs'.2 P (hts hP)⟩, hsm.2.2⟩

      have hP0_le_inr : ∀ s ∈ cur, inr P0 ∈ s → ∀ P : C, inr P ∈ s → P0 ≤ P := by
        intro s hs hP0s P hPs
        have hs' := Finset.mem_filter.mp hs
        have hsD := Finset.mem_filter.mp hs'.1
        rcases hsD.2.2 (inr P0) hP0s (inr P) hPs with h1 | h2
        · exact h1
        · rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact le_rfl
          · exact absurd hlt (hP0_minimal P (hs'.2 P hPs))

      have hq_le_P0 : ∀ s ∈ cur, inr P0 ∈ s → ∀ q : C', inl q ∈ s → π q ≤ P0 := by
        intro s hs hP0s q hqs
        have hs' := Finset.mem_filter.mp hs
        have hsD := Finset.mem_filter.mp hs'.1
        rcases hsD.2.2 (inl q) hqs (inr P0) hP0s with h1 | h2
        · exact h1
        · exact False.elim h2
      have hstepP0 : QType Q cur FM ↔ QType Q cur' FM := by
        rcases hFiber P0 with ⟨Qmax, hQmax_le, hQmax_top⟩ | ⟨Q0, Qm, Qp, hQ0le, hQmle, hQple, h0m, h0p, hpm, hcov, hinter⟩
        ·
          let x : C' ⊕ C := inl Qmax
          let S := cur.filter fun s => inr P0 ∈ s ∧ x ∉ s
          have hbatch : QType Q cur FM ↔ QType Q (cur \ (S ∪ S.image (insert x))) FM := by
            refine QType_batch_collapse hQ cur S FM x hcur_simp (Finset.filter_subset _ _) ?_ ?_
            · intro s hs
              have hs' := Finset.mem_filter.mp hs
              have hsC := Finset.mem_filter.mp hs'.1
              have hsD := Finset.mem_filter.mp hsC.1
              refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
              refine Finset.mem_filter.mpr ⟨?_, fun P hP => ?_⟩
              · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Or.inl le_rfl
                · cases b with
                  | inl q => exact Or.inr (hQmax_top q (hq_le_P0 s hs'.1 hs'.2.1 q hb'))
                  | inr P => exact Or.inl (le_trans hQmax_le (hP0_le_inr s hs'.1 hs'.2.1 P hb'))
                · cases a with
                  | inl q => exact Or.inl (hQmax_top q (hq_le_P0 s hs'.1 hs'.2.1 q ha'))
                  | inr P => exact Or.inr (le_trans hQmax_le (hP0_le_inr s hs'.1 hs'.2.1 P ha'))
                · exact hsD.2.2 a ha' b hb'
              · rcases Finset.mem_insert.mp hP with h | h
                · simp [x] at h
                · exact hsC.2 P h
            · intro s hs ρ hρ hlt
              have hs' := Finset.mem_filter.mp hs
              have hPρ : inr P0 ∈ ρ := hlt.1 hs'.2.1
              by_cases hxρ : x ∈ ρ
              · right
                refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
                have hP_er : inr P0 ∈ ρ.erase x := Finset.mem_erase.mpr ⟨by simp [x], hPρ⟩
                exact Finset.mem_filter.mpr ⟨(hcur_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hPρ, hxρ⟩)
          have hset : cur \ (S ∪ S.image (insert x)) = cur' := by
            ext s
            simp only [cur, cur', S, rem', Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
              Finset.mem_image, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨⟨hsD, hrem⟩, hnot1, hnot2⟩
              refine ⟨hsD, fun P hP => ⟨?_, hrem P hP⟩⟩
              intro hPP0; subst hPP0
              by_cases hxs : x ∈ s
              · apply hnot2
                have hP_er : inr P ∈ s.erase x := Finset.mem_erase.mpr ⟨by simp [x], hP⟩
                exact ⟨s.erase x, ⟨⟨(hDM_simp s hsD).2.1 _ (Finset.erase_subset _ _) ⟨inr P, hP_er⟩,
                  fun P' hP' => hrem P' (Finset.mem_of_mem_erase hP')⟩, hP_er, Finset.notMem_erase _ _⟩,
                  Finset.insert_erase hxs⟩
              · exact hnot1 ⟨⟨hsD, hrem⟩, hP, hxs⟩
            · rintro ⟨hsD, hrem'⟩
              refine ⟨⟨hsD, fun P hP => (hrem' P hP).2⟩, fun h => (hrem' P0 h.2.1).1 rfl, ?_⟩
              rintro ⟨t, ⟨_, hPt, _⟩, rfl⟩
              exact (hrem' P0 (Finset.mem_insert_of_mem hPt)).1 rfl
          rw [hset] at hbatch
          exact hbatch
        ·

          let S1 := cur.filter fun s => inr P0 ∈ s ∧ inl Qp ∉ s ∧ ∃ q : C', inl q ∈ s ∧ ¬ q ≤ Qm
          let K1 := cur \ (S1 ∪ S1.image (insert (inl Qp)))
          have hbatch1 : QType Q cur FM ↔ QType Q K1 FM := by
            refine QType_batch_collapse hQ cur S1 FM (inl Qp) hcur_simp (Finset.filter_subset _ _) ?_ ?_
            · intro s hs
              have hs' := Finset.mem_filter.mp hs
              have hsC := Finset.mem_filter.mp hs'.1
              have hsD := Finset.mem_filter.mp hsC.1
              obtain ⟨qbad, hqbad_in, hqbad_nle⟩ := hs'.2.2.2
              refine ⟨hs'.2.2.1, ?_, fun h => (Finset.mem_filter.mp h).2.2.1 (Finset.mem_insert_self _ _)⟩
              refine Finset.mem_filter.mpr ⟨?_, fun P hP => ?_⟩
              · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩

                have hall_le_Qp : ∀ q : C', inl q ∈ s → q ≤ Qp := by
                  intro q hq
                  rcases hcov q (hq_le_P0 s hs'.1 hs'.2.1 q hq) with hqm | hqp
                  · rcases hsD.2.2 (inl q) hq (inl qbad) hqbad_in with hle | hge
                    · have hqb_le_Qp : qbad ≤ Qp :=
                        (hcov qbad (hq_le_P0 s hs'.1 hs'.2.1 qbad hqbad_in)).resolve_left hqbad_nle
                      exact le_trans hle hqb_le_Qp
                    · exact absurd (le_trans hge hqm) hqbad_nle
                  · exact hqp
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Or.inl le_rfl
                · cases b with
                  | inl q => exact Or.inr (hall_le_Qp q hb')
                  | inr P => exact Or.inl (le_trans hQple (hP0_le_inr s hs'.1 hs'.2.1 P hb'))
                · cases a with
                  | inl q => exact Or.inl (hall_le_Qp q ha')
                  | inr P => exact Or.inr (le_trans hQple (hP0_le_inr s hs'.1 hs'.2.1 P ha'))
                · exact hsD.2.2 a ha' b hb'
              · rcases Finset.mem_insert.mp hP with h | h
                · simp at h
                · exact hsC.2 P h
            · intro s hs ρ hρ hlt
              have hs' := Finset.mem_filter.mp hs
              obtain ⟨qbad, hqbad_in, hqbad_nle⟩ := hs'.2.2.2
              have hPρ : inr P0 ∈ ρ := hlt.1 hs'.2.1
              have hqρ : inl qbad ∈ ρ := hlt.1 hqbad_in
              have hqne : qbad ≠ Qp := fun h => hs'.2.2.1 (h ▸ hqbad_in)
              by_cases hxρ : inl Qp ∈ ρ
              · right
                refine Finset.mem_image.mpr ⟨ρ.erase (inl Qp), ?_, Finset.insert_erase hxρ⟩
                have hP_er : inr P0 ∈ ρ.erase (inl Qp) := Finset.mem_erase.mpr ⟨by simp, hPρ⟩
                have hq_er : inl qbad ∈ ρ.erase (inl Qp) := Finset.mem_erase.mpr ⟨by simp [hqne], hqρ⟩
                exact Finset.mem_filter.mpr ⟨(hcur_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _, ⟨qbad, hq_er, hqbad_nle⟩⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hPρ, hxρ, ⟨qbad, hqρ, hqbad_nle⟩⟩)
          have hK1_char : ∀ s, s ∈ K1 ↔ s ∈ cur ∧
              (inr P0 ∈ s → ∀ q : C', inl q ∈ s → q ≠ Qp → q ≤ Qm) := by
            intro s
            simp only [K1, S1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
            constructor
            · rintro ⟨hs, hnot1, hnot2⟩
              refine ⟨hs, fun hP0 q hq hqne => ?_⟩
              by_contra hqnle
              by_cases hQps : inl Qp ∈ s
              · apply hnot2
                have hP_er : inr P0 ∈ s.erase (inl Qp) := Finset.mem_erase.mpr ⟨by simp, hP0⟩
                have hq_er : inl q ∈ s.erase (inl Qp) := Finset.mem_erase.mpr ⟨by simp [hqne], hq⟩
                exact ⟨s.erase (inl Qp), ⟨(hcur_simp s hs).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _, ⟨q, hq_er, hqnle⟩⟩, Finset.insert_erase hQps⟩
              · exact hnot1 ⟨hs, hP0, hQps, ⟨q, hq, hqnle⟩⟩
            · rintro ⟨hs, hall⟩
              refine ⟨hs, ?_, ?_⟩
              · rintro ⟨_, hP0, hQpns, ⟨q, hq, hqnle⟩⟩
                have hqne : q ≠ Qp := fun h => hQpns (h ▸ hq)
                exact hqnle (hall hP0 q hq hqne)
              · rintro ⟨t, ⟨_, hP0, hQpnt, ⟨q, hq, hqnle⟩⟩, rfl⟩
                have hqne : q ≠ Qp := fun h => hQpnt (h ▸ hq)
                exact hqnle (hall (Finset.mem_insert_of_mem hP0) q (Finset.mem_insert_of_mem hq) hqne)
          have hK1_simp : IsSimpMap W K1 FM := by
            intro s hs
            have hs' := (hK1_char s).mp hs
            have hsm := hcur_simp s hs'.1
            refine ⟨hsm.1, fun t hts ht => (hK1_char t).mpr ⟨hsm.2.1 t hts ht,
              fun hP0 q hq hne => hs'.2 (hts hP0) q (hts hq) hne⟩, hsm.2.2⟩

          let S2 := K1.filter fun s => inr P0 ∈ s ∧ inl Qp ∈ s ∧ inl Q0 ∉ s
          let K2 := K1 \ (S2 ∪ S2.image (insert (inl Q0)))
          have hbatch2 : QType Q K1 FM ↔ QType Q K2 FM := by
            refine QType_batch_collapse hQ K1 S2 FM (inl Q0) hK1_simp (Finset.filter_subset _ _) ?_ ?_
            · intro s hs
              have hs' := Finset.mem_filter.mp hs
              have hsK1 := (hK1_char s).mp hs'.1
              have hsC := Finset.mem_filter.mp hsK1.1
              have hsD := Finset.mem_filter.mp hsC.1
              refine ⟨hs'.2.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2.2 (Finset.mem_insert_self _ _)⟩
              refine (hK1_char _).mpr ⟨Finset.mem_filter.mpr ⟨?_, fun P hP => ?_⟩, fun _ q hq hqne => ?_⟩
              · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
                have hall_cmp : ∀ q : C', inl q ∈ s → q ≠ Qp → q ≤ Q0 := by
                  intro q hq hqne
                  have hqm : q ≤ Qm := hsK1.2 hs'.2.1 q hq hqne
                  have hqp : q ≤ Qp := by
                    rcases hsD.2.2 (inl q) hq (inl Qp) hs'.2.2.1 with h1 | h2
                    · exact h1
                    · exact absurd (le_trans h2 hqm) hpm
                  exact hinter q (hq_le_P0 s hsK1.1 hs'.2.1 q hq) hqm hqp
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Or.inl le_rfl
                · cases b with
                  | inl q =>
                    by_cases hqp : q = Qp
                    · subst hqp; exact Or.inl h0p.le
                    · exact Or.inr (hall_cmp q hb' hqp)
                  | inr P => exact Or.inl (le_trans hQ0le (hP0_le_inr s hsK1.1 hs'.2.1 P hb'))
                · cases a with
                  | inl q =>
                    by_cases hqp : q = Qp
                    · subst hqp; exact Or.inr h0p.le
                    · exact Or.inl (hall_cmp q ha' hqp)
                  | inr P => exact Or.inr (le_trans hQ0le (hP0_le_inr s hsK1.1 hs'.2.1 P ha'))
                · exact hsD.2.2 a ha' b hb'
              · rcases Finset.mem_insert.mp hP with h | h
                · simp at h
                · exact hsC.2 P h
              · rcases Finset.mem_insert.mp hq with heq | hq'
                · have : q = Q0 := Sum.inl.inj heq
                  subst this; exact h0m.le
                · exact hsK1.2 hs'.2.1 q hq' hqne
            · intro s hs ρ hρ hlt
              have hs' := Finset.mem_filter.mp hs
              have hPρ : inr P0 ∈ ρ := hlt.1 hs'.2.1
              have hQpρ : inl Qp ∈ ρ := hlt.1 hs'.2.2.1
              by_cases hxρ : inl Q0 ∈ ρ
              · right
                refine Finset.mem_image.mpr ⟨ρ.erase (inl Q0), ?_, Finset.insert_erase hxρ⟩
                have hP_er : inr P0 ∈ ρ.erase (inl Q0) := Finset.mem_erase.mpr ⟨by simp, hPρ⟩
                have hQp_er : inl Qp ∈ ρ.erase (inl Q0) := Finset.mem_erase.mpr ⟨by simp [h0p.ne'], hQpρ⟩
                exact Finset.mem_filter.mpr ⟨(hK1_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, hQp_er, Finset.notMem_erase _ _⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hPρ, hQpρ, hxρ⟩)
          have hK2_char : ∀ s, s ∈ K2 ↔ s ∈ cur ∧
              (inr P0 ∈ s → ∀ q : C', inl q ∈ s → q ≤ Qm) := by
            intro s
            simp only [K2, S2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
            constructor
            · rintro ⟨hsK1, hnot1, hnot2⟩
              have hs' := (hK1_char s).mp hsK1
              refine ⟨hs'.1, fun hP0 q hq => ?_⟩
              by_cases hqp : q = Qp
              · exfalso; subst hqp
                by_cases hQ0s : inl Q0 ∈ s
                · apply hnot2
                  have hP_er : inr P0 ∈ s.erase (inl Q0) := Finset.mem_erase.mpr ⟨by simp, hP0⟩
                  have hQp_er : inl q ∈ s.erase (inl Q0) := Finset.mem_erase.mpr ⟨by simp [ne_of_gt h0p], hq⟩
                  exact ⟨s.erase (inl Q0), ⟨(hK1_simp s hsK1).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                    hP_er, hQp_er, Finset.notMem_erase _ _⟩, Finset.insert_erase hQ0s⟩
                · exact hnot1 ⟨hsK1, hP0, hq, hQ0s⟩
              · exact hs'.2 hP0 q hq hqp
            · rintro ⟨hs, hall⟩
              have hsK1 : s ∈ K1 := (hK1_char s).mpr ⟨hs, fun hP0 q hq _ => hall hP0 q hq⟩
              refine ⟨hsK1, fun h => hpm (hall h.2.1 Qp h.2.2.1), ?_⟩
              rintro ⟨t, ⟨_, hP0, hQp, _⟩, rfl⟩
              exact hpm (hall (Finset.mem_insert_of_mem hP0) Qp (Finset.mem_insert_of_mem hQp))
          have hK2_simp : IsSimpMap W K2 FM := by
            intro s hs
            have hs' := (hK2_char s).mp hs
            have hsm := hcur_simp s hs'.1
            refine ⟨hsm.1, fun t hts ht => (hK2_char t).mpr ⟨hsm.2.1 t hts ht,
              fun hP0 q hq => hs'.2 (hts hP0) q (hts hq)⟩, hsm.2.2⟩

          let S3 := K2.filter fun s => inr P0 ∈ s ∧ inl Qm ∉ s
          have hbatch3 : QType Q K2 FM ↔ QType Q (K2 \ (S3 ∪ S3.image (insert (inl Qm)))) FM := by
            refine QType_batch_collapse hQ K2 S3 FM (inl Qm) hK2_simp (Finset.filter_subset _ _) ?_ ?_
            · intro s hs
              have hs' := Finset.mem_filter.mp hs
              have hsK2 := (hK2_char s).mp hs'.1
              have hsC := Finset.mem_filter.mp hsK2.1
              have hsD := Finset.mem_filter.mp hsC.1
              refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
              refine (hK2_char _).mpr ⟨Finset.mem_filter.mpr ⟨?_, fun P hP => ?_⟩, fun _ q hq => ?_⟩
              · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Or.inl le_rfl
                · cases b with
                  | inl q => exact Or.inr (hsK2.2 hs'.2.1 q hb')
                  | inr P => exact Or.inl (le_trans hQmle (hP0_le_inr s hsK2.1 hs'.2.1 P hb'))
                · cases a with
                  | inl q => exact Or.inl (hsK2.2 hs'.2.1 q ha')
                  | inr P => exact Or.inr (le_trans hQmle (hP0_le_inr s hsK2.1 hs'.2.1 P ha'))
                · exact hsD.2.2 a ha' b hb'
              · rcases Finset.mem_insert.mp hP with h | h
                · simp at h
                · exact hsC.2 P h
              · rcases Finset.mem_insert.mp hq with heq | hq'
                · have : q = Qm := Sum.inl.inj heq
                  subst this; exact le_rfl
                · exact hsK2.2 hs'.2.1 q hq'
            · intro s hs ρ hρ hlt
              have hs' := Finset.mem_filter.mp hs
              have hPρ : inr P0 ∈ ρ := hlt.1 hs'.2.1
              by_cases hxρ : inl Qm ∈ ρ
              · right
                refine Finset.mem_image.mpr ⟨ρ.erase (inl Qm), ?_, Finset.insert_erase hxρ⟩
                have hP_er : inr P0 ∈ ρ.erase (inl Qm) := Finset.mem_erase.mpr ⟨by simp, hPρ⟩
                exact Finset.mem_filter.mpr ⟨(hK2_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hPρ, hxρ⟩)
          have hset3 : K2 \ (S3 ∪ S3.image (insert (inl Qm))) = cur' := by
            ext s
            simp only [S3, cur', rem', Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
              Finset.mem_image, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨hsK2, hnot1, hnot2⟩
              have hs' := (hK2_char s).mp hsK2
              have hsC := Finset.mem_filter.mp hs'.1
              refine ⟨hsC.1, fun P hP => ⟨?_, hsC.2 P hP⟩⟩
              intro hPP0; subst hPP0
              by_cases hQms : inl Qm ∈ s
              · apply hnot2
                have hP_er : inr P ∈ s.erase (inl Qm) := Finset.mem_erase.mpr ⟨by simp, hP⟩
                exact ⟨s.erase (inl Qm), ⟨(hK2_simp s hsK2).2.1 _ (Finset.erase_subset _ _) ⟨inr P, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _⟩, Finset.insert_erase hQms⟩
              · exact hnot1 ⟨hsK2, hP, hQms⟩
            · rintro ⟨hsD, hrem'⟩
              have hP0ns : inr P0 ∉ s := fun h => (hrem' P0 h).1 rfl
              have hsK2 : s ∈ K2 := (hK2_char s).mpr ⟨Finset.mem_filter.mpr ⟨hsD, fun P hP => (hrem' P hP).2⟩,
                fun h => absurd h hP0ns⟩
              refine ⟨hsK2, fun h => hP0ns h.2.1, ?_⟩
              rintro ⟨t, ⟨_, hP0t, _⟩, rfl⟩
              exact hP0ns (Finset.mem_insert_of_mem hP0t)
          rw [hset3] at hbatch3
          exact hbatch1.trans (hbatch2.trans hbatch3)
      have hrem'_card : rem'.card = k := by rw [Finset.card_erase_of_mem hP0rem, hk]; simp
      exact hstepP0.trans (ih rem' hrem'_card)

  have hM_eq_C : (DeltaM.filter fun s => ∀ q : C', inl q ∉ s) =
      (orderComplex (α := C)).image (image inr) := by
    ext s
    simp only [DeltaM, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsne, hcmp⟩, hnoL⟩
      let t := univ.filter fun P : C => inr P ∈ s
      have ht_eq : t.image inr = s := by
        ext z; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        cases z with
        | inl q => exact ⟨by rintro ⟨_, _, h⟩; simp at h, fun h => absurd h (hnoL q)⟩
        | inr P => simp
      have htne : t.Nonempty := by
        obtain ⟨z, hz⟩ := hsne; rw [← ht_eq] at hz
        obtain ⟨P, hP, _⟩ := Finset.mem_image.mp hz; exact ⟨P, hP⟩
      refine ⟨t, ⟨htne, fun a ha b hb => hcmp (inr a) (Finset.mem_filter.mp ha).2 (inr b) (Finset.mem_filter.mp hb).2⟩, ht_eq⟩
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨⟨htne.image _, fun x hx y hy => ?_⟩, fun q hq => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact htcmp a ha b hb
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hq; simp at h
  have hM_eq_C' : (DeltaM.filter fun s => ∀ P : C, inr P ∉ s) =
      (orderComplex (α := C')).image (image inl) := by
    ext s
    simp only [DeltaM, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsne, hcmp⟩, hnoR⟩
      let t := univ.filter fun q : C' => inl q ∈ s
      have ht_eq : t.image inl = s := by
        ext z; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        cases z with
        | inl q => simp
        | inr P => exact ⟨by rintro ⟨_, _, h⟩; simp at h, fun h => absurd h (hnoR P)⟩
      have htne : t.Nonempty := by
        obtain ⟨z, hz⟩ := hsne; rw [← ht_eq] at hz
        obtain ⟨q, hq, _⟩ := Finset.mem_image.mp hz; exact ⟨q, hq⟩
      refine ⟨t, ⟨htne, fun a ha b hb => hcmp (inl a) (Finset.mem_filter.mp ha).2 (inl b) (Finset.mem_filter.mp hb).2⟩, ht_eq⟩
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨⟨htne.image _, fun x hx y hy => ?_⟩, fun P hP => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact htcmp a ha b hb
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hP; simp at h
  have hOC_C_simp : IsSimpMap W (orderComplex (α := C)) FC := by
    intro s hs
    have hsM : s.image inr ∈ DeltaM := by
      have : s.image (inr : C → C' ⊕ C) ∈ (orderComplex (α := C)).image (image (inr : C → C' ⊕ C)) :=
        Finset.mem_image_of_mem _ hs
      rw [← hM_eq_C] at this
      exact (Finset.mem_filter.mp this).1
    have hsm := hDM_simp _ hsM
    simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨hs.1, fun t hts ht => ?_, ?_⟩
    · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩
    · have := hsm.2.2; rw [Finset.image_image] at this; exact this
  have hOC_C'_simp : IsSimpMap W (orderComplex (α := C')) FC' := by
    intro s hs
    have hsM : s.image inl ∈ DeltaM := by
      have : s.image (inl : C' → C' ⊕ C) ∈ (orderComplex (α := C')).image (image (inl : C' → C' ⊕ C)) :=
        Finset.mem_image_of_mem _ hs
      rw [← hM_eq_C'] at this
      exact (Finset.mem_filter.mp this).1
    have hsm := hDM_simp _ hsM
    simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨hs.1, fun t hts ht => ?_, ?_⟩
    · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩
    · have := hsm.2.2; rw [Finset.image_image] at this; exact this
  have h1 := hcol_to_C (Finset.univ : Finset C').card Finset.univ rfl
  have h2 := hcol_to_C' (Finset.univ : Finset C).card Finset.univ rfl
  have hfull1 : (DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ (Finset.univ : Finset C')) = DeltaM := by
    ext s; simp
  have hfull2 : (DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ (Finset.univ : Finset C)) = DeltaM := by
    ext s; simp
  rw [hfull1, hM_eq_C] at h1
  rw [hfull2, hM_eq_C'] at h2
  have hQC := QType_of_inj hW_dc hQ ⟨inr, Sum.inr_injective⟩ (orderComplex (α := C)) FC FM hOC_C_simp (fun _ => rfl)
  have hQC' := QType_of_inj hW_dc hQ ⟨inl, Sum.inl_injective⟩ (orderComplex (α := C')) FC' FM hOC_C'_simp (fun _ => rfl)
  exact hQC.trans (h1.symm.trans (h2.trans hQC'.symm))

end PosetSliceCollapse

section GeometricCellSlicing

private structure CellComplex (O : Type) [Fintype O] where
  cells : Finset (Set (O → ℝ))
  nonempty : ∀ P ∈ cells, P.Nonempty
  convex : ∀ P ∈ cells, Convex ℝ P
  sub_facet : ∀ P ∈ cells, ∃ a : O, P ⊆ {y : O → ℝ | y ∈ stdSimplex ℝ O ∧ y a = 0}
  cover : ∀ y : O → ℝ, y ∈ stdSimplex ℝ O → (∃ a, y a = 0) → ∃ P ∈ cells, y ∈ P
  inter_closed : ∀ P1 ∈ cells, ∀ P2 ∈ cells, (P1 ∩ P2).Nonempty → P1 ∩ P2 ∈ cells
  face_closed : ∀ P ∈ cells, ∀ ℓ : (O → ℝ) →ₗ[ℝ] ℝ,
    (∀ x ∈ P, 0 ≤ ℓ x) → (P ∩ {x | ℓ x = 0}).Nonempty → P ∩ {x | ℓ x = 0} ∈ cells

private def DefinableBy {O : Type} [Fintype O]
    (L : Finset ((O → ℝ) →ₗ[ℝ] ℝ)) (P : Set (O → ℝ)) : Prop :=
  ∃ (L0 Lp Lm : Finset ((O → ℝ) →ₗ[ℝ] ℝ)), L0 ⊆ L ∧ Lp ⊆ L ∧ Lm ⊆ L ∧
    P = {y : O → ℝ | (y ∈ stdSimplex ℝ O ∧ ∃ a, y a = 0) ∧
      (∀ h ∈ L0, h y = 0) ∧ (∀ h ∈ Lp, 0 ≤ h y) ∧ (∀ h ∈ Lm, h y ≤ 0)}

private def IsCut {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) (P : Set (O → ℝ)) : Prop :=
  (∃ x ∈ P, h x < 0) ∧ (∃ x ∈ P, 0 < h x)

private lemma not_isCut_iff {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) (P : Set (O → ℝ)) :
    ¬ IsCut h P ↔ (∀ x ∈ P, 0 ≤ h x) ∨ (∀ x ∈ P, h x ≤ 0) := by
  constructor
  · intro hc
    simp only [IsCut, not_and_or, not_exists, not_lt] at hc
    rcases hc with h1 | h2
    · exact Or.inl fun x hx => (h1 x).resolve_left (not_not.mpr hx)
    · exact Or.inr fun x hx => (h2 x).resolve_left (not_not.mpr hx)
  · rintro (h1 | h2) ⟨⟨xm, hxm, hhm⟩, ⟨xp, hxp, hhp⟩⟩
    · linarith [h1 xm hxm]
    · linarith [h2 xp hxp]

private lemma inter_zero_nonempty_of_isCut {O : Type} {h : (O → ℝ) →ₗ[ℝ] ℝ} {P : Set (O → ℝ)}
    (hconv : Convex ℝ P) (hcut : IsCut h P) :
    (P ∩ {x | h x = 0}).Nonempty := by
  obtain ⟨⟨xm, hxm, hhm⟩, ⟨xp, hxp, hhp⟩⟩ := hcut
  let d : ℝ := h xp - h xm
  have hd : 0 < d := by dsimp only [d]; linarith
  let t : ℝ := (-h xm) / d
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by dsimp only [d]; linarith)
  have h1mt : 0 ≤ 1 - t := by linarith
  refine ⟨(1 - t) • xm + t • xp, hconv hxm hxp h1mt ht0 (by ring), ?_⟩
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul]
  have htd : t * d = -h xm := div_mul_cancel₀ (-h xm) (ne_of_gt hd)
  dsimp only [d] at htd
  linarith

private lemma slice_zero_face_exists {O : Type} {h ℓ : (O → ℝ) →ₗ[ℝ] ℝ} {P : Set (O → ℝ)}
    (hconv : Convex ℝ P) (hcut : IsCut h P)
    (hℓ_nonneg : ∀ x ∈ P, h x = 0 → 0 ≤ ℓ x) :
    ∃ lam : ℝ, ∀ x ∈ P, 0 ≤ (ℓ + lam • h) x := by
  let Sp : Set ℝ := {r : ℝ | ∃ xp ∈ P, 0 < h xp ∧ r = -(ℓ xp) / h xp}
  have hSp_ne : Sp.Nonempty := by
    obtain ⟨xp, hxp, hhp⟩ := hcut.2
    exact ⟨-(ℓ xp) / h xp, xp, hxp, hhp, rfl⟩
  have hSp_ub : ∀ xm ∈ P, h xm < 0 → ∀ r ∈ Sp, r ≤ -(ℓ xm) / h xm := by
    intro xm hxm hhm r hr
    obtain ⟨xp, hxp, hhp, rfl⟩ := hr
    let d : ℝ := h xp - h xm
    have hd : 0 < d := by dsimp only [d]; linarith
    let t : ℝ := (-h xm) / d
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr (by dsimp only [d]; linarith)
    let z := (1 - t) • xm + t • xp
    have hzP : z ∈ P := hconv hxm hxp (by linarith) ht0 (by ring)
    have hhz : h z = 0 := by
      simp only [z, map_add, map_smul, smul_eq_mul]
      have htd : t * d = -h xm := div_mul_cancel₀ (-h xm) (ne_of_gt hd)
      dsimp only [d] at htd; linarith
    have hℓz : 0 ≤ ℓ z := hℓ_nonneg z hzP hhz
    simp only [z, map_add, map_smul, smul_eq_mul] at hℓz
    have h1mt : 1 - t = h xp / d := by
      dsimp only [t, d]; rw [sub_div' (ne_of_gt hd)]; ring
    rw [h1mt] at hℓz
    have hmul : 0 ≤ (h xp / d * ℓ xm + (-h xm) / d * ℓ xp) * d := mul_nonneg hℓz hd.le
    have hsim : (h xp / d * ℓ xm + (-h xm) / d * ℓ xp) * d = h xp * ℓ xm - h xm * ℓ xp := by
      field_simp [ne_of_gt hd]; ring
    rw [hsim] at hmul
    have heq_neg : -(ℓ xm) / h xm = ℓ xm / (-h xm) := by
      rw [neg_div, div_neg]
    rw [heq_neg, div_le_div_iff₀ hhp (by linarith)]
    linarith
  have hSp_bdd : BddAbove Sp := by
    obtain ⟨xm, hxm, hhm⟩ := hcut.1
    exact ⟨-(ℓ xm) / h xm, hSp_ub xm hxm hhm⟩
  refine ⟨sSup Sp, fun x hx => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · have hle : sSup Sp ≤ -(ℓ x) / h x := csSup_le hSp_ne (hSp_ub x hx hlt)
    have hmul := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ -h x by linarith)
    have hsim : -(ℓ x) / h x * -h x = ℓ x := by field_simp [ne_of_lt hlt]
    rw [hsim] at hmul
    linarith
  · rw [heq, mul_zero, add_zero]
    exact hℓ_nonneg x hx heq
  · have hmem : -(ℓ x) / h x ∈ Sp := ⟨x, hx, hgt, rfl⟩
    have hle : -(ℓ x) / h x ≤ sSup Sp := le_csSup hSp_bdd hmem
    have hmul := mul_le_mul_of_nonneg_right hle hgt.le
    rw [div_mul_cancel₀ _ (ne_of_gt hgt)] at hmul
    linarith

private lemma nonneg_on_whole_of_pos_zero {O : Type} {h ℓ : (O → ℝ) →ₗ[ℝ] ℝ} {P : Set (O → ℝ)}
    (hconv : Convex ℝ P) (hℓ_pos : ∀ x ∈ P, 0 ≤ h x → 0 ≤ ℓ x)
    {x0 : O → ℝ} (hx0 : x0 ∈ P) (hh0 : 0 < h x0) (hℓ0 : ℓ x0 = 0) :
    ∀ x ∈ P, 0 ≤ ℓ x := by
  intro x hx
  by_cases hhx : 0 ≤ h x
  · exact hℓ_pos x hx hhx
  · push Not at hhx
    let d : ℝ := h x0 - h x
    have hd : 0 < d := by dsimp only [d]; linarith
    let t : ℝ := (-h x) / d
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have h1mt : 0 < 1 - t := by
      dsimp only [t, d]; rw [sub_pos, div_lt_one hd]; linarith
    let z := (1 - t) • x + t • x0
    have hzP : z ∈ P := hconv hx hx0 h1mt.le ht0 (by ring)
    have hhz : h z = 0 := by
      simp only [z, map_add, map_smul, smul_eq_mul]
      have htd : t * d = -h x := div_mul_cancel₀ (-h x) (ne_of_gt hd)
      dsimp only [d] at htd; linarith
    have hℓz : 0 ≤ ℓ z := hℓ_pos z hzP hhz.ge
    simp only [z, map_add, map_smul, smul_eq_mul, hℓ0, mul_zero, add_zero] at hℓz
    exact nonneg_of_mul_nonneg_right hℓz h1mt

private noncomputable def sliceCells {O : Type} [Fintype O]
    (cells : Finset (Set (O → ℝ))) (h : (O → ℝ) →ₗ[ℝ] ℝ) : Finset (Set (O → ℝ)) := by
  classical
  exact cells.biUnion fun P =>
    if IsCut h P then
      {P ∩ {x | h x = 0}, P ∩ {x | h x ≤ 0}, P ∩ {x | 0 ≤ h x}}
    else
      {P}

private lemma mem_sliceCells {O : Type} [Fintype O]
    {cells : Finset (Set (O → ℝ))} {h : (O → ℝ) →ₗ[ℝ] ℝ} {Q : Set (O → ℝ)} :
    Q ∈ sliceCells cells h ↔
      ∃ P ∈ cells,
        (IsCut h P ∧ (Q = P ∩ {x | h x = 0} ∨ Q = P ∩ {x | h x ≤ 0} ∨ Q = P ∩ {x | 0 ≤ h x})) ∨
        (¬ IsCut h P ∧ Q = P) := by
  classical
  simp only [sliceCells, Finset.mem_biUnion]
  constructor
  · rintro ⟨P, hP, hQ⟩
    by_cases hc : IsCut h P
    · rw [if_pos hc] at hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      exact ⟨P, hP, Or.inl ⟨hc, hQ⟩⟩
    · rw [if_neg hc] at hQ
      exact ⟨P, hP, Or.inr ⟨hc, Finset.mem_singleton.mp hQ⟩⟩
  · rintro ⟨P, hP, ⟨hc, hQ⟩ | ⟨hc, rfl⟩⟩
    · refine ⟨P, hP, ?_⟩
      rw [if_pos hc]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hQ
    · refine ⟨Q, hP, ?_⟩
      rw [if_neg hc]
      exact Finset.mem_singleton_self Q

private lemma sliceCells_mem_of_inter_eq {O : Type} [Fintype O]
    (C : CellComplex O) (h : (O → ℝ) →ₗ[ℝ] ℝ) {P : Set (O → ℝ)} (hP : P ∈ C.cells) :
    ((P ∩ {x | h x = 0}).Nonempty → P ∩ {x | h x = 0} ∈ sliceCells C.cells h) ∧
    ((P ∩ {x | h x ≤ 0}).Nonempty → P ∩ {x | h x ≤ 0} ∈ sliceCells C.cells h) ∧
    ((P ∩ {x | 0 ≤ h x}).Nonempty → P ∩ {x | 0 ≤ h x} ∈ sliceCells C.cells h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    by_cases hc : IsCut h P
    · exact mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inl rfl⟩⟩
    · have hface : P ∩ {x | h x = 0} ∈ C.cells := by
        rcases (not_isCut_iff h P).mp hc with hge | hle
        · exact C.face_closed P hP h hge hne
        · have heq : P ∩ {x | (-h) x = 0} = P ∩ {x | h x = 0} := by ext x; simp
          rw [← heq]
          exact C.face_closed P hP (-h) (fun x hx => by simp [hle x hx]) (heq ▸ hne)
      refine mem_sliceCells.mpr ⟨P ∩ {x | h x = 0}, hface, Or.inr ⟨?_, rfl⟩⟩
      exact (not_isCut_iff h _).mpr (Or.inl fun x hx => le_of_eq hx.2.symm)
  · intro hne
    by_cases hc : IsCut h P
    · exact mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inr (Or.inl rfl)⟩⟩
    · rcases (not_isCut_iff h P).mp hc with hge | hle
      · have heq : P ∩ {x | h x ≤ 0} = P ∩ {x | h x = 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨fun ⟨hx, h1⟩ => ⟨hx, le_antisymm h1 (hge x hx)⟩, fun ⟨hx, h1⟩ => ⟨hx, h1.le⟩⟩
        rw [heq]
        have hface : P ∩ {x | h x = 0} ∈ C.cells := C.face_closed P hP h hge (heq ▸ hne)
        refine mem_sliceCells.mpr ⟨P ∩ {x | h x = 0}, hface, Or.inr ⟨?_, rfl⟩⟩
        exact (not_isCut_iff h _).mpr (Or.inl fun x hx => le_of_eq hx.2.symm)
      · have heq : P ∩ {x | h x ≤ 0} = P := Set.inter_eq_left.mpr hle
        rw [heq]
        exact mem_sliceCells.mpr ⟨P, hP, Or.inr ⟨hc, rfl⟩⟩
  · intro hne
    by_cases hc : IsCut h P
    · exact mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inr (Or.inr rfl)⟩⟩
    · rcases (not_isCut_iff h P).mp hc with hge | hle
      · have heq : P ∩ {x | 0 ≤ h x} = P := Set.inter_eq_left.mpr hge
        rw [heq]
        exact mem_sliceCells.mpr ⟨P, hP, Or.inr ⟨hc, rfl⟩⟩
      · have heq : P ∩ {x | 0 ≤ h x} = P ∩ {x | (-h) x = 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, LinearMap.neg_apply, neg_eq_zero]
          exact ⟨fun ⟨hx, h1⟩ => ⟨hx, le_antisymm (hle x hx) h1⟩, fun ⟨hx, h1⟩ => ⟨hx, h1.ge⟩⟩
        rw [heq]
        have hface : P ∩ {x | (-h) x = 0} ∈ C.cells :=
          C.face_closed P hP (-h) (fun x hx => by simp [hle x hx]) (heq ▸ hne)
        refine mem_sliceCells.mpr ⟨P ∩ {x | (-h) x = 0}, hface, Or.inr ⟨?_, rfl⟩⟩
        refine (not_isCut_iff h _).mpr (Or.inl fun x hx => ?_)
        have h0 : -h x = 0 := hx.2
        linarith

private lemma convex_halfspace_le {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) :
    Convex ℝ {x : O → ℝ | h x ≤ 0} := by
  intro x hx y hy a b ha hb _
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  nlinarith

private lemma convex_halfspace_ge {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) :
    Convex ℝ {x : O → ℝ | 0 ≤ h x} := by
  intro x hx y hy a b ha hb _
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  nlinarith

private lemma convex_hyperplane {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) :
    Convex ℝ {x : O → ℝ | h x = 0} := by
  intro x hx y hy a b _ _ _
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]; ring

private noncomputable def sliceCellComplex {O : Type} [Fintype O]
    (C : CellComplex O) (h : (O → ℝ) →ₗ[ℝ] ℝ) : CellComplex O where
  cells := sliceCells C.cells h
  nonempty := by
    intro Q hQ
    obtain ⟨P, hP, ⟨hc, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
    · exact inter_zero_nonempty_of_isCut (C.convex P hP) hc
    · obtain ⟨x, hx, hh⟩ := hc.1; exact ⟨x, hx, hh.le⟩
    · obtain ⟨x, hx, hh⟩ := hc.2; exact ⟨x, hx, hh.le⟩
    · exact C.nonempty Q hP
  convex := by
    intro Q hQ
    obtain ⟨P, hP, ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
    · exact (C.convex P hP).inter (convex_hyperplane h)
    · exact (C.convex P hP).inter (convex_halfspace_le h)
    · exact (C.convex P hP).inter (convex_halfspace_ge h)
    · exact C.convex Q hP
  sub_facet := by
    intro Q hQ
    obtain ⟨P, hP, ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
    · obtain ⟨a, ha⟩ := C.sub_facet P hP; exact ⟨a, Set.inter_subset_left.trans ha⟩
    · obtain ⟨a, ha⟩ := C.sub_facet P hP; exact ⟨a, Set.inter_subset_left.trans ha⟩
    · obtain ⟨a, ha⟩ := C.sub_facet P hP; exact ⟨a, Set.inter_subset_left.trans ha⟩
    · exact C.sub_facet Q hP
  cover := by
    intro y hy ha
    obtain ⟨P, hP, hyP⟩ := C.cover y hy ha
    by_cases hc : IsCut h P
    · by_cases hge : 0 ≤ h y
      · exact ⟨P ∩ {x | 0 ≤ h x}, mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inr (Or.inr rfl)⟩⟩, hyP, hge⟩
      · exact ⟨P ∩ {x | h x ≤ 0}, mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inr (Or.inl rfl)⟩⟩, hyP, le_of_not_ge hge⟩
    · exact ⟨P, mem_sliceCells.mpr ⟨P, hP, Or.inr ⟨hc, rfl⟩⟩, hyP⟩
  inter_closed := by
    intro Q1 hQ1 Q2 hQ2 hne
    have hrep3 : ∀ Q ∈ sliceCells C.cells h, ∃ P ∈ C.cells,
        Q = P ∩ {x | h x = 0} ∨ Q = P ∩ {x | h x ≤ 0} ∨ Q = P ∩ {x | 0 ≤ h x} := by
      intro Q hQ
      obtain ⟨P, hP, ⟨_, h1 | h2 | h3⟩ | ⟨hc, rfl⟩⟩ := mem_sliceCells.mp hQ
      · exact ⟨P, hP, Or.inl h1⟩
      · exact ⟨P, hP, Or.inr (Or.inl h2)⟩
      · exact ⟨P, hP, Or.inr (Or.inr h3)⟩
      · rcases (not_isCut_iff h Q).mp hc with hge | hle
        · exact ⟨Q, hP, Or.inr (Or.inr (Set.inter_eq_left.mpr hge).symm)⟩
        · exact ⟨Q, hP, Or.inr (Or.inl (Set.inter_eq_left.mpr hle).symm)⟩
    obtain ⟨A1, hA1, h1⟩ := hrep3 Q1 hQ1
    obtain ⟨A2, hA2, h2⟩ := hrep3 Q2 hQ2
    have hA1sub : Q1 ⊆ A1 := by rcases h1 with rfl | rfl | rfl <;> exact Set.inter_subset_left
    have hA2sub : Q2 ⊆ A2 := by rcases h2 with rfl | rfl | rfl <;> exact Set.inter_subset_left
    have hA12 : A1 ∩ A2 ∈ C.cells := C.inter_closed A1 hA1 A2 hA2 (hne.mono (Set.inter_subset_inter hA1sub hA2sub))
    have hm := sliceCells_mem_of_inter_eq C h hA12
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · have heq : (A1 ∩ {x | h x = 0}) ∩ (A2 ∩ {x | h x = 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff]; tauto
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | h x = 0}) ∩ (A2 ∩ {x | h x ≤ 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨⟨a,b⟩,⟨c,_⟩⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,⟨c,b.le⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | h x = 0}) ∩ (A2 ∩ {x | 0 ≤ h x}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨⟨a,b⟩,⟨c,_⟩⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,⟨c,b.ge⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | h x ≤ 0}) ∩ (A2 ∩ {x | h x = 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨⟨a,_⟩,⟨c,b⟩⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b.le⟩,⟨c,b⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | h x ≤ 0}) ∩ (A2 ∩ {x | h x ≤ 0}) = (A1 ∩ A2) ∩ {x | h x ≤ 0} := by
        ext x; simp only [Set.mem_inter_iff]; tauto
      rw [heq] at hne ⊢; exact hm.2.1 hne
    · have heq : (A1 ∩ {x | h x ≤ 0}) ∩ (A2 ∩ {x | 0 ≤ h x}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨a,c⟩, le_antisymm b d⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b.le⟩,⟨c,b.ge⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | 0 ≤ h x}) ∩ (A2 ∩ {x | h x = 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨⟨a,_⟩,⟨c,b⟩⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b.ge⟩,⟨c,b⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | 0 ≤ h x}) ∩ (A2 ∩ {x | h x ≤ 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨a,c⟩, le_antisymm d b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b.ge⟩,⟨c,b.le⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | 0 ≤ h x}) ∩ (A2 ∩ {x | 0 ≤ h x}) = (A1 ∩ A2) ∩ {x | 0 ≤ h x} := by
        ext x; simp only [Set.mem_inter_iff]; tauto
      rw [heq] at hne ⊢; exact hm.2.2 hne
  face_closed := by
    intro Q hQ ℓ hℓ_nn hne
    have hzero_case : ∀ P ∈ C.cells, IsCut h P →
        (∀ x ∈ P ∩ {x | h x = 0}, 0 ≤ ℓ x) → ((P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0}).Nonempty →
        (P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0} ∈ sliceCells C.cells h := by
      intro P hP hc hnn hne0
      obtain ⟨lam, hlam⟩ := slice_zero_face_exists (C.convex P hP) hc (fun x hx hh => hnn x ⟨hx, hh⟩)
      have heq : (P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0} = (P ∩ {x | (ℓ + lam • h) x = 0}) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        constructor
        · rintro ⟨⟨hx, hh⟩, hℓ⟩; exact ⟨⟨hx, by rw [hℓ, hh]; ring⟩, hh⟩
        · rintro ⟨⟨hx, hsum⟩, hh⟩; exact ⟨⟨hx, hh⟩, by rw [hh, mul_zero, add_zero] at hsum; exact hsum⟩
      rw [heq] at hne0 ⊢
      have hFne : (P ∩ {x | (ℓ + lam • h) x = 0}).Nonempty := hne0.mono Set.inter_subset_left
      have hF : P ∩ {x | (ℓ + lam • h) x = 0} ∈ C.cells := C.face_closed P hP (ℓ + lam • h) hlam hFne
      exact (sliceCells_mem_of_inter_eq C h hF).1 hne0
    obtain ⟨P, hP, ⟨hc, rfl | rfl | rfl⟩ | ⟨hnc, rfl⟩⟩ := mem_sliceCells.mp hQ
    · exact hzero_case P hP hc hℓ_nn hne
    ·
      by_cases hex : ∃ x0 ∈ P, h x0 < 0 ∧ ℓ x0 = 0
      · obtain ⟨x0, hx0, hh0, hℓ0⟩ := hex
        have hℓ_all : ∀ x ∈ P, 0 ≤ ℓ x :=
          nonneg_on_whole_of_pos_zero (h := -h) (C.convex P hP)
            (fun x hx hh => hℓ_nn x ⟨hx, by change h x ≤ 0; simp only [LinearMap.neg_apply] at hh; linarith⟩)
            hx0 (by simp only [LinearMap.neg_apply]; linarith) hℓ0
        have heq : (P ∩ {x | h x ≤ 0}) ∩ {x | ℓ x = 0} = (P ∩ {x | ℓ x = 0}) ∩ {x | h x ≤ 0} := by
          ext x; simp; tauto
        rw [heq] at hne ⊢
        have hF : P ∩ {x | ℓ x = 0} ∈ C.cells := C.face_closed P hP ℓ hℓ_all (hne.mono Set.inter_subset_left)
        exact (sliceCells_mem_of_inter_eq C h hF).2.1 hne
      · push Not at hex
        have heq : (P ∩ {x | h x ≤ 0}) ∩ {x | ℓ x = 0} = (P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨hx, hle⟩, hℓ0⟩
            refine ⟨⟨hx, ?_⟩, hℓ0⟩
            rcases eq_or_lt_of_le hle with h0 | hlt
            · exact h0
            · exact absurd hℓ0 (hex x hx hlt)
          · rintro ⟨⟨hx, h0⟩, hℓ0⟩; exact ⟨⟨hx, h0.le⟩, hℓ0⟩
        rw [heq] at hne ⊢
        exact hzero_case P hP hc (fun x hx => hℓ_nn x ⟨hx.1, hx.2.le⟩) hne
    ·
      by_cases hex : ∃ x0 ∈ P, 0 < h x0 ∧ ℓ x0 = 0
      · obtain ⟨x0, hx0, hh0, hℓ0⟩ := hex
        have hℓ_all : ∀ x ∈ P, 0 ≤ ℓ x :=
          nonneg_on_whole_of_pos_zero (h := h) (C.convex P hP)
            (fun x hx hh => hℓ_nn x ⟨hx, hh⟩) hx0 hh0 hℓ0
        have heq : (P ∩ {x | 0 ≤ h x}) ∩ {x | ℓ x = 0} = (P ∩ {x | ℓ x = 0}) ∩ {x | 0 ≤ h x} := by
          ext x; simp; tauto
        rw [heq] at hne ⊢
        have hF : P ∩ {x | ℓ x = 0} ∈ C.cells := C.face_closed P hP ℓ hℓ_all (hne.mono Set.inter_subset_left)
        exact (sliceCells_mem_of_inter_eq C h hF).2.2 hne
      · push Not at hex
        have heq : (P ∩ {x | 0 ≤ h x}) ∩ {x | ℓ x = 0} = (P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨hx, hge⟩, hℓ0⟩
            refine ⟨⟨hx, ?_⟩, hℓ0⟩
            rcases eq_or_lt_of_le hge with h0 | hlt
            · exact h0.symm
            · exact absurd hℓ0 (hex x hx hlt)
          · rintro ⟨⟨hx, h0⟩, hℓ0⟩; exact ⟨⟨hx, h0.ge⟩, hℓ0⟩
        rw [heq] at hne ⊢
        exact hzero_case P hP hc (fun x hx => hℓ_nn x ⟨hx.1, hx.2.ge⟩) hne
    ·
      have hF : Q ∩ {x | ℓ x = 0} ∈ C.cells := C.face_closed Q hP ℓ hℓ_nn hne
      refine mem_sliceCells.mpr ⟨Q ∩ {x | ℓ x = 0}, hF, Or.inr ⟨?_, rfl⟩⟩
      rcases (not_isCut_iff h Q).mp hnc with hge | hle
      · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hge x hx.1)
      · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hle x hx.1)

private lemma inter_finset_mem_cells {O : Type} [Fintype O] (C : CellComplex O)
    (S : Finset (Set (O → ℝ))) (hSsub : S ⊆ C.cells) (hSne : S.Nonempty)
    (hne : (⋂ P ∈ S, P).Nonempty) :
    (⋂ P ∈ S, P) ∈ C.cells := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hSne)
  | insert A T hAT ih =>
    by_cases hT : T.Nonempty
    · have hA : A ∈ C.cells := hSsub (Finset.mem_insert_self _ _)
      have hTsub : T ⊆ C.cells := fun P hP => hSsub (Finset.mem_insert_of_mem hP)
      have heq : (⋂ P ∈ insert A T, P) = A ∩ (⋂ P ∈ T, P) := by ext x; simp
      rw [heq] at hne ⊢
      have hTmem : (⋂ P ∈ T, P) ∈ C.cells := ih hTsub hT (hne.mono Set.inter_subset_right)
      exact C.inter_closed A hA _ hTmem hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      simpa using hSsub (Finset.mem_insert_self A ∅)

private lemma sliceCellComplex_Q {n r : ℕ} {j : Fin r}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → Option (Fin r × Fin (n + 1))) → Prop}
    (hQ : QClosed (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) Q)
    (C : CellComplex (Option (Fin (n + 1))))
    (h : (Option (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ)
    (Fcell : Set (Option (Fin (n + 1)) → ℝ) → Option (Fin r × Fin (n + 1)))
    (hFcell : ∀ P : Set (Option (Fin (n + 1)) → ℝ), ∀ a0 : Option (Fin (n + 1)),
      P.Nonempty → P ⊆ {y | y ∈ stdSimplex ℝ _ ∧ y a0 = 0} →
      Fcell P ∈ ((univ.erase a0).image fun | none => (none : Option (Fin r × Fin (n + 1))) | some k => some (j, k))) :
    let W := univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    let C' := sliceCellComplex C h
    letI : DecidableEq (Set (Option (Fin (n + 1)) → ℝ)) := Classical.decEq _
    QType Q (orderComplex (α := {P : Set (Option (Fin (n + 1)) → ℝ) // P ∈ C.cells})) (fun P => Fcell P.1) ↔
    QType Q (orderComplex (α := {P : Set (Option (Fin (n + 1)) → ℝ) // P ∈ C'.cells})) (fun P => Fcell P.1) := by
  classical
  intro W C'
  let O := Option (Fin (n + 1))
  let V := Option (Fin r × Fin (n + 1))
  have hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W := by
    intro s hs t hts ht
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨ht, (Finset.card_le_card hts).trans hs.2.1, fun a b ha hb => hs.2.2 a b (hts ha) (hts hb)⟩

  have hAbove_ne : ∀ q : {Q : Set (O → ℝ) // Q ∈ C'.cells}, (C.cells.filter fun P => q.1 ⊆ P).Nonempty := by
    intro q
    obtain ⟨P, hP, ⟨_, h1 | h2 | h3⟩ | ⟨_, h4⟩⟩ := mem_sliceCells.mp q.2
    · exact ⟨P, Finset.mem_filter.mpr ⟨hP, h1 ▸ Set.inter_subset_left⟩⟩
    · exact ⟨P, Finset.mem_filter.mpr ⟨hP, h2 ▸ Set.inter_subset_left⟩⟩
    · exact ⟨P, Finset.mem_filter.mpr ⟨hP, h3 ▸ Set.inter_subset_left⟩⟩
    · exact ⟨P, Finset.mem_filter.mpr ⟨hP, h4 ▸ subset_rfl⟩⟩
  let π_val (q : {Q : Set (O → ℝ) // Q ∈ C'.cells}) : Set (O → ℝ) :=
    ⋂ P ∈ C.cells.filter (fun P => q.1 ⊆ P), P
  have hq_sub_π : ∀ q, q.1 ⊆ π_val q := by
    intro q x hx
    simp only [π_val, Set.mem_iInter, Finset.mem_filter]
    intro P hP; exact hP.2 hx
  have hπ_mem : ∀ q, π_val q ∈ C.cells := by
    intro q
    exact inter_finset_mem_cells C _ (Finset.filter_subset _ _) (hAbove_ne q)
      ((C'.nonempty q.1 q.2).mono (hq_sub_π q))
  let π : {Q : Set (O → ℝ) // Q ∈ C'.cells} → {P : Set (O → ℝ) // P ∈ C.cells} :=
    fun q => ⟨π_val q, hπ_mem q⟩
  have hπ_le_iff : ∀ q P, π q ≤ P ↔ q.1 ⊆ P.1 := by
    intro q P
    constructor
    · intro hle; exact (hq_sub_π q).trans hle
    · intro hsub x hx
      simp only [π, π_val, Set.mem_iInter, Finset.mem_filter] at hx
      exact hx P.1 ⟨P.2, hsub⟩
  have hπ_mono : Monotone π := fun q1 q2 hle =>
    (hπ_le_iff q1 (π q2)).mpr (Set.Subset.trans hle (hq_sub_π q2))

  refine poset_slice_Q hW_dc hQ π hπ_mono (fun q => Fcell q.1) (fun P => Fcell P.1) ?_ ?_
  ·
    intro s hsne hcmp
    let setOf : ({Q : Set (O → ℝ) // Q ∈ C'.cells} ⊕ {P : Set (O → ℝ) // P ∈ C.cells}) → Set (O → ℝ) :=
      Sum.elim Subtype.val Subtype.val
    have hle_set : ∀ x ∈ s, ∀ y ∈ s, setOf x ⊆ setOf y ∨ setOf y ⊆ setOf x := by
      intro x hx y hy
      rcases hcmp x hx y hy with ⟨a, b, rfl, rfl, h1 | h2⟩ | ⟨a, b, rfl, rfl, h1 | h2⟩ |
        ⟨a, b, rfl, rfl, h1⟩ | ⟨a, b, rfl, rfl, h1⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inl ((hπ_le_iff a b).mp h1)
      · exact Or.inr ((hπ_le_iff a b).mp h1)

    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s
      (fun x => (s.filter fun y => setOf y ⊆ setOf x).card) hsne
    have hall_sub : ∀ y ∈ s, setOf y ⊆ setOf xmax := by
      intro y hy
      rcases hle_set y hy xmax hxmax with hle | hge
      · exact hle
      · by_contra hnot
        have hsub : s.filter (fun z => setOf z ⊆ setOf xmax) ⊂ s.filter (fun z => setOf z ⊆ setOf y) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · have hz' := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.trans hge⟩
          · have : y ∈ s.filter (fun z => setOf z ⊆ setOf xmax) := heq ▸ Finset.mem_filter.mpr ⟨hy, subset_rfl⟩
            exact hnot (Finset.mem_filter.mp this).2
        have hlt := Finset.card_lt_card hsub
        have := hmax y hy
        omega
    have hfac : ∃ a0 : O, setOf xmax ⊆ {y | y ∈ stdSimplex ℝ O ∧ y a0 = 0} := by
      cases xmax with
      | inl q => exact C'.sub_facet q.1 q.2
      | inr P => exact C.sub_facet P.1 P.2
    obtain ⟨a0, ha0⟩ := hfac
    let f0_O : O → V := fun | none => none | some k => some (j, k)
    have hfacW : (univ.erase a0).image f0_O ∈ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_er : (univ.erase a0).card = n + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        omega
      refine ⟨(Finset.card_pos.mp (by omega)).image _, Finset.card_image_le.trans (by omega), fun a b ha hb => ?_⟩
      obtain ⟨o1, _, ho1⟩ := Finset.mem_image.mp ha
      obtain ⟨o2, _, ho2⟩ := Finset.mem_image.mp hb
      cases o1 <;> cases o2 <;> simp [f0_O] at ho1 ho2
      rw [← ho1, ← ho2]
    refine hW_dc _ hfacW _ ?_ (hsne.image _)
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hyne : (setOf y).Nonempty := by
      cases y with
      | inl q => exact C'.nonempty q.1 q.2
      | inr P => exact C.nonempty P.1 P.2
    have hysub : setOf y ⊆ {z | z ∈ stdSimplex ℝ O ∧ z a0 = 0} := (hall_sub y hy).trans ha0
    cases y with
    | inl q => exact hFcell q.1 a0 hyne hysub
    | inr P => exact hFcell P.1 a0 hyne hysub
  ·
    intro P
    by_cases hc : IsCut h P.1
    · right
      have h0mem : P.1 ∩ {x | h x = 0} ∈ C'.cells := mem_sliceCells.mpr ⟨P.1, P.2, Or.inl ⟨hc, Or.inl rfl⟩⟩
      have hmmem : P.1 ∩ {x | h x ≤ 0} ∈ C'.cells := mem_sliceCells.mpr ⟨P.1, P.2, Or.inl ⟨hc, Or.inr (Or.inl rfl)⟩⟩
      have hpmem : P.1 ∩ {x | 0 ≤ h x} ∈ C'.cells := mem_sliceCells.mpr ⟨P.1, P.2, Or.inl ⟨hc, Or.inr (Or.inr rfl)⟩⟩
      let Q0 : {Q : Set (O → ℝ) // Q ∈ C'.cells} := ⟨P.1 ∩ {x | h x = 0}, h0mem⟩
      let Qm : {Q : Set (O → ℝ) // Q ∈ C'.cells} := ⟨P.1 ∩ {x | h x ≤ 0}, hmmem⟩
      let Qp : {Q : Set (O → ℝ) // Q ∈ C'.cells} := ⟨P.1 ∩ {x | 0 ≤ h x}, hpmem⟩
      refine ⟨Q0, Qm, Qp, (hπ_le_iff Q0 P).mpr Set.inter_subset_left,
        (hπ_le_iff Qm P).mpr Set.inter_subset_left, (hπ_le_iff Qp P).mpr Set.inter_subset_left,
        ?_, ?_, ?_, ?_, ?_⟩
      · refine lt_of_le_of_ne (fun x hx => ⟨hx.1, hx.2.le⟩) fun heq => ?_
        obtain ⟨xm, hxm, hhm⟩ := hc.1
        have hmem : xm ∈ Q0.1 := (congrArg Subtype.val heq) ▸ ⟨hxm, hhm.le⟩
        have h0 : h xm = 0 := hmem.2
        linarith
      · refine lt_of_le_of_ne (fun x hx => ⟨hx.1, hx.2.ge⟩) fun heq => ?_
        obtain ⟨xp, hxp, hhp⟩ := hc.2
        have hmem : xp ∈ Q0.1 := (congrArg Subtype.val heq) ▸ ⟨hxp, hhp.le⟩
        have h0 : h xp = 0 := hmem.2
        linarith
      · intro hle
        obtain ⟨xp, hxp, hhp⟩ := hc.2
        have hmem : xp ∈ Qm.1 := hle ⟨hxp, hhp.le⟩
        have h0 : h xp ≤ 0 := hmem.2
        linarith
      · intro q hqle
        have hqsub : q.1 ⊆ P.1 := (hπ_le_iff q P).mp hqle
        have hsign : (∀ x ∈ q.1, h x ≤ 0) ∨ (∀ x ∈ q.1, 0 ≤ h x) := by
          obtain ⟨A, _, ⟨_, h1 | h2 | h3⟩ | ⟨hnc, h4⟩⟩ := mem_sliceCells.mp q.2
          · rw [h1]; exact Or.inl fun x hx => hx.2.le
          · rw [h2]; exact Or.inl fun x hx => hx.2
          · rw [h3]; exact Or.inr fun x hx => hx.2
          · rw [h4]; exact ((not_isCut_iff h A).mp hnc).symm
        rcases hsign with hle | hge
        · exact Or.inl fun x hx => ⟨hqsub hx, hle x hx⟩
        · exact Or.inr fun x hx => ⟨hqsub hx, hge x hx⟩
      · intro q _ hqm hqp x hx
        exact ⟨(hqm hx).1, le_antisymm (hqm hx).2 (hqp hx).2⟩
    · left
      have hPmem : P.1 ∈ C'.cells := mem_sliceCells.mpr ⟨P.1, P.2, Or.inr ⟨hc, rfl⟩⟩
      exact ⟨⟨P.1, hPmem⟩, (hπ_le_iff ⟨P.1, hPmem⟩ P).mpr subset_rfl, fun q hq => (hπ_le_iff q P).mp hq⟩

private noncomputable def sliceList {O : Type} [Fintype O]
    (C : CellComplex O) : List ((O → ℝ) →ₗ[ℝ] ℝ) → CellComplex O
  | [] => C
  | h :: hs => sliceList (sliceCellComplex C h) hs

private lemma sliceList_definable {O : Type} [Fintype O]
    (L : Finset ((O → ℝ) →ₗ[ℝ] ℝ)) :
    ∀ (hs : List ((O → ℝ) →ₗ[ℝ] ℝ)), (∀ h ∈ hs, h ∈ L) →
    ∀ (C : CellComplex O), (∀ P ∈ C.cells, DefinableBy L P) →
    ∀ P ∈ (sliceList C hs).cells, DefinableBy L P := by
  intro hs
  induction hs with
  | nil => intro _ C hC; exact hC
  | cons h hs ih =>
    classical
    intro hmem C hC
    refine ih (fun h' hh' => hmem h' (List.mem_cons_of_mem h hh')) (sliceCellComplex C h) ?_
    intro Q hQ
    have hhL : h ∈ L := hmem h List.mem_cons_self
    obtain ⟨P, hP, ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
    · obtain ⟨L0, Lp, Lm, h0, hp, hm, hPeq⟩ := hC P hP
      refine ⟨insert h L0, Lp, Lm, Finset.insert_subset hhL h0, hp, hm, ?_⟩
      ext y; rw [hPeq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    · obtain ⟨L0, Lp, Lm, h0, hp, hm, hPeq⟩ := hC P hP
      refine ⟨L0, Lp, insert h Lm, h0, hp, Finset.insert_subset hhL hm, ?_⟩
      ext y; rw [hPeq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    · obtain ⟨L0, Lp, Lm, h0, hp, hm, hPeq⟩ := hC P hP
      refine ⟨L0, insert h Lp, Lm, h0, Finset.insert_subset hhL hp, hm, ?_⟩
      ext y; rw [hPeq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    · exact hC Q hP

private lemma sliceList_not_cut {O : Type} [Fintype O] :
    ∀ (hs : List ((O → ℝ) →ₗ[ℝ] ℝ)) (C : CellComplex O) (h : (O → ℝ) →ₗ[ℝ] ℝ),
      (h ∈ hs ∨ ∀ P ∈ C.cells, ¬ IsCut h P) →
      ∀ P ∈ (sliceList C hs).cells, ¬ IsCut h P := by
  intro hs
  induction hs with
  | nil =>
    intro C h hh
    rcases hh with hmem | hall
    · simp at hmem
    · exact hall
  | cons h0 hs ih =>
    intro C h hh
    refine ih (sliceCellComplex C h0) h ?_
    rcases hh with hmem | hall
    · rcases List.mem_cons.mp hmem with rfl | htail
      · right
        intro Q hQ
        obtain ⟨P, _, ⟨_, rfl | rfl | rfl⟩ | ⟨hnc, rfl⟩⟩ := mem_sliceCells.mp hQ
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hx.2.ge)
        · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hx.2)
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hx.2)
        · exact hnc
      · exact Or.inl htail
    · right
      intro Q hQ
      obtain ⟨P, hP, ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
      · rcases (not_isCut_iff h P).mp (hall P hP) with hge | hle
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hge x hx.1)
        · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hle x hx.1)
      · rcases (not_isCut_iff h P).mp (hall P hP) with hge | hle
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hge x hx.1)
        · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hle x hx.1)
      · rcases (not_isCut_iff h P).mp (hall P hP) with hge | hle
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hge x hx.1)
        · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hle x hx.1)
      · exact hall Q hP

private lemma sliceList_Q {n r : ℕ} {j : Fin r}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → Option (Fin r × Fin (n + 1))) → Prop}
    (hQ : QClosed (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) Q)
    (Fcell : Set (Option (Fin (n + 1)) → ℝ) → Option (Fin r × Fin (n + 1)))
    (hFcell : ∀ P : Set (Option (Fin (n + 1)) → ℝ), ∀ a0 : Option (Fin (n + 1)),
      P.Nonempty → P ⊆ {y | y ∈ stdSimplex ℝ _ ∧ y a0 = 0} →
      Fcell P ∈ ((univ.erase a0).image fun | none => (none : Option (Fin r × Fin (n + 1))) | some k => some (j, k))) :
    ∀ (hs : List ((Option (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ)) (C : CellComplex (Option (Fin (n + 1)))),
      letI : DecidableEq (Set (Option (Fin (n + 1)) → ℝ)) := Classical.decEq _
      QType Q (orderComplex (α := {P : Set (Option (Fin (n + 1)) → ℝ) // P ∈ C.cells})) (fun P => Fcell P.1) ↔
      QType Q (orderComplex (α := {P : Set (Option (Fin (n + 1)) → ℝ) // P ∈ (sliceList C hs).cells})) (fun P => Fcell P.1) := by
  intro hs
  induction hs with
  | nil => intro C; exact Iff.rfl
  | cons h hs ih =>
    intro C
    exact (sliceCellComplex_Q hQ C h Fcell hFcell).trans (ih (sliceCellComplex C h))

private lemma exists_generic_point {O : Type} [Fintype O]
    (L : Finset ((O → ℝ) →ₗ[ℝ] ℝ)) {P : Set (O → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hnc : ∀ h ∈ L, ¬ IsCut h P) :
    ∃ x0 ∈ P, ∀ h ∈ L, h x0 = 0 → ∀ y ∈ P, h y = 0 := by
  classical
  by_cases hL : L.Nonempty
  · choose y0 hy0 using hne
    let pick (h : (O → ℝ) →ₗ[ℝ] ℝ) : O → ℝ :=
      if hex : ∃ y ∈ P, h y ≠ 0 then Classical.choose hex else y0
    have hpickP : ∀ h : (O → ℝ) →ₗ[ℝ] ℝ, pick h ∈ P := by
      intro h; dsimp only [pick]; split_ifs with hex
      · exact (Classical.choose_spec hex).1
      · exact hy0
    have hpick_ne : ∀ h : (O → ℝ) →ₗ[ℝ] ℝ, (∃ y ∈ P, h y ≠ 0) → h (pick h) ≠ 0 := by
      intro h hex; dsimp only [pick]; rw [dif_pos hex]; exact (Classical.choose_spec hex).2
    let w : ((O → ℝ) →ₗ[ℝ] ℝ) → ℝ := fun _ => (L.card : ℝ)⁻¹
    have hLpos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
    have hw_nn : ∀ h ∈ L, 0 ≤ w h := fun _ _ => inv_nonneg.mpr hLpos.le
    have hw_sum : ∑ h ∈ L, w h = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hLpos)]
    let x0 : O → ℝ := ∑ h ∈ L, w h • pick h
    refine ⟨x0, hconv.sum_mem hw_nn hw_sum (fun h _ => hpickP h), fun h hhL hx0 y hyP => ?_⟩
    by_contra hne_y
    have hex : ∃ z ∈ P, h z ≠ 0 := ⟨y, hyP, hne_y⟩
    have hne_p : h (pick h) ≠ 0 := hpick_ne h hex
    have hx0_eq : h x0 = (L.card : ℝ)⁻¹ * ∑ h' ∈ L, h (pick h') := by
      simp only [x0, map_sum, map_smul, smul_eq_mul, w, ← Finset.mul_sum]
    rw [hx0_eq] at hx0
    have hsum0 : ∑ h' ∈ L, h (pick h') = 0 := (mul_eq_zero.mp hx0).resolve_left (inv_ne_zero (ne_of_gt hLpos))
    rcases (not_isCut_iff h P).mp (hnc h hhL) with hge | hle
    · have hterm_nn : ∀ h' ∈ L, 0 ≤ h (pick h') := fun h' _ => hge (pick h') (hpickP h')
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 h hhL
      exact hne_p hterm0
    · have hterm_nn : ∀ h' ∈ L, 0 ≤ -h (pick h') := fun h' _ => neg_nonneg.mpr (hle (pick h') (hpickP h'))
      have hsum0' : ∑ h' ∈ L, -h (pick h') = 0 := by rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0' h hhL
      exact hne_p (neg_eq_zero.mp hterm0)
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    subst hL
    obtain ⟨x0, hx0⟩ := hne
    exact ⟨x0, hx0, by simp⟩

private lemma cells_eq_of_sliced {O : Type} [Fintype O]
    (L : Finset ((O → ℝ) →ₗ[ℝ] ℝ)) (C1 C2 : CellComplex O)
    (hdef1 : ∀ P ∈ C1.cells, DefinableBy L P)
    (hdef2 : ∀ P ∈ C2.cells, DefinableBy L P)
    (hnc1 : ∀ P ∈ C1.cells, ∀ h ∈ L, ¬ IsCut h P)
    (hnc2 : ∀ P ∈ C2.cells, ∀ h ∈ L, ¬ IsCut h P) :
    C1.cells = C2.cells := by
  classical
  let signCell (x : O → ℝ) : Set (O → ℝ) :=
    {y : O → ℝ | (y ∈ stdSimplex ℝ O ∧ ∃ a, y a = 0) ∧
      ∀ h ∈ L, (0 < h x → 0 ≤ h y) ∧ (h x < 0 → h y ≤ 0) ∧ (h x = 0 → h y = 0)}
  have hsub_of_mem : ∀ (C : CellComplex O), (∀ P ∈ C.cells, DefinableBy L P) →
      ∀ P ∈ C.cells, ∀ x ∈ P, signCell x ⊆ P := by
    intro C hdef P hP x hx y hy
    obtain ⟨L0, Lp, Lm, h0, hp, hm, hPeq⟩ := hdef P hP
    rw [hPeq] at hx ⊢
    refine ⟨hy.1, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_⟩
    · exact (hy.2 h (h0 hh)).2.2 (hx.2.1 h hh)
    · have hge := hx.2.2.1 h hh
      rcases eq_or_lt_of_le hge with h0' | hlt
      · exact ((hy.2 h (hp hh)).2.2 h0'.symm).ge
      · exact (hy.2 h (hp hh)).1 hlt
    · have hle := hx.2.2.2 h hh
      rcases eq_or_lt_of_le hle with h0' | hlt
      · exact ((hy.2 h (hm hh)).2.2 h0').le
      · exact (hy.2 h (hm hh)).2.1 hlt
  have hcell_eq_sign : ∀ (C : CellComplex O), (∀ P ∈ C.cells, DefinableBy L P) →
      (∀ P ∈ C.cells, ∀ h ∈ L, ¬ IsCut h P) →
      ∀ P ∈ C.cells, ∃ x0 ∈ P, P = signCell x0 := by
    intro C hdef hnc P hP
    obtain ⟨x0, hx0, hgen⟩ := exists_generic_point L (C.nonempty P hP) (C.convex P hP) (hnc P hP)
    refine ⟨x0, hx0, Set.Subset.antisymm (fun y hy => ?_) (hsub_of_mem C hdef P hP x0 hx0)⟩
    obtain ⟨a, ha⟩ := C.sub_facet P hP
    refine ⟨⟨(ha hy).1, a, (ha hy).2⟩, fun h hhL => ⟨?_, ?_, ?_⟩⟩
    · intro hpos
      rcases (not_isCut_iff h P).mp (hnc P hP h hhL) with hge | hle
      · exact hge y hy
      · linarith [hle x0 hx0]
    · intro hneg
      rcases (not_isCut_iff h P).mp (hnc P hP h hhL) with hge | hle
      · linarith [hge x0 hx0]
      · exact hle y hy
    · intro hz; exact hgen h hhL hz y hy
  have hsub12 : ∀ (A B : CellComplex O),
      (∀ P ∈ A.cells, DefinableBy L P) → (∀ P ∈ B.cells, DefinableBy L P) →
      (∀ P ∈ A.cells, ∀ h ∈ L, ¬ IsCut h P) → (∀ P ∈ B.cells, ∀ h ∈ L, ¬ IsCut h P) →
      A.cells ⊆ B.cells := by
    intro A B hdefA hdefB hncA hncB P hP
    obtain ⟨x0, hx0P, hPeq⟩ := hcell_eq_sign A hdefA hncA P hP
    obtain ⟨a0, ha0⟩ := A.sub_facet P hP
    have hcovB := B.cover x0 (ha0 hx0P).1 ⟨a0, (ha0 hx0P).2⟩
    let S := B.cells.filter fun Q => x0 ∈ Q
    have hSne : S.Nonempty := by
      obtain ⟨Q, hQ, hx0Q⟩ := hcovB
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, hx0Q⟩⟩
    let Q0 := ⋂ Q ∈ S, Q
    have hx0Q0 : x0 ∈ Q0 := by simp [Q0, S]
    have hQ0B : Q0 ∈ B.cells := inter_finset_mem_cells B S (Finset.filter_subset _ _) hSne ⟨x0, hx0Q0⟩
    have hPQ0 : P ⊆ Q0 := hPeq.symm ▸ hsub_of_mem B hdefB Q0 hQ0B x0 hx0Q0
    have hQ0P : Q0 ⊆ P := by
      rw [hPeq]
      intro y hyQ0
      obtain ⟨a1, ha1⟩ := B.sub_facet Q0 hQ0B
      refine ⟨⟨(ha1 hyQ0).1, a1, (ha1 hyQ0).2⟩, fun h hhL => ⟨?_, ?_, ?_⟩⟩
      · intro hpos
        rcases (not_isCut_iff h Q0).mp (hncB Q0 hQ0B h hhL) with hge | hle
        · exact hge y hyQ0
        · linarith [hle x0 hx0Q0]
      · intro hneg
        rcases (not_isCut_iff h Q0).mp (hncB Q0 hQ0B h hhL) with hge | hle
        · linarith [hge x0 hx0Q0]
        · exact hle y hyQ0
      · intro hz
        rcases (not_isCut_iff h Q0).mp (hncB Q0 hQ0B h hhL) with hge | hle
        · have hF : Q0 ∩ {z | h z = 0} ∈ B.cells := B.face_closed Q0 hQ0B h hge ⟨x0, hx0Q0, hz⟩
          have hFS : Q0 ∩ {z | h z = 0} ∈ S := Finset.mem_filter.mpr ⟨hF, hx0Q0, hz⟩
          have hyF : y ∈ Q0 ∩ {z | h z = 0} := Set.mem_iInter₂.mp hyQ0 _ hFS
          exact hyF.2
        · have hF : Q0 ∩ {z | (-h) z = 0} ∈ B.cells :=
            B.face_closed Q0 hQ0B (-h) (fun z hz => by simp [hle z hz]) ⟨x0, hx0Q0, by simp [hz]⟩
          have hFS : Q0 ∩ {z | (-h) z = 0} ∈ S := Finset.mem_filter.mpr ⟨hF, hx0Q0, by simp [hz]⟩
          have hyF : y ∈ Q0 ∩ {z | (-h) z = 0} := Set.mem_iInter₂.mp hyQ0 _ hFS
          simpa using hyF.2
    have heq : P = Q0 := Set.Subset.antisymm hPQ0 hQ0P
    rw [heq]; exact hQ0B
  exact Finset.Subset.antisymm (hsub12 C1 C2 hdef1 hdef2 hnc1 hnc2) (hsub12 C2 C1 hdef2 hdef1 hnc2 hnc1)

end GeometricCellSlicing

section GeometricBridgeAndHomotopy

private lemma wedgeW_down_closed (n r : ℕ) :
    let V := Option (Fin r × Fin (n + 1))
    let W : Finset (Finset V) := univ.filter fun s =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W := by
  intro V W s hs t hts ht
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨ht, (Finset.card_le_card hts).trans hs.2.1, fun a b ha hb => hs.2.2 a b (hts ha) (hts hb)⟩

private def equivOptFin (n : ℕ) : Option (Fin (n + 1)) ≃ Fin (n + 2) where
  toFun
    | none => 0
    | some k => k.succ
  invFun := Fin.cases none some
  left_inv a := by cases a <;> rfl
  right_inv i := by cases i using Fin.cases <;> rfl

private lemma stdSimplex_exists_pos {α : Type*} [Fintype α] {y : α → ℝ}
    (hy : y ∈ stdSimplex ℝ α) : ∃ a : α, 0 < y a := by
  by_contra hall; push Not at hall
  have hle : ∑ a : α, y a ≤ 0 := Finset.sum_nonpos fun a _ => hall a
  linarith [hy.2]

private noncomputable def pickIdx {n : ℕ} (P : Set (Option (Fin (n + 1)) → ℝ)) : Fin (n + 2) := by
  classical
  let e := equivOptFin n
  let S := univ.filter fun i : Fin (n + 2) => ∃ y ∈ P, 0 < y (e.symm i)
  exact if h : S.Nonempty then S.min' h else 0

private lemma pickIdx_mem_and_le {n : ℕ} {P : Set (Option (Fin (n + 1)) → ℝ)}
    (hne : P.Nonempty) (hstd : ∀ y ∈ P, y ∈ stdSimplex ℝ (Option (Fin (n + 1)))) :
    (∃ y ∈ P, 0 < y ((equivOptFin n).symm (pickIdx P))) ∧
    ∀ i : Fin (n + 2), (∃ y ∈ P, 0 < y ((equivOptFin n).symm i)) → pickIdx P ≤ i := by
  classical
  let e := equivOptFin n
  let S := univ.filter fun i : Fin (n + 2) => ∃ y ∈ P, 0 < y (e.symm i)
  have hSne : S.Nonempty := by
    obtain ⟨y, hyP⟩ := hne
    obtain ⟨a, ha⟩ := stdSimplex_exists_pos (hstd y hyP)
    refine ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyP, ?_⟩⟩
    simpa [e] using ha
  have hdef : pickIdx P = S.min' hSne := by
    dsimp only [pickIdx]; rw [dif_pos hSne]
  rw [hdef]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem S hSne)).2,
    fun i hi => Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

private lemma basis_vec_mem_stdSimplex {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (fun b : α => if b = a then (1 : ℝ) else 0) ∈ stdSimplex ℝ α := by
  refine ⟨fun b => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

private lemma geom_bridge_Q {n r : ℕ} (j : Fin r)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → Option (Fin r × Fin (n + 1))) → Prop}
    (hQ : QClosed (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) Q)
    (m : ℕ) (S : Finset (Finset (Fin m)))
    (hS_simp : ∀ σ ∈ S, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S)
    (ψ : Fin m → Option (Fin (n + 1)) → ℝ)
    (hΨ : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ},
            ↥{y : Option (Fin (n + 1)) → ℝ | y ∈ stdSimplex ℝ (Option (Fin (n + 1))) ∧ ∃ a, y a = 0}))
    (hψ0 : ∀ σ ∈ S, ∃ a, ∀ u ∈ σ, ψ u a = 0)
    (hΨeq : ∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a)
    (hΨbij : Bijective hΨ) :
    let O := Option (Fin (n + 1))
    let V := Option (Fin r × Fin (n + 1))
    let S0 : Finset (Finset (Fin (n + 2))) := univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
    let f0 : Fin (n + 2) → V := Fin.cases (motive := fun _ => V) none fun k => some (j, k)
    let f1 : Fin m → V := fun u => f0 (pickIdx {ψ u})
    Q (n + 2) S0 f0 ↔ Q m S f1 := by
  classical
  intro O V S0 f0 f1
  let W : Finset (Finset V) := univ.filter fun s =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  have hW_dc := wedgeW_down_closed n r
  let e := equivOptFin n
  let R := {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
  let B := {y : O → ℝ | y ∈ stdSimplex ℝ O ∧ ∃ a, y a = 0}
  let f0_O : O → V := fun | none => none | some k => some (j, k)
  have hf0_e : ∀ i : Fin (n + 2), f0 i = f0_O (e.symm i) := by
    intro i; cases i using Fin.cases <;> rfl
  let Fcell : Set (O → ℝ) → V := fun P => f0 (pickIdx P)
  have hFcell : ∀ P : Set (O → ℝ), ∀ a0 : O, P.Nonempty →
      P ⊆ {y | y ∈ stdSimplex ℝ O ∧ y a0 = 0} → Fcell P ∈ (univ.erase a0).image f0_O := by
    intro P a0 hPne hPsub
    obtain ⟨y, hyP, hypos⟩ := (pickIdx_mem_and_le hPne (fun z hz => (hPsub hz).1)).1
    have hne : e.symm (pickIdx P) ≠ a0 := by
      intro heq; rw [heq] at hypos; linarith [(hPsub hyP).2]
    dsimp only [Fcell]
    rw [hf0_e]
    exact Finset.mem_image.mpr ⟨e.symm (pickIdx P), Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩

  have hψ_mem_B : ∀ u : Fin m, {u} ∈ S → ψ u ∈ B := by
    intro u huS
    let eu : Fin m → ℝ := fun w => if w = u then 1 else 0
    have heuR : eu ∈ R := ⟨basis_vec_mem_stdSimplex u, {u}, huS, fun w hw => by
      dsimp only [eu] at hw; split_ifs at hw with h
      · exact Finset.mem_singleton.mpr h
      · linarith⟩
    have heq : (hΨ ⟨eu, heuR⟩).1 = ψ u := by
      ext a; rw [hΨeq ⟨eu, heuR⟩ a]; simp [eu]
    rw [← heq]; exact (hΨ ⟨eu, heuR⟩).2

  have hS0_simp : IsSimpMap W S0 f0 := by
    intro σ hσ
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨hσ.1, fun τ hτσ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, (Finset.card_le_card hτσ).trans hσ.2⟩, ?_⟩
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hσ.1.image _, Finset.card_image_le.trans hσ.2, fun a b ha hb => ?_⟩
    obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp ha
    obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp hb
    cases i1 using Fin.cases with
    | zero => simp [f0] at hi1
    | succ k1 =>
      cases i2 using Fin.cases with
      | zero => simp [f0] at hi2
      | succ k2 =>
        simp only [f0, Fin.cases_succ, Option.some.injEq] at hi1 hi2
        rw [← hi1, ← hi2]
  have hSf1_simp : IsSimpMap W S f1 := by
    intro σ hσ
    refine ⟨(hS_simp σ hσ).1, (hS_simp σ hσ).2, ?_⟩
    obtain ⟨a0, ha0⟩ := hψ0 σ hσ
    have hfacW : (univ.erase a0).image f0_O ∈ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_er : (univ.erase a0).card = n + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        omega
      refine ⟨(Finset.card_pos.mp (by omega)).image _, Finset.card_image_le.trans (by omega), fun a b ha hb => ?_⟩
      obtain ⟨o1, _, ho1⟩ := Finset.mem_image.mp ha
      obtain ⟨o2, _, ho2⟩ := Finset.mem_image.mp hb
      cases o1 <;> cases o2 <;> simp [f0_O] at ho1 ho2
      rw [← ho1, ← ho2]
    refine hW_dc _ hfacW _ ?_ ((hS_simp σ hσ).1.image _)
    intro v hv
    obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hv
    have huS : {u} ∈ S := (hS_simp σ hσ).2 {u} (Finset.singleton_subset_iff.mpr huσ) (Finset.singleton_nonempty u)
    exact hFcell {ψ u} a0 (Set.singleton_nonempty _) (by
      intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨(hψ_mem_B u huS).1, ha0 u huσ⟩)

  let geom0 (σ : Finset (Fin (n + 2))) : Set (O → ℝ) :=
    {y : O → ℝ | y ∈ stdSimplex ℝ O ∧ ∀ i : Fin (n + 2), 0 < y (e.symm i) → i ∈ σ}
  have hgeom0_sub : ∀ σ1 ∈ S0, ∀ σ2 ∈ S0, geom0 σ1 ⊆ geom0 σ2 ↔ σ1 ⊆ σ2 := by
    intro σ1 _ σ2 _
    constructor
    · intro hsub i hi
      let yi : O → ℝ := fun a => if a = e.symm i then 1 else 0
      have hyi : yi ∈ geom0 σ1 := ⟨basis_vec_mem_stdSimplex (e.symm i), fun k hk => by
        dsimp only [yi] at hk; split_ifs at hk with heq
        · exact (e.symm.injective heq) ▸ hi
        · linarith⟩
      exact (hsub hyi).2 i (by simp [yi])
    · intro hsub y hy
      exact ⟨hy.1, fun i hi => hsub (hy.2 i hi)⟩
  have hgeom0_pick : ∀ σ : {s : Finset (Fin (n + 2)) // s ∈ S0},
      pickIdx (geom0 σ.1) = σ.1.min' (hS0_simp σ.1 σ.2).1 := by
    intro σ
    have hne : (geom0 σ.1).Nonempty := by
      let i0 := σ.1.min' (hS0_simp σ.1 σ.2).1
      have hi0 : i0 ∈ σ.1 := Finset.min'_mem _ _
      exact ⟨fun a => if a = e.symm i0 then 1 else 0, basis_vec_mem_stdSimplex _, fun k hk => by
        dsimp only at hk; split_ifs at hk with heq
        · exact (e.symm.injective heq) ▸ hi0
        · linarith⟩
    have hpm := pickIdx_mem_and_le hne (fun _ hy => hy.1)
    apply le_antisymm
    · refine hpm.2 (σ.1.min' (hS0_simp σ.1 σ.2).1) ?_
      let i0 := σ.1.min' (hS0_simp σ.1 σ.2).1
      have hi0 : i0 ∈ σ.1 := Finset.min'_mem _ _
      exact ⟨fun a => if a = e.symm i0 then 1 else 0, ⟨basis_vec_mem_stdSimplex _, fun k hk => by
        dsimp only at hk; split_ifs at hk with heq
        · exact (e.symm.injective heq) ▸ hi0
        · linarith⟩, by dsimp only; rw [if_pos rfl]; norm_num⟩
    · obtain ⟨y, hy, hypos⟩ := hpm.1
      exact Finset.min'_le _ _ (hy.2 _ hypos)
  let C0 : CellComplex O :=
    { cells := S0.image geom0
      nonempty := by
        intro P hP
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨i0, hi0⟩ := (hS0_simp σ hσ).1
        exact ⟨fun a => if a = e.symm i0 then 1 else 0, basis_vec_mem_stdSimplex _, fun k hk => by
          dsimp only at hk; split_ifs at hk with heq
          · exact (e.symm.injective heq) ▸ hi0
          · linarith⟩
      convex := by
        intro P hP
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hP
        intro x hx y hy a b ha hb hab
        refine ⟨convex_stdSimplex ℝ O hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
        by_contra hni
        have hx0 : x (e.symm i) = 0 := le_antisymm (le_of_not_gt fun h => hni (hx.2 i h)) (hx.1.1 _)
        have hy0 : y (e.symm i) = 0 := le_antisymm (le_of_not_gt fun h => hni (hy.2 i h)) (hy.1.1 _)
        have : (a • x + b • y) (e.symm i) = 0 := by simp [hx0, hy0]
        linarith
      sub_facet := by
        intro P hP
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        have hlt : σ.card < (Finset.univ : Finset (Fin (n + 2))).card := by
          have := (Finset.mem_filter.mp hσ).2.2; simp; omega
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨e.symm i0, fun y hy => ⟨hy.1, ?_⟩⟩
        exact le_antisymm (le_of_not_gt fun h => hi0 (hy.2 i0 h)) (hy.1.1 _)
      cover := by
        intro y hy ⟨a0, ha0⟩
        let σ := univ.filter fun i : Fin (n + 2) => 0 < y (e.symm i)
        have hσS0 : σ ∈ S0 := by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨a, ha⟩ := stdSimplex_exists_pos hy
          refine ⟨⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using ha⟩⟩, ?_⟩
          have hsub : σ ⊆ univ.erase (e a0) := fun i hi =>
            Finset.mem_erase.mpr ⟨fun heq => by
              have hpos := (Finset.mem_filter.mp hi).2
              rw [heq, Equiv.symm_apply_apply] at hpos; linarith, Finset.mem_univ _⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
          omega
        exact ⟨geom0 σ, Finset.mem_image_of_mem _ hσS0, hy, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      inter_closed := by
        intro P1 hP1 P2 hP2 hne
        obtain ⟨σ1, hσ1, rfl⟩ := Finset.mem_image.mp hP1
        obtain ⟨σ2, hσ2, rfl⟩ := Finset.mem_image.mp hP2
        have heq : geom0 σ1 ∩ geom0 σ2 = geom0 (σ1 ∩ σ2) := by
          ext y; simp only [Set.mem_inter_iff, geom0, Set.mem_ofPred_eq, Finset.mem_inter]
          exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, fun i hi => ⟨h2 i hi, h3 i hi⟩⟩,
            fun ⟨h1, h2⟩ => ⟨⟨h1, fun i hi => (h2 i hi).1⟩, ⟨h1, fun i hi => (h2 i hi).2⟩⟩⟩
        rw [heq] at hne ⊢
        obtain ⟨y, hy⟩ := hne
        obtain ⟨a, ha⟩ := stdSimplex_exists_pos hy.1
        have hne12 : (σ1 ∩ σ2).Nonempty := ⟨e a, hy.2 (e a) (by simpa [e] using ha)⟩
        exact Finset.mem_image_of_mem _ ((hS0_simp σ1 hσ1).2.1 _ Finset.inter_subset_left hne12)
      face_closed := by
        intro P hP ℓ hℓnn hne
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        let τ := σ.filter fun i => ℓ (fun a => if a = e.symm i then 1 else 0) = 0
        have hℓ_vert : ∀ i ∈ σ, 0 ≤ ℓ (fun a => if a = e.symm i then 1 else 0) := by
          intro i hi
          exact hℓnn _ ⟨basis_vec_mem_stdSimplex _, fun k hk => by
            dsimp only at hk; split_ifs at hk with heq
            · exact (e.symm.injective heq) ▸ hi
            · linarith⟩
        have hℓ_exp : ∀ y ∈ geom0 σ, ℓ y = ∑ i ∈ σ, y (e.symm i) * ℓ (fun a => if a = e.symm i then 1 else 0) := by
          intro y hy
          have hy_eq : y = ∑ i ∈ σ, y (e.symm i) • (fun a : O => if a = e.symm i then (1 : ℝ) else 0) := by
            ext a
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            by_cases hmem : e a ∈ σ
            · rw [Finset.sum_eq_single (e a)]
              · simp [e]
              · intro b _ hba; rw [if_neg (fun heq => hba (by rw [heq, Equiv.apply_symm_apply]))]
              · intro h; exact absurd hmem h
            · rw [Finset.sum_eq_zero]
              · exact le_antisymm (le_of_not_gt fun h => hmem (hy.2 (e a) (by simpa [e] using h))) (hy.1.1 a)
              · intro b hb; rw [if_neg (fun heq => hmem (by rw [heq, Equiv.apply_symm_apply]; exact hb))]
          conv_lhs => rw [hy_eq]
          simp only [map_sum, map_smul, smul_eq_mul]
        have heq : geom0 σ ∩ {x | ℓ x = 0} = geom0 τ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, geom0, τ, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hystd, hysupp⟩, hℓy⟩
            refine ⟨hystd, fun i hi => ⟨hysupp i hi, ?_⟩⟩
            rw [hℓ_exp y ⟨hystd, hysupp⟩] at hℓy
            have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
              mul_nonneg (hystd.1 _) (hℓ_vert k hk)).mp hℓy i (hysupp i hi)
            exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hi)
          · rintro ⟨hystd, hysupp⟩
            have hyσ : y ∈ geom0 σ := ⟨hystd, fun i hi => (hysupp i hi).1⟩
            refine ⟨hyσ, ?_⟩
            rw [hℓ_exp y hyσ]
            refine Finset.sum_eq_zero fun i hi => ?_
            by_cases hpos : 0 < y (e.symm i)
            · rw [(hysupp i hpos).2, mul_zero]
            · have hy0 : y (e.symm i) = 0 := le_antisymm (le_of_not_gt hpos) (hystd.1 _)
              rw [hy0, zero_mul]
        rw [heq] at hne ⊢
        obtain ⟨y, hy⟩ := hne
        obtain ⟨a, ha⟩ := stdSimplex_exists_pos hy.1
        have hτne : τ.Nonempty := ⟨e a, hy.2 (e a) (by simpa [e] using ha)⟩
        exact Finset.mem_image_of_mem _ ((hS0_simp σ hσ).2.1 τ (Finset.filter_subset _ _) hτne) }

  let geomS (σ : Finset (Fin m)) : Set (O → ℝ) :=
    {y : O → ℝ | ∃ x : Fin m → ℝ, x ∈ stdSimplex ℝ (Fin m) ∧
      (∀ u, 0 < x u → u ∈ σ) ∧ ∀ a, y a = ∑ u, x u * ψ u a}
  have hgeomS_sub : ∀ σ1 ∈ S, ∀ σ2 ∈ S, geomS σ1 ⊆ geomS σ2 ↔ σ1 ⊆ σ2 := by
    intro σ1 hσ1 σ2 hσ2
    constructor
    · intro hsub u hu
      let eu : Fin m → ℝ := fun w => if w = u then 1 else 0
      have heu : ψ u ∈ geomS σ1 := ⟨eu, basis_vec_mem_stdSimplex u, fun w hw => by
        dsimp only [eu] at hw; split_ifs at hw with h
        · exact h ▸ hu
        · linarith, fun a => by simp [eu]⟩
      obtain ⟨x, hxstd, hxsupp, hxe⟩ := hsub heu
      have hxR : x ∈ R := ⟨hxstd, σ2, hσ2, hxsupp⟩
      have heuR : eu ∈ R := ⟨basis_vec_mem_stdSimplex u, σ1, hσ1, fun w hw => by
        dsimp only [eu] at hw; split_ifs at hw with h
        · exact h ▸ hu
        · linarith⟩
      have hΨ_same : hΨ ⟨x, hxR⟩ = hΨ ⟨eu, heuR⟩ := by
        apply Subtype.ext; ext a; rw [hΨeq ⟨x, hxR⟩ a, hΨeq ⟨eu, heuR⟩ a, ← hxe a]; simp [eu]
      have hx_eq : x = eu := congrArg Subtype.val (hΨbij.1 hΨ_same)
      exact hxsupp u (by rw [hx_eq]; simp [eu])
    · intro hsub y ⟨x, hxstd, hxsupp, hxe⟩
      exact ⟨x, hxstd, fun u hu => hsub (hxsupp u hu), hxe⟩

  let pickS (σ : {s : Finset (Fin m) // s ∈ S}) : Fin m :=
    Classical.choose (Finset.exists_min_image σ.1 (fun u => pickIdx {ψ u}) (hS_simp σ.1 σ.2).1)
  have hpickS_mem : ∀ σ : {s : Finset (Fin m) // s ∈ S}, pickS σ ∈ σ.1 := fun σ =>
    (Classical.choose_spec (Finset.exists_min_image σ.1 (fun u => pickIdx {ψ u}) (hS_simp σ.1 σ.2).1)).1
  have hpickS_min : ∀ σ : {s : Finset (Fin m) // s ∈ S}, ∀ u ∈ σ.1, pickIdx {ψ (pickS σ)} ≤ pickIdx {ψ u} := fun σ =>
    (Classical.choose_spec (Finset.exists_min_image σ.1 (fun u => pickIdx {ψ u}) (hS_simp σ.1 σ.2).1)).2
  have hgeomS_pick : ∀ σ : {s : Finset (Fin m) // s ∈ S}, pickIdx (geomS σ.1) = pickIdx {ψ (pickS σ)} := by
    intro σ
    have hσ_std : ∀ y ∈ geomS σ.1, y ∈ stdSimplex ℝ O := by
      intro y ⟨x, hxstd, hxsupp, hxe⟩
      have hxR : x ∈ R := ⟨hxstd, σ.1, σ.2, hxsupp⟩
      have heq : (hΨ ⟨x, hxR⟩).1 = y := by ext a; rw [hΨeq ⟨x, hxR⟩ a, ← hxe a]
      rw [← heq]; exact (hΨ ⟨x, hxR⟩).2.1
    have hne : (geomS σ.1).Nonempty := by
      let u0 := pickS σ
      exact ⟨ψ u0, fun w => if w = u0 then 1 else 0, basis_vec_mem_stdSimplex u0, fun w hw => by
        dsimp only at hw; split_ifs at hw with h
        · exact h ▸ hpickS_mem σ
        · linarith, fun a => by simp⟩
    have hpm := pickIdx_mem_and_le hne hσ_std
    have hu0S : {pickS σ} ∈ S := (hS_simp σ.1 σ.2).2 {pickS σ}
      (Finset.singleton_subset_iff.mpr (hpickS_mem σ)) (Finset.singleton_nonempty _)
    have hpm0 := pickIdx_mem_and_le (Set.singleton_nonempty (ψ (pickS σ)))
      (fun y hy => hy ▸ (hψ_mem_B (pickS σ) hu0S).1)
    apply le_antisymm
    · refine hpm.2 (pickIdx {ψ (pickS σ)}) ?_
      obtain ⟨y, hy, hypos⟩ := hpm0.1
      rw [Set.mem_singleton_iff.mp hy] at hypos
      exact ⟨ψ (pickS σ), ⟨fun w => if w = pickS σ then 1 else 0, basis_vec_mem_stdSimplex _, fun w hw => by
        dsimp only at hw; split_ifs at hw with h
        · exact h ▸ hpickS_mem σ
        · linarith, fun a => by simp⟩, hypos⟩
    · obtain ⟨y, ⟨x, hxstd, hxsupp, hxe⟩, hypos⟩ := hpm.1
      rw [hxe] at hypos
      have hex : ∃ u ∈ σ.1, 0 < x u * ψ u (e.symm (pickIdx (geomS σ.1))) := by
        by_contra hall; push Not at hall
        have hle : ∑ u : Fin m, x u * ψ u (e.symm (pickIdx (geomS σ.1))) ≤ 0 := by
          refine Finset.sum_nonpos fun u _ => ?_
          by_cases hu : u ∈ σ.1
          · exact hall u hu
          · have hx0 : x u = 0 := le_antisymm (le_of_not_gt fun h => hu (hxsupp u h)) (hxstd.1 u)
            rw [hx0, zero_mul]
        linarith
      obtain ⟨u, huσ, hupos⟩ := hex
      have huS : {u} ∈ S := (hS_simp σ.1 σ.2).2 {u} (Finset.singleton_subset_iff.mpr huσ) (Finset.singleton_nonempty _)
      have hψpos : 0 < ψ u (e.symm (pickIdx (geomS σ.1))) := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (hxstd.1 u) hle
        linarith
      have hle_u : pickIdx {ψ u} ≤ pickIdx (geomS σ.1) :=
        (pickIdx_mem_and_le (Set.singleton_nonempty (ψ u))
          (fun z hz => hz ▸ (hψ_mem_B u huS).1)).2 _ ⟨ψ u, Set.mem_singleton _, hψpos⟩
      exact le_trans (hpickS_min σ u huσ) hle_u

  have hψ_li : ∀ σ ∈ S, LinearIndependent ℝ (fun u : σ => ψ u.1) := by
    intro σ hσ
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_c : ∑ u : σ, c u = 0 := by
      have h0 : ∑ a : O, (∑ u : σ, c u • ψ u.1) a = 0 := by rw [hc]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [Finset.sum_comm] at h0
      have hterm : ∀ u : σ, ∑ a : O, c u * ψ u.1 a = c u := by
        intro u
        rw [← Finset.mul_sum]
        have huS : {u.1} ∈ S := (hS_simp σ hσ).2 {u.1} (Finset.singleton_subset_iff.mpr u.2) (Finset.singleton_nonempty _)
        rw [(hψ_mem_B u.1 huS).1.2, mul_one]
      simp_rw [hterm] at h0
      exact h0
    let pos : σ → ℝ := fun u => max (c u) 0
    let neg : σ → ℝ := fun u => max (-c u) 0
    have hpos_nn : ∀ u, 0 ≤ pos u := fun u => le_max_right _ _
    have hneg_nn : ∀ u, 0 ≤ neg u := fun u => le_max_right _ _
    have hc_eq : ∀ u, c u = pos u - neg u := by
      intro u; dsimp only [pos, neg]
      by_cases h : 0 ≤ c u
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    have hsum_eq : ∑ u : σ, pos u = ∑ u : σ, neg u := by
      have : ∑ u : σ, (pos u - neg u) = 0 := by simp_rw [← hc_eq]; exact hsum_c
      rw [Finset.sum_sub_distrib] at this; linarith
    let Tsum := ∑ u : σ, pos u
    have hTnn : 0 ≤ Tsum := Finset.sum_nonneg fun u _ => hpos_nn u
    rcases eq_or_lt_of_le hTnn with hT0 | hTpos
    · have hp0 : ∀ u : σ, pos u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hpos_nn v).mp hT0.symm u (Finset.mem_univ u)
      have hn0 : ∀ u : σ, neg u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hneg_nn v).mp (hsum_eq.symm.trans hT0.symm) u (Finset.mem_univ u)
      intro u; rw [hc_eq u, hp0 u, hn0 u, sub_zero]
    · let xp : Fin m → ℝ := fun w => if h : w ∈ σ then pos ⟨w, h⟩ / Tsum else 0
      let xm : Fin m → ℝ := fun w => if h : w ∈ σ then neg ⟨w, h⟩ / Tsum else 0
      have hxpR : xp ∈ R := by
        refine ⟨⟨fun w => by dsimp only [xp]; split_ifs with h; exact div_nonneg (hpos_nn _) hTpos.le; exact le_rfl, ?_⟩,
          σ, hσ, fun w hw => by dsimp only [xp] at hw; split_ifs at hw with h; exact h; linarith⟩
        have h1 : ∑ w : Fin m, xp w = ∑ u : σ, pos u / Tsum := by
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [xp, hw])]
          rw [← Finset.sum_attach σ (fun w => xp w)]
          exact Finset.sum_congr rfl fun u _ => by simp [xp, u.2]
        rw [h1, ← Finset.sum_div, div_self (ne_of_gt hTpos)]
      have hxmR : xm ∈ R := by
        refine ⟨⟨fun w => by dsimp only [xm]; split_ifs with h; exact div_nonneg (hneg_nn _) hTpos.le; exact le_rfl, ?_⟩,
          σ, hσ, fun w hw => by dsimp only [xm] at hw; split_ifs at hw with h; exact h; linarith⟩
        have h1 : ∑ w : Fin m, xm w = ∑ u : σ, neg u / Tsum := by
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [xm, hw])]
          rw [← Finset.sum_attach σ (fun w => xm w)]
          exact Finset.sum_congr rfl fun u _ => by simp [xm, u.2]
        rw [h1, ← Finset.sum_div, ← hsum_eq, div_self (ne_of_gt hTpos)]
      have hΨ_same : hΨ ⟨xp, hxpR⟩ = hΨ ⟨xm, hxmR⟩ := by
        apply Subtype.ext; ext a
        rw [hΨeq ⟨xp, hxpR⟩ a, hΨeq ⟨xm, hxmR⟩ a]
        have hdiff : (∑ w : Fin m, xp w * ψ w a) - (∑ w : Fin m, xm w * ψ w a) =
            (∑ u : σ, c u • ψ u.1) a / Tsum := by
          rw [← Finset.sum_sub_distrib, Finset.sum_apply, Finset.sum_div]
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [xp, xm, hw])]
          rw [← Finset.sum_attach σ (fun w => xp w * ψ w a - xm w * ψ w a)]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [xp, xm, u.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, hc_eq u]
          ring
        rw [hc, Pi.zero_apply, zero_div] at hdiff
        linarith
      have hx_eq : xp = xm := congrArg Subtype.val (hΨbij.1 hΨ_same)
      intro u
      have h1 := congrFun hx_eq u.1
      simp only [xp, xm, u.2, ↓reduceDIte] at h1
      have h2 : pos u = neg u := (div_left_inj' (ne_of_gt hTpos)).mp h1
      rw [hc_eq u, h2, sub_self]
  let DS : CellComplex O :=
    { cells := S.image geomS
      nonempty := by
        intro P hP
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨u0, hu0⟩ := (hS_simp σ hσ).1
        exact ⟨ψ u0, fun w => if w = u0 then 1 else 0, basis_vec_mem_stdSimplex u0, fun w hw => by
          dsimp only at hw; split_ifs at hw with h
          · exact h ▸ hu0
          · linarith, fun a => by simp⟩
      convex := by
        intro P hP
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hP
        intro y1 ⟨x1, hx1s, hx1p, hx1e⟩ y2 ⟨x2, hx2s, hx2p, hx2e⟩ a b ha hb hab
        refine ⟨a • x1 + b • x2, convex_stdSimplex ℝ (Fin m) hx1s hx2s ha hb hab, fun u hu => ?_, fun c => ?_⟩
        · by_contra hnu
          have h1 : x1 u = 0 := le_antisymm (le_of_not_gt fun h => hnu (hx1p u h)) (hx1s.1 u)
          have h2 : x2 u = 0 := le_antisymm (le_of_not_gt fun h => hnu (hx2p u h)) (hx2s.1 u)
          have : (a • x1 + b • x2) u = 0 := by simp [h1, h2]
          linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1e c, hx2e c, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
      sub_facet := by
        intro P hP
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨a0, ha0⟩ := hψ0 σ hσ
        refine ⟨a0, fun y ⟨x, hxstd, hxsupp, hxe⟩ => ?_⟩
        have hxR : x ∈ R := ⟨hxstd, σ, hσ, hxsupp⟩
        have hy_eq : (hΨ ⟨x, hxR⟩).1 = y := by ext a; rw [hΨeq ⟨x, hxR⟩ a, ← hxe a]
        refine ⟨hy_eq ▸ (hΨ ⟨x, hxR⟩).2.1, ?_⟩
        rw [hxe a0]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u ∈ σ
        · rw [ha0 u hu, mul_zero]
        · have hx0 : x u = 0 := le_antisymm (le_of_not_gt fun h => hu (hxsupp u h)) (hxstd.1 u)
          rw [hx0, zero_mul]
      cover := by
        intro y hy ha
        obtain ⟨⟨x, hxstd, σ, hσ, hxsupp⟩, hxy⟩ := hΨbij.2 ⟨y, hy, ha⟩
        refine ⟨geomS σ, Finset.mem_image_of_mem _ hσ, x, hxstd, hxsupp, fun a => ?_⟩
        have hval : (hΨ ⟨x, hxstd, σ, hσ, hxsupp⟩).1 a = y a := congrFun (congrArg Subtype.val hxy) a
        rw [← hval, hΨeq]
      inter_closed := by
        intro P1 hP1 P2 hP2 hne
        obtain ⟨σ1, hσ1, rfl⟩ := Finset.mem_image.mp hP1
        obtain ⟨σ2, hσ2, rfl⟩ := Finset.mem_image.mp hP2
        have heq : geomS σ1 ∩ geomS σ2 = geomS (σ1 ∩ σ2) := by
          ext y
          constructor
          · rintro ⟨⟨x1, hx1s, hx1p, hx1e⟩, ⟨x2, hx2s, hx2p, hx2e⟩⟩
            have hx1R : x1 ∈ R := ⟨hx1s, σ1, hσ1, hx1p⟩
            have hx2R : x2 ∈ R := ⟨hx2s, σ2, hσ2, hx2p⟩
            have hΨ_eq : hΨ ⟨x1, hx1R⟩ = hΨ ⟨x2, hx2R⟩ := by
              apply Subtype.ext; ext a; rw [hΨeq ⟨x1, hx1R⟩ a, hΨeq ⟨x2, hx2R⟩ a, ← hx1e a, ← hx2e a]
            have hx12 : x1 = x2 := congrArg Subtype.val (hΨbij.1 hΨ_eq)
            exact ⟨x1, hx1s, fun u hu => Finset.mem_inter.mpr ⟨hx1p u hu, hx2p u (hx12 ▸ hu)⟩, hx1e⟩
          · rintro ⟨x, hxs, hxp, hxe⟩
            exact ⟨⟨x, hxs, fun u hu => (Finset.mem_inter.mp (hxp u hu)).1, hxe⟩,
              ⟨x, hxs, fun u hu => (Finset.mem_inter.mp (hxp u hu)).2, hxe⟩⟩
        rw [heq] at hne ⊢
        obtain ⟨y, x, hxs, hxp, _⟩ := hne
        obtain ⟨u, hu⟩ := stdSimplex_exists_pos hxs
        exact Finset.mem_image_of_mem _ ((hS_simp σ1 hσ1).2 _ Finset.inter_subset_left ⟨u, hxp u hu⟩)
      face_closed := by
        intro P hP ℓ hℓnn hne
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        let τ := σ.filter fun u => ℓ (ψ u) = 0
        have hℓ_vert : ∀ u ∈ σ, 0 ≤ ℓ (ψ u) := by
          intro u hu
          exact hℓnn (ψ u) ⟨fun w => if w = u then 1 else 0, basis_vec_mem_stdSimplex u, fun w hw => by
            dsimp only at hw; split_ifs at hw with h
            · exact h ▸ hu
            · linarith, fun a => by simp⟩
        have hℓ_exp : ∀ y, ∀ x : Fin m → ℝ, (∀ a, y a = ∑ u, x u * ψ u a) → ℓ y = ∑ u, x u * ℓ (ψ u) := by
          intro y x hxe
          have hy_eq : y = ∑ u : Fin m, x u • ψ u := by
            ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxe a]
          rw [hy_eq, map_sum]; refine Finset.sum_congr rfl fun u _ => by simp
        have heq : geomS σ ∩ {y | ℓ y = 0} = geomS τ := by
          ext y
          constructor
          · rintro ⟨⟨x, hxs, hxp, hxe⟩, hℓy⟩
            refine ⟨x, hxs, fun u hu => Finset.mem_filter.mpr ⟨hxp u hu, ?_⟩, hxe⟩
            change ℓ y = 0 at hℓy
            rw [hℓ_exp y x hxe] at hℓy
            have hsum_σ : ∑ u ∈ σ, x u * ℓ (ψ u) = 0 := by
              rw [← hℓy]
              refine Finset.sum_subset (Finset.subset_univ σ) fun w _ hw => ?_
              have hx0 : x w = 0 := le_antisymm (le_of_not_gt fun h => hw (hxp w h)) (hxs.1 w)
              rw [hx0, zero_mul]
            have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
              mul_nonneg (hxs.1 w) (hℓ_vert w hw)).mp hsum_σ u (hxp u hu)
            exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hu)
          · rintro ⟨x, hxs, hxp, hxe⟩
            refine ⟨⟨x, hxs, fun u hu => (Finset.mem_filter.mp (hxp u hu)).1, hxe⟩, ?_⟩
            change ℓ y = 0
            rw [hℓ_exp y x hxe]
            refine Finset.sum_eq_zero fun u _ => ?_
            by_cases hpos : 0 < x u
            · rw [(Finset.mem_filter.mp (hxp u hpos)).2, mul_zero]
            · have hx0 : x u = 0 := le_antisymm (le_of_not_gt hpos) (hxs.1 u)
              rw [hx0, zero_mul]
        rw [heq] at hne ⊢
        obtain ⟨y, x, hxs, hxp, _⟩ := hne
        obtain ⟨u, hu⟩ := stdSimplex_exists_pos hxs
        exact Finset.mem_image_of_mem _ ((hS_simp σ hσ).2 τ (Finset.filter_subset _ _) ⟨u, hxp u hu⟩) }

  let coordFunc (a : O) : (O → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a
  let dualFuncs (σ : Finset (Fin m)) : Finset ((O → ℝ) →ₗ[ℝ] ℝ) :=
    if h : σ ∈ S then
      let b := Module.Basis.sumExtend (hψ_li σ h)
      letI : Fintype (↥σ ⊕ Module.Basis.sumExtendIndex (hψ_li σ h)) := FiniteDimensional.fintypeBasisIndex b
      Finset.univ.image fun k => b.coord k
    else ∅
  let L : Finset ((O → ℝ) →ₗ[ℝ] ℝ) :=
    (Finset.univ.image coordFunc) ∪ S.biUnion dualFuncs
  have hdef_C0 : ∀ P ∈ C0.cells, DefinableBy L P := by
    intro P hP
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
    let L0 := (Finset.univ.filter fun a : O => e a ∉ σ).image coordFunc
    refine ⟨L0, ∅, ∅, ?_, Finset.empty_subset _, Finset.empty_subset _, ?_⟩
    · intro h hh
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    · ext y
      simp only [geom0, L0, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, false_implies, implies_true, and_true]
      constructor
      · intro hy
        have hlt : σ.card < (Finset.univ : Finset (Fin (n + 2))).card := by
          have := (Finset.mem_filter.mp hσ).2.2; simp; omega
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨⟨hy.1, e.symm i0, le_antisymm (le_of_not_gt fun h => hi0 (hy.2 i0 h)) (hy.1.1 _)⟩, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        change y a = 0
        exact le_antisymm (le_of_not_gt fun h => ha (hy.2 (e a) (by simpa [e] using h))) (hy.1.1 a)
      · rintro ⟨⟨hystd, _⟩, h0⟩
        refine ⟨hystd, fun i hi => ?_⟩
        by_contra hni
        have hz : y (e.symm i) = 0 := h0 _ ⟨e.symm i, by simpa [e] using hni, rfl⟩
        linarith
  have hdef_DS : ∀ P ∈ DS.cells, DefinableBy L P := by
    intro P hP
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
    let b := Module.Basis.sumExtend (hψ_li σ hσ)
    have hfin_sum : Finite (↥σ ⊕ Module.Basis.sumExtendIndex (hψ_li σ hσ)) :=
      (FiniteDimensional.fintypeBasisIndex b).finite
    have hfin_idx : Finite (Module.Basis.sumExtendIndex (hψ_li σ hσ)) :=
      Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex (hψ_li σ hσ) → ↥σ ⊕ _) Sum.inr_injective
    letI : Fintype (Module.Basis.sumExtendIndex (hψ_li σ hσ)) := Fintype.ofFinite _
    have hb_inl : ∀ u : ↥σ, b (inl u) = ψ u.1 := by
      intro u
      dsimp only [b]
      unfold Module.Basis.sumExtend
      rw [Module.Basis.reindex_apply, Module.Basis.coe_extend]
      change (Equiv.Set.sumDiffSubset ((hψ_li σ hσ).linearIndepOn_id.subset_extend (Set.subset_univ _))
        (Sum.inl (Equiv.ofInjective (fun u : ↥σ => ψ u.1) (hψ_li σ hσ).injective u))).1 = ψ u.1
      rw [Equiv.Set.sumDiffSubset_apply_inl]
      rfl
    let L0 := (Finset.univ : Finset (Module.Basis.sumExtendIndex (hψ_li σ hσ))).image fun k => b.coord (inr k)
    let Lp := (Finset.univ : Finset ↥σ).image fun u => b.coord (inl u)
    have hcoord_in_L : ∀ idx, b.coord idx ∈ L := by
      intro idx
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, hσ, ?_⟩)
      dsimp only [dualFuncs]
      rw [dif_pos hσ]
      exact Finset.mem_image_of_mem _ (@Finset.mem_univ _ (FiniteDimensional.fintypeBasisIndex b) idx)
    refine ⟨L0, Lp, ∅, ?_, ?_, Finset.empty_subset _, ?_⟩
    · intro h hh; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh; exact hcoord_in_L (inr k)
    · intro h hh; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hh; exact hcoord_in_L (inl u)
    · ext y
      simp only [geomS, L0, Lp, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, false_implies, implies_true, and_true]
      constructor
      · rintro ⟨x, hxstd, hxsupp, hxe⟩
        have hxR : x ∈ R := ⟨hxstd, σ, hσ, hxsupp⟩
        have hy_eq : y = ∑ u : ↥σ, x u.1 • b (inl u) := by
          ext a
          rw [hxe a, Finset.sum_apply]
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by
            have hx0 : x w = 0 := le_antisymm (le_of_not_gt fun h => hw (hxsupp w h)) (hxstd.1 w)
            rw [hx0, zero_mul])]
          rw [← Finset.sum_attach σ (fun w => x w * ψ w a)]
          refine Finset.sum_congr rfl fun u _ => by simp [hb_inl u]
        have hyB : y ∈ B := by
          have : (hΨ ⟨x, hxR⟩).1 = y := by ext a; rw [hΨeq ⟨x, hxR⟩ a, ← hxe a]
          rw [← this]; exact (hΨ ⟨x, hxR⟩).2
        refine ⟨hyB, ?_, ?_⟩
        · rintro _ ⟨k, rfl⟩
          rw [hy_eq, map_sum]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by simp), smul_zero]
        · rintro _ ⟨u, rfl⟩
          rw [hy_eq, map_sum, Finset.sum_eq_single u]
          · rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
            exact hxstd.1 u.1
          · intro v _ hvu
            rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by intro h; exact hvu (Sum.inl.inj h).symm), smul_zero]
          · intro h; exact absurd (Finset.mem_univ u) h
      · rintro ⟨⟨hystd, _⟩, h0, hp⟩
        have hy_repr : y = ∑ u : ↥σ, b.coord (inl u) y • ψ u.1 := by
          have hsum := b.sum_repr y
          rw [Fintype.sum_sum_type] at hsum
          have hright : ∑ k : Module.Basis.sumExtendIndex (hψ_li σ hσ), b.repr y (inr k) • b (inr k) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk0 : b.coord (inr k) y = 0 := h0 _ ⟨k, rfl⟩
            change b.coord (inr k) y • b (inr k) = 0
            rw [hk0, zero_smul]
          rw [hright, add_zero] at hsum
          conv_lhs => rw [← hsum]
          refine Finset.sum_congr rfl fun u _ => by rw [hb_inl u]; rfl
        have hsum_one : ∑ u : ↥σ, b.coord (inl u) y = 1 := by
          have h1 : ∑ a : O, y a = 1 := hystd.2
          rw [hy_repr] at h1
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
          rw [Finset.sum_comm] at h1
          have hterm : ∀ u : ↥σ, ∑ a : O, b.coord (inl u) y * ψ u.1 a = b.coord (inl u) y := by
            intro u; rw [← Finset.mul_sum]
            have huS : {u.1} ∈ S := (hS_simp σ hσ).2 {u.1} (Finset.singleton_subset_iff.mpr u.2) (Finset.singleton_nonempty _)
            rw [(hψ_mem_B u.1 huS).1.2, mul_one]
          simp_rw [hterm] at h1
          exact h1
        let x : Fin m → ℝ := fun w => if h : w ∈ σ then b.coord (inl ⟨w, h⟩) y else 0
        refine ⟨x, ⟨fun w => by
          dsimp only [x]; split_ifs with hw
          · exact hp _ ⟨⟨w, hw⟩, rfl⟩
          · exact le_rfl, ?_⟩, fun w hw => by
          dsimp only [x] at hw; split_ifs at hw with h; exact h; linarith, fun a => ?_⟩
        · rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [x, hw])]
          rw [← Finset.sum_attach σ (fun w => x w)]
          simpa [x] using hsum_one
        · conv_lhs => rw [hy_repr]
          rw [Finset.sum_apply]
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [x, hw])]
          rw [← Finset.sum_attach σ (fun w => x w * ψ w a)]
          refine Finset.sum_congr rfl fun u _ => by simp [x, u.2]

  let hs := L.toList
  have hhs_mem : ∀ h ∈ hs, h ∈ L := fun h hh => Finset.mem_toList.mp hh
  let C0' := sliceList C0 hs
  let DS' := sliceList DS hs
  have hcells_eq : C0'.cells = DS'.cells := by
    refine cells_eq_of_sliced L C0' DS'
      (sliceList_definable L hs hhs_mem C0 hdef_C0)
      (sliceList_definable L hs hhs_mem DS hdef_DS)
      (fun P hP h hh => sliceList_not_cut hs C0 h (Or.inl (Finset.mem_toList.mpr hh)) P hP)
      (fun P hP h hh => sliceList_not_cut hs DS h (Or.inl (Finset.mem_toList.mpr hh)) P hP)

  have h1 : Q (n + 2) S0 f0 ↔ QType Q S0 f0 := (QType_iff_Q hW_dc hQ S0 f0 hS0_simp).symm
  have h2 : QType Q S0 f0 ↔ QType Q (orderComplex (α := {s : Finset (Fin (n + 2)) // s ∈ S0}))
      (fun σ => f0 (σ.1.min' (hS0_simp σ.1 σ.2).1)) :=
    barycentric_subdiv_Q hW_dc hQ S0 f0 hS0_simp (fun σ => σ.1.min' (hS0_simp σ.1 σ.2).1)
      (fun σ => Finset.min'_mem _ _)
  let emb0 : {s : Finset (Fin (n + 2)) // s ∈ S0} ↪ {P : Set (O → ℝ) // P ∈ C0.cells} :=
    ⟨fun σ => ⟨geom0 σ.1, Finset.mem_image_of_mem _ σ.2⟩, fun a b hab =>
      have hsub := congrArg Subtype.val hab
      Subtype.ext (Finset.Subset.antisymm
        ((hgeom0_sub a.1 a.2 b.1 b.2).mp hsub.subset)
        ((hgeom0_sub b.1 b.2 a.1 a.2).mp hsub.symm.subset))⟩
  have hemb0_img : (orderComplex (α := {s : Finset (Fin (n + 2)) // s ∈ S0})).image (image emb0) =
      orderComplex (α := {P : Set (O → ℝ) // P ∈ C0.cells}) := by
    ext s; simp only [Finset.mem_image, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨htne.image _, fun x hx y hy => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rcases htcmp a ha b hb with hle | hge
      · exact Or.inl ((hgeom0_sub a.1 a.2 b.1 b.2).mpr hle)
      · exact Or.inr ((hgeom0_sub b.1 b.2 a.1 a.2).mpr hge)
    · rintro ⟨hsne, hscmp⟩
      let t := univ.filter fun σ : {s : Finset (Fin (n + 2)) // s ∈ S0} => emb0 σ ∈ s
      have htsurj : ∀ P : {P : Set (O → ℝ) // P ∈ C0.cells}, ∃ σ, emb0 σ = P := by
        intro P; obtain ⟨σ, hσ, hPeq⟩ := Finset.mem_image.mp P.2
        exact ⟨⟨σ, hσ⟩, Subtype.ext hPeq⟩
      have ht_eq : t.image emb0 = s := by
        ext P; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨σ, hσ, rfl⟩; exact hσ
        · intro hP; obtain ⟨σ, rfl⟩ := htsurj P; exact ⟨σ, hP, rfl⟩
      have htne : t.Nonempty := by
        obtain ⟨P, hP⟩ := hsne; rw [← ht_eq] at hP
        obtain ⟨σ, hσ, _⟩ := Finset.mem_image.mp hP; exact ⟨σ, hσ⟩
      refine ⟨t, ⟨htne, fun a ha b hb => ?_⟩, ht_eq⟩
      rcases hscmp (emb0 a) (Finset.mem_filter.mp ha).2 (emb0 b) (Finset.mem_filter.mp hb).2 with hle | hge
      · exact Or.inl ((hgeom0_sub a.1 a.2 b.1 b.2).mp hle)
      · exact Or.inr ((hgeom0_sub b.1 b.2 a.1 a.2).mp hge)
  have hOC0_simp : IsSimpMap W (orderComplex (α := {s : Finset (Fin (n + 2)) // s ∈ S0}))
      (fun σ => f0 (σ.1.min' (hS0_simp σ.1 σ.2).1)) := by
    intro s hs
    rw [mem_orderComplex] at hs
    refine ⟨hs.1, fun t hts ht => mem_orderComplex.mpr ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩, ?_⟩
    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s (fun x => x.1.card) hs.1
    refine hW_dc _ (hS0_simp xmax.1 xmax.2).2.2 _ ?_ (hs.1.image _)
    intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxsub : x.1 ⊆ xmax.1 := by
      rcases hs.2 x hx xmax hxmax with h1 | h2
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
    exact Finset.mem_image_of_mem f0 (hxsub (Finset.min'_mem _ _))
  have h3 : QType Q (orderComplex (α := {s : Finset (Fin (n + 2)) // s ∈ S0}))
      (fun σ => f0 (σ.1.min' (hS0_simp σ.1 σ.2).1)) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0.cells})) (fun P => Fcell P.1) := by
    rw [← hemb0_img]
    exact QType_of_inj hW_dc hQ emb0 _ _ _ hOC0_simp
      (fun σ => by change f0 (pickIdx (geom0 σ.1)) = _; rw [hgeom0_pick σ])
  have h4 : QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0.cells})) (fun P => Fcell P.1) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0'.cells})) (fun P => Fcell P.1) :=
    sliceList_Q hQ Fcell hFcell hs C0

  let embEq : {P : Set (O → ℝ) // P ∈ C0'.cells} ↪ {P : Set (O → ℝ) // P ∈ DS'.cells} :=
    ⟨fun P => ⟨P.1, by rw [← hcells_eq]; exact P.2⟩, fun a b h =>
      Subtype.ext (congrArg (Subtype.val : {P : Set (O → ℝ) // P ∈ DS'.cells} → Set (O → ℝ)) h)⟩
  have hOC_C0'_simp : IsSimpMap W (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0'.cells})) (fun P => Fcell P.1) := by
    intro s hs
    rw [mem_orderComplex] at hs
    refine ⟨hs.1, fun t hts ht => mem_orderComplex.mpr ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩, ?_⟩
    let score (x : {P : Set (O → ℝ) // P ∈ C0'.cells}) : ℕ := (s.filter fun y => y.1 ⊆ x.1).card
    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s score hs.1
    have hall_sub : ∀ y ∈ s, y.1 ⊆ xmax.1 := by
      intro y hy
      rcases hs.2 y hy xmax hxmax with hle | hge
      · exact hle
      · by_contra hnot
        have hsub : s.filter (fun z => z.1 ⊆ xmax.1) ⊂ s.filter (fun z => z.1 ⊆ y.1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hge⟩, fun heq => ?_⟩
          have : y ∈ s.filter (fun z => z.1 ⊆ xmax.1) := heq ▸ Finset.mem_filter.mpr ⟨hy, subset_rfl⟩
          exact hnot (Finset.mem_filter.mp this).2
        have hlt := Finset.card_lt_card hsub
        have := hmax y hy; dsimp only [score] at this; omega
    obtain ⟨a0, ha0⟩ := C0'.sub_facet xmax.1 xmax.2
    have hfacW : (univ.erase a0).image f0_O ∈ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_er : (univ.erase a0).card = n + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega
      refine ⟨(Finset.card_pos.mp (by omega)).image _, Finset.card_image_le.trans (by omega), fun a b ha hb => ?_⟩
      obtain ⟨o1, _, ho1⟩ := Finset.mem_image.mp ha; obtain ⟨o2, _, ho2⟩ := Finset.mem_image.mp hb
      cases o1 <;> cases o2 <;> simp [f0_O] at ho1 ho2; rw [← ho1, ← ho2]
    refine hW_dc _ hfacW _ ?_ (hs.1.image _)
    intro v hv; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact hFcell y.1 a0 (C0'.nonempty y.1 y.2) ((hall_sub y hy).trans ha0)
  have hembEq_img : (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0'.cells})).image (image embEq) =
      orderComplex (α := {P : Set (O → ℝ) // P ∈ DS'.cells}) := by
    ext s; simp only [Finset.mem_image, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨htne.image _, fun x hx y hy => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact htcmp a ha b hb
    · rintro ⟨hsne, hscmp⟩
      let t := univ.filter fun P : {P : Set (O → ℝ) // P ∈ C0'.cells} => embEq P ∈ s
      have ht_eq : t.image embEq = s := by
        ext P; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, heq⟩ => heq ▸ ha, fun hP => ⟨⟨P.1, hcells_eq.symm ▸ P.2⟩, hP, rfl⟩⟩
      have htne : t.Nonempty := by
        obtain ⟨P, hP⟩ := hsne; rw [← ht_eq] at hP
        obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hP; exact ⟨a, ha⟩
      exact ⟨t, ⟨htne, fun a ha b hb => hscmp (embEq a) (Finset.mem_filter.mp ha).2 (embEq b) (Finset.mem_filter.mp hb).2⟩, ht_eq⟩
  have h5 : QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0'.cells})) (fun P => Fcell P.1) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ DS'.cells})) (fun P => Fcell P.1) := by
    rw [← hembEq_img]
    exact QType_of_inj hW_dc hQ embEq _ _ _ hOC_C0'_simp (fun _ => rfl)
  have h6 : QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ DS.cells})) (fun P => Fcell P.1) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ DS'.cells})) (fun P => Fcell P.1) :=
    sliceList_Q hQ Fcell hFcell hs DS
  let embS : {s : Finset (Fin m) // s ∈ S} ↪ {P : Set (O → ℝ) // P ∈ DS.cells} :=
    ⟨fun σ => ⟨geomS σ.1, Finset.mem_image_of_mem _ σ.2⟩, fun a b hab =>
      have hsub := congrArg Subtype.val hab
      Subtype.ext (Finset.Subset.antisymm
        ((hgeomS_sub a.1 a.2 b.1 b.2).mp hsub.subset)
        ((hgeomS_sub b.1 b.2 a.1 a.2).mp hsub.symm.subset))⟩
  have hembS_img : (orderComplex (α := {s : Finset (Fin m) // s ∈ S})).image (image embS) =
      orderComplex (α := {P : Set (O → ℝ) // P ∈ DS.cells}) := by
    ext s; simp only [Finset.mem_image, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨htne.image _, fun x hx y hy => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rcases htcmp a ha b hb with hle | hge
      · exact Or.inl ((hgeomS_sub a.1 a.2 b.1 b.2).mpr hle)
      · exact Or.inr ((hgeomS_sub b.1 b.2 a.1 a.2).mpr hge)
    · rintro ⟨hsne, hscmp⟩
      let t := univ.filter fun σ : {s : Finset (Fin m) // s ∈ S} => embS σ ∈ s
      have htsurj : ∀ P : {P : Set (O → ℝ) // P ∈ DS.cells}, ∃ σ, embS σ = P := by
        intro P; obtain ⟨σ, hσ, hPeq⟩ := Finset.mem_image.mp P.2
        exact ⟨⟨σ, hσ⟩, Subtype.ext hPeq⟩
      have ht_eq : t.image embS = s := by
        ext P; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨σ, hσ, rfl⟩; exact hσ
        · intro hP; obtain ⟨σ, rfl⟩ := htsurj P; exact ⟨σ, hP, rfl⟩
      have htne : t.Nonempty := by
        obtain ⟨P, hP⟩ := hsne; rw [← ht_eq] at hP
        obtain ⟨σ, hσ, _⟩ := Finset.mem_image.mp hP; exact ⟨σ, hσ⟩
      refine ⟨t, ⟨htne, fun a ha b hb => ?_⟩, ht_eq⟩
      rcases hscmp (embS a) (Finset.mem_filter.mp ha).2 (embS b) (Finset.mem_filter.mp hb).2 with hle | hge
      · exact Or.inl ((hgeomS_sub a.1 a.2 b.1 b.2).mp hle)
      · exact Or.inr ((hgeomS_sub b.1 b.2 a.1 a.2).mp hge)
  have hOCS_simp : IsSimpMap W (orderComplex (α := {s : Finset (Fin m) // s ∈ S})) (fun σ => f1 (pickS σ)) := by
    intro s hs
    rw [mem_orderComplex] at hs
    refine ⟨hs.1, fun t hts ht => mem_orderComplex.mpr ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩, ?_⟩
    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s (fun x => x.1.card) hs.1
    refine hW_dc _ (hSf1_simp xmax.1 xmax.2).2.2 _ ?_ (hs.1.image _)
    intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxsub : x.1 ⊆ xmax.1 := by
      rcases hs.2 x hx xmax hxmax with h1 | h2
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
    exact Finset.mem_image_of_mem f1 (hxsub (hpickS_mem x))
  have h7 : QType Q (orderComplex (α := {s : Finset (Fin m) // s ∈ S})) (fun σ => f1 (pickS σ)) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ DS.cells})) (fun P => Fcell P.1) := by
    rw [← hembS_img]
    exact QType_of_inj hW_dc hQ embS _ _ _ hOCS_simp
      (fun σ => by change f0 (pickIdx (geomS σ.1)) = f0 (pickIdx {ψ (pickS σ)}); rw [hgeomS_pick σ])
  have h8 : QType Q S f1 ↔ QType Q (orderComplex (α := {s : Finset (Fin m) // s ∈ S})) (fun σ => f1 (pickS σ)) :=
    barycentric_subdiv_Q hW_dc hQ S f1 hSf1_simp pickS hpickS_mem
  have h9 : QType Q S f1 ↔ Q m S f1 := QType_iff_Q hW_dc hQ S f1 hSf1_simp
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.symm.trans (h7.symm.trans (h8.symm.trans h9)))))))

end GeometricBridgeAndHomotopy

section Kit

open Classical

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

private noncomputable def Img {V Z : Type} [Fintype Z] (a : V → Z) (C : Finset (Finset V)) : Finset (Finset Z) :=
  univ.filter fun s => ∃ w ∈ C, ∀ y, y ∈ s ↔ ∃ v ∈ w, a v = y

private lemma mem_Img {V Z : Type} [Fintype Z] {a : V → Z} {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img a C ↔ ∃ w ∈ C, ∀ y, y ∈ s ↔ ∃ v ∈ w, a v = y := by
  simp [Img]

private lemma image_mem_Img {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} {C : Finset (Finset V)} {w : Finset V} (h : w ∈ C) :
    w.image a ∈ Img a C := mem_Img.mpr ⟨w, h, fun y => Finset.mem_image⟩

private lemma mem_Img_iff {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img a C ↔ ∃ w ∈ C, w.image a = s := by
  rw [mem_Img]
  constructor
  · rintro ⟨w, h, h'⟩; exact ⟨w, h, by ext y; rw [h', Finset.mem_image]⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨w, h, fun y => Finset.mem_image⟩

private lemma simp_Img {V Z : Type} [Fintype Z] {a : V → Z} {C : Finset (Finset V)} (hC : Simp C) : Simp (Img a C) := by
  intro s hs
  obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
  refine ⟨(hC w hw).1.image a, fun t hts ht => mem_Img.mpr ⟨w.filter fun v => a v ∈ t, ?_, ?_⟩⟩
  · refine (hC w hw).2 _ (Finset.filter_subset _ _) ?_
    obtain ⟨y, hy⟩ := ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hy)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2

private lemma Img_Img {V Z Y : Type} [Fintype Z] [Fintype Y] (a : V → Z) (b : Z → Y) (C : Finset (Finset V)) :
    Img b (Img a C) = Img (b ∘ a) C := by
  ext s
  rw [mem_Img_iff, mem_Img_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hw
    exact ⟨u, hu, (Finset.image_image).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.image a, image_mem_Img hu, Finset.image_image⟩

private lemma image_mem_iff {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} (ha : Injective a) {C : Finset (Finset V)} {w : Finset V} :
    w.image a ∈ Img a C ↔ w ∈ C := by
  constructor
  · intro h
    obtain ⟨u, hu, h'⟩ := mem_Img_iff.mp h
    rwa [← Finset.image_injective ha h']
  · exact image_mem_Img

private lemma EC_Img {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) {C C' : Finset (Finset V)} (h : EC C C') :
    EC (Img a C) (Img a C') := by
  obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, rfl⟩ := h
  refine ⟨simp_Img hC, σ.image a, τ.image a, image_mem_Img h1, image_mem_Img h2, ?_, ?_, ?_, ?_⟩
  · exact (Finset.image_ssubset_image ha).mpr h3
  · rw [Finset.card_image_of_injective _ ha, Finset.card_image_of_injective _ ha, h4]
  · intro ρ hρ hτρ
    obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hρ
    rw [h5 u hu ((Finset.image_ssubset_image ha).mp hτρ)]
  · ext s
    rw [Finset.mem_erase, Finset.mem_erase]
    constructor
    · intro hs
      obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hs
      rw [Finset.mem_erase, Finset.mem_erase] at hu
      exact ⟨fun h => hu.1 (Finset.image_injective ha h), fun h => hu.2.1 (Finset.image_injective ha h), image_mem_Img hu.2.2⟩
    · rintro ⟨h6, h7, h8⟩
      obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp h8
      exact image_mem_Img (Finset.mem_erase.mpr ⟨fun h => h6 (h ▸ rfl), Finset.mem_erase.mpr ⟨fun h => h7 (h ▸ rfl), hu⟩⟩)

private lemma Red_Img {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) {C C' : Finset (Finset V)} (h : Red C C') :
    Red (Img a C) (Img a C') :=
  by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (EC_Img ha h)

variable {V ι L : Type} [Fintype V] [Fintype ι] [Fintype L] [LinearOrder L]

private def Base (X : Finset (Finset V)) (s : Finset (V ⊕ ι × Option L)) : Prop := ∃ w ∈ X, ∀ y ∈ s, ∃ v ∈ w, y = inl v
private def Cone (S : ι → Finset (Finset L)) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∀ y ∈ s, y = inr (i, none) ∨ ∃ u ∈ σ, y = inr (i, some u)
private def Cyl (S : ι → Finset (Finset L)) (f : ι → L → V) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∃ t, ∀ y ∈ s, (∃ u ∈ σ, u ≤ t ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, t ≤ u ∧ y = inl (f i u)
private def Cyl2 (S : ι → Finset (Finset L)) (f f' : ι → L → V) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∃ t, ∀ y ∈ s, (∃ u ∈ σ, u ≤ t ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, t ≤ u ∧ (y = inl (f i u) ∨ y = inl (f' i u))

private noncomputable def Att (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f : ι → L → V) :
    Finset (Finset (V ⊕ ι × Option L)) :=
  univ.filter fun s => s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl S f s)
private noncomputable def Dbl (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f f' : ι → L → V) :
    Finset (Finset (V ⊕ ι × Option L)) :=
  univ.filter fun s => s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl2 S f f' s)

private lemma mem_Att {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {s} :
    s ∈ Att X S f ↔ s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl S f s) := by simp [Att]
private lemma mem_Dbl {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V} {s} :
    s ∈ Dbl X S f f' ↔ s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl2 S f f' s) := by simp [Dbl]

private lemma Base.mono {X : Finset (Finset V)} {s t : Finset (V ⊕ ι × Option L)} (h : Base X s) (hts : t ⊆ s) : Base X t := by
  obtain ⟨w, hw, h⟩ := h; exact ⟨w, hw, fun y hy => h y (hts hy)⟩
private lemma Cone.mono {S : ι → Finset (Finset L)} {s t : Finset (V ⊕ ι × Option L)} (h : Cone S s) (hts : t ⊆ s) : Cone S t := by
  obtain ⟨i, w, hw, h⟩ := h; exact ⟨i, w, hw, fun y hy => h y (hts hy)⟩
private lemma Cyl.mono {S : ι → Finset (Finset L)} {f : ι → L → V} {s t : Finset (V ⊕ ι × Option L)} (h : Cyl S f s) (hts : t ⊆ s) : Cyl S f t := by
  obtain ⟨i, w, hw, k, h⟩ := h; exact ⟨i, w, hw, k, fun y hy => h y (hts hy)⟩
private lemma Cyl2.mono {S : ι → Finset (Finset L)} {f f' : ι → L → V} {s t : Finset (V ⊕ ι × Option L)} (h : Cyl2 S f f' s) (hts : t ⊆ s) : Cyl2 S f f' t := by
  obtain ⟨i, w, hw, k, h⟩ := h; exact ⟨i, w, hw, k, fun y hy => h y (hts hy)⟩

private lemma simp_Att {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} : Simp (Att X S f) := by
  intro s hs
  obtain ⟨h, h'⟩ := mem_Att.mp hs
  exact ⟨h, fun t hts ht => mem_Att.mpr ⟨ht, h'.imp (·.mono hts) (Or.imp (·.mono hts) (·.mono hts))⟩⟩
private lemma simp_Dbl {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V} : Simp (Dbl X S f f') := by
  intro s hs
  obtain ⟨h, h'⟩ := mem_Dbl.mp hs
  exact ⟨h, fun t hts ht => mem_Dbl.mpr ⟨ht, h'.imp (·.mono hts) (Or.imp (·.mono hts) (·.mono hts))⟩⟩

private lemma Dbl_comm (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f f' : ι → L → V) : Dbl X S f f' = Dbl X S f' f := by
  ext s
  rw [mem_Dbl, mem_Dbl]
  have : Cyl2 S f f' s ↔ Cyl2 S f' f s := by
    unfold Cyl2
    simp only [or_comm (a := _ = inl (f _ _))]
  rw [this]

private noncomputable def nv (s : Finset (V ⊕ ι × Option L)) : Finset (ι × L) := univ.filter fun p => inr (p.1, some p.2) ∈ s

private lemma mem_nv {s : Finset (V ⊕ ι × Option L)} {p} : p ∈ nv s ↔ inr (p.1, some p.2) ∈ s := by simp [nv]

private noncomputable def tg (z : V ⊕ ι × Option L) (f : ι → L → V) (K : (Finset (ι × L))ᵒᵈ) : V ⊕ ι × Option L :=
  if h : ∃ p ∈ OrderDual.ofDual K, ∀ q ∈ OrderDual.ofDual K, q.2 ≤ p.2 then inl (f h.choose.1 h.choose.2) else z

private lemma tg_spec (z : V ⊕ ι × Option L) (f : ι → L → V) {s : Finset (V ⊕ ι × Option L)} (h : (nv s).Nonempty) :
    ∃ p ∈ nv s, (∀ q ∈ nv s, q.2 ≤ p.2) ∧ tg z f (OrderDual.toDual (nv s)) = inl (f p.1 p.2) := by
  have h' : ∃ p ∈ OrderDual.ofDual (OrderDual.toDual (nv s)), ∀ q ∈ OrderDual.ofDual (OrderDual.toDual (nv s)), q.2 ≤ p.2 :=
    Finset.exists_max_image (nv s) (fun p => p.2) h
  refine ⟨h'.choose, h'.choose_spec.1, h'.choose_spec.2, ?_⟩
  unfold tg
  rw [dif_pos h']

private lemma nv_insert (s : Finset (V ⊕ ι × Option L)) (v : V) : nv (insert (inl v) s) = nv s := by
  ext p; simp [mem_nv]
private lemma nv_erase (s : Finset (V ⊕ ι × Option L)) (v : V) : nv (s.erase (inl v)) = nv s := by
  ext p; simp [mem_nv]
private lemma nv_mono {s s' : Finset (V ⊕ ι × Option L)} (h : s ⊆ s') : OrderDual.toDual (nv s') ≤ OrderDual.toDual (nv s) := by
  rw [OrderDual.toDual_le_toDual]
  intro p hp; exact mem_nv.mpr (h (mem_nv.mp hp))

private lemma red_Dbl {Q : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Q, ∀ u ∈ σ, f i u ∈ w ∧ f' i u ∈ w) : Red (Dbl Q S f f') (Att Q S f) := by
  rcases isEmpty_or_nonempty (V ⊕ ι × Option L) with he | ⟨⟨z⟩⟩
  · have : Dbl Q S f f' = Att Q S f := by
      ext s
      rw [mem_Dbl, mem_Att]
      constructor
      · rintro ⟨⟨y, _⟩, _⟩; exact he.elim y
      · rintro ⟨⟨y, _⟩, _⟩; exact he.elim y
    rw [this]
  have key : ∀ s ∈ Dbl Q S f f', s ∉ Att Q S f → ∃ i, ∃ σ ∈ S i, ∃ u₀ ∈ σ, inr (i, some u₀) ∈ s ∧
      tg z f (OrderDual.toDual (nv s)) = inl (f i u₀) ∧
      ∀ y ∈ s, (∃ u ∈ σ, u ≤ u₀ ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, u₀ ≤ u ∧ (y = inl (f i u) ∨ y = inl (f' i u)) := by
    intro s hs hsn
    obtain ⟨hne, hb | hc | ⟨i, σ, hσ, t, h⟩⟩ := mem_Dbl.mp hs
    · exact (hsn (mem_Att.mpr ⟨hne, Or.inl hb⟩)).elim
    · exact (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl hc)⟩)).elim
    · have hK : (nv s).Nonempty := by
        by_contra hK
        rw [Finset.not_nonempty_iff_eq_empty] at hK
        obtain ⟨w, hw, hw'⟩ := hf i σ hσ
        refine hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w, hw, fun y hy => ?_⟩⟩)
        rcases h y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl | rfl⟩
        · have : (i, u) ∈ nv s := mem_nv.mpr hy
          rw [hK] at this; exact absurd this (Finset.notMem_empty _)
        · exact ⟨_, (hw' u hu).1, rfl⟩
        · exact ⟨_, (hw' u hu).2, rfl⟩
      obtain ⟨⟨i', u₀⟩, hp, hmax, htg⟩ := tg_spec z f hK
      have hp' := mem_nv.mp hp
      rcases h _ hp' with ⟨u, hu, hut, he⟩ | ⟨u, _, _, he | he⟩
      · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨i', σ, hσ, u₀, hu, hp', htg, fun y hy => ?_⟩
        rcases h y hy with ⟨v, hv, _, rfl⟩ | ⟨v, hv, htv, h''⟩
        · exact Or.inl ⟨v, hv, hmax (i', v) (mem_nv.mpr hy), rfl⟩
        · exact Or.inr ⟨v, hv, hut.trans htv, h''⟩
      · simp at he
      · simp at he
  refine matchRed simp_Dbl simp_Att ?_ (fun s => OrderDual.toDual (nv s)) (tg z f) (fun s s' h => nv_mono h) ?_ ?_
  · intro s hs
    obtain ⟨h, h'⟩ := mem_Att.mp hs
    refine mem_Dbl.mpr ⟨h, h'.imp id (Or.imp id ?_)⟩
    rintro ⟨i, σ, hσ, t, h⟩
    exact ⟨i, σ, hσ, t, fun y hy => (h y hy).imp id fun ⟨u, h1, h2, h3⟩ => ⟨u, h1, h2, Or.inl h3⟩⟩
  · intro s hs hsn
    obtain ⟨i, σ, hσ, u₀, hu₀, h1, h2, h3⟩ := key s hs hsn
    rw [h2]
    refine ⟨mem_Dbl.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr ⟨i, σ, hσ, u₀, fun y hy => ?_⟩)⟩, by rw [nv_insert]⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inr ⟨u₀, hu₀, le_rfl, Or.inl rfl⟩
    · exact h3 y hy
  · intro s hs hsn
    obtain ⟨i, σ, hσ, u₀, hu₀, h1, h2, h3⟩ := key s hs hsn
    rw [h2]
    have hmem : inr (i, some u₀) ∈ s.erase (inl (f i u₀)) := Finset.mem_erase.mpr ⟨by simp, h1⟩
    refine ⟨⟨_, hmem⟩, fun hA => hsn ?_, by rw [nv_erase]⟩
    have hle : ∀ u, inr (i, some u) ∈ s → u ≤ u₀ := by
      intro u hu
      rcases h3 _ hu with ⟨v, _, hv, he⟩ | ⟨v, _, _, he | he⟩
      · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at he
        exact he ▸ hv
      · simp at he
      · simp at he
    obtain ⟨_, ⟨w, _, hb⟩ | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp hA
    · obtain ⟨v, _, hv⟩ := hb _ hmem; simp at hv
    · have hu₀' : i = i' ∧ u₀ ∈ σ' := by
        rcases hc _ hmem with h | ⟨u, hu, h⟩
        · simp at h
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h
          exact ⟨h.1, h.2 ▸ hu⟩
      obtain ⟨rfl, hu₀'⟩ := hu₀'
      refine mem_Att.mpr ⟨⟨_, h1⟩, Or.inr (Or.inr ⟨i, σ', hσ', u₀, fun y hy => ?_⟩)⟩
      by_cases hyf : y = inl (f i u₀)
      · exact Or.inr ⟨u₀, hu₀', le_rfl, hyf⟩
      · rcases hc y (Finset.mem_erase.mpr ⟨hyf, hy⟩) with rfl | ⟨u, hu, rfl⟩
        · rcases h3 _ hy with ⟨u, _, _, h⟩ | ⟨u, _, _, h | h⟩ <;> simp at h
        · exact Or.inl ⟨u, hu, hle u hy, rfl⟩
    · have hu₀' : i = i' ∧ u₀ ∈ σ' ∧ u₀ ≤ t := by
        rcases hc _ hmem with ⟨u, hu, hut, h⟩ | ⟨u, _, _, h⟩
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h
          exact ⟨h.1, h.2 ▸ hu, h.2 ▸ hut⟩
        · simp at h
      obtain ⟨rfl, hu₀', hut⟩ := hu₀'
      refine mem_Att.mpr ⟨⟨_, h1⟩, Or.inr (Or.inr ⟨i, σ', hσ', u₀, fun y hy => ?_⟩)⟩
      by_cases hyf : y = inl (f i u₀)
      · exact Or.inr ⟨u₀, hu₀', le_rfl, hyf⟩
      · rcases hc y (Finset.mem_erase.mpr ⟨hyf, hy⟩) with ⟨u, hu, _, rfl⟩ | ⟨u, hu, htu, rfl⟩
        · exact Or.inl ⟨u, hu, hle u hy, rfl⟩
        · exact Or.inr ⟨u, hu, hut.trans htu, rfl⟩

private lemma inl_mem_Att {X : Finset (Finset V)} (hX : Simp X) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) {σ : Finset V} (hσ : σ.Nonempty) :
    σ.image inl ∈ Att X S f ↔ σ ∈ X := by
  constructor
  · intro h
    have hin : ∀ v ∈ σ, (inl v : V ⊕ ι × Option L) ∈ σ.image inl := fun v hv => Finset.mem_image_of_mem _ hv
    obtain ⟨_, ⟨w, hw, hb⟩ | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp h
    · refine (hX w hw).2 σ (fun v hv => ?_) hσ
      obtain ⟨v', hv', he⟩ := hb _ (hin v hv)
      rw [inl.injEq] at he; exact he ▸ hv'
    · obtain ⟨v, hv⟩ := hσ
      rcases hc _ (hin v hv) with h | ⟨u, _, h⟩ <;> simp at h
    · obtain ⟨w, hw, hw'⟩ := hf i' σ' hσ'
      refine (hX w hw).2 σ (fun v hv => ?_) hσ
      rcases hc _ (hin v hv) with ⟨u, _, _, h⟩ | ⟨u, hu, _, h⟩
      · simp at h
      · rw [inl.injEq] at h; exact h ▸ hw' u hu
  · intro h
    refine mem_Att.mpr ⟨hσ.image _, Or.inl ⟨σ, h, fun y hy => ?_⟩⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, rfl⟩

private lemma base_eq {X : Finset (Finset V)} (hX : Simp X) {s : Finset (V ⊕ ι × Option L)} (hs : s.Nonempty)
    (h : Base X s) : ∃ w ∈ X, s = w.image inl := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w.filter fun v => inl v ∈ s, (hX w hw).2 _ (Finset.filter_subset _ _) ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hs
    obtain ⟨v, hv, rfl⟩ := h y hy
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩⟩
  · ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := h y hy
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2

private lemma red_Att {Q X : Finset (Finset V)} (hX : Simp X) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) (h : Red Q X) : Red (Att Q S f) (Att X S f) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hE hR ih =>
    rename_i C C'
    refine Relation.ReflTransGen.head ?_ ih
    have hC'X := Red.sub hR
    have hC' := hE.simp
    have hCC := hE.sub
    obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
    have hσ' : σ ∉ C' := by rw [hdef]; simp
    have hτ' : τ ∉ C' := by rw [hdef]; simp
    have hfC : ∀ i, ∀ σ ∈ S i, ∃ w ∈ C, ∀ u ∈ σ, f i u ∈ w := fun i σ hσ => by
      obtain ⟨w, hw, h⟩ := hf i σ hσ; exact ⟨w, hCC (hC'X hw), h⟩
    have hfC' : ∀ i, ∀ σ ∈ S i, ∃ w ∈ C', ∀ u ∈ σ, f i u ∈ w := fun i σ hσ => by
      obtain ⟨w, hw, h⟩ := hf i σ hσ; exact ⟨w, hC'X hw, h⟩
    have hin : Injective (inl : V → V ⊕ ι × Option L) := inl_injective
    refine EC_mk simp_Att (σ.image inl) (τ.image inl) ((inl_mem_Att hC hfC (hC σ h1).1).mpr h1)
      ((inl_mem_Att hC hfC (hC τ h2).1).mpr h2) ((Finset.image_ssubset_image hin).mpr h3) ?_ ?_ ?_
    · rw [Finset.card_image_of_injective _ hin, Finset.card_image_of_injective _ hin, h4]
    · intro ρ hρ hτρ
      obtain ⟨hne, hb | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp hρ
      · obtain ⟨w, hw, rfl⟩ := base_eq hC hne hb
        rw [h5 w hw ((Finset.image_ssubset_image hin).mp hτρ)]
      · obtain ⟨v, hv⟩ := (hC τ h2).1
        rcases hc _ (hτρ.subset (Finset.mem_image_of_mem _ hv)) with h | ⟨u, _, h⟩ <;> simp at h
      · obtain ⟨w, hw, hw'⟩ := hfC' i' σ' hσ'
        refine (hτ' ((hC' w hw).2 τ (fun v hv => ?_) (hC τ h2).1)).elim
        rcases hc _ (hτρ.subset (Finset.mem_image_of_mem _ hv)) with ⟨u, _, _, h⟩ | ⟨u, hu, _, h⟩
        · simp at h
        · rw [inl.injEq] at h; exact h ▸ hw' u hu
    · intro s
      constructor
      · intro hs
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hτ' ((inl_mem_Att hC' hfC' (hC τ h2).1).mp hs)
        · rintro rfl; exact hσ' ((inl_mem_Att hC' hfC' (hC σ h1).1).mp hs)
        · obtain ⟨hne, h⟩ := mem_Att.mp hs
          exact mem_Att.mpr ⟨hne, h.imp (fun ⟨w, hw, h⟩ => ⟨w, hCC hw, h⟩) id⟩
      · rintro ⟨h6, h7, h8⟩
        obtain ⟨hne, h | h⟩ := mem_Att.mp h8
        · obtain ⟨w, hw, rfl⟩ := base_eq hC hne h
          refine (inl_mem_Att hC' hfC' (hC w hw).1).mpr ?_
          rw [hdef]
          exact Finset.mem_erase.mpr ⟨fun h => h6 (h ▸ rfl), Finset.mem_erase.mpr ⟨fun h => h7 (h ▸ rfl), hw⟩⟩
        · exact mem_Att.mpr ⟨hne, Or.inr h⟩

private lemma Img_Att {Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) (X : Finset (Finset V))
    (S : ι → Finset (Finset L)) (f : ι → L → V) :
    Img (Sum.map a id) (Att X S f) = Att (Img a X) S (fun i u => a (f i u)) := by
  have hinj : Injective (Sum.map a (id : ι × Option L → _)) := Sum.map_injective.mpr ⟨ha, injective_id⟩
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨hne, h⟩ := mem_Att.mp hw
    refine mem_Att.mpr ⟨hne.image _, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · refine Or.inl ⟨w'.image a, image_mem_Img hw', fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      exact ⟨a v, Finset.mem_image_of_mem _ hv, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · exact Or.inl ⟨u, hu, hut, rfl⟩
      · exact Or.inr ⟨u, hu, hut, rfl⟩
  · intro hs
    obtain ⟨hne, h⟩ := mem_Att.mp hs
    have hr : ∀ y ∈ s, ∃ x, Sum.map a id x = y := by
      intro y hy
      rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
      · obtain ⟨v, hv, rfl⟩ := h y hy
        obtain ⟨w, _, rfl⟩ := mem_Img_iff.mp hw'
        obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨inl v', rfl⟩
      · rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact ⟨inr _, rfl⟩
        · exact ⟨inr _, rfl⟩
      · rcases h y hy with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
        · exact ⟨inr _, rfl⟩
        · exact ⟨inl _, rfl⟩
    refine mem_Img.mpr ⟨univ.filter fun x => Sum.map a id x ∈ s, mem_Att.mpr ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨x, rfl⟩ := hr y hy
      exact ⟨x, by simpa using hy⟩
    · rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
      · obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hw'
        refine Or.inl ⟨w, hw, fun x hx => ?_⟩
        obtain ⟨v, hv, he⟩ := h _ (Finset.mem_filter.mp hx).2
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        exact ⟨v', hv', hinj he⟩
      · refine Or.inr (Or.inl ⟨i, σ, hσ, fun x hx => ?_⟩)
        rcases h _ (Finset.mem_filter.mp hx).2 with he | ⟨u, hu, he⟩
        · exact Or.inl (hinj he)
        · exact Or.inr ⟨u, hu, hinj he⟩
      · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun x hx => ?_⟩)
        rcases h _ (Finset.mem_filter.mp hx).2 with ⟨u, hu, hut, he⟩ | ⟨u, hu, hut, he⟩
        · exact Or.inl ⟨u, hu, hut, hinj he⟩
        · exact Or.inr ⟨u, hu, hut, hinj he⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hr y hy
        exact ⟨x, by simpa using hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2

private def Good {V V' : Type} [Fintype V] [Fintype V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (p : V → V') : Prop :=
  Simp X ∧ Simp Y ∧ (∀ τ ∈ X, ∃ w ∈ Y, ∀ v ∈ τ, p v ∈ w) ∧
  ∃ (Z : Type) (_ : Fintype Z) (Q : Finset (Finset Z)) (a : V → Z) (b : V' → Z), Injective a ∧ Injective b ∧
    Red Q (Img a X) ∧ Red Q (Img b Y) ∧ ∀ τ ∈ X, ∃ w ∈ Q, ∀ v ∈ τ, a v ∈ w ∧ b (p v) ∈ w

private lemma legal_comp {V V' : Type} {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : ∀ τ ∈ X, ∃ w ∈ Y, ∀ v ∈ τ, p v ∈ w) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) :
    ∀ i, ∀ σ ∈ S i, ∃ w ∈ Y, ∀ u ∈ σ, p (f i u) ∈ w := by
  intro i σ hσ
  obtain ⟨w, hw, h1⟩ := hf i σ hσ
  obtain ⟨w', hw', h2⟩ := h w hw
  exact ⟨w', hw', fun u hu => h2 _ (h1 u hu)⟩

private lemma Good.att {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : Good X Y p) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) :
    Good (Att X S f) (Att Y S fun i u => p (f i u)) (Sum.map p id) := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  have hleg : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Q, ∀ u ∈ σ, a (f i u) ∈ w ∧ b (p (f i u)) ∈ w := by
    intro i σ hσ
    obtain ⟨w, hw, h1⟩ := hf i σ hσ
    obtain ⟨w', hw', h2⟩ := hc w hw
    exact ⟨w', hw', fun u hu => h2 _ (h1 u hu)⟩
  refine ⟨simp_Att, simp_Att, ?_, Z ⊕ ι × Option L, inferInstance,
    Dbl Q S (fun i u => a (f i u)) (fun i u => b (p (f i u))), Sum.map a id, Sum.map b id,
    Sum.map_injective.mpr ⟨ha, injective_id⟩, Sum.map_injective.mpr ⟨hb, injective_id⟩, ?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨τ.image (Sum.map p id), ?_, fun v hv => Finset.mem_image_of_mem _ hv⟩
    obtain ⟨hne, h⟩ := mem_Att.mp hτ
    refine mem_Att.mpr ⟨hne.image _, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · obtain ⟨w, hw, h2⟩ := hp w' hw'
      refine Or.inl ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      exact ⟨p v, h2 v hv, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · exact Or.inl ⟨u, hu, hut, rfl⟩
      · exact Or.inr ⟨u, hu, hut, rfl⟩
  · rw [Img_Att ha]
    refine (red_Dbl hleg).trans (red_Att (simp_Img hX) ?_ hQa)
    intro i σ hσ
    obtain ⟨w, hw, h1⟩ := hf i σ hσ
    exact ⟨w.image a, image_mem_Img hw, fun u hu => Finset.mem_image_of_mem _ (h1 u hu)⟩
  · rw [Img_Att hb, Dbl_comm]
    refine (red_Dbl fun i σ hσ => ?_).trans (red_Att (simp_Img hY) ?_ hQb)
    · obtain ⟨w, hw, h1⟩ := hleg i σ hσ
      exact ⟨w, hw, fun u hu => (h1 u hu).symm⟩
    · intro i σ hσ
      obtain ⟨w, hw, h1⟩ := legal_comp hp hf i σ hσ
      exact ⟨w.image b, image_mem_Img hw, fun u hu => Finset.mem_image_of_mem _ (h1 u hu)⟩
  · intro τ hτ
    refine ⟨τ.image (Sum.map a id) ∪ τ.image (Sum.map b id ∘ Sum.map p id), ?_, fun v hv =>
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv),
       Finset.mem_union_right _ (Finset.mem_image_of_mem (Sum.map b id ∘ Sum.map p id) hv)⟩⟩
    obtain ⟨hne, h⟩ := mem_Att.mp hτ
    have hsplit : ∀ y ∈ τ.image (Sum.map a id) ∪ τ.image (Sum.map b id ∘ Sum.map p id),
        ∃ x ∈ τ, y = Sum.map a id x ∨ y = Sum.map b id (Sum.map p id x) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inl rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inr rfl⟩
    refine mem_Dbl.mpr ⟨(hne.image _).mono Finset.subset_union_left, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · obtain ⟨w, hw, h2⟩ := hc w' hw'
      refine Or.inl ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      rcases hy with rfl | rfl
      · exact ⟨_, (h2 v hv).1, rfl⟩
      · exact ⟨_, (h2 v hv).2, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · rcases hy with rfl | rfl <;> exact Or.inl rfl
      · rcases hy with rfl | rfl <;> exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · rcases hy with rfl | rfl <;> exact Or.inl ⟨u, hu, hut, rfl⟩
      · rcases hy with rfl | rfl
        · exact Or.inr ⟨u, hu, hut, Or.inl rfl⟩
        · exact Or.inr ⟨u, hu, hut, Or.inr rfl⟩

private lemma Good.restrict {V V' U : Type} [Fintype V] [Fintype V'] [Fintype U] {T : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good T Y p) {X : Finset (Finset U)} (hX : Simp X) {g : U → V} (hg : Injective g) (hr : Red T (Img g X)) :
    Good X Y (p ∘ g) := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  have hin : ∀ τ ∈ X, τ.image g ∈ T := fun τ hτ => Red.sub hr (image_mem_Img hτ)
  refine ⟨hX, hY, ?_, Z, hZ, Q, a ∘ g, b, ha.comp hg, hb, ?_, hQb, ?_⟩
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hp _ (hin τ hτ)
    exact ⟨w, hw, fun v hv => h _ (Finset.mem_image_of_mem _ hv)⟩
  · rw [← Img_Img]
    exact hQa.trans (Red_Img ha hr)
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hc _ (hin τ hτ)
    exact ⟨w, hw, fun v hv => h _ (Finset.mem_image_of_mem _ hv)⟩

private lemma Img_id {V : Type} [Fintype V] (C : Finset (Finset V)) : Img id C = C := by
  ext s; rw [mem_Img_iff]; simp

private lemma Good.right {V V' W : Type} [Fintype V] [Fintype V'] [Fintype W] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) (e : V' ≃ W) : Good X (Img e Y) (e ∘ p) := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  refine ⟨hT, simp_Img hY, ?_, Z, hZ, Q, a, b ∘ e.symm, ha, hb.comp e.symm.injective, hQa, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hp τ hτ
    exact ⟨w.image e, image_mem_Img hw, fun v hv => Finset.mem_image_of_mem _ (h v hv)⟩
  · rw [Img_Img]
    have : (b ∘ e.symm) ∘ e = b := by funext x; simp
    rw [this]; exact hQb
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hc τ hτ
    exact ⟨w, hw, fun v hv => ⟨(h v hv).1, by simpa using (h v hv).2⟩⟩

private lemma Good.left {V V' W : Type} [Fintype V] [Fintype V'] [Fintype W] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) (e : V ≃ W) : Good (Img e X) Y (p ∘ e.symm) := by
  refine h.restrict (simp_Img h.1) e.symm.injective ?_
  rw [Img_Img]
  have : (e.symm : W → V) ∘ e = id := by funext x; simp
  rw [this, Img_id]

private def IsoP (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E
private def ColP (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
    σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))

private lemma red_iff {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hc : ColP P) {Z : Type} {C C' : Finset (Finset Z)}
    (h : Red C C') : P C ↔ P C' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ h ih =>
    obtain ⟨h0, σ, τ, h1, h2, h3, h4, h5, rfl⟩ := h
    exact ih.trans (hc σ τ h0 h1 h2 h3 h4 h5)

private lemma Img_equiv {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) (C : Finset (Finset V)) :
    ∃ e : C ≃ Img a C, ∀ s t, s.1 ⊆ t.1 ↔ (e s).1 ⊆ (e t).1 := by
  let g : C → Img a C := fun s => ⟨s.1.image a, image_mem_Img s.2⟩
  have hg : Bijective g := by
    constructor
    · intro s t h
      exact Subtype.ext (Finset.image_injective ha (congrArg Subtype.val h))
    · rintro ⟨t, ht⟩
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp ht
      exact ⟨⟨w, hw⟩, rfl⟩
  exact ⟨Equiv.ofBijective g hg, fun s t => (Finset.image_subset_image_iff ha).symm⟩

private lemma img_iff {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hi : IsoP P) {V Z : Type} [Fintype Z] {a : V → Z}
    (ha : Injective a) (C : Finset (Finset V)) : P C ↔ P (Img a C) := by
  obtain ⟨e, he⟩ := Img_equiv ha C
  refine ⟨hi e he, hi e.symm fun s t => ?_⟩
  have := he (e.symm s) (e.symm t)
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  exact this.symm

private lemma Good.iff {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hi : IsoP P) (hc : ColP P) : P Y ↔ P X := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, _⟩ := h
  rw [img_iff hi hb, ← red_iff hc hQb, red_iff hc hQa, ← img_iff hi ha]

private def Sph (j m : ℕ) (T : Finset (Finset (Fin m))) : Prop :=
  ∃ (ψ : Fin m → Option (Fin (j + 1)) → ℝ)
    (h : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ T, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
    (∀ σ ∈ T, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (h x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective h

private def W (r k : ℕ) (t : Finset (Option (Fin r × Fin (k + 1)))) : Prop :=
  t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1

private lemma W_mono {r k : ℕ} {t t' : Finset (Option (Fin r × Fin (k + 1)))} (h : W r k t) (hs : t' ⊆ t) (hn : t'.Nonempty) : W r k t' :=
  ⟨hn, (Finset.card_le_card hs).trans h.2.1, fun a b ha hb => h.2.2 a b (hs ha) (hs hb)⟩

private lemma simp_of_iff {a r k : ℕ} (e : Fin a ≃ Option (Fin r × Fin (k + 1))) {X : Finset (Finset (Fin a))}
    (h : ∀ s, s ∈ X ↔ W r k (s.image e)) : Simp X := by
  intro s hs
  have hs' := (h s).mp hs
  exact ⟨Finset.image_nonempty.mp hs'.1, fun t hts ht => (h t).mpr (W_mono hs' (Finset.image_subset_image hts) (ht.image _))⟩

private def LayD (j a b : ℕ) (X : Finset (Finset (Fin a))) (Y : Finset (Finset (Fin b))) (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m)))
    (f : Fin r' → Fin m → Fin a) (e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b) : Prop :=
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin a ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ Y ↔ s.image e'.symm ∈ Ks

private lemma ks_iff {a r' m : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) (S : Fin r' → Finset (Finset (Fin m)))
    (f : Fin r' → Fin m → Fin a) (s : Finset (Fin a ⊕ Fin r' × Option (Fin m))) :
    (s ∈ univ.filter fun s : Finset (Fin a ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i)))
    ↔ s ∈ Att X S f := by
  rw [Finset.mem_filter, mem_Att]
  simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun hne => or_congr ?_ ?_
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, rfl⟩
    · intro h
      obtain ⟨w, hw, rfl⟩ := base_eq hX hne h
      refine ⟨w, hw, ?_⟩
      ext y; simp only [Finset.mem_image]
  · constructor
    · rintro ⟨i, σ, hσ, h | ⟨t, h⟩⟩
      · refine Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp (h hy) with h | h
        · exact Or.inl h
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h; exact Or.inr ⟨u, hu, rfl⟩
      · refine Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩
        rcases Finset.mem_union.mp (h hy) with h | h <;> obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        · exact Or.inl ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, rfl⟩
        · exact Or.inr ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, rfl⟩
    · rintro (⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩)
      · refine ⟨i, σ, hσ, Or.inl fun y hy => ?_⟩
        rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
      · refine ⟨i, σ, hσ, Or.inr ⟨t, fun y hy => ?_⟩⟩
        rcases h y hy with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hut⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hut⟩, rfl⟩)

private lemma mem_Img_equiv {V Z : Type} [Fintype Z] [DecidableEq V] (e : V ≃ Z) {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img e C ↔ s.image e.symm ∈ C := by
  rw [mem_Img]
  constructor
  · rintro ⟨w, hw, h⟩
    have : s.image e.symm = w := by
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨v, hv, rfl⟩ := (h y).mp hy; simpa using hv
      · intro hv; exact ⟨e v, (h _).mpr ⟨v, hv, rfl⟩, by simp⟩
    rwa [this]
  · intro h
    refine ⟨_, h, fun y => ?_⟩
    constructor
    · intro hy; exact ⟨e.symm y, Finset.mem_image_of_mem _ hy, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv; simpa using hy

private lemma lay_iff {j a b : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) {Y : Finset (Finset (Fin b))} {r' m : ℕ}
    {S : Fin r' → Finset (Finset (Fin m))} {f : Fin r' → Fin m → Fin a} {e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b} :
    LayD j a b X Y r' m S f e' ↔ (∀ i, Simp (S i)) ∧ (∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) ∧ (∀ i, Sph j m (S i)) ∧
      Y = Img e' (Att X S f) := by
  unfold LayD
  constructor
  · rintro ⟨h1, ⟨ψ, hΨ, h2, h3, h4⟩, h5⟩
    refine ⟨fun i σ hσ => ⟨(h1 i σ hσ).1, (h1 i σ hσ).2.1⟩, fun i σ hσ => ⟨_, (h1 i σ hσ).2.2, fun u hu => Finset.mem_image_of_mem _ hu⟩,
      fun i => ⟨ψ i, hΨ i, h2 i, h3 i, h4 i⟩, ?_⟩
    ext s
    rw [h5, mem_Img_equiv]
    exact ks_iff hX S f _
  · rintro ⟨h1, h2, h3, rfl⟩
    choose ψ hΨ h4 h5 h6 using h3
    refine ⟨fun i σ hσ => ⟨(h1 i σ hσ).1, (h1 i σ hσ).2, ?_⟩, ⟨ψ, hΨ, h4, h5, h6⟩, fun s => ?_⟩
    · obtain ⟨w, hw, h⟩ := h2 i σ hσ
      refine (hX w hw).2 _ (fun y hy => ?_) ((h1 i σ hσ).1.image _)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; exact h u hu
    · rw [mem_Img_equiv]
      exact (ks_iff hX S f _).symm

private abbrev TT := Σ a : ℕ, Finset (Finset (Fin a))
private def Lay (j : ℕ) (s t : TT) : Prop := ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin s.1)
    (e' : (Fin s.1 ⊕ Fin r' × Option (Fin m)) ≃ Fin t.1), LayD j s.1 t.1 s.2 t.2 r' m S f e'

private lemma lay_mk {j b : ℕ} {Y : Finset (Finset (Fin b))} (hY : Simp Y) {r' m : ℕ} {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin b} (h1 : ∀ i, Simp (S i)) (h2 : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Y, ∀ u ∈ σ, f i u ∈ w) (h3 : ∀ i, Sph j m (S i))
    {V : Type} [Fintype V] {Z : Finset (Finset V)} {p} (hG : Good Z (Att Y S f) p) :
    ∃ t : TT, Lay j ⟨b, Y⟩ t ∧ ∃ p, Good Z t.2 p := by
  let e₂ := Fintype.equivFin (Fin b ⊕ Fin r' × Option (Fin m))
  exact ⟨⟨_, Img e₂ (Att Y S f)⟩, ⟨r', m, S, f, e₂, (lay_iff hY).mpr ⟨h1, h2, h3, rfl⟩⟩, _, hG.right e₂⟩

private lemma chain {n₀ D : ℕ} (Inv : ℕ → TT → Prop) (t₀ : TT) (h0 : Inv n₀ t₀)
    (hs : ∀ j t, n₀ ≤ j → j < D → Inv j t → ∃ t', Lay j t t' ∧ Inv (j + 1) t') :
    ∃ u : ℕ → TT, u n₀ = t₀ ∧ ∀ j, n₀ ≤ j → (j ≤ D → Inv j (u j)) ∧ (j < D → Lay j (u j) (u (j + 1))) := by
  have hs' : ∀ j t, ∃ t', n₀ ≤ j → j < D → Inv j t → Lay j t t' ∧ Inv (j + 1) t' := by
    intro j t
    by_cases h : n₀ ≤ j ∧ j < D ∧ Inv j t
    · obtain ⟨t', h'⟩ := hs j t h.1 h.2.1 h.2.2
      exact ⟨t', fun _ _ _ => h'⟩
    · exact ⟨t, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose g hg using hs'
  let w : ℕ → TT := fun i => Nat.rec t₀ (fun i t => g (n₀ + i) t) i
  have hw : ∀ i, n₀ + i ≤ D → Inv (n₀ + i) (w i) := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih => intro h; exact (hg (n₀ + i) (w i) (by omega) (by omega) (ih (by omega))).2
  refine ⟨fun j => w (j - n₀), by simp [w], fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : n₀ + i - n₀ = i := by omega
  have h2 : n₀ + i + 1 - n₀ = i + 1 := by omega
  simp only [h1, h2]
  exact ⟨hw i, fun h => (hg (n₀ + i) (w i) (by omega) h (hw i h.le)).1⟩

private lemma Simp.union {A : Type} [DecidableEq (Finset A)] {B C : Finset (Finset A)} (h : Simp B) (h' : Simp C) : Simp (B ∪ C) := by
  intro s hs
  rcases Finset.mem_union.mp hs with hs | hs
  · exact ⟨(h s hs).1, fun t h1 h2 => Finset.mem_union_left _ ((h s hs).2 t h1 h2)⟩
  · exact ⟨(h' s hs).1, fun t h1 h2 => Finset.mem_union_right _ ((h' s hs).2 t h1 h2)⟩

private lemma togg {A : Type} [inst : DecidableEq A] [Fintype A] {Z B : Finset (Finset A)} (hZ : Simp Z) (hB : Simp B) (hBZ : B ⊆ Z)
    (π : A → Prop) (g : A → A) (hg : ∀ y, π y → ¬ π (g y)) (h1 : ∀ s ∈ Z, s ∉ B → ∃ y ∈ s, π y)
    (h2 : ∀ s ∈ Z, s ∉ B → ∀ y ∈ s, π y → insert (g y) s ∈ Z ∧ s.erase (g y) ∉ B) : Red Z B := by
  by_cases hZB : Z = B
  · rw [hZB]
  obtain ⟨s₀, hs₀, hs₀'⟩ : ∃ s ∈ Z, s ∉ B := by
    by_contra h; push Not at h
    exact hZB (Finset.Subset.antisymm h hBZ)
  obtain ⟨z, _, _⟩ := h1 s₀ hs₀ hs₀'
  let x : (Finset A)ᵒᵈ → A := fun K => if h : (OrderDual.ofDual K).Nonempty then g h.choose else z
  have key : ∀ s ∈ Z, s ∉ B → ∃ y ∈ s, π y ∧ x (OrderDual.toDual (s.filter π)) = g y := by
    intro s hs hsB
    obtain ⟨y, hy, hπ⟩ := h1 s hs hsB
    have hne : (OrderDual.ofDual (OrderDual.toDual (s.filter π))).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hπ⟩⟩
    have h3 := Finset.mem_filter.mp hne.choose_spec
    exact ⟨hne.choose, h3.1, h3.2, by simp only [x]; rw [dif_pos hne]⟩
  refine matchRed hZ hB hBZ (fun s => OrderDual.toDual (s.filter π)) x ?_ ?_ ?_
  · intro s s' h
    rw [OrderDual.toDual_le_toDual]
    exact Finset.filter_subset_filter _ h
  · intro s hs hsB
    obtain ⟨y, hy, hπ, hx⟩ := key s hs hsB
    rw [hx]
    refine ⟨(h2 s hs hsB y hy hπ).1, ?_⟩
    rw [Finset.filter_insert, if_neg (hg y hπ)]
  · intro s hs hsB
    obtain ⟨y, hy, hπ, hx⟩ := key s hs hsB
    rw [hx]
    refine ⟨⟨y, Finset.mem_erase.mpr ⟨fun h => hg y hπ (h ▸ hπ), hy⟩⟩, (h2 s hs hsB y hy hπ).2, ?_⟩
    congr 1
    ext w
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, h3⟩, h4⟩; exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨fun h => hg y hπ (h ▸ h4), h3⟩, h4⟩

private lemma red_union {A : Type} [DecidableEq (Finset A)] {Q A₀ K : Finset (Finset A)} (hK : Simp K) (h : Red Q A₀) :
    (∀ s ∈ K, s ∈ Q → s ∈ A₀) → Red (Q ∪ K) (A₀ ∪ K) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | head hE hR ih =>
    rename_i C C'
    intro hi
    have hsub := Red.sub hR
    have hCC := hE.sub
    refine Relation.ReflTransGen.head ?_ (ih fun s hs hs' => hi s hs (hCC hs'))
    obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
    have hm := EC_mem hdef
    have hτ : τ ∉ K := fun h => ((hm τ).mp (hsub (hi τ h h2))).1 rfl
    have hσ : σ ∉ K := fun h => ((hm σ).mp (hsub (hi σ h h1))).2.1 rfl
    refine EC_mk (hC.union hK) σ τ (Finset.mem_union_left _ h1) (Finset.mem_union_left _ h2) h3 h4 ?_ ?_
    · intro ρ hρ hτρ
      rcases Finset.mem_union.mp hρ with hρ | hρ
      · exact h5 ρ hρ hτρ
      · exact (hτ ((hK ρ hρ).2 τ hτρ.subset (hC τ h2).1)).elim
    · intro s
      rw [Finset.mem_union, Finset.mem_union, hm]
      constructor
      · rintro (⟨h6, h7, h8⟩ | h6)
        · exact ⟨h6, h7, Or.inl h8⟩
        · exact ⟨fun h => hτ (h ▸ h6), fun h => hσ (h ▸ h6), Or.inr h6⟩
      · rintro ⟨h6, h7, h8 | h8⟩
        · exact Or.inl ⟨h6, h7, h8⟩
        · exact Or.inr h8

section Join
variable {P R : Type} [Fintype P] [Fintype R]

private noncomputable def lf (s : Finset (P ⊕ R)) : Finset P := univ.filter fun v => inl v ∈ s
private noncomputable def rt (s : Finset (P ⊕ R)) : Finset R := univ.filter fun v => inr v ∈ s
private lemma mem_lf {s : Finset (P ⊕ R)} {v} : v ∈ lf s ↔ inl v ∈ s := by simp [lf]
private lemma mem_rt {s : Finset (P ⊕ R)} {v} : v ∈ rt s ↔ inr v ∈ s := by simp [rt]

private noncomputable def JJ (X : Finset (Finset P)) (Y : Finset (Finset R)) (p : P → R) : Finset (Finset (P ⊕ R)) :=
  univ.filter fun s => (lf s = ∅ ∨ lf s ∈ X) ∧ rt s ∪ (lf s).image p ∈ Y

private lemma mem_JJ {X : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} {s} :
    s ∈ JJ X Y p ↔ (lf s = ∅ ∨ lf s ∈ X) ∧ rt s ∪ (lf s).image p ∈ Y := by simp [JJ]

private lemma simp_JJ {X : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (hX : Simp X) (hY : Simp Y) : Simp (JJ X Y p) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_JJ.mp hs
  have hl : ∀ t ⊆ s, lf t ⊆ lf s := fun t h v hv => mem_lf.mpr (h (mem_lf.mp hv))
  have hr : ∀ t ⊆ s, rt t ⊆ rt s := fun t h v hv => mem_rt.mpr (h (mem_rt.mp hv))
  have hn : ∀ t : Finset (P ⊕ R), t.Nonempty ↔ (rt t ∪ (lf t).image p).Nonempty := by
    intro t
    constructor
    · rintro ⟨v | v, hv⟩
      · exact ⟨p v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_lf.mpr hv))⟩
      · exact ⟨v, Finset.mem_union_left _ (mem_rt.mpr hv)⟩
    · rintro ⟨v, hv⟩
      rcases Finset.mem_union.mp hv with hv | hv
      · exact ⟨_, mem_rt.mp hv⟩
      · obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hv; exact ⟨_, mem_lf.mp hu⟩
  refine ⟨(hn s).mpr (hY _ h2).1, fun t hts ht => mem_JJ.mpr ⟨?_, ?_⟩⟩
  · rcases Finset.eq_empty_or_nonempty (lf t) with h | h
    · exact Or.inl h
    · right
      rcases h1 with h1 | h1
      · obtain ⟨v, hv⟩ := h; have := hl t hts hv; rw [h1] at this; exact absurd this (Finset.notMem_empty _)
      · exact (hX _ h1).2 _ (hl t hts) h
  · exact (hY _ h2).2 _ (Finset.union_subset_union (hr t hts) (Finset.image_subset_image (hl t hts))) ((hn t).mp ht)

private lemma lf_ins_r (s : Finset (P ⊕ R)) (v : R) : lf (insert (inr v) s) = lf s := by ext; simp [mem_lf]
private lemma lf_er_r (s : Finset (P ⊕ R)) (v : R) : lf (s.erase (inr v)) = lf s := by ext; simp [mem_lf]
private lemma rt_ins_l (s : Finset (P ⊕ R)) (v : P) : rt (insert (inl v) s) = rt s := by ext; simp [mem_rt]
private lemma rt_er_l (s : Finset (P ⊕ R)) (v : P) : rt (s.erase (inl v)) = rt s := by ext; simp [mem_rt]
private lemma lf_ins_l (s : Finset (P ⊕ R)) (v : P) : lf (insert (inl v) s) = insert v (lf s) := by ext; simp [mem_lf]
private lemma rt_ins_r (s : Finset (P ⊕ R)) (v : R) : rt (insert (inr v) s) = insert v (rt s) := by ext; simp [mem_rt]
private lemma lf_er_l (s : Finset (P ⊕ R)) (v : P) : lf (s.erase (inl v)) = (lf s).erase v := by ext; simp [mem_lf]
private lemma rt_er_r (s : Finset (P ⊕ R)) (v : R) : rt (s.erase (inr v)) = (rt s).erase v := by ext; simp [mem_rt]
private lemma lf_im_l (t : Finset P) : lf (t.image inl : Finset (P ⊕ R)) = t := by ext; simp [mem_lf]
private lemma rt_im_l (t : Finset P) : rt (t.image inl : Finset (P ⊕ R)) = ∅ := by ext; simp [mem_rt]
private lemma lf_im_r (t : Finset R) : lf (t.image inr : Finset (P ⊕ R)) = ∅ := by ext; simp [mem_lf]
private lemma rt_im_r (t : Finset R) : rt (t.image inr : Finset (P ⊕ R)) = t := by ext; simp [mem_rt]

private lemma mem_inl {X : Finset (Finset P)} {s : Finset (P ⊕ R)} : s ∈ Img inl X ↔ rt s = ∅ ∧ lf s ∈ X := by
  rw [mem_Img_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨rt_im_l w, by rwa [lf_im_l]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    ext y; rcases y with v | v
    · simp [mem_lf]
    · have : v ∉ rt s := by rw [h1]; simp
      rw [mem_rt] at this; simp [this]

private lemma mem_inr {Y : Finset (Finset R)} {s : Finset (P ⊕ R)} : s ∈ Img inr Y ↔ lf s = ∅ ∧ rt s ∈ Y := by
  rw [mem_Img_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨lf_im_r w, by rwa [rt_im_r]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    ext y; rcases y with v | v
    · have : v ∉ lf s := by rw [h1]; simp
      rw [mem_lf] at this; simp [this]
    · simp [mem_rt]

private def tog (p : P → R) : P ⊕ R → P ⊕ R
  | inl v => inr (p v)
  | inr v => inr v
private def togl (q : R → P) : P ⊕ R → P ⊕ R
  | inr v => inl (q v)
  | inl v => inl v

private lemma un_ins {s : Finset (P ⊕ R)} {p : P → R} {v : P} (h : inl v ∈ s) :
    insert (p v) (rt s) ∪ (lf s).image p = rt s ∪ (lf s).image p := by
  rw [Finset.insert_union, Finset.insert_eq_self]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_lf.mpr h))

private lemma un_er {s : Finset (P ⊕ R)} {p : P → R} {v : P} (h : inl v ∈ s) :
    (rt s).erase (p v) ∪ (lf s).image p = rt s ∪ (lf s).image p := by
  have hm : p v ∈ (lf s).image p := Finset.mem_image_of_mem _ (mem_lf.mpr h)
  ext y
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro (h | h); exacts [Or.inl h.2, Or.inr h]
  · rintro (h | h)
    · by_cases hy : y = p v
      · exact Or.inr (hy ▸ hm)
      · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h

private lemma JJ_mono {X X' : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (h : X' ⊆ X) : JJ X' Y p ⊆ JJ X Y p := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_JJ.mp hs
  exact mem_JJ.mpr ⟨h1.imp id (fun h' => h h'), h2⟩

private lemma JJ_shrink {X X' : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (hX : Simp X) (hX' : Simp X') (hY : Simp Y)
    (h : X' ⊆ X) : Red (JJ X Y p) (JJ X' Y p) := by
  refine togg (simp_JJ hX hY) (simp_JJ hX' hY) (JJ_mono h) (fun y => ∃ v, y = inl v) (tog p) ?_ ?_ ?_
  · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩; simp [tog] at hw
  · intro s hs hs'
    by_contra hc; push Not at hc
    refine hs' (mem_JJ.mpr ⟨Or.inl ?_, (mem_JJ.mp hs).2⟩)
    ext v; simp only [Finset.notMem_empty, iff_false, mem_lf]; exact fun hv => hc _ hv v rfl
  · rintro s hs hs' _ hy ⟨v, rfl⟩
    obtain ⟨h1, h2⟩ := mem_JJ.mp hs
    constructor
    · refine mem_JJ.mpr ⟨?_, ?_⟩
      · simp only [tog]; rwa [lf_ins_r]
      · simp only [tog]; rwa [lf_ins_r, rt_ins_r, un_ins hy]
    · intro h3
      obtain ⟨h4, h5⟩ := mem_JJ.mp h3
      simp only [tog] at h4; rw [lf_er_r] at h4
      exact hs' (mem_JJ.mpr ⟨h4, h2⟩)

private lemma JJ_empty {Y : Finset (Finset R)} {p : P → R} : JJ ∅ Y p = Img inr Y := by
  ext s
  rw [mem_JJ, mem_inr]
  constructor
  · rintro ⟨h | h, h2⟩
    · rw [h] at h2; exact ⟨h, by simpa using h2⟩
    · simp at h
  · rintro ⟨h, h2⟩; exact ⟨Or.inl h, by rw [h]; simpa using h2⟩

private lemma JJ_right {X : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (hX : Simp X) (hY : Simp Y) :
    Red (JJ X Y p) (Img inr Y) := by
  rw [← JJ_empty (p := p)]
  exact JJ_shrink hX (fun s hs => by simp at hs) hY (Finset.empty_subset _)

private lemma JJ_left {X : Finset (Finset P)} (p : P ≃ R) (hX : Simp X) : Red (JJ X (Img p X) p) (Img inl X) := by
  refine togg (simp_JJ hX (simp_Img hX)) (simp_Img hX) ?_ (fun y => ∃ v, y = inr v) (togl p.symm) ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_inl.mp hs
    exact mem_JJ.mpr ⟨Or.inr h2, by rw [h1, Finset.empty_union]; exact image_mem_Img h2⟩
  · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩; simp [togl] at hw
  · intro s hs hs'
    by_contra hc; push Not at hc
    have h0 : rt s = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false, mem_rt]; exact fun hv => hc _ hv v rfl
    obtain ⟨h1, h2⟩ := mem_JJ.mp hs
    rcases h1 with h1 | h1
    · rw [h0, h1] at h2; exact absurd (simp_Img hX _ h2).1 (by simp)
    · exact hs' (mem_inl.mpr ⟨h0, h1⟩)
  · rintro s hs hs' _ hy ⟨v, rfl⟩
    obtain ⟨h1, h2⟩ := mem_JJ.mp hs
    simp only [togl]
    constructor
    · have h3 : rt s ∪ (insert (p.symm v) (lf s)).image p = rt s ∪ (lf s).image p := by
        rw [Finset.image_insert, Equiv.apply_symm_apply, Finset.union_insert, Finset.insert_eq_self]
        exact Finset.mem_union_left _ (mem_rt.mpr hy)
      refine mem_JJ.mpr ⟨Or.inr ?_, ?_⟩
      · rw [lf_ins_l, ← image_mem_iff p.injective]
        refine (simp_Img hX _ h2).2 _ ?_ ((Finset.insert_nonempty _ _).image _)
        rw [← h3]; exact Finset.subset_union_right
      · rw [lf_ins_l, rt_ins_l, h3]; exact h2
    · intro h3
      have h4 := (mem_inl.mp h3).1
      rw [rt_er_l] at h4
      have := mem_rt.mpr hy
      rw [h4] at this; simp at this

private lemma JJ_step {X X' : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (hE : EC X X') (hY : Simp Y)
    (hp : ∀ τ ∈ X, τ.image p ∈ Y) : Red (JJ X Y p) (JJ X' Y p ∪ Img inl X) := by
  have hX' := hE.simp
  have hXX := hE.sub
  obtain ⟨hX, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
  have hm := EC_mem hdef
  obtain ⟨x₀, hx₀, hσ⟩ : ∃ x₀, x₀ ∉ τ ∧ insert x₀ τ = σ := by
    obtain ⟨x₀, hx, hx'⟩ := Finset.exists_of_ssubset h3
    refine ⟨x₀, hx', Finset.eq_of_subset_of_card_le (Finset.insert_subset hx h3.subset) ?_⟩
    rw [Finset.card_insert_of_notMem hx', h4]
  obtain ⟨v₀, hv₀⟩ := (hX τ h2).1
  have hv₀x : v₀ ≠ x₀ := fun h => hx₀ (h ▸ hv₀)
  have key : ∀ s ∈ JJ X Y p, s ∉ JJ X' Y p ∪ Img inl X → (lf s = σ ∨ lf s = τ) ∧ (rt s).Nonempty := by
    intro s hs hs'
    obtain ⟨g1, g2⟩ := mem_JJ.mp hs
    rw [Finset.mem_union, not_or] at hs'
    have g3 : ¬ (lf s = ∅ ∨ lf s ∈ X') := fun h => hs'.1 (mem_JJ.mpr ⟨h, g2⟩)
    rw [not_or] at g3
    have g4 := g1.resolve_left g3.1
    constructor
    · by_contra hc; rw [not_or] at hc
      exact g3.2 ((hm _).mpr ⟨hc.2, hc.1, g4⟩)
    · rw [Finset.nonempty_iff_ne_empty]
      exact fun h => hs'.2 (mem_inl.mpr ⟨h, g4⟩)
  have back : ∀ s, (lf s = σ ∨ lf s = τ) → (rt s).Nonempty → s ∉ JJ X' Y p ∪ Img inl X := by
    intro s hs hr hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases (mem_JJ.mp hc).1 with h | h
      · rcases hs with hs | hs <;> rw [hs] at h
        · exact absurd (hX σ h1).1 (by simp [h])
        · exact absurd (hX τ h2).1 (by simp [h])
      · rcases hs with hs | hs <;> rw [hs] at h
        · exact ((hm _).mp h).2.1 rfl
        · exact ((hm _).mp h).1 rfl
    · rw [(mem_inl.mp hc).1] at hr; simp at hr
  have hvl : ∀ s : Finset (P ⊕ R), (lf s = σ ∨ lf s = τ) → inl v₀ ∈ s := by
    rintro s (h | h) <;> refine mem_lf.mp ?_ <;> rw [h]
    · exact h3.subset hv₀
    · exact hv₀
  let κ : Finset (P ⊕ R) → Prop := fun s => rt s ⊆ {p v₀}
  let x : Prop → P ⊕ R := fun q => if q then inl x₀ else inr (p v₀)
  refine matchRed (simp_JJ hX hY) ((simp_JJ hX' hY).union (simp_Img hX)) ?_ κ x ?_ ?_ ?_
  · refine Finset.union_subset (JJ_mono hXX) fun s hs => ?_
    obtain ⟨g1, g2⟩ := mem_inl.mp hs
    exact mem_JJ.mpr ⟨Or.inr g2, by rw [g1, Finset.empty_union]; exact hp _ g2⟩
  · intro s s' h h'
    exact Finset.Subset.trans (fun v hv => mem_rt.mpr (h (mem_rt.mp hv))) h'
  · intro s hs hs'
    obtain ⟨g1, g2⟩ := key s hs hs'
    have hv := hvl s g1
    by_cases hκ : κ s
    · have hx : x (κ s) = inl x₀ := if_pos hκ
      rw [hx]
      refine ⟨mem_JJ.mpr ?_, by simp only [κ]; rw [rt_ins_l]⟩
      have g3 : insert x₀ (lf s) = σ := by
        rcases g1 with g1 | g1 <;> rw [g1]
        · rw [← hσ, Finset.insert_idem]
        · exact hσ
      rw [lf_ins_l, rt_ins_l, g3]
      refine ⟨Or.inr h1, ?_⟩
      have g4 : rt s ⊆ σ.image p := hκ.trans (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (h3.subset hv₀)))
      rw [Finset.union_eq_right.mpr g4]
      exact hp σ h1
    · have hx : x (κ s) = inr (p v₀) := if_neg hκ
      rw [hx]
      refine ⟨mem_JJ.mpr ?_, ?_⟩
      · rw [lf_ins_r, rt_ins_r, un_ins hv]; exact mem_JJ.mp hs
      · simp only [κ]; rw [rt_ins_r, Finset.insert_subset_iff]; simp
  · intro s hs hs'
    obtain ⟨g1, g2⟩ := key s hs hs'
    have hv := hvl s g1
    by_cases hκ : κ s
    · have hx : x (κ s) = inl x₀ := if_pos hκ
      rw [hx]
      refine ⟨⟨inl v₀, Finset.mem_erase.mpr ⟨fun h => hv₀x (inl_injective h), hv⟩⟩, back _ (Or.inr ?_) (by rwa [rt_er_l]),
        by simp only [κ]; rw [rt_er_l]⟩
      rw [lf_er_l]
      rcases g1 with g1 | g1 <;> rw [g1]
      · rw [← hσ, Finset.erase_insert hx₀]
      · exact Finset.erase_eq_of_notMem hx₀
    · have hx : x (κ s) = inr (p v₀) := if_neg hκ
      rw [hx]
      have g3 : ((rt s).erase (p v₀)).Nonempty := by
        by_contra hc
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hc
        rcases hc with hc | hc
        · rw [hc] at g2; simp at g2
        · exact hκ (by simp only [κ]; rw [hc])
      refine ⟨⟨inl v₀, Finset.mem_erase.mpr ⟨by simp, hv⟩⟩, back _ (by rwa [lf_er_r]) (by rwa [rt_er_r]), ?_⟩
      simp only [κ]; rw [rt_er_r, eq_iff_iff]
      constructor
      · intro h y hy
        by_cases hy' : y = p v₀
        · simp [hy']
        · exact h (Finset.mem_erase.mpr ⟨hy', hy⟩)
      · exact fun h => (Finset.erase_subset _ _).trans h
end Join

private lemma collar_red {Z : Type} [Fintype Z] {A Q : Finset (Finset Z)} (hA : Simp A) (hQ : Simp Q) (h : Red Q A) :
    Red (JJ A Q id) (Img inl A) := by
  have hAQ := Red.sub h
  have h1 : Red (JJ A Q id) (Img inr Q ∪ JJ A A id) := by
    refine togg (simp_JJ hA hQ) ((simp_Img hQ).union (simp_JJ hA hA)) ?_ (fun y => ∃ v, y = inl v) (tog id) ?_ ?_ ?_
    · refine Finset.union_subset (Red.sub (JJ_right hA hQ)) fun s hs => ?_
      obtain ⟨g1, g2⟩ := mem_JJ.mp hs
      exact mem_JJ.mpr ⟨g1, hAQ g2⟩
    · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩; simp [tog] at hw
    · intro s hs hs'
      by_contra hc; push Not at hc
      have h0 : lf s = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false, mem_lf]; exact fun hv => hc _ hv v rfl
      have h2 := (mem_JJ.mp hs).2
      rw [h0, Finset.image_empty, Finset.union_empty] at h2
      exact hs' (Finset.mem_union_left _ (mem_inr.mpr ⟨h0, h2⟩))
    · rintro s hs hs' _ hy ⟨v, rfl⟩
      obtain ⟨g1, g2⟩ := mem_JJ.mp hs
      constructor
      · refine mem_JJ.mpr ⟨?_, ?_⟩
        · simp only [tog]; rwa [lf_ins_r]
        · simp only [tog]; rwa [lf_ins_r, rt_ins_r, un_ins hy]
      · intro h3
        simp only [tog] at h3
        rcases Finset.mem_union.mp h3 with h3 | h3
        · have h4 := (mem_inr.mp h3).1
          rw [lf_er_r] at h4
          have := mem_lf.mpr hy
          rw [h4] at this; simp at this
        · have h4 := (mem_JJ.mp h3).2
          rw [lf_er_r, rt_er_r, un_er hy] at h4
          exact hs' (Finset.mem_union_right _ (mem_JJ.mpr ⟨g1, h4⟩))
  have h2 : Red (Img inr Q ∪ JJ A A id) (Img inr A ∪ JJ A A id) := by
    refine red_union (simp_JJ hA hA) (Red_Img inr_injective h) fun s hs hs' => ?_
    obtain ⟨g1, g2⟩ := mem_inr.mp hs'
    have g3 := (mem_JJ.mp hs).2
    rw [g1, Finset.image_empty, Finset.union_empty] at g3
    exact mem_inr.mpr ⟨g1, g3⟩
  rw [Finset.union_eq_right.mpr (Red.sub (JJ_right hA hA))] at h2
  have h3 := JJ_left (Equiv.refl Z) hA
  have h4 : Img (Equiv.refl Z) A = A := Img_id A
  rw [h4] at h3
  exact (h1.trans h2).trans h3

private lemma Img_mono {V Z : Type} [Fintype Z] {a : V → Z} {C C' : Finset (Finset V)} (h : C ⊆ C') : Img a C ⊆ Img a C' := by
  intro s hs
  obtain ⟨w, hw, h'⟩ := mem_Img.mp hs
  exact mem_Img.mpr ⟨w, h hw, h'⟩

private def GG {V V' : Type} [Fintype V] [Fintype V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (p : V → V') : Prop :=
  Simp X ∧ Simp Y ∧ (∀ τ ∈ X, τ.image p ∈ Y) ∧
  ∃ (Z : Type) (_ : Fintype Z) (Q : Finset (Finset Z)) (a : V ⊕ V' → Z), Simp Q ∧ Injective a ∧
    Red Q (Img a (JJ X Y p)) ∧ Red Q (Img (a ∘ inl) X)

private lemma X_sub_JJ {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (hp : ∀ τ ∈ X, τ.image p ∈ Y) : Img inl X ⊆ JJ X Y p := by
  intro s hs
  obtain ⟨g1, g2⟩ := mem_inl.mp hs
  exact mem_JJ.mpr ⟨Or.inr g2, by rw [g1, Finset.empty_union]; exact hp _ g2⟩

private lemma GG.good {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : GG X Y p) : Good X Y p := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩ := h
  refine ⟨hX, hY, fun τ hτ => ⟨_, hp τ hτ, fun v hv => Finset.mem_image_of_mem _ hv⟩, Z, hZ, Q, a ∘ inl, a ∘ inr,
    ha.comp inl_injective, ha.comp inr_injective, h2, ?_, ?_⟩
  · rw [← Img_Img]; exact h1.trans (Red_Img ha (JJ_right hX hY))
  · intro τ hτ
    refine ⟨(τ.image inl ∪ (τ.image p).image inr).image a, Red.sub h1 (image_mem_Img (mem_JJ.mpr ?_)), fun v hv =>
      ⟨Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)),
       Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv)))⟩⟩
    have e1 : lf (τ.image inl ∪ (τ.image p).image inr) = τ := by ext v; simp [mem_lf]
    have e2 : rt (τ.image inl ∪ (τ.image p).image inr) = τ.image p := by ext v; simp [mem_rt]
    rw [e1, e2, Finset.union_self]
    exact ⟨Or.inr hτ, hp τ hτ⟩

private lemma GG.fresh {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : GG X Y p) : ∃ (Z : Type) (_ : Fintype Z) (Q : Finset (Finset Z)) (a : V ⊕ V' → Z), Simp Q ∧ Injective a ∧
    Red Q (Img a (JJ X Y p)) ∧ Red Q (Img (a ∘ inl) X) ∧ ∀ s, s.image a ∈ Q → s ∈ JJ X Y p := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩ := h
  have hJ := simp_JJ (p := p) hX hY
  have hA : Simp (Img a (JJ X Y p)) := simp_Img hJ
  have hA' : Simp (Img (a ∘ inl) X) := simp_Img hX
  refine ⟨Z ⊕ Z, inferInstance, JJ (Img a (JJ X Y p)) Q id, inl ∘ a, simp_JJ hA hQ, inl_injective.comp ha, ?_, ?_, ?_⟩
  · rw [← Img_Img]; exact collar_red hA hQ h1
  · have h3 : Img (a ∘ inl) X ⊆ Img a (JJ X Y p) := by rw [← Img_Img]; exact Img_mono (X_sub_JJ hp)
    have h4 : Img ((inl ∘ a) ∘ inl) X = Img (inl : Z → Z ⊕ Z) (Img (a ∘ inl) X) := by rw [Img_Img]; rfl
    rw [h4]
    exact (JJ_shrink hA hA' hQ h3).trans (collar_red hA' hQ h2)
  · intro s hs₀
    have hs : (s.image a).image (inl : Z → Z ⊕ Z) ∈ JJ (Img a (JJ X Y p)) Q id := by
      convert hs₀ using 1; ext y
      simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨g1, g2⟩ := mem_JJ.mp hs
    rw [lf_im_l] at g1
    rcases g1 with g1 | g1
    · rw [lf_im_l, rt_im_l, g1] at g2
      exact absurd (hQ _ g2).1 (by simp)
    · exact (image_mem_iff ha).mp g1

private lemma GG.down {V V' : Type} [Fintype V] [Fintype V'] {X X' : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : GG X Y p) (hE : EC X X') : GG X' Y p := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩ := h
  exact ⟨hE.simp, hY, fun τ hτ => hp τ (hE.sub hτ), Z, hZ, Q, a, hQ, ha,
    h1.trans (Red_Img ha (JJ_shrink hX hE.simp hY hE.sub)),
    h2.trans (Red_Img (ha.comp inl_injective) (Relation.ReflTransGen.single hE))⟩

private lemma GG.up {V V' : Type} [Fintype V] [Fintype V'] {X X' : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : GG X' Y p) (hE : EC X X') (hp : ∀ τ ∈ X, τ.image p ∈ Y) : GG X Y p := by
  have hX : Simp X := hE.1
  have hX' := hE.simp
  have hY := h.2.1
  obtain ⟨Z, hZ, Q, a, hQ, ha, h1, h2, hf⟩ := h.fresh
  have hJ := simp_JJ (p := p) hX hY
  have hK : ∀ s ∈ Q, s ∈ Img a (JJ X Y p) → s ∈ Img a (JJ X' Y p) := by
    intro s hs hs'
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs'
    exact image_mem_Img (hf w hs)
  refine ⟨hX, hY, hp, Z, hZ, Q ∪ Img a (JJ X Y p), a, hQ.union (simp_Img hJ), ha, ?_, ?_⟩
  · have h3 := red_union (simp_Img (a := a) hJ) h1 fun s hs hs' => hK s hs' hs
    rwa [Finset.union_eq_right.mpr (Img_mono (JJ_mono hE.sub))] at h3
  · have h3 := red_union hQ (Red_Img ha (JJ_step hE hY hp)) fun s hs hs' =>
      Img_mono Finset.subset_union_left (hK s hs hs')
    have h4 : Img a (JJ X' Y p ∪ Img inl X) ∪ Q = Q ∪ Img (a ∘ inl) X := by
      ext s
      rw [Finset.mem_union, Finset.mem_union, ← Img_Img]
      constructor
      · rintro (hs | hs)
        · obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
          rcases Finset.mem_union.mp hw with hw | hw
          · exact Or.inl (Red.sub h1 (image_mem_Img hw))
          · exact Or.inr (image_mem_Img hw)
        · exact Or.inl hs
      · rintro (hs | hs)
        · exact Or.inr hs
        · exact Or.inl (Img_mono Finset.subset_union_right hs)
    rw [h4, Finset.union_comm] at h3
    refine h3.trans ?_
    have h5 := red_union (simp_Img (a := a ∘ inl) hX) h2 fun s hs hs' => by
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
      rw [← Finset.image_image] at hs'
      have h6 := (mem_JJ.mp (hf _ hs')).1
      rw [lf_im_l] at h6
      rcases h6 with h6 | h6
      · exact absurd (hX w hw).1 (by simp [h6])
      · exact image_mem_Img h6
    rwa [Finset.union_eq_right.mpr (Img_mono hE.sub)] at h5

private lemma simp_of_Img {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) {C : Finset (Finset V)} (h : Simp (Img a C)) : Simp C := by
  intro s hs
  obtain ⟨h1, h2⟩ := h _ (image_mem_Img hs)
  exact ⟨Finset.image_nonempty.mp h1, fun t hts ht => (image_mem_iff ha).mp (h2 _ (Finset.image_subset_image hts) (ht.image _))⟩

private lemma JJ_Img {V₁ V₂ V' : Type} [Fintype V₁] [Fintype V₂] [Fintype V'] {T : Finset (Finset V₁)} {Y : Finset (Finset V')}
    {ι : V₁ → V₂} (hι : Injective ι) {F₁ : V₁ → V'} {F₂ : V₂ → V'} (hF : ∀ u, F₂ (ι u) = F₁ u) :
    Img (Sum.map ι id) (JJ T Y F₁) = JJ (Img ι T) Y F₂ := by
  have hinj : Injective (Sum.map ι (id : V' → V')) := Sum.map_injective.mpr ⟨hι, injective_id⟩
  have e1 : ∀ w : Finset (V₁ ⊕ V'), lf (w.image (Sum.map ι id)) = (lf w).image ι := by
    intro w; ext v; simp [mem_lf]
  have e2 : ∀ w : Finset (V₁ ⊕ V'), rt (w.image (Sum.map ι id)) = rt w := by
    intro w; ext v; simp [mem_rt]
  have e3 : ∀ w : Finset (V₁ ⊕ V'), w.image (Sum.map ι id) ∈ JJ (Img ι T) Y F₂ ↔ w ∈ JJ T Y F₁ := by
    intro w
    rw [mem_JJ, mem_JJ, e1, e2, Finset.image_eq_empty, image_mem_iff hι, Finset.image_image]
    have : F₂ ∘ ι = F₁ := funext hF
    rw [this]
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    exact (e3 w).mpr hw
  · intro hs
    have h1 := (mem_JJ.mp hs).1
    have h2 : (univ.filter fun x => Sum.map ι id x ∈ s).image (Sum.map ι id) = s := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
      · intro hy
        rcases y with v | v
        · rcases h1 with h1 | h1
          · have := mem_lf.mpr hy; rw [h1] at this; simp at this
          · obtain ⟨w, _, hw⟩ := mem_Img_iff.mp h1
            have := mem_lf.mpr hy
            rw [← hw] at this
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp this
            exact ⟨inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · exact ⟨inr v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [← h2] at hs ⊢
    exact image_mem_Img ((e3 _).mp hs)

private lemma GG_emb {V₁ V₂ V' : Type} [Fintype V₁] [Fintype V₂] [Fintype V'] {T : Finset (Finset V₁)} {Y : Finset (Finset V')}
    {ι : V₁ → V₂} (hι : Injective ι) {F₁ : V₁ → V'} {F₂ : V₂ → V'} (hF : ∀ u, F₂ (ι u) = F₁ u) :
    GG T Y F₁ ↔ GG (Img ι T) Y F₂ := by
  have hFF : F₂ ∘ ι = F₁ := funext hF
  constructor
  · rintro ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩
    let a₂ : V₂ ⊕ V' → Z ⊕ V₂ := fun y => match y with
      | inl v => if h : ∃ u, ι u = v then inl (a (inl h.choose)) else inr v
      | inr y => inl (a (inr y))
    have ha₂ : ∀ u, a₂ (inl (ι u)) = inl (a (inl u)) := by
      intro u
      have h : ∃ u', ι u' = ι u := ⟨u, rfl⟩
      simp only [a₂]; rw [dif_pos h, hι h.choose_spec]
    have hinj : Injective a₂ := by
      have hc : ∀ v : V₂, (∃ u, ι u = v ∧ a₂ (inl v) = inl (a (inl u))) ∨ a₂ (inl v) = inr v := by
        intro v
        by_cases h : ∃ u, ι u = v
        · obtain ⟨u, rfl⟩ := h; exact Or.inl ⟨u, rfl, ha₂ u⟩
        · right; simp only [a₂]; rw [dif_neg h]
      rintro (v | v) (w | w) hvw
      · rcases hc v with ⟨u, rfl, h3⟩ | h3 <;> rcases hc w with ⟨u', rfl, h4⟩ | h4 <;> rw [h3, h4] at hvw
        · have := inl_injective (ha (inl_injective hvw)); rw [this]
        · simp at hvw
        · simp at hvw
        · rw [inr_injective hvw]
      · have h5 : a₂ (inr w) = inl (a (inr w)) := rfl
        rcases hc v with ⟨u, rfl, h3⟩ | h3 <;> rw [h3, h5] at hvw
        · have := ha (inl_injective hvw); simp at this
        · simp at hvw
      · have h5 : a₂ (inr v) = inl (a (inr v)) := rfl
        rcases hc w with ⟨u, rfl, h3⟩ | h3 <;> rw [h3, h5] at hvw
        · have := ha (inl_injective hvw); simp at this
        · simp at hvw
      · have h5 := ha (inl_injective (show (inl (a (inr v)) : Z ⊕ V₂) = inl (a (inr w)) from hvw))
        exact congrArg inr (inr_injective h5)
    refine ⟨simp_Img hX, hY, ?_, Z ⊕ V₂, inferInstance, Img inl Q, a₂, simp_Img hQ, hinj, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hτ
      rw [Finset.image_image, hFF]; exact hp w hw
    · rw [← JJ_Img hι hF, Img_Img]
      have : a₂ ∘ Sum.map ι id = inl ∘ a := by
        funext y; rcases y with v | v
        · exact ha₂ v
        · rfl
      rw [this, ← Img_Img]
      exact Red_Img inl_injective h1
    · rw [Img_Img]
      have : (a₂ ∘ inl) ∘ ι = inl ∘ (a ∘ inl) := by funext v; exact ha₂ v
      rw [this, ← Img_Img]
      exact Red_Img inl_injective h2
  · rintro ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩
    refine ⟨simp_of_Img hι hX, hY, ?_, Z, hZ, Q, a ∘ Sum.map ι id, hQ, ha.comp (Sum.map_injective.mpr ⟨hι, injective_id⟩), ?_, ?_⟩
    · intro τ hτ
      have := hp _ (image_mem_Img hτ)
      rwa [Finset.image_image, hFF] at this
    · rw [← Img_Img, JJ_Img hι hF]; exact h1
    · rw [Img_Img] at h2; exact h2

private lemma GG_iso {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} (hX : Simp X) (p : V ≃ V') : GG X (Img p X) p := by
  refine ⟨hX, simp_Img hX, fun τ hτ => image_mem_Img hτ, V ⊕ V', inferInstance, JJ X (Img p X) p, id, simp_JJ hX (simp_Img hX),
    injective_id, ?_, JJ_left p hX⟩
  rw [Img_id]

private abbrev OO (n : ℕ) := Option (Fin 1 × Fin (n + 1))

private noncomputable def YY (n : ℕ) : Finset (Finset (OO n)) := univ.filter fun s : Finset (Option (Fin 1 × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

private lemma mem_YY {n : ℕ} {s : Finset (OO n)} : s ∈ YY n ↔ s.Nonempty ∧ s.card ≤ n + 1 := by
  rw [YY, Finset.mem_filter]
  exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨Finset.mem_univ _, h.1, h.2, fun a b _ _ => Subsingleton.elim _ _⟩⟩

private lemma simp_YY (n : ℕ) : Simp (YY n) := fun s hs =>
  ⟨(mem_YY.mp hs).1, fun t hts ht => mem_YY.mpr ⟨ht, (Finset.card_le_card hts).trans (mem_YY.mp hs).2⟩⟩

private lemma sph_good {n m : ℕ} {S : Finset (Finset (Fin m))} (hS : Simp S) (h : Sph n m S) : ∃ p, Good S (YY n) p := by
  obtain ⟨ψ, hΨ, h1, h2, h3⟩ := h
  have hQ : QClosed (univ.filter fun s : Finset (Option (Fin 1 × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1)
      (fun N T F => GG T (YY n) F) := by
    constructor
    · intro N1 N2 ι T F1 F2 _ hF
      have : T.image (image ι) = Img ι T := by
        ext s; rw [mem_Img_iff, Finset.mem_image]
      simp only [this]
      exact GG_emb ι.injective hF
    · intro N T F σ τ hT q1 q2 q3 q4 q5
      have hT' : Simp T := fun s hs => ⟨(hT s hs).1, (hT s hs).2.1⟩
      have hE : EC T ((T.erase σ).erase τ) := EC_mk hT' σ τ q1 q2 q3 q4 q5 fun s => by rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' := h.down hE
        convert h'
      · have h' : GG ((T.erase σ).erase τ) (YY n) F := by convert h
        refine h'.up hE fun τ hτ => ?_
        have h4 := (Finset.mem_filter.mp (hT τ hτ).2.2).2
        refine mem_YY.mpr ⟨?_, ?_⟩
        · convert h4.1
        · convert h4.2.1
  have hb := geom_bridge_Q (n := n) (r := 1) 0 hQ m S (fun σ hσ => hS σ hσ) ψ hΨ h1 h2 h3
  refine ⟨_, (hb.mp ?_).good⟩
  let f0 : Fin (n + 2) → OO n := Fin.cases (motive := fun _ => OO n) none fun k => some (0, k)
  let e : Fin (n + 2) ≃ OO n :=
    { toFun := f0
      invFun := fun o => match o with | none => 0 | some (_, k) => k.succ
      left_inv := fun i => by cases i using Fin.cases <;> rfl
      right_inv := fun o => by
        rcases o with _ | ⟨i, k⟩
        · rfl
        · have : i = 0 := Subsingleton.elim _ _
          subst this; rfl }
  have hS0 : Simp (univ.filter fun s : Finset (Fin (n + 2)) => s.Nonempty ∧ s.card ≤ n + 1) := by
    intro s hs
    have h4 := (Finset.mem_filter.mp hs).2
    exact ⟨h4.1, fun t hts ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, (Finset.card_le_card hts).trans h4.2⟩⟩
  have h5 := GG_iso hS0 e
  have h6 : Img e (univ.filter fun s : Finset (Fin (n + 2)) => s.Nonempty ∧ s.card ≤ n + 1) = YY n := by
    ext s
    rw [mem_Img_equiv, Finset.mem_filter, mem_YY, Finset.image_nonempty, Finset.card_image_of_injective _ e.symm.injective]
    simp
  rw [h6] at h5
  exact h5

section Susp
variable {I : Type} [Fintype I]

private abbrev SV (B : I → Type) := Option (Σ i, Option (B i))
private def ap {B : I → Type} (b : Bool) (i : I) : SV B := if b then none else some ⟨i, none⟩
private def lb {B : I → Type} (i : I) (u : B i) : SV B := some ⟨i, some u⟩
private def FT {B : I → Type} (b : Bool) (i : I) (σ : Finset (B i)) (s : Finset (SV B)) : Prop :=
  ∀ y ∈ s, y = ap b i ∨ ∃ u ∈ σ, y = lb i u
private noncomputable def SW {B : I → Type} [∀ i, Fintype (B i)] (C : ∀ i, Bool → Finset (Finset (B i))) : Finset (Finset (SV B)) :=
  univ.filter fun s => s.Nonempty ∧ ((∀ y ∈ s, y = none) ∨ ∃ i b, ∃ σ ∈ C i b, FT b i σ s)

private lemma mem_SW {B : I → Type} [∀ i, Fintype (B i)] {C : ∀ i, Bool → Finset (Finset (B i))} {s} :
    s ∈ SW C ↔ s.Nonempty ∧ ((∀ y ∈ s, y = none) ∨ ∃ i b, ∃ σ ∈ C i b, FT b i σ s) := by simp [SW]

private lemma FT.mono {B : I → Type} {b : Bool} {i : I} {σ : Finset (B i)} {s t : Finset (SV B)} (h : FT b i σ s) (ht : t ⊆ s) : FT b i σ t :=
  fun y hy => h y (ht hy)

private lemma simp_SW {B : I → Type} [∀ i, Fintype (B i)] {C : ∀ i, Bool → Finset (Finset (B i))} : Simp (SW C) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_SW.mp hs
  refine ⟨h1, fun t hts ht => mem_SW.mpr ⟨ht, h2.imp (fun h y hy => h y (hts hy)) ?_⟩⟩
  rintro ⟨i, b, σ, hσ, h⟩
  exact ⟨i, b, σ, hσ, h.mono hts⟩

private lemma lb_ne {B : I → Type} (b : Bool) (i j : I) (u : B i) : lb i u ≠ (ap b j : SV B) := by
  cases b <;> simp [lb, ap]
  rintro rfl; simp
private lemma lb_none {B : I → Type} (i : I) (u : B i) : lb i u ≠ (none : SV B) := by simp [lb]
private lemma lb_inj {B : I → Type} {i : I} {u v : B i} (h : (lb i u : SV B) = lb i v) : u = v := by
  simpa [lb] using h
private lemma lb_idx {B : I → Type} {i j : I} {u : B i} {v : B j} (h : (lb i u : SV B) = lb j v) : i = j := by
  simp only [lb, Option.some.injEq, Sigma.mk.injEq] at h; exact h.1

private lemma SW_step {B : I → Type} [∀ i, Fintype (B i)] {C C' : ∀ i, Finset (Finset (B i))} (i₀ : I)
    (hne : ∀ i, i ≠ i₀ → C i = C' i) (hE : EC (C i₀) (C' i₀)) : Red (SW fun i _ => C i) (SW fun i _ => C' i) := by
  have hC' := hE.simp
  have hCC := hE.sub
  obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
  have hm := EC_mem hdef
  obtain ⟨x₀, hx₀, hσ⟩ : ∃ x₀, x₀ ∉ τ ∧ insert x₀ τ = σ := by
    obtain ⟨x₀, hx, hx'⟩ := Finset.exists_of_ssubset h3
    refine ⟨x₀, hx', Finset.eq_of_subset_of_card_le (Finset.insert_subset hx h3.subset) ?_⟩
    rw [Finset.card_insert_of_notMem hx', h4]
  obtain ⟨v₀, hv₀⟩ := (hC τ h2).1
  have hx₀σ : x₀ ∈ σ := hσ ▸ Finset.mem_insert_self _ _
  have key : ∀ s ∈ SW (fun i _ => C i), s ∉ SW (fun i _ => C' i) → (∃ b, FT b i₀ σ s) ∧ ∀ u ∈ τ, lb i₀ u ∈ s := by
    intro s hs hs'
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    have no : ∀ i b, ∀ ρ ∈ C' i, ¬ FT b i ρ s := fun i b ρ hρ h => hs' (mem_SW.mpr ⟨g1, Or.inr ⟨i, b, ρ, hρ, h⟩⟩)
    rcases g2 with g2 | ⟨i, b, ρ, hρ, g2⟩
    · exact (hs' (mem_SW.mpr ⟨g1, Or.inl g2⟩)).elim
    by_cases hi : i = i₀
    · subst hi
      have hρ' : ρ = σ ∨ ρ = τ := by
        by_contra hc; rw [not_or] at hc
        exact no i b ρ ((hm _).mpr ⟨hc.2, hc.1, hρ⟩) g2
      have g3 : FT b i σ s := by
        rcases hρ' with rfl | rfl
        · exact g2
        · exact fun y hy => (g2 y hy).imp id fun ⟨u, hu, h⟩ => ⟨u, h3.subset hu, h⟩
      refine ⟨⟨b, g3⟩, fun u hu => ?_⟩
      by_contra hus
      have hxu : x₀ ≠ u := fun h => hx₀ (h ▸ hu)
      have hxe : x₀ ∈ σ.erase u := Finset.mem_erase.mpr ⟨hxu, hx₀σ⟩
      refine no i b (σ.erase u) ((hm _).mpr ⟨fun h => hx₀ (h ▸ hxe), fun h => ?_, (hC σ h1).2 _ (Finset.erase_subset _ _) ⟨_, hxe⟩⟩) ?_
      · have := h3.subset hu
        rw [← h] at this; exact Finset.notMem_erase _ _ this
      · intro y hy
        refine (g3 y hy).imp id ?_
        rintro ⟨w, hw, rfl⟩
        exact ⟨w, Finset.mem_erase.mpr ⟨fun h => hus (h ▸ hy), hw⟩, rfl⟩
    · exact (no i b ρ (hne i hi ▸ hρ) g2).elim
  refine matchRed simp_SW simp_SW ?_ (fun _ => ()) (fun _ => lb i₀ x₀) (fun _ _ _ => le_rfl) ?_ ?_
  · intro s hs
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    refine mem_SW.mpr ⟨g1, g2.imp id ?_⟩
    rintro ⟨i, b, ρ, hρ, h⟩
    refine ⟨i, b, ρ, ?_, h⟩
    by_cases hi : i = i₀
    · subst hi; exact hCC hρ
    · rw [hne i hi]; exact hρ
  · intro s hs hs'
    obtain ⟨⟨b, g1⟩, g2⟩ := key s hs hs'
    refine ⟨mem_SW.mpr ⟨Finset.insert_nonempty _ _, Or.inr ⟨i₀, b, σ, h1, fun y hy => ?_⟩⟩, rfl⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inr ⟨x₀, hx₀σ, rfl⟩
    · exact g1 y hy
  · intro s hs hs'
    obtain ⟨⟨b, g1⟩, g2⟩ := key s hs hs'
    have g3 : ∀ u ∈ τ, lb i₀ u ∈ s.erase (lb i₀ x₀) := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hx₀ (lb_inj h ▸ hu), g2 u hu⟩
    refine ⟨⟨_, g3 v₀ hv₀⟩, fun hc => ?_, rfl⟩
    obtain ⟨_, g4 | ⟨i, b', ρ, hρ, g4⟩⟩ := mem_SW.mp hc
    · exact lb_none _ _ (g4 _ (g3 v₀ hv₀))
    · have hi : i₀ = i := by
        rcases g4 _ (g3 v₀ hv₀) with h | ⟨u, _, h⟩
        · exact (lb_ne _ _ _ _ h).elim
        · exact lb_idx h
      subst hi
      refine ((hm τ).mp ((hC' ρ hρ).2 τ (fun u hu => ?_) ⟨v₀, hv₀⟩)).1 rfl
      rcases g4 _ (g3 u hu) with h | ⟨w, hw, h⟩
      · exact (lb_ne _ _ _ _ h).elim
      · exact lb_inj h ▸ hw

private lemma SW_one {B : I → Type} [∀ i, Fintype (B i)] {C : ∀ i, Finset (Finset (B i))} (i₀ : I) {E : Finset (Finset (B i₀))}
    (h : Red (C i₀) E) : Red (SW fun i _ => C i) (SW fun i _ => Function.update C i₀ E i) := by
  induction h with
  | refl => rw [Function.update_eq_self]
  | tail _ hE ih =>
    refine ih.trans (SW_step i₀ (fun i hi => ?_) ?_)
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    · rw [Function.update_self, Function.update_self]; exact hE

private lemma SW_red {B : I → Type} [∀ i, Fintype (B i)] {C C' : ∀ i, Finset (Finset (B i))} (h : ∀ i, Red (C i) (C' i)) :
    Red (SW fun i _ => C i) (SW fun i _ => C' i) := by
  have h' : ∀ J : Finset I, Red (SW fun i _ => C i) (SW fun i _ => (fun j => if j ∈ J then C' j else C j) i) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, if_false]; exact Relation.ReflTransGen.refl
    | insert i₀ J hi ih =>
      have h1 := SW_one (C := fun j => if j ∈ J then C' j else C j) i₀ (E := C' i₀) (by simp only [if_neg hi]; exact h i₀)
      have h2 : Function.update (fun j => if j ∈ J then C' j else C j) i₀ (C' i₀) = fun j => if j ∈ insert i₀ J then C' j else C j := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [Function.update_of_ne hj, hj]
      rw [h2] at h1
      exact ih.trans h1
  have := h' univ
  simpa using this

private def mS {B B' : I → Type} (a : ∀ i, B i → B' i) : SV B → SV B'
  | none => none
  | some ⟨i, none⟩ => some ⟨i, none⟩
  | some ⟨i, some u⟩ => some ⟨i, some (a i u)⟩

private lemma mS_ap {B B' : I → Type} (a : ∀ i, B i → B' i) (b : Bool) (i : I) : mS a (ap b i) = ap b i := by
  cases b <;> rfl
private lemma mS_lb {B B' : I → Type} (a : ∀ i, B i → B' i) (i : I) (u : B i) : mS a (lb i u) = lb i (a i u) := rfl

private lemma mS_inj {B B' : I → Type} {a : ∀ i, B i → B' i} (ha : ∀ i, Injective (a i)) : Injective (mS a) := by
  rintro (_ | ⟨i, _ | u⟩) (_ | ⟨j, _ | v⟩) h
  · rfl
  · simp [mS] at h
  · simp [mS] at h
  · simp [mS] at h
  · simp only [mS, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  · simp only [mS, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h; simp at h
  · simp [mS] at h
  · simp only [mS, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h; simp at h
  · simp only [mS, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h' := ha i (by simpa using h)
    rw [h']

private lemma Img_SW {B B' : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (B' i)] {a : ∀ i, B i → B' i} (ha : ∀ i, Injective (a i))
    (C : ∀ i, Finset (Finset (B i))) : Img (mS a) (SW fun i _ => C i) = SW fun i _ => Img (a i) (C i) := by
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨g1, g2⟩ := mem_SW.mp hw
    refine mem_SW.mpr ⟨g1.image _, ?_⟩
    rcases g2 with g2 | ⟨i, b, σ, hσ, g2⟩
    · left; intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [g2 x hx]; rfl
    · right
      refine ⟨i, b, _, image_mem_Img hσ, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl (mS_ap a b i)
      · exact Or.inr ⟨_, Finset.mem_image_of_mem _ hu, rfl⟩
  · intro hs
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    have hr : ∀ y ∈ s, ∃ x, mS a x = y := by
      intro y hy
      rcases g2 with g2 | ⟨i, b, σ, hσ, g2⟩
      · exact ⟨none, (g2 y hy).symm⟩
      · rcases g2 y hy with rfl | ⟨u, hu, rfl⟩
        · exact ⟨_, mS_ap a b i⟩
        · obtain ⟨w, _, rfl⟩ := mem_Img_iff.mp hσ
          obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨lb i u', rfl⟩
    have h2 : (univ.filter fun x => mS a x ∈ s).image (mS a) = s := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, rfl⟩ := hr y hy
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [← h2]
    refine image_mem_Img (mem_SW.mpr ⟨?_, ?_⟩)
    · rw [← h2] at g1; exact Finset.image_nonempty.mp g1
    · rcases g2 with g2 | ⟨i, b, σ, hσ, g2⟩
      · left; intro x hx
        have := g2 _ (Finset.mem_filter.mp hx).2
        exact mS_inj ha this
      · right
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hσ
        refine ⟨i, b, w, hw, fun x hx => ?_⟩
        rcases g2 _ (Finset.mem_filter.mp hx).2 with h | ⟨u, hu, h⟩
        · left; rw [← mS_ap a b i] at h; exact mS_inj ha h
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
          right; exact ⟨u', hu', mS_inj ha h⟩

private lemma Good_SW {L O : Type} [Fintype L] [Fintype O] {S : I → Finset (Finset L)} {Y : Finset (Finset O)} {p : I → L → O}
    (h : ∀ i, Good (S i) Y (p i)) :
    Good (SW (B := fun _ => L) fun i _ => S i) (SW (B := fun _ : I => O) fun _ _ => Y) (mS p) := by
  choose h1 h2 h3 Z hZ Q a b ha hb hQa hQb hc using h
  refine ⟨simp_SW, simp_SW, ?_, SV Z, inferInstance, SW fun i _ => Q i, mS a, mS b, mS_inj ha, mS_inj hb, ?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨τ.image (mS p), ?_, fun v hv => Finset.mem_image_of_mem _ hv⟩
    obtain ⟨g1, g2⟩ := mem_SW.mp hτ
    refine mem_SW.mpr ⟨g1.image _, ?_⟩
    rcases g2 with g2 | ⟨i, c, σ, hσ, g2⟩
    · left; intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [g2 x hx]; rfl
    · right
      obtain ⟨w, hw, h4⟩ := h3 i σ hσ
      refine ⟨i, c, w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl (mS_ap p c i)
      · exact Or.inr ⟨_, h4 u hu, rfl⟩
  · rw [Img_SW ha]; exact SW_red hQa
  · rw [Img_SW hb]; exact SW_red hQb
  · intro τ hτ
    refine ⟨τ.image (mS a) ∪ τ.image (mS b ∘ mS p), ?_, fun v hv =>
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv),
       Finset.mem_union_right _ (Finset.mem_image_of_mem (mS b ∘ mS p) hv)⟩⟩
    have hsplit : ∀ y ∈ τ.image (mS a) ∪ τ.image (mS b ∘ mS p), ∃ x ∈ τ, y = mS a x ∨ y = mS b (mS p x) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inl rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inr rfl⟩
    obtain ⟨g1, g2⟩ := mem_SW.mp hτ
    refine mem_SW.mpr ⟨(g1.image _).mono Finset.subset_union_left, ?_⟩
    rcases g2 with g2 | ⟨i, c, σ, hσ, g2⟩
    · left; intro y hy
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rw [g2 x hx] at hy
      rcases hy with rfl | rfl <;> rfl
    · right
      obtain ⟨w, hw, h4⟩ := hc i σ hσ
      refine ⟨i, c, w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
      · rw [mS_ap, mS_ap, mS_ap] at hy
        left; exact hy.elim id id
      · right
        rcases hy with rfl | rfl
        · exact ⟨_, (h4 u hu).1, rfl⟩
        · exact ⟨_, (h4 u hu).2, rfl⟩
end Susp

private noncomputable def WS (r k : ℕ) : Finset (Finset (Option (Fin r × Fin (k + 1)))) := univ.filter (W r k)
private lemma mem_WS {r k : ℕ} {s} : s ∈ WS r k ↔ W r k s := by simp [WS]
private lemma simp_WS (r k : ℕ) : Simp (WS r k) := fun s hs =>
  ⟨(mem_WS.mp hs).1, fun t hts ht => mem_WS.mpr (W_mono (mem_WS.mp hs) hts ht)⟩

private lemma lb_mem_FT {I : Type} [Fintype I] {B : I → Type} {b : Bool} {i : I} {σ : Finset (B i)} {s : Finset (SV B)} (h : FT b i σ s) {j : I} {u : B j}
    (hu : lb j u ∈ s) : ∃ v ∈ σ, (lb j u : SV B) = lb i v := by
  rcases h _ hu with h | h
  · exact (lb_ne _ _ _ _ h).elim
  · exact h

private lemma wedge_good (r k : ℕ) : ∃ g, Good (SW (B := fun _ : Fin r => OO k) fun _ _ => YY k) (WS r (k + 1)) g := by
  have hcard : Fintype.card (OO k) = k + 2 := by simp
  let e : Fin (k + 1 + 1) ≃ OO k := (Fintype.equivFinOfCardEq hcard).symm
  let Bt : Fin r → Type := fun _ => OO k
  let F : Finset (Finset (OO k)) := univ.filter fun s => s.Nonempty
  let D : ∀ i : Fin r, Bool → Finset (Finset (OO k)) := fun _ b => if b then YY k else F
  let b : Option (Fin r × Fin (k + 1 + 1)) → SV Bt := fun y => match y with
    | none => none
    | some (i, c) => lb (B := Bt) i (e c)
  let g : SV Bt → Option (Fin r × Fin (k + 1 + 1)) := fun y => match y with
    | none => none
    | some ⟨i, none⟩ => some (i, 0)
    | some ⟨i, some o⟩ => some (i, e.symm o)
  have hglb : ∀ i o, g (lb (B := Bt) i o) = some (i, e.symm o) := fun _ _ => rfl
  have hblb : ∀ i c, b (some (i, c)) = lb (B := Bt) i (e c) := fun _ _ => rfl
  have hbg : ∀ i (o : OO k), b (g (lb (B := Bt) i o)) = lb (B := Bt) i o := by
    intro i o; rw [hglb, hblb, Equiv.apply_symm_apply]
  have hbinj : Injective b := by
    rintro (_ | ⟨i, c⟩) (_ | ⟨j, d⟩) h
    · rfl
    · exact (lb_none (B := Bt) _ _ h.symm).elim
    · exact (lb_none (B := Bt) _ _ h).elim
    · have h' : lb (B := Bt) i (e c) = lb (B := Bt) j (e d) := h
      obtain rfl := lb_idx h'
      rw [e.injective (lb_inj (B := Bt) h')]
  have hYF : YY k ⊆ F := fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_YY.mp hs).1⟩
  have huF : (univ : Finset (OO k)) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩
  have hsub : SW (B := Bt) (fun _ _ => YY k) ⊆ SW (B := Bt) D := by
    intro s hs
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    refine mem_SW.mpr ⟨g1, g2.imp id ?_⟩
    rintro ⟨i, c, σ, hσ, h⟩
    refine ⟨i, c, σ, ?_, h⟩
    cases c
    · exact hYF hσ
    · exact hσ

  have hW1 : ∀ t, W r (k + 1) t → t.image b ∈ SW (B := Bt) D := by
    rintro t ⟨g1, g2, g3⟩
    refine mem_SW.mpr ⟨g1.image _, ?_⟩
    by_cases h0 : ∀ y ∈ t, y = none
    · left; intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [h0 x hx]
    · push Not at h0
      obtain ⟨y₀, hy₀, hn⟩ := h0
      obtain ⟨⟨i, c₀⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hn
      right
      by_cases hN : none ∈ t
      · refine ⟨i, true, univ.filter fun o => some (i, e.symm o) ∈ t, ?_, ?_⟩
        · change _ ∈ YY k
          refine mem_YY.mpr ⟨⟨e c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy₀⟩⟩, ?_⟩
          have h1 : ((univ.filter fun o => some (i, e.symm o) ∈ t).image fun o => some (i, e.symm o)) ⊆ t.erase none := by
            intro y hy
            obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_erase.mpr ⟨by simp, (Finset.mem_filter.mp ho).2⟩
          have h2 := Finset.card_le_card h1
          rw [Finset.card_image_of_injective _ (fun o o' h => by simpa using h), Finset.card_erase_of_mem hN] at h2
          refine le_trans (le_of_eq ?_) (h2.trans (by omega : t.card - 1 ≤ k + 1))
          congr
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases x with _ | ⟨j, c⟩
          · exact Or.inl rfl
          · obtain rfl : j = i := g3 (j, c) (i, c₀) hx hy₀
            exact Or.inr ⟨e c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, rfl⟩
      · refine ⟨i, false, univ, huF, fun y hy => ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases x with _ | ⟨j, c⟩
        · exact (hN hx).elim
        · obtain rfl : j = i := g3 (j, c) (i, c₀) hx hy₀
          exact Or.inr ⟨e c, Finset.mem_univ _, rfl⟩
  have hW2 : ∀ s ∈ SW (B := Bt) D, (∀ i, (some ⟨i, none⟩ : SV Bt) ∉ s) → s ∈ Img b (WS r (k + 1)) := by
    intro s hs hq
    have h1 : (s.image g).image b = s := by
      rw [Finset.image_image]
      refine (Finset.image_congr (g := id) fun y hy => ?_).trans Finset.image_id
      rcases y with _ | ⟨i, _ | o⟩
      · rfl
      · exact (hq i hy).elim
      · exact hbg i o
    rw [← h1]
    refine image_mem_Img (mem_WS.mpr ?_)
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    refine ⟨g1.image _, ?_⟩
    rcases g2 with g2 | ⟨i, c, σ, hσ, g2⟩
    · have h2 : s.image g ⊆ {none} := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [g2 x hx]; simp [g]
      refine ⟨(Finset.card_le_card h2).trans (by simp), fun a b' ha hb' => ?_⟩
      have := h2 ha; simp at this
    · cases c
      · have h2 : s.image g ⊆ (univ : Finset (Fin (k + 1 + 1))).image fun c => some (i, c) := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
          · exact (hq i hx).elim
          · exact Finset.mem_image.mpr ⟨e.symm u, Finset.mem_univ _, rfl⟩
        refine ⟨(Finset.card_le_card h2).trans (Finset.card_image_le.trans (by simp)), fun a b' ha hb' => ?_⟩
        obtain ⟨_, _, h3⟩ := Finset.mem_image.mp (h2 ha)
        obtain ⟨_, _, h4⟩ := Finset.mem_image.mp (h2 hb')
        rw [← Option.some.inj h3, ← Option.some.inj h4]
      · have hσ' : σ ∈ YY k := hσ
        have h2 : s.image g ⊆ insert none (σ.image fun o => some (i, e.symm o)) := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        have h5 : ∀ a, some a ∈ s.image g → a.1 = i := by
          intro a ha
          rcases Finset.mem_insert.mp (h2 ha) with h | h
          · simp at h
          · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h
            rw [← Option.some.inj h3]
        refine ⟨(Finset.card_le_card h2).trans ((Finset.card_insert_le _ _).trans ?_), fun a b' ha hb' => (h5 a ha).trans (h5 b' hb').symm⟩
        exact Nat.succ_le_succ (Finset.card_image_le.trans (mem_YY.mp hσ').2)
  have hq0 : ∀ s ∈ Img b (WS r (k + 1)), ∀ i, (some ⟨i, none⟩ : SV Bt) ∉ s := by
    intro s hs i hi
    obtain ⟨w, _, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hi
    rcases x with _ | ⟨j, c⟩
    · simp [b] at hx
    · exact lb_ne (B := Bt) false j i (e c) hx
  have hqt : ∀ s ∈ SW (B := Bt) D, ∀ i, (some ⟨i, none⟩ : SV Bt) ∈ s → FT (B := Bt) false i univ s := by
    intro s hs i hi
    obtain ⟨_, g2 | ⟨j, c, σ, hσ, g2⟩⟩ := mem_SW.mp hs
    · have := g2 _ hi; simp at this
    · have h1 : (some ⟨i, none⟩ : SV Bt) = ap c j := by
        rcases g2 _ hi with h | ⟨u, _, h⟩
        · exact h
        · exact (lb_ne (B := Bt) false j i u h.symm).elim
      cases c
      · obtain rfl : i = j := by simp only [ap] at h1; simpa using h1
        exact fun y hy => (g2 y hy).imp id fun ⟨u, _, h⟩ => ⟨u, Finset.mem_univ _, h⟩
      · simp [ap] at h1
  refine ⟨g, simp_SW, simp_WS _ _, ?_, SV Bt, inferInstance, SW (B := Bt) D, id, b, injective_id, hbinj, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨_, g2 | ⟨i, c, σ, hσ, g2⟩⟩ := mem_SW.mp hτ
    · refine ⟨{none}, mem_WS.mpr ⟨by simp, by simp, fun a b' ha => by simp at ha⟩, fun v hv => ?_⟩
      rw [g2 v hv]; simp [g]
    · cases c
      · refine ⟨(univ : Finset (Fin (k + 1 + 1))).image fun c => some (i, c), mem_WS.mpr ⟨Finset.univ_nonempty.image _,
          Finset.card_image_le.trans (by simp), fun a b' ha hb' => ?_⟩, fun v hv => ?_⟩
        · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp ha
          obtain ⟨_, _, h4⟩ := Finset.mem_image.mp hb'
          rw [← Option.some.inj h3, ← Option.some.inj h4]
        · rcases g2 v hv with rfl | ⟨u, hu, rfl⟩
          · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨e.symm u, Finset.mem_univ _, rfl⟩
      · have h5 : ∀ a, some a ∈ insert none (σ.image fun o => some (i, e.symm o)) → a.1 = i := by
          intro a ha
          rcases Finset.mem_insert.mp ha with h | h
          · simp at h
          · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h
            rw [← Option.some.inj h3]
        refine ⟨insert none (σ.image fun o => some (i, e.symm o)), mem_WS.mpr ⟨Finset.insert_nonempty _ _,
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (mem_YY.mp hσ).2)),
          fun a b' ha hb' => (h5 a ha).trans (h5 b' hb').symm⟩, fun v hv => ?_⟩
        rcases g2 v hv with rfl | ⟨u, hu, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  ·
    have h0 : Img id (SW (B := Bt) fun _ _ => YY k) = SW (B := Bt) fun _ _ => YY k := Img_id _
    refine Eq.subst (motive := fun X => Red (SW (B := Bt) D) X) h0.symm ?_
    let t : SV Bt → SV Bt := fun y => match y with
      | none => none
      | some ⟨i, _⟩ => some ⟨i, none⟩
    have key : ∀ s ∈ SW (B := Bt) D, s ∉ SW (B := Bt) (fun _ _ => YY k) → ∃ i, FT (B := Bt) false i univ s ∧ ∀ o, lb (B := Bt) i o ∈ s := by
      intro s hs hs'
      obtain ⟨g1, g2 | ⟨i, c, σ, hσ, g2⟩⟩ := mem_SW.mp hs
      · exact (hs' (mem_SW.mpr ⟨g1, Or.inl g2⟩)).elim
      · cases c
        · have g3 : FT (B := Bt) false i univ s := fun y hy => (g2 y hy).imp id fun ⟨u, _, h⟩ => ⟨u, Finset.mem_univ _, h⟩
          refine ⟨i, g3, fun o => ?_⟩
          by_contra ho
          refine hs' (mem_SW.mpr ⟨g1, Or.inr ⟨i, false, univ.erase o, mem_YY.mpr ?_, fun y hy => ?_⟩⟩)
          · have h1 : (univ.erase o : Finset (OO k)).card = k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; rfl
            exact ⟨Finset.card_pos.mp (by omega), h1.le⟩
          · refine (g3 y hy).imp id ?_
            rintro ⟨u, _, rfl⟩
            exact ⟨u, Finset.mem_erase.mpr ⟨fun h => ho (h ▸ hy), Finset.mem_univ _⟩, rfl⟩
        · exact (hs' (mem_SW.mpr ⟨g1, Or.inr ⟨i, true, σ, hσ, g2⟩⟩)).elim
    refine togg simp_SW simp_SW hsub (fun y => ∃ i o, y = lb (B := Bt) i o) t ?_ ?_ ?_
    · rintro _ ⟨i, o, rfl⟩ ⟨j, u, h⟩
      exact lb_ne (B := Bt) false j i u h.symm
    · intro s hs hs'
      obtain ⟨i, _, h⟩ := key s hs hs'
      exact ⟨_, h none, i, none, rfl⟩
    · rintro s hs hs' _ hy ⟨j, o, rfl⟩
      obtain ⟨i, h1, h2⟩ := key s hs hs'
      obtain ⟨_, _, h3⟩ := lb_mem_FT h1 hy
      obtain rfl := lb_idx h3
      have ht : t (lb (B := Bt) j o) = some ⟨j, none⟩ := rfl
      rw [ht]
      constructor
      · refine mem_SW.mpr ⟨Finset.insert_nonempty _ _, Or.inr ⟨j, false, univ, huF, fun y hy => ?_⟩⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inl rfl
        · exact h1 y hy
      · intro hc
        have h4 : ∀ o, lb (B := Bt) j o ∈ s.erase (some ⟨j, none⟩) := fun o =>
          Finset.mem_erase.mpr ⟨lb_ne (B := Bt) false j j o, h2 o⟩
        obtain ⟨_, g2 | ⟨i, c, σ, hσ, g2⟩⟩ := mem_SW.mp hc
        · exact lb_none (B := Bt) _ _ (g2 _ (h4 none))
        · obtain ⟨_, _, h5⟩ := lb_mem_FT g2 (h4 none)
          obtain rfl := lb_idx h5
          have h6 : σ = univ := by
            refine Finset.eq_univ_iff_forall.mpr fun o => ?_
            obtain ⟨v, hv, h7⟩ := lb_mem_FT g2 (h4 o)
            exact lb_inj h7 ▸ hv
          have h7 := (mem_YY.mp hσ).2
          rw [h6, Finset.card_univ, hcard] at h7
          omega
  · let t : SV Bt → SV Bt := fun y => match y with
      | none => none
      | some ⟨i, _⟩ => lb (B := Bt) i (e 0)
    refine togg simp_SW (simp_Img (simp_WS _ _)) ?_ (fun y => ∃ i, y = (some ⟨i, none⟩ : SV Bt)) t ?_ ?_ ?_
    · intro s hs
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
      exact hW1 w (mem_WS.mp hw)
    · rintro _ ⟨i, rfl⟩ ⟨j, h⟩
      exact lb_ne (B := Bt) false i j (e 0) h
    · intro s hs hs'
      by_contra hc; push Not at hc
      exact hs' (hW2 s hs fun i hi => hc _ hi i rfl)
    · rintro s hs hs' _ hy ⟨i, rfl⟩
      have h1 := hqt s hs i hy
      have ht : t (some ⟨i, none⟩) = lb (B := Bt) i (e 0) := rfl
      rw [ht]
      constructor
      · refine mem_SW.mpr ⟨Finset.insert_nonempty _ _, Or.inr ⟨i, false, univ, huF, fun y hy => ?_⟩⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inr ⟨_, Finset.mem_univ _, rfl⟩
        · exact h1 y hy
      · intro hc
        exact hq0 _ hc i (Finset.mem_erase.mpr ⟨(lb_ne (B := Bt) false i i (e 0)).symm, hy⟩)
  · intro τ hτ
    obtain ⟨g1, g2⟩ := mem_SW.mp hτ
    have hn : b (g none) = none := rfl
    rcases g2 with g2 | ⟨i, c, σ, hσ, g2⟩
    · refine ⟨τ, hsub hτ, fun v hv => ?_⟩
      have h1 := g2 v hv
      subst h1
      exact ⟨hv, hv⟩
    · cases c
      · refine ⟨insert (some ⟨i, none⟩) ((univ : Finset (OO k)).image fun o => lb (B := Bt) i o), mem_SW.mpr ⟨Finset.insert_nonempty _ _,
          Or.inr ⟨i, false, univ, huF, fun y hy => ?_⟩⟩, fun v hv => ?_⟩
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Or.inl rfl
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
            exact Or.inr ⟨u, Finset.mem_univ _, rfl⟩
        · have hl : ∀ o, lb (B := Bt) i o ∈ insert (some ⟨i, none⟩) ((univ : Finset (OO k)).image fun o => lb (B := Bt) i o) := fun o =>
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ o))
          rcases g2 v hv with rfl | ⟨u, _, rfl⟩
          · exact ⟨Finset.mem_insert_self _ _, hl (e 0)⟩
          · exact ⟨hl u, by rw [hbg]; exact hl u⟩
      · refine ⟨τ, hsub hτ, fun v hv => ?_⟩
        rcases g2 v hv with rfl | ⟨u, _, rfl⟩
        · exact ⟨hv, hv⟩
        · exact ⟨hv, by rw [hbg]; exact hv⟩

private lemma push {n₀ D : ℕ} (hn : n₀ ≤ D) (x : ℕ → TT) (hx : ∀ j, n₀ ≤ j → j < D → Lay j (x j) (x (j + 1))) (t₀ : TT)
    (h : ∃ p, Good (x n₀).2 t₀.2 p) :
    ∃ u : ℕ → TT, u n₀ = t₀ ∧ (∀ j, n₀ ≤ j → j < D → Lay j (u j) (u (j + 1))) ∧ ∃ p, Good (x D).2 (u D).2 p := by
  obtain ⟨u, hu0, hu⟩ := chain (n₀ := n₀) (D := D) (fun j t => ∃ p, Good (x j).2 t.2 p) t₀ h (by
    rintro j ⟨b', Y'⟩ hj hjD ⟨p', hG'⟩
    obtain ⟨r₄, m₄, S₄, f₄, e₄, hq⟩ := hx j hj hjD
    obtain ⟨o1, o2, o3, o4⟩ := (lay_iff hG'.1).mp hq
    have hG3 := (hG'.att o2).left e₄
    rw [← o4] at hG3
    exact lay_mk hG'.2.1 o1 (legal_comp hG'.2.2.1 o2) o3 hG3)
  exact ⟨u, hu0, fun j hj hjD => (hu j hj).2 hjD, (hu D hn).1 le_rfl⟩

private lemma att_point {a r m : ℕ} {X : Finset (Finset (Fin a))} (v₀ : Fin a) (hv : ∀ v, v = v₀) (hX : {v₀} ∈ X)
    {S : Fin r → Finset (Finset (Fin m))} (hS : ∀ i, Simp (S i)) (f : Fin r → Fin m → Fin a) :
    ∃ h : SV (fun _ : Fin r => Fin m) ≃ Fin a ⊕ Fin r × Option (Fin m), Att X S f = Img h (SW (B := fun _ => Fin m) fun i _ => S i) := by
  let h : SV (fun _ : Fin r => Fin m) ≃ Fin a ⊕ Fin r × Option (Fin m) :=
    { toFun := fun y => match y with | none => inl v₀ | some ⟨i, x⟩ => inr (i, x)
      invFun := fun y => match y with | inl _ => none | inr (i, x) => some ⟨i, x⟩
      left_inv := by rintro (_ | ⟨i, x⟩) <;> rfl
      right_inv := by
        rintro (v | ⟨i, x⟩)
        · rw [hv v]
        · rfl }
  refine ⟨h, ?_⟩
  have hl : ∀ i u, h (lb (B := fun _ : Fin r => Fin m) i u) = inr (i, some u) := fun _ _ => rfl
  have h0 : h none = inl v₀ := rfl
  have h1 : ∀ i, h (some ⟨i, none⟩) = inr (i, none) := fun _ => rfl
  ext s
  rw [mem_Att, mem_Img_equiv, mem_SW, Finset.image_nonempty]
  refine and_congr_right fun hne => ?_
  constructor
  · rintro (⟨w, _, hb⟩ | ⟨i, σ, hσ, hc⟩ | ⟨i, σ, hσ, t, hc⟩)
    · left; intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, _, rfl⟩ := hb x hx
      rfl
    · right
      refine ⟨i, false, σ, hσ, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases hc x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · right
      refine ⟨i, true, σ, hσ, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases hc x hx with ⟨u, hu, _, rfl⟩ | ⟨u, _, _, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
      · exact Or.inl rfl
  · have hback : ∀ x ∈ s, h.symm x ∈ s.image h.symm := fun x hx => Finset.mem_image_of_mem _ hx
    have hsy : ∀ x y, h.symm x = y → x = h y := fun x y e => by rw [← e, Equiv.apply_symm_apply]
    rintro (hb | ⟨i, b, σ, hσ, hc⟩)
    · left
      refine ⟨_, hX, fun y hy => ⟨v₀, Finset.mem_singleton_self _, ?_⟩⟩
      exact (hsy _ _ (hb _ (hback y hy))).trans h0
    · cases b
      · right; left
        refine ⟨i, σ, hσ, fun y hy => ?_⟩
        rcases hc _ (hback y hy) with e | ⟨u, hu, e⟩
        · exact Or.inl (hsy _ _ e)
        · exact Or.inr ⟨u, hu, hsy _ _ e⟩
      · right; right
        obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image σ id (hS i σ hσ).1
        refine ⟨i, σ, hσ, t, fun y hy => ?_⟩
        rcases hc _ (hback y hy) with e | ⟨u, hu, e⟩
        · exact Or.inr ⟨t, ht, le_rfl, by rw [hv (f i t)]; exact (hsy _ _ e).trans h0⟩
        · exact Or.inl ⟨u, hu, hmax u hu, hsy _ _ e⟩

theorem final : Aux361723.Tower.Claim3 := by
  intro N F hF Tw k D hk hD hT
  obtain ⟨M, X, ⟨e, he⟩, hst, hP⟩ := hT
  have he' : ∀ s, s ∈ X k ↔ W 0 k (s.image e) := by
    intro s; rw [he s, Finset.mem_filter]; unfold W; simp only [Finset.mem_univ, true_and]
  have hXk := simp_of_iff e he'
  have hnone : ∀ y : Option (Fin 0 × Fin (k + 1)), y = none := by
    rintro (_ | ⟨i, _⟩)
    · rfl
    · exact i.elim0
  have hv : ∀ v, v = e.symm none := fun v => by rw [← hnone (e v), Equiv.symm_apply_apply]
  have hpt : {e.symm none} ∈ X k := by
    rw [he']
    refine ⟨by simp, by simp, fun a => a.1.elim0⟩

  obtain ⟨r', m, S, f, e', hl⟩ := hst k le_rfl (by omega)
  have hl' : LayD k _ _ (X k) (X (k + 1)) r' m S f e' := hl
  obtain ⟨g1, g2, g3, g4⟩ := (lay_iff hXk).mp hl'
  obtain ⟨h, hh⟩ := att_point (e.symm none) hv hpt g1 f
  choose p hp using fun i => sph_good (g1 i) (g3 i)
  have hG1 := ((Good_SW hp).left h).left e'
  rw [← hh, ← g4] at hG1
  let e₁ := Fintype.equivFin (SV fun _ : Fin r' => OO k)
  have hG1' := hG1.right e₁

  let x : ℕ → TT := fun j => ⟨M j, X j⟩
  have hx : ∀ j, k + 1 ≤ j → j < D → Lay j (x j) (x (j + 1)) := fun j hj hjD => hst j (by omega) hjD
  obtain ⟨u, hu0, hu, p₁, hu'⟩ := push (by omega : k + 1 ≤ D) x hx ⟨_, Img e₁ (SW (B := fun _ : Fin r' => OO k) fun _ _ => YY k)⟩ ⟨_, hG1'⟩

  obtain ⟨g, hg⟩ := wedge_good r' k
  let b := Fintype.card (Option (Fin r' × Fin (k + 1 + 1)))
  let e₂ : Fin b ≃ Option (Fin r' × Fin (k + 1 + 1)) := (Fintype.equivFin _).symm
  have hG2 := (hg.left e₁).right e₂.symm
  obtain ⟨w, hw0, hw, p₂, hw'⟩ := push (by omega : k + 1 ≤ D) u hu ⟨b, Img e₂.symm (WS r' (k + 1))⟩ (by rw [hu0]; exact ⟨_, hG2⟩)
  refine ⟨r', fun j => (w j).1, fun j => (w j).2, ?_, ?_, ?_⟩
  · have h3 : ∃ e₅ : Fin (w (k + 1)).1 ≃ Option (Fin r' × Fin (k + 1 + 1)), ∀ s, s ∈ (w (k + 1)).2 ↔ W r' (k + 1) (s.image e₅) := by
      rw [hw0]
      refine ⟨e₂, fun s => ?_⟩
      change s ∈ Img e₂.symm (WS r' (k + 1)) ↔ _
      rw [mem_Img_equiv, mem_WS, Equiv.symm_symm]
    obtain ⟨e₅, h3⟩ := h3
    refine ⟨e₅, fun s => ?_⟩
    rw [h3 s, Finset.mem_filter]; unfold W; simp only [Finset.mem_univ, true_and]
  · intro j hj hjD
    exact hw j hj hjD
  · intro P hiso hcol hPD
    refine hP P hiso hcol ?_
    have h3 : P (w D).2 := hPD
    exact (hu'.iff (P := P) hiso hcol).mp ((hw'.iff (P := P) hiso hcol).mp h3)

end Kit

end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H3

private theorem towerUp : Aux361723.Tower.Claim3 :=
  OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H3.final
end

theorem OMA.solution : OMA.R_mo_361723_R2.H3 :=
  ⟨Aux361723.Start.assemble startOne startTwo, towerUp⟩
