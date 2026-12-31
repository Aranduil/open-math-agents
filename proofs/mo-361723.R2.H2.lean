import OMAReductions.R_mo_361723_R2
import Mathlib

/- 楔和的映射分类及单纯同伦，含公开 PR 366489。
   由 lefttosolve2/open-math-agents 中 mo-361723.R1 系列改编，Apache-2.0。
   原证明与归约作者 @bigdegenenergy。本文件重组了声明、依赖和证明。 -/

section
open CategoryTheory AlgebraicTopology OMA.S_mo_361723 Finset Sum Matrix Function

namespace Aux361723.MatrixSteps
open Classical
private def Claim3 : Prop :=
  ∀ n r : ℕ, 2 ≤ n →
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let F m := Fin r → Finset (Finset (Fin m)); let Fm m := Fin r → Fin m → V
  let K m (S : F m) (f : Fm m) := univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m)) =>
    s.Nonempty ∧ (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
    s ⊆ insert (inr (j, none)) (σ.image g) ∨ ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  let S0 : F (n + 2) := fun _ => univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
  let f0 : Fm (n + 2) := fun j => Fin.cases (motive := fun _ => V) none fun k => some (j, k)
  ∀ m (S : F m) (f : Fm m),
  let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
  (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) →
  (∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
    (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
    (∀ j, Bijective (hΨ j)) ∧ (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
      (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
    ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = (if i = j then (1 : ℤ) else 0) • Hn.map (TopCat.ofHom (hΨ j))) →
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
    (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
    (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
    (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
    σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
    (P C ↔ P ((C.erase σ).erase τ))) → P (K (n + 2) S0 f0) → P (K m S f)

end Aux361723.MatrixSteps
end

section
open CategoryTheory AlgebraicTopology Finset Sum Function

namespace Aux361723.Model

open Classical

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private lemma isSimpComplex_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτ : τ ∈ C) (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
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
          have ha' := hτρ.1 ha
          rcases Finset.mem_insert.mp ha' with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : P C ↔ P ((C.erase σ).erase τ) := hcol σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτC hτσ hfree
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
          rcases Finset.mem_insert.mp this with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          have : a ∈ insert x t := h.symm ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | hat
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

private noncomputable def cylFace {VL : Type} [DecidableEq VL] {N : ℕ} (F : Fin N → VL)
    (ρ : Finset (Fin N)) (k : Fin N) : Finset (VL ⊕ Option (Fin N)) :=
  (ρ.filter (· ≤ k)).image (fun u => inr (some u)) ∪ (ρ.filter (k ≤ ·)).image (inl ∘ F)

private noncomputable def MC {VL : Type} [Fintype VL] [DecidableEq VL]
    (L : Finset (Finset VL)) {N : ℕ} (T : Finset (Finset (Fin N))) (F : Fin N → VL) :
    Finset (Finset (VL ⊕ Option (Fin N))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ L.image (image inl) ∨ ∃ ρ ∈ T,
      s ⊆ insert (inr none) (ρ.image fun u => inr (some u)) ∨
      ∃ k : Fin N, s ⊆ cylFace F ρ k)

private lemma mem_MC {VL : Type} [Fintype VL] [DecidableEq VL] {L : Finset (Finset VL)}
    {N : ℕ} {T : Finset (Finset (Fin N))} {F : Fin N → VL}
    {s : Finset (VL ⊕ Option (Fin N))} :
    s ∈ MC L T F ↔ s.Nonempty ∧
      (s ∈ L.image (image inl) ∨ ∃ ρ ∈ T,
        s ⊆ insert (inr none) (ρ.image fun u => inr (some u)) ∨
        ∃ k : Fin N, s ⊆ cylFace F ρ k) := by
  simp [MC]

private lemma image_inl_of_subset_image {VL W : Type} [DecidableEq VL] [DecidableEq W] {L : Finset (Finset VL)}
    (hL : IsSimpComplex L) {w : Finset VL} (hw : w ∈ L)
    {s : Finset (VL ⊕ W)} (hs : s.Nonempty) (hsub : s ⊆ w.image inl) :
    s ∈ L.image (image inl) := by
  let w' := w.filter fun v => inl v ∈ s
  have hw'img : w'.image inl = s := by
    ext x
    simp only [Finset.mem_image, w', Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hsub hx)
      exact ⟨v, ⟨hv, hx⟩, rfl⟩
  refine Finset.mem_image.mpr ⟨w', (hL w hw).2 w' (Finset.filter_subset _ _) ?_, hw'img⟩
  obtain ⟨x, hx⟩ := hs
  rw [← hw'img] at hx
  obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
  exact ⟨v, hv⟩

private lemma isSimpComplex_MC {VL : Type} [Fintype VL] [DecidableEq VL] {L : Finset (Finset VL)}
    (hL : IsSimpComplex L) {N : ℕ} (T : Finset (Finset (Fin N))) (F : Fin N → VL) :
    IsSimpComplex (MC L T F) := by
  intro s hs
  rw [mem_MC] at hs
  refine ⟨hs.1, fun t hts ht => ?_⟩
  rw [mem_MC]
  refine ⟨ht, ?_⟩
  rcases hs.2 with hLin | ⟨ρ, hρT, hcone | ⟨k, hcyl⟩⟩
  · left
    obtain ⟨w, hwL, rfl⟩ := Finset.mem_image.mp hLin
    exact image_inl_of_subset_image hL hwL ht hts
  · exact Or.inr ⟨ρ, hρT, Or.inl (hts.trans hcone)⟩
  · exact Or.inr ⟨ρ, hρT, Or.inr ⟨k, hts.trans hcyl⟩⟩

private lemma cylFace_mono {VL : Type} [DecidableEq VL] {N : ℕ} (F : Fin N → VL)
    {τ σ : Finset (Fin N)} (hτσ : τ ⊆ σ) (k : Fin N) :
    cylFace F τ k ⊆ cylFace F σ k := by
  intro x hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hτσ hu'.1, hu'.2⟩, rfl⟩)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hτσ hu'.1, hu'.2⟩, rfl⟩)

private lemma mc_collapse_step {VL : Type} [Fintype VL] [DecidableEq VL] {L : Finset (Finset VL)}
    (hL : IsSimpComplex L) {N : ℕ} {T : Finset (Finset (Fin N))} {F : Fin N → VL}
    (hT : IsSimpComplex T) (hF : ∀ ρ ∈ T, ρ.image F ∈ L)
    {σ τ : Finset (Fin N)} (hσ : σ ∈ T) (hτ : τ ∈ T) (hτσ : τ ⊂ σ)
    (hcard : σ.card = τ.card + 1) (hfree : ∀ ρ ∈ T, τ ⊂ ρ → ρ = σ)
    (P : Finset (Finset (VL ⊕ Option (Fin N))) → Prop)
    (hcol : ∀ {C : Finset (Finset (VL ⊕ Option (Fin N)))} (a b), IsSimpComplex C →
      a ∈ C → b ∈ C → b ⊂ a → a.card = b.card + 1 → (∀ ρ ∈ C, b ⊂ ρ → ρ = a) →
      (P C ↔ P ((C.erase a).erase b))) :
    P (MC L T F) ↔ P (MC L ((T.erase σ).erase τ) F) := by
  let T' := (T.erase σ).erase τ
  let g : Fin N → VL ⊕ Option (Fin N) := fun u => inr (some u)
  have hg_inj : Function.Injective g := fun _ _ h => Option.some.inj (inr.inj h)
  have hT'_ne : T'.Nonempty := by
    obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_of_ssubset hτσ
    have hτne := (hT τ hτ).1
    have hσge2 : 2 ≤ σ.card := by
      have : 1 ≤ τ.card := Finset.Nonempty.card_pos hτne
      omega
    refine ⟨{v}, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
      (hT σ hσ).2 {v} (Finset.singleton_subset_iff.mpr hvσ) (Finset.singleton_nonempty v)⟩⟩⟩
    · intro h; exact hvτ (h ▸ Finset.mem_singleton_self v)
    · intro h; rw [← h, Finset.card_singleton] at hσge2; omega
  let stage (lim : ℕ) : Finset (Finset (VL ⊕ Option (Fin N))) :=
    univ.filter fun s => s.Nonempty ∧
      (s ∈ MC L T' F ∨ ∃ k : Fin N, k.1 < lim ∧ s ⊆ cylFace F σ k)
  have hstage_mem : ∀ lim s, s ∈ stage lim ↔ s.Nonempty ∧
      (s ∈ MC L T' F ∨ ∃ k : Fin N, k.1 < lim ∧ s ⊆ cylFace F σ k) := fun lim s => by
    simp [stage]
  have hstage_simp : ∀ lim, IsSimpComplex (stage lim) := by
    intro lim s hs
    rw [hstage_mem] at hs
    refine ⟨hs.1, fun t hts ht => ?_⟩
    rw [hstage_mem]
    refine ⟨ht, ?_⟩
    rcases hs.2 with h1 | ⟨k, hk, hsub⟩
    · exact Or.inl ((isSimpComplex_MC hL T' F s h1).2 t hts ht)
    · exact Or.inr ⟨k, hk, hts.trans hsub⟩
  have hstage0 : stage 0 = MC L T' F := by
    ext s
    rw [hstage_mem]
    constructor
    · rintro ⟨_, h1 | ⟨k, hk, _⟩⟩
      · exact h1
      · omega
    · intro hs
      exact ⟨(isSimpComplex_MC hL T' F s hs).1, Or.inl hs⟩
  let cσ : Finset (VL ⊕ Option (Fin N)) := insert (inr none) (σ.image g)
  let cτ : Finset (VL ⊕ Option (Fin N)) := insert (inr none) (τ.image g)
  have hnone_not : ∀ (ρ : Finset (Fin N)), (inr none : VL ⊕ Option (Fin N)) ∉ ρ.image g := by
    intro ρ h
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h
    simp [g] at h
  have hcσ_mem : cσ ∈ MC L T F := by
    rw [mem_MC]; exact ⟨Finset.insert_nonempty _ _, Or.inr ⟨σ, hσ, Or.inl (subset_refl _)⟩⟩
  have hcτ_mem : cτ ∈ MC L T F := by
    rw [mem_MC]; exact ⟨Finset.insert_nonempty _ _, Or.inr ⟨τ, hτ, Or.inl (subset_refl _)⟩⟩
  have hcτ_lt : cτ ⊂ cσ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.insert_subset_insert _ (Finset.image_subset_image hτσ.1), ?_⟩
    intro heq
    obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_of_ssubset hτσ
    have hv_in : g v ∈ cτ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hvσ)
    rcases Finset.mem_insert.mp hv_in with h | h
    · simp [g] at h
    · obtain ⟨u, huτ, huv⟩ := Finset.mem_image.mp h
      exact hvτ (hg_inj huv ▸ huτ)
  have hc_card : cσ.card = cτ.card + 1 := by
    dsimp only [cσ, cτ]
    rw [Finset.card_insert_of_notMem (hnone_not σ), Finset.card_insert_of_notMem (hnone_not τ),
      Finset.card_image_of_injective _ hg_inj, Finset.card_image_of_injective _ hg_inj, hcard]
  have hc_free : ∀ ρ ∈ MC L T F, cτ ⊂ ρ → ρ = cσ := by
    intro ρ hρ hlt
    rw [mem_MC] at hρ
    have hnone_ρ : inr none ∈ ρ := hlt.1 (Finset.mem_insert_self _ _)
    rcases hρ.2 with hLin | ⟨ρT, hρT, hcone | ⟨k, hcyl⟩⟩
    · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hLin
      rw [← hw] at hnone_ρ
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hnone_ρ; simp at h
    · have hτsub : τ ⊆ ρT := by
        intro u hu
        have huρ : g u ∈ ρ := hlt.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hu))
        rcases Finset.mem_insert.mp (hcone huρ) with h | h
        · simp [g] at h
        · obtain ⟨u', hu'ρ, heq⟩ := Finset.mem_image.mp h
          exact hg_inj heq ▸ hu'ρ
      have hτne : τ ≠ ρT := by
        intro heq; subst heq; exact hlt.ne (Finset.Subset.antisymm hlt.1 hcone)
      have hρeq : ρT = σ := hfree ρT hρT (Finset.ssubset_iff_subset_ne.mpr ⟨hτsub, hτne⟩)
      subst hρeq
      refine Finset.Subset.antisymm hcone ?_
      have hcard_lt : cτ.card < ρ.card := Finset.card_lt_card hlt
      have hcard_le : ρ.card ≤ cσ.card := Finset.card_le_card hcone
      have hcard_eq : ρ.card = cσ.card := by omega
      exact (Finset.eq_of_subset_of_card_le hcone (le_of_eq hcard_eq.symm)).symm.subset
    · rcases Finset.mem_union.mp (hcyl hnone_ρ) with h1 | h2
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp [g] at h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
  have hcone_step : P (MC L T F) ↔ P (((MC L T F).erase cσ).erase cτ) :=
    hcol cσ cτ (isSimpComplex_MC hL T F) hcσ_mem hcτ_mem hcτ_lt hc_card hc_free
  have hcone_eq : ((MC L T F).erase cσ).erase cτ = stage N := by
    ext s
    rw [Finset.mem_erase, Finset.mem_erase, mem_MC, hstage_mem]
    constructor
    · rintro ⟨hncτ, hncσ, hsne, hrest⟩
      refine ⟨hsne, ?_⟩
      rcases hrest with hLin | ⟨ρ, hρT, hcone | ⟨k, hcyl⟩⟩
      · left; rw [mem_MC]; exact ⟨hsne, Or.inl hLin⟩
      · by_cases hρ' : ρ ∈ T'
        · left; rw [mem_MC]; exact ⟨hsne, Or.inr ⟨ρ, hρ', Or.inl hcone⟩⟩
        · have hρeq : ρ = σ ∨ ρ = τ := by
            by_contra hno; push Not at hno
            exact hρ' (Finset.mem_erase.mpr ⟨hno.2, Finset.mem_erase.mpr ⟨hno.1, hρT⟩⟩)
          have hsubσ : s ⊆ insert (inr none) (σ.image g) := by
            rcases hρeq with rfl | rfl
            · exact hcone
            · exact hcone.trans (Finset.insert_subset_insert _ (Finset.image_subset_image hτσ.1))
          by_cases hnone : inr none ∈ s
          · left
            let s0 : Finset (Fin N) := σ.filter fun u => g u ∈ s
            have hs_eq : s = insert (inr none) (s0.image g) := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_image, s0, Finset.mem_filter]
              constructor
              · intro hx
                rcases Finset.mem_insert.mp (hsubσ hx) with rfl | hx2
                · exact Or.inl rfl
                · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
                  exact Or.inr ⟨u, ⟨huσ, hx⟩, rfl⟩
              · rintro (rfl | ⟨u, ⟨_, hu⟩, rfl⟩)
                · exact hnone
                · exact hu
            by_cases hs0ne : s0.Nonempty
            · have hs0T : s0 ∈ T := (hT σ hσ).2 s0 (Finset.filter_subset _ _) hs0ne
              have hs0T' : s0 ∈ T' := by
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hs0T⟩⟩
                · intro h; apply hncτ; rw [hs_eq, h]
                · intro h; apply hncσ; rw [hs_eq, h]
              rw [mem_MC]; exact ⟨hsne, Or.inr ⟨s0, hs0T', Or.inl (by rw [hs_eq])⟩⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hs0ne
              rw [hs0ne, Finset.image_empty] at hs_eq
              obtain ⟨ρ0, hρ0⟩ := hT'_ne
              rw [mem_MC]; refine ⟨hsne, Or.inr ⟨ρ0, hρ0, Or.inl ?_⟩⟩
              rw [hs_eq]
              exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.empty_subset _⟩
          · right
            have hσne : σ.Nonempty := (hT σ hσ).1
            let kmax := σ.max' hσne
            refine ⟨kmax, kmax.2, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp (hsubσ hx) with rfl | hx2
            · exact absurd hx hnone
            · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
              exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨u, Finset.mem_filter.mpr ⟨huσ, Finset.le_max' σ u huσ⟩, rfl⟩)
      · by_cases hρ' : ρ ∈ T'
        · left; rw [mem_MC]; exact ⟨hsne, Or.inr ⟨ρ, hρ', Or.inr ⟨k, hcyl⟩⟩⟩
        · have hρeq : ρ = σ ∨ ρ = τ := by
            by_contra hno; push Not at hno
            exact hρ' (Finset.mem_erase.mpr ⟨hno.2, Finset.mem_erase.mpr ⟨hno.1, hρT⟩⟩)
          right
          refine ⟨k, k.2, ?_⟩
          rcases hρeq with rfl | rfl
          · exact hcyl
          · exact hcyl.trans (cylFace_mono F hτσ.1 k)
    · rintro ⟨hsne, h1 | ⟨k, _, hcyl⟩⟩
      · have hnotcσ : s ≠ cσ := by
          intro heq; subst heq; rw [mem_MC] at h1
          rcases h1.2 with hLin | ⟨ρ, hρT', hcone | ⟨k, hcyl⟩⟩
          · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hLin
            have : (inr none : VL ⊕ Option (Fin N)) ∈ w.image inl := by rw [hw]; exact Finset.mem_insert_self _ _
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp this; simp at h
          · have hσsub : σ ⊆ ρ := by
              intro u hu
              have hu_in : g u ∈ cσ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hu)
              rcases Finset.mem_insert.mp (hcone hu_in) with h | h
              · simp [g] at h
              · obtain ⟨u', hu'ρ, heq⟩ := Finset.mem_image.mp h
                exact hg_inj heq ▸ hu'ρ
            have hρT : ρ ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hρT')
            have hρeq : ρ = σ := hfree ρ hρT (lt_of_lt_of_le hτσ hσsub)
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp hρT').2).1 hρeq
          · have hnone_in : inr none ∈ cylFace F ρ k := hcyl (Finset.mem_insert_self _ _)
            rcases Finset.mem_union.mp hnone_in with h | h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp [g] at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        have hnotcτ : s ≠ cτ := by
          intro heq; subst heq; rw [mem_MC] at h1
          rcases h1.2 with hLin | ⟨ρ, hρT', hcone | ⟨k, hcyl⟩⟩
          · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hLin
            have : (inr none : VL ⊕ Option (Fin N)) ∈ w.image inl := by rw [hw]; exact Finset.mem_insert_self _ _
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp this; simp at h
          · have hτsub : τ ⊆ ρ := by
              intro u hu
              have hu_in : g u ∈ cτ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hu)
              rcases Finset.mem_insert.mp (hcone hu_in) with h | h
              · simp [g] at h
              · obtain ⟨u', hu'ρ, heq⟩ := Finset.mem_image.mp h
                exact hg_inj heq ▸ hu'ρ
            have hρT : ρ ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hρT')
            rcases eq_or_ssubset_of_subset hτsub with rfl | hss
            · exact (Finset.mem_erase.mp hρT').1 rfl
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hρT').2).1 (hfree ρ hρT hss)
          · have hnone_in : inr none ∈ cylFace F ρ k := hcyl (Finset.mem_insert_self _ _)
            rcases Finset.mem_union.mp hnone_in with h | h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp [g] at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        refine ⟨hnotcτ, hnotcσ, hsne, ?_⟩
        rw [mem_MC] at h1
        rcases h1.2 with hLin | ⟨ρ, hρT', hrest⟩
        · exact Or.inl hLin
        · exact Or.inr ⟨ρ, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hρT'), hrest⟩
      · have hnone_not_s : inr none ∉ s := by
          intro hnone
          rcases Finset.mem_union.mp (hcyl hnone) with h | h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp [g] at h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        refine ⟨fun h => hnone_not_s (h ▸ Finset.mem_insert_self _ _),
          fun h => hnone_not_s (h ▸ Finset.mem_insert_self _ _), hsne,
          Or.inr ⟨σ, hσ, Or.inr ⟨k, hcyl⟩⟩⟩
  rw [hcone_eq] at hcone_step
  have hstep_k : ∀ k : Fin N, P (stage (k.1 + 1)) ↔ P (stage k.1) := by
    intro k
    by_cases hkσ : k ∈ σ
    · let C := stage (k.1 + 1)
      let x : VL ⊕ Option (Fin N) := inl (F k)
      let pS : Finset (VL ⊕ Option (Fin N)) → Prop := fun s => s ∉ stage k.1 ∧ x ∉ s
      let S := C.filter pS
      have hmemS : ∀ s, s ∈ S ↔ s ∈ C ∧ s ∉ stage k.1 ∧ x ∉ s := fun s => by
        dsimp only [S, pS]; exact Finset.mem_filter
      have hSC : S ⊆ C := fun s hs => ((hmemS s).mp hs).1
      have hsub_ck : ∀ s ∈ C, s ∉ stage k.1 → s ⊆ cylFace F σ k := by
        intro s hsC hns
        dsimp only [C] at hsC
        rw [hstage_mem] at hsC
        rcases hsC.2 with h1 | ⟨k', hk', hsub⟩
        · exfalso; exact hns ((hstage_mem k.1 s).mpr ⟨hsC.1, Or.inl h1⟩)
        · by_cases hlt : k'.1 < k.1
          · exfalso; exact hns ((hstage_mem k.1 s).mpr ⟨hsC.1, Or.inr ⟨k', hlt, hsub⟩⟩)
          · have hkeq : k' = k := Fin.ext (by omega)
            subst hkeq; exact hsub
      have hgk_mem : ∀ s ∈ C, s ∉ stage k.1 → g k ∈ s := by
        intro s hsC hns
        have hsub := hsub_ck s hsC hns
        by_contra hngk
        let uSet := σ.filter fun u => g u ∈ s
        by_cases hu_ne : uSet.Nonempty
        · let k' := uSet.max' hu_ne
          have hk'u : k' ∈ uSet := Finset.max'_mem uSet hu_ne
          have hgk's : g k' ∈ s := (Finset.mem_filter.mp hk'u).2
          have hk'_le : k' ≤ k := by
            rcases Finset.mem_union.mp (hsub hgk's) with h1 | h2
            · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
              exact hg_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp [g] at h
          have hk'_lt : k'.1 < k.1 := lt_of_le_of_ne hk'_le (fun h => hngk ((Fin.ext h) ▸ hgk's))
          apply hns
          rw [hstage_mem]
          refine ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inr ⟨k', hk'_lt, ?_⟩⟩
          intro y hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            have hu' := Finset.mem_filter.mp hu
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨hu'.1, Finset.le_max' uSet u (Finset.mem_filter.mpr ⟨hu'.1, hy⟩)⟩, rfl⟩)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            have hu' := Finset.mem_filter.mp hu
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨hu'.1, le_trans hk'_le hu'.2⟩, rfl⟩)
        · rw [Finset.not_nonempty_iff_eq_empty] at hu_ne
          have hs_in_L : s ∈ L.image (image inl) := by
            refine image_inl_of_subset_image hL (hF σ hσ) (hstage_simp (k.1 + 1) s hsC).1 ?_
            intro y hy
            rcases Finset.mem_union.mp (hsub hy) with h1 | h2
            · exfalso
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
              have : u ∈ uSet := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hy⟩
              rw [hu_ne] at this; simp at this
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
              exact Finset.mem_image.mpr ⟨F u, Finset.mem_image_of_mem F (Finset.mem_filter.mp hu).1, rfl⟩
          apply hns
          rw [hstage_mem]
          exact ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inl ((mem_MC).mpr
            ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inl hs_in_L⟩)⟩
      have hpair : ∀ s ∈ S, x ∉ s ∧ insert x s ∈ C ∧ insert x s ∉ S := by
        intro s hs
        have hs' := (hmemS s).mp hs
        refine ⟨hs'.2.2, ?_, fun h => ((hmemS _).mp h).2.2 (Finset.mem_insert_self x s)⟩
        have hsub := hsub_ck s hs'.1 hs'.2.1
        dsimp only [C]
        rw [hstage_mem]
        refine ⟨Finset.insert_nonempty _ _, Or.inr ⟨k, Nat.lt_succ_self _, Finset.insert_subset ?_ hsub⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkσ, le_rfl⟩, rfl⟩)
      have hclosed : ∀ s ∈ S, ∀ ρ ∈ C, s ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
        intro s hs ρ hρ hlt
        have hs' := (hmemS s).mp hs
        have hρns : ρ ∉ stage k.1 := fun h => hs'.2.1 ((hstage_simp k.1 ρ h).2 s hlt.1
          (hstage_simp (k.1 + 1) s hs'.1).1)
        by_cases hxρ : x ∈ ρ
        · right
          refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
          have hs_sub : s ⊆ ρ.erase x := fun y hy =>
            Finset.mem_erase.mpr ⟨fun h => hs'.2.2 (h ▸ hy), hlt.1 hy⟩
          have her_ne : (ρ.erase x).Nonempty := (hstage_simp (k.1 + 1) s hs'.1).1.mono hs_sub
          have herC : ρ.erase x ∈ C := (hstage_simp (k.1 + 1) ρ hρ).2 _ (Finset.erase_subset _ _) her_ne
          have her_ns : ρ.erase x ∉ stage k.1 := fun h =>
            hs'.2.1 ((hstage_simp k.1 _ h).2 s hs_sub (hstage_simp (k.1 + 1) s hs'.1).1)
          exact (hmemS _).mpr ⟨herC, her_ns, Finset.notMem_erase _ _⟩
        · left
          exact (hmemS ρ).mpr ⟨hρ, hρns, hxρ⟩
      have hbatch := batch_collapse P hcol S.card C S x rfl (hstage_simp (k.1 + 1)) hSC hpair hclosed
      have hset : C \ (S ∪ S.image (insert x)) = stage k.1 := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        constructor
        · rintro ⟨hsC, hnotS, hnotT⟩
          by_contra hns
          by_cases hxs : x ∈ s
          · apply hnotT
            refine Finset.mem_image.mpr ⟨s.erase x, ?_, Finset.insert_erase hxs⟩
            have hgk : g k ∈ s := hgk_mem s hsC hns
            have hgk_er : g k ∈ s.erase x := Finset.mem_erase.mpr ⟨by simp [g, x], hgk⟩
            have herC : s.erase x ∈ C := (hstage_simp (k.1 + 1) s hsC).2 _ (Finset.erase_subset _ _) ⟨g k, hgk_er⟩
            have her_ns : s.erase x ∉ stage k.1 := by
              intro hmem
              rw [hstage_mem] at hmem
              rcases hmem.2 with hT'm | ⟨k', hk', hsub'⟩
              · rw [mem_MC] at hT'm
                rcases hT'm.2 with hLin | ⟨ρ, hρT', hcone | ⟨k2, hcyl2⟩⟩
                · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hLin
                  rw [← hw] at hgk_er
                  obtain ⟨_, _, h⟩ := Finset.mem_image.mp hgk_er; simp [g] at h
                · have hkρ : k ∈ ρ := by
                    rcases Finset.mem_insert.mp (hcone hgk_er) with h | h
                    · simp [g] at h
                    · obtain ⟨u, huρ, hu_eq⟩ := Finset.mem_image.mp h
                      exact hg_inj hu_eq ▸ huρ
                  have hs_ck := hsub_ck s hsC hns
                  apply hns
                  rw [hstage_mem]
                  refine ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inl ((mem_MC).mpr
                    ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inr ⟨ρ, hρT', Or.inr ⟨k, ?_⟩⟩⟩)⟩
                  intro y hy
                  by_cases hyx : y = x
                  · subst hyx
                    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkρ, le_rfl⟩, rfl⟩)
                  · have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
                    rcases Finset.mem_insert.mp (hcone hy_er) with h | h
                    · exfalso
                      rcases Finset.mem_union.mp (hs_ck hy) with h1 | h2
                      · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; rw [h] at h1; simp [g] at h1
                      · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; rw [h] at h2; simp at h2
                    · obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp h
                      have huk : u ≤ k := by
                        rcases Finset.mem_union.mp (hs_ck hy) with h1 | h2
                        · obtain ⟨u', hu', hu_eq⟩ := Finset.mem_image.mp h1
                          exact hg_inj hu_eq ▸ (Finset.mem_filter.mp hu').2
                        · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [g] at h2
                      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huρ, huk⟩, rfl⟩)
                · have hkρ : k ∈ ρ ∧ k ≤ k2 := by
                    rcases Finset.mem_union.mp (hcyl2 hgk_er) with h1 | h2
                    · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
                      exact hg_inj hu_eq ▸ Finset.mem_filter.mp hu
                    · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [g] at h2
                  have hs_ck := hsub_ck s hsC hns
                  apply hns
                  rw [hstage_mem]
                  refine ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inl ((mem_MC).mpr
                    ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inr ⟨ρ, hρT', Or.inr ⟨k, ?_⟩⟩⟩)⟩
                  intro y hy
                  by_cases hyx : y = x
                  · subst hyx
                    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkρ.1, le_rfl⟩, rfl⟩)
                  · have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
                    rcases Finset.mem_union.mp (hcyl2 hy_er) with h1 | h2
                    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                      have huρ := (Finset.mem_filter.mp hu).1
                      have huk : u ≤ k := by
                        rcases Finset.mem_union.mp (hs_ck hy) with ha | hb
                        · obtain ⟨u', hu', hu_eq⟩ := Finset.mem_image.mp ha
                          exact hg_inj hu_eq ▸ (Finset.mem_filter.mp hu').2
                        · obtain ⟨_, _, hb⟩ := Finset.mem_image.mp hb; simp [g] at hb
                      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huρ, huk⟩, rfl⟩)
                    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                      have hu' := Finset.mem_filter.mp hu
                      exact Finset.mem_union_right _ (Finset.mem_image.mpr
                        ⟨u, Finset.mem_filter.mpr ⟨hu'.1, le_trans hkρ.2 hu'.2⟩, rfl⟩)
              · rcases Finset.mem_union.mp (hsub' hgk_er) with h1 | h2
                · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
                  have hle : k ≤ k' := hg_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
                  omega
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [g] at h2
            exact (hmemS _).mpr ⟨herC, her_ns, Finset.notMem_erase _ _⟩
          · exact hnotS ((hmemS s).mpr ⟨hsC, hns, hxs⟩)
        · intro hs_prev
          have hsC : s ∈ C := by
            dsimp only [C]
            rw [hstage_mem] at hs_prev ⊢
            refine ⟨hs_prev.1, ?_⟩
            rcases hs_prev.2 with h1 | ⟨k', hk', hsub⟩
            · exact Or.inl h1
            · exact Or.inr ⟨k', Nat.lt_succ_of_lt hk', hsub⟩
          refine ⟨hsC, fun h => ((hmemS s).mp h).2.1 hs_prev, fun hT => ?_⟩
          obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hT
          exact ((hmemS t).mp htS).2.1 ((hstage_simp k.1 _ hs_prev).2 t
            (Finset.subset_insert _ _) (hstage_simp (k.1 + 1) t (hSC htS)).1)
      rw [hset] at hbatch
      exact hbatch
    · have heq : stage (k.1 + 1) = stage k.1 := by
        ext s
        rw [hstage_mem, hstage_mem]
        constructor
        · rintro ⟨hsne, h1 | ⟨k', hk', hsub⟩⟩
          · exact ⟨hsne, Or.inl h1⟩
          · by_cases hlt : k'.1 < k.1
            · exact ⟨hsne, Or.inr ⟨k', hlt, hsub⟩⟩
            · have hkeq : k' = k := Fin.ext (by omega)
              subst k'
              let lo := σ.filter (· ≤ k)
              by_cases hlo : lo.Nonempty
              · let k0 := lo.max' hlo
                have hk0lo : k0 ∈ lo := Finset.max'_mem lo hlo
                have hk0σ : k0 ∈ σ := (Finset.mem_filter.mp hk0lo).1
                have hk0le : k0 ≤ k := (Finset.mem_filter.mp hk0lo).2
                have hk0lt : k0.1 < k.1 := lt_of_le_of_ne hk0le (fun h => hkσ ((Fin.ext h) ▸ hk0σ))
                refine ⟨hsne, Or.inr ⟨k0, hk0lt, hsub.trans ?_⟩⟩
                intro y hy
                rcases Finset.mem_union.mp hy with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  have hu' := Finset.mem_filter.mp hu
                  exact Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨u, Finset.mem_filter.mpr ⟨hu'.1, Finset.le_max' lo u hu⟩, rfl⟩)
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  have hu' := Finset.mem_filter.mp hu
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨u, Finset.mem_filter.mpr ⟨hu'.1, le_trans hk0le hu'.2⟩, rfl⟩)
              · rw [Finset.not_nonempty_iff_eq_empty] at hlo
                have hs_in_L : s ∈ L.image (image inl) := by
                  refine image_inl_of_subset_image hL (hF σ hσ) hsne ?_
                  intro y hy
                  rcases Finset.mem_union.mp (hsub hy) with h1 | h2
                  · obtain ⟨u, hu, _⟩ := Finset.mem_image.mp h1
                    have hulo : u ∈ lo := hu
                    rw [hlo] at hulo; simp at hulo
                  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                    exact Finset.mem_image.mpr ⟨F u, Finset.mem_image_of_mem F (Finset.mem_filter.mp hu).1, rfl⟩
                exact ⟨hsne, Or.inl ((mem_MC).mpr ⟨hsne, Or.inl hs_in_L⟩)⟩
        · rintro ⟨hsne, h1 | ⟨k', hk', hsub⟩⟩
          · exact ⟨hsne, Or.inl h1⟩
          · exact ⟨hsne, Or.inr ⟨k', Nat.lt_succ_of_lt hk', hsub⟩⟩
      rw [heq]
  have hsweep : ∀ m : ℕ, m ≤ N → (P (stage m) ↔ P (stage 0)) := by
    intro m
    induction m with
    | zero => intro _; exact Iff.rfl
    | succ m ih =>
      intro hm
      exact (hstep_k ⟨m, hm⟩).trans (ih (by omega))
  rw [hstage0] at hsweep
  exact hcone_step.trans (hsweep N le_rfl)

private lemma facePoset_iso_of_inj {Z Y : Type} [DecidableEq Z] [DecidableEq Y] {C : Finset (Finset Z)} {D : Finset (Finset Y)}
    (φ : Z → Y) (hφ : Function.Injective φ)
    (hmap : ∀ s, s ∈ C → s.image φ ∈ D)
    (hsurj : ∀ t ∈ D, ∃ s ∈ C, s.image φ = t) :
    ∃ e : {s : Finset Z // s ∈ C} ≃ {t : Finset Y // t ∈ D},
      ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1 := by
  have hinj : Function.Injective (fun a : {s : Finset Z // s ∈ C} => (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    intro a b hab
    apply Subtype.ext
    exact Finset.image_injective hφ (congrArg Subtype.val hab)
  have hsurj' : Function.Surjective (fun a : {s : Finset Z // s ∈ C} => (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact ⟨⟨s, hs⟩, rfl⟩
  let e := Equiv.ofBijective _ ⟨hinj, hsurj'⟩
  refine ⟨e, fun a b => ?_⟩
  change a.1 ⊆ b.1 ↔ a.1.image φ ⊆ b.1.image φ
  exact (Finset.image_subset_image_iff hφ).symm

private lemma mc_embed_iff {VL : Type} [Fintype VL] [DecidableEq VL] {L : Finset (Finset VL)}
    (hL : IsSimpComplex L) {N1 N2 : ℕ} (ι : Fin N1 ↪o Fin N2)
    (T : Finset (Finset (Fin N1))) (F1 : Fin N1 → VL) (F2 : Fin N2 → VL)
    (hF1 : ∀ ρ ∈ T, ρ.image F1 ∈ L) (hF12 : ∀ u, F2 (ι u) = F1 u)
    (P : ∀ {Z : Type}, Finset (Finset Z) → Prop)
    (hiso : ∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
      (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) :
    P (MC L T F1) ↔ P (MC L (T.image (image ι)) F2) := by
  let φ : VL ⊕ Option (Fin N1) → VL ⊕ Option (Fin N2) := fun
    | inl y => inl y
    | inr none => inr none
    | inr (some u) => inr (some (ι u))
  have hφ : Function.Injective φ := by
    intro a b hab
    rcases a with y1 | (_ | u1) <;> rcases b with y2 | (_ | u2) <;> simp [φ] at hab ⊢
    · exact hab
    · exact hab
  have hmap : ∀ s, s ∈ MC L T F1 → s.image φ ∈ MC L (T.image (image ι)) F2 := by
    intro s hs
    rw [mem_MC] at hs ⊢
    refine ⟨hs.1.image φ, ?_⟩
    rcases hs.2 with hLin | ⟨ρ, hρT, hcone | ⟨k, hcyl⟩⟩
    · left
      obtain ⟨w, hwL, rfl⟩ := Finset.mem_image.mp hLin
      refine Finset.mem_image.mpr ⟨w, hwL, ?_⟩
      ext x; simp [Finset.mem_image, φ]
    · right
      refine ⟨ρ.image ι, Finset.mem_image_of_mem _ hρT, Or.inl ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
      · exact Finset.mem_insert_self _ _
      · obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hx2
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ι u, Finset.mem_image_of_mem ι huρ, rfl⟩)
    · right
      refine ⟨ρ.image ι, Finset.mem_image_of_mem _ hρT, Or.inr ⟨ι k, ?_⟩⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        have hu' := Finset.mem_filter.mp hu
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨ι u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ι hu'.1, ι.map_rel_iff.mpr hu'.2⟩, rfl⟩)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        have hu' := Finset.mem_filter.mp hu
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨ι u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ι hu'.1, ι.map_rel_iff.mpr hu'.2⟩, ?_⟩)
        simp [φ, hF12]
  have hsurj : ∀ t ∈ MC L (T.image (image ι)) F2, ∃ s ∈ MC L T F1, s.image φ = t := by
    intro t ht
    rw [mem_MC] at ht
    have hrange : ∀ y ∈ t, ∃ x, φ x = y := by
      intro y hy
      rcases ht.2 with hLin | ⟨ρ', hρ', hcone | ⟨k', hcyl⟩⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hLin
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨inl v, rfl⟩
      · obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hρ'
        rcases Finset.mem_insert.mp (hcone hy) with rfl | hy2
        · exact ⟨inr none, rfl⟩
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hy2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu'
          exact ⟨inr (some u), rfl⟩
      · obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hρ'
        rcases Finset.mem_union.mp (hcyl hy) with h1 | h2
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
          exact ⟨inr (some u), rfl⟩
        · obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp h2
          exact ⟨inl (F2 u'), rfl⟩
    let s : Finset (VL ⊕ Option (Fin N1)) := univ.filter fun x => φ x ∈ t
    have hs_img : s.image φ = t := by
      ext y
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; obtain ⟨x, rfl⟩ := hrange y hy; exact ⟨x, hy, rfl⟩
    have hsne : s.Nonempty := by
      obtain ⟨y, hy⟩ := ht.1
      obtain ⟨x, rfl⟩ := hrange y hy
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    refine ⟨s, ?_, hs_img⟩
    rw [mem_MC]
    refine ⟨hsne, ?_⟩
    rcases ht.2 with hLin | ⟨ρ', hρ', hcone | ⟨k', hcyl⟩⟩
    · left
      obtain ⟨w, hwL, hw⟩ := Finset.mem_image.mp hLin
      refine Finset.mem_image.mpr ⟨w, hwL, ?_⟩
      ext x
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and, ← hw]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, hvx⟩
        rcases x with y | (_ | u) <;> simp [φ] at hvx
        exact ⟨v, hv, congrArg inl hvx⟩
    · right
      obtain ⟨ρ, hρT, rfl⟩ := Finset.mem_image.mp hρ'
      refine ⟨ρ, hρT, Or.inl ?_⟩
      intro x hx
      have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_insert.mp (hcone hφx) with h | h
      · have : x = inr none := hφ (by simpa [φ] using h)
        rw [this]; exact Finset.mem_insert_self _ _
      · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h
        obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hu'
        have : x = inr (some u) := hφ (by simpa [φ] using hu'eq.symm)
        rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huρ)
    · obtain ⟨ρ, hρT, rfl⟩ := Finset.mem_image.mp hρ'
      let lo := ρ.filter fun u => ι u ≤ k'
      by_cases hlo : lo.Nonempty
      · right
        let k := lo.max' hlo
        have hkle : ι k ≤ k' := (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
        refine ⟨ρ, hρT, Or.inr ⟨k, ?_⟩⟩
        intro x hx
        have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h1
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hu''.1
          have hxu : x = inr (some u) := hφ (by simpa [φ] using hu'eq.symm)
          rw [hxu]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huρ, Finset.le_max' lo u (Finset.mem_filter.mpr ⟨huρ, hu''.2⟩)⟩, rfl⟩)
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hu''.1
          have hxu : x = inl (F1 u) := hφ (by simpa [φ, hF12] using hu'eq.symm)
          rw [hxu]
          have hku : k ≤ u := ι.map_rel_iff.mp (le_trans hkle hu''.2)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huρ, hku⟩, rfl⟩)
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hlo
        refine image_inl_of_subset_image hL (hF1 ρ hρT) hsne ?_
        intro x hx
        have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
        · exfalso
          obtain ⟨u', hu', _⟩ := Finset.mem_image.mp h1
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hu''.1
          have : u ∈ lo := Finset.mem_filter.mpr ⟨huρ, hu''.2⟩
          rw [hlo] at this; simp at this
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
          obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
          have hxu : x = inl (F1 u) := hφ (by simpa [φ, hF12] using hu'eq.symm)
          rw [hxu]
          exact Finset.mem_image.mpr ⟨F1 u, Finset.mem_image_of_mem F1 huρ, rfl⟩
  obtain ⟨e, he⟩ := facePoset_iso_of_inj φ hφ hmap hsurj
  exact ⟨hiso e he, hiso e.symm (fun a b => by simpa using (he (e.symm a) (e.symm b)).symm)⟩

private abbrev BaseV (n r : ℕ) := Option (Fin r × Fin (n + 1))

private noncomputable def wedgeW (n r : ℕ) : Finset (Finset (BaseV n r)) :=
  univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

private lemma isSimpComplex_wedgeW (n r : ℕ) : IsSimpComplex (wedgeW n r) := by
  intro s hs
  simp only [wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine ⟨hs.1, fun t hts ht => ?_⟩
  simp only [wedgeW, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨ht, (Finset.card_le_card hts).trans hs.2.1, fun a b ha hb => hs.2.2 a b (hts ha) (hts hb)⟩

private noncomputable def KModel (n r m : ℕ)
    (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → BaseV n r) :
    Finset (Finset (BaseV n r ⊕ Fin r × Option (Fin m))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ (wedgeW n r).image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))

private noncomputable def KWithout (n r m : ℕ)
    (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → BaseV n r) (k0 : Fin r) :
    Finset (Finset (BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ (wedgeW n r).image (image inl) ∨ ∃ j : {j : Fin r // j ≠ k0}, ∃ σ ∈ S j.1,
      let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f j.1))

private lemma isSimpComplex_KWithout (n r m : ℕ)
    (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → BaseV n r) (k0 : Fin r) :
    IsSimpComplex (KWithout n r m S f k0) := by
  intro s hs
  simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine ⟨hs.1, fun t hts ht => ?_⟩
  simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨ht, ?_⟩
  rcases hs.2 with hW | ⟨j, σ, hσ, h1 | ⟨k, h2⟩⟩
  · left
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hW
    exact image_inl_of_subset_image (isSimpComplex_wedgeW n r) hw ht hts
  · exact Or.inr ⟨j, σ, hσ, Or.inl (hts.trans h1)⟩
  · exact Or.inr ⟨j, σ, hσ, Or.inr ⟨k, hts.trans h2⟩⟩

private lemma KModel_iff_MC_KWithout (n r m : ℕ)
    (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → BaseV n r) (k0 : Fin r)
    (P : ∀ {Z : Type}, Finset (Finset Z) → Prop)
    (hiso : ∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
      (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) :
    P (KModel n r m S f) ↔ P (MC (KWithout n r m S f k0) (S k0) (inl ∘ f k0)) := by
  let φ : (BaseV n r ⊕ Fin r × Option (Fin m)) ≃
      ((BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m)) ⊕ Option (Fin m)) :=
    { toFun := fun
        | inl v => inl (inl v)
        | inr (j, o) => if h : j = k0 then inr o else inl (inr (⟨j, h⟩, o))
      invFun := fun
        | inl (inl v) => inl v
        | inl (inr (j, o)) => inr (j.1, o)
        | inr o => inr (k0, o)
      left_inv := by
        rintro (v | ⟨j, o⟩)
        · rfl
        · by_cases h : j = k0
          · subst h; simp
          · simp [h]
      right_inv := by
        rintro ((v | ⟨⟨j, hj⟩, o⟩) | o)
        · rfl
        · simp [hj]
        · simp }
  have hmem : ∀ s, s ∈ KModel n r m S f ↔
      s.image φ ∈ MC (KWithout n r m S f k0) (S k0) (inl ∘ f k0) := by
    intro s
    simp only [KModel, mem_MC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_nonempty]
    constructor
    · rintro ⟨hsne, hW | ⟨j, σ, hσ, hcone | ⟨t, hcyl⟩⟩⟩
      · refine ⟨hsne, Or.inl ?_⟩
        obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hW
        refine Finset.mem_image.mpr ⟨w.image inl, ?_, ?_⟩
        · simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(isSimpComplex_wedgeW n r w hwW).1.image inl, Or.inl (Finset.mem_image_of_mem _ hwW)⟩
        · ext x; simp [Finset.mem_image, φ]
      · refine ⟨hsne, ?_⟩
        by_cases hjk : j = k0
        · subst hjk
          right
          refine ⟨σ, hσ, Or.inl ?_⟩
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
          · simp [φ]
          · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huσ, by simp [φ]⟩)
        · left
          let s' : Finset (BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m)) :=
            univ.filter fun z => inl z ∈ s.image φ
          have hs'_img : s'.image inl = s.image φ := by
            ext y
            simp only [Finset.mem_image, s', Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨z, hz, rfl⟩; exact hz
            · rintro ⟨x, hx, rfl⟩
              rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
              · exact ⟨inr (⟨j, hjk⟩, none), ⟨_, hx, by simp [φ, hjk]⟩, by simp [φ, hjk]⟩
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx2
                exact ⟨inr (⟨j, hjk⟩, some u), ⟨_, hx, by simp [φ, hjk]⟩, by simp [φ, hjk]⟩
          refine Finset.mem_image.mpr ⟨s', ?_, hs'_img⟩
          simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, Or.inr ⟨⟨j, hjk⟩, σ, hσ, Or.inl ?_⟩⟩
          · obtain ⟨x, hx⟩ := hsne
            have hφx : φ x ∈ s'.image inl := hs'_img.symm ▸ Finset.mem_image_of_mem φ hx
            obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hφx; exact ⟨z, hz⟩
          · intro z hz
            have hz' := (Finset.mem_filter.mp hz).2
            obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hz'
            rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
            · simp [φ, hjk] at hxz; rw [← hxz]; exact Finset.mem_insert_self _ _
            · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
              simp [φ, hjk] at hxz; rw [← hxz]
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huσ, rfl⟩)
      · refine ⟨hsne, ?_⟩
        by_cases hjk : j = k0
        · subst hjk
          right
          refine ⟨σ, hσ, Or.inr ⟨t, ?_⟩⟩
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, by simp [φ]⟩)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, by simp [φ]⟩)
        · left
          let s' : Finset (BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m)) :=
            univ.filter fun z => inl z ∈ s.image φ
          have hs'_img : s'.image inl = s.image φ := by
            ext y
            simp only [Finset.mem_image, s', Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨z, hz, rfl⟩; exact hz
            · rintro ⟨x, hx, rfl⟩
              rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
                exact ⟨inr (⟨j, hjk⟩, some u), ⟨_, hx, by simp [φ, hjk]⟩, by simp [φ, hjk]⟩
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
                exact ⟨inl (f j u), ⟨_, hx, by simp [φ]⟩, by simp [φ]⟩
          refine Finset.mem_image.mpr ⟨s', ?_, hs'_img⟩
          simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, Or.inr ⟨⟨j, hjk⟩, σ, hσ, Or.inr ⟨t, ?_⟩⟩⟩
          · obtain ⟨x, hx⟩ := hsne
            have hφx : φ x ∈ s'.image inl := hs'_img.symm ▸ Finset.mem_image_of_mem φ hx
            obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hφx; exact ⟨z, hz⟩
          · intro z hz
            have hz' := (Finset.mem_filter.mp hz).2
            obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hz'
            rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
              simp [φ, hjk] at hxz; rw [← hxz]
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
              simp [φ] at hxz; rw [← hxz]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    · rintro ⟨hsne, hLin | ⟨σ, hσ, hcone | ⟨t, hcyl⟩⟩⟩
      · refine ⟨hsne, ?_⟩
        obtain ⟨s', hs', hs'img⟩ := Finset.mem_image.mp hLin
        simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
        rcases hs'.2 with hW | ⟨⟨j, hjk⟩, σ, hσ, hcone | ⟨t, hcyl⟩⟩
        · left
          obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hW
          refine Finset.mem_image.mpr ⟨w, hwW, ?_⟩
          ext x
          constructor
          · intro hx
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            have hmem : inl (inl v) ∈ s.image φ := hs'img ▸ Finset.mem_image.mpr ⟨inl v, Finset.mem_image_of_mem inl hv, rfl⟩
            obtain ⟨x', hx', hφx'⟩ := Finset.mem_image.mp hmem
            have : x' = inl v := φ.injective (by simpa [φ] using hφx')
            exact this ▸ hx'
          · intro hx
            have hmem : φ x ∈ (w.image inl).image inl := hs'img.symm ▸ Finset.mem_image_of_mem φ hx
            obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
            have : x = inl v := φ.injective (by simpa [φ] using hzx.symm)
            rw [this]; exact Finset.mem_image_of_mem inl hv
        · right
          refine ⟨j, σ, hσ, Or.inl ?_⟩
          intro x hx
          have hmem : φ x ∈ s'.image inl := hs'img.symm ▸ Finset.mem_image_of_mem φ hx
          obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
          rcases Finset.mem_insert.mp (hcone hz) with rfl | hz2
          · have : x = inr (j, none) := φ.injective (by simpa [φ, hjk] using hzx.symm)
            rw [this]; exact Finset.mem_insert_self _ _
          · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hz2
            have : x = inr (j, some u) := φ.injective (by simpa [φ, hjk] using hzx.symm)
            rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huσ)
        · right
          refine ⟨j, σ, hσ, Or.inr ⟨t, ?_⟩⟩
          intro x hx
          have hmem : φ x ∈ s'.image inl := hs'img.symm ▸ Finset.mem_image_of_mem φ hx
          obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
          rcases Finset.mem_union.mp (hcyl hz) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            have : x = inr (j, some u) := φ.injective (by simpa [φ, hjk] using hzx.symm)
            rw [this]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            have : x = inl (f j u) := φ.injective (by simpa [φ] using hzx.symm)
            rw [this]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
      · refine ⟨hsne, Or.inr ⟨k0, σ, hσ, Or.inl ?_⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp (hcone (Finset.mem_image_of_mem φ hx)) with h | h
        · have : x = inr (k0, none) := φ.injective (by simpa [φ] using h)
          rw [this]; exact Finset.mem_insert_self _ _
        · obtain ⟨u, huσ, hu_eq⟩ := Finset.mem_image.mp h
          have : x = inr (k0, some u) := φ.injective (by simpa [φ] using hu_eq.symm)
          rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huσ)
      · refine ⟨hsne, Or.inr ⟨k0, σ, hσ, Or.inr ⟨t, ?_⟩⟩⟩
        intro x hx
        rcases Finset.mem_union.mp (hcyl (Finset.mem_image_of_mem φ hx)) with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
          have : x = inr (k0, some u) := φ.injective (by simpa [φ] using hu_eq.symm)
          rw [this]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          have : x = inl (f k0 u) := φ.injective (by simpa [φ] using hu_eq.symm)
          rw [this]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
  obtain ⟨e, he⟩ := facePoset_iso_of_inj φ φ.injective (fun s hs => (hmem s).mp hs)
    (fun t ht => ⟨t.image φ.symm, (hmem _).mpr (by simpa [Finset.image_image] using ht),
      by simpa [Finset.image_image] using Finset.image_id⟩)
  exact ⟨hiso e he, hiso e.symm (fun a b => by simpa using (he (e.symm a) (e.symm b)).symm)⟩

private lemma KModel_embed_all_iff (n r m1 m2 : ℕ) (ι : Fin m1 ↪o Fin m2)
    (S1 : Fin r → Finset (Finset (Fin m1))) (f1 : Fin r → Fin m1 → BaseV n r)
    (f2 : Fin r → Fin m2 → BaseV n r)
    (hSf : ∀ j, ∀ σ ∈ S1 j, σ.image (f1 j) ∈ wedgeW n r)
    (hf12 : ∀ j u, f2 j (ι u) = f1 j u)
    (P : ∀ {Z : Type}, Finset (Finset Z) → Prop)
    (hiso : ∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
      (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) :
    P (KModel n r m1 S1 f1) ↔ P (KModel n r m2 (fun j => (S1 j).image (image ι)) f2) := by
  let φ : BaseV n r ⊕ Fin r × Option (Fin m1) → BaseV n r ⊕ Fin r × Option (Fin m2) := fun
    | inl v => inl v
    | inr (j, none) => inr (j, none)
    | inr (j, some u) => inr (j, some (ι u))
  have hφ : Function.Injective φ := by
    intro a b hab
    rcases a with v1 | ⟨j1, (_ | u1)⟩ <;> rcases b with v2 | ⟨j2, (_ | u2)⟩ <;> simp [φ] at hab ⊢
    · exact hab
    · exact hab
    · exact ⟨hab.1, hab.2⟩
  have hmap : ∀ s, s ∈ KModel n r m1 S1 f1 →
      s.image φ ∈ KModel n r m2 (fun j => (S1 j).image (image ι)) f2 := by
    intro s hs
    simp only [KModel, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨hs.1.image φ, ?_⟩
    rcases hs.2 with hW | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
    · left
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hW
      refine Finset.mem_image.mpr ⟨w, hwW, ?_⟩
      ext x; simp [Finset.mem_image, φ]
    · right
      refine ⟨j, σ.image ι, Finset.mem_image_of_mem _ hσ, Or.inl ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
      · exact Finset.mem_insert_self _ _
      · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ι u, Finset.mem_image_of_mem ι huσ, rfl⟩)
    · right
      refine ⟨j, σ.image ι, Finset.mem_image_of_mem _ hσ, Or.inr ⟨ι k, ?_⟩⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        have hu' := Finset.mem_filter.mp hu
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨ι u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ι hu'.1, ι.map_rel_iff.mpr hu'.2⟩, rfl⟩)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        have hu' := Finset.mem_filter.mp hu
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨ι u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ι hu'.1, ι.map_rel_iff.mpr hu'.2⟩, ?_⟩)
        simp [φ, hf12]
  have hsurj : ∀ t ∈ KModel n r m2 (fun j => (S1 j).image (image ι)) f2,
      ∃ s ∈ KModel n r m1 S1 f1, s.image φ = t := by
    intro t ht
    simp only [KModel, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hrange : ∀ y ∈ t, ∃ x, φ x = y := by
      intro y hy
      rcases ht.2 with hW | ⟨j, σ', hσ', hcone | ⟨k', hcyl⟩⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨inl v, rfl⟩
      · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'
        rcases Finset.mem_insert.mp (hcone hy) with rfl | hy2
        · exact ⟨inr (j, none), rfl⟩
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hy2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu'
          exact ⟨inr (j, some u), rfl⟩
      · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'
        rcases Finset.mem_union.mp (hcyl hy) with h1 | h2
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
          exact ⟨inr (j, some u), rfl⟩
        · obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp h2
          exact ⟨inl (f2 j u'), rfl⟩
    let s := univ.filter fun x => φ x ∈ t
    have hs_img : s.image φ = t := by
      ext y
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; obtain ⟨x, rfl⟩ := hrange y hy; exact ⟨x, hy, rfl⟩
    have hsne : s.Nonempty := by
      obtain ⟨y, hy⟩ := ht.1; obtain ⟨x, rfl⟩ := hrange y hy
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    refine ⟨s, ?_, hs_img⟩
    simp only [KModel, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hsne, ?_⟩
    rcases ht.2 with hW | ⟨j, σ', hσ', hcone | ⟨k', hcyl⟩⟩
    · left
      obtain ⟨w, hwW, hw⟩ := Finset.mem_image.mp hW
      refine Finset.mem_image.mpr ⟨w, hwW, ?_⟩
      ext x
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and, ← hw]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, hvx⟩
        have : x = inl v := hφ (by simpa [φ] using hvx.symm)
        exact ⟨v, hv, this.symm⟩
    · right
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
      refine ⟨j, σ, hσ, Or.inl ?_⟩
      intro x hx
      have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_insert.mp (hcone hφx) with h | h
      · have : x = inr (j, none) := hφ (by simpa [φ] using h)
        rw [this]; exact Finset.mem_insert_self _ _
      · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h
        obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu'
        have : x = inr (j, some u) := hφ (by simpa [φ] using hu'eq.symm)
        rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huσ)
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
      let lo := σ.filter fun u => ι u ≤ k'
      by_cases hlo : lo.Nonempty
      · right
        let k := lo.max' hlo
        have hkle : ι k ≤ k' := (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
        refine ⟨j, σ, hσ, Or.inr ⟨k, ?_⟩⟩
        intro x hx
        have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h1
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
          have : x = inr (j, some u) := hφ (by simpa [φ] using hu'eq.symm)
          rw [this]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huσ, Finset.le_max' lo u (Finset.mem_filter.mpr ⟨huσ, hu''.2⟩)⟩, rfl⟩)
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
          have : x = inl (f1 j u) := hφ (by simpa [φ, hf12] using hu'eq.symm)
          rw [this]
          have hku : k ≤ u := ι.map_rel_iff.mp (le_trans hkle hu''.2)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huσ, hku⟩, rfl⟩)
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hlo
        refine image_inl_of_subset_image (isSimpComplex_wedgeW n r) (hSf j σ hσ) hsne ?_
        intro x hx
        have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
        · exfalso
          obtain ⟨u', hu', _⟩ := Finset.mem_image.mp h1
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
          have : u ∈ lo := Finset.mem_filter.mpr ⟨huσ, hu''.2⟩
          rw [hlo] at this; simp at this
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
          obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
          have : x = inl (f1 j u) := hφ (by simpa [φ, hf12] using hu'eq.symm)
          rw [this]
          exact Finset.mem_image.mpr ⟨f1 j u, Finset.mem_image_of_mem _ huσ, rfl⟩
  obtain ⟨e, he⟩ := facePoset_iso_of_inj φ hφ hmap hsurj
  exact ⟨hiso e he, hiso e.symm (fun a b => by simpa using (he (e.symm a) (e.symm b)).symm)⟩

private lemma compactSpace_realization {m : ℕ} (S : Finset (Finset (Fin m))) :
    CompactSpace ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} := by
  have heq : {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} =
      stdSimplex ℝ (Fin m) ∩ ⋃ σ ∈ S, ⋂ (u : Fin m) (_ : u ∉ σ), {x : Fin m → ℝ | x u = 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx, σ, hσ, hsupp⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      have hge := hx.1 u
      by_contra hne
      exact hu (hsupp u (lt_of_le_of_ne hge (Ne.symm hne)))
    · rintro ⟨hx, σ, hσ, hzero⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hnot
      exact (ne_of_gt hu) (hzero u hnot)
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ (Fin m)) ?_
  refine S.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply u) continuous_const

private def Claim1 : Prop :=
  ∀ n r : ℕ, 2 ≤ n → ∀ j : Fin r,
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let RW := {y : V → ℝ | y ∈ stdSimplex ℝ _ ∧ ∃ s ∈ W, ∀ v, 0 < y v → v ∈ s}
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  ∀ (g g0 : C(↥B, ↥RW)) (pinch : Fin r → C(↥RW, ↥B)),
    (∀ x v, (g0 x).1 v = match v with
      | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0) →
    (∀ i y, (pinch i y).1 = fun
      | none => 1 - ∑ k, y.1 (some (i, k)) | some k => y.1 (some (i, k))) →
    (∀ i, Hn.map (TopCat.ofHom ((pinch i).comp g)) =
      (if i = j then (1 : ℤ) else 0) • 𝟙 (Hn.obj (TopCat.of ↥B))) →
    Nonempty (ContinuousMap.Homotopy g g0)

private def Claim2 : Prop :=
  ∀ n r : ℕ, 2 ≤ n → ∀ j : Fin r,
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let RW := {y : V → ℝ | y ∈ stdSimplex ℝ _ ∧ ∃ s ∈ W, ∀ v, 0 < y v → v ∈ s}
  let S0 : Finset (Finset (Fin (n + 2))) := univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
  let f0 : Fin (n + 2) → V := Fin.cases (motive := fun _ => V) none fun k => some (j, k)
  ∀ m (S : Finset (Finset (Fin m))) (f : Fin m → V),
  let R := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
  (∀ σ ∈ S, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) ∧ σ.image f ∈ W) →
  (∃ (ψ : Fin m → O → ℝ) (hΨ : C(↥R, ↥B)) (g g0 : C(↥B, ↥RW)),
    (∀ σ ∈ S, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a) ∧
    Bijective hΨ ∧
    (∀ x v, (g (hΨ x)).1 v = ∑ u with f u = v, x.1 u) ∧
    (∀ x v, (g0 x).1 v = match v with
      | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0) ∧
    Nonempty (ContinuousMap.Homotopy g g0)) →
  ∀ Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop,
    (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T F1 F2,
      (∀ σ ∈ T, σ.image F1 ∈ W) → (∀ u, F2 (ι u) = F1 u) →
      (Q N1 T F1 ↔ Q N2 (T.image (image ι)) F2)) →
    (∀ {N} T F (σ τ : Finset (Fin N)),
      (∀ a ∈ T, a.Nonempty ∧ (∀ b ⊆ a, b.Nonempty → b ∈ T) ∧ a.image F ∈ W) →
      σ ∈ T → τ ∈ T → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
      (Q N T F ↔ Q N ((T.erase σ).erase τ) F)) →
    Q (n + 2) S0 f0 → Q m S f

private theorem assemble : Claim1 → Claim2 → Aux361723.MatrixSteps.Claim3 := by
  intro h1 h2
  unfold Aux361723.MatrixSteps.Claim3
  intro n r hn2
  dsimp only
  intro m S f hSf hdeg P hiso hcol hPstd
  let O := Option (Fin (n + 1))
  let V := Option (Fin r × Fin (n + 1))
  let W := wedgeW n r
  let W_raw : Finset (Finset V) := univ.filter fun s : Finset V =>
    s.Nonempty ∧ #s ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  have hW_eq : W = W_raw := by
    ext s; simp only [W, W_raw, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and]
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ O ∧ ∃ a, x a = 0}
  let RW := {y : V → ℝ | y ∈ stdSimplex ℝ V ∧ ∃ s ∈ W_raw, ∀ v, 0 < y v → v ∈ s}
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  let S0 : Fin r → Finset (Finset (Fin (n + 2))) :=
    fun _ => univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
  let f0 : Fin r → Fin (n + 2) → V :=
    fun j => Fin.cases (motive := fun _ => V) none fun k => some (j, k)
  obtain ⟨ψ, hΨ, hpf, hψ0, hΨeq, hΨbij, hpfeq, hdeg_eq⟩ := hdeg
  have hSf' : ∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W := by
    intro j σ hσ
    have h := hSf j σ hσ
    refine ⟨h.1, h.2.1, ?_⟩
    simpa only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using h.2.2

  let pinch_val : Fin r → ↥RW → ↥B := fun i y =>
    ⟨fun | none => 1 - ∑ k : Fin (n + 1), y.1 (some (i, k)) | some k => y.1 (some (i, k)), by
      have hy_sum : ∑ v : V, y.1 v = 1 := y.2.1.2
      have hsub_le : ∑ k : Fin (n + 1), y.1 (some (i, k)) ≤ 1 := by
        rw [← hy_sum, ← Finset.sum_image (f := y.1) (g := fun k : Fin (n + 1) => (some (i, k) : V))
          (fun a _ b _ h => (Prod.mk.inj (Option.some.inj h)).2)]
        exact Finset.sum_le_univ_sum_of_nonneg y.2.1.1
      refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
      · cases a with
        | none => linarith
        | some k => exact y.2.1.1 _
      · dsimp only [O]; rw [Fintype.sum_option]; ring
      · obtain ⟨s, hsW, hsupp⟩ := y.2.2
        simp only [W_raw, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
        by_cases hall : ∀ k : Fin (n + 1), some (i, k) ∈ s
        · refine ⟨none, ?_⟩
          have hcard_ge : n + 1 ≤ s.card := by
            have hsub : (univ.image fun k : Fin (n + 1) => (some (i, k) : V)) ⊆ s := by
              intro v hv
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
              exact hall k
            have hci : (univ.image fun k : Fin (n + 1) => (some (i, k) : V)).card = n + 1 := by
              rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
              simp
            exact hci ▸ Finset.card_le_card hsub
          have hseq : s = univ.image fun k : Fin (n + 1) => (some (i, k) : V) := by
            refine (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv; exact hall k
            · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
              simp; exact hsW.2.1
          have hsum_one : ∑ k : Fin (n + 1), y.1 (some (i, k)) = 1 := by
            rw [← hy_sum, ← Finset.sum_image (f := y.1) (g := fun k : Fin (n + 1) => (some (i, k) : V))
              (fun a _ b _ h => (Prod.mk.inj (Option.some.inj h)).2), ← hseq]
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            by_contra hne
            exact hv (hsupp v (lt_of_le_of_ne (y.2.1.1 v) (Ne.symm hne)))
          linarith
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          refine ⟨some k, ?_⟩
          by_contra hne
          exact hk (hsupp _ (lt_of_le_of_ne (y.2.1.1 _) (Ne.symm hne)))⟩
  let pinch : Fin r → C(↥RW, ↥B) := fun i =>
    ⟨pinch_val i,
      Continuous.subtype_mk
        (f := fun (y : ↥RW) => fun | none => 1 - ∑ k : Fin (n + 1), y.1 (some (i, k)) | some k => y.1 (some (i, k)))
        (continuous_pi fun a => by
          cases a with
          | none =>
            change Continuous fun y : ↥RW => 1 - ∑ k : Fin (n + 1), y.1 (some (i, k))
            exact continuous_const.sub (continuous_finset_sum Finset.univ fun k _ =>
              (continuous_apply (some (i, k))).comp continuous_subtype_val)
          | some k =>
            change Continuous fun y : ↥RW => y.1 (some (i, k))
            exact (continuous_apply (some (i, k))).comp continuous_subtype_val)
        (fun y => (pinch_val i y).2)⟩

  have hchain_j : ∀ j : Fin r,
      ∀ Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop,
        (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T F1 F2,
          (∀ σ ∈ T, σ.image F1 ∈ W) → (∀ u, F2 (ι u) = F1 u) →
          (Q N1 T F1 ↔ Q N2 (T.image (image ι)) F2)) →
        (∀ {N} T F (σ τ : Finset (Fin N)),
          (∀ a ∈ T, a.Nonempty ∧ (∀ b ⊆ a, b.Nonempty → b ∈ T) ∧ a.image F ∈ W) →
          σ ∈ T → τ ∈ T → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
          (Q N T F ↔ Q N ((T.erase σ).erase τ) F)) →
        Q (n + 2) (S0 j) (f0 j) → Q m (S j) (f j) := by
    intro j
    let Rj := {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
    haveI : CompactSpace ↥Rj := compactSpace_realization (S j)
    let eΨ : ↥Rj ≃ₜ ↥B :=
      ((hΨ j).continuous).homeoOfEquivCompactToT2 (f := Equiv.ofBijective (hΨ j) (hΨbij j))
    have heΨ_apply : ∀ x : ↥Rj, eΨ x = hΨ j x := fun _ => rfl
    let realF_val : ↥Rj → ↥RW := fun x => ⟨fun v => ∑ u with f j u = v, x.1 u, by
        refine ⟨⟨fun v => Finset.sum_nonneg fun u _ => x.2.1.1 u, ?_⟩, ?_⟩
        · have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := f j) (f := x.1) (fun _ _ => Finset.mem_univ _)
          rw [hpart]; exact x.2.1.2
        · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
          refine ⟨σ.image (f j), hW_eq ▸ (hSf' j σ hσ).2.2, fun v hv => ?_⟩
          have hex : ∃ u ∈ univ.filter (fun u => f j u = v), 0 < x.1 u := by
            by_contra hall; push Not at hall
            have hle : ∑ u with f j u = v, x.1 u ≤ 0 :=
              Finset.sum_nonpos fun u hu => hall u hu
            linarith
          obtain ⟨u, hu, hpos⟩ := hex
          exact Finset.mem_image.mpr ⟨u, hsupp u hpos, (Finset.mem_filter.mp hu).2⟩⟩
    let realF : C(↥Rj, ↥RW) :=
      ⟨realF_val,
        Continuous.subtype_mk
          (f := fun (x : ↥Rj) (v : V) => ∑ u with f j u = v, x.1 u)
          (continuous_pi fun v =>
            continuous_finset_sum (Finset.univ.filter fun u => f j u = v)
              fun u _ => (continuous_apply u).comp continuous_subtype_val)
          (fun x => (realF_val x).2)⟩
    let eΨ_inv : C(↥B, ↥Rj) := ⟨eΨ.symm, eΨ.symm.continuous⟩
    let g : C(↥B, ↥RW) := realF.comp eΨ_inv
    let g0_val : ↥B → ↥RW :=
      fun x => ⟨fun | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0, by
        refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
        · cases v with
          | none => exact x.2.1.1 none
          | some ik => rcases ik with ⟨i, k⟩; dsimp only; split_ifs; exact x.2.1.1 _; exact le_rfl
        · dsimp only [V]
          rw [Fintype.sum_option, Fintype.sum_prod_type]
          have hinner : ∀ i : Fin r, (∑ k : Fin (n + 1), if i = j then x.1 (some k) else 0) =
              if i = j then ∑ k : Fin (n + 1), x.1 (some k) else 0 := by
            intro i; by_cases hi : i = j
            · simp [hi]
            · simp [hi]
          simp_rw [hinner]
          rw [Finset.sum_ite_eq' Finset.univ j (fun _ => ∑ k : Fin (n + 1), x.1 (some k))]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hxsum := x.2.1.2
          dsimp only [O] at hxsum
          rw [Fintype.sum_option] at hxsum
          exact hxsum
        · obtain ⟨a, ha⟩ := x.2.2
          let embO : O → V := fun | none => none | some k => some (j, k)
          have hembO : Function.Injective embO := by
            rintro (_ | k1) (_ | k2) h
            · rfl
            · exact absurd h (by simp [embO])
            · exact absurd h (by simp [embO])
            · exact congrArg some (Prod.mk.inj (Option.some.inj h)).2
          let s : Finset V := (Finset.univ.erase a).image embO
          refine ⟨s, ?_, fun v hv => ?_⟩
          · simp only [W_raw, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_⟩
            · have hcard_pos : 0 < (Finset.univ.erase a).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_option, Fintype.card_fin]
                omega
              exact (Finset.card_pos.mp hcard_pos).image embO
            · rw [Finset.card_image_of_injective _ hembO, Finset.card_erase_of_mem (Finset.mem_univ a),
                Finset.card_univ, Fintype.card_option, Fintype.card_fin]
              omega
            · intro p q hp hq
              obtain ⟨a1, _, ha1⟩ := Finset.mem_image.mp hp
              obtain ⟨a2, _, ha2⟩ := Finset.mem_image.mp hq
              cases a1 <;> cases a2 <;> simp [embO] at ha1 ha2
              rw [← ha1, ← ha2]
          · cases v with
            | none =>
              dsimp only at hv
              have hne : none ≠ a := fun h => by rw [← h] at ha; linarith
              exact Finset.mem_image.mpr ⟨none, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
            | some ik =>
              rcases ik with ⟨i, k⟩
              dsimp only at hv
              by_cases hij : i = j
              · rw [if_pos hij] at hv
                have hne : some k ≠ a := fun h => by rw [← h] at ha; linarith
                rw [hij]
                exact Finset.mem_image.mpr ⟨some k, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
              · rw [if_neg hij] at hv; exact absurd hv (lt_irrefl 0)⟩
    let g0 : C(↥B, ↥RW) :=
      ⟨g0_val,
        Continuous.subtype_mk
          (f := fun (x : ↥B) => fun | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0)
          (continuous_pi fun v => by
            cases v with
            | none =>
              change Continuous fun x : ↥B => x.1 none
              exact (continuous_apply none).comp continuous_subtype_val
            | some ik =>
              rcases ik with ⟨i, k⟩
              change Continuous fun x : ↥B => if i = j then x.1 (some k) else 0
              by_cases hij : i = j
              · simp only [if_pos hij]; exact (continuous_apply (some k)).comp continuous_subtype_val
              · simp only [if_neg hij]; exact continuous_const)
          (fun x => (g0_val x).2)⟩
    have hpinch_g : ∀ i : Fin r, (pinch i).comp g = (hpf i j).comp eΨ_inv := by
      intro i
      ext y a
      change (pinch i (realF (eΨ.symm y))).1 a = (hpf i j (eΨ.symm y)).1 a
      rw [hpfeq i j (eΨ.symm y)]
      cases a <;> rfl
    have hhom : Nonempty (ContinuousMap.Homotopy g g0) := by
      refine h1 n r hn2 j g g0 pinch (fun _ _ => rfl) (fun _ _ => rfl) (fun i => ?_)
      rw [hpinch_g i]
      have hcomp : TopCat.ofHom ((hpf i j).comp eΨ_inv) =
          TopCat.ofHom eΨ_inv ≫ TopCat.ofHom (hpf i j) := rfl
      rw [hcomp, Functor.map_comp, hdeg_eq i j, Preadditive.comp_zsmul, ← Functor.map_comp]
      have hid : TopCat.ofHom eΨ_inv ≫ TopCat.ofHom (hΨ j) = 𝟙 (TopCat.of ↥B) := by
        ext x a
        exact congrFun (congrArg Subtype.val (eΨ.apply_symm_apply x)) a
      rw [hid, CategoryTheory.Functor.map_id]
    have hres := h2 n r hn2 j m (S j) (f j) (hSf j)
      ⟨ψ j, hΨ j, g, g0, hψ0 j, hΨeq j, hΨbij j,
        fun x v => by
          change (realF (eΨ.symm (eΨ x))).1 v = _
          rw [eΨ.symm_apply_apply x]; rfl,
        fun _ _ => rfl, hhom⟩
    intro Q hQ1 hQ2 hQ0
    exact hres Q
      (fun ι T F1 F2 hF1 hF12 => hQ1 ι T F1 F2 (fun σ hσ => by rw [hW_eq]; exact hF1 σ hσ) hF12)
      (fun T F σ τ hTF hσ hτ hτσ hcard hfree =>
        hQ2 T F σ τ (fun a ha => ⟨(hTF a ha).1, (hTF a ha).2.1, by rw [hW_eq]; exact (hTF a ha).2.2⟩)
          hσ hτ hτσ hcard hfree) hQ0

  let m2 := m + (n + 2)
  let ιL : Fin m ↪o Fin m2 :=
    ⟨⟨Fin.castAdd (n + 2), Fin.castAdd_injective m (n + 2)⟩, by intro a b; exact Iff.rfl⟩
  let ιR : Fin (n + 2) ↪o Fin m2 :=
    ⟨⟨Fin.natAdd m, Fin.natAdd_injective (n + 2) m⟩,
      by intro a b; change m + a.1 ≤ m + b.1 ↔ a.1 ≤ b.1; omega⟩
  let St (t : ℕ) : Fin r → Finset (Finset (Fin m2)) := fun j =>
    if j.1 < t then (S j).image (image ιL) else (S0 j).image (image ιR)
  let ft (t : ℕ) : Fin r → Fin m2 → V := fun j u =>
    if j.1 < t then
      if h : u.1 < m then f j ⟨u.1, h⟩ else none
    else
      if h : m ≤ u.1 then f0 j ⟨u.1 - m, by omega⟩ else none
  have hιL_val : ∀ u : Fin m, (ιL u).1 = u.1 := fun _ => rfl
  have hιR_val : ∀ u : Fin (n + 2), (ιR u).1 = m + u.1 := fun _ => rfl
  have hft_L : ∀ t (j : Fin r), j.1 < t → ∀ u : Fin m, ft t j (ιL u) = f j u := by
    intro t j hj u
    dsimp only [ft]
    rw [if_pos hj, dif_pos (by rw [hιL_val]; exact u.2)]
    exact congrArg (f j) (Fin.ext (hιL_val u))
  have hft_R : ∀ t (j : Fin r), ¬ j.1 < t → ∀ u : Fin (n + 2), ft t j (ιR u) = f0 j u := by
    intro t j hj u
    dsimp only [ft]
    rw [if_neg hj, dif_pos (by rw [hιR_val]; exact Nat.le_add_right m u.1)]
    congr 1; apply Fin.ext; dsimp; rw [hιR_val]; omega
  have hS0f : ∀ j : Fin r, ∀ σ ∈ S0 j, σ.image (f0 j) ∈ W := by
    intro j σ hσ
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hσ.1.image _, (Finset.card_image_le).trans hσ.2, fun a b ha hb => ?_⟩
    obtain ⟨u1, _, hu1⟩ := Finset.mem_image.mp ha
    obtain ⟨u2, _, hu2⟩ := Finset.mem_image.mp hb
    cases u1 using Fin.cases with
    | zero => simp [f0] at hu1
    | succ k1 =>
      cases u2 using Fin.cases with
      | zero => simp [f0] at hu2
      | succ k2 =>
        simp only [f0, Fin.cases_succ, Option.some.injEq] at hu1 hu2
        rw [← hu1, ← hu2]
  have hP0 : P (KModel n r m2 (St 0) (ft 0)) := by
    have hSt0 : St 0 = fun j => (S0 j).image (image ιR) := by
      funext j; simp [St]
    rw [hSt0]
    exact (KModel_embed_all_iff n r (n + 2) m2 ιR S0 f0 (ft 0) hS0f
      (fun j u => hft_R 0 j (Nat.not_lt_zero _) u) P hiso).mp
      (by convert hPstd using 1; ext s; simp only [KModel, wedgeW, S0, f0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image])
  have hwalk : ∀ t : ℕ, t ≤ r → P (KModel n r m2 (St t) (ft t)) := by
    intro t
    induction t with
    | zero => intro _; exact hP0
    | succ t ih =>
      intro ht
      have hPt : P (KModel n r m2 (St t) (ft t)) := ih (by omega)
      let k0 : Fin r := ⟨t, ht⟩
      let Lk := KWithout n r m2 (St t) (ft t) k0
      have hLk_simp : IsSimpComplex Lk := isSimpComplex_KWithout n r m2 (St t) (ft t) k0
      have hLk_eq : KWithout n r m2 (St (t + 1)) (ft (t + 1)) k0 = Lk := by
        ext s
        simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiff : ∀ j : {j : Fin r // j ≠ k0},
            St (t + 1) j.1 = St t j.1 ∧ ft (t + 1) j.1 = ft t j.1 := by
          intro j
          have hne : j.1.1 ≠ t := fun h => j.2 (Fin.ext h)
          have hlt_iff : j.1.1 < t + 1 ↔ j.1.1 < t := by omega
          constructor
          · dsimp only [St]; simp [hlt_iff]
          · funext u; dsimp only [ft]; simp [hlt_iff]
        constructor
        · rintro ⟨hsne, hW | ⟨j, σ, hσ, hrest⟩⟩
          · exact ⟨hsne, Or.inl hW⟩
          · rw [(hiff j).1] at hσ; rw [(hiff j).2] at hrest
            exact ⟨hsne, Or.inr ⟨j, σ, hσ, hrest⟩⟩
        · rintro ⟨hsne, hW | ⟨j, σ, hσ, hrest⟩⟩
          · exact ⟨hsne, Or.inl hW⟩
          · rw [← (hiff j).1] at hσ; rw [← (hiff j).2] at hrest
            exact ⟨hsne, Or.inr ⟨j, σ, hσ, hrest⟩⟩
      have hMC_t : P (MC Lk (S0 k0) (inl ∘ f0 k0)) := by
        have h1' := (KModel_iff_MC_KWithout n r m2 (St t) (ft t) k0 P hiso).mp hPt
        have hSt_k : St t k0 = (S0 k0).image (image ιR) := by simp [St, k0]
        rw [hSt_k] at h1'
        exact (mc_embed_iff hLk_simp ιR (S0 k0) (inl ∘ f0 k0) (inl ∘ ft t k0)
          (fun ρ hρ => by
            rw [← Finset.image_image]
            simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(isSimpComplex_wedgeW n r _ (hS0f k0 ρ hρ)).1.image inl,
              Or.inl (Finset.mem_image_of_mem _ (hS0f k0 ρ hρ))⟩)
          (fun u => congrArg inl (hft_R t k0 (by simp [k0]) u)) P hiso).mpr h1'
      have hMC_t1 : P (MC Lk (S k0) (inl ∘ f k0)) := by
        refine hchain_j k0 (fun N T F => P (MC Lk T (inl ∘ F)))
          (fun {N1 N2} ι T F1 F2 hFW hF12 =>
            mc_embed_iff hLk_simp ι T (inl ∘ F1) (inl ∘ F2)
              (fun ρ hρ => by
                rw [← Finset.image_image]
                simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨(isSimpComplex_wedgeW n r _ (hFW ρ hρ)).1.image inl,
                  Or.inl (Finset.mem_image_of_mem _ (hFW ρ hρ))⟩)
              (fun u => congrArg inl (hF12 u)) P hiso)
          (fun {N} T F σ τ hTF hσ hτ hτσ hcard hfree =>
            mc_collapse_step hLk_simp
              (fun s hs => ⟨(hTF s hs).1, (hTF s hs).2.1⟩)
              (fun ρ hρ => by
                rw [← Finset.image_image]
                simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨(isSimpComplex_wedgeW n r _ (hTF ρ hρ).2.2).1.image inl,
                  Or.inl (Finset.mem_image_of_mem _ (hTF ρ hρ).2.2)⟩)
              hσ hτ hτσ hcard hfree
              (P (Z := (BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m2)) ⊕ Option (Fin N)))
              (fun a b hC ha hb hba hcard' hfree' => by
                convert hcol a b hC ha hb hba hcard' hfree'))
          hMC_t
      have hMC_t1_emb : P (MC Lk (St (t + 1) k0) (inl ∘ ft (t + 1) k0)) := by
        have hSt_k : St (t + 1) k0 = (S k0).image (image ιL) := by simp [St, k0]
        rw [hSt_k]
        exact (mc_embed_iff hLk_simp ιL (S k0) (inl ∘ f k0) (inl ∘ ft (t + 1) k0)
          (fun ρ hρ => by
            rw [← Finset.image_image]
            simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(isSimpComplex_wedgeW n r _ (hSf' k0 ρ hρ).2.2).1.image inl,
              Or.inl (Finset.mem_image_of_mem _ (hSf' k0 ρ hρ).2.2)⟩)
          (fun u => congrArg inl (hft_L (t + 1) k0 (by simp [k0]) u)) P hiso).mp hMC_t1
      rw [← hLk_eq] at hMC_t1_emb
      exact (KModel_iff_MC_KWithout n r m2 (St (t + 1)) (ft (t + 1)) k0 P hiso).mpr hMC_t1_emb
  have hPr : P (KModel n r m2 (St r) (ft r)) := hwalk r le_rfl
  have hStr : St r = fun j => (S j).image (image ιL) := by
    funext j; simp [St, j.2]
  rw [hStr] at hPr
  convert (KModel_embed_all_iff n r m m2 ιL S f (ft r)
    (fun j σ hσ => (hSf' j σ hσ).2.2) (fun j u => hft_L r j j.2 u) P hiso).mpr hPr using 1
  ext s
  simp only [KModel, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]

end Aux361723.Model
end

section
namespace OMA.P_mo_361723_R1_H4_R1_H3_R1_H1

section Piece2Scope
open scoped Topology BigOperators
open Finset Function

namespace ScratchPi

abbrev Δ (m : ℕ) := ↥(stdSimplex ℝ (Fin (m + 1)))

abbrev BObj (n : ℕ) := Option (Fin (n + 1))
abbrev VObj (n r : ℕ) := Option (Fin r × Fin (n + 1))

noncomputable def WSet (n r : ℕ) : Finset (Finset (VObj n r)) := by
  classical
  exact Finset.univ.filter fun s : Finset (VObj n r) =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

def BSet (n : ℕ) : Set (BObj n → ℝ) :=
  {x | x ∈ stdSimplex ℝ (BObj n) ∧ ∃ a, x a = 0}

def RWSet (n r : ℕ) : Set (VObj n r → ℝ) :=
  {y | y ∈ stdSimplex ℝ (VObj n r) ∧ ∃ s ∈ WSet n r, ∀ v, 0 < y v → v ∈ s}

def b0 (n : ℕ) : ↥(BSet n) :=
  ⟨fun | none => 1 | some _ => 0, by
    refine ⟨⟨fun a => by cases a <;> norm_num, ?_⟩, some ⟨0, Nat.succ_pos n⟩, rfl⟩
    rw [Fintype.sum_option]; simp⟩

def x0 (n r : ℕ) : ↥(RWSet n r) :=
  ⟨fun | none => 1 | some _ => 0, by
    classical
    refine ⟨⟨fun v => by cases v <;> norm_num, ?_⟩, {none}, ?_, ?_⟩
    · rw [Fintype.sum_option]; simp
    · simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.singleton_nonempty _, by simp, fun a b ha => by simp at ha⟩
    · intro v hv
      cases v with
      | none => exact Finset.mem_singleton_self none
      | some _ => norm_num at hv⟩

lemma rw_mem_openFace_imp {n r : ℕ} {y : ↥(RWSet n r)} {i : Fin r}
    (hy : ∀ m : Fin (n + 1), 0 < y.1 (some (i, m))) :
    y.1 none = 0 ∧ (∀ i' : Fin r, i' ≠ i → ∀ m : Fin (n + 1), y.1 (some (i', m)) = 0) ∧
    ∑ m : Fin (n + 1), y.1 (some (i, m)) = 1 := by
  classical
  obtain ⟨s, hsW, hsupp⟩ := y.2.2
  simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
  let S_i : Finset (VObj n r) := Finset.univ.image (fun m : Fin (n + 1) => some (i, m))
  have hSi_sub : S_i ⊆ s := by
    intro v hv
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
    exact hsupp _ (hy m)
  have hSi_card : S_i.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
    simp
  have hs_eq : s = S_i :=
    (Finset.eq_of_subset_of_card_le hSi_sub (by rw [hSi_card]; exact hsW.2.1)).symm
  have hzero : ∀ v : VObj n r, v ∉ S_i → y.1 v = 0 := by
    intro v hv
    by_contra hne
    have hpos : 0 < y.1 v := lt_of_le_of_ne (y.2.1.1 v) (Ne.symm hne)
    exact hv (hs_eq ▸ hsupp v hpos)
  have hnone : y.1 none = 0 := hzero none (by simp [S_i])
  have hother : ∀ i' : Fin r, i' ≠ i → ∀ m : Fin (n + 1), y.1 (some (i', m)) = 0 := by
    intro i' hi' m
    apply hzero (some (i', m))
    simp only [S_i, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro m' h
    exact hi' (Prod.mk.inj (Option.some.inj h)).1.symm
  have hsum : ∑ m : Fin (n + 1), y.1 (some (i, m)) = 1 := by
    have htot := y.2.1.2
    rw [Fintype.sum_option, hnone, zero_add, Fintype.sum_prod_type] at htot
    rw [← htot]
    symm
    refine Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun m _ => hother i' hi' m)
      (fun hi => absurd (Finset.mem_univ i) hi)
  exact ⟨hnone, hother, hsum⟩

lemma rw_mem_of_openFace {n r : ℕ} (i : Fin r) (z : Fin (n + 1) → ℝ)
    (hz_nonneg : ∀ m, 0 ≤ z m) (hz_sum : ∑ m, z m = 1) :
    (fun v : VObj n r => match v with
      | none => (0 : ℝ)
      | some (i', m) => if i' = i then z m else 0) ∈ RWSet n r := by
  classical
  refine ⟨⟨fun v => ?_, ?_⟩,
    Finset.univ.image (fun m : Fin (n + 1) => (some (i, m) : VObj n r)), ?_, ?_⟩
  · rcases v with _ | ⟨i', m⟩
    · exact le_rfl
    · dsimp; split_ifs; exact hz_nonneg m; exact le_rfl
  · rw [Fintype.sum_option, zero_add, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simpa using hz_sum
    · intro i' _ hi'; simp [hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(Finset.univ_nonempty (α := Fin (n + 1))).image _, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
      simp
    · intro a b ha hb
      obtain ⟨m1, _, h1⟩ := Finset.mem_image.mp ha
      obtain ⟨m2, _, h2⟩ := Finset.mem_image.mp hb
      have h1' := Option.some.inj h1
      have h2' := Option.some.inj h2
      rw [← h1', ← h2']
  · intro v hv
    rcases v with _ | ⟨i', m⟩
    · simp at hv
    · dsimp at hv
      split_ifs at hv with h
      · subst h; exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
      · linarith

lemma continuous_of_closed_cover {Y Z I : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Fintype I] {A : I → Set Y} (hclosed : ∀ i, IsClosed (A i))
    (hcover : (⋃ i, A i) = Set.univ) {f : Y → Z}
    (hf : ∀ i, ContinuousOn f (A i)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have heq : f ⁻¹' s = ⋃ i, A i ∩ f ⁻¹' s := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hy
      have : y ∈ ⋃ i, A i := hcover ▸ Set.mem_univ y
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
      exact ⟨i, hi, hy⟩
    · rintro ⟨_, _, hy⟩; exact hy
  rw [heq]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hsub : IsClosed ((A i).domRestrict f ⁻¹' s) :=
    hs.preimage (continuousOn_iff_continuous_domRestrict.mp (hf i))
  rw [Topology.IsInducing.subtypeVal.isClosed_iff] at hsub
  obtain ⟨t, ht, hteq⟩ := hsub
  have hAi : A i ∩ f ⁻¹' s = A i ∩ t := by
    ext y
    constructor
    · rintro ⟨hyA, hys⟩
      have : (⟨y, hyA⟩ : A i) ∈ (A i).domRestrict f ⁻¹' s := hys
      rw [← hteq] at this
      exact ⟨hyA, this⟩
    · rintro ⟨hyA, hyt⟩
      have : (⟨y, hyA⟩ : A i) ∈ Subtype.val ⁻¹' t := hyt
      rw [hteq] at this
      exact ⟨hyA, this⟩
  rw [hAi]
  exact (hclosed i).inter ht

lemma rw_pathConnected (n r : ℕ) (hn : 1 ≤ n) : PathConnectedSpace ↥(RWSet n r) := by
  classical

  have hjoin : ∀ y : ↥(RWSet n r), Joined y (x0 n r) := by
    intro y

    obtain ⟨s, hsW, hsupp⟩ := y.2.2
    have hne : ∃ v0 : VObj n r, 0 < y.1 v0 := by
      by_contra hall; push Not at hall
      have hle : ∑ v, y.1 v ≤ 0 := Finset.sum_nonpos fun v _ => hall v
      linarith [y.2.1.2]
    obtain ⟨v0, hv0⟩ := hne
    have hv0s : v0 ∈ s := hsupp v0 hv0
    let ev0 : ↥(RWSet n r) :=
      ⟨fun v => if v = v0 then 1 else 0, by
        refine ⟨⟨fun v => by dsimp only; split_ifs <;> norm_num, by simp⟩, s, hsW, fun v hv => ?_⟩
        dsimp only at hv
        split_ifs at hv with h
        · exact h ▸ hv0s
        · linarith⟩
    have hp1 : Joined y ev0 := by
      refine ⟨⟨⟨fun t => ⟨fun v => (1 - (t : ℝ)) * y.1 v + (t : ℝ) * ev0.1 v, ?_⟩, ?_⟩, ?_, ?_⟩⟩
      · refine ⟨⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (y.2.1.1 v))
            (mul_nonneg t.2.1 (ev0.2.1.1 v)), ?_⟩, s, hsW, fun v hv => ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, y.2.1.2, ev0.2.1.2]; ring
        · by_contra hvs
          have hy0 : y.1 v = 0 := by
            by_contra hne'; exact hvs (hsupp v (lt_of_le_of_ne (y.2.1.1 v) (Ne.symm hne')))
          have he0 : ev0.1 v = 0 := by
            dsimp [ev0]; rw [if_neg (fun h : v = v0 => hvs (h ▸ hv0s))]
          dsimp only at hv; rw [hy0, he0] at hv; linarith
      · refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      · ext v; simp
      · ext v; simp
    have hp2 : Joined ev0 (x0 n r) := by
      let s2 : Finset (VObj n r) := {v0, none}
      have hs2W : s2 ∈ WSet n r := by
        simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨none, by simp [s2]⟩, ?_, ?_⟩
        · have : s2.card ≤ 2 := Finset.card_le_two
          omega
        · intro a b ha hb
          simp only [s2, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact congrArg Prod.fst (Option.some.inj (ha.trans hb.symm))
          · simp at hb
          · simp at ha
          · simp at ha
      refine ⟨⟨⟨fun t => ⟨fun v => (1 - (t : ℝ)) * ev0.1 v + (t : ℝ) * (x0 n r).1 v, ?_⟩, ?_⟩, ?_, ?_⟩⟩
      · refine ⟨⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (ev0.2.1.1 v))
            (mul_nonneg t.2.1 ((x0 n r).2.1.1 v)), ?_⟩, s2, hs2W, fun v hv => ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ev0.2.1.2, (x0 n r).2.1.2]; ring
        · by_contra hvs
          have h1 : v ≠ v0 := fun h => hvs (by simp [s2, h])
          have h2 : v ≠ none := fun h => hvs (by simp [s2, h])
          have he0 : ev0.1 v = 0 := by simp [ev0, h1]
          have hx0' : (x0 n r).1 v = 0 := by cases v with | none => exact absurd rfl h2 | some _ => rfl
          dsimp only at hv; rw [he0, hx0'] at hv; linarith
      · refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      · ext v; simp
      · ext v; simp
    exact hp1.trans hp2
  exact ⟨⟨x0 n r⟩, fun x y => (hjoin x).trans (hjoin y).symm⟩

lemma exists_pointed_homotopy {n r : ℕ} (hn : 1 ≤ n) (g : C(↥(BSet n), ↥(RWSet n r))) :
    ∃ g1 : C(↥(BSet n), ↥(RWSet n r)),
      g1 (b0 n) = x0 n r ∧ Nonempty (ContinuousMap.Homotopy g g1) := by
  have : PathConnectedSpace ↥(RWSet n r) := rw_pathConnected n r hn
  obtain ⟨γ⟩ := PathConnectedSpace.joined (g (b0 n)) (x0 n r)
  let ρ : ↥(BSet n) → ℝ := fun x => 1 - x.1 none
  have hρ_cont : Continuous ρ :=
    continuous_const.sub ((continuous_apply none).comp continuous_subtype_val)
  have hρ_nonneg : ∀ x : ↥(BSet n), 0 ≤ ρ x := fun x => by
    have hle : x.1 none ≤ 1 := by
      have := x.2.1.2
      rw [Fintype.sum_option] at this
      have hsum_nonneg : 0 ≤ ∑ k : Fin (n + 1), x.1 (some k) :=
        Finset.sum_nonneg fun k _ => x.2.1.1 (some k)
      linarith
    dsimp [ρ]; linarith
  have hρ_le_one : ∀ x : ↥(BSet n), ρ x ≤ 1 := fun x => by
    dsimp [ρ]; linarith [x.2.1.1 none]
  have hρ_eq_zero : ∀ x : ↥(BSet n), ρ x = 0 → x = b0 n := by
    intro x hx
    have hnone : x.1 none = 1 := by dsimp [ρ] at hx; linarith
    have hsum := x.2.1.2
    rw [Fintype.sum_option, hnone] at hsum
    have hsum0 : ∑ k : Fin (n + 1), x.1 (some k) = 0 := by linarith
    ext a
    cases a with
    | none => exact hnone
    | some k =>
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => x.2.1.1 (some k))).mp hsum0 k (Finset.mem_univ k)

  let qVal (p : unitInterval × ↥(BSet n)) (a : BObj n) : ℝ :=
    if ρ p.2 = 0 then (b0 n).1 a
    else match a with
      | none => (1 - ρ p.2) / (1 - (p.1 : ℝ) / 2)
      | some k => ((ρ p.2 - (p.1 : ℝ) / 2) / (1 - (p.1 : ℝ) / 2)) * (p.2.1 (some k) / ρ p.2)
  have hq_mem : ∀ p : unitInterval × ↥(BSet n), (p.1 : ℝ) ≤ 2 * ρ p.2 → qVal p ∈ BSet n := by
    intro p hle
    by_cases hρ0 : ρ p.2 = 0
    · simp only [qVal, if_pos hρ0]; exact (b0 n).2
    · have hρpos : 0 < ρ p.2 := lt_of_le_of_ne (hρ_nonneg p.2) (Ne.symm hρ0)
      have hden : 0 < 1 - (p.1 : ℝ) / 2 := by linarith [p.1.2.2]
      have hnum : 0 ≤ ρ p.2 - (p.1 : ℝ) / 2 := by linarith
      have hsum_some : ∑ k : Fin (n + 1), p.2.1 (some k) = ρ p.2 := by
        have := p.2.2.1.2; rw [Fintype.sum_option] at this; dsimp [ρ]; linarith
      refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
      · simp only [qVal, if_neg hρ0]
        cases a with
        | none => exact div_nonneg (by linarith [hρ_le_one p.2]) hden.le
        | some k => exact mul_nonneg (div_nonneg hnum hden.le) (div_nonneg (p.2.2.1.1 _) hρpos.le)
      · simp only [qVal, if_neg hρ0]
        rw [Fintype.sum_option]
        have hS : ∑ k : Fin (n + 1), ((ρ p.2 - (p.1 : ℝ) / 2) / (1 - (p.1 : ℝ) / 2)) * (p.2.1 (some k) / ρ p.2) =
            (ρ p.2 - (p.1 : ℝ) / 2) / (1 - (p.1 : ℝ) / 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, hsum_some, div_self hρ0, mul_one]
        rw [hS, ← add_div, div_eq_one_iff_eq hden.ne']
        ring
      · obtain ⟨a0, ha0⟩ := p.2.2.2
        refine ⟨a0, ?_⟩
        simp only [qVal, if_neg hρ0]
        cases a0 with
        | none =>
          have : ρ p.2 = 1 := by dsimp [ρ]; linarith
          simp [this]
        | some k => simp [ha0]

  let A1 : Set (unitInterval × ↥(BSet n)) := {p | 2 * ρ p.2 ≤ (p.1 : ℝ)}
  let A2 : Set (unitInterval × ↥(BSet n)) := {p | (p.1 : ℝ) ≤ 2 * ρ p.2}
  have hA1 : IsClosed A1 := isClosed_le (continuous_const.mul (hρ_cont.comp continuous_snd))
    (continuous_subtype_val.comp continuous_fst)
  have hA2 : IsClosed A2 := isClosed_le (continuous_subtype_val.comp continuous_fst)
    (continuous_const.mul (hρ_cont.comp continuous_snd))
  have hq_cont : ContinuousOn qVal A2 := by
    rw [continuousOn_pi]
    intro a
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    by_cases hρ0 : ρ p.2 = 0
    ·
      have hp' : (p.1 : ℝ) ≤ 2 * ρ p.2 := hp
      have ht0 : (p.1 : ℝ) = 0 := le_antisymm (by linarith) p.1.2.1
      have hopen : IsOpen {q : unitInterval × ↥(BSet n) | ρ q.2 < min (ε / 4) (1 / 4) ∧ (q.1 : ℝ) < min (ε / 4) (1 / 2)} :=
        (isOpen_lt (hρ_cont.comp continuous_snd) continuous_const).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
      have hp_mem : p ∈ {q : unitInterval × ↥(BSet n) | ρ q.2 < min (ε / 4) (1 / 4) ∧ (q.1 : ℝ) < min (ε / 4) (1 / 2)} := by
        refine ⟨by rw [hρ0]; positivity, by rw [ht0]; positivity⟩
      obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hopen p hp_mem
      refine ⟨δ, hδpos, fun q hqA2 hdist => ?_⟩
      have hqA2' : (q.1 : ℝ) ≤ 2 * ρ q.2 := hqA2
      have hqb := hδball hdist
      simp only [Set.mem_ofPred_eq] at hqb
      have hqρ : ρ q.2 < ε / 4 := lt_of_lt_of_le hqb.1 (min_le_left _ _)
      have hqt : (q.1 : ℝ) < ε / 4 := lt_of_lt_of_le hqb.2 (min_le_left _ _)
      simp only [qVal, if_pos hρ0]
      by_cases hqρ0 : ρ q.2 = 0
      · simp [if_pos hqρ0, hε]
      · simp only [if_neg hqρ0, Real.dist_eq]
        have hden_ge : (1 / 2 : ℝ) ≤ 1 - (q.1 : ℝ) / 2 := by linarith [q.1.2.2]
        have hden_pos : 0 < 1 - (q.1 : ℝ) / 2 := by linarith
        cases a with
        | none =>
          change |(1 - ρ q.2) / (1 - (q.1 : ℝ) / 2) - 1| < ε
          have heq : (1 - ρ q.2) / (1 - (q.1 : ℝ) / 2) - 1 = ((q.1 : ℝ) / 2 - ρ q.2) / (1 - (q.1 : ℝ) / 2) := by
            rw [div_sub_one hden_pos.ne']; ring
          rw [heq, abs_div, abs_of_pos hden_pos]
          have hnum : |(q.1 : ℝ) / 2 - ρ q.2| < ε / 2 := by
            rw [abs_lt]
            constructor <;> linarith [q.1.2.1, hρ_nonneg q.2]
          calc |(q.1 : ℝ) / 2 - ρ q.2| / (1 - (q.1 : ℝ) / 2)
              ≤ |(q.1 : ℝ) / 2 - ρ q.2| / (1 / 2) :=
                div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
            _ < (ε / 2) / (1 / 2) := by linarith
            _ = ε := by ring
        | some k =>
          change |((ρ q.2 - (q.1 : ℝ) / 2) / (1 - (q.1 : ℝ) / 2)) * (q.2.1 (some k) / ρ q.2) - 0| < ε
          rw [sub_zero]
          have hρpos : 0 < ρ q.2 := lt_of_le_of_ne (hρ_nonneg q.2) (Ne.symm hqρ0)
          have hk_le : q.2.1 (some k) ≤ ρ q.2 := by
            have htot := q.2.2.1.2
            rw [Fintype.sum_option] at htot
            have hle' : q.2.1 (some k) ≤ ∑ j : Fin (n + 1), q.2.1 (some j) :=
              Finset.single_le_sum (fun j _ => q.2.2.1.1 (some j)) (Finset.mem_univ k)
            dsimp [ρ]; linarith
          have hval_nn : 0 ≤ ((ρ q.2 - (q.1 : ℝ) / 2) / (1 - (q.1 : ℝ) / 2)) * (q.2.1 (some k) / ρ q.2) :=
            mul_nonneg (div_nonneg (by linarith) hden_pos.le) (div_nonneg (q.2.2.1.1 _) hρpos.le)
          rw [abs_of_nonneg hval_nn]
          have hfrac_le : q.2.1 (some k) / ρ q.2 ≤ 1 := (div_le_one hρpos).mpr hk_le
          calc ((ρ q.2 - (q.1 : ℝ) / 2) / (1 - (q.1 : ℝ) / 2)) * (q.2.1 (some k) / ρ q.2)
              ≤ (ρ q.2 - (q.1 : ℝ) / 2) / (1 - (q.1 : ℝ) / 2) * 1 :=
                mul_le_mul_of_nonneg_left hfrac_le (div_nonneg (by linarith) hden_pos.le)
            _ ≤ ρ q.2 / (1 / 2) := by
                rw [mul_one]
                have h1 : ρ q.2 - (q.1 : ℝ) / 2 ≤ ρ q.2 := by linarith [q.1.2.1]
                calc (ρ q.2 - (q.1 : ℝ) / 2) / (1 - (q.1 : ℝ) / 2)
                    ≤ ρ q.2 / (1 - (q.1 : ℝ) / 2) := div_le_div_of_nonneg_right h1 hden_pos.le
                  _ ≤ ρ q.2 / (1 / 2) := div_le_div_of_nonneg_left hρpos.le (by positivity) hden_ge
            _ < (ε / 4) / (1 / 2) := by linarith
            _ < ε := by linarith
    ·
      have hρpos : 0 < ρ p.2 := lt_of_le_of_ne (hρ_nonneg p.2) (Ne.symm hρ0)
      let f_a : unitInterval × ↥(BSet n) → ℝ := fun q =>
        match a with
        | none => (1 - ρ q.2) / (1 - (q.1 : ℝ) / 2)
        | some k => ((ρ q.2 - (q.1 : ℝ) / 2) / (1 - (q.1 : ℝ) / 2)) * (q.2.1 (some k) / ρ q.2)
      have hfa_cont : ContinuousAt f_a p := by
        have hden_ne : 1 - (p.1 : ℝ) / 2 ≠ 0 := by linarith [p.1.2.2]
        cases a with
        | none =>
          exact (continuous_const.sub (hρ_cont.comp continuous_snd)).continuousAt.div
            (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).continuousAt hden_ne
        | some k =>
          exact (((hρ_cont.comp continuous_snd).sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).continuousAt.div
            (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).continuousAt hden_ne).mul
            (((continuous_apply (some k)).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.div
              (hρ_cont.comp continuous_snd).continuousAt hρ0)
      obtain ⟨δ1, hδ1, hball1⟩ := Metric.continuousAt_iff.mp hfa_cont ε hε
      obtain ⟨δ2, hδ2, hball2⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const (hρ_cont.comp continuous_snd)) p hρpos
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun q _ hdist => ?_⟩
      have hqρpos : 0 < ρ q.2 := hball2 (lt_of_lt_of_le hdist (min_le_right _ _))
      have hfa_dist := hball1 (lt_of_lt_of_le hdist (min_le_left _ _))
      simpa [qVal, if_neg hρ0, if_neg hqρpos.ne', f_a] using hfa_dist

  let Hfun (p : unitInterval × ↥(BSet n)) : ↥(RWSet n r) :=
    if h : 2 * ρ p.2 ≤ (p.1 : ℝ) then
      γ ⟨(p.1 : ℝ) - 2 * ρ p.2, by constructor <;> linarith [p.1.2.2, hρ_nonneg p.2]⟩
    else
      g ⟨qVal p, hq_mem p (le_of_not_ge h)⟩
  have hH_A1 : ∀ (p : unitInterval × ↥(BSet n)) (hp : p ∈ A1),
      Hfun p = γ ⟨(p.1 : ℝ) - 2 * ρ p.2, by
        have hp' : 2 * ρ p.2 ≤ (p.1 : ℝ) := hp
        constructor <;> linarith [p.1.2.2, hρ_nonneg p.2]⟩ := by
    intro p hp
    have hp' : 2 * ρ p.2 ≤ (p.1 : ℝ) := hp
    simp only [Hfun, dif_pos hp']
  have hH_A2 : ∀ (p : unitInterval × ↥(BSet n)) (hp : p ∈ A2),
      Hfun p = g ⟨qVal p, hq_mem p hp⟩ := by
    intro p hp
    have hp' : (p.1 : ℝ) ≤ 2 * ρ p.2 := hp
    by_cases h1 : 2 * ρ p.2 ≤ (p.1 : ℝ)
    · have heq : (p.1 : ℝ) = 2 * ρ p.2 := le_antisymm hp' h1
      simp only [Hfun, dif_pos h1]
      have ht0 : (⟨(p.1 : ℝ) - 2 * ρ p.2, by constructor <;> linarith [p.1.2.2, hρ_nonneg p.2]⟩ : unitInterval) = 0 := by
        ext; dsimp; linarith
      rw [ht0, γ.source]
      congr 1
      ext a
      by_cases hρ0 : ρ p.2 = 0
      · simp [qVal, if_pos hρ0]
      · simp only [qVal, if_neg hρ0]
        cases a with
        | none =>
          have hden : 1 - (p.1 : ℝ) / 2 = 1 - ρ p.2 := by linarith
          rw [hden]
          have hne : 1 - ρ p.2 ≠ 0 := by linarith [p.1.2.2]
          exact (div_self hne).symm
        | some k =>
          have : ρ p.2 - (p.1 : ℝ) / 2 = 0 := by linarith
          simp [this, b0]
    · simp only [Hfun, dif_neg h1]
  have hH_cont : Continuous Hfun := by
    refine continuous_of_closed_cover (I := Bool)
      (A := fun b => if b then A1 else A2)
      (fun b => by cases b <;> assumption)
      (by ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; by_cases h : 2 * ρ p.2 ≤ (p.1 : ℝ); exact ⟨true, h⟩; exact ⟨false, le_of_not_ge h⟩)
      (fun b => ?_)
    cases b with
    | true =>
      dsimp
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A1.domRestrict Hfun = fun p => γ ⟨(p.1.1 : ℝ) - 2 * ρ p.1.2, by
          have hp' : 2 * ρ p.1.2 ≤ (p.1.1 : ℝ) := p.2
          constructor <;> linarith [p.1.1.2.2, hρ_nonneg p.1.2]⟩ := by
        funext p; exact hH_A1 p.1 p.2
      rw [heq]
      exact γ.continuous.comp (Continuous.subtype_mk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
          (continuous_const.mul (hρ_cont.comp (continuous_snd.comp continuous_subtype_val)))) _)
    | false =>
      dsimp
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A2.domRestrict Hfun = fun p => g ⟨qVal p.1, hq_mem p.1 p.2⟩ := by
        funext p; exact hH_A2 p.1 p.2
      rw [heq]
      exact g.continuous.comp (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hq_cont) _)
  let g1 : C(↥(BSet n), ↥(RWSet n r)) :=
    ⟨fun x => Hfun (1, x), hH_cont.comp (Continuous.prodMk continuous_const continuous_id)⟩
  refine ⟨g1, ?_, ⟨⟨⟨Hfun, hH_cont⟩, ?_, ?_⟩⟩⟩
  · change Hfun (1, b0 n) = x0 n r
    have hρb0 : ρ (b0 n) = 0 := by simp [ρ, b0]
    have hmem : (1, b0 n) ∈ A1 := by change 2 * ρ (b0 n) ≤ 1; linarith
    rw [hH_A1 (1, b0 n) hmem]
    refine (congrArg γ (Subtype.ext ?_)).trans γ.target
    change (1 : ℝ) - 2 * ρ (b0 n) = 1
    linarith
  · intro x
    change Hfun (0, x) = g x
    have hmem : (0, x) ∈ A2 := by change (0 : ℝ) ≤ 2 * ρ x; linarith [hρ_nonneg x]
    rw [hH_A2 (0, x) hmem]
    congr 1
    ext a
    change qVal (0, x) a = x.1 a
    by_cases hρ0 : ρ x = 0
    · rw [hρ_eq_zero x hρ0]; dsimp only [qVal]; rw [if_pos (by simp [ρ, b0])]
    · simp only [qVal, if_neg hρ0]
      cases a with
      | none => simp [ρ]
      | some k =>
        dsimp only
        have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
        rw [h0, zero_div, sub_zero, sub_zero, div_one, mul_div_cancel₀ _ hρ0]
  · intro x; rfl

end ScratchPi

namespace ScratchPi2

abbrev Δ (m : ℕ) := ↥(stdSimplex ℝ (Fin (m + 1)))
abbrev BObj (n : ℕ) := Option (Fin (n + 1))
abbrev VObj (n r : ℕ) := Option (Fin r × Fin (n + 1))

noncomputable def WSet (n r : ℕ) : Finset (Finset (VObj n r)) := by
  classical
  exact Finset.univ.filter fun s : Finset (VObj n r) =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

def BSet (n : ℕ) : Set (BObj n → ℝ) :=
  {x | x ∈ stdSimplex ℝ (BObj n) ∧ ∃ a, x a = 0}

def RWSet (n r : ℕ) : Set (VObj n r → ℝ) :=
  {y | y ∈ stdSimplex ℝ (VObj n r) ∧ ∃ s ∈ WSet n r, ∀ v, 0 < y v → v ∈ s}

def b0 (n : ℕ) : ↥(BSet n) :=
  ⟨fun | none => 1 | some _ => 0, by
    refine ⟨⟨fun a => by cases a <;> norm_num, ?_⟩, some ⟨0, Nat.succ_pos n⟩, rfl⟩
    rw [Fintype.sum_option]; simp⟩

def x0 (n r : ℕ) : ↥(RWSet n r) :=
  ⟨fun | none => 1 | some _ => 0, by
    classical
    refine ⟨⟨fun v => by cases v <;> norm_num, ?_⟩, {none}, ?_, ?_⟩
    · rw [Fintype.sum_option]; simp
    · simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.singleton_nonempty _, by simp, fun a b ha => by simp at ha⟩
    · intro v hv
      cases v with
      | none => exact Finset.mem_singleton_self none
      | some _ => norm_num at hv⟩

lemma continuous_of_closed_cover {Y Z I : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Fintype I] {A : I → Set Y} (hclosed : ∀ i, IsClosed (A i))
    (hcover : (⋃ i, A i) = Set.univ) {f : Y → Z}
    (hf : ∀ i, ContinuousOn f (A i)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have heq : f ⁻¹' s = ⋃ i, A i ∩ f ⁻¹' s := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ▸ Set.mem_univ y)
      exact ⟨i, hi, hy⟩
    · rintro ⟨_, _, hy⟩; exact hy
  rw [heq]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hsub : IsClosed ((A i).domRestrict f ⁻¹' s) :=
    hs.preimage (continuousOn_iff_continuous_domRestrict.mp (hf i))
  rw [Topology.IsInducing.subtypeVal.isClosed_iff] at hsub
  obtain ⟨t, ht, hteq⟩ := hsub
  have hAi : A i ∩ f ⁻¹' s = A i ∩ t := by
    ext y
    constructor
    · rintro ⟨hyA, hys⟩
      have : (⟨y, hyA⟩ : A i) ∈ (A i).domRestrict f ⁻¹' s := hys
      rw [← hteq] at this; exact ⟨hyA, this⟩
    · rintro ⟨hyA, hyt⟩
      have : (⟨y, hyA⟩ : A i) ∈ Subtype.val ⁻¹' t := hyt
      rw [hteq] at this; exact ⟨hyA, this⟩
  rw [hAi]; exact (hclosed i).inter ht

lemma continuous_finset_inf' {Y I : Type*} [TopologicalSpace Y]
    {s : Finset I} (hs : s.Nonempty) {f : I → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => s.inf' hs (fun i => f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun y => (insert a t).inf' hs (fun i => f i y)) =
          (fun y => min (f a y) (t.inf' ht (fun i => f i y))) := by
        ext y; exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht; simpa using hf a (Finset.mem_singleton_self a)

lemma continuous_finset_sup' {Y I : Type*} [TopologicalSpace Y]
    {s : Finset I} (hs : s.Nonempty) {f : I → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => s.sup' hs (fun i => f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun y => (insert a t).sup' hs (fun i => f i y)) =
          (fun y => max (f a y) (t.sup' ht (fun i => f i y))) := by
        ext y; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht; simpa using hf a (Finset.mem_singleton_self a)

def minC {n : ℕ} (t : Δ n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) => t.1 k)

lemma continuous_minC {n : ℕ} : Continuous (minC (n := n)) :=
  continuous_finset_inf' Finset.univ_nonempty fun k _ =>
    (continuous_apply k).comp continuous_subtype_val

lemma minC_le {n : ℕ} (t : Δ n) (k : Fin (n + 1)) : minC t ≤ t.1 k :=
  Finset.inf'_le (fun k => t.1 k) (Finset.mem_univ k)

lemma minC_nonneg {n : ℕ} (t : Δ n) : 0 ≤ minC t := by
  rw [minC, Finset.le_inf'_iff]; intro k _; exact t.2.1 k

lemma exists_eq_minC {n : ℕ} (t : Δ n) : ∃ k : Fin (n + 1), t.1 k = minC t := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin (n + 1) => t.1 k)
  exact ⟨k, hk.symm⟩

lemma minC_le_inv {n : ℕ} (t : Δ n) : minC t ≤ (n + 1 : ℝ)⁻¹ := by
  have hsum : (n + 1 : ℝ) * minC t ≤ 1 := by
    calc (n + 1 : ℝ) * minC t = ∑ _ : Fin (n + 1), minC t := by simp
      _ ≤ ∑ k : Fin (n + 1), t.1 k := Finset.sum_le_sum fun k _ => minC_le t k
      _ = 1 := t.2.2
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  calc minC t = (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * minC t) := by field_simp [hn1.ne']
    _ ≤ (n + 1 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn1.le)
    _ = (n + 1 : ℝ)⁻¹ := mul_one _

noncomputable def collapseVal {n : ℕ} (t : Δ n) (a : BObj n) : ℝ :=
  let m := minC t
  let half := (2 * (n + 1 : ℝ))⁻¹
  if half ≤ m then
    match a with
    | none => 0
    | some k => 2 * t.1 k - (n + 1 : ℝ)⁻¹
  else
    let s := 2 * (n + 1 : ℝ) * m
    let d := 1 - (n + 1 : ℝ) * m
    match a with
    | none => 1 - s
    | some k => s * (t.1 k - m) / d

lemma collapseVal_mem {n : ℕ} (t : Δ n) : collapseVal t ∈ BSet n := by
  unfold collapseVal
  dsimp only
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  split_ifs with hm
  · refine ⟨⟨fun a => ?_, ?_⟩, none, rfl⟩
    · cases a with
      | none => exact le_rfl
      | some k =>
        have htk := minC_le t k
        have h1 : (n + 1 : ℝ)⁻¹ ≤ 2 * minC t := by
          have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
          have heq : 2 * (2 * (n + 1 : ℝ))⁻¹ = (n + 1 : ℝ)⁻¹ := by field_simp [hn1.ne']
          linarith
        linarith
    · rw [Fintype.sum_option, zero_add]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, t.2.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hn1.ne']; ring
  · push Not at hm
    have hm_nn : 0 ≤ minC t := minC_nonneg t
    have hs_nn : 0 ≤ 2 * (n + 1 : ℝ) * minC t := by positivity
    have hs_le : 2 * (n + 1 : ℝ) * minC t < 1 := by
      have h1 : 2 * (n + 1 : ℝ) * (2 * (n + 1 : ℝ))⁻¹ = 1 := by field_simp [hn1.ne']
      nlinarith
    have hd_pos : 0 < 1 - (n + 1 : ℝ) * minC t := by linarith
    refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
    · cases a with
      | none => linarith
      | some k => exact div_nonneg (mul_nonneg hs_nn (sub_nonneg.mpr (minC_le t k))) hd_pos.le
    · rw [Fintype.sum_option]
      have hS : ∑ k : Fin (n + 1), 2 * (n + 1 : ℝ) * minC t * (t.1 k - minC t) / (1 - (n + 1 : ℝ) * minC t) =
          2 * (n + 1 : ℝ) * minC t := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, t.2.2,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hd_pos.ne']
      rw [hS]; ring
    · obtain ⟨k0, hk0⟩ := exists_eq_minC t
      exact ⟨some k0, by simp [hk0]⟩

noncomputable def collapseMap (n : ℕ) : C(Δ n, ↥(BSet n)) :=
  ⟨fun t => ⟨collapseVal t, collapseVal_mem t⟩, by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    let C1 : Set (Δ n) := {t | (2 * (n + 1 : ℝ))⁻¹ ≤ minC t}
    let C2 : Set (Δ n) := {t | minC t ≤ (2 * (n + 1 : ℝ))⁻¹}
    refine continuous_of_closed_cover (I := Bool)
      (A := fun b => if b then C1 else C2)
      (fun b => by
        cases b
        · exact isClosed_le continuous_minC continuous_const
        · exact isClosed_le continuous_const continuous_minC)
      (by ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          by_cases h : (2 * (n + 1 : ℝ))⁻¹ ≤ minC t; exact ⟨true, h⟩; exact ⟨false, le_of_not_ge h⟩)
      (fun b => ?_)
    cases b with
    | true =>
      dsimp
      have heq : Set.EqOn (fun t => collapseVal t a)
          (fun t => match a with | none => (0 : ℝ) | some k => 2 * t.1 k - (n + 1 : ℝ)⁻¹) C1 := by
        intro t ht
        have ht' : (2 * (n + 1 : ℝ))⁻¹ ≤ minC t := ht
        simp only [collapseVal, if_pos ht']
      refine ContinuousOn.congr ?_ heq
      cases a with
      | none => exact continuousOn_const
      | some k =>
        exact ((continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)).sub continuous_const).continuousOn
    | false =>
      dsimp
      have heq : Set.EqOn (fun t => collapseVal t a)
          (fun t => match a with
            | none => 1 - 2 * (n + 1 : ℝ) * minC t
            | some k => 2 * (n + 1 : ℝ) * minC t * (t.1 k - minC t) / (1 - (n + 1 : ℝ) * minC t)) C2 := by
        intro t ht
        by_cases hge : (2 * (n + 1 : ℝ))⁻¹ ≤ minC t
        · have hmeq : minC t = (2 * (n + 1 : ℝ))⁻¹ := le_antisymm ht hge
          simp only [collapseVal, if_pos hge]
          cases a with
          | none => rw [hmeq]; field_simp [hn1.ne']; ring
          | some k => rw [hmeq]; field_simp [hn1.ne']; ring
        · simp only [collapseVal, if_neg hge]
      refine ContinuousOn.congr ?_ heq
      cases a with
      | none =>
        exact (continuous_const.sub (continuous_const.mul continuous_minC)).continuousOn
      | some k =>
        refine ContinuousOn.div
          (((continuous_const.mul continuous_minC).mul (((continuous_apply k).comp continuous_subtype_val).sub continuous_minC)).continuousOn)
          (continuous_const.sub (continuous_const.mul continuous_minC)).continuousOn ?_
        intro t ht
        have h1 : (n + 1 : ℝ) * minC t ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left ht hn1.le
          have heq' : (n + 1 : ℝ) * (2 * (n + 1 : ℝ))⁻¹ = 1 / 2 := by field_simp [hn1.ne']
          linarith
        linarith⟩

lemma collapseMap_eq_b0_iff {n : ℕ} (t : Δ n) :
    collapseMap n t = b0 n ↔ ∃ k : Fin (n + 1), t.1 k = 0 := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  constructor
  · intro h
    have hnone : collapseVal t none = 1 := congrArg (fun x : ↥(BSet n) => x.1 none) h
    dsimp only [collapseVal] at hnone
    split_ifs at hnone with hm
    · norm_num at hnone
    · have hm0 : minC t = 0 := by
        have : 2 * (n + 1 : ℝ) * minC t = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (by positivity)
      obtain ⟨k, hk⟩ := exists_eq_minC t
      exact ⟨k, hk.trans hm0⟩
  · rintro ⟨k, hk⟩
    have hm0 : minC t = 0 := le_antisymm (hk ▸ minC_le t k) (minC_nonneg t)
    have hlt : ¬ (2 * (n + 1 : ℝ))⁻¹ ≤ minC t := by rw [hm0]; push Not; positivity
    ext a
    change collapseVal t a = (b0 n).1 a
    dsimp only [collapseVal]
    rw [if_neg hlt, hm0]
    cases a <;> simp [b0]

lemma collapseMap_surjective {n : ℕ} (hn : 1 ≤ n) : Function.Surjective (collapseMap n) := by
  intro x
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  by_cases hnone1 : x.1 none = 1
  · refine ⟨⟨fun k : Fin (n + 1) => if k = (0 : Fin (n + 1)) then (1 : ℝ) else 0, by
      refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, ?_⟩
      change ∑ k : Fin (n + 1), (if k = (0 : Fin (n + 1)) then (1 : ℝ) else 0) = 1
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro k _ hk; exact if_neg hk
      · intro h; exact absurd (Finset.mem_univ _) h⟩, ?_⟩
    have hx_b0 : x = b0 n := by
      have hsum := x.2.1.2
      rw [Fintype.sum_option, hnone1] at hsum
      have hsum0 : ∑ k : Fin (n + 1), x.1 (some k) = 0 := by linarith
      ext a; cases a with
      | none => exact hnone1
      | some k => exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => x.2.1.1 (some k))).mp hsum0 k (Finset.mem_univ k)
    rw [hx_b0, collapseMap_eq_b0_iff]
    exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  · by_cases hnone0 : x.1 none = 0
    · let tVal : Fin (n + 1) → ℝ := fun k => (x.1 (some k) + (n + 1 : ℝ)⁻¹) / 2
      have ht_mem : tVal ∈ stdSimplex ℝ (Fin (n + 1)) := by
        refine ⟨fun k => by dsimp [tVal]; positivity [x.2.1.1 (some k)], ?_⟩
        dsimp [tVal]
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        have hxs : ∑ k : Fin (n + 1), x.1 (some k) = 1 := by
          have := x.2.1.2; rw [Fintype.sum_option, hnone0, zero_add] at this; exact this
        rw [hxs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hn1.ne']; ring
      refine ⟨⟨tVal, ht_mem⟩, ?_⟩
      have hm_ge : (2 * (n + 1 : ℝ))⁻¹ ≤ minC ⟨tVal, ht_mem⟩ := by
        rw [minC, Finset.le_inf'_iff]
        intro k _
        change (2 * (n + 1 : ℝ))⁻¹ ≤ (x.1 (some k) + (n + 1 : ℝ)⁻¹) / 2
        have h1 : (2 * (n + 1 : ℝ))⁻¹ = (n + 1 : ℝ)⁻¹ / 2 := by field_simp [hn1.ne']
        linarith [x.2.1.1 (some k)]
      ext a
      change collapseVal ⟨tVal, ht_mem⟩ a = x.1 a
      dsimp only [collapseVal]
      rw [if_pos hm_ge]
      cases a with
      | none => exact hnone0.symm
      | some k => dsimp [tVal]; ring
    ·
      have hnone_pos : 0 < x.1 none := lt_of_le_of_ne (x.2.1.1 none) (Ne.symm hnone0)
      have hsum_some : ∑ k : Fin (n + 1), x.1 (some k) = 1 - x.1 none := by
        have := x.2.1.2; rw [Fintype.sum_option] at this; linarith
      have hs_pos : 0 < 1 - x.1 none := by
        have hle : x.1 none ≤ 1 := by
          have := Finset.sum_nonneg (s := Finset.univ) fun k _ => x.2.1.1 (some k)
          linarith
        exact lt_of_le_of_ne (by linarith) (fun h => hnone1 (by linarith))
      let s := 1 - x.1 none
      let m := s / (2 * (n + 1 : ℝ))
      let tVal : Fin (n + 1) → ℝ := fun k => m + (1 - (n + 1 : ℝ) * m) * (x.1 (some k) / s)
      have hm_lt : m < (2 * (n + 1 : ℝ))⁻¹ := by
        dsimp [m, s]; rw [div_lt_iff₀ (by positivity)]
        have : (2 * (n + 1 : ℝ))⁻¹ * (2 * (n + 1 : ℝ)) = 1 := by field_simp [hn1.ne']
        linarith
      have hd_pos : 0 < 1 - (n + 1 : ℝ) * m := by
        dsimp [m, s]
        have : (n + 1 : ℝ) * ((1 - x.1 none) / (2 * (n + 1 : ℝ))) = (1 - x.1 none) / 2 := by
          field_simp [hn1.ne']
        linarith
      have ht_mem : tVal ∈ stdSimplex ℝ (Fin (n + 1)) := by
        refine ⟨fun k => add_nonneg (by positivity) (mul_nonneg hd_pos.le (div_nonneg (x.2.1.1 _) hs_pos.le)), ?_⟩
        dsimp [tVal]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_div, hsum_some]
        push_cast
        have hss : (1 - x.1 none) / s = 1 := div_self hs_pos.ne'
        rw [hss, mul_one]; ring
      have hmin_eq : minC ⟨tVal, ht_mem⟩ = m := by
        obtain ⟨a0, ha0⟩ := x.2.2
        cases a0 with
        | none => exact absurd ha0 hnone0
        | some k0 =>
          refine le_antisymm ?_ ?_
          · have hle := minC_le ⟨tVal, ht_mem⟩ k0
            change minC ⟨tVal, ht_mem⟩ ≤ m + (1 - (n + 1 : ℝ) * m) * (x.1 (some k0) / s) at hle
            simpa [ha0] using hle
          · rw [minC, Finset.le_inf'_iff]
            intro k _
            change m ≤ m + (1 - (n + 1 : ℝ) * m) * (x.1 (some k) / s)
            have := mul_nonneg hd_pos.le (div_nonneg (x.2.1.1 (some k)) hs_pos.le)
            linarith
      refine ⟨⟨tVal, ht_mem⟩, ?_⟩
      ext a
      change collapseVal ⟨tVal, ht_mem⟩ a = x.1 a
      dsimp only [collapseVal]
      rw [hmin_eq, if_neg (not_le_of_gt hm_lt)]
      have h2m : 2 * (n + 1 : ℝ) * m = s := by dsimp [m]; field_simp [hn1.ne']
      rw [h2m]
      cases a with
      | none => dsimp [s]; ring
      | some k =>
        dsimp [tVal]
        have hcancel : m + (1 - (n + 1 : ℝ) * m) * (x.1 (some k) / s) - m =
            (1 - (n + 1 : ℝ) * m) * (x.1 (some k) / s) := by ring
        rw [hcancel, ← mul_assoc, mul_comm s (1 - (n + 1 : ℝ) * m), mul_assoc,
          mul_div_cancel_left₀ _ hd_pos.ne', mul_div_cancel₀ _ hs_pos.ne']

lemma collapseMap_inj_on_interior {n : ℕ} {t1 t2 : Δ n}
    (h1 : collapseMap n t1 ≠ b0 n) (heq : collapseMap n t1 = collapseMap n t2) : t1 = t2 := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hm1_pos : 0 < minC t1 := by
    refine lt_of_le_of_ne (minC_nonneg t1) (fun h => h1 ((collapseMap_eq_b0_iff t1).mpr ?_))
    obtain ⟨k, hk⟩ := exists_eq_minC t1
    exact ⟨k, hk.trans h.symm⟩
  have h2 : collapseMap n t2 ≠ b0 n := heq ▸ h1
  have hm2_pos : 0 < minC t2 := by
    refine lt_of_le_of_ne (minC_nonneg t2) (fun h => h2 ((collapseMap_eq_b0_iff t2).mpr ?_))
    obtain ⟨k, hk⟩ := exists_eq_minC t2
    exact ⟨k, hk.trans h.symm⟩
  have hnone : collapseVal t1 none = collapseVal t2 none :=
    congrArg (fun x : ↥(BSet n) => x.1 none) heq
  dsimp only [collapseVal] at hnone
  by_cases hc1 : (2 * (n + 1 : ℝ))⁻¹ ≤ minC t1
  · rw [if_pos hc1] at hnone
    have hc2 : (2 * (n + 1 : ℝ))⁻¹ ≤ minC t2 := by
      by_contra hlt
      rw [if_neg hlt] at hnone
      push Not at hlt
      have : 2 * (n + 1 : ℝ) * minC t2 < 1 := by
        have hprod : 2 * (n + 1 : ℝ) * (2 * (n + 1 : ℝ))⁻¹ = 1 := by field_simp [hn1.ne']
        nlinarith
      linarith
    ext k
    change t1.1 k = t2.1 k
    have hk : collapseVal t1 (some k) = collapseVal t2 (some k) :=
      congrArg (fun x : ↥(BSet n) => x.1 (some k)) heq
    dsimp only [collapseVal] at hk
    rw [if_pos hc1, if_pos hc2] at hk
    linarith
  · rw [if_neg hc1] at hnone
    have hc2 : ¬ (2 * (n + 1 : ℝ))⁻¹ ≤ minC t2 := by
      intro hge
      rw [if_pos hge] at hnone
      push Not at hc1
      have : 2 * (n + 1 : ℝ) * minC t1 < 1 := by
        have hprod : 2 * (n + 1 : ℝ) * (2 * (n + 1 : ℝ))⁻¹ = 1 := by field_simp [hn1.ne']
        nlinarith
      linarith
    rw [if_neg hc2] at hnone
    have hm_eq : minC t1 = minC t2 := by
      have : 2 * (n + 1 : ℝ) * minC t1 = 2 * (n + 1 : ℝ) * minC t2 := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have hs_pos : 0 < 2 * (n + 1 : ℝ) * minC t1 := by positivity
    have hd_pos : 0 < 1 - (n + 1 : ℝ) * minC t1 := by
      push Not at hc1
      have : 2 * (n + 1 : ℝ) * minC t1 < 1 := by
        have hprod : 2 * (n + 1 : ℝ) * (2 * (n + 1 : ℝ))⁻¹ = 1 := by field_simp [hn1.ne']
        nlinarith
      linarith
    ext k
    change t1.1 k = t2.1 k
    have hk : collapseVal t1 (some k) = collapseVal t2 (some k) :=
      congrArg (fun x : ↥(BSet n) => x.1 (some k)) heq
    dsimp only [collapseVal] at hk
    rw [if_neg hc1, if_neg hc2, ← hm_eq] at hk
    have h1' : (t1.1 k - minC t1) = (t2.1 k - minC t1) := by
      have hmul := congrArg (· * (1 - (n + 1 : ℝ) * minC t1)) hk
      rw [div_mul_cancel₀ _ hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne'] at hmul
      exact mul_left_cancel₀ hs_pos.ne' hmul
    linarith

lemma homotopy_of_collapse_homotopy {n : ℕ} (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x₀ : X}
    {g1 g0 : C(↥(BSet n), X)}
    (H : C(unitInterval × Δ n, X))
    (hH0 : ∀ t : Δ n, H (0, t) = g1 (collapseMap n t))
    (hH1 : ∀ t : Δ n, H (1, t) = g0 (collapseMap n t))
    (hHbd : ∀ (s : unitInterval) (t : Δ n), (∃ k : Fin (n + 1), t.1 k = 0) → H (s, t) = x₀) :
    Nonempty (ContinuousMap.Homotopy g1 g0) := by
  let q : unitInterval × Δ n → unitInterval × ↥(BSet n) := fun p => (p.1, collapseMap n p.2)
  have hq_cont : Continuous q := Continuous.prodMk continuous_fst ((collapseMap n).continuous.comp continuous_snd)
  have hq_surj : Function.Surjective q := fun ⟨s, x⟩ => by
    obtain ⟨t, ht⟩ := collapseMap_surjective hn x
    exact ⟨(s, t), Prod.ext rfl ht⟩
  have : CompactSpace (Δ n) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))
  have hq_quot : Topology.IsQuotientMap q :=
    Topology.IsQuotientMap.of_surjective_continuous hq_surj hq_cont
  have hfactor : ∀ p1 p2 : unitInterval × Δ n, q p1 = q p2 → H p1 = H p2 := by
    intro p1 p2 hp
    obtain ⟨hs, hx⟩ := Prod.ext_iff.mp hp
    by_cases hb : collapseMap n p1.2 = b0 n
    · have hb1 := (collapseMap_eq_b0_iff p1.2).mp hb
      have hb2 := (collapseMap_eq_b0_iff p2.2).mp (hx.symm.trans hb)
      rw [hHbd p1.1 p1.2 hb1, hHbd p2.1 p2.2 hb2]
    · have ht : p1.2 = p2.2 := collapseMap_inj_on_interior hb hx
      have hpeq : p1 = p2 := Prod.ext hs ht
      rw [hpeq]
  let Hbar : unitInterval × ↥(BSet n) → X := fun y => H (Classical.choose (hq_surj y))
  have hHbar_eq : ∀ p : unitInterval × Δ n, Hbar (q p) = H p := fun p =>
    hfactor _ p (Classical.choose_spec (hq_surj (q p)))
  have hHbar_cont : Continuous Hbar := by
    rw [hq_quot.continuous_iff]
    have : Hbar ∘ q = H := funext hHbar_eq
    rw [this]
    exact H.continuous
  refine ⟨⟨⟨Hbar, hHbar_cont⟩, ?_, ?_⟩⟩
  · intro x
    obtain ⟨t, rfl⟩ := collapseMap_surjective hn x
    exact (hHbar_eq (0, t)).trans (hH0 t)
  · intro x
    obtain ⟨t, rfl⟩ := collapseMap_surjective hn x
    exact (hHbar_eq (1, t)).trans (hH1 t)

end ScratchPi2

namespace ScratchPi3

abbrev VObj (n r : ℕ) := Option (Fin r × Fin (n + 1))

noncomputable def WSet (n r : ℕ) : Finset (Finset (VObj n r)) := by
  classical
  exact Finset.univ.filter fun s : Finset (VObj n r) =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

def RWSet (n r : ℕ) : Set (VObj n r → ℝ) :=
  {y | y ∈ stdSimplex ℝ (VObj n r) ∧ ∃ s ∈ WSet n r, ∀ v, 0 < y v → v ∈ s}

def x0 (n r : ℕ) : ↥(RWSet n r) :=
  ⟨fun | none => 1 | some _ => 0, by
    classical
    refine ⟨⟨fun v => by cases v <;> norm_num, ?_⟩, {none}, ?_, ?_⟩
    · rw [Fintype.sum_option]; simp
    · simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.singleton_nonempty _, by simp, fun a b ha => by simp at ha⟩
    · intro v hv
      cases v with
      | none => exact Finset.mem_singleton_self none
      | some _ => norm_num at hv⟩

lemma rw_mem_openFace_imp {n r : ℕ} {y : ↥(RWSet n r)} {i : Fin r}
    (hy : ∀ m : Fin (n + 1), 0 < y.1 (some (i, m))) :
    y.1 none = 0 ∧ (∀ i' : Fin r, i' ≠ i → ∀ m : Fin (n + 1), y.1 (some (i', m)) = 0) ∧
    ∑ m : Fin (n + 1), y.1 (some (i, m)) = 1 := by
  classical
  obtain ⟨s, hsW, hsupp⟩ := y.2.2
  simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
  let S_i : Finset (VObj n r) := Finset.univ.image (fun m : Fin (n + 1) => some (i, m))
  have hSi_sub : S_i ⊆ s := by
    intro v hv; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv; exact hsupp _ (hy m)
  have hSi_card : S_i.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]; simp
  have hs_eq : s = S_i :=
    (Finset.eq_of_subset_of_card_le hSi_sub (by rw [hSi_card]; exact hsW.2.1)).symm
  have hzero : ∀ v : VObj n r, v ∉ S_i → y.1 v = 0 := by
    intro v hv; by_contra hne
    exact hv (hs_eq ▸ hsupp v (lt_of_le_of_ne (y.2.1.1 v) (Ne.symm hne)))
  have hnone : y.1 none = 0 := hzero none (by simp [S_i])
  have hother : ∀ i' : Fin r, i' ≠ i → ∀ m : Fin (n + 1), y.1 (some (i', m)) = 0 := by
    intro i' hi' m; apply hzero (some (i', m))
    simp only [S_i, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro m' h; exact hi' (Prod.mk.inj (Option.some.inj h)).1.symm
  have hsum : ∑ m : Fin (n + 1), y.1 (some (i, m)) = 1 := by
    have htot := y.2.1.2
    rw [Fintype.sum_option, hnone, zero_add, Fintype.sum_prod_type] at htot
    rw [← htot]; symm
    refine Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun m _ => hother i' hi' m)
      (fun hi => absurd (Finset.mem_univ i) hi)
  exact ⟨hnone, hother, hsum⟩

lemma rw_mem_of_openFace {n r : ℕ} (i : Fin r) (z : Fin (n + 1) → ℝ)
    (hz_nonneg : ∀ m, 0 ≤ z m) (hz_sum : ∑ m, z m = 1) :
    (fun v : VObj n r => match v with
      | none => (0 : ℝ)
      | some (i', m) => if i' = i then z m else 0) ∈ RWSet n r := by
  classical
  refine ⟨⟨fun v => ?_, ?_⟩,
    Finset.univ.image (fun m : Fin (n + 1) => (some (i, m) : VObj n r)), ?_, ?_⟩
  · rcases v with _ | ⟨i', m⟩
    · exact le_rfl
    · dsimp; split_ifs; exact hz_nonneg m; exact le_rfl
  · rw [Fintype.sum_option, zero_add, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simpa using hz_sum
    · intro i' _ hi'; simp [hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(Finset.univ_nonempty (α := Fin (n + 1))).image _, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]; simp
    · intro a b ha hb
      obtain ⟨m1, _, h1⟩ := Finset.mem_image.mp ha
      obtain ⟨m2, _, h2⟩ := Finset.mem_image.mp hb
      have h1' := Option.some.inj h1; have h2' := Option.some.inj h2; rw [← h1', ← h2']
  · intro v hv
    rcases v with _ | ⟨i', m⟩
    · simp at hv
    · dsimp at hv; split_ifs at hv with h
      · subst h; exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
      · linarith

lemma continuous_of_closed_cover {Y Z I : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Fintype I] {A : I → Set Y} (hclosed : ∀ i, IsClosed (A i))
    (hcover : (⋃ i, A i) = Set.univ) {f : Y → Z}
    (hf : ∀ i, ContinuousOn f (A i)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have heq : f ⁻¹' s = ⋃ i, A i ∩ f ⁻¹' s := by
    ext y; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hy; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ▸ Set.mem_univ y); exact ⟨i, hi, hy⟩
    · rintro ⟨_, _, hy⟩; exact hy
  rw [heq]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hsub : IsClosed ((A i).domRestrict f ⁻¹' s) :=
    hs.preimage (continuousOn_iff_continuous_domRestrict.mp (hf i))
  rw [Topology.IsInducing.subtypeVal.isClosed_iff] at hsub
  obtain ⟨t, ht, hteq⟩ := hsub
  have hAi : A i ∩ f ⁻¹' s = A i ∩ t := by
    ext y; constructor
    · rintro ⟨hyA, hys⟩; have : (⟨y, hyA⟩ : A i) ∈ (A i).domRestrict f ⁻¹' s := hys
      rw [← hteq] at this; exact ⟨hyA, this⟩
    · rintro ⟨hyA, hyt⟩; have : (⟨y, hyA⟩ : A i) ∈ Subtype.val ⁻¹' t := hyt
      rw [hteq] at this; exact ⟨hyA, this⟩
  rw [hAi]; exact (hclosed i).inter ht

lemma continuous_finset_inf' {Y I : Type*} [TopologicalSpace Y]
    {s : Finset I} (hs : s.Nonempty) {f : I → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => s.inf' hs (fun i => f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun y => (insert a t).inf' hs (fun i => f i y)) =
          (fun y => min (f a y) (t.inf' ht (fun i => f i y))) := by ext y; exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht; simpa using hf a (Finset.mem_singleton_self a)

lemma continuous_finset_sup' {Y I : Type*} [TopologicalSpace Y]
    {s : Finset I} (hs : s.Nonempty) {f : I → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => s.sup' hs (fun i => f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun y => (insert a t).sup' hs (fun i => f i y)) =
          (fun y => max (f a y) (t.sup' ht (fun i => f i y))) := by ext y; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht; simpa using hf a (Finset.mem_singleton_self a)

noncomputable def lovaszWeight {k : ℕ} (S : Finset (Fin k)) (r : Fin k → ℝ) : ℝ :=
  let mn : ℝ := if h : S.Nonempty then S.inf' h r else 1
  let mx : ℝ := if h : Sᶜ.Nonempty then Sᶜ.sup' h r else 0
  max 0 (mn - mx)

lemma lovaszWeight_nonneg {k : ℕ} (S : Finset (Fin k)) (r : Fin k → ℝ) :
    0 ≤ lovaszWeight S r := le_max_left _ _

lemma continuous_lovaszWeight {k : ℕ} (S : Finset (Fin k)) :
    Continuous (lovaszWeight S) := by
  unfold lovaszWeight
  refine continuous_const.max (Continuous.sub ?_ ?_)
  · split_ifs with h
    · exact continuous_finset_inf' h fun a _ => continuous_apply a
    · exact continuous_const
  · split_ifs with h
    · exact continuous_finset_sup' h fun a _ => continuous_apply a
    · exact continuous_const

def initSeg {k : ℕ} (π : Equiv.Perm (Fin k)) (m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun a : Fin k => (π.symm a).1 < m

lemma lovaszWeight_eq_zero_of_not_initSeg {k : ℕ} (r : Fin k → ℝ)
    (π : Equiv.Perm (Fin k)) (hπ : Antitone (r ∘ π)) (S : Finset (Fin k))
    (hS : ∀ m : Fin (k + 1), S ≠ initSeg π m.1) : lovaszWeight S r = 0 := by

  have hex : ∃ a ∈ S, ∃ b ∈ Sᶜ, (π.symm b).1 < (π.symm a).1 := by
    by_contra hall
    push Not at hall
    by_cases hSne : S.Nonempty
    · obtain ⟨a0, ha0S, ha0max⟩ := Finset.exists_max_image S (fun a => (π.symm a).1) hSne
      have hcard : (π.symm a0).1 + 1 ≤ k := (π.symm a0).2
      apply hS ⟨(π.symm a0).1 + 1, by omega⟩
      ext x
      simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx; have := ha0max x hx; omega
      · intro hlt
        by_contra hxS
        have hle := hall a0 ha0S x (Finset.mem_compl.mpr hxS)
        have heq : π.symm x = π.symm a0 := Fin.ext (by omega)
        exact hxS (π.symm.injective heq ▸ ha0S)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      apply hS ⟨0, Nat.succ_pos k⟩
      rw [hSne]; ext x; simp [initSeg]
  obtain ⟨a, haS, b, hbSc, hba⟩ := hex
  have hr_le : r a ≤ r b := by
    have h1 := hπ (le_of_lt hba : π.symm b ≤ π.symm a)
    simpa [Function.comp] using h1
  dsimp only [lovaszWeight]
  rw [dif_pos ⟨a, haS⟩, dif_pos ⟨b, hbSc⟩]
  have hmn : S.inf' ⟨a, haS⟩ r ≤ r a := Finset.inf'_le r haS
  have hmx : r b ≤ Sᶜ.sup' ⟨b, hbSc⟩ r := Finset.le_sup' r hbSc
  exact max_eq_left (by linarith)

lemma lovaszWeight_sum_eq_one {k : ℕ} (r : Fin k → ℝ) (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ 1) :
    ∑ S : Finset (Fin k), lovaszWeight S r = 1 := by
  let π : Equiv.Perm (Fin k) := Tuple.sort (fun a => OrderDual.toDual (r a))
  have hπ : Antitone (r ∘ π) := fun i j hij =>
    OrderDual.ofDual_le_ofDual.mpr (Tuple.monotone_sort (fun a => OrderDual.toDual (r a)) hij)
  have hinj : Function.Injective (fun m : Fin (k + 1) => initSeg π m.1) := by
    intro m1 m2 h
    dsimp only at h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm1 : π ⟨m1.1, by omega⟩ ∈ initSeg π m2.1 := by
        simp [initSeg, hlt]
      rw [← h] at hm1; simp [initSeg] at hm1
    · have hm2 : π ⟨m2.1, by omega⟩ ∈ initSeg π m1.1 := by
        simp [initSeg, hgt]
      rw [h] at hm2; simp [initSeg] at hm2
  have hsub : ∑ S : Finset (Fin k), lovaszWeight S r =
      ∑ m : Fin (k + 1), lovaszWeight (initSeg π m.1) r := by
    rw [← Finset.sum_image (f := fun S => lovaszWeight S r) (g := fun m : Fin (k + 1) => initSeg π m.1)
      (fun a _ b _ h => hinj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    refine lovaszWeight_eq_zero_of_not_initSeg r π hπ S fun m hm => hS ?_
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm.symm⟩
  rw [hsub]

  let seq : ℕ → ℝ := fun m =>
    if m = 0 then 1
    else if h : m - 1 < k then r (π ⟨m - 1, h⟩)
    else 0
  have hterm : ∀ m : Fin (k + 1), lovaszWeight (initSeg π m.1) r = seq m.1 - seq (m.1 + 1) := by
    intro m
    have hmn_eq : (if h : (initSeg π m.1).Nonempty then (initSeg π m.1).inf' h r else 1) = seq m.1 := by
      by_cases hm0 : m.1 = 0
      · have hemp : initSeg π m.1 = ∅ := by ext x; simp [initSeg, hm0]
        rw [hemp]; simp [seq, hm0]
      · have hlt : m.1 - 1 < k := by omega
        have hmem : π ⟨m.1 - 1, hlt⟩ ∈ initSeg π m.1 := by
          simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          omega
        have hne : (initSeg π m.1).Nonempty := ⟨π ⟨m.1 - 1, hlt⟩, hmem⟩
        rw [dif_pos hne]
        dsimp only [seq]; rw [if_neg hm0, dif_pos hlt]
        refine le_antisymm (Finset.inf'_le r hmem) ?_
        rw [Finset.le_inf'_iff]
        intro a ha
        simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hle : (π.symm a).1 ≤ m.1 - 1 := by omega
        have := hπ (show π.symm a ≤ ⟨m.1 - 1, hlt⟩ from hle)
        simpa [Function.comp] using this
    have hmx_eq : (if h : (initSeg π m.1)ᶜ.Nonempty then (initSeg π m.1)ᶜ.sup' h r else 0) = seq (m.1 + 1) := by
      by_cases hmk : m.1 = k
      · have hemp : (initSeg π m.1)ᶜ = ∅ := by
          ext x; simp only [Finset.mem_compl, initSeg, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_not]; omega
        rw [hemp]; simp [seq, hmk]
      · have hlt : m.1 < k := by omega
        have hmem : π ⟨m.1, hlt⟩ ∈ (initSeg π m.1)ᶜ := by simp [initSeg]
        have hne : (initSeg π m.1)ᶜ.Nonempty := ⟨π ⟨m.1, hlt⟩, hmem⟩
        rw [dif_pos hne]
        dsimp only [seq]; rw [if_neg (Nat.succ_ne_zero _), dif_pos (by omega)]
        refine le_antisymm ?_ (Finset.le_sup' r hmem)
        rw [Finset.sup'_le_iff]
        intro a ha
        simp only [Finset.mem_compl, initSeg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        have := hπ (show ⟨m.1, hlt⟩ ≤ π.symm a from ha)
        simpa [Function.comp] using this
    dsimp only [lovaszWeight]
    rw [hmn_eq, hmx_eq]
    have hge : seq (m.1 + 1) ≤ seq m.1 := by
      dsimp only [seq]
      by_cases hm0 : m.1 = 0
      · rw [if_pos hm0, if_neg (Nat.succ_ne_zero _)]
        split_ifs with h
        · exact hr1 _
        · norm_num
      · rw [if_neg hm0, if_neg (Nat.succ_ne_zero _), dif_pos (by omega : m.1 - 1 < k)]
        split_ifs with h
        · exact hπ (show (⟨m.1 - 1, by omega⟩ : Fin k) ≤ ⟨m.1 + 1 - 1, h⟩ by simp only [Fin.le_def]; omega)
        · exact hr0 _
    exact max_eq_right (sub_nonneg.mpr hge)
  simp_rw [hterm]
  have htelesc : ∀ N : ℕ, ∑ m : Fin N, (seq m.1 - seq (m.1 + 1)) = seq 0 - seq N := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; ring
  rw [htelesc (k + 1)]
  have h0 : seq 0 = 1 := by simp [seq]
  have hk1 : seq (k + 1) = 0 := by simp [seq]
  rw [h0, hk1, sub_zero]

lemma exists_point_avoiding_affine_spans {n k : ℕ} (hk : k < n) {I : Type} [Fintype I]
    (pts : I → Fin (k + 1) → (Fin (n + 1) → ℝ))
    (ε : ℝ) (hε : 0 < ε) (hε_small : ε < (2 * (n + 1 : ℝ))⁻¹) :
    ∃ p : Fin (n + 1) → ℝ,
      (∀ m, 0 < p m) ∧ (∑ m, p m = 1) ∧
      (∀ m, |p m - (n + 1 : ℝ)⁻¹| < ε) ∧
      ∀ (idx : I) (w : Fin (k + 1) → ℝ), (∑ a, w a = 1) →
        ∃ m, (∑ a, w a * pts idx a m) ≠ p m := by
  classical
  have hn1 : (0 : ℝ) < n + 1 := by positivity

  have horth : ∀ idx : I, ∃ c : Fin (n + 1) → ℝ, c ≠ 0 ∧ (∑ m, c m = 0) ∧
      ∀ a : Fin (k + 1), ∑ m, c m * pts idx a m = ∑ m, c m * pts idx 0 m := by
    intro idx
    let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      { toFun := fun c => Fin.cases (∑ m, c m) (fun j => ∑ m, c m * (pts idx j.succ m - pts idx 0 m))
        map_add' := fun c1 c2 => by
          ext j; cases j using Fin.cases with
          | zero => simp [Finset.sum_add_distrib]
          | succ j => simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext j; cases j using Fin.cases with
          | zero => simp [Finset.mul_sum]
          | succ j => simp [mul_assoc, Finset.mul_sum] }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L
      have hdom : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := Module.finrank_fin_fun ℝ
      have hcod : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := Module.finrank_fin_fun ℝ
      have hrg : Module.finrank ℝ (LinearMap.range L) ≤ k + 1 :=
        (Submodule.finrank_le (LinearMap.range L)).trans_eq hcod
      omega
    have hne_bot : LinearMap.ker L ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hker_pos; omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hLc : L c = 0 := LinearMap.mem_ker.mp hc_mem
    refine ⟨c, hc_ne, ?_, ?_⟩
    · exact congrFun hLc 0
    · intro a
      cases a using Fin.cases with
      | zero => rfl
      | succ j =>
        have hj : ∑ m, c m * (pts idx j.succ m - pts idx 0 m) = 0 := congrFun hLc j.succ
        simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hj
        exact hj
  choose c hc_ne hc_sum hc_orth using horth

  let γ (t : ℝ) (m : Fin (n + 1)) : ℝ :=
    (n + 1 : ℝ)⁻¹ + t ^ (m.1 + 1) - (n + 1 : ℝ)⁻¹ * ∑ a : Fin (n + 1), t ^ (a.1 + 1)

  let P (idx : I) : Polynomial ℝ :=
    (∑ m : Fin (n + 1), Polynomial.C (c idx m) * Polynomial.X ^ (m.1 + 1)) -
      Polynomial.C (∑ m : Fin (n + 1), c idx m * pts idx 0 m)
  have hP_ne : ∀ idx : I, P idx ≠ 0 := by
    intro idx hzero
    have hex_m : ∃ m : Fin (n + 1), c idx m ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne idx (funext hall)
    obtain ⟨m0, hm0⟩ := hex_m
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (m0.1 + 1)) hzero
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, sub_zero, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single m0] at hcoeff
    · simp at hcoeff; exact hm0 hcoeff
    · intro m _ hm; rw [if_neg]; intro h; exact hm (Fin.ext (by omega))
    · intro h; exact absurd (Finset.mem_univ m0) h
  have hP_eval : ∀ (idx : I) (t : ℝ), (P idx).eval t =
      (∑ m, c idx m * γ t m) - (∑ m, c idx m * pts idx 0 m) := by
    intro idx t
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, γ]
    congr 1
    have hconst : ∀ (K : ℝ), ∑ m : Fin (n + 1), c idx m * K = 0 := fun K => by
      rw [← Finset.sum_mul, hc_sum idx, zero_mul]
    have hexp : ∑ m : Fin (n + 1), c idx m *
        ((n + 1 : ℝ)⁻¹ + t ^ (m.1 + 1) - (n + 1 : ℝ)⁻¹ * ∑ a : Fin (n + 1), t ^ (a.1 + 1)) =
        (∑ m : Fin (n + 1), c idx m * (n + 1 : ℝ)⁻¹) +
        (∑ m : Fin (n + 1), c idx m * t ^ (m.1 + 1)) -
        (∑ m : Fin (n + 1), c idx m * ((n + 1 : ℝ)⁻¹ * ∑ a : Fin (n + 1), t ^ (a.1 + 1))) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexp, hconst _, hconst _, zero_add, sub_zero]

  let badRoots : Finset ℝ := Finset.univ.biUnion fun idx : I => (P idx).roots.toFinset
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let Npts : ℕ := badRoots.card + 1
  let cand : Finset ℝ := (Finset.Icc 1 Npts).image fun s : ℕ => (s : ℝ) * (δ / (Npts + 1 : ℝ))
  have hcand_card : cand.card = Npts := by
    rw [Finset.card_image_of_injective]
    · simp [Npts]
    · intro a b hab
      have hdpos : (0 : ℝ) < δ / (Npts + 1 : ℝ) := by positivity
      exact_mod_cast mul_right_cancel₀ hdpos.ne' hab
  have hex_t : ∃ t ∈ cand, t ∉ badRoots := by
    by_contra hall; push Not at hall
    have hsub : cand ⊆ badRoots := fun t ht => hall t ht
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨t, ht_cand, ht_good⟩ := hex_t
  obtain ⟨s, hs_mem, rfl⟩ := Finset.mem_image.mp ht_cand
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem).1
  have hsN : s ≤ Npts := (Finset.mem_Icc.mp hs_mem).2
  set t0 : ℝ := (s : ℝ) * (δ / (Npts + 1 : ℝ))
  have ht0_pos : 0 < t0 := by positivity
  have ht0_lt_δ : t0 < δ := by
    have hlt : (s : ℝ) < (Npts + 1 : ℝ) := by exact_mod_cast (by omega : s < Npts + 1)
    have hden : (0 : ℝ) < (Npts + 1 : ℝ) := by positivity
    calc t0 = (s : ℝ) / (Npts + 1 : ℝ) * δ := by ring
      _ < 1 * δ := mul_lt_mul_of_pos_right ((div_lt_one hden).mpr hlt) hδ_pos
      _ = δ := one_mul δ
  have ht0_lt_half : t0 < 1 / 2 := lt_of_lt_of_le ht0_lt_δ (min_le_right _ _)
  have ht0_lt_eps2 : t0 < ε / 2 := lt_of_lt_of_le ht0_lt_δ (min_le_left _ _)
  have hpow_le : ∀ m : Fin (n + 1), t0 ^ (m.1 + 1) ≤ t0 := fun m => by
    calc t0 ^ (m.1 + 1) = t0 * t0 ^ m.1 := by rw [pow_succ']
      _ ≤ t0 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0_pos.le (by linarith)) ht0_pos.le
      _ = t0 := mul_one t0
  have hdiff_lt : ∀ m : Fin (n + 1), |γ t0 m - (n + 1 : ℝ)⁻¹| < ε := by
    intro m
    dsimp only [γ]
    have heq : (n + 1 : ℝ)⁻¹ + t0 ^ (m.1 + 1) - (n + 1 : ℝ)⁻¹ * ∑ a : Fin (n + 1), t0 ^ (a.1 + 1) - (n + 1 : ℝ)⁻¹ =
        t0 ^ (m.1 + 1) - (n + 1 : ℝ)⁻¹ * ∑ a : Fin (n + 1), t0 ^ (a.1 + 1) := by ring
    rw [heq]
    have hmean_nn : 0 ≤ (n + 1 : ℝ)⁻¹ * ∑ a : Fin (n + 1), t0 ^ (a.1 + 1) :=
      mul_nonneg (inv_nonneg.mpr hn1.le) (Finset.sum_nonneg fun a _ => pow_nonneg ht0_pos.le _)
    have hmean_le : (n + 1 : ℝ)⁻¹ * ∑ a : Fin (n + 1), t0 ^ (a.1 + 1) ≤ t0 := by
      have hsum_le : ∑ a : Fin (n + 1), t0 ^ (a.1 + 1) ≤ (n + 1 : ℝ) * t0 := by
        calc ∑ a : Fin (n + 1), t0 ^ (a.1 + 1) ≤ ∑ _ : Fin (n + 1), t0 := Finset.sum_le_sum fun a _ => hpow_le a
          _ = (n + 1 : ℝ) * t0 := by simp
      calc (n + 1 : ℝ)⁻¹ * ∑ a : Fin (n + 1), t0 ^ (a.1 + 1)
          ≤ (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * t0) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1.le)
        _ = t0 := by field_simp [hn1.ne']
    rw [abs_lt]
    constructor
    · linarith [pow_nonneg ht0_pos.le (m.1 + 1)]
    · linarith [hpow_le m]
  refine ⟨γ t0, ?_, ?_, hdiff_lt, ?_⟩
  · intro m
    have h1 := (abs_lt.mp (hdiff_lt m)).1
    have h2 : (2 * (n + 1 : ℝ))⁻¹ < (n + 1 : ℝ)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hn1]; linarith
    linarith
  · dsimp only [γ]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; field_simp [hn1.ne']; ring
  · intro idx w hw
    by_contra hall; push Not at hall
    have heval0 : (P idx).eval t0 = 0 := by
      rw [hP_eval idx t0]
      have h1 : ∑ m : Fin (n + 1), c idx m * γ t0 m =
          ∑ m : Fin (n + 1), c idx m * (∑ a : Fin (k + 1), w a * pts idx a m) :=
        Finset.sum_congr rfl fun m _ => by rw [hall m]
      rw [h1]
      have hswap : ∑ m : Fin (n + 1), c idx m * (∑ a : Fin (k + 1), w a * pts idx a m) =
          ∑ a : Fin (k + 1), w a * (∑ m : Fin (n + 1), c idx m * pts idx a m) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
      rw [hswap]
      simp_rw [hc_orth idx]
      rw [← Finset.sum_mul, hw, one_mul, sub_self]
    apply ht_good
    exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne idx)).mpr heval0)⟩

noncomputable def gridPt {k : ℕ} (N : ℕ) (hN : 0 < N) (q : Fin k → Fin N) (S : Finset (Fin k)) :
    Fin k → unitInterval := fun a =>
  ⟨((q a).1 + (if a ∈ S then (1 : ℝ) else 0)) / (N : ℝ), by
    have hNp : (0 : ℝ) < N := by positivity
    constructor
    · positivity
    · rw [div_le_one hNp]
      have hq : (q a).1 + 1 ≤ N := (q a).2
      split_ifs <;> exact_mod_cast (by omega : (q a).1 + _ ≤ N)⟩

def cellBox {k : ℕ} (N : ℕ) (q : Fin k → Fin N) : Set (Fin k → unitInterval) :=
  {u | ∀ a, ((q a).1 : ℝ) / (N : ℝ) ≤ (u a : ℝ) ∧ (u a : ℝ) ≤ ((q a).1 + 1 : ℝ) / (N : ℝ)}

def localCoord {k : ℕ} (N : ℕ) (q : Fin k → Fin N) (u : Fin k → unitInterval) : Fin k → ℝ :=
  fun a => (N : ℝ) * (u a : ℝ) - ((q a).1 : ℝ)

lemma localCoord_mem {k : ℕ} {N : ℕ} (hN : 0 < N) {q : Fin k → Fin N}
    {u : Fin k → unitInterval} (hu : u ∈ cellBox N q) (a : Fin k) :
    0 ≤ localCoord N q u a ∧ localCoord N q u a ≤ 1 := by
  have hNp : (0 : ℝ) < N := by positivity
  obtain ⟨h1, h2⟩ := hu a
  dsimp only [localCoord]
  constructor
  · have := (div_le_iff₀ hNp).mp h1; linarith
  · have := (le_div_iff₀ hNp).mp h2; linarith

lemma cellBox_cover {k : ℕ} {N : ℕ} (hN : 0 < N) :
    (⋃ q : Fin k → Fin N, cellBox N q) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hNp : (0 : ℝ) < N := by positivity
  let q : Fin k → Fin N := fun a =>
    ⟨min (Nat.floor ((N : ℝ) * (u a : ℝ))) (N - 1), by omega⟩
  refine ⟨q, fun a => ?_⟩
  have hu0 : 0 ≤ (N : ℝ) * (u a : ℝ) := mul_nonneg hNp.le (u a).2.1
  have hu1 : (N : ℝ) * (u a : ℝ) ≤ N := by nlinarith [(u a).2.2]
  constructor
  · rw [div_le_iff₀ hNp]
    have hle : (q a).1 ≤ Nat.floor ((N : ℝ) * (u a : ℝ)) := Nat.min_le_left _ _
    calc ((q a).1 : ℝ) ≤ (Nat.floor ((N : ℝ) * (u a : ℝ)) : ℝ) := by exact_mod_cast hle
      _ ≤ (N : ℝ) * (u a : ℝ) := Nat.floor_le hu0
      _ = (u a : ℝ) * N := by ring
  · rw [le_div_iff₀ hNp]
    by_cases hlt : Nat.floor ((N : ℝ) * (u a : ℝ)) ≤ N - 1
    · have hqeq : (q a).1 = Nat.floor ((N : ℝ) * (u a : ℝ)) := Nat.min_eq_left hlt
      rw [hqeq]
      have := (Nat.lt_floor_add_one ((N : ℝ) * (u a : ℝ))).le
      linarith
    · have hqeq : (q a).1 = N - 1 := Nat.min_eq_right (by omega)
      have hN1 : ((q a).1 + 1 : ℝ) = (N : ℝ) := by rw [hqeq]; exact_mod_cast (by omega : N - 1 + 1 = N)
      linarith

lemma lovasz_reduced_sum {k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : Fin k → ℝ) (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a ≤ 1)
    (v : Finset (Fin k) → E) :
    let A1 := Finset.univ.filter fun a : Fin k => r a = 1
    let M := Finset.univ.filter fun a : Fin k => 0 < r a ∧ r a < 1
    ∑ S : Finset (Fin k), lovaszWeight S r • v S =
      ∑ T ∈ M.powerset,
        max 0 ((if h : T.Nonempty then T.inf' h r else 1) -
               (if h : (M \ T).Nonempty then (M \ T).sup' h r else 0)) • v (A1 ∪ T) := by
  classical
  intro A1 M
  let A0 := Finset.univ.filter fun a : Fin k => r a = 0
  have hzero_outside : ∀ S : Finset (Fin k), S ∉ M.powerset.image (fun T => A1 ∪ T) →
      lovaszWeight S r = 0 := by
    intro S hS
    by_contra hne
    have hpos : 0 < lovaszWeight S r := lt_of_le_of_ne (lovaszWeight_nonneg S r) (Ne.symm hne)
    dsimp only [lovaszWeight] at hpos
    have hlt : (if h : Sᶜ.Nonempty then Sᶜ.sup' h r else 0) < (if h : S.Nonempty then S.inf' h r else 1) := by
      by_contra hge; push Not at hge
      rw [max_eq_left (sub_nonpos.mpr hge)] at hpos; linarith
    have hA1 : A1 ⊆ S := by
      intro a ha
      have hra : r a = 1 := (Finset.mem_filter.mp ha).2
      by_contra haS
      have haSc : a ∈ Sᶜ := Finset.mem_compl.mpr haS
      have hmx : 1 ≤ if h : Sᶜ.Nonempty then Sᶜ.sup' h r else 0 := by
        rw [dif_pos ⟨a, haSc⟩, ← hra]; exact Finset.le_sup' r haSc
      have hmn : (if h : S.Nonempty then S.inf' h r else 1) ≤ 1 := by
        split_ifs with h
        · obtain ⟨b, hb⟩ := h; exact (Finset.inf'_le r hb).trans (hr1 b)
        · exact le_rfl
      linarith
    have hA0 : Disjoint S A0 := by
      rw [Finset.disjoint_left]
      intro a haS ha0
      have hra : r a = 0 := (Finset.mem_filter.mp ha0).2
      have hmn : (if h : S.Nonempty then S.inf' h r else 1) ≤ 0 := by
        rw [dif_pos ⟨a, haS⟩, ← hra]; exact Finset.inf'_le r haS
      have hmx : 0 ≤ if h : Sᶜ.Nonempty then Sᶜ.sup' h r else 0 := by
        split_ifs with h
        · obtain ⟨b, hb⟩ := h; exact (hr0 b).trans (Finset.le_sup' r hb)
        · exact le_rfl
      linarith
    apply hS
    refine Finset.mem_image.mpr ⟨S ∩ M, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (ha1 | ⟨haS, _⟩)
      · exact hA1 ha1
      · exact haS
    · intro haS
      by_cases hr1' : r a = 1
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hr1'⟩
      · right
        have hr0' : r a ≠ 0 := fun h => Finset.disjoint_left.mp hA0 haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        exact ⟨haS, Finset.mem_filter.mpr ⟨Finset.mem_univ a,
          lt_of_le_of_ne (hr0 a) (Ne.symm hr0'), lt_of_le_of_ne (hr1 a) hr1'⟩⟩
  rw [← Finset.sum_subset (Finset.subset_univ (M.powerset.image (fun T => A1 ∪ T)))
    (fun S _ hS => by rw [hzero_outside S hS, zero_smul])]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hTM : T ⊆ M := Finset.mem_powerset.mp hT
    congr 1
    dsimp only [lovaszWeight]
    have hmn_eq : (if h : (A1 ∪ T).Nonempty then (A1 ∪ T).inf' h r else 1) =
        (if h : T.Nonempty then T.inf' h r else 1) := by
      by_cases hTne : T.Nonempty
      · have hne : (A1 ∪ T).Nonempty := hTne.mono Finset.subset_union_right
        rw [dif_pos hne, dif_pos hTne]
        refine le_antisymm ?_ ?_
        · rw [Finset.le_inf'_iff]; intro a ha
          exact Finset.inf'_le r (Finset.mem_union_right _ ha)
        · rw [Finset.le_inf'_iff]; intro a ha
          rcases Finset.mem_union.mp ha with ha1 | haT
          · have hra : r a = 1 := (Finset.mem_filter.mp ha1).2
            obtain ⟨b, hb⟩ := hTne
            exact (Finset.inf'_le r hb).trans ((hr1 b).trans hra.symm.le)
          · exact Finset.inf'_le r haT
      · rw [Finset.not_nonempty_iff_eq_empty] at hTne
        subst hTne; simp only [Finset.union_empty, Finset.not_nonempty_empty, ↓reduceDIte]
        split_ifs with hA1
        · refine le_antisymm ?_ ?_
          · obtain ⟨a, ha⟩ := hA1
            exact (Finset.inf'_le r ha).trans (Finset.mem_filter.mp ha).2.le
          · rw [Finset.le_inf'_iff]; intro a ha; exact (Finset.mem_filter.mp ha).2.symm.le
        · rfl
    have hcompl : (A1 ∪ T)ᶜ = A0 ∪ (M \ T) := by
      ext a
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, A1, A0, M,
        Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      constructor
      · rintro ⟨hr1', haT⟩
        by_cases hr0' : r a = 0
        · left; exact hr0'
        · right; exact ⟨⟨lt_of_le_of_ne (hr0 a) (Ne.symm hr0'), lt_of_le_of_ne (hr1 a) hr1'⟩, haT⟩
      · rintro (hr0' | ⟨⟨hgt, hlt⟩, haT⟩)
        · refine ⟨by linarith, fun haT => ?_⟩
          have := (Finset.mem_filter.mp (hTM haT)).2.1; linarith
        · exact ⟨hlt.ne, haT⟩
    have hmx_eq : (if h : (A1 ∪ T)ᶜ.Nonempty then (A1 ∪ T)ᶜ.sup' h r else 0) =
        (if h : (M \ T).Nonempty then (M \ T).sup' h r else 0) := by
      rw [hcompl]
      by_cases hMT : (M \ T).Nonempty
      · have hne : (A0 ∪ (M \ T)).Nonempty := hMT.mono Finset.subset_union_right
        rw [dif_pos hne, dif_pos hMT]
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]; intro a ha
          rcases Finset.mem_union.mp ha with ha0 | haMT
          · have hra : r a = 0 := (Finset.mem_filter.mp ha0).2
            obtain ⟨b, hb⟩ := hMT
            exact hra.le.trans ((hr0 b).trans (Finset.le_sup' r hb))
          · exact Finset.le_sup' r haMT
        · rw [Finset.sup'_le_iff]; intro a ha
          exact Finset.le_sup' r (Finset.mem_union_right _ ha)
      · rw [Finset.not_nonempty_iff_eq_empty] at hMT
        rw [hMT, Finset.union_empty, dif_neg Finset.not_nonempty_empty]
        split_ifs with hA0
        · refine le_antisymm ?_ ?_
          · rw [Finset.sup'_le_iff]; intro a ha; exact (Finset.mem_filter.mp ha).2.le
          · obtain ⟨a, ha⟩ := hA0
            exact (Finset.mem_filter.mp ha).2.symm.le.trans (Finset.le_sup' r ha)
        · rfl
    rw [hmn_eq, hmx_eq]
  · intro T1 hT1 T2 hT2 heq
    dsimp only at heq
    have hT1M := Finset.mem_powerset.mp hT1
    have hT2M := Finset.mem_powerset.mp hT2
    ext a
    constructor
    · intro ha
      have ha1 : a ∈ A1 ∪ T1 := Finset.mem_union_right _ ha
      rw [heq] at ha1
      rcases Finset.mem_union.mp ha1 with haA1 | haT2
      · exfalso
        have h1 := (Finset.mem_filter.mp haA1).2
        have h2 := (Finset.mem_filter.mp (hT1M ha)).2.2
        linarith
      · exact haT2
    · intro ha
      have ha2 : a ∈ A1 ∪ T2 := Finset.mem_union_right _ ha
      rw [← heq] at ha2
      rcases Finset.mem_union.mp ha2 with haA1 | haT1
      · exfalso
        have h1 := (Finset.mem_filter.mp haA1).2
        have h2 := (Finset.mem_filter.mp (hT2M ha)).2.2
        linarith
      · exact haT1

lemma pl_cell_agree {k : ℕ} {N : ℕ} (hN : 0 < N) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : (Fin k → unitInterval) → E)
    (q1 q2 : Fin k → Fin N) {u : Fin k → unitInterval}
    (h1 : u ∈ cellBox N q1) (h2 : u ∈ cellBox N q2) :
    ∑ S : Finset (Fin k), lovaszWeight S (localCoord N q1 u) • F (gridPt N hN q1 S) =
    ∑ S : Finset (Fin k), lovaszWeight S (localCoord N q2 u) • F (gridPt N hN q2 S) := by
  classical
  have hNp : (0 : ℝ) < N := by positivity
  let r1 := localCoord N q1 u
  let r2 := localCoord N q2 u
  have hr1 := localCoord_mem hN h1
  have hr2 := localCoord_mem hN h2
  rw [lovasz_reduced_sum r1 (fun a => (hr1 a).1) (fun a => (hr1 a).2),
      lovasz_reduced_sum r2 (fun a => (hr2 a).1) (fun a => (hr2 a).2)]
  let A1_1 := Finset.univ.filter fun a : Fin k => r1 a = 1
  let A1_2 := Finset.univ.filter fun a : Fin k => r2 a = 1
  let M1 := Finset.univ.filter fun a : Fin k => 0 < r1 a ∧ r1 a < 1
  let M2 := Finset.univ.filter fun a : Fin k => 0 < r2 a ∧ r2 a < 1
  have hM_eq : M1 = M2 := by
    ext a
    simp only [M1, M2, Finset.mem_filter, Finset.mem_univ, true_and, r1, r2, localCoord]
    have hq1 := hr1 a; have hq2 := hr2 a
    dsimp only [localCoord] at hq1 hq2
    constructor
    · rintro ⟨ha1, ha2⟩
      have hqeq : (q1 a).1 = (q2 a).1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((q1 a).1 + 1 : ℝ) ≤ (q2 a).1 := by exact_mod_cast hlt
          linarith
        · have : ((q2 a).1 + 1 : ℝ) ≤ (q1 a).1 := by exact_mod_cast hgt
          linarith
      rw [← hqeq]; exact ⟨ha1, ha2⟩
    · rintro ⟨ha1, ha2⟩
      have hqeq : (q1 a).1 = (q2 a).1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((q1 a).1 + 1 : ℝ) ≤ (q2 a).1 := by exact_mod_cast hlt
          linarith
        · have : ((q2 a).1 + 1 : ℝ) ≤ (q1 a).1 := by exact_mod_cast hgt
          linarith
      rw [hqeq]; exact ⟨ha1, ha2⟩
  have hr_on_M : ∀ a ∈ M1, (q1 a).1 = (q2 a).1 ∧ r1 a = r2 a := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    have hq2 := hr2 a
    dsimp only [r1, r2, localCoord] at ha' hq2 ⊢
    have hqeq : (q1 a).1 = (q2 a).1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((q1 a).1 + 1 : ℝ) ≤ (q2 a).1 := by exact_mod_cast hlt
        linarith
      · have : ((q2 a).1 + 1 : ℝ) ≤ (q1 a).1 := by exact_mod_cast hgt
        linarith
    exact ⟨hqeq, by rw [hqeq]⟩
  change ∑ T ∈ M1.powerset,
      max 0 ((if h : T.Nonempty then T.inf' h r1 else 1) -
             (if h : (M1 \ T).Nonempty then (M1 \ T).sup' h r1 else 0)) • F (gridPt N hN q1 (A1_1 ∪ T)) =
    ∑ T ∈ M2.powerset,
      max 0 ((if h : T.Nonempty then T.inf' h r2 else 1) -
             (if h : (M2 \ T).Nonempty then (M2 \ T).sup' h r2 else 0)) • F (gridPt N hN q2 (A1_2 ∪ T))
  rw [← hM_eq]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTM : T ⊆ M1 := Finset.mem_powerset.mp hT
  have hwt : max 0 ((if h : T.Nonempty then T.inf' h r1 else 1) -
                    (if h : (M1 \ T).Nonempty then (M1 \ T).sup' h r1 else 0)) =
             max 0 ((if h : T.Nonempty then T.inf' h r2 else 1) -
                    (if h : (M1 \ T).Nonempty then (M1 \ T).sup' h r2 else 0)) := by
    congr 2
    · split_ifs with h
      · exact Finset.inf'_congr h rfl fun a ha => (hr_on_M a (hTM ha)).2
      · rfl
    · split_ifs with h
      · exact Finset.sup'_congr h rfl fun a ha => (hr_on_M a (Finset.sdiff_subset ha)).2
      · rfl
  have hpt : gridPt N hN q1 (A1_1 ∪ T) = gridPt N hN q2 (A1_2 ∪ T) := by
    funext a
    ext
    change ((q1 a).1 + (if a ∈ A1_1 ∪ T then (1 : ℝ) else 0)) / (N : ℝ) =
           ((q2 a).1 + (if a ∈ A1_2 ∪ T then (1 : ℝ) else 0)) / (N : ℝ)
    congr 1
    by_cases haM : a ∈ M1
    · have haA1 : a ∉ A1_1 := fun h => by
        have h1' := (Finset.mem_filter.mp h).2; have h2' := (Finset.mem_filter.mp haM).2.2; linarith
      have haA2 : a ∉ A1_2 := fun h => by
        have h1' := (Finset.mem_filter.mp h).2
        have h2' := (Finset.mem_filter.mp (hM_eq ▸ haM)).2.2; linarith
      simp only [Finset.mem_union, haA1, haA2, false_or, (hr_on_M a haM).1]
    · have haT : a ∉ T := fun h => haM (hTM h)
      simp only [Finset.mem_union, haT, or_false]
      have h1val : ((q1 a).1 : ℝ) + (if a ∈ A1_1 then 1 else 0) = (N : ℝ) * (u a : ℝ) := by
        have hbounds := hr1 a
        have hnotM : ¬ (0 < r1 a ∧ r1 a < 1) := fun h => haM (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        by_cases h1' : r1 a = 1
        · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1'⟩)]
          dsimp only [r1, localCoord] at h1'; linarith
        · have h0' : r1 a = 0 := by
            by_contra hne0
            exact hnotM ⟨lt_of_le_of_ne hbounds.1 (Ne.symm hne0), lt_of_le_of_ne hbounds.2 h1'⟩
          have ha_not : a ∉ A1_1 := fun h => h1' (Finset.mem_filter.mp h).2
          rw [if_neg ha_not]
          dsimp only [r1, localCoord] at h0'; linarith
      have h2val : ((q2 a).1 : ℝ) + (if a ∈ A1_2 then 1 else 0) = (N : ℝ) * (u a : ℝ) := by
        have hbounds := hr2 a
        have hnotM : ¬ (0 < r2 a ∧ r2 a < 1) := fun h => haM (hM_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        by_cases h1' : r2 a = 1
        · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1'⟩)]
          dsimp only [r2, localCoord] at h1'; linarith
        · have h0' : r2 a = 0 := by
            by_contra hne0
            exact hnotM ⟨lt_of_le_of_ne hbounds.1 (Ne.symm hne0), lt_of_le_of_ne hbounds.2 h1'⟩
          have ha_not : a ∉ A1_2 := fun h => h1' (Finset.mem_filter.mp h).2
          rw [if_neg ha_not]
          dsimp only [r2, localCoord] at h0'; linarith
      exact h1val.trans h2val.symm
  rw [hwt, hpt]

lemma avoid_one_sphere {n r k : ℕ} (hn : 2 ≤ n) (hk : k < n) (i : Fin r)
    (f : GenLoop (Fin k) ↥(RWSet n r) (x0 n r))
    (T : Finset (Fin r)) (hiT : i ∉ T)
    (havoid : ∀ j ∈ T, ∃ p : Fin (n + 1) → ℝ, (∀ m, 0 < p m) ∧ (∑ m, p m = 1) ∧
      ∀ u, ∃ m, (f u).1 (some (j, m)) ≠ p m) :
    ∃ f' : GenLoop (Fin k) ↥(RWSet n r) (x0 n r),
      Nonempty (ContinuousMap.HomotopyRel f.1 f'.1 (Cube.boundary (Fin k))) ∧
      ∀ j ∈ insert i T, ∃ p : Fin (n + 1) → ℝ, (∀ m, 0 < p m) ∧ (∑ m, p m = 1) ∧
        ∀ u, ∃ m, (f' u).1 (some (j, m)) ≠ p m := by
  classical
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  let p0 : Fin (n + 1) → ℝ := fun _ => (n + 1 : ℝ)⁻¹
  let ε : ℝ := (4 * (n + 1 : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  have h4ε : 4 * ε = (n + 1 : ℝ)⁻¹ := by dsimp [ε]; field_simp [hn1.ne']
  let F : (Fin k → unitInterval) → (Fin (n + 1) → ℝ) := fun u m => (f u).1 (some (i, m))
  have hF_cont : Continuous F :=
    continuous_pi fun m => (continuous_apply (some (i, m))).comp (continuous_subtype_val.comp f.1.continuous)
  have hF_unif : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF_cont
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hF_unif (ε / 2) (by positivity)
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδpos
  let Npos : ℕ := N + 1
  have hNpos : 0 < Npos := Nat.succ_pos N
  have hN_inv_lt : (Npos : ℝ)⁻¹ < δ := by simpa [Npos, one_div] using hN_lt
  have hF_cell_close : ∀ (q : Fin k → Fin Npos) (u : Fin k → unitInterval), u ∈ cellBox Npos q →
      ∀ (S : Finset (Fin k)) (m : Fin (n + 1)), |F (gridPt Npos hNpos q S) m - F u m| < ε / 2 := by
    intro q u hu S m
    have hdist_u : dist (gridPt Npos hNpos q S) u < δ := by
      refine lt_of_le_of_lt ?_ hN_inv_lt
      rw [dist_pi_le_iff (inv_nonneg.mpr (by positivity))]
      intro a
      change |(gridPt Npos hNpos q S a : ℝ) - (u a : ℝ)| ≤ (Npos : ℝ)⁻¹
      obtain ⟨h1, h2⟩ := hu a
      have hNp : (0 : ℝ) < Npos := by positivity
      dsimp only [gridPt]
      split_ifs
      · rw [abs_le]; constructor
        · have : ((q a).1 + 1 : ℝ) / Npos - (u a : ℝ) ≥ 0 := by linarith
          linarith [inv_nonneg.mpr hNp.le]
        · have heq : ((q a).1 + 1 : ℝ) / Npos - ((q a).1 : ℝ) / Npos = (Npos : ℝ)⁻¹ := by
            field_simp [hNp.ne']; ring
          linarith
      · simp only [add_zero]
        rw [abs_le]; constructor
        · have heq : ((q a).1 : ℝ) / Npos - ((q a).1 + 1 : ℝ) / Npos = -(Npos : ℝ)⁻¹ := by
            field_simp [hNp.ne']; ring
          linarith
        · have : ((q a).1 : ℝ) / Npos - (u a : ℝ) ≤ 0 := by linarith
          linarith [inv_nonneg.mpr hNp.le]
    have hdist_F := hδ hdist_u
    exact lt_of_le_of_lt (dist_le_pi_dist (F (gridPt Npos hNpos q S)) (F u) m) hdist_F

  have hpick : ∀ u : Fin k → unitInterval, ∃ q : Fin k → Fin Npos, u ∈ cellBox Npos q := fun u =>
    Set.mem_iUnion.mp (cellBox_cover hNpos ▸ Set.mem_univ u)
  let pick (u : Fin k → unitInterval) := Classical.choose (hpick u)
  have hpick_mem (u : Fin k → unitInterval) : u ∈ cellBox Npos (pick u) := Classical.choose_spec (hpick u)
  let FPL_q (q : Fin k → Fin Npos) (u : Fin k → unitInterval) : Fin (n + 1) → ℝ :=
    ∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos q u) • F (gridPt Npos hNpos q S)
  let FPL (u : Fin k → unitInterval) : Fin (n + 1) → ℝ := FPL_q (pick u) u
  have hFPL_eq : ∀ q u, u ∈ cellBox Npos q → FPL u = FPL_q q u := fun q u hu =>
    pl_cell_agree hNpos F (pick u) q (hpick_mem u) hu
  have hFPL_cont : Continuous FPL := by
    refine continuous_of_closed_cover (I := Fin k → Fin Npos) (A := cellBox Npos) ?_ (cellBox_cover hNpos) ?_
    · intro q
      have heq : cellBox Npos q = ⋂ a : Fin k,
          ({u : Fin k → unitInterval | ((q a).1 : ℝ) / Npos ≤ (u a : ℝ)} ∩
           {u : Fin k → unitInterval | (u a : ℝ) ≤ ((q a).1 + 1 : ℝ) / Npos}) := by
        ext u; simp [cellBox]
      rw [heq]
      exact isClosed_iInter fun a =>
        (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply a))).inter
          (isClosed_le (continuous_subtype_val.comp (continuous_apply a)) continuous_const)
    · intro q
      refine ContinuousOn.congr ?_ (fun u hu => hFPL_eq q u hu)
      refine (continuous_finset_sum Finset.univ fun S _ => ?_).continuousOn
      exact (continuous_lovaszWeight S).comp
        (continuous_pi fun a => (continuous_const.mul (continuous_subtype_val.comp (continuous_apply a))).sub continuous_const)
        |>.smul continuous_const

  let di (y : ↥(RWSet n r)) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (n + 1) => |y.1 (some (i, m)) - p0 m|)
  have hdi_cont : Continuous di :=
    continuous_finset_sup' Finset.univ_nonempty fun m _ =>
      (((continuous_apply (some (i, m))).comp continuous_subtype_val).sub continuous_const).abs
  have hdi_lt_imp_open : ∀ y : ↥(RWSet n r), di y < 3 * ε → ∀ m : Fin (n + 1), ε < y.1 (some (i, m)) := by
    intro y hy m
    have hm : |y.1 (some (i, m)) - p0 m| < 3 * ε :=
      lt_of_le_of_lt (Finset.le_sup' (fun m => |y.1 (some (i, m)) - p0 m|) (Finset.mem_univ m)) hy
    have h1 := (abs_lt.mp hm).1
    dsimp [p0] at h1; linarith
  have hFPL_close : ∀ u : Fin k → unitInterval, ∀ m : Fin (n + 1), |FPL u m - F u m| < ε / 2 := by
    intro u m
    have hsum1 : ∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) = 1 :=
      lovaszWeight_sum_eq_one _ (fun a => (localCoord_mem hNpos (hpick_mem u) a).1)
        (fun a => (localCoord_mem hNpos (hpick_mem u) a).2)
    have hval : FPL u m = ∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) * F (gridPt Npos hNpos (pick u) S) m := by
      simp [FPL, FPL_q, Finset.sum_apply]
    rw [hval]
    have hdiff : (∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) * F (gridPt Npos hNpos (pick u) S) m) - F u m =
        ∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) * (F (gridPt Npos hNpos (pick u) S) m - F u m) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hdiff]
    calc |∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) * (F (gridPt Npos hNpos (pick u) S) m - F u m)|
        ≤ ∑ S : Finset (Fin k), |lovaszWeight S (localCoord Npos (pick u) u) * (F (gridPt Npos hNpos (pick u) S) m - F u m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) * |F (gridPt Npos hNpos (pick u) S) m - F u m| := by
          refine Finset.sum_congr rfl fun S _ => by rw [abs_mul, abs_of_nonneg (lovaszWeight_nonneg _ _)]
      _ < ∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) * (ε / 2) := by
          have hex : ∃ S : Finset (Fin k), 0 < lovaszWeight S (localCoord Npos (pick u) u) := by
            by_contra hall; push Not at hall
            have hle : ∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) ≤ 0 :=
              Finset.sum_nonpos fun S _ => hall S
            linarith
          refine Finset.sum_lt_sum (fun S _ => mul_le_mul_of_nonneg_left
            (hF_cell_close (pick u) u (hpick_mem u) S m).le (lovaszWeight_nonneg _ _)) ?_
          obtain ⟨S0, hS0⟩ := hex
          exact ⟨S0, Finset.mem_univ S0, mul_lt_mul_of_pos_left (hF_cell_close (pick u) u (hpick_mem u) S0 m) hS0⟩
      _ = ε / 2 := by rw [← Finset.sum_mul, hsum1, one_mul]

  let ρ (u : Fin k → unitInterval) : ℝ := max 0 (min 1 (2 - di (f u) / ε))
  have hρ_cont : Continuous ρ :=
    continuous_const.max (continuous_const.min (continuous_const.sub ((hdi_cont.comp f.1.continuous).div_const ε)))
  have hρ_bounds : ∀ u, 0 ≤ ρ u ∧ ρ u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

  let zVal (t : unitInterval) (u : Fin k → unitInterval) (m : Fin (n + 1)) : ℝ :=
    (1 - (t : ℝ) * ρ u) * F u m + ((t : ℝ) * ρ u) * FPL u m
  have hz_valid : ∀ (t : unitInterval) (u : Fin k → unitInterval), di (f u) ≤ 2 * ε →
      (∀ m, 0 < zVal t u m) ∧ (∑ m, zVal t u m = 1) := by
    intro t u hdu
    have htr0 : 0 ≤ (t : ℝ) * ρ u := mul_nonneg t.2.1 (hρ_bounds u).1
    have htr1 : (t : ℝ) * ρ u ≤ 1 := by nlinarith [t.2.1, t.2.2, (hρ_bounds u).1, (hρ_bounds u).2]
    have hFu_open : ∀ m, 0 < F u m := fun m => by
      have : ε < F u m := hdi_lt_imp_open (f u) (by linarith) m; linarith
    have hFu_sum : ∑ m, F u m = 1 := (rw_mem_openFace_imp hFu_open).2.2
    have hFPL_sum : ∑ m, FPL u m = 1 := by
      have hverts : ∀ S : Finset (Fin k), ∑ m, F (gridPt Npos hNpos (pick u) S) m = 1 := by
        intro S
        refine (rw_mem_openFace_imp (y := f (gridPt Npos hNpos (pick u) S)) (i := i) fun m => ?_).2.2
        have hc := (abs_lt.mp (hF_cell_close (pick u) u (hpick_mem u) S m)).1
        have hfu := hdi_lt_imp_open (f u) (by linarith) m
        dsimp [F] at hc; linarith
      have hsum1 : ∑ S : Finset (Fin k), lovaszWeight S (localCoord Npos (pick u) u) = 1 :=
        lovaszWeight_sum_eq_one _ (fun a => (localCoord_mem hNpos (hpick_mem u) a).1)
          (fun a => (localCoord_mem hNpos (hpick_mem u) a).2)
      simp only [FPL, FPL_q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hverts, mul_one]
      exact hsum1
    refine ⟨fun m => ?_, ?_⟩
    · have hfu : ε < F u m := hdi_lt_imp_open (f u) (by linarith) m
      have hpl : ε / 2 < FPL u m := by
        have := (abs_lt.mp (hFPL_close u m)).1; linarith
      dsimp only [zVal]; nlinarith
    · simp only [zVal, Finset.sum_add_distrib, ← Finset.mul_sum, hFu_sum, hFPL_sum]; ring

  let Hfun (p : unitInterval × (Fin k → unitInterval)) : ↥(RWSet n r) :=
    if h : di (f p.2) ≤ 2 * ε then
      ⟨fun v => match v with | none => 0 | some (i', m) => if i' = i then zVal p.1 p.2 m else 0,
       rw_mem_of_openFace i (zVal p.1 p.2) (fun m => (hz_valid p.1 p.2 h).1 m |>.le) (hz_valid p.1 p.2 h).2⟩
    else f p.2
  have hH_cont : Continuous Hfun := by
    let B1 : Set (unitInterval × (Fin k → unitInterval)) := {p | di (f p.2) ≤ 2 * ε}
    let B2 : Set (unitInterval × (Fin k → unitInterval)) := {p | 2 * ε ≤ di (f p.2)}
    refine continuous_of_closed_cover (I := Bool) (A := fun b => if b then B1 else B2)
      (fun b => by
        cases b
        · exact isClosed_le continuous_const ((hdi_cont.comp f.1.continuous).comp continuous_snd)
        · exact isClosed_le ((hdi_cont.comp f.1.continuous).comp continuous_snd) continuous_const)
      (by ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          by_cases h : di (f p.2) ≤ 2 * ε; exact ⟨true, h⟩; exact ⟨false, le_of_not_ge h⟩)
      (fun b => ?_)
    cases b with
    | true =>
      dsimp
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : B1.domRestrict Hfun = fun p =>
          ⟨fun v => match v with | none => 0 | some (i', m) => if i' = i then zVal p.1.1 p.1.2 m else 0,
           rw_mem_of_openFace i (zVal p.1.1 p.1.2) (fun m => (hz_valid p.1.1 p.1.2 p.2).1 m |>.le) (hz_valid p.1.1 p.1.2 p.2).2⟩ := by
        funext p
        have hp2 : di (f p.1.2) ≤ 2 * ε := p.2
        simp only [Set.domRestrict_apply, Hfun, dif_pos hp2]
      rw [heq]
      refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
      rcases v with _ | ⟨i', m⟩
      · exact continuous_const
      · dsimp; split_ifs
        · have ht : Continuous fun q : B1 => (q.1.1 : ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
          have hρ' : Continuous fun q : B1 => ρ q.1.2 := hρ_cont.comp (continuous_snd.comp continuous_subtype_val)
          have hF' : Continuous fun q : B1 => F q.1.2 m := (continuous_apply m).comp (hF_cont.comp (continuous_snd.comp continuous_subtype_val))
          have hPL' : Continuous fun q : B1 => FPL q.1.2 m := (continuous_apply m).comp (hFPL_cont.comp (continuous_snd.comp continuous_subtype_val))
          exact ((continuous_const.sub (ht.mul hρ')).mul hF').add ((ht.mul hρ').mul hPL')
        · exact continuous_const
    | false =>
      dsimp
      refine ContinuousOn.congr (f.1.continuous.comp continuous_snd).continuousOn ?_
      intro p hp
      have hp2 : 2 * ε ≤ di (f p.2) := hp
      by_cases hle : di (f p.2) ≤ 2 * ε
      · have heq_di : di (f p.2) = 2 * ε := le_antisymm hle hp2
        have hρ0 : ρ p.2 = 0 := by
          dsimp only [ρ]; rw [heq_di, mul_div_cancel_right₀ _ hε.ne', sub_self]
          norm_num
        simp only [Hfun, dif_pos hle]
        have hopen : ∀ m, 0 < (f p.2).1 (some (i, m)) := fun m => by
          have := hdi_lt_imp_open (f p.2) (by linarith) m; linarith
        obtain ⟨hnone, hother, _⟩ := rw_mem_openFace_imp hopen
        ext v
        rcases v with _ | ⟨i', m⟩
        · exact hnone.symm
        · dsimp only
          split_ifs with hi'
          · subst hi'; simp [zVal, hρ0, F]
          · exact (hother i' hi' m).symm
      · symm; dsimp only [Hfun]; rw [dif_neg hle]; rfl

  have hH_bd : ∀ (t : unitInterval) (u : Fin k → unitInterval), u ∈ Cube.boundary (Fin k) → Hfun (t, u) = x0 n r := by
    intro t u hu
    have hfu : f u = x0 n r := f.2 u hu
    have hdi_x0 : di (x0 n r) = 4 * ε := by
      dsimp only [di, p0]
      have hx0s : ∀ m : Fin (n + 1), (x0 n r).1 (some (i, m)) = 0 := fun _ => rfl
      simp_rw [hx0s, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr hn1)]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro _ _; linarith
      · rw [h4ε]; exact Finset.le_sup' (fun _ : Fin (n + 1) => (n + 1 : ℝ)⁻¹) (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)
    have hgt : ¬ di (f u) ≤ 2 * ε := by rw [hfu, hdi_x0]; linarith
    simp only [Hfun, dif_neg hgt, hfu]
  have hH0 : ∀ u, Hfun (0, u) = f u := by
    intro u
    by_cases hle : di (f u) ≤ 2 * ε
    · simp only [Hfun, dif_pos hle]
      have hopen : ∀ m, 0 < (f u).1 (some (i, m)) := fun m => by
        have := hdi_lt_imp_open (f u) (by linarith) m; linarith
      obtain ⟨hnone, hother, _⟩ := rw_mem_openFace_imp hopen
      ext v
      rcases v with _ | ⟨i', m⟩
      · exact hnone.symm
      · dsimp only; split_ifs with hi'
        · subst hi'; simp [zVal, F]
        · exact (hother i' hi' m).symm
    · simp only [Hfun, dif_neg hle]
  let f' : GenLoop (Fin k) ↥(RWSet n r) (x0 n r) :=
    ⟨⟨fun u => Hfun (1, u), hH_cont.comp (Continuous.prodMk continuous_const continuous_id)⟩,
     fun u hu => hH_bd 1 u hu⟩

  let pts : (Fin k → Fin Npos) × Equiv.Perm (Fin k) → Fin (k + 1) → (Fin (n + 1) → ℝ) :=
    fun ⟨q, π⟩ m => F (gridPt Npos hNpos q (initSeg π m.1))
  have hε2_small : ε / 2 < (2 * (n + 1 : ℝ))⁻¹ := by
    dsimp [ε]; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (2 * (n + 1 : ℝ))⁻¹ * 2 = (n + 1 : ℝ)⁻¹ := by field_simp [hn1.ne']
    rw [this]; rw [inv_lt_inv₀ (by positivity) hn1]; linarith
  obtain ⟨p', hp'_pos, hp'_sum, hp'_close, hp'_avoid⟩ :=
    exists_point_avoiding_affine_spans hk pts (ε / 2) (by positivity) hε2_small
  refine ⟨f', ⟨⟨⟨⟨Hfun, hH_cont⟩, hH0, fun _ => rfl⟩, fun t u hu => by
    change Hfun (t, u) = f.1 u; rw [hH_bd t u hu]; exact (f.2 u hu).symm⟩⟩, ?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with hij | hjT
  · subst hij
    refine ⟨p', hp'_pos, hp'_sum, fun u => ?_⟩
    by_contra hall; push Not at hall

    have hdi_f' : di (f' u) < ε / 2 := by
      dsimp only [di]
      rw [Finset.sup'_lt_iff]
      intro m _; rw [hall m]; exact hp'_close m
    have hdi_f_le : di (f u) ≤ ε := by
      by_cases hle2 : di (f u) ≤ 2 * ε
      · dsimp only [di]
        rw [Finset.sup'_le_iff]
        intro m _
        have h1 : |F u m - zVal 1 u m| < ε / 2 := by
          have heq : F u m - zVal 1 u m = ρ u * (F u m - FPL u m) := by dsimp [zVal]; ring
          rw [heq, abs_mul, abs_of_nonneg (hρ_bounds u).1, abs_sub_comm]
          calc ρ u * |FPL u m - F u m| ≤ 1 * |FPL u m - F u m| :=
                mul_le_mul_of_nonneg_right (hρ_bounds u).2 (abs_nonneg _)
            _ < ε / 2 := by rw [one_mul]; exact hFPL_close u m
        have h2 : |zVal 1 u m - p0 m| < ε / 2 := by
          have heq : (f' u).1 (some (j, m)) = zVal 1 u m := by simp [f', Hfun, dif_pos hle2]
          rw [← heq, hall m]; exact hp'_close m
        have htri : |F u m - p0 m| ≤ |F u m - zVal 1 u m| + |zVal 1 u m - p0 m| := by
          simpa using abs_add_le (F u m - zVal 1 u m) (zVal 1 u m - p0 m)
        dsimp [F] at htri; linarith
      · exfalso
        have hf'eq : f' u = f u := by simp [f', Hfun, dif_neg hle2]
        rw [hf'eq] at hdi_f'; linarith
    have hρ1 : ρ u = 1 := by
      dsimp only [ρ]
      have hdiv : di (f u) / ε ≤ 1 := (div_le_one hε).mpr hdi_f_le
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hFPL_eq_p' : ∀ m, FPL u m = p' m := fun m => by
      have h1 : (f' u).1 (some (j, m)) = zVal 1 u m := by simp [f', Hfun, dif_pos (by linarith : di (f u) ≤ 2 * ε)]
      rw [← hall m, h1]; simp [zVal, hρ1]

    let r := localCoord Npos (pick u) u
    let π : Equiv.Perm (Fin k) := Tuple.sort (fun a => OrderDual.toDual (r a))
    have hπ : Antitone (r ∘ π) := fun a b hab =>
      OrderDual.ofDual_le_ofDual.mpr (Tuple.monotone_sort (fun a => OrderDual.toDual (r a)) hab)
    have hinj : Function.Injective (fun a : Fin (k + 1) => initSeg π a.1) := by
      intro a1 a2 h; dsimp only at h; by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hm : π ⟨a1.1, by omega⟩ ∈ initSeg π a2.1 := by simp [initSeg, hlt]
        rw [← h] at hm; simp [initSeg] at hm
      · have hm : π ⟨a2.1, by omega⟩ ∈ initSeg π a1.1 := by simp [initSeg, hgt]
        rw [h] at hm; simp [initSeg] at hm
    let w : Fin (k + 1) → ℝ := fun a => lovaszWeight (initSeg π a.1) r
    have hw_sum : ∑ a : Fin (k + 1), w a = 1 := by
      rw [← lovaszWeight_sum_eq_one r (fun a => (localCoord_mem hNpos (hpick_mem u) a).1)
        (fun a => (localCoord_mem hNpos (hpick_mem u) a).2)]
      symm
      rw [← Finset.sum_image (f := fun S => lovaszWeight S r) (g := fun a : Fin (k + 1) => initSeg π a.1)
        (fun a _ b _ h => hinj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS =>
        lovaszWeight_eq_zero_of_not_initSeg r π hπ S fun a ha => hS (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩)
    obtain ⟨m, hm⟩ := hp'_avoid (pick u, π) w hw_sum
    apply hm
    rw [← hFPL_eq_p' m]
    dsimp only [w, pts, FPL, FPL_q]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_image (f := fun S => lovaszWeight S r * F (gridPt Npos hNpos (pick u) S) m)
      (g := fun a : Fin (k + 1) => initSeg π a.1) (fun a _ b _ h => hinj h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    rw [lovaszWeight_eq_zero_of_not_initSeg r π hπ S fun a ha => hS (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩), zero_mul]
  · obtain ⟨pj, hpj_pos, hpj_sum, hpj_avoid⟩ := havoid j hjT
    have hji : j ≠ i := fun h => hiT (h ▸ hjT)
    refine ⟨pj, hpj_pos, hpj_sum, fun u => ?_⟩
    by_cases hle : di (f u) ≤ 2 * ε
    · refine ⟨⟨0, Nat.succ_pos n⟩, ?_⟩
      have h0 : (f' u).1 (some (j, ⟨0, Nat.succ_pos n⟩)) = 0 := by
        simp [f', Hfun, dif_pos hle, hji]
      rw [h0]; exact (hpj_pos _).ne
    · have heq : f' u = f u := by simp [f', Hfun, dif_neg hle]
      rw [heq]; exact hpj_avoid u

lemma rw_pi_subsingleton (n r : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    Subsingleton (HomotopyGroup.Pi k ↥(RWSet n r) (x0 n r)) := by
  classical
  have hall_one : ∀ a : HomotopyGroup.Pi k ↥(RWSet n r) (x0 n r), a = ⟦GenLoop.const⟧ := by
    intro a
    refine Quotient.inductionOn a fun f => ?_

    have hstep : ∀ T : Finset (Fin r),
        ∃ f' : GenLoop (Fin k) ↥(RWSet n r) (x0 n r),
          Nonempty (ContinuousMap.HomotopyRel f.1 f'.1 (Cube.boundary (Fin k))) ∧
          ∀ i ∈ T, ∃ p : Fin (n + 1) → ℝ, (∀ m, 0 < p m) ∧ (∑ m, p m = 1) ∧
            ∀ u, ∃ m, (f' u).1 (some (i, m)) ≠ p m := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨f, ⟨ContinuousMap.HomotopyRel.refl f.1 _⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩
      | @insert i T' hi ih =>
        obtain ⟨f1, ⟨H1⟩, hav1⟩ := ih
        obtain ⟨f2, ⟨H2⟩, hav2⟩ := avoid_one_sphere hn hkn i f1 T' hi hav1
        exact ⟨f2, ⟨H1.trans H2⟩, hav2⟩
    obtain ⟨f1, ⟨H_avoid⟩, hav_all⟩ := hstep Finset.univ
    have hav_univ : ∀ i : Fin r, ∃ p : Fin (n + 1) → ℝ, (∀ m, 0 < p m) ∧ (∑ m, p m = 1) ∧
        ∀ u, ∃ m, (f1 u).1 (some (i, m)) ≠ p m := fun i => hav_all i (Finset.mem_univ i)
    choose p hp_pos hp_sum hp_avoid using hav_univ

    let mi (i : Fin r) (y : ↥(RWSet n r)) : ℝ :=
      Finset.univ.inf' Finset.univ_nonempty (fun m : Fin (n + 1) => y.1 (some (i, m)) / p i m)
    have hmi_cont : ∀ i : Fin r, Continuous (mi i) := fun i =>
      continuous_finset_inf' Finset.univ_nonempty fun m _ =>
        ((continuous_apply (some (i, m))).comp continuous_subtype_val : Continuous fun y : ↥(RWSet n r) => y.1 (some (i, m))).div_const (p i m)
    have hmi_nn : ∀ i y, 0 ≤ mi i y := fun i y => by
      dsimp only [mi]; rw [Finset.le_inf'_iff]; intro m _; exact div_nonneg (y.2.1.1 _) (hp_pos i m).le
    have hmi_le : ∀ i y m, mi i y * p i m ≤ y.1 (some (i, m)) := fun i y m =>
      (le_div_iff₀ (hp_pos i m)).mp (Finset.inf'_le (fun m => y.1 (some (i, m)) / p i m) (Finset.mem_univ m))
    let M (y : ↥(RWSet n r)) : ℝ := ∑ i : Fin r, mi i y
    have hM_cont : Continuous M := continuous_finset_sum Finset.univ fun i _ => hmi_cont i
    have hmi_pos_imp : ∀ i y, 0 < mi i y →
        (∀ m, 0 < y.1 (some (i, m))) ∧ (∀ i' ≠ i, mi i' y = 0) := by
      intro i y hpos
      have hopen : ∀ m, 0 < y.1 (some (i, m)) := fun m => by
        have h1 := hmi_le i y m; have h2 : 0 < mi i y * p i m := mul_pos hpos (hp_pos i m); linarith
      refine ⟨hopen, fun i' hi' => ?_⟩
      obtain ⟨_, hother, _⟩ := rw_mem_openFace_imp hopen
      refine le_antisymm ?_ (hmi_nn i' y)
      have hle := Finset.inf'_le (fun m => y.1 (some (i', m)) / p i' m) (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)
      rw [hother i' hi' _, zero_div] at hle; exact hle
    have hM_lt_one : ∀ u : Fin k → unitInterval, M (f1 u) < 1 := by
      intro u
      by_cases hex : ∃ i : Fin r, 0 < mi i (f1 u)
      · obtain ⟨i0, hi0⟩ := hex
        obtain ⟨hopen, hother0⟩ := hmi_pos_imp i0 (f1 u) hi0
        have hMeq : M (f1 u) = mi i0 (f1 u) :=
          Finset.sum_eq_single i0 (fun i' _ hi' => hother0 i' hi') (fun h => absurd (Finset.mem_univ i0) h)
        rw [hMeq]
        by_contra hge; push Not at hge
        have hall_ge : ∀ m : Fin (n + 1), p i0 m ≤ (f1 u).1 (some (i0, m)) := fun m => by
          have := hmi_le i0 (f1 u) m; nlinarith [hp_pos i0 m]
        have hsum_eq : ∑ m : Fin (n + 1), ((f1 u).1 (some (i0, m)) - p i0 m) = 0 := by
          rw [Finset.sum_sub_distrib, (rw_mem_openFace_imp hopen).2.2, hp_sum i0, sub_self]
        obtain ⟨m0, hm0⟩ := hp_avoid i0 u
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => sub_nonneg.mpr (hall_ge m))).mp hsum_eq m0 (Finset.mem_univ m0)
        exact hm0 (sub_eq_zero.mp hzero)
      · push Not at hex
        have h0 : M (f1 u) = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hex i) (hmi_nn i (f1 u))
        linarith

    let H1Val (t : unitInterval) (u : Fin k → unitInterval) (v : VObj n r) : ℝ :=
      let y := f1 u
      let d := 1 - (t : ℝ) * M y
      match v with
      | none => y.1 none / d
      | some (i, m) => (y.1 (some (i, m)) - (t : ℝ) * mi i y * p i m) / d
    have hH1_den_pos : ∀ (t : unitInterval) (u : Fin k → unitInterval), 0 < 1 - (t : ℝ) * M (f1 u) := fun t u => by
      have hMnn : 0 ≤ M (f1 u) := Finset.sum_nonneg fun i _ => hmi_nn i (f1 u)
      nlinarith [t.2.1, t.2.2, hM_lt_one u]
    have hH1_mem : ∀ (t : unitInterval) (u : Fin k → unitInterval), H1Val t u ∈ RWSet n r := by
      intro t u
      have hd := hH1_den_pos t u
      let y := f1 u
      have hnn : ∀ v, 0 ≤ H1Val t u v := by
        intro v; rcases v with _ | ⟨i, m⟩
        · exact div_nonneg (y.2.1.1 none) hd.le
        · refine div_nonneg ?_ hd.le
          have h1 := hmi_le i y m
          have h2 : (t : ℝ) * mi i y * p i m ≤ mi i y * p i m := by
            have := mul_nonneg (hmi_nn i y) (hp_pos i m).le; nlinarith [t.2.2]
          linarith
      have hsum : ∑ v, H1Val t u v = 1 := by
        dsimp only [H1Val]
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        simp_rw [← Finset.sum_div]
        rw [← add_div, div_eq_iff hd.ne', one_mul]
        have hinner : ∀ i : Fin r, ∑ m : Fin (n + 1), ((f1 u).1 (some (i, m)) - (t : ℝ) * mi i (f1 u) * p i m) =
            (∑ m : Fin (n + 1), (f1 u).1 (some (i, m))) - (t : ℝ) * mi i (f1 u) := by
          intro i
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum i, mul_one]
        simp_rw [hinner]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have htot := (f1 u).2.1.2
        rw [Fintype.sum_option, Fintype.sum_prod_type] at htot
        dsimp only [M]; linarith
      refine ⟨⟨hnn, hsum⟩, ?_⟩
      by_cases hex : ∃ i : Fin r, 0 < mi i (f1 u)
      · obtain ⟨i0, hi0⟩ := hex
        obtain ⟨hopen, hother0⟩ := hmi_pos_imp i0 (f1 u) hi0
        obtain ⟨hnone, hother_y, _⟩ := rw_mem_openFace_imp hopen
        have h0n : H1Val t u none = 0 := by dsimp only [H1Val]; rw [hnone, zero_div]
        have h0other : ∀ i' : Fin r, i' ≠ i0 → ∀ m : Fin (n + 1), H1Val t u (some (i', m)) = 0 := by
          intro i' hi' m; dsimp only [H1Val]; rw [hother_y i' hi' m, hother0 i' hi']; simp
        have hmem_open := rw_mem_of_openFace i0 (fun m => H1Val t u (some (i0, m)))
          (fun m => hnn (some (i0, m))) (by
            have htot := hsum
            rw [Fintype.sum_option, Fintype.sum_prod_type, h0n, zero_add] at htot
            rw [← htot]; symm
            refine Finset.sum_eq_single i0 (fun i' _ hi' => Finset.sum_eq_zero fun m _ => h0other i' hi' m)
              (fun h => absurd (Finset.mem_univ i0) h))
        obtain ⟨s, hsW, hsupp⟩ := hmem_open.2
        refine ⟨s, hsW, fun v hv => hsupp v ?_⟩
        rcases v with _ | ⟨i', m⟩
        · exfalso; linarith
        · dsimp only; split_ifs with hi'
          · subst hi'; exact hv
          · exfalso; rw [h0other i' hi' m] at hv; linarith
      · push Not at hex
        have hmi0 : ∀ i, mi i (f1 u) = 0 := fun i => le_antisymm (hex i) (hmi_nn i (f1 u))
        have hM0 : M (f1 u) = 0 := Finset.sum_eq_zero fun i _ => hmi0 i
        have heq : H1Val t u = (f1 u).1 := by
          funext v; rcases v with _ | ⟨i, m⟩ <;> dsimp only [H1Val] <;> simp [hmi0, hM0]
        rw [heq]; exact (f1 u).2.2
    let H1_hom : ContinuousMap.HomotopyRel f1.1
        ⟨fun u => ⟨H1Val 1 u, hH1_mem 1 u⟩, by
          refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
          have hd : Continuous fun u => 1 - (1 : ℝ) * M (f1 u) :=
            continuous_const.sub (continuous_const.mul (hM_cont.comp f1.1.continuous))
          rcases v with _ | ⟨i, m⟩
          · change Continuous fun u => (f1 u).1 none / (1 - (1 : ℝ) * M (f1 u))
            exact ((continuous_apply none).comp (continuous_subtype_val.comp f1.1.continuous)).div hd (fun u => (hH1_den_pos 1 u).ne')
          · change Continuous fun u => ((f1 u).1 (some (i, m)) - (1 : ℝ) * mi i (f1 u) * p i m) / (1 - (1 : ℝ) * M (f1 u))
            exact (((continuous_apply (some (i, m))).comp (continuous_subtype_val.comp f1.1.continuous)).sub
              ((continuous_const.mul ((hmi_cont i).comp f1.1.continuous)).mul continuous_const)).div hd (fun u => (hH1_den_pos 1 u).ne')⟩
        (Cube.boundary (Fin k)) :=
      { toFun := fun p => ⟨H1Val p.1 p.2, hH1_mem p.1 p.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
          have hd : Continuous fun p : unitInterval × (Fin k → unitInterval) => 1 - (p.1 : ℝ) * M (f1 p.2) :=
            continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul (hM_cont.comp (f1.1.continuous.comp continuous_snd)))
          rcases v with _ | ⟨i, m⟩
          · change Continuous fun p : unitInterval × (Fin k → unitInterval) => (f1 p.2).1 none / (1 - (p.1 : ℝ) * M (f1 p.2))
            exact ((continuous_apply none).comp (continuous_subtype_val.comp (f1.1.continuous.comp continuous_snd))).div hd
              (fun p => (hH1_den_pos p.1 p.2).ne')
          · change Continuous fun q : unitInterval × (Fin k → unitInterval) =>
              ((f1 q.2).1 (some (i, m)) - (q.1 : ℝ) * mi i (f1 q.2) * p i m) / (1 - (q.1 : ℝ) * M (f1 q.2))
            exact (((continuous_apply (some (i, m))).comp (continuous_subtype_val.comp (f1.1.continuous.comp continuous_snd))).sub
              (((continuous_subtype_val.comp continuous_fst).mul ((hmi_cont i).comp (f1.1.continuous.comp continuous_snd))).mul continuous_const)).div hd
              (fun q => (hH1_den_pos q.1 q.2).ne')
        map_zero_left := fun u => by ext v; rcases v with _ | ⟨i, m⟩ <;> simp [H1Val]
        map_one_left := fun _ => rfl
        prop' := fun t u hu => by
          have hfu : f1 u = x0 n r := f1.2 u hu
          have hmi0 : ∀ i, mi i (x0 n r) = 0 := fun i => by
            refine le_antisymm ?_ (hmi_nn i (x0 n r))
            have hle := Finset.inf'_le (fun m => (x0 n r).1 (some (i, m)) / p i m) (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)
            exact hle.trans (by simp [x0])
          have hM0 : M (x0 n r) = 0 := Finset.sum_eq_zero fun i _ => hmi0 i
          ext v; change H1Val t u v = (f1 u).1 v
          dsimp only [H1Val]; rw [hfu]; rcases v with _ | ⟨i, m⟩ <;> simp [hmi0, hM0] }

    let f2 : C(Fin k → unitInterval, ↥(RWSet n r)) :=
      ⟨fun u => ⟨H1Val 1 u, hH1_mem 1 u⟩, H1_hom.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
    have hf2_miss : ∀ u (i : Fin r), ∃ m : Fin (n + 1), (f2 u).1 (some (i, m)) = 0 := by
      intro u i
      obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m : Fin (n + 1) => (f1 u).1 (some (i, m)) / p i m)
      refine ⟨m, ?_⟩
      change H1Val 1 u (some (i, m)) = 0
      dsimp only [H1Val]
      have heq : mi i (f1 u) * p i m = (f1 u).1 (some (i, m)) := by
        change (Finset.univ.inf' Finset.univ_nonempty (fun m => (f1 u).1 (some (i, m)) / p i m)) * p i m = _
        rw [hm, div_mul_cancel₀ _ (hp_pos i m).ne']
      simp [heq]
    have hH2_mem : ∀ (t : unitInterval) (u : Fin k → unitInterval),
        (fun v => (1 - (t : ℝ)) * (f2 u).1 v + (t : ℝ) * (x0 n r).1 v) ∈ RWSet n r := by
      intro t u
      refine ⟨⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) ((f2 u).2.1.1 v))
          (mul_nonneg t.2.1 ((x0 n r).2.1.1 v)), ?_⟩, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (f2 u).2.1.2, (x0 n r).2.1.2]; ring
      · obtain ⟨s, hsW, hsupp⟩ := (f2 u).2.2
        simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
        let supp : Finset (VObj n r) := Finset.univ.filter fun v => 0 < (f2 u).1 v
        let s' : Finset (VObj n r) := insert none supp
        have hsupp_sub : supp ⊆ s := fun v hv => hsupp v (Finset.mem_filter.mp hv).2
        have hs'_W : s' ∈ WSet n r := by
          simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
          · by_cases hnone : none ∈ s
            · have hsub : s' ⊆ s := Finset.insert_subset hnone hsupp_sub
              exact (Finset.card_le_card hsub).trans hsW.2.1
            ·
              by_cases hne : supp.Nonempty
              · obtain ⟨v0, hv0⟩ := hne
                have hv0s : v0 ∈ s := hsupp_sub hv0
                cases v0 with
                | none => exact absurd hv0s hnone
                | some im0 =>
                  obtain ⟨m1, hm1⟩ := hf2_miss u im0.1
                  have hsub_i : supp ⊆ (Finset.univ.erase m1).image (fun m => (some (im0.1, m) : VObj n r)) := by
                    intro v hv
                    have hvs : v ∈ s := hsupp_sub hv
                    cases v with
                    | none => exact absurd hvs hnone
                    | some im =>
                      have hi_eq : im.1 = im0.1 := hsW.2.2 im im0 hvs hv0s
                      have hm_ne : im.2 ≠ m1 := by
                        intro h; have hpos := (Finset.mem_filter.mp hv).2
                        have heq_v : (some im : VObj n r) = some (im0.1, m1) := congrArg some (Prod.ext hi_eq h)
                        rw [heq_v, hm1] at hpos; linarith
                      exact Finset.mem_image.mpr ⟨im.2, Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_univ _⟩,
                        congrArg some (Prod.ext hi_eq.symm rfl)⟩
                  have hcard_supp : supp.card ≤ n := by
                    calc supp.card ≤ ((Finset.univ.erase m1).image (fun m => (some (im0.1, m) : VObj n r))).card :=
                          Finset.card_le_card hsub_i
                      _ ≤ (Finset.univ.erase m1).card := Finset.card_image_le
                      _ = n := by rw [Finset.card_erase_of_mem (Finset.mem_univ m1), Finset.card_univ, Fintype.card_fin]; omega
                  calc s'.card ≤ supp.card + 1 := Finset.card_insert_le _ _
                    _ ≤ n + 1 := by omega
              · rw [Finset.not_nonempty_iff_eq_empty] at hne
                simp [s', hne]
          · intro a b ha hb
            have ha' : some a ∈ supp := (Finset.mem_insert.mp ha).resolve_left (by simp)
            have hb' : some b ∈ supp := (Finset.mem_insert.mp hb).resolve_left (by simp)
            exact hsW.2.2 a b (hsupp_sub ha') (hsupp_sub hb')
        refine ⟨s', hs'_W, fun v hv => ?_⟩
        by_cases hvn : v = none
        · rw [hvn]; exact Finset.mem_insert_self none supp
        · have hx0v : (x0 n r).1 v = 0 := by cases v with | none => exact absurd rfl hvn | some _ => rfl
          dsimp only at hv; rw [hx0v, mul_zero, add_zero] at hv
          have hf2pos : 0 < (f2 u).1 v := by
            by_contra hle; push Not at hle
            have : (1 - (t : ℝ)) * (f2 u).1 v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) hle
            linarith
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf2pos⟩)
    let H2_hom : ContinuousMap.HomotopyRel f2 (ContinuousMap.const _ (x0 n r)) (Cube.boundary (Fin k)) :=
      { toFun := fun p => ⟨fun v => (1 - (p.1 : ℝ)) * (f2 p.2).1 v + (p.1 : ℝ) * (x0 n r).1 v, hH2_mem p.1 p.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_apply v).comp (continuous_subtype_val.comp (f2.continuous.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
        map_zero_left := fun u => by ext v; simp
        map_one_left := fun u => by ext v; simp
        prop' := fun t u hu => by
          have hf2u : f2 u = x0 n r := by
            have := H1_hom.prop' 1 u hu
            exact this.trans (f1.2 u hu)
          ext v; change (1 - (t : ℝ)) * (f2 u).1 v + (t : ℝ) * (x0 n r).1 v = (f2 u).1 v
          rw [hf2u]; ring }
    exact Quotient.sound ⟨(H_avoid.trans H1_hom).trans H2_hom⟩
  exact ⟨fun a b => (hall_one a).trans (hall_one b).symm⟩

end ScratchPi3

end Piece2Scope

namespace ScratchHurewicz

open scoped Topology
open CategoryTheory Limits AlgebraicTopology Simplicial

abbrev Δ (m : ℕ) := ↥(stdSimplex ℝ (Fin (m + 1)))

abbrev Box (m : ℕ) := Fin m → Set.Icc (-1 : ℝ) 1

lemma continuous_finset_sup' {Y I : Type*} [TopologicalSpace Y]
    {s : Finset I} (hs : s.Nonempty) {f : I → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => s.sup' hs (fun i => f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun y => (insert a t).sup' hs (fun i => f i y)) =
          (fun y => max (f a y) (t.sup' ht (fun i => f i y))) := by
        ext y; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

noncomputable def faceMap {m : ℕ} (i : Fin (m + 2)) : C(Δ m, Δ (m + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

lemma faceMap_apply_self {m : ℕ} (i : Fin (m + 2)) (t : Δ m) :
    faceMap i t i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact (Fin.succAbove_ne i k hk).elim

lemma faceMap_apply_succAbove {m : ℕ} (i : Fin (m + 2)) (t : Δ m) (k : Fin (m + 1)) :
    faceMap i t (i.succAbove k) = t k := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t (i.succAbove k) = t k
  rw [FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_eq_single k]
  · intro b hb hbk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact (hbk (Fin.succAbove_right_injective hb)).elim
  · intro hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact (hk trivial).elim

lemma faceMap_injective {m : ℕ} (i : Fin (m + 2)) : Function.Injective (faceMap i) := by
  intro t₁ t₂ h
  ext k
  have hk := congrArg (fun s : Δ (m + 1) => s (i.succAbove k)) h
  simpa only [faceMap_apply_succAbove] using hk

lemma faceMap_comp_faceMap {m : ℕ} {i j : Fin (m + 3)} (hij : i < j) :
    let j' : Fin (m + 2) := j.pred (Fin.ne_zero_of_lt hij)
    let i' : Fin (m + 2) := i.castPred (Fin.ne_last_of_lt hij)
    (faceMap i).comp (faceMap j') = (faceMap j).comp (faceMap i') := by
  intro j' i'
  ext u r
  have hcomp : i.succAbove ∘ j'.succAbove = j.succAbove ∘ i'.succAbove := by
    ext k
    simp only [Function.comp_apply, Fin.succAbove, j', i']
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_pred,
      Fin.coe_castPred] at * <;> omega
  change (stdSimplex.map i.succAbove (stdSimplex.map j'.succAbove u)).1 r =
    (stdSimplex.map j.succAbove (stdSimplex.map i'.succAbove u)).1 r
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, hcomp]

noncomputable def boxEquivCube (m : ℕ) : Box m ≃ₜ (Fin m → unitInterval) where
  toFun x i := ⟨((x i : ℝ) + 1) / 2, by
    have h := (x i).2
    constructor <;> linarith [h.1, h.2]⟩
  invFun u i := ⟨2 * (u i : ℝ) - 1, by
    have h := (u i).2
    constructor <;> linarith [h.1, h.2]⟩
  left_inv x := by ext i; dsimp; ring
  right_inv u := by ext i; dsimp; ring
  continuous_toFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (((continuous_subtype_val.comp (continuous_apply i)).add continuous_const).div_const 2)
  continuous_invFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)

lemma boxEquivCube_mem_boundary {m : ℕ} (x : Box m) :
    boxEquivCube m x ∈ Cube.boundary (Fin m) ↔ ∃ i : Fin m, |(x i : ℝ)| = 1 := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · refine ⟨i, ?_⟩
      have h : ((x i : ℝ) + 1) / 2 = 0 := congrArg Subtype.val hi
      have hx : (x i : ℝ) = -1 := by linarith
      rw [hx]; norm_num
    · refine ⟨i, ?_⟩
      have h : ((x i : ℝ) + 1) / 2 = 1 := congrArg Subtype.val hi
      have hx : (x i : ℝ) = 1 := by linarith
      rw [hx]; norm_num
  · rintro ⟨i, hi⟩
    rcases eq_or_eq_neg_of_abs_eq hi with h | h
    · refine ⟨i, Or.inr (Subtype.ext ?_)⟩
      dsimp [boxEquivCube]; linarith
    · refine ⟨i, Or.inl (Subtype.ext ?_)⟩
      dsimp [boxEquivCube]; linarith

section SimplexCube

variable {m : ℕ}

def toVec (t : Δ m) : Fin m → ℝ :=
  fun i => (m + 1 : ℝ) * t i.castSucc - 1

noncomputable def fromVec (v : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases ((1 - ∑ i : Fin m, v i) / (m + 1 : ℝ)) (fun i => (v i + 1) / (m + 1 : ℝ))

lemma continuous_toVec : Continuous (toVec (m := m)) := by
  refine continuous_pi fun i => ?_
  exact (continuous_const.mul ((continuous_apply i.castSucc).comp continuous_subtype_val)).sub continuous_const

lemma continuous_fromVec : Continuous (fromVec (m := m)) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ ?_ j
  · simp only [fromVec, Fin.lastCases_last]
    exact (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).div_const _
  · intro i
    simp only [fromVec, Fin.lastCases_castSucc]
    exact ((continuous_apply i).add continuous_const).div_const _

lemma fromVec_toVec (t : Δ m) : fromVec (toVec t) = (t : Fin (m + 1) → ℝ) := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp only [fromVec, Fin.lastCases_last, toVec]
    have hsum : ∑ i : Fin m, ((m + 1 : ℝ) * t i.castSucc - 1) =
        (m + 1 : ℝ) * (∑ i : Fin m, t i.castSucc) - m := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htot : ∑ k : Fin (m + 1), t k = 1 := t.2.2
    rw [Fin.sum_univ_castSucc] at htot
    rw [hsum]
    field_simp [hm1]
    nlinarith
  · intro i
    simp only [fromVec, Fin.lastCases_castSucc, toVec]
    field_simp [hm1]
    ring

lemma toVec_fromVec (v : Fin m → ℝ) (hv : fromVec v ∈ stdSimplex ℝ (Fin (m + 1))) :
    toVec ⟨fromVec v, hv⟩ = v := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  ext i
  change (m + 1 : ℝ) * fromVec v i.castSucc - 1 = v i
  simp only [fromVec, Fin.lastCases_castSucc]
  field_simp [hm1]
  ring

def pT (hm : 0 < m) (v : Fin m → ℝ) : ℝ :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  max (Finset.univ.sup' Finset.univ_nonempty (fun i => -v i)) (∑ i : Fin m, v i)

def pB (hm : 0 < m) (v : Fin m → ℝ) : ℝ :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|)

lemma continuous_pT (hm : 0 < m) : Continuous (pT hm) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pT
  refine Continuous.max ?_ (continuous_finsetSum _ fun i _ => continuous_apply i)
  exact continuous_finset_sup' Finset.univ_nonempty fun i _ => (continuous_apply i).neg

lemma continuous_pB (hm : 0 < m) : Continuous (pB hm) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pB
  exact continuous_finset_sup' Finset.univ_nonempty fun i _ => (continuous_apply i).abs

lemma neg_le_pT (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) : -v i ≤ pT hm v := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pT
  exact le_trans (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) (le_max_left _ _)

lemma sum_le_pT (hm : 0 < m) (v : Fin m → ℝ) : ∑ i : Fin m, v i ≤ pT hm v := by
  unfold pT
  exact le_max_right _ _

lemma abs_le_pB (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ pB hm v := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pB
  exact Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)

lemma pT_nonneg (hm : 0 < m) (v : Fin m → ℝ) : 0 ≤ pT hm v := by
  by_contra h
  push Not at h
  have hv : ∀ i : Fin m, 0 < v i := fun i => by linarith [neg_le_pT hm v i]
  have hsum : 0 < ∑ i : Fin m, v i :=
    Finset.sum_pos (fun i _ => hv i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  linarith [sum_le_pT hm v]

lemma pB_nonneg (hm : 0 < m) (v : Fin m → ℝ) : 0 ≤ pB hm v :=
  le_trans (abs_nonneg _) (abs_le_pB hm v ⟨0, hm⟩)

lemma pT_eq_zero_iff (hm : 0 < m) (v : Fin m → ℝ) : pT hm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hv : ∀ i : Fin m, 0 ≤ v i := fun i => by linarith [neg_le_pT hm v i]
    have hsum : ∑ i : Fin m, v i = 0 :=
      le_antisymm (by linarith [sum_le_pT hm v]) (Finset.sum_nonneg fun i _ => hv i)
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp hsum i (Finset.mem_univ i)
  · rintro rfl
    apply le_antisymm _ (pT_nonneg hm 0)
    unfold pT
    rw [max_le_iff]
    constructor
    · rw [Finset.sup'_le_iff]; intro i _; simp
    · simp

lemma pB_eq_zero_iff (hm : 0 < m) (v : Fin m → ℝ) : pB hm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : |v i| ≤ 0 := h ▸ abs_le_pB hm v i
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    apply le_antisymm _ (pB_nonneg hm 0)
    unfold pB
    rw [Finset.sup'_le_iff]; intro i _; simp

lemma pT_smul (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) (v : Fin m → ℝ) :
    pT hm (c • v) = c * pT hm v := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pT
  rw [mul_max_of_nonneg _ _ hc]
  congr 1
  · apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) hc
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) (fun j => -v j)
      rw [hi]
      have := Finset.le_sup' (fun j : Fin m => -(c • v) j) (Finset.mem_univ i)
      simpa only [Pi.smul_apply, smul_eq_mul, ← mul_neg] using this
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

lemma pB_smul (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) (v : Fin m → ℝ) :
    pB hm (c • v) = c * pB hm v := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold pB
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)) hc
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) (fun j => |v j|)
    rw [hi]
    have := Finset.le_sup' (fun j : Fin m => |(c • v) j|) (Finset.mem_univ i)
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc] using this

lemma pB_le_mul_pT (hm : 0 < m) (v : Fin m → ℝ) : pB hm v ≤ (m : ℝ) * pT hm v := by
  unfold pB
  rw [Finset.sup'_le_iff]
  intro i _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpt : 0 ≤ pT hm v := pT_nonneg hm v
  rw [abs_le]
  constructor
  · nlinarith [neg_le_pT hm v i]
  · have hsplit : v i = (∑ j : Fin m, v j) + ∑ j ∈ Finset.univ.erase i, (-v j) := by
      rw [Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have herase : ∑ j ∈ Finset.univ.erase i, (-v j) ≤ ((m : ℝ) - 1) * pT hm v := by
      calc ∑ j ∈ Finset.univ.erase i, (-v j)
          ≤ ∑ _j ∈ Finset.univ.erase i, pT hm v := Finset.sum_le_sum fun j _ => neg_le_pT hm v j
        _ = ((Finset.univ.erase i).card : ℝ) * pT hm v := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((m : ℝ) - 1) * pT hm v := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub hm, Nat.cast_one]
    linarith [sum_le_pT hm v]

lemma pT_le_mul_pB (hm : 0 < m) (v : Fin m → ℝ) : pT hm v ≤ (m : ℝ) * pB hm v := by
  unfold pT
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpb : 0 ≤ pB hm v := pB_nonneg hm v
  rw [max_le_iff]
  constructor
  · rw [Finset.sup'_le_iff]
    intro i _
    have hi : -v i ≤ |v i| := neg_le_abs (v i)
    nlinarith [abs_le_pB hm v i]
  · calc ∑ i : Fin m, v i
        ≤ ∑ i : Fin m, |v i| := Finset.sum_le_sum fun i _ => le_abs_self (v i)
      _ ≤ ∑ _i : Fin m, pB hm v := Finset.sum_le_sum fun i _ => abs_le_pB hm v i
      _ = (m : ℝ) * pB hm v := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma pT_toVec_le_one (hm : 0 < m) (t : Δ m) : pT hm (toVec t) ≤ 1 := by
  unfold pT
  rw [max_le_iff]
  constructor
  · rw [Finset.sup'_le_iff]
    intro i _
    simp only [toVec]
    have h0 : 0 ≤ t i.castSucc := t.2.1 _
    have hm0 : (0 : ℝ) ≤ m + 1 := by positivity
    nlinarith
  · simp only [toVec]
    have hsum : ∑ i : Fin m, ((m + 1 : ℝ) * t i.castSucc - 1) =
        (m + 1 : ℝ) * (∑ i : Fin m, t i.castSucc) - m := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htot : ∑ k : Fin (m + 1), t k = 1 := t.2.2
    rw [Fin.sum_univ_castSucc] at htot
    have hlast : 0 ≤ t (Fin.last m) := t.2.1 _
    nlinarith

lemma pT_toVec_eq_one_iff (hm : 0 < m) (t : Δ m) :
    pT hm (toVec t) = 1 ↔ ∃ j : Fin (m + 1), t j = 0 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hsum : ∑ i : Fin m, toVec t i = 1 - (m + 1 : ℝ) * t (Fin.last m) := by
    simp only [toVec]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htot : ∑ k : Fin (m + 1), t k = 1 := t.2.2
    rw [Fin.sum_univ_castSucc] at htot
    nlinarith
  constructor
  · intro h
    unfold pT at h
    rcases max_choice (Finset.univ.sup' Finset.univ_nonempty (fun i => -toVec t i))
      (∑ i : Fin m, toVec t i) with hmax | hmax
    · rw [hmax] at h
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) (fun j => -toVec t j)
      rw [hi] at h
      refine ⟨i.castSucc, ?_⟩
      simp only [toVec] at h
      nlinarith
    · rw [hmax, hsum] at h
      refine ⟨Fin.last m, ?_⟩
      nlinarith
  · rintro ⟨j, hj⟩
    apply le_antisymm (pT_toVec_le_one hm t)
    refine Fin.lastCases ?_ ?_ j hj
    · intro hlast
      have := sum_le_pT hm (toVec t)
      rw [hsum, hlast, mul_zero, sub_zero] at this
      exact this
    · intro i hi
      have := neg_le_pT hm (toVec t) i
      simp only [toVec, hi, mul_zero, zero_sub, neg_neg] at this
      exact this

lemma fromVec_mem_stdSimplex (hm : 0 < m) {v : Fin m → ℝ} (hv : pT hm v ≤ 1) :
    fromVec v ∈ stdSimplex ℝ (Fin (m + 1)) := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  refine ⟨fun j => ?_, ?_⟩
  · refine Fin.lastCases ?_ ?_ j
    · simp only [fromVec, Fin.lastCases_last]
      exact div_nonneg (by linarith [sum_le_pT hm v]) (le_of_lt hm1)
    · intro i
      simp only [fromVec, Fin.lastCases_castSucc]
      exact div_nonneg (by linarith [neg_le_pT hm v i]) (le_of_lt hm1)
  · rw [Fin.sum_univ_castSucc]
    simp only [fromVec, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt hm1]
    ring

noncomputable def vecToBoxVec (hm : 0 < m) (v : Fin m → ℝ) : Fin m → ℝ :=
  if pB hm v = 0 then 0 else (pT hm v / pB hm v) • v

noncomputable def boxVecToVec (hm : 0 < m) (w : Fin m → ℝ) : Fin m → ℝ :=
  if pT hm w = 0 then 0 else (pB hm w / pT hm w) • w

lemma pB_vecToBoxVec (hm : 0 < m) (v : Fin m → ℝ) : pB hm (vecToBoxVec hm v) = pT hm v := by
  unfold vecToBoxVec
  split_ifs with h
  · have hv : v = 0 := (pB_eq_zero_iff hm v).mp h
    subst hv
    rw [(pB_eq_zero_iff hm 0).mpr rfl, (pT_eq_zero_iff hm 0).mpr rfl]
  · have hpb : 0 < pB hm v := lt_of_le_of_ne (pB_nonneg hm v) (Ne.symm h)
    rw [pB_smul hm (div_nonneg (pT_nonneg hm v) (le_of_lt hpb)), div_mul_cancel₀ _ h]

lemma pT_boxVecToVec (hm : 0 < m) (w : Fin m → ℝ) : pT hm (boxVecToVec hm w) = pB hm w := by
  unfold boxVecToVec
  split_ifs with h
  · have hw : w = 0 := (pT_eq_zero_iff hm w).mp h
    subst hw
    rw [(pB_eq_zero_iff hm 0).mpr rfl, (pT_eq_zero_iff hm 0).mpr rfl]
  · have hpt : 0 < pT hm w := lt_of_le_of_ne (pT_nonneg hm w) (Ne.symm h)
    rw [pT_smul hm (div_nonneg (pB_nonneg hm w) (le_of_lt hpt)), div_mul_cancel₀ _ h]

lemma boxVecToVec_vecToBoxVec (hm : 0 < m) (v : Fin m → ℝ) :
    boxVecToVec hm (vecToBoxVec hm v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [vecToBoxVec, boxVecToVec, (pB_eq_zero_iff hm 0).mpr rfl, (pT_eq_zero_iff hm 0).mpr rfl]
  · have hpb : pB hm v ≠ 0 := mt (pB_eq_zero_iff hm v).mp hv
    have hpt : pT hm v ≠ 0 := mt (pT_eq_zero_iff hm v).mp hv
    have hpb_pos : 0 < pB hm v := lt_of_le_of_ne (pB_nonneg hm v) (Ne.symm hpb)
    have hpt_pos : 0 < pT hm v := lt_of_le_of_ne (pT_nonneg hm v) (Ne.symm hpt)
    have h1 : vecToBoxVec hm v = (pT hm v / pB hm v) • v := if_neg hpb
    have h2 : pT hm (vecToBoxVec hm v) ≠ 0 := by
      rw [h1, pT_smul hm (div_nonneg (le_of_lt hpt_pos) (le_of_lt hpb_pos))]
      positivity
    rw [boxVecToVec, if_neg h2, pB_vecToBoxVec, h1,
      pT_smul hm (div_nonneg (le_of_lt hpt_pos) (le_of_lt hpb_pos)), smul_smul]
    have hc : pT hm v / (pT hm v / pB hm v * pT hm v) * (pT hm v / pB hm v) = 1 := by
      field_simp [hpb, hpt]
    rw [hc, one_smul]

lemma vecToBoxVec_boxVecToVec (hm : 0 < m) (w : Fin m → ℝ) :
    vecToBoxVec hm (boxVecToVec hm w) = w := by
  by_cases hw : w = 0
  · subst hw; simp [vecToBoxVec, boxVecToVec, (pB_eq_zero_iff hm 0).mpr rfl, (pT_eq_zero_iff hm 0).mpr rfl]
  · have hpb : pB hm w ≠ 0 := mt (pB_eq_zero_iff hm w).mp hw
    have hpt : pT hm w ≠ 0 := mt (pT_eq_zero_iff hm w).mp hw
    have hpb_pos : 0 < pB hm w := lt_of_le_of_ne (pB_nonneg hm w) (Ne.symm hpb)
    have hpt_pos : 0 < pT hm w := lt_of_le_of_ne (pT_nonneg hm w) (Ne.symm hpt)
    have h1 : boxVecToVec hm w = (pB hm w / pT hm w) • w := if_neg hpt
    have h2 : pB hm (boxVecToVec hm w) ≠ 0 := by
      rw [h1, pB_smul hm (div_nonneg (le_of_lt hpb_pos) (le_of_lt hpt_pos))]
      positivity
    rw [vecToBoxVec, if_neg h2, pT_boxVecToVec, h1,
      pB_smul hm (div_nonneg (le_of_lt hpb_pos) (le_of_lt hpt_pos)), smul_smul]
    have hc : pB hm w / (pB hm w / pT hm w * pB hm w) * (pB hm w / pT hm w) = 1 := by
      field_simp [hpb, hpt]
    rw [hc, one_smul]

lemma dist_zero_eq_pB (hm : 0 < m) (v : Fin m → ℝ) : dist v 0 = pB hm v := by
  apply le_antisymm
  · rw [dist_pi_le_iff (pB_nonneg hm v)]
    intro i
    rw [Pi.zero_apply, Real.dist_0_eq_abs]
    exact abs_le_pB hm v i
  · unfold pB
    rw [Finset.sup'_le_iff]
    intro i _
    rw [← Real.dist_0_eq_abs]
    exact dist_le_pi_dist v 0 i

lemma continuous_vecToBoxVec (hm : 0 < m) : Continuous (vecToBoxVec hm) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : pB hm v = 0
  · have hv0 : v = 0 := (pB_eq_zero_iff hm v).mp hv
    subst hv0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (m : ℝ), by positivity, fun u hu => ?_⟩
    have h0 : vecToBoxVec hm 0 = 0 := by simp [vecToBoxVec, (pB_eq_zero_iff hm 0).mpr rfl]
    rw [h0, dist_zero_eq_pB hm, pB_vecToBoxVec hm]
    calc pT hm u ≤ (m : ℝ) * pB hm u := pT_le_mul_pB hm u
      _ = (m : ℝ) * dist u 0 := by rw [dist_zero_eq_pB hm]
      _ < (m : ℝ) * (ε / (m : ℝ)) := by
          have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
          exact mul_lt_mul_of_pos_left hu hmpos
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · have hcont : ContinuousAt (fun u => (pT hm u / pB hm u) • u) v :=
      ((continuous_pT hm).continuousAt.div (continuous_pB hm).continuousAt hv).smul continuousAt_id
    refine hcont.congr ?_
    have hopen : IsOpen ((pB hm) ⁻¹' {0}ᶜ) :=
      isOpen_ne.preimage (continuous_pB hm)
    filter_upwards [hopen.mem_nhds hv] with u hu
    have hu' : pB hm u ≠ 0 := hu
    dsimp only [vecToBoxVec]
    rw [if_neg hu']

lemma continuous_boxVecToVec (hm : 0 < m) : Continuous (boxVecToVec hm) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : pT hm w = 0
  · have hw0 : w = 0 := (pT_eq_zero_iff hm w).mp hw
    subst hw0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (m : ℝ), by positivity, fun u hu => ?_⟩
    have h0 : boxVecToVec hm 0 = 0 := by simp [boxVecToVec, (pT_eq_zero_iff hm 0).mpr rfl]
    rw [h0, dist_zero_eq_pB hm]
    calc pB hm (boxVecToVec hm u)
        ≤ (m : ℝ) * pT hm (boxVecToVec hm u) := pB_le_mul_pT hm _
      _ = (m : ℝ) * pB hm u := by rw [pT_boxVecToVec hm]
      _ = (m : ℝ) * dist u 0 := by rw [dist_zero_eq_pB hm]
      _ < (m : ℝ) * (ε / (m : ℝ)) := by
          have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
          exact mul_lt_mul_of_pos_left hu hmpos
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · have hcont : ContinuousAt (fun u => (pB hm u / pT hm u) • u) w :=
      ((continuous_pB hm).continuousAt.div (continuous_pT hm).continuousAt hw).smul continuousAt_id
    refine hcont.congr ?_
    have hopen : IsOpen ((pT hm) ⁻¹' {0}ᶜ) :=
      isOpen_ne.preimage (continuous_pT hm)
    filter_upwards [hopen.mem_nhds hw] with u hu
    have hu' : pT hm u ≠ 0 := hu
    dsimp only [boxVecToVec]
    rw [if_neg hu']

noncomputable def simplexEquivBox (hm : 0 < m) : Δ m ≃ₜ Box m where
  toFun t i := ⟨vecToBoxVec hm (toVec t) i, by
    rw [Set.mem_Icc, ← abs_le]
    calc |vecToBoxVec hm (toVec t) i|
        ≤ pB hm (vecToBoxVec hm (toVec t)) := abs_le_pB hm _ i
      _ = pT hm (toVec t) := pB_vecToBoxVec hm _
      _ ≤ 1 := pT_toVec_le_one hm t⟩
  invFun w := ⟨fromVec (boxVecToVec hm (fun i => (w i : ℝ))),
    fromVec_mem_stdSimplex hm (by
      rw [pT_boxVecToVec hm]
      unfold pB
      rw [Finset.sup'_le_iff]
      intro i _
      exact abs_le.mpr (w i).2)⟩
  left_inv t := by
    ext j
    change fromVec (boxVecToVec hm (vecToBoxVec hm (toVec t))) j = t j
    rw [boxVecToVec_vecToBoxVec hm, fromVec_toVec]
  right_inv w := by
    ext i
    change vecToBoxVec hm (toVec ⟨fromVec (boxVecToVec hm (fun j => (w j : ℝ))), _⟩) i = (w i : ℝ)
    rw [toVec_fromVec, vecToBoxVec_boxVecToVec hm]
  continuous_toFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (continuous_apply i).comp ((continuous_vecToBoxVec hm).comp continuous_toVec)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_fromVec.comp ((continuous_boxVecToVec hm).comp ?_)
    exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

lemma simplexEquivBox_boundary_iff (hm : 0 < m) (t : Δ m) :
    (∃ i : Fin m, |(simplexEquivBox hm t i : ℝ)| = 1) ↔ ∃ j : Fin (m + 1), t j = 0 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← pT_toVec_eq_one_iff hm t, ← pB_vecToBoxVec hm (toVec t)]
  change (∃ i : Fin m, |vecToBoxVec hm (toVec t) i| = 1) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    apply le_antisymm
    · rw [pB_vecToBoxVec hm]; exact pT_toVec_le_one hm t
    · rw [← hi]; exact abs_le_pB hm _ i
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m))
      (fun j => |vecToBoxVec hm (toVec t) j|)
    exact ⟨i, by rw [← hi]; exact h⟩

noncomputable def simplexEquivCube (hm : 0 < m) : Δ m ≃ₜ (Fin m → unitInterval) :=
  (simplexEquivBox hm).trans (boxEquivCube m)

lemma simplexEquivCube_boundary_iff (hm : 0 < m) (t : Δ m) :
    simplexEquivCube hm t ∈ Cube.boundary (Fin m) ↔ ∃ j : Fin (m + 1), t j = 0 := by
  rw [simplexEquivCube, Homeomorph.trans_apply, boxEquivCube_mem_boundary,
    simplexEquivBox_boundary_iff hm]

end SimplexCube

section EilenbergDef

lemma continuous_of_closed_cover {Y Z I : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Fintype I] {A : I → Set Y} (hclosed : ∀ i, IsClosed (A i))
    (hcover : ⋃ i, A i = Set.univ) {f : Y → Z} (hf : ∀ i, ContinuousOn f (A i)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro U hU
  have heq : f ⁻¹' U = ⋃ i, (A i ∩ f ⁻¹' U) := by
    rw [← Set.iUnion_inter, hcover, Set.univ_inter]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i => (hf i).preimage_isClosed_of_isClosed (hclosed i) hU

def inSkel (n : ℕ) {q : ℕ} (t : Δ q) : Prop :=
  (Finset.univ.filter (fun j : Fin (q + 1) => t j ≠ 0)).card ≤ n

lemma inSkel_of_lt {n q : ℕ} (hq : q < n) (t : Δ q) : inSkel n t := by
  unfold inSkel
  calc (Finset.univ.filter (fun j : Fin (q + 1) => t j ≠ 0)).card
      ≤ (Finset.univ : Finset (Fin (q + 1))).card := Finset.card_filter_le _ _
    _ = q + 1 := by simp
    _ ≤ n := hq

lemma exists_zero_of_inSkel {n q : ℕ} (hq : n ≤ q) {t : Δ q} (ht : inSkel n t) :
    ∃ j : Fin (q + 1), t j = 0 := by
  by_contra h
  push Not at h
  have hfilt : Finset.univ.filter (fun j : Fin (q + 1) => t j ≠ 0) = Finset.univ := by
    ext j; simp [h j]
  unfold inSkel at ht
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at ht
  omega

lemma inSkel_iff_bd {n : ℕ} (t : Δ n) : inSkel n t ↔ ∃ j : Fin (n + 1), t j = 0 := by
  constructor
  · exact exists_zero_of_inSkel le_rfl
  · rintro ⟨j, hj⟩
    unfold inSkel
    have hsub : Finset.univ.filter (fun i : Fin (n + 1) => t i ≠ 0) ⊆ Finset.univ.erase j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), Finset.mem_univ i⟩
    calc (Finset.univ.filter (fun i : Fin (n + 1) => t i ≠ 0)).card
        ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
      _ = n := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega

lemma inSkel_faceMap (n : ℕ) {q : ℕ} (i : Fin (q + 2)) (t : Δ q) :
    inSkel n (faceMap i t) ↔ inSkel n t := by
  unfold inSkel
  have heq : Finset.univ.filter (fun j : Fin (q + 2) => faceMap i t j ≠ 0) =
      (Finset.univ.filter (fun k : Fin (q + 1) => t k ≠ 0)).map
        ⟨i.succAbove, Fin.succAbove_right_injective⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      have hji : j ≠ i := fun h => hj (h ▸ faceMap_apply_self i t)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      exact ⟨k, by simpa only [faceMap_apply_succAbove] using hj, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      simpa only [faceMap_apply_succAbove] using hk
  rw [heq, Finset.card_map]

abbrev Cup (m : ℕ) :=
  {p : Δ m × unitInterval // p.2 = 0 ∨ ∃ i : Fin (m + 1), p.1 i = 0}

abbrev BoxCup (m : ℕ) :=
  {p : Box m × unitInterval // p.2 = 0 ∨ ∃ i : Fin m, |(p.1 i : ℝ)| = 1}

noncomputable def unface {q : ℕ} (i : Fin (q + 2)) (t : Δ (q + 1)) (ht : t i = 0) : Δ q :=
  ⟨fun k => t (i.succAbove k), fun k => t.2.1 _, by
    have hsum : ∑ j : Fin (q + 2), t j = 1 := t.2.2
    rw [Fin.sum_univ_succAbove (fun j => t j) i, ht, zero_add] at hsum
    exact hsum⟩

lemma faceMap_unface {q : ℕ} (i : Fin (q + 2)) (t : Δ (q + 1)) (ht : t i = 0) :
    faceMap i (unface i t ht) = t := by
  ext j
  by_cases hji : j = i
  · subst hji; rw [faceMap_apply_self, ht]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact faceMap_apply_succAbove i _ k

noncomputable def glueCup {X : Type*} [TopologicalSpace X] {q : ℕ}
    (σ : C(Δ (q + 1), X))
    (f : Fin (q + 2) → C(Δ q × unitInterval, X))
    (h0 : ∀ i u, f i (u, 0) = σ (faceMap i u))
    (hface : ∀ i j u v s, faceMap i u = faceMap j v → f i (u, s) = f j (v, s)) :
    C(Cup (q + 1), X) := by
  classical
  let g : Cup (q + 1) → X := fun p =>
    if h : p.1.2 = 0 then σ p.1.1
    else
      let hex : ∃ i : Fin (q + 2), p.1.1 i = 0 := p.2.resolve_left h
      let i := Classical.choose hex
      f i (unface i p.1.1 (Classical.choose_spec hex), p.1.2)
  have hg_zero : ∀ (p : Cup (q + 1)), p.1.2 = 0 → g p = σ p.1.1 := fun p hp => dif_pos hp
  have hg_face : ∀ (p : Cup (q + 1)) (i : Fin (q + 2)) (u : Δ q),
      p.1.1 = faceMap i u → g p = f i (u, p.1.2) := by
    intro p i u hu
    by_cases hs : p.1.2 = 0
    · rw [hg_zero p hs, hs, hu, h0]
    · simp only [g, dif_neg hs]
      refine hface _ i _ u p.1.2 ?_
      rw [faceMap_unface, hu]
  refine ⟨g, ?_⟩
  let A : Option (Fin (q + 2)) → Set (Cup (q + 1)) := fun o =>
    match o with
    | none => {p | p.1.2 = 0}
    | some i => {p | p.1.1 i = 0}
  refine continuous_of_closed_cover (A := A) ?_ ?_ ?_
  · rintro (_ | i)
    · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    · exact isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))) continuous_const
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases p.2 with h | ⟨i, hi⟩
    · exact ⟨none, h⟩
    · exact ⟨some i, hi⟩
  · rintro (_ | i)
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (A none).domRestrict g = fun p => σ p.1.1.1 := by
        ext p; exact hg_zero p.1 p.2
      rw [heq]
      exact σ.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (A (some i)).domRestrict g = fun p => f i (unface i p.1.1.1 p.2, p.1.1.2) := by
        ext p
        exact hg_face p.1 i (unface i p.1.1.1 p.2) (faceMap_unface i p.1.1.1 p.2).symm
      rw [heq]
      refine (f i).continuous.comp (Continuous.prodMk ?_ ?_)
      · refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
        exact (continuous_apply (i.succAbove k)).comp (continuous_subtype_val.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

lemma glueCup_zero {X : Type*} [TopologicalSpace X] {q : ℕ}
    (σ : C(Δ (q + 1), X)) (f : Fin (q + 2) → C(Δ q × unitInterval, X))
    (h0 : ∀ i u, f i (u, 0) = σ (faceMap i u))
    (hface : ∀ i j u v s, faceMap i u = faceMap j v → f i (u, s) = f j (v, s))
    (p : Cup (q + 1)) (hp : p.1.2 = 0) :
    glueCup σ f h0 hface p = σ p.1.1 := by
  classical
  simp [glueCup, hp]

lemma glueCup_face {X : Type*} [TopologicalSpace X] {q : ℕ}
    (σ : C(Δ (q + 1), X)) (f : Fin (q + 2) → C(Δ q × unitInterval, X))
    (h0 : ∀ i u, f i (u, 0) = σ (faceMap i u))
    (hface : ∀ i j u v s, faceMap i u = faceMap j v → f i (u, s) = f j (v, s))
    (p : Cup (q + 1)) (i : Fin (q + 2)) (u : Δ q) (hu : p.1.1 = faceMap i u) :
    glueCup σ f h0 hface p = f i (u, p.1.2) := by
  classical
  by_cases hs : p.1.2 = 0
  · rw [glueCup_zero σ f h0 hface p hs, hs, hu, h0]
  · simp only [glueCup, ContinuousMap.coe_mk, dif_neg hs]
    exact hface _ i _ u p.1.2 (by rw [faceMap_unface, hu])

noncomputable def cupMu {m : ℕ} (p : Δ m × unitInterval) : ℝ :=
  max ((2 - (p.2 : ℝ)) / 2)
    (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1 j))

lemma continuous_cupMu {m : ℕ} : Continuous (cupMu (m := m)) := by
  unfold cupMu
  refine Continuous.max ?_ ?_
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div_const 2
  · refine continuous_finset_sup' Finset.univ_nonempty fun j _ => ?_
    exact continuous_const.sub (continuous_const.mul ((continuous_apply j).comp
      (continuous_subtype_val.comp continuous_fst)))

lemma half_le_cupMu {m : ℕ} (p : Δ m × unitInterval) : (1 / 2 : ℝ) ≤ cupMu p := by
  have hs : (p.2 : ℝ) ≤ 1 := p.2.2.2
  exact le_trans (by linarith) (le_max_left _ _)

lemma cupMu_le_one {m : ℕ} (p : Δ m × unitInterval) : cupMu p ≤ 1 := by
  unfold cupMu
  rw [max_le_iff]
  constructor
  · linarith [p.2.2.1]
  · rw [Finset.sup'_le_iff]
    intro j _
    have hj : 0 ≤ p.1 j := p.1.2.1 j
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    nlinarith

lemma cupMu_eq_one_of_mem {m : ℕ} (p : Cup m) : cupMu p.1 = 1 := by
  apply le_antisymm (cupMu_le_one p.1)
  rcases p.2 with hs | ⟨j, hj⟩
  · have hval : (p.1.2 : ℝ) = 0 := congrArg Subtype.val hs
    calc (1 : ℝ) = (2 - (p.1.2 : ℝ)) / 2 := by rw [hval]; ring
      _ ≤ cupMu p.1 := le_max_left _ _
  · calc (1 : ℝ) = 1 - (m + 1 : ℝ) * p.1.1 j := by rw [hj]; ring
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1.1 k) :=
          Finset.le_sup' (fun k : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1.1 k) (Finset.mem_univ j)
      _ ≤ cupMu p.1 := le_max_right _ _

noncomputable def cupRetract (m : ℕ) : C(Δ m × unitInterval, Cup m) := by
  let b : ℝ := 1 / (m + 1 : ℝ)
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  let tp : Δ m × unitInterval → Δ m := fun p =>
    ⟨fun j => b + (p.1 j - b) / cupMu p,
      fun j => by
        have hmu_pos : 0 < cupMu p := lt_of_lt_of_le (by norm_num) (half_le_cupMu p)
        have hle : 1 - (m + 1 : ℝ) * p.1 j ≤ cupMu p :=
          le_trans (Finset.le_sup' (fun k : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1 k)
            (Finset.mem_univ j)) (le_max_right _ _)
        have hcalc : b + (p.1 j - b) / cupMu p =
            (cupMu p - (1 - (m + 1 : ℝ) * p.1 j)) / ((m + 1 : ℝ) * cupMu p) := by
          dsimp [b]; field_simp [ne_of_gt hm_pos, ne_of_gt hmu_pos]; ring
        dsimp only
        rw [hcalc]
        exact div_nonneg (by linarith) (by positivity),
      by
        have hsum : ∑ j : Fin (m + 1), (b + (p.1 j - b) / cupMu p) =
            (∑ _j : Fin (m + 1), b) +
            ((∑ j : Fin (m + 1), p.1 j) - ∑ _j : Fin (m + 1), b) / cupMu p := by
          rw [Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
        have hsb : ∑ _j : Fin (m + 1), b = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          dsimp [b]; field_simp [ne_of_gt hm_pos]
        have htot : ∑ j : Fin (m + 1), p.1 j = 1 := p.1.2.2
        rw [hsum, hsb, htot, sub_self, zero_div, add_zero]⟩
  let sp : Δ m × unitInterval → unitInterval := fun p =>
    ⟨2 - (2 - (p.2 : ℝ)) / cupMu p, by
      have hmu_pos : 0 < cupMu p := lt_of_lt_of_le (by norm_num) (half_le_cupMu p)
      have hmu_le : cupMu p ≤ 1 := cupMu_le_one p
      have hle : (2 - (p.2 : ℝ)) / 2 ≤ cupMu p := le_max_left _ _
      constructor
      · have h1 : (2 - (p.2 : ℝ)) / cupMu p ≤ 2 := by
          rw [div_le_iff₀ hmu_pos]; linarith
        linarith
      · have h2 : 2 - (p.2 : ℝ) ≤ (2 - (p.2 : ℝ)) / cupMu p := by
          rw [le_div_iff₀ hmu_pos]
          have hpos : 0 ≤ 2 - (p.2 : ℝ) := by linarith [p.2.2.2]
          nlinarith
        linarith [p.2.2.2]⟩
  have hmem : ∀ p : Δ m × unitInterval, (sp p = 0 ∨ ∃ j : Fin (m + 1), tp p j = 0) := by
    intro p
    have hmu_pos : 0 < cupMu p := lt_of_lt_of_le (by norm_num) (half_le_cupMu p)
    rcases max_choice ((2 - (p.2 : ℝ)) / 2)
      (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1 j)) with
      hmax | hmax
    · left
      apply Subtype.ext
      change 2 - (2 - (p.2 : ℝ)) / cupMu p = 0
      have hmu_eq : cupMu p = (2 - (p.2 : ℝ)) / 2 := hmax
      rw [hmu_eq]
      have h2s : 2 - (p.2 : ℝ) ≠ 0 := by linarith [p.2.2.2]
      field_simp [h2s]; ring
    · right
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (m + 1)))
        (fun k : Fin (m + 1) => 1 - (m + 1 : ℝ) * p.1 k)
      refine ⟨j, ?_⟩
      change b + (p.1 j - b) / cupMu p = 0
      have hmu_eq : cupMu p = 1 - (m + 1 : ℝ) * p.1 j := hmax.trans hj
      rw [hmu_eq]
      have hden : 1 - (m + 1 : ℝ) * p.1 j ≠ 0 := hmu_eq ▸ ne_of_gt hmu_pos
      dsimp [b]
      field_simp [ne_of_gt hm_pos, hden]; ring
  refine ⟨fun p => ⟨(tp p, sp p), hmem p⟩, Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _⟩
  · refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have hne : ∀ p : Δ m × unitInterval, cupMu p ≠ 0 :=
      fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) (half_le_cupMu p))
    exact continuous_const.add
      ((((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const).div continuous_cupMu hne)
  · refine Continuous.subtype_mk ?_ _
    have hne : ∀ p : Δ m × unitInterval, cupMu p ≠ 0 :=
      fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) (half_le_cupMu p))
    exact continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div continuous_cupMu hne)

lemma cupRetract_eq_self {m : ℕ} (p : Cup m) : cupRetract m p.1 = p := by
  have hmu : cupMu p.1 = 1 := cupMu_eq_one_of_mem p
  apply Subtype.ext
  apply Prod.ext
  · ext j
    change 1 / (m + 1 : ℝ) + (p.1.1 j - 1 / (m + 1 : ℝ)) / cupMu p.1 = p.1.1 j
    rw [hmu, div_one]; ring
  · apply Subtype.ext
    change 2 - (2 - (p.1.2 : ℝ)) / cupMu p.1 = (p.1.2 : ℝ)
    rw [hmu, div_one]; ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma extend_cup_of_subsingleton {X : Type*} [TopologicalSpace X] {x₀ : X} {m : ℕ} (hm : 0 < m)
    (hpi : Subsingleton (HomotopyGroup.Pi m X x₀))
    (g_cup : C(Cup m, X))
    (htop : ∀ (t : Δ m) (ht : ∃ i : Fin (m + 1), t i = 0),
      g_cup ⟨(t, 1), Or.inr ht⟩ = x₀) :
    ∃ H : C(Δ m × unitInterval, X),
      (∀ p : Cup m, H p.1 = g_cup p) ∧ (∀ t : Δ m, H (t, 1) = x₀) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let e := simplexEquivBox hm
  let toCupMem : ∀ p : BoxCup m, p.1.2 = 0 ∨ ∃ i : Fin (m + 1), e.symm p.1.1 i = 0 := fun p => by
    rcases p.2 with hs | hbd
    · exact Or.inl hs
    · right
      rw [← simplexEquivBox_boundary_iff hm (e.symm p.1.1)]
      simpa [e] using hbd
  let toCup : C(BoxCup m, Cup m) :=
    ⟨fun p => ⟨(e.symm p.1.1, p.1.2), toCupMem p⟩,
      Continuous.subtype_mk (Continuous.prodMk
        (e.continuous_invFun.comp (continuous_fst.comp continuous_subtype_val))
        (continuous_snd.comp continuous_subtype_val)) toCupMem⟩
  let g_box : C(BoxCup m, X) := g_cup.comp toCup
  have hg_top : ∀ (y : Box m) (hy : ∃ i : Fin m, |(y i : ℝ)| = 1),
      g_box ⟨(y, 1), Or.inr hy⟩ = x₀ := by
    intro y hy
    change g_cup ⟨(e.symm y, 1), _⟩ = x₀
    exact htop (e.symm y) ((simplexEquivBox_boundary_iff hm (e.symm y)).mp (by simpa [e] using hy))
  let rBox (x : Box m) : ℝ := pB hm (fun i => (x i : ℝ))
  have hrBox_cont : Continuous rBox :=
    (continuous_pB hm).comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have hrBox_le_one : ∀ x, rBox x ≤ 1 := fun x => by
    unfold rBox pB
    rw [Finset.sup'_le_iff]
    intro i _; exact abs_le.mpr (x i).2
  let phiY (x : Box m) : Box m := fun i =>
    ⟨(x i : ℝ) / max (1 / 2) (rBox x), by
      have hmax_pos : 0 < max (1 / 2 : ℝ) (rBox x) :=
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hmax_pos, div_le_one hmax_pos]
      exact le_trans (abs_le_pB hm (fun j => (x j : ℝ)) i) (le_max_right _ _)⟩
  let phiS (x : Box m) : unitInterval :=
    ⟨max 0 (2 * rBox x - 1), le_max_left _ _, max_le zero_le_one (by linarith [hrBox_le_one x])⟩
  let phiMem : ∀ x : Box m, phiS x = 0 ∨ ∃ i : Fin m, |(phiY x i : ℝ)| = 1 := fun x => by
    by_cases hr : rBox x ≤ 1 / 2
    · left; apply Subtype.ext; dsimp [phiS]; exact max_eq_left (by linarith)
    · push Not at hr
      right
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m))
        (fun j => |(x j : ℝ)|)
      refine ⟨i, ?_⟩
      have hrx : rBox x = |(x i : ℝ)| := hi
      have hmax : max (1 / 2) (rBox x) = rBox x := max_eq_right (le_of_lt hr)
      dsimp [phiY]
      rw [hmax, abs_div, abs_of_pos (lt_trans (by norm_num) hr), ← hrx,
        div_self (ne_of_gt (lt_trans (by norm_num) hr))]
  let phi : C(Box m, BoxCup m) :=
    ⟨fun x => ⟨(phiY x, phiS x), phiMem x⟩,
      Continuous.subtype_mk (Continuous.prodMk
        (continuous_pi fun i => Continuous.subtype_mk
          ((continuous_subtype_val.comp (continuous_apply i)).div
            (continuous_const.max hrBox_cont)
            (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))) _)
        (Continuous.subtype_mk (continuous_const.max ((continuous_const.mul hrBox_cont).sub continuous_const)) _))
        phiMem⟩
  let loopMap : C(Fin m → unitInterval, X) :=
    g_box.comp (phi.comp ⟨(boxEquivCube m).symm, (boxEquivCube m).continuous_invFun⟩)
  have hloop_bd : ∀ u ∈ Cube.boundary (Fin m), loopMap u = x₀ := by
    intro u hu
    let x : Box m := (boxEquivCube m).symm u
    have hx : ∃ i : Fin m, |(x i : ℝ)| = 1 := by
      rw [← boxEquivCube_mem_boundary]
      simpa [x] using hu
    have hr1 : rBox x = 1 := by
      apply le_antisymm (hrBox_le_one x)
      obtain ⟨i, hi⟩ := hx
      rw [← hi]; exact abs_le_pB hm (fun j => (x j : ℝ)) i
    have hphi : phi x = ⟨(x, 1), Or.inr hx⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · ext i
        change (x i : ℝ) / max (1 / 2) (rBox x) = (x i : ℝ)
        rw [hr1, max_eq_right (by norm_num), div_one]
      · apply Subtype.ext
        change max 0 (2 * rBox x - 1) = 1
        rw [hr1]; norm_num
    change g_box (phi x) = x₀
    rw [hphi]
    exact hg_top x hx
  let gl : GenLoop (Fin m) X x₀ := ⟨loopMap, hloop_bd⟩
  have hhom : GenLoop.Homotopic gl GenLoop.const :=
    Quotient.exact (hpi.elim ⟦gl⟧ ⟦GenLoop.const⟧)
  obtain ⟨K⟩ := hhom
  let cVal (p : Box m × unitInterval) : ℝ :=
    1 / 2 + (p.2 : ℝ) * (1 / 2 + 2 * (1 - rBox p.1))
  have hcVal_cont : Continuous cVal :=
    continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.add (continuous_const.mul (continuous_const.sub (hrBox_cont.comp continuous_fst)))))
  have hcVal_nonneg : ∀ p, 0 ≤ cVal p := fun p => by
    unfold cVal
    have h1 : 0 ≤ (p.2 : ℝ) := p.2.2.1
    have h2 : 0 ≤ 1 - rBox p.1 := by linarith [hrBox_le_one p.1]
    nlinarith
  let yMap : C(Box m × unitInterval, Box m) :=
    ⟨fun p i => ⟨(cVal p / max 1 (rBox p.1 * cVal p)) * (p.1 i : ℝ), by
      have hden : 0 < max 1 (rBox p.1 * cVal p) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_div, abs_of_nonneg (hcVal_nonneg p),
        abs_of_pos hden, div_mul_eq_mul_div, div_le_one hden]
      have h1 : cVal p * |(p.1 i : ℝ)| ≤ rBox p.1 * cVal p := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_le_pB hm (fun j => (p.1 j : ℝ)) i) (hcVal_nonneg p)
      exact le_trans h1 (le_max_right _ _)⟩,
      continuous_pi fun i => Continuous.subtype_mk
        ((hcVal_cont.div (continuous_const.max ((hrBox_cont.comp continuous_fst).mul hcVal_cont))
          (fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))) _⟩
  let bMap : C(Box m × unitInterval, unitInterval) :=
    ⟨fun p => ⟨min 1 ((p.2 : ℝ) * 2 * (1 - rBox p.1)),
      le_min zero_le_one (by
        have h1 : 0 ≤ (p.2 : ℝ) := p.2.2.1
        have h2 : 0 ≤ 1 - rBox p.1 := by linarith [hrBox_le_one p.1]
        nlinarith),
      min_le_left _ _⟩,
      Continuous.subtype_mk
        (continuous_const.min (((continuous_subtype_val.comp continuous_snd).mul continuous_const).mul
          (continuous_const.sub (hrBox_cont.comp continuous_fst)))) _⟩
  let boxToCubeMap : C(Box m, Fin m → unitInterval) :=
    ⟨boxEquivCube m, (boxEquivCube m).continuous_toFun⟩
  let eMap : C(Δ m, Box m) := ⟨e, e.continuous_toFun⟩
  let H_box : C(Box m × unitInterval, X) :=
    K.toContinuousMap.comp (ContinuousMap.prodMk bMap (boxToCubeMap.comp yMap))
  refine ⟨H_box.comp (ContinuousMap.prodMk (eMap.comp ContinuousMap.fst) ContinuousMap.snd),
    ?_, ?_⟩
  · intro p
    let y : Box m := e p.1.1
    let s : unitInterval := p.1.2
    have hy_mem : s = 0 ∨ ∃ i : Fin m, |(y i : ℝ)| = 1 := by
      rcases p.2 with hs | hbd
      · exact Or.inl hs
      · right; exact (simplexEquivBox_boundary_iff hm p.1.1).mpr hbd
    have hb0 : bMap (y, s) = 0 := by
      apply Subtype.ext
      change min 1 ((s : ℝ) * 2 * (1 - rBox y)) = 0
      rcases hy_mem with hs | hbd
      · have hs0 : (s : ℝ) = 0 := congrArg Subtype.val hs
        rw [hs0]; norm_num
      · have hr1 : rBox y = 1 := by
          apply le_antisymm (hrBox_le_one y)
          obtain ⟨i, hi⟩ := hbd
          rw [← hi]; exact abs_le_pB hm (fun j => (y j : ℝ)) i
        rw [hr1]; norm_num
    have hphi_y : phi (yMap (y, s)) = ⟨(y, s), hy_mem⟩ := by
      rcases hy_mem with hs | hbd
      · have hs0 : (s : ℝ) = 0 := congrArg Subtype.val hs
        have hc : cVal (y, s) = 1 / 2 := by simp [cVal, hs0]
        have hrc : rBox y * cVal (y, s) ≤ 1 := by rw [hc]; linarith [hrBox_le_one y]
        have hyMap : ∀ i, (yMap (y, s) i : ℝ) = (1 / 2) * (y i : ℝ) := fun i => by
          change (cVal (y, s) / max 1 (rBox y * cVal (y, s))) * (y i : ℝ) = _
          rw [max_eq_left hrc, div_one, hc]
        have hry' : rBox (yMap (y, s)) = (1 / 2) * rBox y := by
          have : (fun i => (yMap (y, s) i : ℝ)) = (1 / 2 : ℝ) • (fun i => (y i : ℝ)) := by
            ext i; exact hyMap i
          change pB hm _ = _
          rw [this, pB_smul hm (by norm_num)]
        have hry'_le : rBox (yMap (y, s)) ≤ 1 / 2 := by rw [hry']; linarith [hrBox_le_one y]
        apply Subtype.ext; apply Prod.ext
        · ext i
          change (yMap (y, s) i : ℝ) / max (1 / 2) (rBox (yMap (y, s))) = (y i : ℝ)
          rw [max_eq_left hry'_le, hyMap i]; ring
        · apply Subtype.ext
          change max 0 (2 * rBox (yMap (y, s)) - 1) = (s : ℝ)
          rw [hs0, max_eq_left (by linarith)]
      · have hr1 : rBox y = 1 := by
          apply le_antisymm (hrBox_le_one y)
          obtain ⟨i, hi⟩ := hbd
          rw [← hi]; exact abs_le_pB hm (fun j => (y j : ℝ)) i
        have hc : cVal (y, s) = (1 + (s : ℝ)) / 2 := by simp [cVal, hr1]; ring
        have hrc : rBox y * cVal (y, s) ≤ 1 := by rw [hr1, one_mul, hc]; linarith [s.2.2]
        have hyMap : ∀ i, (yMap (y, s) i : ℝ) = ((1 + (s : ℝ)) / 2) * (y i : ℝ) := fun i => by
          change (cVal (y, s) / max 1 (rBox y * cVal (y, s))) * (y i : ℝ) = _
          rw [max_eq_left hrc, div_one, hc]
        have hry' : rBox (yMap (y, s)) = (1 + (s : ℝ)) / 2 := by
          have : (fun i => (yMap (y, s) i : ℝ)) = ((1 + (s : ℝ)) / 2) • (fun i => (y i : ℝ)) := by
            ext i; exact hyMap i
          change pB hm _ = _
          rw [this, pB_smul hm (by linarith [s.2.1])]
          change _ * rBox y = _; rw [hr1, mul_one]
        apply Subtype.ext; apply Prod.ext
        · ext i
          change (yMap (y, s) i : ℝ) / max (1 / 2) (rBox (yMap (y, s))) = (y i : ℝ)
          rw [hry', max_eq_right (by linarith [s.2.1]), hyMap i]
          have hpos : (1 + (s : ℝ)) ≠ 0 := by linarith [s.2.1]
          field_simp [hpos]
        · apply Subtype.ext
          change max 0 (2 * rBox (yMap (y, s)) - 1) = (s : ℝ)
          rw [hry']; have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have hsimp : 2 * ((1 + (s : ℝ)) / 2) - 1 = (s : ℝ) := by ring
          rw [hsimp, max_eq_right hs0]
    change K (bMap (y, s), boxEquivCube m (yMap (y, s))) = g_cup p
    rw [hb0, K.apply_zero]
    change g_box (phi ((boxEquivCube m).symm (boxEquivCube m (yMap (y, s))))) = g_cup p
    rw [Homeomorph.symm_apply_apply, hphi_y]
    change g_cup (toCup ⟨(y, s), hy_mem⟩) = g_cup p
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · exact e.symm_apply_apply p.1.1
    · rfl
  · intro t
    let y : Box m := e t
    change K (bMap (y, 1), boxEquivCube m (yMap (y, 1))) = x₀
    by_cases hr : rBox y ≤ 1 / 2
    · have hb1 : bMap (y, 1) = 1 := by
        apply Subtype.ext
        change min 1 ((1 : ℝ) * 2 * (1 - rBox y)) = 1
        exact min_eq_left (by linarith)
      rw [hb1, K.apply_one]
      rfl
    · push Not at hr
      have hrc : 1 ≤ rBox y * cVal (y, 1) := by
        have hc : cVal (y, 1) = 3 - 2 * rBox y := by simp [cVal]; ring
        rw [hc]
        have h1 : rBox y ≤ 1 := hrBox_le_one y
        nlinarith
      have hy_bd : ∃ i : Fin m, |(yMap (y, 1) i : ℝ)| = 1 := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m))
          (fun j => |(y j : ℝ)|)
        refine ⟨i, ?_⟩
        have hrx : rBox y = |(y i : ℝ)| := hi
        change |(cVal (y, 1) / max 1 (rBox y * cVal (y, 1))) * (y i : ℝ)| = 1
        have hcpos : 0 < cVal (y, 1) := by
          have : cVal (y, 1) = 3 - 2 * rBox y := by simp [cVal]; ring
          linarith [hrBox_le_one y]
        have hrpos : 0 < rBox y := lt_trans (by norm_num) hr
        rw [max_eq_right hrc, abs_mul, abs_div, abs_of_pos hcpos, abs_of_pos (mul_pos hrpos hcpos),
          ← hrx]
        field_simp [ne_of_gt hrpos, ne_of_gt hcpos]
      have hmem : boxEquivCube m (yMap (y, 1)) ∈ Cube.boundary (Fin m) :=
        (boxEquivCube_mem_boundary _).mpr hy_bd
      rw [K.eq_fst _ hmem]
      exact hloop_bd _ hmem

structure DefFamily (X : Type*) [TopologicalSpace X] (x₀ : X) (n : ℕ) (M : ℕ) where
  H : ∀ q ≤ M, C(Δ q, X) → C(Δ q × unitInterval, X)
  at_zero : ∀ q (hq : q ≤ M) (σ : C(Δ q, X)) (t : Δ q), H q hq σ (t, 0) = σ t
  at_one : ∀ q (hq : q ≤ M) (σ : C(Δ q, X)) (t : Δ q), inSkel n t → H q hq σ (t, 1) = x₀
  const_of_skel : ∀ q (hq : q ≤ M) (σ : C(Δ q, X)),
    (∀ t : Δ q, inSkel n t → σ t = x₀) → ∀ t s, H q hq σ (t, s) = σ t
  face_compat : ∀ q (hq : q + 1 ≤ M) (σ : C(Δ (q + 1), X)) (i : Fin (q + 2)) (u : Δ q) (s : unitInterval),
    H (q + 1) hq σ (faceMap i u, s) = H q (Nat.le_of_succ_le hq) (σ.comp (faceMap i)) (u, s)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma exists_defFamily {X : Type*} [TopologicalSpace X] (x₀ : X) (n : ℕ) (hn : 1 ≤ n)
    (hpc : PathConnectedSpace X)
    (hpi : ∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (HomotopyGroup.Pi k X x₀)) :
    ∀ M : ℕ, Nonempty (DefFamily X x₀ n M) := by
  intro M
  induction M with
  | zero =>
    classical
    let H0 : C(Δ 0, X) → C(Δ 0 × unitInterval, X) := fun σ =>
      if h : σ default = x₀ then
        ⟨fun p => σ p.1, σ.continuous.comp continuous_fst⟩
      else
        let γ : Path (σ default) x₀ := hpc.somePath (σ default) x₀
        ⟨fun p => γ p.2, γ.continuous.comp continuous_snd⟩
    refine ⟨⟨fun q hq => by
      obtain rfl : q = 0 := Nat.le_zero.mp hq
      exact H0, ?_, ?_, ?_, ?_⟩⟩
    · intro q hq σ t
      obtain rfl : q = 0 := Nat.le_zero.mp hq
      have ht : t = default := Subsingleton.elim t default
      subst ht
      simp only [H0]
      split_ifs with h
      · rfl
      · exact (hpc.somePath (σ default) x₀).source
    · intro q hq σ t _
      obtain rfl : q = 0 := Nat.le_zero.mp hq
      have ht : t = default := Subsingleton.elim t default
      subst ht
      simp only [H0]
      split_ifs with h
      · exact h
      · exact (hpc.somePath (σ default) x₀).target
    · intro q hq σ hσ t s
      obtain rfl : q = 0 := Nat.le_zero.mp hq
      have ht : t = default := Subsingleton.elim t default
      subst ht
      have h0 : σ default = x₀ := hσ default (inSkel_of_lt hn default)
      simp [H0, h0]
    · intro q hq; omega
  | succ M ih =>
    classical
    obtain ⟨prev⟩ := ih

    have hstep : ∀ σ : C(Δ (M + 1), X),
        ∃ h : C(Δ (M + 1) × unitInterval, X),
          (∀ t, h (t, 0) = σ t) ∧
          (∀ t, inSkel n t → h (t, 1) = x₀) ∧
          ((∀ t, inSkel n t → σ t = x₀) → ∀ t s, h (t, s) = σ t) ∧
          (∀ (i : Fin (M + 2)) (u : Δ M) (s : unitInterval),
            h (faceMap i u, s) = prev.H M le_rfl (σ.comp (faceMap i)) (u, s)) := by
      intro σ
      by_cases hskel : ∀ t : Δ (M + 1), inSkel n t → σ t = x₀
      · refine ⟨⟨fun p => σ p.1, σ.continuous.comp continuous_fst⟩,
          fun _ => rfl, fun t ht => hskel t ht, fun _ _ _ => rfl, ?_⟩
        intro i u s
        symm
        refine prev.const_of_skel M le_rfl (σ.comp (faceMap i)) ?_ u s
        intro w hw
        exact hskel (faceMap i w) ((inSkel_faceMap n i w).mpr hw)
      · let f : Fin (M + 2) → C(Δ M × unitInterval, X) :=
          fun i => prev.H M le_rfl (σ.comp (faceMap i))
        have hf0 : ∀ i u, f i (u, 0) = σ (faceMap i u) :=
          fun i u => prev.at_zero M le_rfl (σ.comp (faceMap i)) u
        have hfface : ∀ i j u v s, faceMap i u = faceMap j v → f i (u, s) = f j (v, s) := by
          have hlt : ∀ {i j : Fin (M + 2)} {u v : Δ M} {s : unitInterval},
              i < j → faceMap i u = faceMap j v → f i (u, s) = f j (v, s) := by
            intro i j u v s hij huv
            cases M with
            | zero =>
              have hi0 : (faceMap i u).1 i = 0 := faceMap_apply_self i u
              have hj0 : (faceMap i u).1 j = 0 := huv ▸ faceMap_apply_self j v
              have hsum : (faceMap i u).1 0 + (faceMap i u).1 1 = 1 := by
                simpa [Fin.sum_univ_two] using (faceMap i u).2.2
              fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> linarith
            | succ m =>
              let j' : Fin (m + 2) := j.pred (Fin.ne_zero_of_lt hij)
              let i' : Fin (m + 2) := i.castPred (Fin.ne_last_of_lt hij)
              have hj'eq : i.succAbove j' = j := by
                simp only [Fin.succAbove, j']
                split_ifs with h
                · exfalso
                  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h
                  have : i.val < j.val := hij
                  omega
                · exact Fin.succ_pred j _
              have hu0 : u j' = 0 := by
                have := congrArg (fun t : Δ (m + 2) => t j) huv
                rw [← hj'eq, faceMap_apply_succAbove, faceMap_apply_self] at this
                exact this
              let w : Δ m := unface j' u hu0
              have huw : u = faceMap j' w := (faceMap_unface j' u hu0).symm
              have hcomp : (faceMap i).comp (faceMap j') = (faceMap j).comp (faceMap i') :=
                faceMap_comp_faceMap hij
              have hvw : v = faceMap i' w := by
                apply faceMap_injective j
                calc faceMap j v = faceMap i u := huv.symm
                  _ = ((faceMap i).comp (faceMap j')) w := by rw [huw]; rfl
                  _ = ((faceMap j).comp (faceMap i')) w := by rw [hcomp]
                  _ = faceMap j (faceMap i' w) := rfl
              rw [huw, hvw]
              dsimp only [f]
              rw [prev.face_compat m le_rfl (σ.comp (faceMap i)) j' w s,
                  prev.face_compat m le_rfl (σ.comp (faceMap j)) i' w s]
              have hσcomp : (σ.comp (faceMap i)).comp (faceMap j') =
                  (σ.comp (faceMap j)).comp (faceMap i') := by
                rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, hcomp]
              rw [hσcomp]
          intro i j u v s huv
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact hlt hij huv
          · rw [faceMap_injective i huv]
          · exact (hlt hji huv.symm).symm
        let g_cup : C(Cup (M + 1), X) := glueCup σ f hf0 hfface
        by_cases hlt_n : M + 1 < n
        · have htop : ∀ (t : Δ (M + 1)) (ht : ∃ i : Fin (M + 2), t i = 0),
              g_cup ⟨(t, 1), Or.inr ht⟩ = x₀ := by
            intro t ⟨i, hi⟩
            let u := unface i t hi
            rw [glueCup_face σ f hf0 hfface ⟨(t, 1), Or.inr ⟨i, hi⟩⟩ i u (faceMap_unface i t hi).symm]
            exact prev.at_one M le_rfl (σ.comp (faceMap i)) u (inSkel_of_lt (by omega) u)
          obtain ⟨h, hh_cup, hh_top⟩ :=
            extend_cup_of_subsingleton (Nat.succ_pos M) (hpi (M + 1) (Nat.succ_le_succ (Nat.zero_le M)) hlt_n) g_cup htop
          refine ⟨h, ?_, ?_, fun h' => (hskel h').elim, ?_⟩
          · intro t
            have := hh_cup ⟨(t, 0), Or.inl rfl⟩
            rwa [glueCup_zero σ f hf0 hfface ⟨(t, 0), Or.inl rfl⟩ rfl] at this
          · intro t _; exact hh_top t
          · intro i u s
            have hi : (faceMap i u) i = 0 := faceMap_apply_self i u
            have := hh_cup ⟨(faceMap i u, s), Or.inr ⟨i, hi⟩⟩
            rwa [glueCup_face σ f hf0 hfface ⟨(faceMap i u, s), Or.inr ⟨i, hi⟩⟩ i u rfl] at this
        · push Not at hlt_n
          let h : C(Δ (M + 1) × unitInterval, X) := g_cup.comp (cupRetract (M + 1))
          refine ⟨h, ?_, ?_, fun h' => (hskel h').elim, ?_⟩
          · intro t
            change g_cup (cupRetract (M + 1) (t, 0)) = σ t
            have hret := cupRetract_eq_self (⟨(t, 0), Or.inl rfl⟩ : Cup (M + 1))
            rw [hret, glueCup_zero σ f hf0 hfface ⟨(t, 0), Or.inl rfl⟩ rfl]
          · intro t ht
            obtain ⟨i, hi⟩ := exists_zero_of_inSkel hlt_n ht
            let u := unface i t hi
            have hu : t = faceMap i u := (faceMap_unface i t hi).symm
            change g_cup (cupRetract (M + 1) (t, 1)) = x₀
            have hret := cupRetract_eq_self (⟨(t, 1), Or.inr ⟨i, hi⟩⟩ : Cup (M + 1))
            rw [hret, glueCup_face σ f hf0 hfface ⟨(t, 1), Or.inr ⟨i, hi⟩⟩ i u hu]
            have hu_skel : inSkel n u := (inSkel_faceMap n i u).mp (hu ▸ ht)
            exact prev.at_one M le_rfl (σ.comp (faceMap i)) u hu_skel
          · intro i u s
            have hi : (faceMap i u) i = 0 := faceMap_apply_self i u
            change g_cup (cupRetract (M + 1) (faceMap i u, s)) = f i (u, s)
            have hret := cupRetract_eq_self (⟨(faceMap i u, s), Or.inr ⟨i, hi⟩⟩ : Cup (M + 1))
            rw [hret, glueCup_face σ f hf0 hfface ⟨(faceMap i u, s), Or.inr ⟨i, hi⟩⟩ i u rfl]
    let Hnew : C(Δ (M + 1), X) → C(Δ (M + 1) × unitInterval, X) :=
      fun σ => Classical.choose (hstep σ)
    have hnew_spec : ∀ σ,
        (∀ t, Hnew σ (t, 0) = σ t) ∧
        (∀ t, inSkel n t → Hnew σ (t, 1) = x₀) ∧
        ((∀ t, inSkel n t → σ t = x₀) → ∀ t s, Hnew σ (t, s) = σ t) ∧
        (∀ (i : Fin (M + 2)) (u : Δ M) (s : unitInterval),
          Hnew σ (faceMap i u, s) = prev.H M le_rfl (σ.comp (faceMap i)) (u, s)) :=
      fun σ => Classical.choose_spec (hstep σ)
    let Htot : ∀ q ≤ M + 1, C(Δ q, X) → C(Δ q × unitInterval, X) := fun q hq =>
      if h : q ≤ M then prev.H q h
      else
        have heq : q = M + 1 := by omega
        heq ▸ Hnew
    refine ⟨⟨Htot, ?_, ?_, ?_, ?_⟩⟩
    · intro q hq σ t
      dsimp only [Htot]
      split_ifs with h
      · exact prev.at_zero q h σ t
      · obtain rfl : q = M + 1 := by omega
        exact (hnew_spec σ).1 t
    · intro q hq σ t ht
      dsimp only [Htot]
      split_ifs with h
      · exact prev.at_one q h σ t ht
      · obtain rfl : q = M + 1 := by omega
        exact (hnew_spec σ).2.1 t ht
    · intro q hq σ hσ t s
      dsimp only [Htot]
      split_ifs with h
      · exact prev.const_of_skel q h σ hσ t s
      · obtain rfl : q = M + 1 := by omega
        exact (hnew_spec σ).2.2.1 hσ t s
    · intro q hq σ i u s
      dsimp only [Htot]
      split_ifs with h1 h2
      · exact prev.face_compat q h1 σ i u s
      · omega
      · obtain rfl : q = M := by omega
        exact (hnew_spec σ).2.2.2 i u s
      · omega

end EilenbergDef

section HomologyBridge

lemma toSSetObjEquiv_delta (X : Type) [TopologicalSpace X] {m : ℕ} (i : Fin (m + 2))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌) :
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m⦌)
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
    (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m + 1⦌) σ).comp (faceMap i) := by
  ext t
  rfl

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma homology_vanishing_bridge
    (X : Type) [TopologicalSpace X] (x₀ : X) (n : ℕ) (hn : 2 ≤ n)
    [Nontrivial (Fin n)]
    (hzero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)))
    (r_n : C(Δ n, X) → C(Δ n, X))
    (Φ : C(Δ n, X) → HomotopyGroup.Pi n X x₀)
    (hmiracle : ∀ τ : C(Δ (n + 1), X),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Additive.ofMul (Φ (r_n (τ.comp (faceMap i)))) = 0)
    (σ_f c_n : C(Δ n, X))
    (hfaces : ∀ (m : ℕ) (hm : m + 1 = n) (i : Fin (m + 2)),
      (σ_f.comp ⟨Equiv.cast (by rw [hm]), by subst hm; exact continuous_id⟩).comp (faceMap i) =
      (c_n.comp ⟨Equiv.cast (by rw [hm]), by subst hm; exact continuous_id⟩).comp (faceMap i)) :
    Additive.ofMul (Φ (r_n σ_f)) - Additive.ofMul (Φ (r_n c_n)) = 0 := by
  let S : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let K : ChainComplex (ModuleCat.{0} ℤ) ℕ := S.chainComplex R
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Additive (HomotopyGroup.Pi n X x₀))
  let toSimp (m : ℕ) (σ : S _⦋m⦌) : C(Δ m, X) :=
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m⦌) σ
  let ψ : K.X n ⟶ A := Sigma.desc fun (σ : S _⦋n⦌) =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Additive (HomotopyGroup.Pi n X x₀))
      (Additive.ofMul (Φ (r_n (toSimp n σ)))))
  have hψ_d : K.d (n + 1) n ≫ ψ = 0 := by
    apply S.chainComplex_hom_ext
    intro τ
    rw [comp_zero, S.ιChainComplex_d_assoc, Preadditive.sum_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, ModuleCat.hom_zero, LinearMap.zero_apply]
    have hterm : ∀ i : Fin (n + 2),
        ((S.ιChainComplex (S.δ i τ) ≫ ψ).hom : ℤ →ₗ[ℤ] _) (1 : ℤ) =
        Additive.ofMul (Φ (r_n ((toSimp (n + 1) τ).comp (faceMap i)))) := by
      intro i
      change ((Sigma.ι (fun _ : S _⦋n⦌ => R) (S.δ i τ) ≫ ψ).hom) 1 = _
      rw [Sigma.ι_desc]
      change (LinearMap.toSpanSingleton ℤ (Additive (HomotopyGroup.Pi n X x₀))
        (Additive.ofMul (Φ (r_n (toSimp n (S.δ i τ)))))) 1 = _
      rw [LinearMap.toSpanSingleton_apply_one]
      change Additive.ofMul (Φ (r_n (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)))) = _
      rw [toSSetObjEquiv_delta]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => congrArg (fun a : Additive (HomotopyGroup.Pi n X x₀) => (-1 : ℤ) ^ i.val • a) (hterm i))
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (hsum.trans (hmiracle (toSimp (n + 1) τ)))
    change ψ.hom ((-1 : ℤ) ^ i.val • ((S.ιChainComplex (S.δ i τ) : R ⟶ K.X n).hom 1)) =
      (-1 : ℤ) ^ i.val • (S.ιChainComplex (S.δ i τ) ≫ ψ).hom 1
    rw [map_zsmul]
    rfl
  let s_f : S _⦋n⦌ := (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm σ_f
  let s_c : S _⦋n⦌ := (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm c_n
  let z : R ⟶ K.X n := S.ιChainComplex s_f - S.ιChainComplex s_c
  have hz_d : z ≫ K.d n (n - 1) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    change (S.ιChainComplex s_f - S.ιChainComplex s_c) ≫ (S.chainComplex R).d (m + 1) m = 0
    simp only [Preadditive.sub_comp, S.ιChainComplex_d, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    apply (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m⦌)).injective
    rw [toSSetObjEquiv_delta, toSSetObjEquiv_delta]
    simp only [s_f, s_c, Equiv.apply_symm_apply]
    ext t
    exact DFunLike.congr_fun (hfaces m rfl i) t
  have hzeroK : IsZero (K.homology n) := hzero
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n by simp)
  have hnext : (ComplexShape.down ℕ).next n = n - 1 :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel n (n - 1) by simp; omega)
  have hcomp : z ≫ ψ = 0 := by
    have h1 : K.liftCycles z (n - 1) hnext hz_d ≫ K.iCycles n = z := K.liftCycles_i _ _ _ _
    have h2 : K.pOpcycles n ≫ K.descOpcycles ψ (n + 1) hprev hψ_d = ψ := K.p_descOpcycles _ _ _ _
    rw [← h1, ← h2, Category.assoc, ← Category.assoc (K.iCycles n), ← K.homology_π_ι,
      Category.assoc, hzeroK.eq_of_tgt (K.homologyπ n) 0, zero_comp, comp_zero]
  have heval := congrArg (fun f : R ⟶ A => f.hom (1 : ℤ)) hcomp
  simp only [z, Preadditive.sub_comp, ModuleCat.hom_sub, LinearMap.sub_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at heval
  have he1 : ((S.ιChainComplex s_f ≫ ψ).hom) (1 : ℤ) = Additive.ofMul (Φ (r_n σ_f)) := by
    change ((Sigma.ι (fun _ : S _⦋n⦌ => R) s_f ≫ ψ).hom) 1 = _
    rw [Sigma.ι_desc]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one, toSimp, s_f, Equiv.apply_symm_apply]
    exact LinearMap.toSpanSingleton_apply_one ℤ _ _
  have he2 : ((S.ιChainComplex s_c ≫ ψ).hom) (1 : ℤ) = Additive.ofMul (Φ (r_n c_n)) := by
    change ((Sigma.ι (fun _ : S _⦋n⦌ => R) s_c ≫ ψ).hom) 1 = _
    rw [Sigma.ι_desc]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one, toSimp, s_c, Equiv.apply_symm_apply]
    exact LinearMap.toSpanSingleton_apply_one ℤ _ _
  rw [he1, he2] at heval
  exact heval

end HomologyBridge

section MiracleLemma

noncomputable def toGenLoop {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    (σ : C(Δ n, X)) (hσ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ t = x₀) :
    GenLoop (Fin n) X x₀ :=
  ⟨σ.comp ⟨(simplexEquivCube hn).symm, (simplexEquivCube hn).continuous_invFun⟩, fun u hu => by
    apply hσ
    rw [← simplexEquivCube_boundary_iff hn]
    simpa using hu⟩

noncomputable def phiOf {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    (σ : C(Δ n, X)) (hσ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ t = x₀) :
    HomotopyGroup.Pi n X x₀ :=
  ⟦toGenLoop hn σ hσ⟧

lemma phiOf_eq_of_homotopy {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    {σ₁ σ₂ : C(Δ n, X)}
    (h₁ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ₁ t = x₀)
    (h₂ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ₂ t = x₀)
    (H : C(unitInterval × Δ n, X))
    (hH0 : ∀ t, H (0, t) = σ₁ t)
    (hH1 : ∀ t, H (1, t) = σ₂ t)
    (hHbd : ∀ s t, (∃ j : Fin (n + 1), t j = 0) → H (s, t) = x₀) :
    phiOf hn σ₁ h₁ = phiOf hn σ₂ h₂ := by
  apply Quotient.sound
  refine ⟨⟨⟨⟨fun p => H (p.1, (simplexEquivCube hn).symm p.2),
    H.continuous.comp (Continuous.prodMk continuous_fst
      ((simplexEquivCube hn).continuous_invFun.comp continuous_snd))⟩,
    fun u => hH0 _, fun u => hH1 _⟩, ?_⟩⟩
  intro s u hu
  have hbd : ∃ j : Fin (n + 1), (simplexEquivCube hn).symm u j = 0 := by
    rw [← simplexEquivCube_boundary_iff hn]
    simpa using hu
  change H (s, (simplexEquivCube hn).symm u) = (toGenLoop hn σ₁ h₁) u
  exact (hHbd s _ hbd).trans ((toGenLoop hn σ₁ h₁).2 u hu).symm

lemma phiOf_const {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    [Nonempty (Fin n)] :
    phiOf hn (ContinuousMap.const (Δ n) x₀) (fun _ _ => rfl) = 1 := by
  rw [HomotopyGroup.one_def]
  apply Quotient.sound
  exact GenLoop.Homotopic.refl _

def minCoord {n : ℕ} (t : Δ n) : ℝ :=
  -(Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -t j))

lemma continuous_minCoord {n : ℕ} : Continuous (minCoord (n := n)) :=
  (continuous_finset_sup' Finset.univ_nonempty fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).neg).neg

lemma minCoord_nonneg {n : ℕ} (t : Δ n) : 0 ≤ minCoord t := by
  unfold minCoord
  have h : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -t j) ≤ 0 := by
    rw [Finset.sup'_le_iff]
    intro j _
    have hj : 0 ≤ t j := t.2.1 j
    linarith
  linarith

lemma minCoord_le {n : ℕ} (t : Δ n) (j : Fin (n + 1)) : minCoord t ≤ t j := by
  unfold minCoord
  have h := Finset.le_sup' (fun i : Fin (n + 1) => -t i) (Finset.mem_univ j)
  linarith

lemma exists_eq_minCoord {n : ℕ} (t : Δ n) : ∃ j : Fin (n + 1), t j = minCoord t := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
    (fun i : Fin (n + 1) => -t i)
  refine ⟨j, ?_⟩
  unfold minCoord
  linarith

lemma minCoord_eq_zero_of_bd {n : ℕ} {t : Δ n} (ht : ∃ j : Fin (n + 1), t j = 0) :
    minCoord t = 0 := by
  obtain ⟨j, hj⟩ := ht
  exact le_antisymm (hj ▸ minCoord_le t j) (minCoord_nonneg t)

noncomputable def hornMap (n : ℕ) : C(Δ n, Δ (n + 1)) :=
  ⟨fun t => ⟨Fin.cases ((n + 1 : ℝ) * minCoord t) (fun j => t j - minCoord t),
    fun j => by
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cases_zero]
        exact mul_nonneg (by positivity) (minCoord_nonneg t)
      · intro i
        simp only [Fin.cases_succ]
        linarith [minCoord_le t i],
    by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have htot : ∑ i : Fin (n + 1), t i = 1 := t.2.2
      linarith⟩,
    Continuous.subtype_mk (continuous_pi fun j => by
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cases_zero]
        exact continuous_const.mul continuous_minCoord
      · intro i
        simp only [Fin.cases_succ]
        exact ((continuous_apply i).comp continuous_subtype_val).sub continuous_minCoord) _⟩

lemma hornMap_eq_faceMap_zero_of_bd {n : ℕ} {t : Δ n} (ht : ∃ j : Fin (n + 1), t j = 0) :
    hornMap n t = faceMap 0 t := by
  have hm0 : minCoord t = 0 := minCoord_eq_zero_of_bd ht
  ext j
  refine Fin.cases ?_ ?_ j
  · change (n + 1 : ℝ) * minCoord t = faceMap 0 t 0
    rw [hm0, mul_zero, faceMap_apply_self]
  · intro i
    change t i - minCoord t = faceMap 0 t i.succ
    rw [hm0, sub_zero]
    have hs : (0 : Fin (n + 2)).succAbove i = i.succ := by
      simp [Fin.succAbove]
    rw [← hs, faceMap_apply_succAbove]

lemma phiOf_faceMap_zero_eq_hornMap {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (hn : 0 < n) (τ : C(Δ (n + 1), X))
    (hτ : ∀ t : Δ (n + 1), inSkel n t → τ t = x₀) :
    phiOf hn (τ.comp (faceMap 0)) (fun t ht => hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))) =
    phiOf hn (τ.comp (hornMap n)) (fun t ht => by
      change τ (hornMap n t) = x₀
      rw [hornMap_eq_faceMap_zero_of_bd ht]
      exact hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))) := by
  let H : C(unitInterval × Δ n, X) :=
    ⟨fun p => τ ⟨(1 - (p.1 : ℝ)) • (faceMap 0 p.2 : Fin (n + 2) → ℝ) +
        (p.1 : ℝ) • (hornMap n p.2 : Fin (n + 2) → ℝ),
      convex_stdSimplex ℝ (Fin (n + 2)) (faceMap 0 p.2).2 (hornMap n p.2).2
        (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩,
      τ.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp ((faceMap 0).continuous.comp continuous_snd))).add
         ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp ((hornMap n).continuous.comp continuous_snd)))) _)⟩
  refine phiOf_eq_of_homotopy hn _ _ H ?_ ?_ ?_
  · intro t
    change τ ⟨_, _⟩ = τ (faceMap 0 t)
    congr 1; ext j
    change (1 - (0 : ℝ)) * faceMap 0 t j + (0 : ℝ) * hornMap n t j = faceMap 0 t j
    ring
  · intro t
    change τ ⟨_, _⟩ = τ (hornMap n t)
    congr 1; ext j
    change (1 - (1 : ℝ)) * faceMap 0 t j + (1 : ℝ) * hornMap n t j = hornMap n t j
    ring
  · intro s t ht
    have hq : hornMap n t = faceMap 0 t := hornMap_eq_faceMap_zero_of_bd ht
    have hpt : (⟨(1 - (s : ℝ)) • (faceMap 0 t : Fin (n + 2) → ℝ) +
        (s : ℝ) • (hornMap n t : Fin (n + 2) → ℝ),
        convex_stdSimplex ℝ (Fin (n + 2)) (faceMap 0 t).2 (hornMap n t).2
          (by linarith [s.2.2]) s.2.1 (by ring)⟩ : Δ (n + 1)) = faceMap 0 t := by
      ext j
      change (1 - (s : ℝ)) * faceMap 0 t j + (s : ℝ) * hornMap n t j = faceMap 0 t j
      rw [hq]; ring
    change τ _ = x₀
    rw [hpt]
    exact hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))

def permSimplex {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Δ n ≃ₜ Δ n where
  toFun t := ⟨fun j => t (π j), fun j => t.2.1 (π j), by
    rw [Equiv.sum_comp π (fun j => t j)]; exact t.2.2⟩
  invFun t := ⟨fun j => t (π.symm j), fun j => t.2.1 (π.symm j), by
    rw [Equiv.sum_comp π.symm (fun j => t j)]; exact t.2.2⟩
  left_inv t := by ext j; change t (π (π.symm j)) = t j; simp
  right_inv t := by ext j; change t (π.symm (π j)) = t j; simp
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun j => (continuous_apply (π j)).comp
      (continuous_subtype_val : Continuous fun t : Δ n => (t : Fin (n + 1) → ℝ))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun j => (continuous_apply (π.symm j)).comp
      (continuous_subtype_val : Continuous fun t : Δ n => (t : Fin (n + 1) → ℝ))) _

def cyclePerm {n : ℕ} : (k : ℕ) → k ≤ n → Equiv.Perm (Fin (n + 1)) :=
  Nat.rec (motive := fun k => k ≤ n → Equiv.Perm (Fin (n + 1)))
    (fun _ => 1)
    (fun k ih hk => ih (Nat.le_of_succ_le hk) *
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩)

lemma cyclePerm_apply {n : ℕ} : ∀ (k : ℕ) (hk : k ≤ n) (j : Fin (n + 1)),
    (cyclePerm k hk j : ℕ) =
      if j.val = k then 0
      else if j.val < k then j.val + 1
      else j.val := by
  intro k
  induction k with
  | zero =>
    intro _ j
    simp only [cyclePerm, Equiv.Perm.coe_one, id_eq, Nat.not_lt_zero, ↓reduceIte]
    split_ifs with h
    · exact h
    · rfl
  | succ k ih =>
    intro hk j
    let a : Fin (n + 1) := ⟨k, by omega⟩
    let b : Fin (n + 1) := ⟨k + 1, by omega⟩
    change (cyclePerm k (Nat.le_of_succ_le hk) (Equiv.swap a b j)).val = _
    by_cases ha : j = a
    · subst j
      rw [Equiv.swap_apply_left, ih]
      dsimp [a, b]
      split_ifs <;> omega
    · by_cases hb : j = b
      · subst j
        rw [Equiv.swap_apply_right, ih]
        dsimp [a, b]
        split_ifs <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb, ih]
        have ha' : j.val ≠ k := fun h => ha (Fin.ext h)
        have hb' : j.val ≠ k + 1 := fun h => hb (Fin.ext h)
        split_ifs <;> omega

noncomputable def bkMap {n : ℕ} (k : Fin (n + 1)) (s : unitInterval) : C(Δ n, Δ n) :=
  ⟨fun u =>
    ⟨fun j => if j = k then ((1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ)) * u k
      else u j + ((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k,
     fun j => by
       have hs0 : 0 ≤ (s : ℝ) := s.2.1
       have hs1 : 0 ≤ 1 - (s : ℝ) := by linarith [s.2.2]
       have hn1 : (0 : ℝ) < n + 1 := by positivity
       dsimp only
       split_ifs
       · exact mul_nonneg (by positivity) (u.2.1 k)
       · exact add_nonneg (u.2.1 j) (mul_nonneg (div_nonneg hs1 (le_of_lt hn1)) (u.2.1 k)),
     by
       have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
       have herase : ∑ j ∈ Finset.univ.erase k,
           (if j = k then ((1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ)) * u k
            else u j + ((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) =
           (∑ j ∈ Finset.univ.erase k, u j) +
           (n : ℝ) * (((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) := by
         calc ∑ j ∈ Finset.univ.erase k, _
             = ∑ j ∈ Finset.univ.erase k, (u j + ((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) :=
               Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
           _ = (∑ j ∈ Finset.univ.erase k, u j) +
               ∑ _j ∈ Finset.univ.erase k, (((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) :=
               Finset.sum_add_distrib
           _ = _ := by
               rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                 Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
       rw [herase]
       have htot : ∑ j : Fin (n + 1), u j = 1 := u.2.2
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
       have hcomb : ((1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ)) * u k +
           (n : ℝ) * (((1 - (s : ℝ)) / (n + 1 : ℝ)) * u k) = u k := by
         field_simp [hn1]; ring
       linarith⟩,
    Continuous.subtype_mk (continuous_pi fun j => by
      split_ifs
      · exact continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)
      · exact ((continuous_apply j).comp continuous_subtype_val).add
          (continuous_const.mul ((continuous_apply k).comp continuous_subtype_val))) _⟩

noncomputable def akMap {n : ℕ} (k : Fin (n + 1)) : C(Δ n, Δ n) :=
  (bkMap k 0).comp ⟨permSimplex (cyclePerm k.val (Nat.le_of_lt_succ k.isLt)),
    (permSimplex _).continuous_toFun⟩

def region {n : ℕ} (k : Fin (n + 1)) : Set (Δ n) :=
  setOf (fun t : Δ n => ∀ j : Fin (n + 1), t k ≤ t j)

lemma hornMap_akMap {n : ℕ} (k : Fin (n + 1)) (u : Δ n) :
    hornMap n (akMap k u) = faceMap k.succ u := by
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
  have hπk : π k = 0 := Fin.ext (by
    rw [cyclePerm_apply]; simp)
  have hcoord_k : akMap k u k = u 0 / (n + 1 : ℝ) := by
    change (if k = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) * u (π k)
      else _) = u 0 / (n + 1 : ℝ)
    rw [if_pos rfl, hπk]
    ring
  have hcoord_ne : ∀ j : Fin (n + 1), j ≠ k →
      akMap k u j = u (π j) + u 0 / (n + 1 : ℝ) := by
    intro j hjk
    change (if j = k then _ else u (π j) + ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * u (π k)) = _
    rw [if_neg hjk, hπk]; ring
  have hmin : minCoord (akMap k u) = u 0 / (n + 1 : ℝ) := by
    apply le_antisymm
    · rw [← hcoord_k]; exact minCoord_le _ k
    · unfold minCoord
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -(akMap k u j)) ≤
          -(u 0 / (n + 1 : ℝ)) := by
        rw [Finset.sup'_le_iff]
        intro j _
        by_cases hjk : j = k
        · rw [hjk, hcoord_k]
        · rw [hcoord_ne j hjk]
          have hu : 0 ≤ u (π j) := u.2.1 (π j)
          linarith only [hu]
      linarith
  ext r
  refine Fin.cases ?_ ?_ r
  · change (n + 1 : ℝ) * minCoord (akMap k u) = faceMap k.succ u 0
    rw [hmin]
    have h0 : (k.succ : Fin (n + 2)).succAbove 0 = 0 := by
      simp [Fin.succAbove]
    rw [← h0, faceMap_apply_succAbove]
    field_simp [hn1]
  · intro j
    change akMap k u j - minCoord (akMap k u) = faceMap k.succ u j.succ
    by_cases hjk : j = k
    · subst hjk
      rw [hcoord_k, hmin, sub_self, faceMap_apply_self]
    · rw [hcoord_ne j hjk, hmin, add_sub_cancel_right]
      have hsucc : k.succ.succAbove (π j) = j.succ := by
        apply Fin.ext
        have hjne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        have hπj := cyclePerm_apply k.val (Nat.le_of_lt_succ k.isLt) j
        change (π j).val = _ at hπj
        rw [if_neg hjne] at hπj
        by_cases hjlt : j.val < k.val
        · rw [if_pos hjlt] at hπj
          rw [Fin.succAbove_of_castSucc_lt _ _ (by
            change (π j).val < k.val + 1
            omega)]
          exact hπj
        · rw [if_neg hjlt] at hπj
          rw [Fin.succAbove_of_le_castSucc _ _ (by
            change k.val + 1 ≤ (π j).val
            omega)]
          exact congrArg (· + 1) hπj
      rw [← hsucc, faceMap_apply_succAbove]

lemma akMap_mem_region {n : ℕ} (k : Fin (n + 1)) (u : Δ n) : akMap k u ∈ region k := by
  change ∀ j : Fin (n + 1), akMap k u k ≤ akMap k u j
  intro j
  let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
  have hπk : π k = 0 := Fin.ext (by rw [cyclePerm_apply]; simp)
  by_cases hjk : j = k
  · rw [hjk]
  · change (if k = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) * u (π k) else _) ≤
      (if j = k then _ else u (π j) + ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * u (π k))
    rw [if_pos rfl, if_neg hjk]
    have hu : 0 ≤ u (π j) := u.2.1 _
    linarith

lemma region_subset_range_bkMap_zero {n : ℕ} (k : Fin (n + 1)) {t : Δ n} (ht : t ∈ region k) :
    ∃ u : Δ n, bkMap k 0 u = t := by
  change ∀ j : Fin (n + 1), t k ≤ t j at ht
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  let u : Δ n := ⟨fun j => if j = k then (n + 1 : ℝ) * t k else t j - t k,
    fun j => by
      dsimp only
      split_ifs
      · exact mul_nonneg (by positivity) (t.2.1 k)
      · linarith [ht j],
    by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
      have herase : ∑ j ∈ Finset.univ.erase k,
          (if j = k then (n + 1 : ℝ) * t k else t j - t k) =
          (∑ j ∈ Finset.univ.erase k, t j) - (n : ℝ) * t k := by
        calc ∑ j ∈ Finset.univ.erase k, _
            = ∑ j ∈ Finset.univ.erase k, (t j - t k) :=
              Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
          _ = (∑ j ∈ Finset.univ.erase k, t j) - ∑ _j ∈ Finset.univ.erase k, t k :=
              Finset.sum_sub_distrib _ _
          _ = _ := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [herase]
      have htot : ∑ j : Fin (n + 1), t j = 1 := t.2.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
      linarith⟩
  refine ⟨u, ?_⟩
  ext j
  change (if j = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) * u k
    else u j + ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * u k) = t j
  have huk : u k = (n + 1 : ℝ) * t k := by change (if k = k then _ else _) = _; rw [if_pos rfl]
  split_ifs with hjk
  · subst hjk
    rw [huk]; field_simp [hn1]; ring
  · have huj : u j = t j - t k := by change (if j = k then _ else _) = _; rw [if_neg hjk]
    rw [huj, huk]; field_simp [hn1]; ring

noncomputable def cutLeft {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (i : Fin n) (h : GenLoop (Fin n) X x₀) (c : ℝ)
    (hcut : ∀ u, (u i : ℝ) = c → h u = x₀) : GenLoop (Fin n) X x₀ :=
  ⟨⟨fun u => if (u i : ℝ) ≤ c then h u else x₀,
    h.1.continuous.if_le continuous_const
      (continuous_subtype_val.comp (continuous_apply i)) continuous_const hcut⟩,
    fun u hu => by
      change (if (u i : ℝ) ≤ c then h u else x₀) = x₀
      split_ifs
      · exact h.2 u hu
      · rfl⟩

noncomputable def cutRight {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (i : Fin n) (h : GenLoop (Fin n) X x₀) (c : ℝ)
    (hcut : ∀ u, (u i : ℝ) = c → h u = x₀) : GenLoop (Fin n) X x₀ :=
  ⟨⟨fun u => if c ≤ (u i : ℝ) then h u else x₀,
    h.1.continuous.if_le continuous_const
      continuous_const (continuous_subtype_val.comp (continuous_apply i))
      (fun u hu => hcut u hu.symm)⟩,
    fun u hu => by
      change (if c ≤ (u i : ℝ) then h u else x₀) = x₀
      split_ifs
      · exact h.2 u hu
      · rfl⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma split_at_hyperplane {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    (h : GenLoop (Fin n) X x₀) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ u : Fin n → unitInterval, (u ⟨0, by omega⟩ : ℝ) = c → h u = x₀) :
    let i0 : Fin n := ⟨0, by omega⟩
    let hL := cutLeft i0 h c hcut
    let hR := cutRight i0 h c hcut
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    (⟦h⟧ : HomotopyGroup.Pi n X x₀) = @Mul.mul (HomotopyGroup.Pi n X x₀) inferInstance ⟦hL⟧ ⟦hR⟧ := by
  intro i0 hL hR
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn

  let αRaw (t : unitInterval) : ℝ :=
    if (t : ℝ) ≤ 1 / 2 then 2 * c * (t : ℝ) else c + 2 * (1 - c) * ((t : ℝ) - 1 / 2)
  have hα_mem (t : unitInterval) : αRaw t ∈ unitInterval := by
    dsimp only [αRaw]
    split_ifs with ht
    · constructor <;> nlinarith [t.2.1, t.2.2]
    · push Not at ht; constructor <;> nlinarith [t.2.1, t.2.2]
  have hα_cont : Continuous αRaw := by
    dsimp only [αRaw]
    apply Continuous.if _ (continuous_const.mul continuous_subtype_val)
      (continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const)))
    intro t ht
    have heq : (t : ℝ) = 1 / 2 :=
      frontier_le_subset_eq continuous_subtype_val continuous_const ht
    change 2 * c * (t : ℝ) = c + 2 * (1 - c) * ((t : ℝ) - 1 / 2)
    rw [heq]
    ring
  let α : C(unitInterval, unitInterval) := ⟨fun t => ⟨αRaw t, hα_mem t⟩,
    Continuous.subtype_mk hα_cont hα_mem⟩
  have hα0 : α 0 = 0 := Subtype.ext (by dsimp [α, αRaw]; norm_num)
  have hα1 : α 1 = 1 := Subtype.ext (by dsimp [α, αRaw]; split_ifs <;> linarith)

  let hL' : GenLoop (Fin n) X x₀ :=
    ⟨⟨fun u => h (Function.update u i0 ⟨c * (u i0 : ℝ), by nlinarith [(u i0).2.1, (u i0).2.2],
        by nlinarith [(u i0).2.1, (u i0).2.2]⟩),
      h.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i0))) _
        · simp only [Function.update_of_ne hj]; exact continuous_apply j)⟩,
     fun u hu => by
       obtain ⟨j, hj⟩ := hu
       by_cases hji : j = i0
       · subst hji
         rcases hj with h0 | h1
         · apply h.2; refine ⟨i0, Or.inl (Subtype.ext ?_)⟩
           simp [h0]
         · apply hcut
           change (Function.update u i0 _ i0 : ℝ) = c
           simp [h1]
       · apply h.2; refine ⟨j, ?_⟩; simpa [Function.update_of_ne hji] using hj⟩
  let hR' : GenLoop (Fin n) X x₀ :=
    ⟨⟨fun u => h (Function.update u i0 ⟨c + (1 - c) * (u i0 : ℝ),
        by nlinarith [(u i0).2.1, (u i0).2.2], by nlinarith [(u i0).2.1, (u i0).2.2]⟩),
      h.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk (continuous_const.add (continuous_const.mul
            (continuous_subtype_val.comp (continuous_apply i0)))) _
        · simp only [Function.update_of_ne hj]; exact continuous_apply j)⟩,
     fun u hu => by
       obtain ⟨j, hj⟩ := hu
       by_cases hji : j = i0
       · subst hji
         rcases hj with h0 | h1
         · apply hcut
           change (Function.update u i0 _ i0 : ℝ) = c
           simp [h0]
         · apply h.2; refine ⟨i0, Or.inr (Subtype.ext ?_)⟩
           simp [h1]
       · apply h.2; refine ⟨j, ?_⟩; simpa [Function.update_of_ne hji] using hj⟩

  have h1 : (⟦h⟧ : HomotopyGroup.Pi n X x₀) = ⟦GenLoop.transAt i0 hL' hR'⟧ := by
    apply Quotient.sound
    refine ⟨⟨⟨⟨fun p => h (Function.update p.2 i0
        ⟨(1 - (p.1 : ℝ)) * (p.2 i0 : ℝ) + (p.1 : ℝ) * (α (p.2 i0) : ℝ),
          by nlinarith [p.1.2.1, p.1.2.2, (p.2 i0).2.1, (α (p.2 i0)).2.1],
          by nlinarith [p.1.2.1, p.1.2.2, (p.2 i0).2.2, (α (p.2 i0)).2.2]⟩),
      h.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd))).add
             ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp (α.continuous.comp ((continuous_apply i0).comp continuous_snd))))) _
        · simp only [Function.update_of_ne hj]
          exact (continuous_apply j).comp continuous_snd)⟩,
      fun u => by
        change h (Function.update u i0 _) = h u
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp
        · simp [Function.update_of_ne hj],
      fun u => by
        change h (Function.update u i0 _) = GenLoop.transAt i0 hL' hR' u
        rw [GenLoop.transAt, GenLoop.coe_copy]
        split_ifs with hle
        · change h _ = h _
          congr 1; funext j
          by_cases hj : j = i0
          · subst hj; apply Subtype.ext
            simp only [Function.update_self, Set.projIcc]
            have h2t : 2 * (u i0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [(u i0).2.1], by linarith⟩
            change (1 - (1 : ℝ)) * _ + 1 * (if (u i0 : ℝ) ≤ 1 / 2 then 2 * c * (u i0 : ℝ) else _) =
              c * max 0 (min 1 (2 * (u i0 : ℝ)))
            rw [if_pos hle, min_eq_right h2t.2, max_eq_right h2t.1]; ring
          · simp [Function.update_of_ne hj]
        · push Not at hle
          change h _ = h _
          congr 1; funext j
          by_cases hj : j = i0
          · subst hj; apply Subtype.ext
            simp only [Function.update_self, Set.projIcc]
            have h2t : 2 * (u i0 : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [(u i0).2.2]⟩
            change (1 - (1 : ℝ)) * _ + 1 * (if (u i0 : ℝ) ≤ 1 / 2 then _ else c + 2 * (1 - c) * ((u i0 : ℝ) - 1 / 2)) =
              c + (1 - c) * max 0 (min 1 (2 * (u i0 : ℝ) - 1))
            rw [if_neg (not_le.mpr hle), min_eq_right h2t.2, max_eq_right h2t.1]; ring
          · simp [Function.update_of_ne hj]⟩, ?_⟩⟩
    intro s u hu
    obtain ⟨j, hj⟩ := hu
    change h (Function.update u i0 _) = h u
    refine Eq.trans ?_ (h.2 u ⟨j, hj⟩).symm
    apply h.2
    refine ⟨j, ?_⟩
    by_cases hji : j = i0
    · subst hji
      rcases hj with h0 | h1
      · left; apply Subtype.ext; simp [h0, hα0]
      · right; apply Subtype.ext; simp [h1, hα1]
    · simpa [Function.update_of_ne hji] using hj

  have h2 : (⟦hL⟧ : HomotopyGroup.Pi n X x₀) = ⟦hL'⟧ := by
    apply Quotient.sound
    refine ⟨⟨⟨⟨fun p => hL (Function.update p.2 i0
        ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * c) * (p.2 i0 : ℝ),
          by exact mul_nonneg (by nlinarith [p.1.2.1, p.1.2.2]) (p.2 i0).2.1,
          by
            have hc : (1 - (p.1 : ℝ)) + (p.1 : ℝ) * c ≤ 1 := by nlinarith [p.1.2.1]
            exact mul_le_one₀ hc (p.2 i0).2.1 (p.2 i0).2.2⟩),
      hL.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
              (continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd))) _
        · simp only [Function.update_of_ne hj]
          exact (continuous_apply j).comp continuous_snd)⟩,
      fun u => by
        change hL (Function.update u i0 _) = hL u
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp
        · simp [Function.update_of_ne hj],
      fun u => by
        have hle : ((1 - (1 : ℝ)) + 1 * c) * (u i0 : ℝ) ≤ c := by nlinarith [(u i0).2.2]
        change (if ((1 - (1 : ℝ)) + 1 * c) * (u i0 : ℝ) ≤ c then _ else _) = hL' u
        rw [if_pos hle]
        change h _ = h _
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp
        · simp [Function.update_of_ne hj]⟩, ?_⟩⟩
    intro s u hu
    obtain ⟨j, hj⟩ := hu
    by_cases hji : j = i0
    · subst hji
      rcases hj with h0 | h1
      · change hL (Function.update u i0 _) = hL u
        refine Eq.trans ?_ (hL.2 u ⟨i0, Or.inl h0⟩).symm
        apply hL.2
        exact ⟨i0, Or.inl (Subtype.ext (by simp [h0]))⟩
      · have hge : c ≤ ((1 - (s : ℝ)) + (s : ℝ) * c) * (u i0 : ℝ) := by
          have : (u i0 : ℝ) = 1 := congrArg Subtype.val h1
          rw [this]; nlinarith [s.2.1, s.2.2]
        change (if ((1 - (s : ℝ)) + (s : ℝ) * c) * (u i0 : ℝ) ≤ c then _ else x₀) = hL u
        refine Eq.trans ?_ (hL.2 u ⟨i0, Or.inr h1⟩).symm
        split_ifs with hle
        · apply hcut
          change (Function.update u i0 _ i0 : ℝ) = c
          rw [Function.update_self]
          exact le_antisymm hle hge
        · rfl
    · change hL (Function.update u i0 _) = hL u
      refine Eq.trans ?_ (hL.2 u ⟨j, hj⟩).symm
      apply hL.2
      exact ⟨j, by simpa [Function.update_of_ne hji] using hj⟩

  have h3 : (⟦hR⟧ : HomotopyGroup.Pi n X x₀) = ⟦hR'⟧ := by
    apply Quotient.sound
    refine ⟨⟨⟨⟨fun p => hR (Function.update p.2 i0
        ⟨1 - ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (1 - c)) * (1 - (p.2 i0 : ℝ)),
          by
            have hc : (1 - (p.1 : ℝ)) + (p.1 : ℝ) * (1 - c) ≤ 1 := by nlinarith [p.1.2.1]
            exact sub_nonneg.mpr (mul_le_one₀ hc (by linarith [(p.2 i0).2.2]) (by linarith [(p.2 i0).2.1])),
          by
            have hp : 0 ≤ ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (1 - c)) *
                (1 - (p.2 i0 : ℝ)) := mul_nonneg (by nlinarith [p.1.2.1, p.1.2.2])
                  (by linarith [(p.2 i0).2.2])
            linarith⟩),
      hR.1.continuous.comp (continuous_pi fun j => by
        by_cases hj : j = i0
        · subst hj
          simp only [Function.update_self]
          exact Continuous.subtype_mk
            (continuous_const.sub (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
              (continuous_const.sub (continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd))))) _
        · simp only [Function.update_of_ne hj]
          exact (continuous_apply j).comp continuous_snd)⟩,
      fun u => by
        change hR (Function.update u i0 _) = hR u
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp
        · simp [Function.update_of_ne hj],
      fun u => by
        have hge : c ≤ 1 - ((1 - (1 : ℝ)) + 1 * (1 - c)) * (1 - (u i0 : ℝ)) := by
          nlinarith [(u i0).2.1]
        change (if c ≤ 1 - ((1 - (1 : ℝ)) + 1 * (1 - c)) * (1 - (u i0 : ℝ)) then _ else _) = hR' u
        rw [if_pos hge]
        change h _ = h _
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; apply Subtype.ext; simp; ring
        · simp [Function.update_of_ne hj]⟩, ?_⟩⟩
    intro s u hu
    obtain ⟨j, hj⟩ := hu
    by_cases hji : j = i0
    · subst hji
      rcases hj with h0 | h1
      · have hle : 1 - ((1 - (s : ℝ)) + (s : ℝ) * (1 - c)) * (1 - (u i0 : ℝ)) ≤ c := by
          have : (u i0 : ℝ) = 0 := congrArg Subtype.val h0
          rw [this]; nlinarith [s.2.1, s.2.2]
        change (if c ≤ 1 - ((1 - (s : ℝ)) + (s : ℝ) * (1 - c)) * (1 - (u i0 : ℝ)) then _ else x₀) = hR u
        refine Eq.trans ?_ (hR.2 u ⟨i0, Or.inl h0⟩).symm
        split_ifs with hge
        · apply hcut
          change (Function.update u i0 _ i0 : ℝ) = c
          rw [Function.update_self]
          exact le_antisymm hle hge
        · rfl
      · change hR (Function.update u i0 _) = hR u
        refine Eq.trans ?_ (hR.2 u ⟨i0, Or.inr h1⟩).symm
        apply hR.2
        exact ⟨i0, Or.inr (Subtype.ext (by simp [h1]))⟩
    · change hR (Function.update u i0 _) = hR u
      refine Eq.trans ?_ (hR.2 u ⟨j, hj⟩).symm
      apply hR.2
      exact ⟨j, by simpa [Function.update_of_ne hji] using hj⟩
  rw [h1, h2, h3]
  exact (HomotopyGroup.mul_spec (N := Fin n) (X := X) (x := x₀)
    (i := i0) (p := hR') (q := hL')).symm.trans
      (@mul_comm (HomotopyGroup.Pi n X x₀) inferInstance ⟦hR'⟧ ⟦hL'⟧)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma prod_of_disjoint_slabs {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b : ι → ℝ)
    (hab : ∀ k ∈ S, 0 < a k ∧ a k < b k ∧ b k < 1)
    (hdisj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → b k₁ < a k₂ ∨ b k₂ < a k₁)
    (h : GenLoop (Fin n) X x₀)
    (hsupp : ∀ u : Fin n → unitInterval,
      (∀ k ∈ S, ¬ (a k < (u ⟨0, by omega⟩ : ℝ) ∧ (u ⟨0, by omega⟩ : ℝ) < b k)) → h u = x₀)
    (hk : ι → GenLoop (Fin n) X x₀)
    (hhk : ∀ k ∈ S, ∀ u : Fin n → unitInterval,
      hk k u = if a k ≤ (u ⟨0, by omega⟩ : ℝ) ∧ (u ⟨0, by omega⟩ : ℝ) ≤ b k then h u else x₀) :
    (⟦h⟧ : HomotopyGroup.Pi n X x₀) = (∏ k ∈ S, (⟦hk k⟧ : HomotopyGroup.Pi n X x₀) : HomotopyGroup.Pi n X x₀) := by
  induction S using Finset.strongInduction generalizing h with
  | H S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨k₀, hk₀S, hk₀min⟩ := Finset.exists_min_image S a hS
      let i0 : Fin n := ⟨0, by omega⟩
      have hab0 := hab k₀ hk₀S
      have hlt_rest : ∀ k ∈ S.erase k₀, b k₀ < a k := by
        intro k hk'
        have hkS := Finset.mem_of_mem_erase hk'
        have hne := Finset.ne_of_mem_erase hk'
        rcases hdisj k₀ hk₀S k hkS hne.symm with h1 | h2
        · exact h1
        · exfalso
          have ha_le : a k₀ ≤ a k := hk₀min k hkS
          have habk := hab k hkS
          linarith
      have hcut : ∀ u : Fin n → unitInterval, (u i0 : ℝ) = b k₀ → h u = x₀ := by
        intro u hu
        apply hsupp u
        rintro k hkS ⟨ha1, hb1⟩
        by_cases hkk : k = k₀
        · subst hkk; exact (ne_of_lt hb1) hu
        · have := hlt_rest k (Finset.mem_erase.mpr ⟨hkk, hkS⟩)
          linarith
      have hsplit := split_at_hyperplane hn h (lt_trans hab0.1 hab0.2.1) hab0.2.2 hcut

      let hL := cutLeft i0 h (b k₀) hcut
      let hR := cutRight i0 h (b k₀) hcut
      change (⟦h⟧ : HomotopyGroup.Pi n X x₀) = @Mul.mul (HomotopyGroup.Pi n X x₀) inferInstance ⟦hL⟧ ⟦hR⟧ at hsplit
      have hhL : hL = hk k₀ := by
        ext u
        rw [hhk k₀ hk₀S u]
        change (if (u i0 : ℝ) ≤ b k₀ then h u else x₀) =
          if a k₀ ≤ (u i0 : ℝ) ∧ (u i0 : ℝ) ≤ b k₀ then h u else x₀
        split_ifs with h1 h2 h3
        · rfl
        · push Not at h2
          apply hsupp u
          rintro k hkS ⟨ha1, hb1⟩
          by_cases hkk : k = k₀
          · subst hkk
            exact (not_lt_of_ge h1) (h2 (le_of_lt ha1))
          · have := hlt_rest k (Finset.mem_erase.mpr ⟨hkk, hkS⟩)
            linarith
        · exact (h1 h3.2).elim
        · rfl
      have hR_eq : (⟦hR⟧ : HomotopyGroup.Pi n X x₀) =
          (∏ k ∈ S.erase k₀, (⟦hk k⟧ : HomotopyGroup.Pi n X x₀) : HomotopyGroup.Pi n X x₀) := by
        refine ih (S.erase k₀) (Finset.erase_ssubset hk₀S)
          (fun k hk' => hab k (Finset.mem_of_mem_erase hk'))
          (fun k₁ hk₁ k₂ hk₂ => hdisj k₁ (Finset.mem_of_mem_erase hk₁) k₂ (Finset.mem_of_mem_erase hk₂))
          hR ?_ ?_
        · intro u hu
          change (if b k₀ ≤ (u i0 : ℝ) then h u else x₀) = x₀
          split_ifs with hge
          · apply hsupp u
            rintro k hkS ⟨ha1, hb1⟩
            by_cases hkk : k = k₀
            · subst hkk; linarith
            · exact hu k (Finset.mem_erase.mpr ⟨hkk, hkS⟩) ⟨ha1, hb1⟩
          · rfl
        · intro k hk' u
          rw [hhk k (Finset.mem_of_mem_erase hk') u]
          have hbk := hlt_rest k hk'
          change (if a k ≤ (u i0 : ℝ) ∧ (u i0 : ℝ) ≤ b k then h u else x₀) =
            if a k ≤ (u i0 : ℝ) ∧ (u i0 : ℝ) ≤ b k then
              (if b k₀ ≤ (u i0 : ℝ) then h u else x₀) else x₀
          split_ifs with h1 h2
          · rfl
          · exfalso; linarith [h1.1]
          · rfl
      rw [hsplit, hhL, hR_eq, ← Finset.mul_prod_erase (M := HomotopyGroup.Pi n X x₀) S (fun k => ⟦hk k⟧) hk₀S] <;> rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have hempty : (∏ k ∈ (∅ : Finset ι), (⟦hk k⟧ : HomotopyGroup.Pi n X x₀) :
          HomotopyGroup.Pi n X x₀) = 1 := Finset.prod_empty
      rw [hempty, HomotopyGroup.one_def]
      have heq : h = GenLoop.const := by
        ext u; exact hsupp u (fun _ hk => (Finset.notMem_empty _ hk).elim)
      rw [heq]

noncomputable def expandSimplex {n : ℕ} (p : Δ n) (hp : ∀ j : Fin (n + 1), 0 < p j)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) : C(unitInterval × Δ n, Δ n) :=
  let M : Δ n → ℝ := fun t =>
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => 1 - t j / p j)
  let alpha : unitInterval → ℝ := fun s => 1 + (s : ℝ) * (1 / lam - 1)
  let sc : unitInterval × Δ n → ℝ := fun q => alpha q.1 / max 1 (alpha q.1 * M q.2)
  ⟨fun q =>
    ⟨fun j => p j + sc q * (q.2 j - p j),
      fun j => by
        have h1 : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
        have halpha1 : 1 ≤ alpha q.1 := by dsimp only [alpha]; nlinarith [q.1.2.1]
        have hden : 0 < max 1 (alpha q.1 * M q.2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hscM : sc q * M q.2 ≤ 1 := by
          dsimp only [sc]
          rw [div_mul_eq_mul_div, div_le_one hden]
          exact le_max_right _ _
        have hsc0 : 0 ≤ sc q := div_nonneg (by linarith) (le_of_lt hden)
        have hj : 1 - q.2 j / p j ≤ M q.2 :=
          Finset.le_sup' (fun i : Fin (n + 1) => 1 - q.2 i / p i) (Finset.mem_univ j)
        have hcalc : p j + sc q * (q.2 j - p j) = p j * (1 - sc q * (1 - q.2 j / p j)) := by
          have hpj : p j ≠ 0 := ne_of_gt (hp j)
          field_simp [hpj]; ring
        dsimp only
        rw [hcalc]
        exact mul_nonneg (le_of_lt (hp j)) (by nlinarith),
      by
        have hsum : ∑ j : Fin (n + 1), (p j + sc q * (q.2 j - p j)) =
            (∑ j : Fin (n + 1), p j) + sc q * ((∑ j : Fin (n + 1), q.2 j) - ∑ j : Fin (n + 1), p j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hp1 : ∑ j : Fin (n + 1), p j = 1 := p.2.2
        have hq1 : ∑ j : Fin (n + 1), q.2 j = 1 := q.2.2.2
        rw [hsum, hp1, hq1, sub_self, mul_zero, add_zero]⟩,
    by
      have hM_cont : Continuous M :=
        continuous_finset_sup' Finset.univ_nonempty fun j _ =>
          continuous_const.sub (((continuous_apply j).comp
            (continuous_subtype_val : Continuous fun t : Δ n => (t : Fin (n + 1) → ℝ))).div_const (p j))
      have halpha_cont : Continuous alpha :=
        continuous_const.add (continuous_subtype_val.mul continuous_const)
      have hsc_cont : Continuous sc :=
        (halpha_cont.comp continuous_fst).div
          (continuous_const.max ((halpha_cont.comp continuous_fst).mul (hM_cont.comp continuous_snd)))
          (fun q => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
      exact Continuous.subtype_mk (continuous_pi fun j =>
        continuous_const.add (hsc_cont.mul
          (((continuous_apply j).comp
            ((continuous_subtype_val : Continuous fun t : Δ n => (t : Fin (n + 1) → ℝ)).comp continuous_snd)).sub
            continuous_const))) _⟩

lemma expandSimplex_zero {n : ℕ} (p : Δ n) (hp : ∀ j : Fin (n + 1), 0 < p j)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (t : Δ n) :
    expandSimplex p hp lam hlam0 hlam1 (0, t) = t := by
  ext j
  change p j + ((1 + (0 : ℝ) * (1 / lam - 1)) /
    max 1 ((1 + (0 : ℝ) * (1 / lam - 1)) *
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i))) * (t j - p j) = t j
  have hle : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i) ≤ 1 := by
    rw [Finset.sup'_le_iff]; intro i _
    have hti : 0 ≤ t i := t.2.1 i
    have := div_nonneg hti (le_of_lt (hp i)); linarith
  simp only [zero_mul, add_zero, one_mul, max_eq_left hle, div_one]
  ring

lemma expandSimplex_bd {n : ℕ} (p : Δ n) (hp : ∀ j : Fin (n + 1), 0 < p j)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (s : unitInterval) {t : Δ n}
    (ht : ∃ j : Fin (n + 1), t j = 0) :
    expandSimplex p hp lam hlam0 hlam1 (s, t) = t := by
  have hM1 : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i) = 1 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _
      have hti : 0 ≤ t i := t.2.1 i
      have := div_nonneg hti (le_of_lt (hp i)); linarith
    · obtain ⟨j, hj⟩ := ht
      calc (1 : ℝ) = 1 - t j / p j := by rw [hj, zero_div, sub_zero]
        _ ≤ _ := Finset.le_sup' (fun i : Fin (n + 1) => 1 - t i / p i) (Finset.mem_univ j)
  have h1 : 1 ≤ 1 + (s : ℝ) * (1 / lam - 1) := by
    have : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
    nlinarith [s.2.1]
  ext j
  change p j + ((1 + (s : ℝ) * (1 / lam - 1)) /
    max 1 ((1 + (s : ℝ) * (1 / lam - 1)) *
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i))) * (t j - p j) = t j
  rw [hM1, mul_one, max_eq_right h1, div_self (by linarith), one_mul]
  ring

lemma expandSimplex_one_bd_of_dist_ge {n : ℕ} (p : Δ n) (hp : ∀ j : Fin (n + 1), 0 < p j)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {t : Δ n} (hdist : lam ≤ dist t p) :
    ∃ j : Fin (n + 1), expandSimplex p hp lam hlam0 hlam1 (1, t) j = 0 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => 1 - t i / p i)
  have hM_ge : lam ≤ M := by
    by_contra hlt
    push Not at hlt
    have hM_nonneg : 0 ≤ M := by
      by_contra h
      push Not at h
      have h1 : ∀ j : Fin (n + 1), p j < t j := fun j => by
        have hj : 1 - t j / p j < 0 :=
          lt_of_le_of_lt (Finset.le_sup' (fun i => 1 - t i / p i) (Finset.mem_univ j)) h
        exact (one_lt_div (hp j)).mp (by linarith)
      have hsum : ∑ j : Fin (n + 1), p j < ∑ j : Fin (n + 1), t j :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h1 j
      have hp1 : ∑ j : Fin (n + 1), p j = 1 := p.2.2
      have ht1 : ∑ j : Fin (n + 1), t j = 1 := t.2.2
      rw [hp1, ht1] at hsum; exact lt_irrefl 1 hsum
    have hdist_le : dist t p ≤ M := by
      change dist (t : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ) ≤ M
      rw [dist_pi_le_iff hM_nonneg]
      intro j
      rw [Real.dist_eq, abs_le]
      have hsub : ∀ i : Fin (n + 1), p i - t i ≤ p i * M := fun i => by
        have hi : 1 - t i / p i ≤ M :=
          Finset.le_sup' (fun r => 1 - t r / p r) (Finset.mem_univ i)
        have hpi : 0 < p i := hp i
        have := (mul_le_mul_of_nonneg_left hi (le_of_lt hpi))
        have hmul : p i * (1 - t i / p i) = p i - t i := by field_simp [ne_of_gt hpi]
        linarith
      constructor
      · have hpj : p j ≤ 1 := by
          have hp1 : ∑ i : Fin (n + 1), p i = 1 := p.2.2
          rw [← hp1]; exact Finset.single_le_sum (fun i _ => p.2.1 i) (Finset.mem_univ j)
        nlinarith [hsub j]
      · have htot : t j - p j = ∑ i ∈ Finset.univ.erase j, (p i - t i) := by
          have ht : ∑ i : Fin (n + 1), t i = 1 := t.2.2
          have hp2 : ∑ i : Fin (n + 1), p i = 1 := p.2.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at ht hp2
          rw [Finset.sum_sub_distrib]
          linarith
        rw [htot]
        calc ∑ i ∈ Finset.univ.erase j, (p i - t i)
            ≤ ∑ i ∈ Finset.univ.erase j, (p i * M) := Finset.sum_le_sum fun i _ => hsub i
          _ = (∑ i ∈ Finset.univ.erase j, p i) * M := by rw [← Finset.sum_mul]
          _ ≤ 1 * M := by
              have hle1 : ∑ i ∈ Finset.univ.erase j, p i ≤ 1 := by
                have hp1 : ∑ i : Fin (n + 1), p i = 1 := p.2.2
                rw [← hp1]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
                  (fun i _ _ => p.2.1 i)
              exact mul_le_mul_of_nonneg_right hle1 hM_nonneg
          _ = M := one_mul M
    linarith
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
    (fun i : Fin (n + 1) => 1 - t i / p i)
  refine ⟨j, ?_⟩
  change p j + ((1 + (1 : ℝ) * (1 / lam - 1)) /
    max 1 ((1 + (1 : ℝ) * (1 / lam - 1)) * M)) * (t j - p j) = 0
  have halpha : 1 + (1 : ℝ) * (1 / lam - 1) = 1 / lam := by ring
  rw [halpha]
  have hge1 : 1 ≤ (1 / lam) * M := by
    rw [one_div_mul_eq_div, one_le_div hlam0]; exact hM_ge
  rw [max_eq_right hge1]
  have hMpos : 0 < M := lt_of_lt_of_le hlam0 hM_ge
  have hpj : p j ≠ 0 := ne_of_gt (hp j)
  have hMj : M = 1 - t j / p j := hj
  rw [hMj] at hMpos ⊢
  have hd : p j - t j ≠ 0 := by
    intro heq
    have htj : t j = p j := by linarith
    rw [htj, div_self hpj, sub_self] at hMpos
    exact (lt_irrefl _ hMpos)
  field_simp [ne_of_gt hlam0, ne_of_gt hMpos, hpj, hd]
  <;> ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma phiOf_bkMap_zero {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 0 < n)
    (k : Fin (n + 1)) (f : C(Δ n, X))
    (hf : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f t = x₀)
    (g : C(Δ n, X))
    (hg_in : ∀ u : Δ n, g (bkMap k 0 u) = f u)
    (hg_out : ∀ t : Δ n, t ∉ region k → g t = x₀)
    (hg_bd : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → g t = x₀) :
    phiOf hn g hg_bd = phiOf hn f hf := by
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  let alpha (s : unitInterval) : ℝ := (1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ)
  let beta (s : unitInterval) : ℝ := (1 - (s : ℝ)) / (n + 1 : ℝ)
  have halpha_pos : ∀ s : unitInterval, 0 < alpha s := fun s => by
    have h1 : (1 - (s : ℝ)) / (n + 1 : ℝ) + (s : ℝ) = (1 + (n : ℝ) * (s : ℝ)) / (n + 1 : ℝ) := by
      field_simp [ne_of_gt hn1_pos]; ring
    dsimp only [alpha]; rw [h1]
    exact div_pos (by nlinarith [s.2.1]) hn1_pos
  have halpha_cont : Continuous alpha :=
    ((continuous_const.sub continuous_subtype_val).div_const _).add continuous_subtype_val
  have hbeta_cont : Continuous beta :=
    (continuous_const.sub continuous_subtype_val).div_const _
  let uRaw (p : unitInterval × Δ n) (j : Fin (n + 1)) : ℝ :=
    if j = k then p.2 k / alpha p.1 else p.2 j - beta p.1 * (p.2 k / alpha p.1)
  have huRaw_cont : ∀ j, Continuous (fun p => uRaw p j) := fun j => by
    dsimp only [uRaw]
    split_ifs
    · exact ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).div
        (halpha_cont.comp continuous_fst) (fun p => ne_of_gt (halpha_pos p.1))
    · exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).sub
        ((hbeta_cont.comp continuous_fst).mul
          (((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).div
            (halpha_cont.comp continuous_fst) (fun p => ne_of_gt (halpha_pos p.1))))
  have huRaw_sum : ∀ p : unitInterval × Δ n, ∑ j : Fin (n + 1), uRaw p j = 1 := fun p => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hk : uRaw p k = p.2 k / alpha p.1 := if_pos rfl
    have herase : ∑ j ∈ Finset.univ.erase k, uRaw p j =
        (∑ j ∈ Finset.univ.erase k, p.2 j) - (n : ℝ) * (beta p.1 * (p.2 k / alpha p.1)) := by
      calc ∑ j ∈ Finset.univ.erase k, uRaw p j
          = ∑ j ∈ Finset.univ.erase k, (p.2 j - beta p.1 * (p.2 k / alpha p.1)) :=
            Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
        _ = (∑ j ∈ Finset.univ.erase k, p.2 j) -
            ∑ _j ∈ Finset.univ.erase k, (beta p.1 * (p.2 k / alpha p.1)) :=
            Finset.sum_sub_distrib _ _
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hk, herase]
    have htot : ∑ j : Fin (n + 1), p.2 j = 1 := p.2.2.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
    have halp_eq : 1 - (n : ℝ) * beta p.1 = alpha p.1 := by
      dsimp only [alpha, beta]; field_simp [ne_of_gt hn1_pos]; ring
    have hcomb : p.2 k / alpha p.1 - (n : ℝ) * (beta p.1 * (p.2 k / alpha p.1)) = p.2 k := by
      calc p.2 k / alpha p.1 - (n : ℝ) * (beta p.1 * (p.2 k / alpha p.1))
          = (1 - (n : ℝ) * beta p.1) * (p.2 k / alpha p.1) := by ring
        _ = alpha p.1 * (p.2 k / alpha p.1) := by rw [halp_eq]
        _ = p.2 k := mul_div_cancel₀ _ (ne_of_gt (halpha_pos p.1))
    linarith
  classical
  let Hfun : unitInterval × Δ n → X := fun p =>
    if h : ∀ j : Fin (n + 1), 0 ≤ uRaw p j then
      f ⟨uRaw p, h, huRaw_sum p⟩
    else x₀
  have hH_cont : Continuous Hfun := by
    let D : Set (unitInterval × Δ n) := {p | ∀ j : Fin (n + 1), 0 ≤ uRaw p j}
    let E : Set (unitInterval × Δ n) := {p | ∃ j : Fin (n + 1), uRaw p j ≤ 0}
    refine continuous_of_closed_cover (A := fun b : Bool => if b then D else E) ?_ ?_ ?_
    · rintro (_ | _)
      · have hE : E = ⋃ j : Fin (n + 1), {p | uRaw p j ≤ 0} := by ext p; simp [E]
        rw [hE]
        exact isClosed_iUnion_of_finite fun j => isClosed_le (huRaw_cont j) continuous_const
      · have hD : D = ⋂ j : Fin (n + 1), {p | 0 ≤ uRaw p j} := by ext p; simp [D]
        rw [hD]
        exact isClosed_iInter fun j => isClosed_le continuous_const (huRaw_cont j)
    · ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases h : ∀ j, 0 ≤ uRaw p j
      · exact ⟨true, h⟩
      · push Not at h
        obtain ⟨j, hj⟩ := h
        exact ⟨false, ⟨j, le_of_lt hj⟩⟩
    · rintro (_ | _)
      · change ContinuousOn Hfun E
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : E.domRestrict Hfun = fun _ => x₀ := by
          ext p
          dsimp [Set.domRestrict, Hfun]
          split_ifs with h
          · obtain ⟨j, hj⟩ := p.2
            exact hf ⟨uRaw p.1, h, huRaw_sum p.1⟩ ⟨j, le_antisymm hj (h j)⟩
          · rfl
        rw [heq]; exact continuous_const
      · change ContinuousOn Hfun D
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : D.domRestrict Hfun = fun p => f ⟨uRaw p.1, p.2, huRaw_sum p.1⟩ := by
          ext p; dsimp [Set.domRestrict, Hfun]; exact dif_pos p.2
        rw [heq]
        exact f.continuous.comp (Continuous.subtype_mk
          (continuous_pi fun j => (huRaw_cont j).comp continuous_subtype_val) _)
  refine phiOf_eq_of_homotopy hn hg_bd hf ⟨Hfun, hH_cont⟩ ?_ ?_ ?_
  · intro t
    change Hfun (0, t) = g t
    have h0_iff : (∀ j : Fin (n + 1), 0 ≤ uRaw (0, t) j) ↔ t ∈ region k := by
      have ha0 : alpha 0 = 1 / (n + 1 : ℝ) := by simp [alpha]
      have hb0 : beta 0 = 1 / (n + 1 : ℝ) := by simp [beta]
      constructor
      · intro h j
        by_cases hjk : j = k
        · rw [hjk]
        · have hj := h j
          dsimp only [uRaw] at hj
          rw [if_neg hjk, ha0, hb0] at hj
          have hsimp : (1 / (n + 1 : ℝ)) * (t k / (1 / (n + 1 : ℝ))) = t k := by
            field_simp [ne_of_gt hn1_pos]
          linarith
      · intro ht j
        dsimp only [uRaw]
        split_ifs with hjk
        · rw [ha0]; exact div_nonneg (t.2.1 k) (by positivity)
        · rw [ha0, hb0]
          have hsimp : (1 / (n + 1 : ℝ)) * (t k / (1 / (n + 1 : ℝ))) = t k := by
            field_simp [ne_of_gt hn1_pos]
          linarith [ht j]
    dsimp only [Hfun]
    split_ifs with h
    · have ht : t ∈ region k := h0_iff.mp h
      let u : Δ n := ⟨uRaw (0, t), h, huRaw_sum (0, t)⟩
      have hbu : bkMap k 0 u = t := by
        have ha0 : alpha 0 = 1 / (n + 1 : ℝ) := by simp [alpha]
        have hb0 : beta 0 = 1 / (n + 1 : ℝ) := by simp [beta]
        ext j
        change (if j = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) * u k
          else u j + ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * u k) = t j
        have huk : u k = (n + 1 : ℝ) * t k := by
          change uRaw (0, t) k = _
          dsimp only [uRaw]; rw [if_pos rfl, ha0]
          field_simp [ne_of_gt hn1_pos]
        split_ifs with hjk
        · rw [hjk, huk]; field_simp [ne_of_gt hn1_pos]; ring
        · have huj : u j = t j - t k := by
            change uRaw (0, t) j = _
            dsimp only [uRaw]; rw [if_neg hjk, ha0, hb0]
            field_simp [ne_of_gt hn1_pos]
          rw [huj, huk]; field_simp [ne_of_gt hn1_pos]; ring
      exact (hg_in u).symm.trans (congrArg g hbu)
    · exact (hg_out t (mt h0_iff.mpr h)).symm
  · intro t
    change Hfun (1, t) = f t
    have hu1 : uRaw (1, t) = (t : Fin (n + 1) → ℝ) := by
      have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
      ext j
      dsimp only [uRaw, alpha, beta]
      rw [h1val]
      split_ifs with h
      · subst j; norm_num
      · norm_num
    have h1 : ∀ j, 0 ≤ uRaw (1, t) j := by rw [hu1]; exact t.2.1
    dsimp only [Hfun]
    rw [dif_pos h1]
    congr 1; ext j; exact congrFun hu1 j
  · intro s t ⟨m, hm⟩
    change Hfun (s, t) = x₀
    dsimp only [Hfun]
    split_ifs with h
    · apply hf ⟨uRaw (s, t), h, huRaw_sum (s, t)⟩
      refine ⟨m, ?_⟩
      by_cases hmk : m = k
      · subst hmk
        change uRaw (s, t) m = 0
        dsimp only [uRaw]; rw [if_pos rfl, hm, zero_div]
      · apply le_antisymm _ (h m)
        change uRaw (s, t) m ≤ 0
        dsimp only [uRaw]; rw [if_neg hmk, hm, zero_sub]
        have hb : 0 ≤ beta s := div_nonneg (by linarith [s.2.2]) (le_of_lt hn1_pos)
        have hd : 0 ≤ t k / alpha s := div_nonneg (t.2.1 k) (le_of_lt (halpha_pos s))
        nlinarith
    · rfl

noncomputable def boxRefl {n : ℕ} (j : Fin n) : Box n ≃ₜ Box n where
  toFun x i := if i = j then ⟨-(x i : ℝ), by linarith [(x i).2.2], by linarith [(x i).2.1]⟩ else x i
  invFun x i := if i = j then ⟨-(x i : ℝ), by linarith [(x i).2.2], by linarith [(x i).2.1]⟩ else x i
  left_inv x := by ext i; dsimp; split_ifs <;> simp
  right_inv x := by ext i; dsimp; split_ifs <;> simp
  continuous_toFun := continuous_pi fun i => by
    split_ifs
    · exact Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_apply i)).neg) _
    · exact continuous_apply i
  continuous_invFun := continuous_pi fun i => by
    split_ifs
    · exact Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_apply i)).neg) _
    · exact continuous_apply i

lemma genLoop_boxRefl_eq_symmAt {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (j : Fin n) (h : GenLoop (Fin n) X x₀) :
    (⟨h.1.comp ⟨fun u => boxEquivCube n (boxRefl j ((boxEquivCube n).symm u)),
      (boxEquivCube n).continuous_toFun.comp ((boxRefl j).continuous_toFun.comp
        (boxEquivCube n).continuous_invFun)⟩,
      fun u hu => by
        apply h.2
        change boxEquivCube n (boxRefl j ((boxEquivCube n).symm u)) ∈ Cube.boundary (Fin n)
        rw [boxEquivCube_mem_boundary]
        have hu' : ∃ i : Fin n, |(((boxEquivCube n).symm u) i : ℝ)| = 1 := by
          rw [← boxEquivCube_mem_boundary]; simpa using hu
        obtain ⟨i, hi⟩ := hu'
        refine ⟨i, ?_⟩
        dsimp [boxRefl]
        split_ifs
        · simpa [abs_neg] using hi
        · exact hi⟩ : GenLoop (Fin n) X x₀) = GenLoop.symmAt j h := by
  ext u
  rw [GenLoop.symmAt, GenLoop.coe_copy]
  change h _ = h _
  congr 1; ext i
  change ((boxEquivCube n (boxRefl j ((boxEquivCube n).symm u)) i : unitInterval) : ℝ) =
    ((if i = j then unitInterval.symm (u j) else u i : unitInterval) : ℝ)
  dsimp [boxEquivCube, boxRefl]
  split_ifs with hji
  · subst hji; change (-(2 * (u i : ℝ) - 1) + 1) / 2 = 1 - (u i : ℝ); ring
  · change ((2 * (u i : ℝ) - 1) + 1) / 2 = (u i : ℝ); ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma phiOf_swap_lt {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)] (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂)
    (f : C(Δ n, X)) (hf : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f t = x₀) :
    phiOf (by omega : 0 < n)
      (f.comp ⟨permSimplex (Equiv.swap j₁.castSucc j₂.castSucc),
        (permSimplex _).continuous_toFun⟩)
      (fun t ⟨m, hm⟩ => hf _ ⟨(Equiv.swap j₁.castSucc j₂.castSucc).symm m, by
        dsimp only [ContinuousMap.coe_mk]
        change t ((Equiv.swap j₁.castSucc j₂.castSucc) ((Equiv.swap j₁.castSucc j₂.castSucc).symm m)) = 0
        rw [Equiv.apply_symm_apply]; exact hm⟩) =
    (phiOf (by omega : 0 < n) f hf)⁻¹ := by
  have hn0 : 0 < n := by omega
  let e := simplexEquivBox hn0

  have hswap_e : ∀ t : Δ n, ∀ i : Fin n,
      (e (permSimplex (Equiv.swap j₁.castSucc j₂.castSucc) t) i : ℝ) =
      (e t (Equiv.swap j₁ j₂ i) : ℝ) := by
    intro t i
    let sw := Equiv.swap j₁ j₂
    let sw' := Equiv.swap j₁.castSucc j₂.castSucc
    have htoVec : toVec (permSimplex sw' t) = fun r => toVec t (sw r) := by
      ext r
      simp only [toVec, permSimplex, sw, sw']
      have heq : (Equiv.swap j₁.castSucc j₂.castSucc) r.castSucc = ((Equiv.swap j₁ j₂) r).castSucc := by
        by_cases h1 : r = j₁
        · subst h1; simp
        · by_cases h2 : r = j₂
          · subst h2; simp
          · have h1' : r.castSucc ≠ j₁.castSucc := fun h => h1 (Fin.castSucc_injective _ h)
            have h2' : r.castSucc ≠ j₂.castSucc := fun h => h2 (Fin.castSucc_injective _ h)
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      change (n + 1 : ℝ) * t ((Equiv.swap j₁.castSucc j₂.castSucc) r.castSucc) - 1 =
        (n + 1 : ℝ) * t ((Equiv.swap j₁ j₂ r).castSucc) - 1
      rw [heq]
    have hpT : pT hn0 (fun r => toVec t (sw r)) = pT hn0 (toVec t) := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      unfold pT
      congr 1
      · apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro r _
          exact Finset.le_sup' (fun q => -toVec t q) (Finset.mem_univ (sw r))
        · rw [Finset.sup'_le_iff]; intro r _
          have := Finset.le_sup' (fun q => -toVec t (sw q)) (Finset.mem_univ (sw.symm r))
          rw [Equiv.apply_symm_apply] at this
          exact this
      · exact Equiv.sum_comp sw (fun r => toVec t r)
    have hpB : pB hn0 (fun r => toVec t (sw r)) = pB hn0 (toVec t) := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      unfold pB
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro r _
        exact Finset.le_sup' (fun q => |toVec t q|) (Finset.mem_univ (sw r))
      · rw [Finset.sup'_le_iff]; intro r _
        have := Finset.le_sup' (fun q => |toVec t (sw q)|) (Finset.mem_univ (sw.symm r))
        rw [Equiv.apply_symm_apply] at this
        exact this
    change vecToBoxVec hn0 (toVec (permSimplex sw' t)) i = vecToBoxVec hn0 (toVec t) (sw i)
    rw [htoVec]
    unfold vecToBoxVec
    rw [hpB, hpT]
    split_ifs <;> simp

  let rotRaw (θ a b : ℝ) : ℝ × ℝ :=
    (a * Real.cos θ + b * Real.sin θ, -a * Real.sin θ + b * Real.cos θ)
  have hrot_norm_sq : ∀ θ a b : ℝ, (rotRaw θ a b).1 ^ 2 + (rotRaw θ a b).2 ^ 2 = a ^ 2 + b ^ 2 := by
    intro θ a b; dsimp only [rotRaw]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hrot_max_pos : ∀ θ a b : ℝ, max |a| |b| ≠ 0 →
      0 < max |(rotRaw θ a b).1| |(rotRaw θ a b).2| := by
    intro θ a b hab
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      by_contra h
      push Not at h
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      apply hab; simp [ha, hb]
    have hsq : 0 < (rotRaw θ a b).1 ^ 2 + (rotRaw θ a b).2 ^ 2 := by
      rw [hrot_norm_sq]; exact hpos
    by_contra h
    push Not at h
    have h1 : |(rotRaw θ a b).1| ≤ 0 := le_trans (le_max_left _ _) h
    have h2 : |(rotRaw θ a b).2| ≤ 0 := le_trans (le_max_right _ _) h
    have h1' : (rotRaw θ a b).1 = 0 := abs_nonpos_iff.mp h1
    have h2' : (rotRaw θ a b).2 = 0 := abs_nonpos_iff.mp h2
    rw [h1', h2'] at hsq; norm_num at hsq
  let rot2D (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
    let θ := p.1; let a := p.2.1; let b := p.2.2
    if max |a| |b| = 0 then (0, 0)
    else
      let r := rotRaw θ a b
      let sc := max |a| |b| / max |r.1| |r.2|
      (sc * r.1, sc * r.2)
  have hrot2D_max : ∀ θ a b : ℝ, max |(rot2D (θ, a, b)).1| |(rot2D (θ, a, b)).2| = max |a| |b| := by
    intro θ a b
    dsimp only [rot2D]
    split_ifs with h
    · simp [h]
    · have hm_pos : 0 < max |a| |b| := lt_of_le_of_ne (le_trans (abs_nonneg a) (le_max_left _ _)) (Ne.symm h)
      have hr_pos : 0 < max |(rotRaw θ a b).1| |(rotRaw θ a b).2| := hrot_max_pos θ a b h
      have hsc_pos : 0 ≤ max |a| |b| / max |(rotRaw θ a b).1| |(rotRaw θ a b).2| :=
        div_nonneg (le_of_lt hm_pos) (le_of_lt hr_pos)
      rw [abs_mul, abs_mul, abs_of_nonneg hsc_pos, ← mul_max_of_nonneg _ _ hsc_pos,
        div_mul_cancel₀ _ (ne_of_gt hr_pos)]
  have hrot2D_cont : Continuous rot2D := by
    rw [continuous_iff_continuousAt]
    rintro ⟨θ, a, b⟩
    by_cases hab : max |a| |b| = 0
    · have ha : a = 0 := abs_nonpos_iff.mp (hab ▸ le_max_left |a| |b|)
      have hb : b = 0 := abs_nonpos_iff.mp (hab ▸ le_max_right |a| |b|)
      subst ha; subst hb
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun q hq => ?_⟩
      have h0 : rot2D (θ, 0, 0) = (0, 0) := by simp [rot2D]
      rw [h0, Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs, hrot2D_max]
      have hq' := max_le_iff.mp (le_of_lt hq)
      have hq2 : max |q.2.1| |q.2.2| < ε := by
        have := lt_of_le_of_lt (le_max_right (dist q.1 θ) (dist q.2 (0, 0))) hq
        simpa [Prod.dist_eq, Real.dist_0_eq_abs] using this
      exact hq2
    · have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
          let r := rotRaw p.1 p.2.1 p.2.2
          let sc := max |p.2.1| |p.2.2| / max |r.1| |r.2|
          (sc * r.1, sc * r.2)) (θ, a, b) := by
        have hr1 : Continuous (fun p : ℝ × ℝ × ℝ => (rotRaw p.1 p.2.1 p.2.2).1) :=
          ((continuous_fst.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)).add
            ((continuous_snd.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst))
        have hr2 : Continuous (fun p : ℝ × ℝ × ℝ => (rotRaw p.1 p.2.1 p.2.2).2) :=
          (((continuous_fst.comp continuous_snd).neg).mul (Real.continuous_sin.comp continuous_fst)).add
            ((continuous_snd.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst))
        have hnum : Continuous (fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|) :=
          ((continuous_fst.comp continuous_snd).abs).max ((continuous_snd.comp continuous_snd).abs)
        have hden : Continuous (fun p : ℝ × ℝ × ℝ => max |(rotRaw p.1 p.2.1 p.2.2).1| |(rotRaw p.1 p.2.1 p.2.2).2|) :=
          hr1.abs.max hr2.abs
        have hsc : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
            max |p.2.1| |p.2.2| / max |(rotRaw p.1 p.2.1 p.2.2).1| |(rotRaw p.1 p.2.1 p.2.2).2|) (θ, a, b) :=
          hnum.continuousAt.div hden.continuousAt (ne_of_gt (hrot_max_pos θ a b hab))
        exact (hsc.mul hr1.continuousAt).prodMk (hsc.mul hr2.continuousAt)
      refine hcont.congr ?_
      have hopen : IsOpen ((fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|) ⁻¹' {0}ᶜ) :=
        isOpen_ne.preimage (((continuous_fst.comp continuous_snd).abs).max ((continuous_snd.comp continuous_snd).abs))
      filter_upwards [hopen.mem_nhds hab] with p hp
      have hp' : max |p.2.1| |p.2.2| ≠ 0 := hp
      dsimp only [rot2D]
      rw [if_neg hp']

  let Rbox : C(unitInterval × Box n, Box n) :=
    ⟨fun p i =>
      let θ := (p.1 : ℝ) * (Real.pi / 2)
      let y := boxRefl j₁ p.2
      let r := rot2D (θ, (y j₁ : ℝ), (y j₂ : ℝ))
      if i = j₁ then ⟨r.1, by
        rw [Set.mem_Icc, ← abs_le]
        calc |r.1| ≤ max |r.1| |r.2| := le_max_left _ _
          _ = max |(y j₁ : ℝ)| |(y j₂ : ℝ)| := hrot2D_max _ _ _
          _ ≤ 1 := max_le (abs_le.mpr (y j₁).2) (abs_le.mpr (y j₂).2)⟩
      else if i = j₂ then ⟨r.2, by
        rw [Set.mem_Icc, ← abs_le]
        calc |r.2| ≤ max |r.1| |r.2| := le_max_right _ _
          _ = max |(y j₁ : ℝ)| |(y j₂ : ℝ)| := hrot2D_max _ _ _
          _ ≤ 1 := max_le (abs_le.mpr (y j₁).2) (abs_le.mpr (y j₂).2)⟩
      else y i,
      continuous_pi fun i => by
        let yCont : Continuous (fun p : unitInterval × Box n => boxRefl j₁ p.2) :=
          (boxRefl j₁).continuous_toFun.comp continuous_snd
        let rCont : Continuous (fun p : unitInterval × Box n =>
            rot2D ((p.1 : ℝ) * (Real.pi / 2), (boxRefl j₁ p.2 j₁ : ℝ), (boxRefl j₁ p.2 j₂ : ℝ))) :=
          hrot2D_cont.comp (Continuous.prodMk
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
            (Continuous.prodMk
              (continuous_subtype_val.comp ((continuous_apply j₁).comp yCont))
              (continuous_subtype_val.comp ((continuous_apply j₂).comp yCont))))
        by_cases h1 : i = j₁
        · simp only [h1, ↓reduceIte]
          exact Continuous.subtype_mk (continuous_fst.comp rCont) _
        · by_cases h2 : i = j₂
          · simp only [h1, h2, Ne.symm hne, ↓reduceIte]
            exact Continuous.subtype_mk (continuous_snd.comp rCont) _
          · simp only [h1, h2, ↓reduceIte]
            exact (continuous_apply i).comp yCont⟩

  unfold phiOf
  rw [HomotopyGroup.inv_spec (i := j₁), ← genLoop_boxRefl_eq_symmAt j₁ (toGenLoop hn0 f hf)]
  symm
  apply Quotient.sound
  refine ⟨⟨⟨⟨fun p => f (e.symm (Rbox (p.1, (boxEquivCube n).symm p.2))),
    f.continuous.comp (e.continuous_invFun.comp (Rbox.continuous.comp
      (Continuous.prodMk continuous_fst ((boxEquivCube n).continuous_invFun.comp continuous_snd))))⟩,
    fun u => by
      change f (e.symm (Rbox (0, (boxEquivCube n).symm u))) =
        f (e.symm ((boxEquivCube n).symm (boxEquivCube n (boxRefl j₁ ((boxEquivCube n).symm u)))))
      rw [Homeomorph.symm_apply_apply]
      congr 2; ext i
      dsimp only [Rbox, ContinuousMap.coe_mk]
      change _ = _
      have h0val : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [h0val, zero_mul]
      let y := boxRefl j₁ ((boxEquivCube n).symm u)
      have h0 : rot2D (0, (y j₁ : ℝ), (y j₂ : ℝ)) = ((y j₁ : ℝ), (y j₂ : ℝ)) := by
        dsimp only [rot2D, rotRaw]
        simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add, neg_zero]
        split_ifs with h
        · have h1 : (y j₁ : ℝ) = 0 := abs_nonpos_iff.mp (h ▸ le_max_left _ _)
          have h2 : (y j₂ : ℝ) = 0 := abs_nonpos_iff.mp (h ▸ le_max_right _ _)
          exact Prod.ext h1.symm h2.symm
        · rw [div_self h, one_mul, one_mul]
      split_ifs with h1 h2
      · subst h1; exact congrArg Prod.fst h0
      · subst h2; exact congrArg Prod.snd h0
      · rfl,
    fun u => by
      change f (e.symm (Rbox (1, (boxEquivCube n).symm u))) =
        f (permSimplex (Equiv.swap j₁.castSucc j₂.castSucc) (e.symm ((boxEquivCube n).symm u)))
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      ext i
      rw [hswap_e]
      dsimp only [Rbox, ContinuousMap.coe_mk]
      have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1val, one_mul]
      let x := (boxEquivCube n).symm u
      let y := boxRefl j₁ x
      have hy1 : (y j₁ : ℝ) = -(x j₁ : ℝ) := by simp [y, boxRefl]
      have hy2 : (y j₂ : ℝ) = (x j₂ : ℝ) := by simp [y, boxRefl, hne.symm]
      have hpi : rot2D (Real.pi / 2, (y j₁ : ℝ), (y j₂ : ℝ)) = ((x j₂ : ℝ), (x j₁ : ℝ)) := by
        dsimp only [rot2D, rotRaw]
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hy1, hy2]
        simp only [mul_zero, mul_one, zero_add, add_zero, neg_neg, abs_neg]
        split_ifs with h
        · have h1 : (x j₁ : ℝ) = 0 := abs_nonpos_iff.mp (h ▸ le_max_left _ _)
          have h2 : (x j₂ : ℝ) = 0 := abs_nonpos_iff.mp (h ▸ le_max_right _ _)
          exact Prod.ext h2.symm h1.symm
        · rw [max_comm |(x j₂ : ℝ)| |(x j₁ : ℝ)|, div_self h, one_mul, one_mul]
      have hex : (e (e.symm x) (Equiv.swap j₁ j₂ i) : ℝ) = (x (Equiv.swap j₁ j₂ i) : ℝ) := by
        rw [e.apply_symm_apply]
      rw [hex]
      split_ifs with h1 h2
      · subst h1; simp only [Equiv.swap_apply_left]; exact congrArg Prod.fst hpi
      · subst h2; simp only [Equiv.swap_apply_right]; exact congrArg Prod.snd hpi
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [y, boxRefl, h1, x]⟩, ?_⟩⟩
  intro s u hu
  let x := (boxEquivCube n).symm u
  have hx_bd : ∃ i : Fin n, |(x i : ℝ)| = 1 := by
    rw [← boxEquivCube_mem_boundary]; simpa [x] using hu
  have hR_bd : ∃ i : Fin n, |(Rbox (s, x) i : ℝ)| = 1 := by
    obtain ⟨i, hi⟩ := hx_bd
    by_cases h1 : i = j₁ ∨ i = j₂
    · let y := boxRefl j₁ x
      have hmax : max |(y j₁ : ℝ)| |(y j₂ : ℝ)| = 1 := by
        apply le_antisymm (max_le (abs_le.mpr (y j₁).2) (abs_le.mpr (y j₂).2))
        rcases h1 with rfl | rfl
        · have : |(y i : ℝ)| = 1 := by simpa [y, boxRefl, abs_neg] using hi
          exact (ge_of_eq this).trans (le_max_left _ _)
        · have : |(y i : ℝ)| = 1 := by simpa [y, boxRefl, hne.symm] using hi
          exact (ge_of_eq this).trans (le_max_right _ _)
      have hrmax := hrot2D_max ((s : ℝ) * (Real.pi / 2)) (y j₁ : ℝ) (y j₂ : ℝ)
      rw [hmax] at hrmax
      rcases max_choice |(rot2D ((s : ℝ) * (Real.pi / 2), (y j₁ : ℝ), (y j₂ : ℝ))).1|
        |(rot2D ((s : ℝ) * (Real.pi / 2), (y j₁ : ℝ), (y j₂ : ℝ))).2| with hm | hm
      · refine ⟨j₁, ?_⟩; dsimp only [Rbox, ContinuousMap.coe_mk]; rw [if_pos rfl]; linarith
      · refine ⟨j₂, ?_⟩; dsimp only [Rbox, ContinuousMap.coe_mk]; rw [if_neg hne.symm, if_pos rfl]; linarith
    · push Not at h1
      refine ⟨i, ?_⟩
      dsimp only [Rbox, ContinuousMap.coe_mk]
      rw [if_neg h1.1, if_neg h1.2]
      simpa [boxRefl, h1.1] using hi
  have hL : f (e.symm (Rbox (s, x))) = x₀ := by
    apply hf
    rw [← simplexEquivBox_boundary_iff hn0]
    simpa [e] using hR_bd
  have hR : (GenLoop.symmAt j₁ (toGenLoop hn0 f hf)) u = x₀ := by
    exact (GenLoop.symmAt j₁ (toGenLoop hn0 f hf)).2 u hu
  rw [← genLoop_boxRefl_eq_symmAt j₁ (toGenLoop hn0 f hf)] at hR
  exact hL.trans hR.symm

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma phiOf_swap_last {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)]
    (f : C(Δ n, X)) (hf : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f t = x₀) :
    let ilast : Fin n := ⟨n - 1, by omega⟩
    phiOf (by omega : 0 < n)
      (f.comp ⟨permSimplex (Equiv.swap ilast.castSucc (Fin.last n)),
        (permSimplex _).continuous_toFun⟩)
      (fun t ⟨m, hm⟩ => hf _ ⟨(Equiv.swap ilast.castSucc (Fin.last n)).symm m, by
        dsimp only [ContinuousMap.coe_mk]
        change t ((Equiv.swap ilast.castSucc (Fin.last n)) ((Equiv.swap ilast.castSucc (Fin.last n)).symm m)) = 0
        rw [Equiv.apply_symm_apply]; exact hm⟩) =
    (phiOf (by omega : 0 < n) f hf)⁻¹ := by
  intro ilast
  have hn0 : 0 < n := by omega
  let e := simplexEquivBox hn0

  let M (s : unitInterval) (w : Fin n → ℝ) : Fin n → ℝ :=
    fun i => if i = ilast then -((s : ℝ) * (∑ j ∈ Finset.univ.erase ilast, w j) + w ilast) else w i
  have hM_invol : ∀ s w, M s (M s w) = w := by
    intro s w; ext i
    by_cases hi : i = ilast
    · subst hi
      dsimp only [M]
      rw [if_pos rfl, if_pos rfl]
      have hsum : ∑ j ∈ Finset.univ.erase ilast, (if j = ilast then
          -((s : ℝ) * (∑ r ∈ Finset.univ.erase ilast, w r) + w ilast) else w j) =
          ∑ j ∈ Finset.univ.erase ilast, w j :=
        Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [hsum]; ring
    · dsimp only [M]
      rw [if_neg hi, if_neg hi]
  have hM_cont : Continuous (fun p : unitInterval × (Fin n → ℝ) => M p.1 p.2) := by
    refine continuous_pi fun i => ?_
    dsimp only [M]
    by_cases hi : i = ilast
    · simp only [hi, ↓reduceIte]
      have hsnd : Continuous (fun p : unitInterval × (Fin n → ℝ) => p.2) := continuous_snd
      exact (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_finsetSum _ fun j _ => (continuous_apply j).comp hsnd)).add
        ((continuous_apply ilast).comp hsnd)).neg
    · simp only [hi, ↓reduceIte]
      exact (continuous_apply i).comp (continuous_snd : Continuous fun p : unitInterval × (Fin n → ℝ) => p.2)
  have hM_pB_cont : Continuous (fun p : unitInterval × (Fin n → ℝ) => pB hn0 (M p.1 p.2)) :=
    (continuous_pB hn0).comp hM_cont
  have hM_pB_ne : ∀ s w, pB hn0 w ≠ 0 → pB hn0 (M s w) ≠ 0 := fun s w hw h => by
    have h0 : M s w = 0 := (pB_eq_zero_iff hn0 _).mp h
    have hw0 : w = 0 := by rw [← hM_invol s w, h0]; ext i; simp [M]
    exact hw ((pB_eq_zero_iff hn0 w).mpr hw0)
  let N (p : unitInterval × (Fin n → ℝ)) : Fin n → ℝ :=
    if pB hn0 p.2 = 0 then 0 else (pB hn0 p.2 / pB hn0 (M p.1 p.2)) • M p.1 p.2
  have hN_pB : ∀ s w, pB hn0 (N (s, w)) = pB hn0 w := fun s w => by
    dsimp only [N]
    split_ifs with h
    · rw [(pB_eq_zero_iff hn0 0).mpr rfl, h]
    · have h1 : 0 < pB hn0 w := lt_of_le_of_ne (pB_nonneg hn0 w) (Ne.symm h)
      have h2 : 0 < pB hn0 (M s w) := lt_of_le_of_ne (pB_nonneg hn0 _) (Ne.symm (hM_pB_ne s w h))
      rw [pB_smul hn0 (div_nonneg (le_of_lt h1) (le_of_lt h2)), div_mul_cancel₀ _ (ne_of_gt h2)]
  have hN_cont : Continuous N := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, w⟩
    by_cases hw : pB hn0 w = 0
    · have hw0 : w = 0 := (pB_eq_zero_iff hn0 w).mp hw
      subst hw0
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun q hq => ?_⟩
      have h0 : N (s, 0) = 0 := by simp [N, (pB_eq_zero_iff hn0 0).mpr rfl]
      rw [h0, dist_zero_eq_pB hn0, hN_pB, ← dist_zero_eq_pB hn0]
      exact lt_of_le_of_lt (le_max_right (dist q.1 s) (dist q.2 0)) hq
    · have hcont : ContinuousAt (fun p : unitInterval × (Fin n → ℝ) =>
          (pB hn0 p.2 / pB hn0 (M p.1 p.2)) • M p.1 p.2) (s, w) :=
        (((continuous_pB hn0).comp continuous_snd).continuousAt.div
          hM_pB_cont.continuousAt (hM_pB_ne s w hw)).smul hM_cont.continuousAt
      refine hcont.congr ?_
      have hopen : IsOpen ((fun p : unitInterval × (Fin n → ℝ) => pB hn0 p.2) ⁻¹' {0}ᶜ) :=
        isOpen_ne.preimage ((continuous_pB hn0).comp continuous_snd)
      filter_upwards [hopen.mem_nhds hw] with p hp
      have hp' : pB hn0 p.2 ≠ 0 := hp
      dsimp only [N]; rw [if_neg hp']
  let Nbox : C(unitInterval × Box n, Box n) :=
    ⟨fun p i => ⟨N (p.1, fun j => (p.2 j : ℝ)) i, by
      rw [Set.mem_Icc, ← abs_le]
      calc |N (p.1, fun j => (p.2 j : ℝ)) i|
          ≤ pB hn0 (N (p.1, fun j => (p.2 j : ℝ))) := abs_le_pB hn0 _ i
        _ = pB hn0 (fun j => (p.2 j : ℝ)) := hN_pB _ _
        _ ≤ 1 := by
            unfold pB; rw [Finset.sup'_le_iff]
            intro j _; exact abs_le.mpr (p.2 j).2⟩,
      continuous_pi fun i => Continuous.subtype_mk
        ((continuous_apply i).comp (hN_cont.comp (Continuous.prodMk continuous_fst
          (continuous_pi fun j => continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))))) _⟩

  have hM1_toVec : ∀ t : Δ n, M 1 (toVec t) = toVec (permSimplex (Equiv.swap ilast.castSucc (Fin.last n)) t) := by
    intro t; ext i
    dsimp only [M, toVec, permSimplex, Equiv.coe_fn_mk]
    split_ifs with hi
    · subst hi
      change _ = (n + 1 : ℝ) * t (Equiv.swap ilast.castSucc (Fin.last n) ilast.castSucc) - 1
      rw [Equiv.swap_apply_left]
      have hsum : ∑ j : Fin n, ((n + 1 : ℝ) * t j.castSucc - 1) =
          (n + 1 : ℝ) * (∑ j : Fin n, t j.castSucc) - (n : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have htot : ∑ j : Fin (n + 1), t j = 1 := t.2.2
      rw [Fin.sum_univ_castSucc] at htot
      have herase := Finset.add_sum_erase Finset.univ (fun j : Fin n => (n + 1 : ℝ) * t j.castSucc - 1)
        (Finset.mem_univ ilast)
      have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1val, one_mul]
      nlinarith
    · have hne1 : i.castSucc ≠ ilast.castSucc := fun h => hi (Fin.castSucc_injective _ h)
      have hne2 : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      change _ = (n + 1 : ℝ) * t (Equiv.swap ilast.castSucc (Fin.last n) i.castSucc) - 1
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hM1_pT : ∀ v : Fin n → ℝ, pT hn0 (M 1 v) = pT hn0 v := fun v => by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hsum_v : ∑ j : Fin n, v j = v ilast + ∑ j ∈ Finset.univ.erase ilast, v j :=
      (Finset.add_sum_erase Finset.univ v (Finset.mem_univ ilast)).symm
    have hsum_Mv : ∑ j : Fin n, M 1 v j = -v ilast := by
      rw [← Finset.add_sum_erase Finset.univ (M 1 v) (Finset.mem_univ ilast)]
      have h1 : M 1 v ilast = -(∑ j ∈ Finset.univ.erase ilast, v j + v ilast) := by
        simp [M] <;> ring
      have h2 : ∑ j ∈ Finset.univ.erase ilast, M 1 v j = ∑ j ∈ Finset.univ.erase ilast, v j :=
        Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [h1, h2]; ring
    have hneg_ilast : -(M 1 v ilast) = ∑ j : Fin n, v j := by
      rw [hsum_v]
      simp [M, add_comm]
    have hle : ∀ u : Fin n → ℝ, pT hn0 (M 1 u) ≤ pT hn0 u := fun u => by
      unfold pT
      rw [max_le_iff]
      constructor
      · rw [Finset.sup'_le_iff]
        intro j _
        by_cases hj : j = ilast
        · subst hj
          have : -(M 1 u ilast) = ∑ r : Fin n, u r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast)]
            simp [M, add_comm]
          rw [this]; exact le_max_right _ _
        · have : M 1 u j = u j := if_neg hj
          rw [this]; exact le_trans (Finset.le_sup' (fun r => -u r) (Finset.mem_univ j)) (le_max_left _ _)
      · have hsum_Mu : ∑ r : Fin n, M 1 u r = -u ilast := by
          rw [← Finset.add_sum_erase Finset.univ (M 1 u) (Finset.mem_univ ilast)]
          have h1 : M 1 u ilast = -(∑ r ∈ Finset.univ.erase ilast, u r + u ilast) := by simp [M] <;> ring
          have h2 : ∑ r ∈ Finset.univ.erase ilast, M 1 u r = ∑ r ∈ Finset.univ.erase ilast, u r :=
            Finset.sum_congr rfl fun r hr => if_neg (Finset.ne_of_mem_erase hr)
          rw [h1, h2]; ring
        rw [hsum_Mu]
        exact le_trans (Finset.le_sup' (fun r => -u r) (Finset.mem_univ ilast)) (le_max_left _ _)
    exact le_antisymm (hle v) (by simpa [hM_invol 1 v] using hle (M 1 v))
  have hM1_smul : ∀ (c : ℝ) (v : Fin n → ℝ), M 1 (c • v) = c • M 1 v := by
    intro c v; ext i; dsimp only [M, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1val, one_mul, ← Finset.mul_sum]; ring
    · rfl

  unfold phiOf
  rw [HomotopyGroup.inv_spec (i := ilast), ← genLoop_boxRefl_eq_symmAt ilast (toGenLoop hn0 f hf)]
  symm
  apply Quotient.sound
  refine ⟨⟨⟨⟨fun p => f (e.symm (Nbox (p.1, (boxEquivCube n).symm p.2))),
    f.continuous.comp (e.continuous_invFun.comp (Nbox.continuous.comp
      (Continuous.prodMk continuous_fst ((boxEquivCube n).continuous_invFun.comp continuous_snd))))⟩,
    fun u => by
      change f (e.symm (Nbox (0, (boxEquivCube n).symm u))) =
        f (e.symm ((boxEquivCube n).symm (boxEquivCube n (boxRefl ilast ((boxEquivCube n).symm u)))))
      rw [Homeomorph.symm_apply_apply]
      congr 2; ext i
      let w : Fin n → ℝ := fun j => (((boxEquivCube n).symm u) j : ℝ)
      have hM0 : M 0 w = fun j => (boxRefl ilast ((boxEquivCube n).symm u) j : ℝ) := by
        funext j
        by_cases hj : j = ilast
        · subst j
          simp [M, boxRefl, w]
        · simp [M, boxRefl, w, hj]
      have hpB0 : pB hn0 (M 0 w) = pB hn0 w := by
        haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
        unfold pB
        refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
        dsimp only [M]; split_ifs with hj <;> simp [abs_neg, hj]
      change N (0, w) i = (boxRefl ilast ((boxEquivCube n).symm u) i : ℝ)
      dsimp only [N]
      split_ifs with h
      · have hw0 : w = 0 := (pB_eq_zero_iff hn0 w).mp h
        rw [← congrFun hM0 i, hw0]
        simp [M]
      · rw [hpB0, div_self h, one_smul, hM0],
    fun u => by
      change f (e.symm (Nbox (1, (boxEquivCube n).symm u))) =
        f (permSimplex (Equiv.swap ilast.castSucc (Fin.last n)) (e.symm ((boxEquivCube n).symm u)))
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      let x := (boxEquivCube n).symm u
      let w : Fin n → ℝ := fun j => (x j : ℝ)
      ext i
      change N (1, w) i = vecToBoxVec hn0 (toVec (permSimplex (Equiv.swap ilast.castSucc (Fin.last n)) (e.symm x))) i
      rw [← hM1_toVec]
      have htv : toVec (e.symm x) = boxVecToVec hn0 w := by
        change toVec ⟨fromVec (boxVecToVec hn0 w), _⟩ = boxVecToVec hn0 w
        exact toVec_fromVec _ _
      rw [htv]
      by_cases hw : pB hn0 w = 0
      · have hw0 : w = 0 := (pB_eq_zero_iff hn0 w).mp hw
        have hbv0 : boxVecToVec hn0 w = 0 := by
          rw [hw0]; simp [boxVecToVec, (pT_eq_zero_iff hn0 0).mpr rfl]
        have hM0 : M 1 (boxVecToVec hn0 w) = 0 := by rw [hbv0]; ext j; simp [M]
        rw [hM0]
        simp [N, vecToBoxVec, hw, (pB_eq_zero_iff hn0 0).mpr rfl]
      · have hpt_ne : pT hn0 w ≠ 0 := by
          intro h; exact hw ((pB_eq_zero_iff hn0 w).mpr ((pT_eq_zero_iff hn0 w).mp h))
        have hpb_pos : 0 < pB hn0 w := lt_of_le_of_ne (pB_nonneg hn0 w) (Ne.symm hw)
        have hpt_pos : 0 < pT hn0 w := lt_of_le_of_ne (pT_nonneg hn0 w) (Ne.symm hpt_ne)
        let c : ℝ := pB hn0 w / pT hn0 w
        have hc_pos : 0 < c := div_pos hpb_pos hpt_pos
        have hbv : boxVecToVec hn0 w = c • w := if_neg hpt_ne
        rw [hbv, hM1_smul]
        have hMne : pB hn0 (M 1 w) ≠ 0 := hM_pB_ne 1 w hw
        have hMpos : 0 < pB hn0 (M 1 w) := lt_of_le_of_ne (pB_nonneg hn0 _) (Ne.symm hMne)
        have h1 : pB hn0 (c • M 1 w) = c * pB hn0 (M 1 w) := pB_smul hn0 (le_of_lt hc_pos) _
        have h2 : pT hn0 (c • M 1 w) = pB hn0 w := by
          rw [pT_smul hn0 (le_of_lt hc_pos), hM1_pT]
          exact div_mul_cancel₀ _ hpt_ne
        dsimp only [N, vecToBoxVec]
        rw [if_neg hw, if_neg (by rw [h1]; positivity), h1, h2, smul_smul]
        have hsc : pB hn0 w / (c * pB hn0 (M 1 w)) * c = pB hn0 w / pB hn0 (M 1 w) := by
          field_simp [ne_of_gt hc_pos, hMne]
        rw [hsc]⟩, ?_⟩⟩
  intro s u hu
  let x := (boxEquivCube n).symm u
  let w : Fin n → ℝ := fun j => (x j : ℝ)
  have hx_bd : pB hn0 w = 1 := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hbd : ∃ i : Fin n, |(x i : ℝ)| = 1 := by
      rw [← boxEquivCube_mem_boundary]; simpa [x] using hu
    apply le_antisymm
    · unfold pB; rw [Finset.sup'_le_iff]; intro j _; exact abs_le.mpr (x j).2
    · obtain ⟨i, hi⟩ := hbd; rw [← hi]; exact abs_le_pB hn0 w i
  have hN_bd : ∃ i : Fin n, |(Nbox (s, x) i : ℝ)| = 1 := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hpB1 : pB hn0 (N (s, w)) = 1 := by rw [hN_pB, hx_bd]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
      (fun j => |N (s, w) j|)
    exact ⟨i, by change |N (s, w) i| = 1; rw [← hi]; exact hpB1⟩
  have hL : f (e.symm (Nbox (s, x))) = x₀ := by
    apply hf
    rw [← simplexEquivBox_boundary_iff hn0]
    simpa [e] using hN_bd
  have hR : (GenLoop.symmAt ilast (toGenLoop hn0 f hf)) u = x₀ :=
    (GenLoop.symmAt ilast (toGenLoop hn0 f hf)).2 u hu
  rw [← genLoop_boxRefl_eq_symmAt ilast (toGenLoop hn0 f hf)] at hR
  exact hL.trans hR.symm

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma phiOf_cyclePerm_symm {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)] :
    ∀ (k : ℕ) (hk : k ≤ n) (f : C(Δ n, X))
      (hf : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f t = x₀),
      phiOf (by omega : 0 < n)
        (f.comp ⟨(permSimplex (cyclePerm k hk)).symm, (permSimplex (cyclePerm k hk)).continuous_invFun⟩)
        (fun t ⟨m, hm⟩ => hf _ ⟨cyclePerm k hk m, by
          change t ((cyclePerm k hk).symm (cyclePerm k hk m)) = 0
          simpa using hm⟩) =
      (phiOf (by omega : 0 < n) f hf) ^ ((-1 : ℤ) ^ k) := by
  intro k
  induction k with
  | zero =>
    intro hk f hf
    simp only [pow_zero, zpow_one]
    rfl
  | succ k ih =>
    intro hk f hf
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    let f' : C(Δ n, X) := f.comp ⟨(permSimplex (cyclePerm k (Nat.le_of_succ_le hk))).symm,
      (permSimplex (cyclePerm k (Nat.le_of_succ_le hk))).continuous_invFun⟩
    have hf' : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f' t = x₀ := fun t ⟨m, hm⟩ =>
      hf _ ⟨cyclePerm k (Nat.le_of_succ_le hk) m, by
        change t ((cyclePerm k (Nat.le_of_succ_le hk)).symm (cyclePerm k (Nat.le_of_succ_le hk) m)) = 0
        simpa using hm⟩
    have hcomp : f.comp ⟨(permSimplex (cyclePerm (k + 1) hk)).symm, (permSimplex (cyclePerm (k + 1) hk)).continuous_invFun⟩ =
        f'.comp ⟨permSimplex sw, (permSimplex sw).continuous_toFun⟩ := by
      ext t
      change f ((permSimplex (cyclePerm k (Nat.le_of_succ_le hk) * sw)).symm t) =
        f ((permSimplex (cyclePerm k (Nat.le_of_succ_le hk))).symm (permSimplex sw t))
      congr 1
    have hsw_bd : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) →
        (f'.comp ⟨permSimplex sw, (permSimplex sw).continuous_toFun⟩) t = x₀ := by
      rintro t ⟨j, hj⟩
      apply hf' (permSimplex sw t)
      exact ⟨sw.symm j, by change t (sw (sw.symm j)) = 0; simpa using hj⟩
    have hswap_eq : phiOf (by omega : 0 < n)
        (f'.comp ⟨permSimplex sw, (permSimplex sw).continuous_toFun⟩) hsw_bd =
        (phiOf (by omega : 0 < n) f' hf')⁻¹ := by
      by_cases hkn : k + 1 < n
      · let j₁ : Fin n := ⟨k, by omega⟩
        let j₂ : Fin n := ⟨k + 1, hkn⟩
        have hsw_eq : sw = Equiv.swap j₁.castSucc j₂.castSucc := rfl
        have hne : j₁ ≠ j₂ := fun h => by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
        simpa only [hsw_eq] using phiOf_swap_lt hn j₁ j₂ hne f' hf'
      · have hkeq : k = n - 1 := by omega
        let ilast : Fin n := ⟨n - 1, by omega⟩
        have hsw_eq : sw = Equiv.swap ilast.castSucc (Fin.last n) := by
          dsimp only [sw, ilast, Fin.last, Fin.castSucc]
          congr 1 <;> apply Fin.ext <;> dsimp <;> omega
        simpa only [hsw_eq] using phiOf_swap_last hn f' hf'
    have hih := ih (Nat.le_of_succ_le hk) f hf
    have hpow : ((-1 : ℤ) ^ (k + 1)) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
    rw [hpow, zpow_neg, ← hih, ← hswap_eq]
    congr 1

end MiracleLemma

section FinalAssembly

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma exists_distinct_interior_cube_points {n : ℕ} (hn : 2 ≤ n) :
    let hn0 : 0 < n := by omega
    let i0 : Fin n := ⟨0, hn0⟩
    ∃ q : Fin (n + 1) → (Fin n → unitInterval),
      (∀ k : Fin (n + 1),
        let p := (simplexEquivCube hn0).symm (q k)
        0 < p k ∧ ∀ j : Fin (n + 1), j ≠ k → p k < p j) ∧
      (∀ k : Fin (n + 1), 0 < (q k i0 : ℝ) ∧ (q k i0 : ℝ) < 1) ∧
      Function.Injective (fun k : Fin (n + 1) => (q k i0 : ℝ)) := by
  intro hn0 i0
  let e := simplexEquivCube hn0
  let openReg (k : Fin (n + 1)) : Set (Δ n) :=
    setOf (fun t : Δ n => 0 < t k ∧ ∀ j : Fin (n + 1), j ≠ k → t k < t j)
  have hopen : ∀ k : Fin (n + 1), IsOpen (openReg k) := fun k => by
    have h1 : IsOpen (setOf (fun t : Δ n => 0 < t k)) :=
      isOpen_lt continuous_const ((continuous_apply k).comp continuous_subtype_val)
    have h2 : IsOpen (⋂ j ∈ (Finset.univ.erase k : Finset (Fin (n + 1))), setOf (fun t : Δ n => t k < t j)) :=
      isOpen_biInter_finset fun j _ =>
        isOpen_lt ((continuous_apply k).comp continuous_subtype_val)
          ((continuous_apply j).comp continuous_subtype_val)
    convert h1.inter h2 using 1
    ext t; simp [openReg]; rfl
  have hnonempty : ∀ k : Fin (n + 1), (openReg k).Nonempty := fun k => by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    let t : Δ n := ⟨fun j => if j = k then 1 / (2 * (n + 1 : ℝ))
        else (2 * (n : ℝ) + 1) / (2 * (n : ℝ) * (n + 1 : ℝ)),
      fun j => by dsimp only; split_ifs <;> positivity,
      by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
        have herase : ∑ j ∈ Finset.univ.erase k,
            (if j = k then 1 / (2 * (n + 1 : ℝ))
             else (2 * (n : ℝ) + 1) / (2 * (n : ℝ) * (n + 1 : ℝ))) =
            (n : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) * (n + 1 : ℝ))) := by
          calc ∑ j ∈ Finset.univ.erase k, _
              = ∑ _j ∈ Finset.univ.erase k, ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) * (n + 1 : ℝ))) :=
                Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
            _ = _ := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [herase]
        field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]; ring⟩
    refine ⟨t, ?_, ?_⟩
    · change 0 < (if k = k then _ else _); rw [if_pos rfl]; positivity
    · intro j hjk
      change (if k = k then _ else _) < (if j = k then _ else _)
      rw [if_pos rfl, if_neg hjk]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith

  have hpick : ∀ (k : Fin (n + 1)) (F : Finset ℝ),
      ∃ u : Fin n → unitInterval, e.symm u ∈ openReg k ∧
        (0 < (u i0 : ℝ) ∧ (u i0 : ℝ) < 1) ∧ (u i0 : ℝ) ∉ F := by
    intro k F
    obtain ⟨p0, hp0⟩ := hnonempty k
    let u0 := e p0
    have hu0_nbd : u0 ∉ Cube.boundary (Fin n) := by
      rw [simplexEquivCube_boundary_iff hn0]
      rintro ⟨j, hj⟩
      by_cases hjk : j = k
      · subst hjk; linarith [hp0.1]
      · linarith [hp0.1, hp0.2 j hjk]
    have hu0_0 : 0 < (u0 i0 : ℝ) ∧ (u0 i0 : ℝ) < 1 := by
      constructor
      · exact lt_of_le_of_ne (u0 i0).2.1 (fun h => hu0_nbd ⟨i0, Or.inl (Subtype.ext h.symm)⟩)
      · exact lt_of_le_of_ne (u0 i0).2.2 (fun h => hu0_nbd ⟨i0, Or.inr (Subtype.ext h)⟩)
    have hUopen : IsOpen (e.symm ⁻¹' openReg k) := (hopen k).preimage e.continuous_invFun
    have hu0_mem : u0 ∈ e.symm ⁻¹' openReg k := by simpa [u0] using hp0
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUopen u0 hu0_mem
    let l : ℝ := max 0 ((u0 i0 : ℝ) - δ)
    let r : ℝ := min 1 ((u0 i0 : ℝ) + δ)
    have hlr : l < r := by
      dsimp only [l, r]
      exact max_lt (lt_min zero_lt_one (by linarith [hu0_0.1]))
        (lt_min (by linarith [hu0_0.2]) (by linarith))
    have hinf : (Set.Ioo l r).Infinite := Set.Ioo_infinite hlr
    obtain ⟨x, hxIoo, hxF⟩ := (hinf.diff F.finite_toSet).nonempty
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hxIoo.1),
       le_of_lt (lt_of_lt_of_le hxIoo.2 (min_le_left _ _))⟩
    let u : Fin n → unitInterval := Function.update u0 i0 ⟨x, hx_mem⟩
    have hu_ball : u ∈ Metric.ball u0 δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
      intro j
      by_cases hj : j = i0
      · subst j
        simp only [u, Function.update_self]
        change dist x (u0 i0 : ℝ) < δ
        rw [Real.dist_eq, abs_lt]
        constructor
        · linarith [lt_of_le_of_lt (le_max_right 0 ((u0 i0 : ℝ) - δ)) hxIoo.1]
        · linarith [lt_of_lt_of_le hxIoo.2 (min_le_right 1 ((u0 i0 : ℝ) + δ))]
      · simp [u, Function.update_of_ne hj, hδpos]
    refine ⟨u, hball hu_ball, ?_, ?_⟩
    · simp only [u, Function.update_self]
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hxIoo.1, lt_of_lt_of_le hxIoo.2 (min_le_left _ _)⟩
    · simp only [u, Function.update_self]
      exact hxF

  have hbuild : ∀ (m : ℕ) (hm : m ≤ n + 1),
      ∃ q : Fin m → (Fin n → unitInterval),
        (∀ j : Fin m, e.symm (q j) ∈ openReg ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) ∧
        (∀ j : Fin m, 0 < (q j i0 : ℝ) ∧ (q j i0 : ℝ) < 1) ∧
        Function.Injective (fun j : Fin m => (q j i0 : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨qPrev, hreg, h01, hinj⟩ := ih (Nat.le_of_succ_le hm)
      let F : Finset ℝ := Finset.univ.image (fun j : Fin m => (qPrev j i0 : ℝ))
      obtain ⟨uNew, huReg, hu01, huF⟩ := hpick ⟨m, by omega⟩ F
      refine ⟨Fin.snoc qPrev uNew, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using huReg
        · intro j'; simpa [Fin.snoc_castSucc] using hreg j'
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using hu01
        · intro j'; simpa [Fin.snoc_castSucc] using h01 j'
      · intro j₁ j₂
        refine Fin.lastCases ?_ (fun a => ?_) j₁
        · refine Fin.lastCases ?_ (fun b => ?_) j₂
          · intro _; rfl
          · intro heq
            exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact huF (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, heq.symm⟩)
        · refine Fin.lastCases ?_ (fun b => ?_) j₂
          · intro heq
            exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact huF (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq⟩)
          · intro heq
            simp only [Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (hinj heq)
  obtain ⟨q, hreg, h01, hinj⟩ := hbuild (n + 1) le_rfl
  exact ⟨q, fun k => hreg k, h01, hinj⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma miracle_lemma {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (hn : 2 ≤ n)
    [Nontrivial (Fin n)] (τ : C(Δ (n + 1), X))
    (hτ : ∀ t : Δ (n + 1), inSkel n t → τ t = x₀) :
    let hn0 : 0 < n := by omega
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      Additive.ofMul (phiOf hn0 (τ.comp (faceMap i))
        (fun t ht => hτ _ ((inSkel_faceMap n i t).mpr ((inSkel_iff_bd t).mpr ht)))) = 0 := by
  intro hn0
  let i0 : Fin n := ⟨0, hn0⟩
  let e := simplexEquivCube hn0
  let g : C(Δ n, X) := τ.comp (hornMap n)
  have hg_bd : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → g t = x₀ := fun t ht => by
    change τ (hornMap n t) = x₀
    rw [hornMap_eq_faceMap_zero_of_bd ht]
    exact hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))

  have hg_overlap : ∀ (k₁ k₂ : Fin (n + 1)) (t : Δ n),
      k₁ ≠ k₂ → t ∈ region k₁ → t ∈ region k₂ → g t = x₀ := by
    intro k₁ k₂ t hne hk₁ hk₂
    change (∀ j : Fin (n + 1), t k₁ ≤ t j) at hk₁
    change (∀ j : Fin (n + 1), t k₂ ≤ t j) at hk₂
    have heq : t k₁ = t k₂ := le_antisymm (hk₁ k₂) (hk₂ k₁)
    have hmin1 : minCoord t = t k₁ := le_antisymm (minCoord_le t k₁) (by
      unfold minCoord
      have : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) => -t j) ≤ -t k₁ := by
        rw [Finset.sup'_le_iff]; intro j _; linarith [hk₁ j]
      linarith)
    have hz1 : hornMap n t k₁.succ = 0 := by
      change t k₁ - minCoord t = 0; linarith
    have hz2 : hornMap n t k₂.succ = 0 := by
      change t k₂ - minCoord t = 0; linarith
    apply hτ (hornMap n t)
    unfold inSkel
    have hsub : Finset.univ.filter (fun j : Fin (n + 2) => hornMap n t j ≠ 0) ⊆
        (Finset.univ.erase k₁.succ).erase k₂.succ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hz2),
        Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hz1), Finset.mem_univ j⟩⟩
    have hne' : k₂.succ ≠ k₁.succ := fun h => hne (Fin.succ_injective _ h).symm
    calc (Finset.univ.filter (fun j : Fin (n + 2) => hornMap n t j ≠ 0)).card
        ≤ ((Finset.univ.erase k₁.succ).erase k₂.succ).card := Finset.card_le_card hsub
      _ = n := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega

  classical
  let gk (k : Fin (n + 1)) : C(Δ n, X) :=
    ⟨fun t => if t ∈ region k then g t else x₀, by
      let A : Fin (n + 1) → Set (Δ n) := region
      refine continuous_of_closed_cover (A := A) ?_ ?_ ?_
      · intro j
        change IsClosed (region j)
        have heq : region j = ⋂ r : Fin (n + 1), setOf (fun t : Δ n => t j ≤ t r) := by ext t; simp only [Set.mem_iInter]; rfl
        rw [heq]
        exact isClosed_iInter fun r =>
          isClosed_le ((continuous_apply j).comp continuous_subtype_val)
            ((continuous_apply r).comp continuous_subtype_val)
      · ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨j, hj⟩ := exists_eq_minCoord t
        exact ⟨j, fun r => hj ▸ minCoord_le t r⟩
      · intro j
        rw [continuousOn_iff_continuous_domRestrict]
        by_cases hjk : j = k
        · subst hjk
          have heq : (region j).domRestrict (fun t => if t ∈ region j then g t else x₀) =
              fun t => g t.1 := by ext t; simp [Set.domRestrict, t.2]
          rw [heq]; exact g.continuous.comp continuous_subtype_val
        · have heq : (region j).domRestrict (fun t => if t ∈ region k then g t else x₀) =
              fun _ => x₀ := by
            ext t; dsimp [Set.domRestrict]
            split_ifs with hk
            · exact hg_overlap k j t.1 (Ne.symm hjk) hk t.2
            · rfl
          rw [heq]; exact continuous_const⟩
  have hgk_bd : ∀ k : Fin (n + 1), ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → gk k t = x₀ := by
    intro k t ht
    change (if t ∈ region k then g t else x₀) = x₀
    split_ifs
    · exact hg_bd t ht
    · rfl

  have hadd : phiOf hn0 g hg_bd = ∏ k : Fin (n + 1), phiOf hn0 (gk k) (hgk_bd k) := by
    obtain ⟨q, hqReg, hq01, hqInj⟩ := exists_distinct_interior_cube_points hn

    have hε_ex : ∃ ε : ℝ, 0 < ε ∧
        (∀ k : Fin (n + 1), 0 < (q k i0 : ℝ) - ε ∧ (q k i0 : ℝ) + ε < 1) ∧
        (∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → 2 * ε < |(q k₁ i0 : ℝ) - (q k₂ i0 : ℝ)|) := by
      let S1 : Finset ℝ := Finset.univ.image (fun k : Fin (n + 1) => min (q k i0 : ℝ) (1 - (q k i0 : ℝ)))
      let pairs : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      let S2 : Finset ℝ := pairs.image (fun p => |(q p.1 i0 : ℝ) - (q p.2 i0 : ℝ)| / 3)
      have hS1_ne : S1.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
      have hS2_ne : S2.Nonempty := by
        haveI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨x, y, hxy⟩ := exists_pair_ne (Fin (n + 1))
        exact Finset.Nonempty.image ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩ _
      let ε := min ((S1.inf' hS1_ne id) / 2) (S2.inf' hS2_ne id)
      have hS1_pos : 0 < S1.inf' hS1_ne id := by
        rw [Finset.lt_inf'_iff]; intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact lt_min (hq01 k).1 (by linarith [(hq01 k).2])
      have hS2_pos : 0 < S2.inf' hS2_ne id := by
        rw [Finset.lt_inf'_iff]; intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hne' : (q p.1 i0 : ℝ) ≠ (q p.2 i0 : ℝ) := fun h => hne (hqInj h)
        have hpos : 0 < |(q p.1 i0 : ℝ) - (q p.2 i0 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne')
        exact div_pos hpos (by norm_num)
      refine ⟨ε, lt_min (by linarith) hS2_pos, ?_, ?_⟩
      · intro k
        have hle : ε ≤ min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) / 2 := by
          have hm : min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) ∈ S1 :=
            Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
          have hmin := Finset.inf'_le (f := id) hm
          change S1.inf' hS1_ne id ≤ min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) at hmin
          have hε1 : ε ≤ S1.inf' hS1_ne id / 2 := min_le_left _ _
          linarith
        have hm1 : min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) ≤ (q k i0 : ℝ) := min_le_left _ _
        have hm2 : min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) ≤ 1 - (q k i0 : ℝ) := min_le_right _ _
        have hpos : 0 < min (q k i0 : ℝ) (1 - (q k i0 : ℝ)) := lt_min (hq01 k).1 (by linarith [(hq01 k).2])
        constructor <;> linarith
      · intro k₁ k₂ hne
        have hmem : |(q k₁ i0 : ℝ) - (q k₂ i0 : ℝ)| / 3 ∈ S2 :=
          Finset.mem_image.mpr ⟨(k₁, k₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
        have hle : ε ≤ |(q k₁ i0 : ℝ) - (q k₂ i0 : ℝ)| / 3 :=
          le_trans (min_le_right _ _) (Finset.inf'_le (f := id) hmem)
        have hpos : 0 < |(q k₁ i0 : ℝ) - (q k₂ i0 : ℝ)| :=
          abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (hqInj h)))
        linarith
    obtain ⟨ε, hεpos, hε01, hεsep⟩ := hε_ex

    let akInv (k : Fin (n + 1)) (t : Δ n) (ht : t ∈ region k) : Δ n :=
      (permSimplex (cyclePerm k.val (Nat.le_of_lt_succ k.isLt))).symm
        ⟨fun j => if j = k then (n + 1 : ℝ) * t k else t j - t k,
         fun j => by
           change ∀ r : Fin (n + 1), t k ≤ t r at ht
           dsimp only
           split_ifs
           · exact mul_nonneg (by positivity) (t.2.1 k)
           · exact sub_nonneg.mpr (ht j),
         by
           rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
           have herase : ∑ j ∈ Finset.univ.erase k,
               (if j = k then (n + 1 : ℝ) * t k else t j - t k) =
               (∑ j ∈ Finset.univ.erase k, t j) - (n : ℝ) * t k := by
             calc ∑ j ∈ Finset.univ.erase k, _
                 = ∑ j ∈ Finset.univ.erase k, (t j - t k) :=
                   Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
               _ = (∑ j ∈ Finset.univ.erase k, t j) - ∑ _j ∈ Finset.univ.erase k, t k :=
                   Finset.sum_sub_distrib _ _
               _ = _ := by
                   rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                     Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
           rw [herase]
           have htot : ∑ j : Fin (n + 1), t j = 1 := t.2.2
           rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
           linarith⟩
    have hak_inv : ∀ (k : Fin (n + 1)) (t : Δ n) (ht : t ∈ region k), akMap k (akInv k t ht) = t := by
      intro k t ht
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      change bkMap k 0 (permSimplex _ ((permSimplex _).symm _)) = t
      rw [Homeomorph.apply_symm_apply]
      ext j
      change (if j = k then ((1 - (0 : ℝ)) / (n + 1 : ℝ) + 0) *
          (if k = k then (n + 1 : ℝ) * t k else t k - t k)
        else (if j = k then (n + 1 : ℝ) * t k else t j - t k) +
          ((1 - (0 : ℝ)) / (n + 1 : ℝ)) * (if k = k then (n + 1 : ℝ) * t k else t k - t k)) = t j
      rw [if_pos rfl]
      split_ifs with hjk
      · subst j; field_simp [hn1] <;> ring
      · field_simp [hn1] <;> ring

    have huk_data : ∀ k : Fin (n + 1),
        let p := e.symm (q k)
        have hp_reg : p ∈ region k := by
          change ∀ j : Fin (n + 1), p k ≤ p j
          intro j
          by_cases hjk : j = k
          · rw [hjk]
          · exact le_of_lt ((hqReg k).2 j hjk)
        let uk := akInv k p hp_reg
        (∀ j : Fin (n + 1), 0 < uk j) ∧
        ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
          ∀ u : Δ n, dist u uk < lam → dist (e (akMap k u)) (q k) < ε := by
      intro k p hp_reg uk
      have huk_pos : ∀ j : Fin (n + 1), 0 < uk j := fun j => by
        let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
        change 0 < (if π.symm j = k then (n + 1 : ℝ) * p k else p (π.symm j) - p k)
        split_ifs with h
        · exact mul_pos (by positivity) (hqReg k).1
        · linarith [(hqReg k).2 (π.symm j) h]
      refine ⟨huk_pos, ?_⟩
      have hcont : Continuous (fun u : Δ n => e (akMap k u)) :=
        e.continuous_toFun.comp (akMap k).continuous
      obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := uk)) ε hεpos
      refine ⟨min 1 δ, lt_min zero_lt_one hδpos, min_le_left _ _, fun u hu => ?_⟩
      have hqeq : e (akMap k uk) = q k := by rw [hak_inv k p hp_reg, e.apply_symm_apply]
      rw [← hqeq]
      exact hball (lt_of_lt_of_le hu (min_le_right _ _))
    let uk (k : Fin (n + 1)) : Δ n :=
      akInv k (e.symm (q k)) (by
        change ∀ j : Fin (n + 1), e.symm (q k) k ≤ e.symm (q k) j
        intro j
        by_cases h : j = k
        · rw [h]
        · exact le_of_lt ((hqReg k).2 j h))
    let huk_pos (k : Fin (n + 1)) : ∀ j : Fin (n + 1), 0 < uk k j := (huk_data k).1
    let lam (k : Fin (n + 1)) : ℝ := Classical.choose (huk_data k).2
    have hlam_spec (k : Fin (n + 1)) : 0 < lam k ∧ lam k ≤ 1 ∧
        ∀ u : Δ n, dist u (uk k) < lam k → dist (e (akMap k u)) (q k) < ε :=
      Classical.choose_spec (huk_data k).2

    let expAt (k : Fin (n + 1)) (s : unitInterval) (t : Δ n) (ht : t ∈ region k) : Δ n :=
      akMap k (expandSimplex (uk k) (huk_pos k) (lam k) (hlam_spec k).1 (hlam_spec k).2.1
        (s, akInv k t ht))
    have hexp_overlap : ∀ (k : Fin (n + 1)) (s : unitInterval) (t : Δ n) (ht : t ∈ region k),
        ((∃ j : Fin (n + 1), t j = 0) ∨ (∃ k' : Fin (n + 1), k' ≠ k ∧ t ∈ region k')) →
        expAt k s t ht = t := by
      intro k s t ht hbd
      have hinv_bd : ∃ j : Fin (n + 1), akInv k t ht j = 0 := by
        let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
        rcases hbd with ⟨j, hj⟩ | ⟨k', hk'ne, hk'reg⟩
        · have htk : t k = 0 := le_antisymm (hj ▸ ht j) (t.2.1 k)
          refine ⟨π k, ?_⟩
          change (if π.symm (π k) = k then (n + 1 : ℝ) * t k else _) = 0
          simp [htk]
        · have hle1 : t k' ≤ t k := (show ∀ r, t k' ≤ t r from hk'reg) k
          have hle2 : t k ≤ t k' := (show ∀ r, t k ≤ t r from ht) k'
          have heq : t k' = t k := le_antisymm hle1 hle2
          refine ⟨π k', ?_⟩
          change (if π.symm (π k') = k then _ else t (π.symm (π k')) - t k) = 0
          rw [Equiv.symm_apply_apply, if_neg hk'ne, heq, sub_self]
      dsimp only [expAt]
      rw [expandSimplex_bd (uk k) (huk_pos k) (lam k) (hlam_spec k).1 (hlam_spec k).2.1 s hinv_bd,
        hak_inv k t ht]
    have hcover : ∀ t : Δ n, ∃ k : Fin (n + 1), t ∈ region k := fun t => by
      obtain ⟨k, hk⟩ := exists_eq_minCoord t
      exact ⟨k, fun j => hk ▸ minCoord_le t j⟩
    let pick (t : Δ n) := Classical.choose (hcover t)
    have hpick : ∀ t : Δ n, t ∈ region (pick t) := fun t => Classical.choose_spec (hcover t)
    let Efun : unitInterval × Δ n → Δ n := fun p => expAt (pick p.2) p.1 p.2 (hpick p.2)
    have hEfun_eq : ∀ (k : Fin (n + 1)) (s : unitInterval) (t : Δ n) (ht : t ∈ region k),
        Efun (s, t) = expAt k s t ht := by
      intro k s t ht
      change expAt (pick t) s t (hpick t) = expAt k s t ht
      by_cases hkk : k = pick t
      · subst k; rfl
      · rw [hexp_overlap (pick t) s t (hpick t) (Or.inr ⟨k, hkk, ht⟩),
            hexp_overlap k s t ht (Or.inr ⟨pick t, Ne.symm hkk, hpick t⟩)]
    have hE_cont : Continuous Efun := by
      refine continuous_of_closed_cover
        (A := fun k : Fin (n + 1) => setOf (fun p : unitInterval × Δ n => p.2 ∈ region k)) ?_ ?_ ?_
      · intro k
        have heq : setOf (fun p : unitInterval × Δ n => p.2 ∈ region k) =
            ⋂ r : Fin (n + 1), setOf (fun p : unitInterval × Δ n => p.2 k ≤ p.2 r) := by ext p; simp only [Set.mem_iInter]; rfl
        rw [heq]
        exact isClosed_iInter fun r =>
          isClosed_le ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))
            ((continuous_apply r).comp (continuous_subtype_val.comp continuous_snd))
      · ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨k, hk⟩ := exists_eq_minCoord p.2
        exact ⟨k, fun j => hk ▸ minCoord_le p.2 j⟩
      · intro k
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (setOf (fun p : unitInterval × Δ n => p.2 ∈ region k)).domRestrict Efun =
            fun p => expAt k p.1.1 p.1.2 p.2 := by
          funext p; exact hEfun_eq k p.1.1 p.1.2 p.2
        rw [heq]
        refine (akMap k).continuous.comp
          ((expandSimplex (uk k) (huk_pos k) (lam k) (hlam_spec k).1 (hlam_spec k).2.1).continuous.comp
            (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_))
        refine (permSimplex (cyclePerm k.val (Nat.le_of_lt_succ k.isLt))).continuous_invFun.comp
          (Continuous.subtype_mk (continuous_pi fun j => by
            split_ifs
            · exact continuous_const.mul ((continuous_apply k).comp
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
            · exact ((continuous_apply j).comp
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub
                ((continuous_apply k).comp
                  (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))) _)
    let E : C(unitInterval × Δ n, Δ n) := ⟨Efun, hE_cont⟩
    have hE0 : ∀ t : Δ n, E (0, t) = t := fun t => by
      obtain ⟨k, hk⟩ := exists_eq_minCoord t
      have ht : t ∈ region k := fun j => hk ▸ minCoord_le t j
      change Efun (0, t) = t
      rw [hEfun_eq k 0 t ht]
      dsimp only [expAt]
      rw [expandSimplex_zero, hak_inv k t ht]
    have hEbd : ∀ (s : unitInterval) (t : Δ n), (∃ j : Fin (n + 1), t j = 0) → E (s, t) = t := by
      intro s t hbd
      obtain ⟨k, hk⟩ := exists_eq_minCoord t
      have ht : t ∈ region k := fun j => hk ▸ minCoord_le t j
      change Efun (s, t) = t
      rw [hEfun_eq k s t ht]
      exact hexp_overlap k s t ht (Or.inl hbd)

    let g' : C(Δ n, X) := ⟨fun t => g (E (1, t)), g.continuous.comp (E.continuous.comp (Continuous.prodMk continuous_const continuous_id))⟩
    have hg'_bd : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → g' t = x₀ := fun t ht => by
      change g (E (1, t)) = x₀; rw [hEbd 1 t ht]; exact hg_bd t ht
    let gk' (k : Fin (n + 1)) : C(Δ n, X) :=
      ⟨fun t => gk k (E (1, t)), (gk k).continuous.comp (E.continuous.comp (Continuous.prodMk continuous_const continuous_id))⟩
    have hgk'_bd : ∀ k : Fin (n + 1), ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → gk' k t = x₀ := fun k t ht => by
      change gk k (E (1, t)) = x₀; rw [hEbd 1 t ht]; exact hgk_bd k t ht
    have hg_hom : phiOf hn0 g hg_bd = phiOf hn0 g' hg'_bd :=
      phiOf_eq_of_homotopy hn0 hg_bd hg'_bd (g.comp E)
        (fun t => by change g (E (0, t)) = g t; rw [hE0])
        (fun _ => rfl)
        (fun s t ht => by change g (E (s, t)) = x₀; rw [hEbd s t ht]; exact hg_bd t ht)
    have hgk_hom : ∀ k : Fin (n + 1), phiOf hn0 (gk k) (hgk_bd k) = phiOf hn0 (gk' k) (hgk'_bd k) := fun k =>
      phiOf_eq_of_homotopy hn0 (hgk_bd k) (hgk'_bd k) ((gk k).comp E)
        (fun t => by change gk k (E (0, t)) = gk k t; rw [hE0])
        (fun _ => rfl)
        (fun s t ht => by change gk k (E (s, t)) = x₀; rw [hEbd s t ht]; exact hgk_bd k t ht)

    let a (k : Fin (n + 1)) : ℝ := (q k i0 : ℝ) - ε
    let b (k : Fin (n + 1)) : ℝ := (q k i0 : ℝ) + ε
    have hg'_zero_outside : ∀ (k : Fin (n + 1)) (t : Δ n) (ht : t ∈ region k),
        ¬ (a k < (e t i0 : ℝ) ∧ (e t i0 : ℝ) < b k) → g' t = x₀ := by
      intro k t ht hout
      have hdist_ge : lam k ≤ dist (akInv k t ht) (uk k) := by
        by_contra hlt
        push Not at hlt
        have hde := (hlam_spec k).2.2 (akInv k t ht) hlt
        rw [hak_inv k t ht] at hde
        have hcoord : |(e t i0 : ℝ) - (q k i0 : ℝ)| < ε := by
          have hd := lt_of_le_of_lt (dist_le_pi_dist (e t) (q k) i0) hde
          change dist (e t i0 : ℝ) (q k i0 : ℝ) < ε at hd
          rw [Real.dist_eq] at hd
          exact hd
        have habs := abs_lt.mp hcoord
        exact hout ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
      obtain ⟨j, hj⟩ := expandSimplex_one_bd_of_dist_ge (uk k) (huk_pos k) (lam k)
        (hlam_spec k).1 (hlam_spec k).2.1 hdist_ge
      change g (Efun (1, t)) = x₀
      rw [hEfun_eq k 1 t ht]
      dsimp only [expAt]
      change τ (hornMap n (akMap k _)) = x₀
      rw [hornMap_akMap]
      exact hτ _ ((inSkel_faceMap n k.succ _).mpr ((inSkel_iff_bd _).mpr ⟨j, hj⟩))
    have hdisj_ab : ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → b k₁ < a k₂ ∨ b k₂ < a k₁ := by
      intro k₁ k₂ hne
      have hsep := hεsep k₁ k₂ hne
      rcases le_total (q k₁ i0 : ℝ) (q k₂ i0 : ℝ) with h | h
      · left; rw [abs_of_nonpos (by linarith)] at hsep; dsimp [a, b]; linarith
      · right; rw [abs_of_nonneg (by linarith)] at hsep; dsimp [a, b]; linarith
    have hprod := prod_of_disjoint_slabs hn (Finset.univ : Finset (Fin (n + 1))) a b
      (fun k _ => ⟨(hε01 k).1, by dsimp [a, b]; linarith, (hε01 k).2⟩)
      (fun k₁ _ k₂ _ hne => hdisj_ab k₁ k₂ hne)
      (toGenLoop hn0 g' hg'_bd)
      (fun u hu => by
        let t := e.symm u
        obtain ⟨k, hk⟩ := exists_eq_minCoord t
        have ht : t ∈ region k := fun j => hk ▸ minCoord_le t j
        have hout := hu k (Finset.mem_univ k)
        rw [show u = e t from (e.apply_symm_apply u).symm] at hout
        exact hg'_zero_outside k t ht hout)
      (fun k => toGenLoop hn0 (gk' k) (hgk'_bd k))
      (fun k _ u => by
        let t := e.symm u
        have hu_eq : e t = u := e.apply_symm_apply u
        change gk k (Efun (1, t)) = if a k ≤ (u i0 : ℝ) ∧ (u i0 : ℝ) ≤ b k then g' t else x₀
        obtain ⟨j, hj⟩ := exists_eq_minCoord t
        have htj : t ∈ region j := fun r => hj ▸ minCoord_le t r
        have hEj : Efun (1, t) ∈ region j := by
          rw [hEfun_eq j 1 t htj]; exact akMap_mem_region j _
        by_cases hjk : j = k
        · subst hjk
          change (if Efun (1, t) ∈ region j then g (Efun (1, t)) else x₀) = _
          rw [if_pos hEj]
          split_ifs with hslab
          · rfl
          · exact hg'_zero_outside j t htj (fun h => hslab ⟨le_of_lt (hu_eq ▸ h.1), le_of_lt (hu_eq ▸ h.2)⟩)
        · have hL : gk k (Efun (1, t)) = x₀ := by
            change (if Efun (1, t) ∈ region k then g (Efun (1, t)) else x₀) = x₀
            split_ifs with hk'
            · exact hg_overlap k j (Efun (1, t)) (Ne.symm hjk) hk' hEj
            · rfl
          rw [hL]
          split_ifs with hslab
          · symm
            refine hg'_zero_outside j t htj ?_
            intro h
            rw [hu_eq] at h
            rcases hdisj_ab k j (Ne.symm hjk) with hlt | hlt
            · linarith [hslab.2, h.1]
            · linarith [hslab.1, h.2]
          · rfl)
    rw [hg_hom]
    simp_rw [hgk_hom]
    exact hprod

  have hterm : ∀ k : Fin (n + 1),
      phiOf hn0 (gk k) (hgk_bd k) =
      (phiOf hn0 (τ.comp (faceMap k.succ))
        (fun t ht => hτ _ ((inSkel_faceMap n k.succ t).mpr ((inSkel_iff_bd t).mpr ht)))) ^
        ((-1 : ℤ) ^ k.val) := by
    intro k
    let π := cyclePerm k.val (Nat.le_of_lt_succ k.isLt)
    let f_k : C(Δ n, X) := (τ.comp (faceMap k.succ)).comp
      ⟨(permSimplex π).symm, (permSimplex π).continuous_invFun⟩
    have hf_k : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → f_k t = x₀ := fun t ⟨m, hm⟩ =>
      hτ _ ((inSkel_faceMap n k.succ _).mpr ((inSkel_iff_bd _).mpr ⟨π m, by
        change t (π.symm (π m)) = 0; simpa using hm⟩))
    have hbk : phiOf hn0 (gk k) (hgk_bd k) = phiOf hn0 f_k hf_k := by
      refine phiOf_bkMap_zero hn0 k f_k hf_k (gk k) ?_ ?_ (hgk_bd k)
      · intro u
        have hmem : bkMap k 0 u ∈ region k := by
          have : bkMap k 0 u = akMap k ((permSimplex π).symm u) := by
            change bkMap k 0 u = bkMap k 0 (permSimplex π ((permSimplex π).symm u))
            rw [Homeomorph.apply_symm_apply]
          rw [this]; exact akMap_mem_region k _
        change (if bkMap k 0 u ∈ region k then τ (hornMap n (bkMap k 0 u)) else x₀) = f_k u
        rw [if_pos hmem]
        have heq : bkMap k 0 u = akMap k ((permSimplex π).symm u) := by
          change bkMap k 0 u = bkMap k 0 (permSimplex π ((permSimplex π).symm u))
          rw [Homeomorph.apply_symm_apply]
        rw [heq, hornMap_akMap]
        rfl
      · intro t ht
        change (if t ∈ region k then g t else x₀) = x₀
        rw [if_neg ht]
    rw [hbk]
    exact phiOf_cyclePerm_symm hn k.val (Nat.le_of_lt_succ k.isLt) (τ.comp (faceMap k.succ)) _

  have hprod_eq : phiOf hn0 (τ.comp (faceMap 0))
      (fun t ht => hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht))) =
      ∏ k : Fin (n + 1),
        (phiOf hn0 (τ.comp (faceMap k.succ))
          (fun t ht => hτ _ ((inSkel_faceMap n k.succ t).mpr ((inSkel_iff_bd t).mpr ht)))) ^
          ((-1 : ℤ) ^ k.val) := by
    rw [phiOf_faceMap_zero_eq_hornMap hn0 τ hτ, hadd]
    exact Finset.prod_congr rfl fun k _ => hterm k
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ]
  have hsum_add : Additive.ofMul (phiOf hn0 (τ.comp (faceMap 0))
      (fun t ht => hτ _ ((inSkel_faceMap n 0 t).mpr ((inSkel_iff_bd t).mpr ht)))) =
      ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val •
        Additive.ofMul (phiOf hn0 (τ.comp (faceMap k.succ))
          (fun t ht => hτ _ ((inSkel_faceMap n k.succ t).mpr ((inSkel_iff_bd t).mpr ht)))) := by
    rw [hprod_eq, ofMul_prod]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ofMul_zpow _ _
  rw [hsum_add, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  rw [pow_succ, mul_neg_one, neg_zsmul, add_neg_cancel]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
lemma homology_eq_bridge
    {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] (y₀ : Y) (x₀ : X)
    (n : ℕ) (hn : 2 ≤ n) [Nontrivial (Fin n)]
    (g₁ g₀ : C(Y, X)) (hg₁ : g₁ y₀ = x₀) (hg₀ : g₀ y₀ = x₀)
    (hH : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g₁) =
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g₀))
    (r_n : C(Δ n, X) → C(Δ n, X))
    (Φ : C(Δ n, X) → HomotopyGroup.Pi n X x₀)
    (hmiracle : ∀ τ : C(Δ (n + 1), X),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Additive.ofMul (Φ (r_n (τ.comp (faceMap i)))) = 0)
    (σ₀ : C(Δ n, Y)) (hσ₀ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ₀ t = y₀) :
    Additive.ofMul (Φ (r_n (g₁.comp σ₀))) = Additive.ofMul (Φ (r_n (g₀.comp σ₀))) := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let SY : SSet.{0} := TopCat.toSSet.obj (TopCat.of Y)
  let SX : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)
  let KY : ChainComplex (ModuleCat.{0} ℤ) ℕ := SY.chainComplex R
  let KX : ChainComplex (ModuleCat.{0} ℤ) ℕ := SX.chainComplex R
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Additive (HomotopyGroup.Pi n X x₀))
  let toSimpX (m : ℕ) (σ : SX _⦋m⦌) : C(Δ m, X) :=
    TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋m⦌) σ
  let ψ : KX.X n ⟶ A := Sigma.desc fun (σ : SX _⦋n⦌) =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Additive (HomotopyGroup.Pi n X x₀))
      (Additive.ofMul (Φ (r_n (toSimpX n σ)))))
  have hψ_d : KX.d (n + 1) n ≫ ψ = 0 := by
    apply SX.chainComplex_hom_ext
    intro τ
    rw [comp_zero, SX.ιChainComplex_d_assoc, Preadditive.sum_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, ModuleCat.hom_zero, LinearMap.zero_apply]
    have hterm : ∀ i : Fin (n + 2),
        ((SX.ιChainComplex (SX.δ i τ) ≫ ψ).hom : ℤ →ₗ[ℤ] _) (1 : ℤ) =
        Additive.ofMul (Φ (r_n ((toSimpX (n + 1) τ).comp (faceMap i)))) := by
      intro i
      change ((Sigma.ι (fun _ : SX _⦋n⦌ => R) (SX.δ i τ) ≫ ψ).hom) 1 = _
      rw [Sigma.ι_desc]
      change (LinearMap.toSpanSingleton ℤ (Additive (HomotopyGroup.Pi n X x₀))
        (Additive.ofMul (Φ (r_n (toSimpX n (SX.δ i τ)))))) 1 = _
      rw [LinearMap.toSpanSingleton_apply_one]
      change Additive.ofMul (Φ (r_n (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)))) = _
      rw [toSSetObjEquiv_delta]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => congrArg (fun a : Additive (HomotopyGroup.Pi n X x₀) => (-1 : ℤ) ^ i.val • a) (hterm i))
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (hsum.trans (hmiracle (toSimpX (n + 1) τ)))
    change ψ.hom ((-1 : ℤ) ^ i.val • ((SX.ιChainComplex (SX.δ i τ) : R ⟶ KX.X n).hom 1)) =
      (-1 : ℤ) ^ i.val • (SX.ιChainComplex (SX.δ i τ) ≫ ψ).hom 1
    rw [map_zsmul]
    rfl
  let cY : C(Δ n, Y) := ContinuousMap.const (Δ n) y₀
  let s_σ : SY _⦋n⦌ := (TopCat.toSSetObjEquiv (TopCat.of Y) (.op ⦋n⦌)).symm σ₀
  let s_c : SY _⦋n⦌ := (TopCat.toSSetObjEquiv (TopCat.of Y) (.op ⦋n⦌)).symm cY
  let zY : R ⟶ KY.X n := SY.ιChainComplex s_σ - SY.ιChainComplex s_c
  have hz_d : zY ≫ KY.d n (n - 1) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    change (SY.ιChainComplex s_σ - SY.ιChainComplex s_c) ≫ (SY.chainComplex R).d (m + 1) m = 0
    simp only [Preadditive.sub_comp, SY.ιChainComplex_d, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) (.op ⦋m⦌)).injective
    rw [toSSetObjEquiv_delta, toSSetObjEquiv_delta]
    simp only [s_σ, s_c, Equiv.apply_symm_apply]
    ext t
    exact hσ₀ (faceMap i t) ⟨i, faceMap_apply_self i t⟩
  let f₁ : KY ⟶ KX := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g₁)) R
  let f₀ : KY ⟶ KX := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g₀)) R
  have hhom_eq : HomologicalComplex.homologyMap f₁ n = HomologicalComplex.homologyMap f₀ n := hH
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n by simp)
  have hnext : (ComplexShape.down ℕ).next n = n - 1 :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel n (n - 1) by simp; omega)
  have hfactor : ∀ (f : KY ⟶ KX),
      zY ≫ f.f n ≫ ψ =
      KY.liftCycles zY (n - 1) hnext hz_d ≫ KY.homologyπ n ≫
      HomologicalComplex.homologyMap f n ≫ KX.homologyι n ≫
      KX.descOpcycles ψ (n + 1) hprev hψ_d := by
    intro f
    have h1 : KY.liftCycles zY (n - 1) hnext hz_d ≫ KY.iCycles n = zY := KY.liftCycles_i _ _ _ _
    have h2 : KX.pOpcycles n ≫ KX.descOpcycles ψ (n + 1) hprev hψ_d = ψ := KX.p_descOpcycles _ _ _ _
    calc zY ≫ f.f n ≫ ψ
        = (KY.liftCycles zY (n - 1) hnext hz_d ≫ KY.iCycles n) ≫ f.f n ≫
            (KX.pOpcycles n ≫ KX.descOpcycles ψ (n + 1) hprev hψ_d) := by rw [h1, h2]
      _ = KY.liftCycles zY (n - 1) hnext hz_d ≫ (KY.iCycles n ≫ f.f n) ≫
            KX.pOpcycles n ≫ KX.descOpcycles ψ (n + 1) hprev hψ_d := by simp only [Category.assoc]
      _ = KY.liftCycles zY (n - 1) hnext hz_d ≫ (HomologicalComplex.cyclesMap f n ≫ KX.iCycles n) ≫
            KX.pOpcycles n ≫ KX.descOpcycles ψ (n + 1) hprev hψ_d := by rw [HomologicalComplex.cyclesMap_i]
      _ = KY.liftCycles zY (n - 1) hnext hz_d ≫ HomologicalComplex.cyclesMap f n ≫
            (KX.iCycles n ≫ KX.pOpcycles n) ≫ KX.descOpcycles ψ (n + 1) hprev hψ_d := by simp only [Category.assoc]
      _ = KY.liftCycles zY (n - 1) hnext hz_d ≫ (HomologicalComplex.cyclesMap f n ≫ KX.homologyπ n) ≫
            KX.homologyι n ≫ KX.descOpcycles ψ (n + 1) hprev hψ_d := by
          simp only [← KX.homology_π_ι, Category.assoc]
      _ = KY.liftCycles zY (n - 1) hnext hz_d ≫ (KY.homologyπ n ≫ HomologicalComplex.homologyMap f n) ≫
            KX.homologyι n ≫ KX.descOpcycles ψ (n + 1) hprev hψ_d := by rw [HomologicalComplex.homologyπ_naturality]
      _ = _ := by simp only [Category.assoc]
  have hcomp : zY ≫ f₁.f n ≫ ψ = zY ≫ f₀.f n ≫ ψ := by
    rw [hfactor f₁, hfactor f₀, hhom_eq]
  have heval_map : ∀ (g : C(Y, X)) (s : SY _⦋n⦌),
      ((SY.ιChainComplex s ≫ (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) R).f n ≫ ψ).hom) (1 : ℤ) =
      Additive.ofMul (Φ (r_n (g.comp (TopCat.toSSetObjEquiv (TopCat.of Y) (.op ⦋n⦌) s)))) := by
    intro g s
    rw [← Category.assoc, SSet.ι_chainComplexMap_f]
    change ((Sigma.ι (fun _ : SX _⦋n⦌ => R) _ ≫ ψ).hom) 1 = _
    rw [Sigma.ι_desc]
    change (LinearMap.toSpanSingleton ℤ (Additive (HomotopyGroup.Pi n X x₀))
      (Additive.ofMul (Φ (r_n (toSimpX n ((TopCat.toSSet.map (TopCat.ofHom g)).app (.op ⦋n⦌) s)))))) 1 = _
    rw [LinearMap.toSpanSingleton_apply_one]
    rfl
  have heq1 := congrArg (fun h : R ⟶ A => h.hom (1 : ℤ)) hcomp
  simp only [zY, Preadditive.sub_comp, ModuleCat.hom_sub, LinearMap.sub_apply] at heq1
  rw [heval_map g₁ s_σ, heval_map g₁ s_c, heval_map g₀ s_σ, heval_map g₀ s_c] at heq1
  simp only [s_σ, s_c, Equiv.apply_symm_apply] at heq1
  have hc_eq : g₁.comp cY = g₀.comp cY := by ext t; exact hg₁.trans hg₀.symm
  rw [hc_eq] at heq1
  exact sub_left_inj.mp heq1

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1500000 in
theorem hurewicz_eq_of_homology_eq
    {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] (y₀ : Y) (x₀ : X) (n : ℕ)
    (hn : 2 ≤ n)
    (hpc : PathConnectedSpace X)
    (hpi : ∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (HomotopyGroup.Pi k X x₀))
    (g₁ g₀ : C(Y, X)) (hg₁ : g₁ y₀ = x₀) (hg₀ : g₀ y₀ = x₀)
    (hH : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g₁) =
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g₀))
    (σ₀ : C(Δ n, Y)) (hσ₀ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ₀ t = y₀) :
    ∃ H : C(unitInterval × Δ n, X),
      (∀ t : Δ n, H (0, t) = g₁ (σ₀ t)) ∧
      (∀ t : Δ n, H (1, t) = g₀ (σ₀ t)) ∧
      (∀ (s : unitInterval) (t : Δ n), (∃ j : Fin (n + 1), t j = 0) → H (s, t) = x₀) := by
  have hn0 : 0 < n := by omega
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨D⟩ := exists_defFamily x₀ n (by omega) hpc hpi (n + 1)
  let r_n (σ : C(Δ n, X)) : C(Δ n, X) :=
    ⟨fun t => D.H n (Nat.le_succ n) σ (t, 1),
     (D.H n (Nat.le_succ n) σ).continuous.comp (Continuous.prodMk continuous_id continuous_const)⟩
  let r_np1 (τ : C(Δ (n + 1), X)) : C(Δ (n + 1), X) :=
    ⟨fun t => D.H (n + 1) le_rfl τ (t, 1),
     (D.H (n + 1) le_rfl τ).continuous.comp (Continuous.prodMk continuous_id continuous_const)⟩
  have hr_n_bd : ∀ σ : C(Δ n, X), ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → r_n σ t = x₀ :=
    fun σ t ht => D.at_one n (Nat.le_succ n) σ t ((inSkel_iff_bd t).mpr ht)
  have hr_np1_skel : ∀ τ : C(Δ (n + 1), X), ∀ t : Δ (n + 1), inSkel n t → r_np1 τ t = x₀ :=
    fun τ t ht => D.at_one (n + 1) le_rfl τ t ht
  have hr_face : ∀ (τ : C(Δ (n + 1), X)) (i : Fin (n + 2)),
      r_n (τ.comp (faceMap i)) = (r_np1 τ).comp (faceMap i) := fun τ i => by
    ext t; exact (D.face_compat n le_rfl τ i t 1).symm
  have hr_n_id : ∀ σ : C(Δ n, X), (∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ t = x₀) →
      r_n σ = σ := fun σ hσ => by
    ext t; exact D.const_of_skel n (Nat.le_succ n) σ (fun u hu => hσ u ((inSkel_iff_bd u).mp hu)) t 1
  let Φ (σ : C(Δ n, X)) : HomotopyGroup.Pi n X x₀ := phiOf hn0 (r_n σ) (hr_n_bd σ)
  have hΦ_eq : ∀ (σ : C(Δ n, X)) (hσ : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → σ t = x₀),
      Φ σ = phiOf hn0 σ hσ := fun σ hσ => by
    dsimp only [Φ]; have heq := hr_n_id σ hσ; congr 1
  have hmiracle : ∀ τ : C(Δ (n + 1), X),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Additive.ofMul (Φ (r_n (τ.comp (faceMap i)))) = 0 := by
    intro τ
    have hm := miracle_lemma hn (r_np1 τ) (hr_np1_skel τ)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hm
    congr 2; rw [hr_face τ i]; exact hΦ_eq ((r_np1 τ).comp (faceMap i)) _
  have hbridge := homology_eq_bridge y₀ x₀ n hn g₁ g₀ hg₁ hg₀ hH r_n Φ hmiracle σ₀ hσ₀
  have hbd1 : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → (g₁.comp σ₀) t = x₀ := fun t ht => by
    change g₁ (σ₀ t) = x₀; rw [hσ₀ t ht, hg₁]
  have hbd0 : ∀ t : Δ n, (∃ j : Fin (n + 1), t j = 0) → (g₀.comp σ₀) t = x₀ := fun t ht => by
    change g₀ (σ₀ t) = x₀; rw [hσ₀ t ht, hg₀]
  rw [hr_n_id _ hbd1, hr_n_id _ hbd0, hΦ_eq _ hbd1, hΦ_eq _ hbd0] at hbridge
  have hpi_eq : phiOf hn0 (g₁.comp σ₀) hbd1 = phiOf hn0 (g₀.comp σ₀) hbd0 :=
    Additive.ofMul.injective hbridge
  have hrel : ContinuousMap.HomotopicRel (toGenLoop hn0 (g₁.comp σ₀) hbd1).1
      (toGenLoop hn0 (g₀.comp σ₀) hbd0).1 (Cube.boundary (Fin n)) :=
    Quotient.exact hpi_eq
  obtain ⟨Hcube⟩ := hrel
  let e := simplexEquivCube hn0
  refine ⟨⟨fun p => Hcube (p.1, e p.2),
    Hcube.continuous.comp (Continuous.prodMk continuous_fst (e.continuous_toFun.comp continuous_snd))⟩,
    ?_, ?_, ?_⟩
  · intro t
    exact (Hcube.map_zero_left (e t)).trans (congrArg (fun u => g₁ (σ₀ u)) (e.symm_apply_apply t))
  · intro t
    exact (Hcube.map_one_left (e t)).trans (congrArg (fun u => g₀ (σ₀ u)) (e.symm_apply_apply t))
  · intro s t ht
    have hebd : e t ∈ Cube.boundary (Fin n) := (simplexEquivCube_boundary_iff hn0 t).mpr ht
    exact (Hcube.prop' s (e t) hebd).trans ((toGenLoop hn0 (g₁.comp σ₀) hbd1).2 (e t) hebd)

end FinalAssembly

end ScratchHurewicz

end OMA.P_mo_361723_R1_H4_R1_H3_R1_H1

section StdSimplexHelpers

open scoped BigOperators

namespace stdSimplex

@[simp] private theorem weights_nonneg {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) (i : ι) :
    0 ≤ x.val i := x.2.1 i

@[simp] private theorem total_of_fintype {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) :
    ∑ i, x.val i = 1 := x.2.2

private noncomputable abbrev single {R X : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype X] [DecidableEq X] (x : X) : stdSimplex R X := vertex (S := R) x

@[simp] private theorem weights_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (single (R := ℝ) x).val = Pi.single x 1 := rfl

private theorem map_single {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : X) (f : X → Y) : map f (single (R := ℝ) x) = single (R := ℝ) (f x) := map_vertex f x

@[simp] private theorem weights_barycenter_apply {M : Type*} [Fintype M] [Nonempty M] (i : M) :
    (barycenter : stdSimplex ℝ M).val i = (Fintype.card M : ℝ)⁻¹ := rfl

end stdSimplex

end StdSimplexHelpers

namespace OMA.P_mo_361723_R1_H4_R1_H3_R1_H1

namespace ScratchWedge

noncomputable section

section
open Topology CategoryTheory AlgebraicTopology

def integralSingularHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)

theorem integralSingularHomology_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    (integralSingularHomology n).map f = (integralSingularHomology n).map g :=
  H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n

theorem integralSingularHomology_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) {n : ℕ} (hn : n ≠ 0) :
    (integralSingularHomology n).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let f : TopCat.of X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : TopCat.of PUnit ⟶ TopCat.of Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  have he : TopCat.ofHom (ContinuousMap.const X y) = f ≫ g := rfl
  rw [he, Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) hn
  have hf : (integralSingularHomology n).map f = 0 := hz.eq_of_tgt _ _
  rw [hf, Limits.zero_comp]

end

section
open CategoryTheory Limits AlgebraicTopology

def integralSingularChains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)

def subspaceInclusion {X : Type} [TopologicalSpace X] (U : Set X) :
    TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance {X : Type} [TopologicalSpace X] (U : Set X) : Mono (subspaceInclusion U) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

end

section
open CategoryTheory Limits ContinuousMap

def integralHomologyHomotopyIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (integralSingularHomology n).obj (TopCat.of X) ≅
      (integralSingularHomology n).obj (TopCat.of Y) where
  hom := (integralSingularHomology n).map (TopCat.ofHom e.toFun)
  inv := (integralSingularHomology n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.left_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)
  inv_hom_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.right_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)

theorem integralSingularHomology_isZero_contractible (X : Type)
    [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralSingularHomology n).obj (TopCat.of X)) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  rw [IsZero.iff_id_eq_zero]
  have h := integralSingularHomology_homotopy
    (f := TopCat.ofHom (ContinuousMap.id X))
    (g := TopCat.ofHom (ContinuousMap.const X x)) H n
  change (integralSingularHomology n).map (𝟙 (TopCat.of X)) = _ at h
  rw [CategoryTheory.Functor.map_id, integralSingularHomology_const x hn] at h
  exact h

end

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

def integralSimplicialChains : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)

instance integralSimplicialChains_preservesColimitsOfShape
    (J : Type) [SmallCategory J] : PreservesColimitsOfShape J integralSimplicialChains := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape J
    ((evaluation _ (Type 0)).obj (Opposite.op ⦋n⦌) ⋙
      sigmaConst.obj (ModuleCat.of ℤ ℤ))
  infer_instance

instance integralSimplicialChains_preservesMonomorphisms :
    integralSimplicialChains.PreservesMonomorphisms where
  preserves f _ := by
    unfold integralSimplicialChains
    dsimp [SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono
    apply +allowSynthFailures Functor.map_mono
    change ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type 0) (ModuleCat ℤ)).obj
      (sigmaConst.obj (ModuleCat.of ℤ ℤ))).PreservesMonomorphisms
    infer_instance

variable {X : SSet.{0}} (U V : X.Subcomplex)

theorem subcomplexChains_isPushout :
    IsPushout
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_right : U ⊓ V ≤ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  apply integralSimplicialChains.map_isPushout
  exact SSet.Subcomplex.BicartSq.isPushout { sup_eq := rfl, inf_eq := rfl }

def subcomplexChainSequence : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  (subcomplexChains_isPushout U V).shortComplex

theorem subcomplexChainSequence_shortExact : (subcomplexChainSequence U V).ShortExact := by
  have hm : Mono (subcomplexChainSequence U V).f := by
    have hm₁ : Mono (integralSimplicialChains.map
        (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) :=
      integralSimplicialChains.map_mono _
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (subcomplexChainSequence U V).g :=
    (subcomplexChains_isPushout U V).epi_shortComplex_g
  exact { exact := (subcomplexChains_isPushout U V).exact_shortComplex }

def subcomplexRelativeChainIso :
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) ≅
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  let sq := subcomplexChains_isPushout U V
  haveI := isIso_cokernel_map_of_isPushout sq
  exact asIso (cokernel.map _ _ _ _ sq.w)

end

variable {X : Type} [TopologicalSpace X]

def singularSimplexMap (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    C(SimplexCategory.toTop.obj n.unop, X) :=
  (show SimplexCategory.toTop.obj n.unop ⟶ TopCat.of X from σ.down).hom

def singularSubset (U : Set X) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (subspaceInclusion U))

theorem mem_singularSubset_iff (U : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U).obj n ↔ ∀ p, singularSimplexMap n σ p ∈ U := by
  constructor
  · rintro ⟨τ, rfl⟩ p
    exact (singularSimplexMap n τ p).property
  · intro h
    refine ⟨ULift.up (TopCat.ofHom ⟨fun p => ⟨singularSimplexMap n σ p, h p⟩,
      (singularSimplexMap n σ).continuous.subtype_mk _⟩), ?_⟩
    rfl

theorem singularSubset_mono {U V : Set X} (h : U ⊆ V) :
    singularSubset U ≤ singularSubset V := by
  intro n σ hσ
  rw [mem_singularSubset_iff] at hσ ⊢
  exact fun p => h (hσ p)

theorem singularSubset_inter (U V : Set X) :
    singularSubset (U ∩ V) = singularSubset U ⊓ singularSubset V := by
  ext n σ
  rw [mem_singularSubset_iff]
  change (∀ p, singularSimplexMap n σ p ∈ U ∩ V) ↔
    σ ∈ (singularSubset U).obj n ∧ σ ∈ (singularSubset V).obj n
  simp only [Set.mem_inter_iff, mem_singularSubset_iff]
  exact forall_and

theorem singularSubset_univ : singularSubset (Set.univ : Set X) = ⊤ := by
  ext n σ
  simp [mem_singularSubset_iff]

def singularSubsetIso (U : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (singularSubset U).toSSet := by
  have : Mono (TopCat.toSSet.map (subspaceInclusion U)) :=
    TopCat.toSSet.map_mono _
  let e := asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (subspaceInclusion U)))
  exact e

@[simp] theorem singularSubsetIso_hom_ι (U : Set X) :
    (singularSubsetIso U).hom ≫ (singularSubset U).ι =
      TopCat.toSSet.map (subspaceInclusion U) := rfl

@[simp] theorem singularSubsetIso_hom_ι_assoc : type_of% (reassoc_of% @singularSubsetIso_hom_ι) :=
  @(reassoc_of% @singularSubsetIso_hom_ι)

def singularSubsetChainsIso (U : Set X) :
    integralSingularChains.obj (TopCat.of U) ≅
      integralSimplicialChains.obj (singularSubset U).toSSet :=
  integralSimplicialChains.mapIso (singularSubsetIso U)

def smallSingularSet (U V : Set X) : SSet.{0} :=
  (singularSubset U ⊔ singularSubset V).toSSet

def smallSingularChains (U V : Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  integralSimplicialChains.obj (smallSingularSet U V)

def smallSingularChainInclusion (U V : Set X) :
    smallSingularChains U V ⟶ integralSingularChains.obj (TopCat.of X) :=
  integralSimplicialChains.map (singularSubset U ⊔ singularSubset V).ι

instance (U V : Set X) : Mono (smallSingularChainInclusion U V) := by
  exact integralSimplicialChains.map_mono (singularSubset U ⊔ singularSubset V).ι

theorem mem_smallSingularSet_iff (U V : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U ⊔ singularSubset V).obj n ↔
      (∀ p, singularSimplexMap n σ p ∈ U) ∨
      (∀ p, singularSimplexMap n σ p ∈ V) := by
  change (σ ∈ (singularSubset U).obj n ∨ σ ∈ (singularSubset V).obj n) ↔ _
  simp only [mem_singularSubset_iff]

def smallSingularChainSequence (U V : Set X) :=
  subcomplexChainSequence (singularSubset U) (singularSubset V)

theorem smallSingularChainSequence_shortExact (U V : Set X) :
    (smallSingularChainSequence U V).ShortExact :=
  subcomplexChainSequence_shortExact _ _

end

open CategoryTheory Topology Filter
section
variable {P X : Type} [PseudoMetricSpace P] [CompactSpace P] [TopologicalSpace X]

theorem continuousMap_cover_mesh (σ : C(P, X)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ a ∈ U) ∨ (∀ a ∈ s, σ a ∈ V) := by
  let c : Bool → Set P := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
  have hc : ∀ b, IsOpen (c b) := by
    intro b
    cases b
    · exact hV.preimage σ.continuous
    · exact hU.preimage σ.continuous
  have hcover : (Set.univ : Set P) ⊆ ⋃ b, c b := by
    intro p _
    have hp : σ p ∈ U ∪ V := by rw [hUV]; trivial
    rcases hp with hp | hp
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
    · exact Set.mem_iUnion.mpr ⟨false, hp⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcover
  refine ⟨δ, hδ, fun s hs => ?_⟩
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := hball a (Set.mem_univ _)
    have hin : ∀ p ∈ s, p ∈ c b := fun p hp => hb (hs p hp a ha)
    cases b
    · exact Or.inr hin
    · exact Or.inl hin
  · exact Or.inl (fun a ha => (he ⟨a, ha⟩).elim)

theorem finite_continuousMaps_cover_mesh {ι : Type} (F : Finset ι) (σ : ι → C(P, X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ i ∈ F, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨δ, hδ, hsmall⟩ := continuousMap_cover_mesh (σ i) U V hU hV hUV
    obtain ⟨ε, hε, hF⟩ := ih
    refine ⟨min δ ε, lt_min hδ hε, fun j hj s hs => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hsmall s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_left _ _))
    · exact hF j hj s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_right _ _))

theorem finite_continuousMaps_eventually_small {ι : Type} (F : Finset ι)
    (σ : ι → C(P, X)) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (L c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ i ∈ F, ∀ s : Set P,
      (∀ a ∈ s, ∀ b ∈ s, dist a b ≤ L * c ^ k) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  obtain ⟨δ, hδ, hmesh⟩ := finite_continuousMaps_cover_mesh F σ U V hU hV hUV
  have hlim : Tendsto (fun k : ℕ => L * c ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).const_mul L
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun k hk i hi s hs => hmesh i hi s
    (fun a ha b hb => (hs a ha b hb).trans_lt (hN k hk))⟩

open Simplicial
variable {X : Type} [TopologicalSpace X]

theorem singularSimplices_cover_mesh (n : ℕ)
    (F : Finset ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ σ ∈ F, ∀ s : Set (stdSimplex ℝ (Fin (n+1))),
      (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ U) ∨
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ V) :=
  finite_continuousMaps_cover_mesh F (TopCat.toSSetObjEquiv _ _) U V hU hV hUV

end

section
open CategoryTheory Limits AlgebraicTopology

section
variable {X : Type} [TopologicalSpace X]

def subspaceInclusionOfLE {U V : Set X} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

instance {U V : Set X} (h : U ⊆ V) : Mono (subspaceInclusionOfLE h) := by
  apply (TopCat.mono_iff_injective _).mpr
  intro a b he
  exact Subtype.ext (congrArg (fun z : V => z.val) he)

@[simp] theorem subspaceInclusionOfLE_comp {U V : Set X} (h : U ⊆ V) :
    subspaceInclusionOfLE h ≫ subspaceInclusion V = subspaceInclusion U := rfl

@[simp] theorem subspaceInclusionOfLE_comp_assoc : type_of% (reassoc_of% @subspaceInclusionOfLE_comp) :=
  @(reassoc_of% @subspaceInclusionOfLE_comp)

theorem singularSubsetIso_naturality {U V : Set X} (h : U ⊆ V) :
    (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE (singularSubset_mono h) =
      TopCat.toSSet.map (subspaceInclusionOfLE h) ≫ (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [← Functor.map_comp, Category.assoc]

def singularIntersectionIso (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)) ≅ (singularSubset U ⊓ singularSubset V).toSSet :=
  singularSubsetIso (U ∩ V) ≪≫ SSet.Subcomplex.eqToIso (singularSubset_inter U V)

theorem singularIntersectionIso_left (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_left =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) ≫
        (singularSubsetIso U).hom := by
  apply (cancel_mono (singularSubset U).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

theorem singularIntersectionIso_right (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_right =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)) ≫
        (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

def singularIntoSmallLeft (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ⟶ smallSingularSet U V :=
  (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE le_sup_left

def singularIntoSmallRight (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ⟶ smallSingularSet U V :=
  (singularSubsetIso V).hom ≫ SSet.Subcomplex.homOfLE le_sup_right

theorem smallSingularSet_isPushout (U V : Set X) :
    IsPushout
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularIntoSmallLeft U V) (singularIntoSmallRight U V) := by
  have h := SSet.Subcomplex.BicartSq.isPushout
    (X := TopCat.toSSet.obj (TopCat.of X))
    (A₁ := singularSubset U ⊓ singularSubset V)
    (A₂ := singularSubset U) (A₃ := singularSubset V)
    (A₄ := singularSubset U ⊔ singularSubset V) { sup_eq := rfl, inf_eq := rfl }
  exact h.of_iso' (singularIntersectionIso U V) (singularSubsetIso U)
    (singularSubsetIso V) (Iso.refl _) (singularIntersectionIso_left U V)
    (singularIntersectionIso_right U V) (Category.comp_id (singularIntoSmallLeft U V)).symm
    (Category.comp_id (singularIntoSmallRight U V)).symm

def singularChainsIntoSmallLeft (U V : Set X) :
    integralSingularChains.obj (TopCat.of U) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallLeft U V)

def singularChainsIntoSmallRight (U V : Set X) :
    integralSingularChains.obj (TopCat.of V) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallRight U V)

@[simp] theorem singularChainsIntoSmallLeft_inclusion (U V : Set X) :
    singularChainsIntoSmallLeft U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion U) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallLeft]
  rfl

@[simp] theorem singularChainsIntoSmallLeft_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallLeft_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallLeft_inclusion)

@[simp] theorem singularChainsIntoSmallRight_inclusion (U V : Set X) :
    singularChainsIntoSmallRight U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion V) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallRight]
  rfl

@[simp] theorem singularChainsIntoSmallRight_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallRight_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallRight_inclusion)

theorem smallSingularChains_isPushout (U V : Set X) :
    IsPushout
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V) :=
  integralSimplicialChains.map_isPushout (smallSingularSet_isPushout U V)

def smallMayerVietorisSequence (U V : Set X) :=
  (smallSingularChains_isPushout U V).shortComplex

theorem smallMayerVietorisSequence_shortExact (U V : Set X) :
    (smallMayerVietorisSequence U V).ShortExact := by
  have hm₁ : Mono (integralSingularChains.map
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) := by
    unfold integralSingularChains
    infer_instance
  have hm : Mono (smallMayerVietorisSequence U V).f := by
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (smallMayerVietorisSequence U V).g :=
    (smallSingularChains_isPushout U V).epi_shortComplex_g
  exact { exact := (smallSingularChains_isPushout U V).exact_shortComplex }

def smallMayerVietorisBoundary (U V : Set X) (n : ℕ) :
    (smallSingularChains U V).homology (n+1) ⟶
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δ (n+1) n rfl

theorem smallMayerVietoris_exact (U V : Set X) (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).comp_δ (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₃ (n+1) n rfl

end

end

section
open CategoryTheory Limits HomologicalComplex
variable {X : Type} [TopologicalSpace X] (U V : Set X)

theorem smallMayerVietoris_exact_at_intersection (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).δ_comp (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₁ (n+1) n rfl

theorem smallMayerVietoris_exact_at_sum (n : ℕ) :
    ((smallMayerVietorisSequence U V).map
      (homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₂ n

theorem homology_biprod_isZero (C D : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (hC : IsZero (C.homology n)) (hD : IsZero (D.homology n)) :
    IsZero ((C ⊞ D).homology n) := by
  let F := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have hfst : F.map (biprod.fst : C ⊞ D ⟶ C) = 0 := hC.eq_of_tgt _ _
  have hsnd : F.map (biprod.snd : C ⊞ D ⟶ D) = 0 := hD.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (F.obj (C ⊞ D)) = 0
  rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hfst, hsnd, zero_comp, zero_comp, add_zero]

theorem smallMayerVietoris_sum_isZero [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((smallMayerVietorisSequence U V).X₂.homology n) :=
  homology_biprod_isZero _ _ n
    (integralSingularHomology_isZero_contractible U n hn)
    (integralSingularHomology_isZero_contractible V n hn)

def smallMayerVietorisBoundaryIso [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallSingularChains U V).homology (n+1) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δIso (n+1) n rfl
    (smallMayerVietoris_sum_isZero U V (n+1) (Nat.succ_ne_zero n))
    (smallMayerVietoris_sum_isZero U V n hn)

theorem smallMayerVietorisBoundaryIso_hom [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallMayerVietorisBoundaryIso U V n hn).hom = smallMayerVietorisBoundary U V n := rfl

end

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

def tupleSSet (E : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → E
  map f := ↾fun v => v ∘ f.unop.toOrderHom

abbrev tupleChains (E : Type) := (tupleSSet E).chainComplex (ModuleCat.of ℤ ℤ)
abbrev tupleGen {E : Type} {n : ℕ} (v : Fin (n+1) → E) :
    ModuleCat.of ℤ ℤ ⟶ (tupleChains E).X n := (tupleSSet E).ιChainComplex v

theorem tupleChains_hom_ext {E : Type} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (tupleChains E).X n ⟶ T}
    (h : ∀ v : Fin (n+1) → E, tupleGen v ≫ f = tupleGen v ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

theorem tupleGen_d {E : Type} {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ (tupleChains E).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • tupleGen (v ∘ i.succAbove) := by
  exact SSet.ιChainComplex_d (tupleSSet E) (ModuleCat.of ℤ ℤ) v

theorem tupleGen_d_assoc : type_of% (reassoc_of% @tupleGen_d) :=
  @(reassoc_of% @tupleGen_d)

def tupleCone {E : Type} (p : E) (n : ℕ) :
    (tupleChains E).X n ⟶ (tupleChains E).X (n+1) :=
  Sigma.desc (fun v => tupleGen (Fin.cons p v))

@[simp] theorem tupleGen_cone {E : Type} (p : E) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ tupleCone p n = tupleGen (Fin.cons p v) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_cone_assoc : type_of% (reassoc_of% @tupleGen_cone) :=
  @(reassoc_of% @tupleGen_cone)

def tupleAugmentation (E : Type) : (tupleChains E).X 0 ⟶ ModuleCat.of ℤ ℤ :=
  Sigma.desc (fun _ => 𝟙 _)

@[simp] theorem tupleGen_augmentation {E : Type} (v : Fin 1 → E) :
    tupleGen v ≫ tupleAugmentation E = 𝟙 _ := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_augmentation_assoc : type_of% (reassoc_of% @tupleGen_augmentation) :=
  @(reassoc_of% @tupleGen_augmentation)

@[simp] theorem tuple_d_augmentation (E : Type) :
    (tupleChains E).d 1 0 ≫ tupleAugmentation E = 0 := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_d]
  simp [Fin.sum_univ_two]

@[simp] theorem tuple_d_augmentation_assoc : type_of% (reassoc_of% @tuple_d_augmentation) :=
  @(reassoc_of% @tuple_d_augmentation)

theorem tupleCone_d_zero {E : Type} (p : E) :
    tupleCone p 0 ≫ (tupleChains E).d 1 0 =
      𝟙 _ - tupleAugmentation E ≫ tupleGen (fun _ : Fin 1 => p) := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  have hzero : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by ext i; simp
  have hone : Fin.cons p v ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => p) := by
    ext i
    fin_cases i
    rfl
  change (∑ i : Fin 2, (-1 : ℤ)^i.val • tupleGen (Fin.cons p v ∘ i.succAbove)) = tupleGen v ≫ _
  simp only [Fin.sum_univ_two, hzero, hone, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_smul, Category.comp_id,
    tupleGen_augmentation_assoc, sub_eq_add_neg, Preadditive.comp_add, Preadditive.comp_neg]

theorem tupleCone_d_zero_assoc : type_of% (reassoc_of% @tupleCone_d_zero) :=
  @(reassoc_of% @tupleCone_d_zero)

theorem tupleCone_d {E : Type} (p : E) (n : ℕ) :
    tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - (tupleChains E).d (n+1) n ≫ tupleCone p n := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, tupleGen_d]
  rw [Fin.sum_univ_succ]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, tupleGen_cone,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ]
  have hzero : Fin.cons p v ∘ (0 : Fin (n+3)).succAbove = v := by
    ext i
    simp
  have hsucc (i : Fin (n+2)) :
      Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
    ext j
    cases j using Fin.cases <;> simp [Function.comp_def]
  simp only [hzero, hsucc, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem tupleCone_d_assoc : type_of% (reassoc_of% @tupleCone_d) :=
  @(reassoc_of% @tupleCone_d)

variable {E : Type}

def tupleSubdivisionMap (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X n := fun n => match n with
  | 0 => 𝟙 _
  | n+1 => Sigma.desc (fun v => tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n)

@[simp]
theorem tupleSubdivisionMap_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionMap b 0 = 𝟙 _ := rfl

@[simp] theorem tupleGen_subdivision_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionMap b (n+1) =
      tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_subdivision_succ_assoc : type_of% (reassoc_of% @tupleGen_subdivision_succ) :=
  @(reassoc_of% @tupleGen_subdivision_succ)

theorem tupleSubdivisionMap_d (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionMap b (n+1) ≫ (tupleChains E).d (n+1) n =
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionMap b n := by
  induction n with
  | zero =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [tupleSubdivisionMap_zero, Category.id_comp, Category.comp_id, Category.assoc]
    rw [tupleCone_d_zero]
    simp [Preadditive.comp_sub, ← Category.assoc]
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_d, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (tupleSubdivisionMap b (n+1)), ih]
    simp [← Category.assoc]

theorem tupleSubdivisionMap_d_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_d) :=
  @(reassoc_of% @tupleSubdivisionMap_d)

def tupleSubdivision (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleChains E ⟶ tupleChains E :=
  ChainComplex.ofHom (tupleSubdivisionMap b) (tupleSubdivisionMap_d b)

def tupleSubdivisionPrism (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X (n+1) := fun n => match n with
  | 0 => 0
  | n+1 => Sigma.desc (fun v =>
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1))

@[simp]
theorem tupleSubdivisionPrism_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionPrism b 0 = 0 := rfl

@[simp] theorem tupleGen_prism_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionPrism b (n+1) =
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_prism_succ_assoc : type_of% (reassoc_of% @tupleGen_prism_succ) :=
  @(reassoc_of% @tupleGen_prism_succ)

theorem tupleCone_cycle (p : E) (n : ℕ) {A : ModuleCat.{0} ℤ}
    (z : A ⟶ (tupleChains E).X (n+1))
    (hz : z ≫ (tupleChains E).d (n+1) n = 0) :
    z ≫ tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) = z := by
  rw [tupleCone_d, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hz]
  simp only [zero_comp, sub_zero]

theorem tupleSubdivisionPrism_equation (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionPrism b (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - tupleSubdivisionMap b (n+1) -
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n := by
  induction n with
  | zero =>
    have hcycle : (𝟙 _ - tupleSubdivisionMap b 1 -
        (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫
        (tupleChains E).d 1 0 = 0 := by
      rw [tupleSubdivisionPrism_zero, comp_zero, sub_zero, Preadditive.sub_comp,
        Category.id_comp, tupleSubdivisionMap_d, tupleSubdivisionMap_zero, Category.comp_id]
      exact sub_self _
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    change (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
      tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫ _ = _
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
        tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0 =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b 1 -
          (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ 0 _ (by rw [Category.assoc, hcycle, comp_zero])
  | succ n ih =>
    have hcycle :
        (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) ≫
          (tupleChains E).d (n+2) (n+1) = 0 := by
      simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        tupleSubdivisionMap_d, ih, Preadditive.comp_sub, Category.comp_id,
        HomologicalComplex.d_comp_d_assoc, zero_comp]
      abel
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+2) -
        tupleGen v ≫ (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1) =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ (n+1) _ (by rw [Category.assoc, hcycle, comp_zero])

def chainHomotopyOfComponents {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f g : P ⟶ Q) (h : ∀ n, P.X n ⟶ Q.X (n+1))
    (hzero : f.f 0 = h 0 ≫ Q.d 1 0 + g.f 0)
    (hsucc : ∀ n, f.f (n+1) = P.d (n+1) n ≫ h n +
      h (n+1) ≫ Q.d (n+2) (n+1) + g.f (n+1)) : Homotopy f g where
  hom i j := if e : i+1 = j then h i ≫ eqToHom (congrArg Q.X e) else 0
  zero i j h' := by simp_all [ComplexShape.down_Rel]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id, zero_add] using hzero
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id] using hsucc n

def tupleSubdivisionHomotopy (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    Homotopy (𝟙 (tupleChains E)) (tupleSubdivision b) :=
  chainHomotopyOfComponents _ _ (tupleSubdivisionPrism b)
    (by simp [tupleSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + tupleSubdivisionMap b (n+1)
      rw [tupleSubdivisionPrism_equation]
      abel)

end

variable {E F : Type}

def tupleSSetMap (f : E → F) : tupleSSet E ⟶ tupleSSet F where
  app _ := ↾fun v => f ∘ v

abbrev tupleChainMap (f : E → F) : tupleChains E ⟶ tupleChains F :=
  SSet.chainComplexMap (tupleSSetMap f) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_map (f : E → F) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ (tupleChainMap f).f n = tupleGen (f ∘ v) := by
  exact SSet.ι_chainComplexMap_f (X := tupleSSet E) (Y := tupleSSet F)
    (f := tupleSSetMap f) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_map_assoc : type_of% (reassoc_of% @tupleGen_map) :=
  @(reassoc_of% @tupleGen_map)

theorem tupleCone_map (f : E → F) (p : E) (n : ℕ) :
    tupleCone p n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleCone (f p) n := by
  apply tupleChains_hom_ext
  intro v
  simp only [← Category.assoc, tupleGen_cone, tupleGen_map, Fin.comp_cons]

theorem tupleCone_map_assoc : type_of% (reassoc_of% @tupleCone_map) :=
  @(reassoc_of% @tupleCone_map)

theorem tupleSubdivisionMap_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionMap b n ≫ (tupleChainMap f).f n =
      (tupleChainMap f).f n ≫ tupleSubdivisionMap c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc (tupleSubdivisionMap b n), ih]
    simp only [Category.assoc, ← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ]

theorem tupleSubdivisionMap_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_naturality) :=
  @(reassoc_of% @tupleSubdivisionMap_naturality)

theorem tupleSubdivisionPrism_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionPrism b n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleSubdivisionPrism c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc]
    simp only [Preadditive.sub_comp, Category.assoc,
      tupleSubdivisionMap_naturality b c f hb, ih]
    simp only [← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ, tupleGen_subdivision_succ_assoc, Category.assoc, tupleGen_prism_succ,
      Preadditive.sub_comp, Category.assoc]

theorem tupleSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionPrism_naturality) :=
  @(reassoc_of% @tupleSubdivisionPrism_naturality)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section
variable {E F : Type}

def tupleChainSpan {n : ℕ} (P : (Fin (n+1) → E) → Prop) :
    Submodule ℤ ((tupleChains E).X n) :=
  Submodule.span ℤ {c | ∃ v, P v ∧ c = tupleGen v (1 : ℤ)}

theorem tupleGen_mem_span {n : ℕ} {P : (Fin (n+1) → E) → Prop}
    (v : Fin (n+1) → E) (hv : P v) : tupleGen v (1 : ℤ) ∈ tupleChainSpan P :=
  Submodule.subset_span ⟨v, hv, rfl⟩

theorem tupleChainSpan_map {n m : ℕ} {P : (Fin (n+1) → E) → Prop}
    {Q : (Fin (m+1) → F) → Prop}
    (L : (tupleChains E).X n ⟶ (tupleChains F).X m)
    (hL : ∀ v, P v → L (tupleGen v (1 : ℤ)) ∈ tupleChainSpan Q)
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) : L c ∈ tupleChainSpan Q := by
  have h : tupleChainSpan P ≤ (tupleChainSpan Q).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro c ⟨v, hv, rfl⟩
    exact hL v hv
  exact h hc

theorem tupleChainSpan_mono {n : ℕ} {P Q : (Fin (n+1) → E) → Prop}
    (h : ∀ v, P v → Q v) : tupleChainSpan P ≤ tupleChainSpan Q := by
  apply Submodule.span_le.mpr
  rintro c ⟨v, hv, rfl⟩
  exact tupleGen_mem_span v (h v hv)

theorem tupleCone_mem_span {n : ℕ} (p : E)
    {P : (Fin (n+1) → E) → Prop} {Q : (Fin (n+2) → E) → Prop}
    (h : ∀ v, P v → Q (Fin.cons p v))
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) :
    tupleCone p n c ∈ tupleChainSpan Q := by
  apply tupleChainSpan_map (tupleCone p n) (fun v hv => ?_) hc
  change (tupleGen v ≫ tupleCone p n) (1 : ℤ) ∈ _
  rw [tupleGen_cone]
  exact tupleGen_mem_span _ (h v hv)

theorem tupleSubdivision_gen_value (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleSubdivisionMap b (n+1) (tupleGen v (1 : ℤ)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        tupleCone (b n v) n (tupleSubdivisionMap b n (tupleGen (v ∘ i.succAbove) (1 : ℤ))) := by
  change (tupleGen v ≫ tupleSubdivisionMap b (n+1)) (1 : ℤ) = _
  rw [tupleGen_subdivision_succ, ← Category.assoc, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  change ((∑ i : Fin (n+2), (-1 : ℤ)^i.val •
    (tupleGen (v ∘ i.succAbove) ≫ tupleSubdivisionMap b n ≫ tupleCone (b n v) n)).hom) (1 : ℤ) = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    ModuleCat.hom_comp]

  apply Finset.sum_congr rfl
  intro i hi
  rfl

end

section
open CategoryTheory Limits AlgebraicTopology Simplicial

def simplexCombination {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) : stdSimplex ℝ κ :=
  ⟨∑ i, t.val i • (v i).val,
    (convex_stdSimplex ℝ κ).sum_mem (fun i _ => t.2.1 i)
      t.2.2 (fun i _ => (v i).property)⟩

@[simp]
theorem simplexCombination_coe {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    (simplexCombination v t).val = ∑ index, t.val index • (v index).val := rfl

def simplexCombinationMap {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) : C(stdSimplex ℝ ι, stdSimplex ℝ κ) :=
  ⟨simplexCombination v, by
    apply (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff).mpr
    change Continuous (fun point => (simplexCombination v point).val)
    simp only [simplexCombination_coe]
    apply continuous_finsetSum
    intro index _
    exact ((continuous_apply index).comp continuous_subtype_val).smul continuous_const⟩

@[simp]
theorem simplexCombination_vertex {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (v : ι → stdSimplex ℝ κ) (i : ι) :
    simplexCombination v (stdSimplex.single i) = v i := by
  apply Subtype.ext
  simp only [simplexCombination_coe, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

@[simp]
theorem simplexCombination_vertices {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : stdSimplex ℝ ι) : simplexCombination stdSimplex.single t = t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem simplexCombination_reindex {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : κ → stdSimplex ℝ μ) (f : ι → κ) (t : stdSimplex ℝ ι) :
    simplexCombination (v ∘ f) t = simplexCombination v (stdSimplex.map f t) := by
  classical
  apply Subtype.ext
  rw [simplexCombination_coe, simplexCombination_coe]
  change (∑ i, t.val i • (v (f i)).val) =
    ∑ j, (FunOnFinite.linearMap ℝ ℝ f t.val) j • (v j).val
  simp only [FunOnFinite.linearMap_apply_apply]
  simp_rw [Finset.sum_smul]
  trans ∑ j, ∑ i ∈ Finset.univ.filter (fun i' => f i' = j), t.val i • (v (f i)).val
  · exact (Finset.sum_fiberwise Finset.univ f _).symm
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

theorem simplexCombination_map {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : ι → stdSimplex ℝ κ) (f : κ → μ) (t : stdSimplex ℝ ι) :
    stdSimplex.map f (simplexCombination v t) =
      simplexCombination (stdSimplex.map f ∘ v) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (simplexCombination v t).val =
    (simplexCombination (stdSimplex.map f ∘ v) t).val
  rw [simplexCombination_coe, simplexCombination_coe, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul (FunOnFinite.linearMap ℝ ℝ f) _ _

def simplexTupleCenter {κ : Type} [Fintype κ] (n : ℕ)
    (v : Fin (n+2) → stdSimplex ℝ κ) : stdSimplex ℝ κ :=
  simplexCombination v stdSimplex.barycenter

@[simp]
theorem simplexTupleCenter_map {κ μ : Type} [Fintype κ] [Fintype μ]
    (f : κ → μ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) :
    stdSimplex.map f (simplexTupleCenter n v) =
      simplexTupleCenter n (stdSimplex.map f ∘ v) :=
  simplexCombination_map v f _

theorem simplexCombination_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) (p : stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i, dist (v i) p ≤ D) :
    dist (simplexCombination v t) p ≤ D := by
  have he : (simplexCombination v t).val - p.val =
      ∑ i, t.val i • ((v i).val - p.val) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul,
      simplexCombination_coe]
  change ‖(simplexCombination v t).val - p.val‖ ≤ D
  rw [he]
  calc
    ‖∑ i, t.val i • ((v i).val - p.val)‖ ≤
      ∑ i, ‖t.val i • ((v i).val - p.val)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (v i) p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.2.1 i)]
      rfl
    _ ≤ ∑ i, t.val i * D :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (t.2.1 i))
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

theorem simplexCombination_pair_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (s t : stdSimplex ℝ ι)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexCombination v s) (simplexCombination v t) ≤ D := by
  apply simplexCombination_dist_le
  intro i
  rw [dist_comm]
  exact simplexCombination_dist_le v t (v i) D (fun j => hv j i)

theorem simplexTupleCenter_vertex_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (D : ℝ)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (j : Fin (n+2)) :
    dist (simplexTupleCenter n v) (v j) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  have hn : (0 : ℝ) < n+2 := by positivity
  have he : (simplexTupleCenter n v).val - (v j).val =
      (n+2 : ℝ)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    simp only [simplexTupleCenter, simplexCombination_coe, stdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub,
      Finset.sum_const, Finset.card_univ]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [ne_of_gt hn]
  change ‖(simplexTupleCenter n v).val - (v j).val‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  have hsum : ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+1 : ℝ) * D := by
    calc
      ‖∑ i, ((v i).val - (v j).val)‖ ≤
        ∑ i, ‖(v i).val - (v j).val‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (n+2), if i = j then 0 else D := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : i = j
        · subst i; simp
        · have distance_bound : ‖(v i).val - (v j).val‖ ≤ D := hv i j
          simpa [h] using distance_bound
      _ = (n+1 : ℝ) * D := by
        have hh (i : Fin (n+2)) : (if i = j then 0 else D) = D - (if i = j then D else 0) := by
          split_ifs <;> simp
        simp_rw [hh]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        ring
  calc
    (n+2 : ℝ)⁻¹ * ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+2 : ℝ)⁻¹ * ((n+1) * D) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ = _ := by ring

theorem simplexTupleCenter_combination_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (t : stdSimplex ℝ (Fin (n+2)))
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexTupleCenter n v) (simplexCombination v t) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  rw [dist_comm]
  exact simplexCombination_dist_le v t _ _ (fun i => by
    rw [dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i)

abbrev standardSimplexSpace (k : ℕ) : TopCat.{0} :=
  TopCat.of (stdSimplex ℝ (Fin (k+1)))

def singularSimplexOfMap {X : TopCat.{0}} {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n+1)), X)) : (TopCat.toSSet.obj X) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv X _).symm f

abbrev singularGen {X : TopCat.{0}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (integralSingularChains.obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex σ

theorem singularChains_hom_ext {X : TopCat.{0}} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (integralSingularChains.obj X).X n ⟶ T}
    (h : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ ≫ f = singularGen σ ≫ g) :
    f = g := SSet.chainComplex_hom_ext h

def simplexAffineSSet (k : ℕ) :
    tupleSSet (stdSimplex ℝ (Fin (k+1))) ⟶ TopCat.toSSet.obj (standardSimplexSpace k) where
  app n := ↾fun v => singularSimplexOfMap (simplexCombinationMap v)
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply (TopCat.toSSetObjEquiv _ b).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (v ∘ f.unop.toOrderHom) t =
      simplexCombination v (stdSimplex.map f.unop.toOrderHom t)
    exact simplexCombination_reindex v f.unop.toOrderHom t

abbrev simplexAffineChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  SSet.chainComplexMap (simplexAffineSSet k) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_affine {k n : ℕ} (v : Fin (n+1) → stdSimplex ℝ (Fin (k+1))) :
    tupleGen v ≫ (simplexAffineChains k).f n =
      singularGen (singularSimplexOfMap (simplexCombinationMap v)) :=
  SSet.ι_chainComplexMap_f (X := tupleSSet _) (Y := TopCat.toSSet.obj _)
    (f := simplexAffineSSet k) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_affine_assoc : type_of% (reassoc_of% @tupleGen_affine) :=
  @(reassoc_of% @tupleGen_affine)

def standardSimplexMap {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    standardSimplexSpace k ⟶ standardSimplexSpace l :=
  TopCat.ofHom ⟨stdSimplex.map f, stdSimplex.continuous_map (S := ℝ) f⟩

theorem simplexAffineSSet_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleSSetMap (stdSimplex.map f) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (standardSimplexMap f) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  apply (TopCat.toSSetObjEquiv _ n).injective
  apply ContinuousMap.ext
  intro t
  change simplexCombination (stdSimplex.map f ∘ v) t =
    stdSimplex.map f (simplexCombination v t)
  exact (simplexCombination_map v f t).symm

theorem simplexAffineChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, simplexAffineSSet_naturality]

theorem simplexAffineChains_naturality_assoc : type_of% (reassoc_of% @simplexAffineChains_naturality) :=
  @(reassoc_of% @simplexAffineChains_naturality)

@[simp] theorem tupleGen_vertices_affine (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) ≫ (simplexAffineChains n).f n =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  rw [tupleGen_affine]
  congr 2
  apply ContinuousMap.ext
  intro t
  exact simplexCombination_vertices t

@[simp] theorem tupleGen_vertices_affine_assoc : type_of% (reassoc_of% @tupleGen_vertices_affine) :=
  @(reassoc_of% @tupleGen_vertices_affine)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

def simplexSubdivisionChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k

def simplexSubdivisionPrism (k n : ℕ) :
    (tupleChains (stdSimplex ℝ (Fin (k+1)))).X n ⟶
      (integralSingularChains.obj (standardSimplexSpace k)).X (n+1) :=
  tupleSubdivisionPrism simplexTupleCenter n ≫ (simplexAffineChains k).f (n+1)

theorem simplexSubdivisionChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexSubdivisionChains l =
      simplexSubdivisionChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (tupleChainMap (stdSimplex.map f)).f n ≫
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains l).f n =
    (tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n) ≫ _
  rw [← Category.assoc, ← tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f n) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionChains_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionChains_naturality) :=
  @(reassoc_of% @simplexSubdivisionChains_naturality)

theorem simplexSubdivisionPrism_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) (n : ℕ) :
    (tupleChainMap (stdSimplex.map f)).f n ≫ simplexSubdivisionPrism l n =
      simplexSubdivisionPrism k n ≫ (integralSingularChains.map (standardSimplexMap f)).f (n+1) := by
  unfold simplexSubdivisionPrism
  rw [← Category.assoc, ← tupleSubdivisionPrism_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f (n+1)) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionPrism_naturality) :=
  @(reassoc_of% @simplexSubdivisionPrism_naturality)

def universalSubdivision (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X n :=
  tupleGen stdSimplex.single ≫ (simplexSubdivisionChains n).f n

def universalSubdivisionPrism (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X (n+1) :=
  tupleGen stdSimplex.single ≫ simplexSubdivisionPrism n n

theorem universalSubdivision_boundary (n : ℕ) :
    universalSubdivision (n+1) ≫ (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivision n ≫ (integralSingularChains.map (standardSimplexMap i.succAbove)).f n) := by
  unfold universalSubdivision
  rw [Category.assoc, (simplexSubdivisionChains (n+1)).comm, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrArg (fun g => g.f n) (simplexSubdivisionChains_naturality i.succAbove)
  change _ ≫ _ = _ ≫ _ at h
  rw [← h, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

theorem universalSubdivision_boundary_assoc : type_of% (reassoc_of% @universalSubdivision_boundary) :=
  @(reassoc_of% @universalSubdivision_boundary)

@[simp]
theorem universalSubdivision_zero :
    universalSubdivision 0 = singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  change tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter 0 ≫ _ = _
  rw [tupleSubdivisionMap_zero, Category.id_comp, tupleGen_vertices_affine]

@[simp]
theorem universalSubdivisionPrism_zero : universalSubdivisionPrism 0 = 0 := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  rw [tupleSubdivisionPrism_zero, zero_comp, comp_zero]

theorem universalSubdivisionPrism_boundary (n : ℕ) :
    universalSubdivisionPrism (n+1) ≫
      (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+2) (n+1) =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) - universalSubdivision (n+1) -
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivisionPrism n ≫
          (integralSingularChains.map (standardSimplexMap i.succAbove)).f (n+1)) := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  simp only [Category.assoc]
  rw [(simplexAffineChains (n+1)).comm, ← Category.assoc (tupleSubdivisionPrism _ _),
    tupleSubdivisionPrism_equation]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    tupleGen_vertices_affine]
  change _ - universalSubdivision (n+1) - _ = _
  congr 1
  rw [← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change tupleGen _ ≫ simplexSubdivisionPrism (n+1) n =
    tupleGen _ ≫ simplexSubdivisionPrism n n ≫ _
  rw [← simplexSubdivisionPrism_naturality, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

end

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {κ : Type} [Fintype κ]

def simplexTupleHull {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) : Set (κ → ℝ) :=
  convexHull ℝ (Set.range (fun index => (v index).val))

theorem simplexTupleHull_vertex {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (i : Fin (n+1)) :
    (v i).val ∈ simplexTupleHull v := subset_convexHull ℝ _ (Set.mem_range_self i)

theorem simplexTupleHull_face {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) (i : Fin (n+2)) :
    simplexTupleHull (v ∘ i.succAbove) ⊆ simplexTupleHull v := by
  apply convexHull_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨i.succAbove j, rfl⟩

theorem simplexTupleCenter_mem_hull {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) :
    (simplexTupleCenter n v).val ∈ simplexTupleHull v := by
  simp only [simplexTupleCenter, simplexCombination_coe]
  apply (convex_convexHull ℝ _).sum_mem
  · intro index _
    exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.1 index)
  · exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.2)
  · intro index _
    exact simplexTupleHull_vertex v index

theorem simplexTupleCenter_hull_dist_le {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x : stdSimplex ℝ κ) (hx : x.val ∈ simplexTupleHull v) :
    dist (simplexTupleCenter n v) x ≤ ((n+1 : ℝ)/(n+2))*D := by
  have hs : simplexTupleHull v ⊆
      Metric.closedBall (simplexTupleCenter n v).val (((n+1 : ℝ)/(n+2))*D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i
  exact (dist_comm _ _).le.trans (hs hx)

def tupleHullMesh {n m : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (D : ℝ)
    (w : Fin (m+1) → stdSimplex ℝ κ) : Prop :=
  (∀ i, (w i).val ∈ simplexTupleHull v) ∧ ∀ i j, dist (w i) (w j) ≤ D

theorem tupleSubdivision_mesh (n : ℕ) (v : Fin (n+1) → stdSimplex ℝ κ)
    (D : ℝ) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    tupleSubdivisionMap simplexTupleCenter n (tupleGen v (1 : ℤ)) ∈
      tupleChainSpan (tupleHullMesh v (((n : ℝ)/(n+1))*D)) := by
  induction n with
  | zero =>
    rw [tupleSubdivisionMap_zero]
    apply tupleGen_mem_span
    constructor
    · exact simplexTupleHull_vertex v
    · intro i j
      have he : i = j := Fin.ext (by omega)
      simp [he]
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    rw [tupleSubdivision_gen_value]
    apply Submodule.sum_mem
    intro i hi
    refine (tupleChainSpan (tupleHullMesh v (((n+1 : ℝ)/(n+2))*D))).toAddSubgroup.zsmul_mem ?_ ((-1 : ℤ)^i.val)
    apply tupleCone_mem_span (simplexTupleCenter n v) (P := tupleHullMesh (v ∘ i.succAbove) (((n : ℝ)/(n+1))*D))
      (fun w hw => ?_) (ih (v ∘ i.succAbove) (fun a b => hv _ _))
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact simplexTupleCenter_mem_hull v
      | succ j => exact simplexTupleHull_face v i (hw.1 j)
    · have hfactor : ((n : ℝ)/(n+1))*D ≤ ((n+1 : ℝ)/(n+2))*D := by
        apply mul_le_mul_of_nonneg_right _ hD
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
      intro a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp only [dist_self]; positivity
        | succ b =>
          exact simplexTupleCenter_hull_dist_le v D hv (w b) (simplexTupleHull_face v i (hw.1 b))
      | succ a =>
        cases b using Fin.cases with
        | zero =>
          rw [dist_comm]
          exact simplexTupleCenter_hull_dist_le v D hv (w a) (simplexTupleHull_face v i (hw.1 a))
        | succ b => exact (hw.2 a b).trans hfactor

end

section

def singularSimplexTopMap {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : standardSimplexSpace n ⟶ X :=
  TopCat.ofHom (TopCat.toSSetObjEquiv X _ σ)

@[simp] theorem singularGen_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ (integralSingularChains.map f).f n =
      singularGen ((TopCat.toSSet.map f).app _ σ) :=
  SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj X) (Y := TopCat.toSSet.obj Y)
    (f := TopCat.toSSet.map f) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem singularGen_map_assoc : type_of% (reassoc_of% @singularGen_map) :=
  @(reassoc_of% @singularGen_map)

theorem singularGen_boundary {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) :
    singularGen σ ≫ (integralSingularChains.obj X).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • singularGen ((TopCat.toSSet.obj X).δ i σ) :=
  SSet.ιChainComplex_d (X := TopCat.toSSet.obj X) (R := ModuleCat.of ℤ ℤ) (x := σ)

theorem singularGen_boundary_assoc : type_of% (reassoc_of% @singularGen_boundary) :=
  @(reassoc_of% @singularGen_boundary)

@[simp]
theorem singularSimplexTopMap_face {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) (i : Fin (n+2)) :
    singularSimplexTopMap ((TopCat.toSSet.obj X).δ i σ) =
      standardSimplexMap i.succAbove ≫ singularSimplexTopMap σ := rfl

@[simp]
theorem singularSimplexTopMap_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularSimplexTopMap ((TopCat.toSSet.map f).app _ σ) = singularSimplexTopMap σ ≫ f := rfl

@[simp] theorem singularGen_identity_map {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen (singularSimplexOfMap (ContinuousMap.id _)) ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ := by
  rw [singularGen_map]
  congr 1

@[simp] theorem singularGen_identity_map_assoc : type_of% (reassoc_of% @singularGen_identity_map) :=
  @(reassoc_of% @singularGen_identity_map)

def singularSubdivisionMap (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f n)

@[simp] theorem singularGen_subdivision {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionMap X n = universalSubdivision n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_subdivision_assoc : type_of% (reassoc_of% @singularGen_subdivision) :=
  @(reassoc_of% @singularGen_subdivision)

theorem singularSubdivisionMap_d (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionMap X (n+1) ≫ (integralSingularChains.obj X).d (n+1) n =
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionMap X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_subdivision, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivision_boundary]
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_subdivision,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

theorem singularSubdivisionMap_d_assoc : type_of% (reassoc_of% @singularSubdivisionMap_d) :=
  @(reassoc_of% @singularSubdivisionMap_d)

def singularSubdivision (X : TopCat.{0}) :
    integralSingularChains.obj X ⟶ integralSingularChains.obj X :=
  ChainComplex.ofHom (singularSubdivisionMap X) (singularSubdivisionMap_d X)

theorem singularSubdivision_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    integralSingularChains.map f ≫ singularSubdivision Y =
      singularSubdivision X ≫ integralSingularChains.map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply singularChains_hom_ext
  intro σ
  change singularGen σ ≫ (integralSingularChains.map f).f n ≫ singularSubdivisionMap Y n =
    singularGen σ ≫ singularSubdivisionMap X n ≫ (integralSingularChains.map f).f n
  simp only [singularGen_map_assoc, singularGen_subdivision, singularGen_subdivision_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivision_naturality_assoc : type_of% (reassoc_of% @singularSubdivision_naturality) :=
  @(reassoc_of% @singularSubdivision_naturality)

def singularSubdivisionPrism (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1))

@[simp] theorem singularGen_prism {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionPrism X n = universalSubdivisionPrism n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_prism_assoc : type_of% (reassoc_of% @singularGen_prism) :=
  @(reassoc_of% @singularGen_prism)

@[simp]
theorem singularSubdivisionPrism_zero (X : TopCat.{0}) : singularSubdivisionPrism X 0 = 0 := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_prism, universalSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

@[simp]
theorem singularSubdivisionMap_zero (X : TopCat.{0}) : singularSubdivisionMap X 0 = 𝟙 _ := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_subdivision, universalSubdivision_zero, singularGen_identity_map]
  exact (Category.comp_id _).symm

theorem singularSubdivisionPrism_equation (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionPrism X (n+1) ≫ (integralSingularChains.obj X).d (n+2) (n+1) =
      𝟙 _ - singularSubdivisionMap X (n+1) -
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionPrism X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_prism, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivisionPrism_boundary]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub,
    singularGen_identity_map, singularGen_subdivision]
  congr 1
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_prism,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

def singularSubdivisionHomotopy (X : TopCat.{0}) :
    Homotopy (𝟙 (integralSingularChains.obj X)) (singularSubdivision X) :=
  chainHomotopyOfComponents _ _ (singularSubdivisionPrism X)
    (by simp [singularSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + singularSubdivisionMap X (n+1)
      rw [singularSubdivisionPrism_equation]
      abel)

theorem singularSubdivisionPrism_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (integralSingularChains.map f).f n ≫ singularSubdivisionPrism Y n =
      singularSubdivisionPrism X n ≫ (integralSingularChains.map f).f (n+1) := by
  apply singularChains_hom_ext
  intro σ
  simp only [singularGen_map_assoc, singularGen_prism, singularGen_prism_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @singularSubdivisionPrism_naturality) :=
  @(reassoc_of% @singularSubdivisionPrism_naturality)

theorem singularSubdivision_homologyMap (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (singularSubdivision X) n = 𝟙 _ := by
  rw [← (singularSubdivisionHomotopy X).homologyMap_eq, HomologicalComplex.homologyMap_id]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

theorem smallSimplex_carrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    SSet.Subcomplex.range (TopCat.toSSet.map (singularSimplexTopMap σ.val)) ≤
      singularSubset U ⊔ singularSubset V := by
  intro m τ hτ
  obtain ⟨η, rfl⟩ := hτ
  have hσ := (mem_smallSingularSet_iff U V _ σ.val).mp σ.property
  rw [mem_smallSingularSet_iff]
  rcases hσ with hσ | hσ
  · left
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))
  · right
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))

def smallSimplexCarrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    TopCat.toSSet.obj (standardSimplexSpace n) ⟶ smallSingularSet U V :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (singularSimplexTopMap σ.val))
    (smallSimplex_carrier U V σ)

def smallSimplexChains {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    integralSingularChains.obj (standardSimplexSpace n) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (smallSimplexCarrier U V σ)

@[simp] theorem smallSimplexChains_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSimplexChains U V σ ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (singularSimplexTopMap σ.val) := by
  erw [smallSimplexChains, smallSingularChainInclusion, ← Functor.map_comp]
  rfl

@[simp] theorem smallSimplexChains_inclusion_assoc : type_of% (reassoc_of% @smallSimplexChains_inclusion) :=
  @(reassoc_of% @smallSimplexChains_inclusion)

abbrev smallSingularGen {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (smallSingularChains U V).X n :=
  (smallSingularSet U V).ιChainComplex σ

theorem smallSingularChains_hom_ext {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (smallSingularChains U V).X n ⟶ T}
    (h : ∀ σ : (smallSingularSet U V) _⦋n⦌,
      smallSingularGen U V σ ≫ f = smallSingularGen U V σ ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

@[simp] theorem smallSingularGen_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ (smallSingularChainInclusion U V).f n = singularGen σ.val :=
  SSet.ι_chainComplexMap_f (X := smallSingularSet U V) (Y := TopCat.toSSet.obj _)
    (f := (singularSubset U ⊔ singularSubset V).ι) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem smallSingularGen_inclusion_assoc : type_of% (reassoc_of% @smallSingularGen_inclusion) :=
  @(reassoc_of% @smallSingularGen_inclusion)

def smallSubdivisionMap (n : ℕ) : (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫ (smallSimplexChains U V σ).f n)

def smallSubdivisionPrism (n : ℕ) :
    (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1))

@[simp] theorem smallGen_subdivision {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionMap U V n =
      universalSubdivision n ≫ (smallSimplexChains U V σ).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_subdivision_assoc : type_of% (reassoc_of% @smallGen_subdivision) :=
  @(reassoc_of% @smallGen_subdivision)

@[simp] theorem smallGen_prism {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionPrism U V n =
      universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_prism_assoc : type_of% (reassoc_of% @smallGen_prism) :=
  @(reassoc_of% @smallGen_prism)

theorem smallSubdivisionMap_inclusion (n : ℕ) :
    smallSubdivisionMap U V n ≫ (smallSingularChainInclusion U V).f n =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionMap (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_subdivision, Category.assoc]
  have h := congrArg (fun f => f.f n) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_subdivision]

theorem smallSubdivisionMap_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionMap_inclusion) :=
  @(reassoc_of% @smallSubdivisionMap_inclusion)

theorem smallSubdivisionPrism_inclusion (n : ℕ) :
    smallSubdivisionPrism U V n ≫ (smallSingularChainInclusion U V).f (n+1) =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionPrism (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_prism, Category.assoc]
  have h := congrArg (fun f => f.f (n+1)) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_prism]

theorem smallSubdivisionPrism_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionPrism_inclusion) :=
  @(reassoc_of% @smallSubdivisionPrism_inclusion)

theorem smallSubdivisionMap_d (n : ℕ) :
    smallSubdivisionMap U V (n+1) ≫ (smallSingularChains U V).d (n+1) n =
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionMap U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f n)).mp
  simp only [Category.assoc, ← (smallSingularChainInclusion U V).comm_assoc,
    ← (smallSingularChainInclusion U V).comm, smallSubdivisionMap_inclusion,
    smallSubdivisionMap_inclusion_assoc, singularSubdivisionMap_d]

def smallSubdivision : smallSingularChains U V ⟶ smallSingularChains U V :=
  ChainComplex.ofHom (smallSubdivisionMap U V) (smallSubdivisionMap_d U V)

end

section

theorem simplexCombination_assoc {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : κ → stdSimplex ℝ μ) (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    simplexCombination w (simplexCombination v t) =
      simplexCombination (simplexCombination w ∘ v) t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

@[simp]
theorem simplexTupleCenter_combination {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → stdSimplex ℝ κ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ ι) :
    simplexCombination w (simplexTupleCenter n v) =
      simplexTupleCenter n (simplexCombination w ∘ v) :=
  simplexCombination_assoc w v _

theorem simplexAffineChains_combination {k l : ℕ}
    (v : Fin (k+1) → stdSimplex ℝ (Fin (l+1))) :
    tupleChainMap (simplexCombination v) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v)) := by
  have hs : tupleSSetMap (simplexCombination v) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (TopCat.ofHom (simplexCombinationMap v)) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro w
    apply (TopCat.toSSetObjEquiv _ n).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (simplexCombination v ∘ w) t = simplexCombination v (simplexCombination w t)
    exact (simplexCombination_assoc v w t).symm
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, hs]

theorem simplexAffineChains_subdivision (k : ℕ) :
    simplexAffineChains k ≫ singularSubdivision (standardSimplexSpace k) =
      tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply tupleChains_hom_ext
  intro v
  change tupleGen v ≫ (simplexAffineChains k).f n ≫ singularSubdivisionMap _ n =
    tupleGen v ≫ tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n
  rw [tupleGen_affine_assoc, singularGen_subdivision]
  change universalSubdivision n ≫
    (integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v))).f n = _
  unfold universalSubdivision simplexSubdivisionChains
  change (tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter n ≫
    (simplexAffineChains n).f n) ≫ _ = _
  have ha := congrArg (fun f => f.f n) (simplexAffineChains_combination v)
  change _ ≫ _ = _ ≫ _ at ha
  simp only [Category.assoc]
  rw [← ha, ← Category.assoc (tupleSubdivisionMap simplexTupleCenter n),
    tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_combination v)]
  simp only [Category.assoc, tupleGen_map_assoc]
  have hv : simplexCombination v ∘ stdSimplex.single = v := by
    funext i
    exact simplexCombination_vertex v i
  rw [hv]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

@[simp]
theorem smallSubdivisionMap_zero : smallSubdivisionMap U V 0 = 𝟙 _ := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 0)).mp
  rw [smallSubdivisionMap_inclusion, singularSubdivisionMap_zero]
  simp only [Category.comp_id, Category.id_comp]

@[simp]
theorem smallSubdivisionPrism_zero : smallSubdivisionPrism U V 0 = 0 := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 1)).mp
  rw [smallSubdivisionPrism_inclusion, singularSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

theorem smallSubdivisionPrism_equation (n : ℕ) :
    smallSubdivisionPrism U V (n+1) ≫ (smallSingularChains U V).d (n+2) (n+1) =
      𝟙 _ - smallSubdivisionMap U V (n+1) -
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionPrism U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f (n+1))).mp
  simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
    ← (smallSingularChainInclusion U V).comm,
    smallSubdivisionPrism_inclusion_assoc, smallSubdivisionMap_inclusion,
    smallSubdivisionPrism_inclusion, singularSubdivisionPrism_equation,
    Preadditive.comp_sub, Category.comp_id]
  rw [(smallSingularChainInclusion U V).comm_assoc]

def smallSubdivisionHomotopy : Homotopy (𝟙 (smallSingularChains U V)) (smallSubdivision U V) :=
  chainHomotopyOfComponents _ _ (smallSubdivisionPrism U V)
    (by simp [smallSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + smallSubdivisionMap U V (n+1)
      rw [smallSubdivisionPrism_equation]
      abel)

theorem smallSubdivision_homologyMap (n : ℕ) :
    HomologicalComplex.homologyMap (smallSubdivision U V) n = 𝟙 _ := by
  rw [← (smallSubdivisionHomotopy U V).homologyMap_eq, HomologicalComplex.homologyMap_id]

theorem smallSubdivision_inclusion :
    smallSubdivision U V ≫ smallSingularChainInclusion U V =
      smallSingularChainInclusion U V ≫ singularSubdivision (TopCat.of X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact smallSubdivisionMap_inclusion U V n

theorem smallSubdivision_inclusion_assoc : type_of% (reassoc_of% @smallSubdivision_inclusion) :=
  @(reassoc_of% @smallSubdivision_inclusion)

end

variable {κ : Type} [Fintype κ]

def tupleMeshSpan (n : ℕ) (D : ℝ) :
    Submodule ℤ ((tupleChains (stdSimplex ℝ κ)).X n) :=
  tupleChainSpan (fun v => ∀ i j, dist (v i) (v j) ≤ D)

theorem tupleSubdivision_mem_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) :
    tupleSubdivisionMap simplexTupleCenter n c ∈ tupleMeshSpan n (((n : ℝ)/(n+1))*D) := by
  refine tupleChainSpan_map (tupleSubdivisionMap simplexTupleCenter n) (fun v hv => ?_) hc
  exact tupleChainSpan_mono (fun w hw => hw.2) (tupleSubdivision_mesh n v D hD hv)

theorem tupleSubdivision_iterate_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) (k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k] c ∈
      tupleMeshSpan n (D * ((n : ℝ)/(n+1))^k) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := tupleSubdivision_mem_mesh (D * ((n : ℝ)/(n+1))^k) (by positivity) ih
    convert h using 1
    ring_nf

theorem simplexVertices_mem_mesh (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ) ∈
      tupleMeshSpan n 1 := by
  apply tupleGen_mem_span
  intro i j
  change dist ((stdSimplex.single (R := ℝ) i).val)
    ((stdSimplex.single (R := ℝ) j).val) ≤ 1
  apply (dist_pi_le_iff (by norm_num)).mpr
  intro index
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

theorem universalTupleSubdivision_mesh (n k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k]
      (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)) ∈
      tupleMeshSpan n (((n : ℝ)/(n+1))^k) := by
  simpa only [one_mul] using tupleSubdivision_iterate_mesh 1 (by norm_num) (simplexVertices_mem_mesh n) k

theorem simplexMeshFactor_lt_one (n : ℕ) : (n : ℝ)/(n+1) < 1 := by
  apply (div_lt_one (by positivity)).mpr
  linarith

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

theorem singularSubdivision_iterate_gen {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (k : ℕ) :
    (singularSubdivisionMap X n)^[k] (singularGen σ (1 : ℤ)) =
      (integralSingularChains.map (singularSimplexTopMap σ)).f n
        ((simplexAffineChains n).f n
          ((tupleSubdivisionMap simplexTupleCenter n)^[k]
            (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)))) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have h := tupleGen_vertices_affine n
    have h' := singularGen_identity_map σ
    exact (ConcreteCategory.congr_hom (by
      rw [← Category.assoc, h]
      exact h' : tupleGen stdSimplex.single ≫ (simplexAffineChains n).f n ≫
        (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ) (1 : ℤ)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h := congrArg (fun f => f.f n) (simplexAffineChains_subdivision n)
    have h' := congrArg (fun f => f.f n) (singularSubdivision_naturality (singularSimplexTopMap σ))
    change (simplexAffineChains n).f n ≫ singularSubdivisionMap _ n =
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains n).f n at h
    change (integralSingularChains.map (singularSimplexTopMap σ)).f n ≫ singularSubdivisionMap X n =
      singularSubdivisionMap _ n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n at h'
    rw [← ModuleCat.comp_apply, h', ModuleCat.comp_apply,
      ← ModuleCat.comp_apply ((simplexAffineChains n).f n), h, ModuleCat.comp_apply]

theorem small_singularGen_mem_range {X : Type} [TopologicalSpace X] (U V : Set X)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : σ ∈ (singularSubset U ⊔ singularSubset V).obj (Opposite.op ⦋n⦌)) :
    singularGen σ (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  refine ⟨smallSingularGen U V ⟨σ, hσ⟩ (1 : ℤ), ?_⟩
  exact ConcreteCategory.congr_hom (smallSingularGen_inclusion U V ⟨σ, hσ⟩) (1 : ℤ)

end

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {X : Type} [TopologicalSpace X] (U V : Set X)

theorem singularGen_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k]
      (singularGen σ (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  let c : ℝ := (n : ℝ)/(n+1)
  obtain ⟨N, hN⟩ := finite_continuousMaps_eventually_small ({()} : Finset Unit)
    (fun _ : Unit => TopCat.toSSetObjEquiv (TopCat.of X) _ σ)
    U V hU hV hUV 1 c (by positivity) (simplexMeshFactor_lt_one n)
  refine ⟨N, fun k hk => ?_⟩
  rw [singularSubdivision_iterate_gen]
  let L := (simplexAffineChains n).f n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n
  have hspan : tupleMeshSpan n (c^k) ≤
      (LinearMap.range ((smallSingularChainInclusion U V).f n).hom).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro a ⟨v, hv, rfl⟩
    change L.hom (tupleGen v (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    dsimp only [L]
    change (tupleGen v ≫ (simplexAffineChains n).f n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n) (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    rw [tupleGen_affine_assoc, singularGen_map]
    apply small_singularGen_mem_range
    rw [mem_smallSingularSet_iff]
    have hmesh : ∀ a ∈ Set.range (simplexCombination v), ∀ b ∈ Set.range (simplexCombination v),
        dist a b ≤ 1 * c^k := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      simpa only [one_mul] using simplexCombination_pair_dist_le v s t (c^k) hv
    have h := hN k hk () (Finset.mem_singleton_self ()) _ hmesh
    rcases h with h | h
    · left
      intro p
      exact h _ ⟨p.down, rfl⟩
    · right
      intro p
      exact h _ ⟨p.down, rfl⟩
  exact hspan (universalTupleSubdivision_mesh n k)

end

theorem singularChain_submodule_eq_top {X : TopCat.{0}} (n : ℕ)
    (S : Submodule ℤ ((integralSingularChains.obj X).X n))
    (hS : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ (1 : ℤ) ∈ S) : S = ⊤ := by
  let : Module ℤ (((integralSingularChains.obj X).X n) ⧸ S) := Submodule.Quotient.module S
  let q : (integralSingularChains.obj X).X n ⟶ ModuleCat.of ℤ (((integralSingularChains.obj X).X n) ⧸ S) := ModuleCat.ofHom S.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change S.mkQ (singularGen σ (1 : ℤ)) = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hS σ)
  apply top_unique
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact ConcreteCategory.congr_hom hq a

variable {X : Type} [TopologicalSpace X] (U V : Set X)

def eventuallySmallChains (n : ℕ) : Submodule ℤ ((integralSingularChains.obj (TopCat.of X)).X n) where
  carrier := {a | ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
    LinearMap.range ((smallSingularChainInclusion U V).f n).hom}
  zero_mem' := by
    refine ⟨0, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_add]
    simp only [Module.End.pow_apply]
    exact Submodule.add_mem _ (hN k ((le_max_left N M).trans hk)) (hM k ((le_max_right N M).trans hk))
  smul_mem' := by
    rintro r a ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [((singularSubdivisionMap (TopCat.of X) n).hom ^ k).map_smul]
    simp only [Module.End.pow_apply]
    exact Submodule.smul_mem _ r (hN k hk)

theorem singularChain_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (n : ℕ)
    (a : (integralSingularChains.obj (TopCat.of X)).X n) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
      LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  have h : eventuallySmallChains U V n = ⊤ :=
    singularChain_submodule_eq_top n _ (fun σ => singularGen_eventually_small U V hU hV hUV σ)
  change a ∈ eventuallySmallChains U V n
  rw [h]
  trivial

end

section
open CategoryTheory Limits HomologicalComplex

theorem chainNext_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n-1 := by
  cases n <;> simp only [ChainComplex.next_nat_zero, ChainComplex.next_nat_succ, Nat.zero_sub, Nat.add_sub_cancel]

def chainCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

@[simp]
theorem chainCycle_i (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) :
    K.iCycles n (chainCycle K n a ha) = a := by
  exact (K.sc n).moduleCatCyclesIso_inv_iCycles_apply ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

theorem chain_cycle_boundary_zero (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.d n (n-1) (K.iCycles n z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d n (n-1)) z

theorem chain_homologyπ_eq_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.homologyπ n z = 0 ↔
      ∃ b : K.X (n+1), K.d (n+1) n b = K.iCycles n z := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← hi.eq_iff, map_zero]
  change ((K.homologyπ n ≫ K.homologyι n) z = 0) ↔ _
  rw [K.homology_π_ι]
  have h := (K.sc n).moduleCat_pOpcycles_eq_zero_iff (K.iCycles n z)
  change (K.pOpcycles n (K.iCycles n z) = 0) ↔
    ∃ b : K.X ((ComplexShape.down ℕ).prev n), K.d _ n b = K.iCycles n z at h
  rw [ChainComplex.prev ℕ n] at h
  exact h

@[simp]
theorem chain_cyclesMap_i {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    Q.iCycles n (cyclesMap f n z) = f.f n (P.iCycles n z) :=
  ConcreteCategory.congr_hom (cyclesMap_i f n) z

@[simp]
theorem chain_homologyMap_π {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    homologyMap f n (P.homologyπ n z) = Q.homologyπ n (cyclesMap f n z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) z

def chainIterate {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K) (k : ℕ) : K ⟶ K :=
  match k with
  | 0 => 𝟙 _
  | k + 1 => chainIterate s k ≫ s

@[simp]
theorem chainIterate_f_apply {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (k n : ℕ) (a : K.X n) : (chainIterate s k).f n a = (s.f n)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s.f n ((chainIterate s k).f n a) = _
    rw [ih, Function.iterate_succ_apply']

theorem chainIterate_homologyMap {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (k n : ℕ) :
    homologyMap (chainIterate s k) n = 𝟙 _ := by
  induction k with
  | zero => exact homologyMap_id K n
  | succ k ih => rw [chainIterate, homologyMap_comp, ih, hs, Category.id_comp]

theorem chainIterate_commute {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : P ⟶ Q) (s : P ⟶ P) (t : Q ⟶ Q) (h : s ≫ f = f ≫ t) (k : ℕ) :
    chainIterate s k ≫ f = f ≫ chainIterate t k := by
  induction k with
  | zero => simp only [chainIterate, Category.id_comp, Category.comp_id]
  | succ k ih => rw [chainIterate, chainIterate, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

end

open CategoryTheory Limits HomologicalComplex
section

theorem quasiIso_of_eventual_image
    {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q) [Mono f]
    (s : P ⟶ P) (t : Q ⟶ Q) (hcomm : s ≫ f = f ≫ t)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (ht : ∀ n, homologyMap t n = 𝟙 _)
    (hevent : ∀ n (a : Q.X n), ∃ k, (chainIterate t k).f n a ∈ LinearMap.range (f.f n).hom) :
    QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ n)).mp inferInstance y
    rw [chain_homologyMap_π] at hy
    obtain ⟨b, hb⟩ := (chain_homologyπ_eq_zero_iff Q n (cyclesMap f n z)).mp hy
    rw [chain_cyclesMap_i] at hb
    obtain ⟨k, w, hw⟩ := hevent (n+1) b
    have ha : P.d (n+1) n w = (chainIterate s k).f n (P.iCycles n z) := by
      apply (ModuleCat.mono_iff_injective (f.f n)).mp inferInstance
      have hc := ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
        (chainIterate_commute f s t hcomm k)) (P.iCycles n z)
      change f.f n ((chainIterate s k).f n (P.iCycles n z)) =
        (chainIterate t k).f n (f.f n (P.iCycles n z)) at hc
      rw [hc, ← hb]
      rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hw,
        ← ModuleCat.comp_apply, (chainIterate t k).comm, ModuleCat.comp_apply]
    have hz : P.homologyπ n (cyclesMap (chainIterate s k) n z) = 0 :=
      (chain_homologyπ_eq_zero_iff P n _).mpr ⟨w, by simpa using ha⟩
    rw [← chain_homologyMap_π, chainIterate_homologyMap s hs] at hz
    exact hz
  · intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ n)).mp inferInstance y
    obtain ⟨k, a, ha⟩ := hevent n (Q.iCycles n z)
    have hda : P.d n (n-1) a = 0 := by
      apply (ModuleCat.mono_iff_injective (f.f (n-1))).mp inferInstance
      rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, ha]
      rw [← chain_cyclesMap_i]
      exact chain_cycle_boundary_zero Q n _
    let w := chainCycle P n a hda
    have hw : cyclesMap f n w = cyclesMap (chainIterate t k) n z := by
      apply (ModuleCat.mono_iff_injective (Q.iCycles n)).mp inferInstance
      rw [chain_cyclesMap_i, chain_cyclesMap_i, chainCycle_i, ha]
    refine ⟨P.homologyπ n w, ?_⟩
    rw [chain_homologyMap_π, hw, ← chain_homologyMap_π, chainIterate_homologyMap t ht]
    rfl

theorem smallSingularChainInclusion_quasiIso {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    QuasiIso (smallSingularChainInclusion U V) := by
  apply quasiIso_of_eventual_image (smallSingularChainInclusion U V)
    (smallSubdivision U V) (singularSubdivision (TopCat.of X))
    (smallSubdivision_inclusion U V) (smallSubdivision_homologyMap U V)
    (singularSubdivision_homologyMap (TopCat.of X))
  intro n a
  obtain ⟨N, hN⟩ := singularChain_eventually_small U V hU hV hUV n a
  refine ⟨N, ?_⟩
  rw [chainIterate_f_apply]
  exact hN N le_rfl

end

end

end ScratchWedge

namespace WedgeDecomp

open scoped Topology BigOperators
open CategoryTheory Limits HomologicalComplex ContinuousMap ScratchWedge

noncomputable section

theorem openCover_jointly_epi {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace ↥(U ∩ V)]
    (m : ℕ) (hm : m ≠ 0)
    {Z : ModuleCat.{0} ℤ} (α β : (integralSingularHomology (m + 1)).obj (TopCat.of X) ⟶ Z)
    (hαU : (integralSingularHomology (m + 1)).map (subspaceInclusion U) ≫ α =
           (integralSingularHomology (m + 1)).map (subspaceInclusion U) ≫ β)
    (hαV : (integralSingularHomology (m + 1)).map (subspaceInclusion V) ≫ α =
           (integralSingularHomology (m + 1)).map (subspaceInclusion V) ≫ β) :
    α = β := by
  have hzero : IsZero ((integralSingularHomology m).obj (TopCat.of ↥(U ∩ V))) :=
    integralSingularHomology_isZero_contractible ↥(U ∩ V) m hm
  have hEx := smallMayerVietoris_exact U V m
  have hEpi : Epi (HomologicalComplex.homologyMap (smallMayerVietorisSequence U V).g (m + 1)) :=
    hEx.epi_f (hzero.eq_of_tgt _ _)
  have hQI : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  have hIso : IsIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) (m + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hQI.quasiIsoAt (m + 1))
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (m + 1)
  let g : (integralSingularChains.obj (TopCat.of ↥U) ⊞ integralSingularChains.obj (TopCat.of ↥V)) ⟶
      smallSingularChains U V := (smallMayerVietorisSequence U V).g
  let q : F.obj (smallSingularChains U V) ⟶ F.obj (integralSingularChains.obj (TopCat.of X)) :=
    F.map (smallSingularChainInclusion U V)
  haveI : Epi (F.map g) := hEpi
  haveI : IsIso q := hIso
  have hg_eq : g = biprod.desc (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V) :=
    CommSq.shortComplex_g _
  have hg_inl : (biprod.inl : integralSingularChains.obj (TopCat.of ↥U) ⟶ _) ≫ g ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion U) := by
    rw [hg_eq, biprod.inl_desc_assoc, singularChainsIntoSmallLeft_inclusion]
  have hg_inr : (biprod.inr : integralSingularChains.obj (TopCat.of ↥V) ⟶ _) ≫ g ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion V) := by
    rw [hg_eq, biprod.inr_desc_assoc, singularChainsIntoSmallRight_inclusion]
  let α' : F.obj (integralSingularChains.obj (TopCat.of X)) ⟶ Z := α
  let β' : F.obj (integralSingularChains.obj (TopCat.of X)) ⟶ Z := β
  have h1 : F.map biprod.inl ≫ F.map g ≫ q ≫ α' = F.map biprod.inl ≫ F.map g ≫ q ≫ β' := by
    have hl : F.map biprod.inl ≫ F.map g ≫ q = (integralSingularHomology (m + 1)).map (subspaceInclusion U) := by
      dsimp only [q]
      rw [← F.map_comp, ← F.map_comp, hg_inl]; rfl
    calc F.map biprod.inl ≫ F.map g ≫ q ≫ α'
        = (F.map biprod.inl ≫ F.map g ≫ q) ≫ α' := by simp only [Category.assoc]
      _ = (F.map biprod.inl ≫ F.map g ≫ q) ≫ β' := by rw [hl]; exact hαU
      _ = F.map biprod.inl ≫ F.map g ≫ q ≫ β' := by simp only [Category.assoc]
  have h2 : F.map biprod.inr ≫ F.map g ≫ q ≫ α' = F.map biprod.inr ≫ F.map g ≫ q ≫ β' := by
    have hr : F.map biprod.inr ≫ F.map g ≫ q = (integralSingularHomology (m + 1)).map (subspaceInclusion V) := by
      dsimp only [q]
      rw [← F.map_comp, ← F.map_comp, hg_inr]; rfl
    calc F.map biprod.inr ≫ F.map g ≫ q ≫ α'
        = (F.map biprod.inr ≫ F.map g ≫ q) ≫ α' := by simp only [Category.assoc]
      _ = (F.map biprod.inr ≫ F.map g ≫ q) ≫ β' := by rw [hr]; exact hαV
      _ = F.map biprod.inr ≫ F.map g ≫ q ≫ β' := by simp only [Category.assoc]
  have h3 : F.map g ≫ q ≫ α' = F.map g ≫ q ≫ β' := by
    have htot : F.map (biprod.fst : integralSingularChains.obj (TopCat.of ↥U) ⊞ integralSingularChains.obj (TopCat.of ↥V) ⟶ _) ≫ F.map biprod.inl +
        F.map (biprod.snd : integralSingularChains.obj (TopCat.of ↥U) ⊞ integralSingularChains.obj (TopCat.of ↥V) ⟶ _) ≫ F.map biprod.inr = 𝟙 _ := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
    rw [← Category.id_comp (F.map g ≫ q ≫ α'), ← Category.id_comp (F.map g ≫ q ≫ β'),
      ← htot, Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, h1, h2]
  exact (cancel_epi q).mp ((cancel_epi (F.map g)).mp h3)

abbrev BObj (n : ℕ) := Option (Fin (n + 1))
abbrev VObj (n r : ℕ) := Option (Fin r × Fin (n + 1))

def WSet (n r : ℕ) : Finset (Finset (VObj n r)) := by
  classical
  exact Finset.univ.filter fun s : Finset (VObj n r) =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

def BSet (n : ℕ) : Set (BObj n → ℝ) :=
  {x | x ∈ stdSimplex ℝ (BObj n) ∧ ∃ a, x a = 0}

def RWSet (n r : ℕ) : Set (VObj n r → ℝ) :=
  {y | y ∈ stdSimplex ℝ (VObj n r) ∧ ∃ s ∈ WSet n r, ∀ v, 0 < y v → v ∈ s}

def b0 (n : ℕ) : ↥(BSet n) :=
  ⟨fun | none => 1 | some _ => 0, by
    refine ⟨⟨fun a => by cases a <;> norm_num, ?_⟩, some ⟨0, Nat.succ_pos n⟩, rfl⟩
    rw [Fintype.sum_option]; simp⟩

def x0 (n r : ℕ) : ↥(RWSet n r) :=
  ⟨fun | none => 1 | some _ => 0, by
    classical
    refine ⟨⟨fun v => by cases v <;> norm_num, ?_⟩, {none}, ?_, ?_⟩
    · rw [Fintype.sum_option]; simp
    · simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.singleton_nonempty _, by simp, fun a b ha => by simp at ha⟩
    · intro v hv
      cases v with
      | none => exact Finset.mem_singleton_self none
      | some _ => norm_num at hv⟩

def embVal (n r : ℕ) (i : Fin r) (x : ↥(BSet n)) : ↥(RWSet n r) :=
  ⟨fun | none => x.1 none | some (i', k) => if i' = i then x.1 (some k) else 0, by
    classical
    refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
    · rcases v with _ | ⟨i', k⟩
      · exact x.2.1.1 none
      · dsimp; split_ifs; exact x.2.1.1 _; exact le_rfl
    · rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hinner : ∀ i' : Fin r, (∑ k : Fin (n + 1), if i' = i then x.1 (some k) else 0) =
          if i' = i then ∑ k : Fin (n + 1), x.1 (some k) else 0 := by
        intro i'; by_cases h : i' = i <;> simp [h]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq' Finset.univ i (fun _ => ∑ k : Fin (n + 1), x.1 (some k))]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hxsum := x.2.1.2
      rw [Fintype.sum_option] at hxsum
      exact hxsum
    · obtain ⟨a, ha⟩ := x.2.2
      let embO : BObj n → VObj n r := fun | none => none | some k => some (i, k)
      have hembO : Function.Injective embO := by
        rintro (_ | k1) (_ | k2) h <;> simp [embO] at h ⊢; exact h
      refine ⟨(Finset.univ.erase a).image embO, ?_, fun v hv => ?_⟩
      · simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · have hpos : 0 < (Finset.univ.erase a).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
              Fintype.card_option, Fintype.card_fin]; omega
          exact (Finset.card_pos.mp hpos).image embO
        · rw [Finset.card_image_of_injective _ hembO, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega
        · intro p q hp hq
          obtain ⟨a1, _, ha1⟩ := Finset.mem_image.mp hp
          obtain ⟨a2, _, ha2⟩ := Finset.mem_image.mp hq
          cases a1 <;> cases a2 <;> simp [embO] at ha1 ha2
          rw [← ha1, ← ha2]
      · rcases v with _ | ⟨i', k⟩
        · have hne : none ≠ a := fun h => by rw [← h] at ha; linarith
          exact Finset.mem_image.mpr ⟨none, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
        · dsimp at hv
          split_ifs at hv with hi'
          · subst hi'
            have hne : some k ≠ a := fun h => by rw [← h] at ha; linarith
            exact Finset.mem_image.mpr ⟨some k, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
          · linarith⟩

def embMap (n r : ℕ) (i : Fin r) : C(↥(BSet n), ↥(RWSet n r)) :=
  ⟨embVal n r i, Continuous.subtype_mk (continuous_pi fun v => by
    rcases v with _ | ⟨i', k⟩
    · exact (continuous_apply none).comp continuous_subtype_val
    · dsimp; split_ifs
      · exact (continuous_apply (some k)).comp continuous_subtype_val
      · exact continuous_const) _⟩

def pinchVal (n r : ℕ) (i : Fin r) (y : ↥(RWSet n r)) : ↥(BSet n) :=
  ⟨fun | none => 1 - ∑ k : Fin (n + 1), y.1 (some (i, k)) | some k => y.1 (some (i, k)), by
    classical
    have hy_sum := y.2.1.2
    have hsub_le : ∑ k : Fin (n + 1), y.1 (some (i, k)) ≤ 1 := by
      rw [← hy_sum, ← Finset.sum_image (f := y.1) (g := fun k : Fin (n + 1) => (some (i, k) : VObj n r))
        (fun a _ b _ h => (Prod.mk.inj (Option.some.inj h)).2)]
      exact Finset.sum_le_univ_sum_of_nonneg y.2.1.1
    refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
    · cases a with
      | none => linarith
      | some k => exact y.2.1.1 _
    · rw [Fintype.sum_option]; ring
    · obtain ⟨s, hsW, hsupp⟩ := y.2.2
      simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
      by_cases hall : ∀ k : Fin (n + 1), some (i, k) ∈ s
      · refine ⟨none, ?_⟩
        have hseq : s = Finset.univ.image (fun k : Fin (n + 1) => (some (i, k) : VObj n r)) := by
          refine (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv; exact hall k
          · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
            simp; exact hsW.2.1
        have hsum_one : ∑ k : Fin (n + 1), y.1 (some (i, k)) = 1 := by
          rw [← hy_sum, ← Finset.sum_image (f := y.1) (g := fun k : Fin (n + 1) => (some (i, k) : VObj n r))
            (fun a _ b _ h => (Prod.mk.inj (Option.some.inj h)).2), ← hseq]
          refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
          by_contra hne
          exact hv (hsupp v (lt_of_le_of_ne (y.2.1.1 v) (Ne.symm hne)))
        linarith
      · push Not at hall
        obtain ⟨k, hk⟩ := hall
        refine ⟨some k, ?_⟩
        by_contra hne
        exact hk (hsupp _ (lt_of_le_of_ne (y.2.1.1 _) (Ne.symm hne)))⟩

def pinchMap (n r : ℕ) (i : Fin r) : C(↥(RWSet n r), ↥(BSet n)) :=
  ⟨pinchVal n r i, Continuous.subtype_mk (continuous_pi fun a => by
    cases a with
    | none =>
      exact continuous_const.sub (continuous_finset_sum Finset.univ fun k _ =>
        (continuous_apply (some (i, k))).comp continuous_subtype_val)
    | some k => exact (continuous_apply (some (i, k))).comp continuous_subtype_val) _⟩

def SW (n r : ℕ) (T : Finset (Fin r)) : Set ↥(RWSet n r) :=
  {y | ∀ i : Fin r, i ∉ T → ∀ k : Fin (n + 1), y.1 (some (i, k)) = 0}

lemma isClosed_SW (n r : ℕ) (T : Finset (Fin r)) : IsClosed (SW n r T) := by
  have heq : SW n r T = ⋂ i : Fin r, ⋂ (_ : i ∉ T), ⋂ k : Fin (n + 1), {y : ↥(RWSet n r) | y.1 (some (i, k)) = 0} := by
    ext y; simp [SW]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun k =>
    isClosed_eq ((continuous_apply (some (i, k))).comp continuous_subtype_val) continuous_const

def retTVal (n r : ℕ) (T : Finset (Fin r)) (y : ↥(RWSet n r)) : VObj n r → ℝ := fun
  | none => 1 - ∑ i ∈ T, ∑ k : Fin (n + 1), y.1 (some (i, k))
  | some (i, k) => if i ∈ T then y.1 (some (i, k)) else 0

lemma retTVal_eq_self_of_mem {n r : ℕ} {T : Finset (Fin r)} {y : ↥(RWSet n r)} (hy : y ∈ SW n r T) :
    retTVal n r T y = y.1 := by
  funext v
  rcases v with _ | ⟨i, k⟩
  · dsimp only [retTVal]
    have htot := y.2.1.2
    rw [Fintype.sum_option, Fintype.sum_prod_type] at htot
    have hsub : ∑ i ∈ T, ∑ k : Fin (n + 1), y.1 (some (i, k)) =
        ∑ i : Fin r, ∑ k : Fin (n + 1), y.1 (some (i, k)) :=
      Finset.sum_subset (Finset.subset_univ T) fun i _ hi =>
        Finset.sum_eq_zero fun k _ => hy i hi k
    linarith
  · dsimp only [retTVal]
    split_ifs with hi
    · rfl
    · exact (hy i hi k).symm

lemma retTVal_eq_x0_of_notMem {n r : ℕ} {T : Finset (Fin r)} {y : ↥(RWSet n r)} (hy : y ∉ SW n r T) :
    retTVal n r T y = (x0 n r).1 := by
  classical
  simp only [SW, Set.mem_setOf_eq, not_forall] at hy
  obtain ⟨i0, hi0T, k0, hk0ne⟩ := hy
  have hk0pos : 0 < y.1 (some (i0, k0)) := lt_of_le_of_ne (y.2.1.1 _) (Ne.symm hk0ne)
  obtain ⟨s, hsW, hsupp⟩ := y.2.2
  simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
  have hi0s : some (i0, k0) ∈ s := hsupp _ hk0pos
  have hzero : ∀ i ∈ T, ∀ k : Fin (n + 1), y.1 (some (i, k)) = 0 := by
    intro i hiT k
    by_contra hne
    have hpos : 0 < y.1 (some (i, k)) := lt_of_le_of_ne (y.2.1.1 _) (Ne.symm hne)
    have his : some (i, k) ∈ s := hsupp _ hpos
    have heq : i = i0 := hsW.2.2 (i, k) (i0, k0) his hi0s
    exact hi0T (heq ▸ hiT)
  funext v
  rcases v with _ | ⟨i, k⟩
  · dsimp only [retTVal, x0]
    have hS : ∑ i ∈ T, ∑ k : Fin (n + 1), y.1 (some (i, k)) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k _ => hzero i hi k
    linarith
  · dsimp only [retTVal, x0]
    split_ifs with hi
    · exact hzero i hi k
    · rfl

lemma retTVal_mem {n r : ℕ} (T : Finset (Fin r)) (y : ↥(RWSet n r)) :
    retTVal n r T y ∈ RWSet n r := by
  by_cases hy : y ∈ SW n r T
  · rw [retTVal_eq_self_of_mem hy]; exact y.2
  · rw [retTVal_eq_x0_of_notMem hy]; exact (x0 n r).2

def retT (n r : ℕ) (T : Finset (Fin r)) : C(↥(RWSet n r), ↥(SW n r T)) :=
  ⟨fun y => ⟨⟨retTVal n r T y, retTVal_mem T y⟩, fun i hi k => by simp [retTVal, hi]⟩,
   Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v => by
     rcases v with _ | ⟨i, k⟩
     · exact continuous_const.sub (continuous_finset_sum T fun i _ =>
         continuous_finset_sum Finset.univ fun k _ =>
           (continuous_apply (some (i, k))).comp continuous_subtype_val)
     · dsimp [retTVal]; split_ifs
       · exact (continuous_apply (some (i, k))).comp continuous_subtype_val
       · exact continuous_const) _) _⟩

def inclT (n r : ℕ) (T : Finset (Fin r)) : C(↥(SW n r T), ↥(RWSet n r)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

lemma linear_homotopy_to_retT {n r : ℕ} (T : Finset (Fin r)) {Y : Type} [TopologicalSpace Y]
    (f : C(Y, ↥(RWSet n r)))
    (hf : ∀ y : Y, f y ∈ SW n r T ∨ 0 < (f y).1 none) :
    Nonempty (ContinuousMap.Homotopy f ((inclT n r T).comp ((retT n r T).comp f))) := by
  have hmem : ∀ (t : unitInterval) (y : Y),
      (fun v => (1 - (t : ℝ)) * (f y).1 v + (t : ℝ) * retTVal n r T (f y) v) ∈ RWSet n r := by
    intro t y
    by_cases hy : f y ∈ SW n r T
    · have heq : (fun v => (1 - (t : ℝ)) * (f y).1 v + (t : ℝ) * retTVal n r T (f y) v) = (f y).1 := by
        funext v; rw [retTVal_eq_self_of_mem hy]; ring
      rw [heq]; exact (f y).2
    · have hnone : 0 < (f y).1 none := (hf y).resolve_left hy
      rw [retTVal_eq_x0_of_notMem hy]
      obtain ⟨s, hsW, hsupp⟩ := (f y).2.2
      have hns : none ∈ s := hsupp none hnone
      refine ⟨⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) ((f y).2.1.1 v))
          (mul_nonneg t.2.1 ((x0 n r).2.1.1 v)), ?_⟩, s, hsW, fun v hv => ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (f y).2.1.2, (x0 n r).2.1.2]; ring
      · by_cases hvn : v = none
        · exact hvn ▸ hns
        · have hx0v : (x0 n r).1 v = 0 := by cases v with | none => exact absurd rfl hvn | some _ => rfl
          dsimp only at hv; rw [hx0v, mul_zero, add_zero] at hv
          have hfpos : 0 < (f y).1 v := by
            by_contra hle; push Not at hle
            have : (1 - (t : ℝ)) * (f y).1 v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) hle
            linarith
          exact hsupp v hfpos
  refine ⟨⟨⟨fun p => ⟨fun v => (1 - (p.1 : ℝ)) * (f p.2).1 v + (p.1 : ℝ) * retTVal n r T (f p.2) v, hmem p.1 p.2⟩,
    Continuous.subtype_mk (continuous_pi fun v =>
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply v).comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_apply v).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          (((retT n r T).comp f).continuous.comp continuous_snd)))))) _⟩,
    fun y => by ext v; simp, fun y => by ext v; simp [inclT, retT]⟩⟩

lemma linear_homotopy_pinch_const {n r : ℕ} (i : Fin r) {Y : Type} [TopologicalSpace Y]
    (f : C(Y, ↥(RWSet n r)))
    (hf : ∀ y : Y, (∀ k : Fin (n + 1), (f y).1 (some (i, k)) = 0) ∨ 0 < (f y).1 none) :
    Nonempty (ContinuousMap.Homotopy ((pinchMap n r i).comp f) (ContinuousMap.const Y (b0 n))) := by
  have hmem : ∀ (t : unitInterval) (y : Y),
      (fun a => (1 - (t : ℝ)) * (pinchMap n r i (f y)).1 a + (t : ℝ) * (b0 n).1 a) ∈ BSet n := by
    intro t y
    refine ⟨⟨fun a => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) ((pinchMap n r i (f y)).2.1.1 a))
        (mul_nonneg t.2.1 ((b0 n).2.1.1 a)), ?_⟩, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (pinchMap n r i (f y)).2.1.2, (b0 n).2.1.2]; ring
    · rcases hf y with hzero | hnone
      · refine ⟨some ⟨0, Nat.succ_pos n⟩, ?_⟩
        change (1 - (t : ℝ)) * (f y).1 (some (i, ⟨0, Nat.succ_pos n⟩)) + (t : ℝ) * 0 = 0
        rw [hzero, mul_zero, mul_zero, add_zero]
      · have hpinch_none : 0 < (pinchMap n r i (f y)).1 none := by
          change 0 < 1 - ∑ k : Fin (n + 1), (f y).1 (some (i, k))
          have htot := (f y).2.1.2
          rw [Fintype.sum_option, Fintype.sum_prod_type] at htot
          have hle : ∑ k : Fin (n + 1), (f y).1 (some (i, k)) ≤
              ∑ i' : Fin r, ∑ k : Fin (n + 1), (f y).1 (some (i', k)) :=
            Finset.single_le_sum (f := fun i' : Fin r => ∑ k : Fin (n + 1), (f y).1 (some (i', k)))
              (fun i' _ => Finset.sum_nonneg fun k _ => (f y).2.1.1 _) (Finset.mem_univ i)
          linarith
        obtain ⟨a, ha⟩ := (pinchMap n r i (f y)).2.2
        cases a with
        | none => linarith
        | some k => exact ⟨some k, by simp [ha, b0]⟩
  refine ⟨⟨⟨fun p => ⟨fun a => (1 - (p.1 : ℝ)) * (pinchMap n r i (f p.2)).1 a + (p.1 : ℝ) * (b0 n).1 a, hmem p.1 p.2⟩,
    Continuous.subtype_mk (continuous_pi fun a =>
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply a).comp (continuous_subtype_val.comp (((pinchMap n r i).comp f).continuous.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _⟩,
    fun y => by ext a; simp, fun y => by ext a; simp⟩⟩

theorem wedge_homology_decomp_subset (n r : ℕ) (hn : 2 ≤ n) (T : Finset (Fin r)) :
    (integralSingularHomology n).map (TopCat.ofHom (inclT n r T)) =
      ∑ i ∈ T,
        (integralSingularHomology n).map (TopCat.ofHom ((pinchMap n r i).comp (inclT n r T))) ≫
        (integralSingularHomology n).map (TopCat.ofHom (embMap n r i)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hct : ContractibleSpace ↥(SW (m + 1) r ∅) := by
      have hx0_mem : x0 (m + 1) r ∈ SW (m + 1) r ∅ := fun _ _ _ => rfl
      refine contractible_iff_id_nullhomotopic _ |>.mpr ⟨⟨x0 (m + 1) r, hx0_mem⟩,
        ⟨⟨⟨fun _ => ⟨x0 (m + 1) r, hx0_mem⟩, continuous_const⟩, ?_, fun _ => rfl⟩⟩⟩
      intro y
      ext v
      rcases v with _ | ⟨i, k⟩
      · have h0 : ∀ i k, y.1.1 (some (i, k)) = 0 := fun i k => y.2 i (Finset.notMem_empty i) k
        have htot := y.1.2.1.2
        rw [Fintype.sum_option, Fintype.sum_prod_type] at htot
        have hS : ∑ i : Fin r, ∑ k : Fin (m + 2), y.1.1 (some (i, k)) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => h0 i k
        change (1 : ℝ) = y.1.1 none
        linarith
      · exact (y.2 i (Finset.notMem_empty i) k).symm
    have hzero := integralSingularHomology_isZero_contractible ↥(SW (m + 1) r ∅) (m + 1) (Nat.succ_ne_zero m)
    exact hzero.eq_of_src _ _
  | @insert a T' ha ih =>
    let Y := ↥(SW (m + 1) r (insert a T'))
    let U : Set Y := {y | y.1 ∈ SW (m + 1) r {a} ∨ (1 / 2 : ℝ) < y.1.1 none}
    let V : Set Y := {y | y.1 ∈ SW (m + 1) r T' ∨ (1 / 2 : ℝ) < y.1.1 none}
    have hU_open : IsOpen U := by
      rw [← isClosed_compl_iff]
      have heq : Uᶜ = {y : Y | y.1.1 none ≤ 1 / 2} ∩ {y : Y | y.1 ∈ SW (m + 1) r T'} := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, U, not_or, not_lt]
        constructor
        · rintro ⟨hnotA, hle⟩
          refine ⟨hle, fun i hiT' k => ?_⟩
          by_cases hia : i = a
          · subst hia

            simp only [SW, Set.mem_setOf_eq, Finset.mem_singleton, not_forall] at hnotA
            obtain ⟨i0, hi0a, k0, hk0ne⟩ := hnotA
            have hk0pos : 0 < y.1.1 (some (i0, k0)) := lt_of_le_of_ne (y.1.2.1.1 _) (Ne.symm hk0ne)
            obtain ⟨s, hsW, hsupp⟩ := y.1.2.2
            simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
            by_contra hne
            have hpos : 0 < y.1.1 (some (i, k)) := lt_of_le_of_ne (y.1.2.1.1 _) (Ne.symm hne)
            exact hi0a (hsW.2.2 (i0, k0) (i, k) (hsupp _ hk0pos) (hsupp _ hpos))
          · exact y.2 i (by simp [hia, hiT']) k
        · rintro ⟨hle, hyT'⟩
          refine ⟨?_, hle⟩
          intro hyA

          have hall0 : ∀ i k, y.1.1 (some (i, k)) = 0 := fun i k => by
            by_cases hia : i = a
            · exact hyT' i (hia ▸ ha) k
            · exact hyA i (by simp [hia]) k
          have htot := y.1.2.1.2
          rw [Fintype.sum_option, Fintype.sum_prod_type] at htot
          have hS : ∑ i : Fin r, ∑ k : Fin (m + 2), y.1.1 (some (i, k)) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => hall0 i k
          linarith
      rw [heq]
      exact (isClosed_le ((continuous_apply none).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const).inter
        ((isClosed_SW (m + 1) r T').preimage continuous_subtype_val)
    have hV_open : IsOpen V := by
      rw [← isClosed_compl_iff]
      have heq : Vᶜ = {y : Y | y.1.1 none ≤ 1 / 2} ∩ {y : Y | y.1 ∈ SW (m + 1) r {a}} := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, V, not_or, not_lt]
        constructor
        · rintro ⟨hnotT', hle⟩
          refine ⟨hle, fun i hia k => ?_⟩
          have hia' : i ≠ a := by simpa using hia
          simp only [SW, Set.mem_setOf_eq, not_forall] at hnotT'
          obtain ⟨i0, hi0T', k0, hk0ne⟩ := hnotT'
          have hi0a : i0 = a := by
            by_contra hne
            exact hk0ne (y.2 i0 (by simp [hne, hi0T']) k0)
          subst hi0a
          have hk0pos : 0 < y.1.1 (some (i0, k0)) := lt_of_le_of_ne (y.1.2.1.1 _) (Ne.symm hk0ne)
          obtain ⟨s, hsW, hsupp⟩ := y.1.2.2
          simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
          by_contra hne
          have hpos : 0 < y.1.1 (some (i, k)) := lt_of_le_of_ne (y.1.2.1.1 _) (Ne.symm hne)
          exact hia' (hsW.2.2 (i, k) (i0, k0) (hsupp _ hpos) (hsupp _ hk0pos))
        · rintro ⟨hle, hyA⟩
          refine ⟨?_, hle⟩
          intro hyT'
          have hall0 : ∀ i k, y.1.1 (some (i, k)) = 0 := fun i k => by
            by_cases hia : i = a
            · exact hyT' i (hia ▸ ha) k
            · exact hyA i (by simp [hia]) k
          have htot := y.1.2.1.2
          rw [Fintype.sum_option, Fintype.sum_prod_type] at htot
          have hS : ∑ i : Fin r, ∑ k : Fin (m + 2), y.1.1 (some (i, k)) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => hall0 i k
          linarith
      rw [heq]
      exact (isClosed_le ((continuous_apply none).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const).inter
        ((isClosed_SW (m + 1) r {a}).preimage continuous_subtype_val)
    have hUV : U ∪ V = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_setOf_eq]
      by_cases hex : ∃ k : Fin (m + 2), y.1.1 (some (a, k)) ≠ 0
      · left; left
        obtain ⟨k0, hk0⟩ := hex
        have hk0pos : 0 < y.1.1 (some (a, k0)) := lt_of_le_of_ne (y.1.2.1.1 _) (Ne.symm hk0)
        obtain ⟨s, hsW, hsupp⟩ := y.1.2.2
        simp only [WSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
        intro i hia k
        have hia' : i ≠ a := by simpa using hia
        by_contra hne
        have hpos : 0 < y.1.1 (some (i, k)) := lt_of_le_of_ne (y.1.2.1.1 _) (Ne.symm hne)
        exact hia' (hsW.2.2 (i, k) (a, k0) (hsupp _ hpos) (hsupp _ hk0pos))
      · push Not at hex
        right; left
        intro i hiT' k
        by_cases hia : i = a
        · exact hia ▸ hex k
        · exact y.2 i (by simp [hia, hiT']) k
    have hInter_gt : ∀ y : ↥(U ∩ V), (1 / 2 : ℝ) < y.1.1.1 none := by
      intro y
      rcases y.2.1 with hyA | hgt
      · rcases y.2.2 with hyT' | hgt
        · have hall0 : ∀ i k, y.1.1.1 (some (i, k)) = 0 := fun i k => by
            by_cases hia : i = a
            · exact hyT' i (hia ▸ ha) k
            · exact hyA i (by simp [hia]) k
          have htot := y.1.1.2.1.2
          rw [Fintype.sum_option, Fintype.sum_prod_type] at htot
          have hS : ∑ i : Fin r, ∑ k : Fin (m + 2), y.1.1.1 (some (i, k)) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => hall0 i k
          linarith
        · exact hgt
      · exact hgt
    haveI hInter_ct : ContractibleSpace ↥(U ∩ V) := by
      have hx0_SW : x0 (m + 1) r ∈ SW (m + 1) r (insert a T') := fun _ _ _ => rfl
      have hx0_UV : (⟨x0 (m + 1) r, hx0_SW⟩ : Y) ∈ U ∩ V := ⟨Or.inr (by norm_num [x0]), Or.inr (by norm_num [x0])⟩
      let pt : ↥(U ∩ V) := ⟨⟨x0 (m + 1) r, hx0_SW⟩, hx0_UV⟩
      have hmem : ∀ (t : unitInterval) (y : ↥(U ∩ V)),
          (fun v => (1 - (t : ℝ)) * y.1.1.1 v + (t : ℝ) * (x0 (m + 1) r).1 v) ∈ RWSet (m + 1) r := by
        intro t y
        obtain ⟨s, hsW, hsupp⟩ := y.1.1.2.2
        have hns : none ∈ s := hsupp none (by linarith [hInter_gt y])
        refine ⟨⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (y.1.1.2.1.1 v))
            (mul_nonneg t.2.1 ((x0 (m + 1) r).2.1.1 v)), ?_⟩, s, hsW, fun v hv => ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, y.1.1.2.1.2, (x0 (m + 1) r).2.1.2]; ring
        · by_cases hvn : v = none
          · exact hvn ▸ hns
          · have hx0v : (x0 (m + 1) r).1 v = 0 := by cases v with | none => exact absurd rfl hvn | some _ => rfl
            dsimp only at hv; rw [hx0v, mul_zero, add_zero] at hv
            have hypos : 0 < y.1.1.1 v := by
              by_contra hle; push Not at hle
              have : (1 - (t : ℝ)) * y.1.1.1 v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) hle
              linarith
            exact hsupp v hypos
      refine contractible_iff_id_nullhomotopic _ |>.mpr ⟨pt, ⟨⟨⟨fun p => ⟨⟨⟨fun v => (1 - (p.1 : ℝ)) * p.2.1.1.1 v + (p.1 : ℝ) * (x0 (m + 1) r).1 v,
          hmem p.1 p.2⟩, fun i hi k => by simp [p.2.1.2 i hi k, x0]⟩,
          ⟨Or.inr (by change (1 / 2 : ℝ) < (1 - (p.1 : ℝ)) * p.2.1.1.1 none + (p.1 : ℝ) * 1
                      by_cases ht : (p.1 : ℝ) = 1
                      · rw [ht]; norm_num
                      · have hpos : 0 < 1 - (p.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.1.2.2 ht)
                        nlinarith [hInter_gt p.2, p.1.2.1]),
           Or.inr (by change (1 / 2 : ℝ) < (1 - (p.1 : ℝ)) * p.2.1.1.1 none + (p.1 : ℝ) * 1
                      by_cases ht : (p.1 : ℝ) = 1
                      · rw [ht]; norm_num
                      · have hpos : 0 < 1 - (p.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.1.2.2 ht)
                        nlinarith [hInter_gt p.2, p.1.2.1])⟩⟩,
        Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v =>
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_apply v).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_snd))))).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _) _) _⟩,
        fun y => by ext v; simp, fun y => by ext v; simp [pt]⟩⟩⟩
    apply openCover_jointly_epi U V hU_open hV_open hUV m hm
    ·
      rw [Preadditive.comp_sum, Finset.sum_insert ha]
      let fU : C(↥U, ↥(RWSet (m + 1) r)) := (inclT (m + 1) r (insert a T')).comp ⟨Subtype.val, continuous_subtype_val⟩
      have hU_ret : Nonempty (ContinuousMap.Homotopy fU ((embMap (m + 1) r a).comp ((pinchMap (m + 1) r a).comp fU))) := by
        obtain ⟨H⟩ := linear_homotopy_to_retT (n := m + 1) {a} fU (fun y => by
          rcases y.2 with hyA | hgt
          · exact Or.inl hyA
          · exact Or.inr (by change 0 < y.1.1.1 none; linarith))
        refine ⟨H.trans (ContinuousMap.Homotopy.refl _ |>.cast rfl ?_)⟩
        ext y v
        change retTVal (m + 1) r {a} (fU y) v = (embVal (m + 1) r a (pinchVal (m + 1) r a (fU y))).1 v
        rcases v with _ | ⟨i, k⟩
        · simp [retTVal, embVal, pinchVal]
        · dsimp only [retTVal, embVal, pinchVal]
          by_cases hia : i = a <;> simp [hia]
      have hU_term_a : (integralSingularHomology (m + 1)).map (subspaceInclusion U) ≫
          ((integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r a).comp (inclT (m + 1) r (insert a T')))) ≫
           (integralSingularHomology (m + 1)).map (TopCat.ofHom (embMap (m + 1) r a))) =
          (integralSingularHomology (m + 1)).map (subspaceInclusion U) ≫
          (integralSingularHomology (m + 1)).map (TopCat.ofHom (inclT (m + 1) r (insert a T'))) := by
        rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        obtain ⟨H⟩ := hU_ret
        exact (integralSingularHomology_homotopy H (m + 1)).symm
      have hU_other : ∀ i ∈ T',
          (integralSingularHomology (m + 1)).map (subspaceInclusion U) ≫
          ((integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r i).comp (inclT (m + 1) r (insert a T')))) ≫
           (integralSingularHomology (m + 1)).map (TopCat.ofHom (embMap (m + 1) r i))) = 0 := by
        intro i hiT'
        have hia : i ≠ a := fun h => ha (h ▸ hiT')
        rw [← Category.assoc, ← Functor.map_comp]
        obtain ⟨H⟩ := linear_homotopy_pinch_const i fU (fun y => by
          rcases y.2 with hyA | hgt
          · exact Or.inl fun k => hyA i (by simp [hia]) k
          · exact Or.inr (by change 0 < y.1.1.1 none; linarith))
        have h0 : (integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r i).comp fU)) = 0 :=
          (integralSingularHomology_homotopy H (m + 1)).trans (integralSingularHomology_const (b0 (m + 1)) (Nat.succ_ne_zero m))
        change (integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r i).comp fU)) ≫ _ = 0
        rw [h0, Limits.zero_comp]
      rw [hU_term_a, Finset.sum_eq_zero hU_other, add_zero]
    ·
      rw [Preadditive.comp_sum, Finset.sum_insert ha]
      let fV : C(↥V, ↥(RWSet (m + 1) r)) := (inclT (m + 1) r (insert a T')).comp ⟨Subtype.val, continuous_subtype_val⟩
      let rT' : C(↥V, ↥(SW (m + 1) r T')) := (retT (m + 1) r T').comp fV
      have hV_term_a : (integralSingularHomology (m + 1)).map (subspaceInclusion V) ≫
          ((integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r a).comp (inclT (m + 1) r (insert a T')))) ≫
           (integralSingularHomology (m + 1)).map (TopCat.ofHom (embMap (m + 1) r a))) = 0 := by
        rw [← Category.assoc, ← Functor.map_comp]
        obtain ⟨H⟩ := linear_homotopy_pinch_const a fV (fun y => by
          rcases y.2 with hyT' | hgt
          · exact Or.inl fun k => hyT' a ha k
          · exact Or.inr (by change 0 < y.1.1.1 none; linarith))
        have h0 : (integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r a).comp fV)) = 0 :=
          (integralSingularHomology_homotopy H (m + 1)).trans (integralSingularHomology_const (b0 (m + 1)) (Nat.succ_ne_zero m))
        change (integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r a).comp fV)) ≫ _ = 0
        rw [h0, Limits.zero_comp]
      rw [hV_term_a, zero_add]
      have hV_eq_i : ∀ i ∈ T',
          (integralSingularHomology (m + 1)).map (subspaceInclusion V) ≫
          ((integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r i).comp (inclT (m + 1) r (insert a T')))) ≫
           (integralSingularHomology (m + 1)).map (TopCat.ofHom (embMap (m + 1) r i))) =
          (integralSingularHomology (m + 1)).map (TopCat.ofHom rT') ≫
          ((integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r i).comp (inclT (m + 1) r T'))) ≫
           (integralSingularHomology (m + 1)).map (TopCat.ofHom (embMap (m + 1) r i))) := by
        intro i hiT'
        rw [← Category.assoc, ← Category.assoc]
        have hfeq : ((pinchMap (m + 1) r i).comp (inclT (m + 1) r (insert a T'))).comp ⟨Subtype.val, continuous_subtype_val⟩ =
            ((pinchMap (m + 1) r i).comp (inclT (m + 1) r T')).comp rT' := by
          ext y b
          change (pinchVal (m + 1) r i (fV y)).1 b = (pinchVal (m + 1) r i ⟨retTVal (m + 1) r T' (fV y), retTVal_mem T' (fV y)⟩).1 b
          cases b <;> simp [pinchVal, retTVal, hiT']
        have h1 : (integralSingularHomology (m + 1)).map (subspaceInclusion V) ≫
            (integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r i).comp (inclT (m + 1) r (insert a T')))) =
            (integralSingularHomology (m + 1)).map (TopCat.ofHom (((pinchMap (m + 1) r i).comp (inclT (m + 1) r (insert a T'))).comp ⟨Subtype.val, continuous_subtype_val⟩)) :=
          (Functor.map_comp _ _ _).symm
        have h2 : (integralSingularHomology (m + 1)).map (TopCat.ofHom rT') ≫
            (integralSingularHomology (m + 1)).map (TopCat.ofHom ((pinchMap (m + 1) r i).comp (inclT (m + 1) r T'))) =
            (integralSingularHomology (m + 1)).map (TopCat.ofHom (((pinchMap (m + 1) r i).comp (inclT (m + 1) r T')).comp rT')) :=
          (Functor.map_comp _ _ _).symm
        rw [h1, h2, hfeq]
      rw [Finset.sum_congr rfl hV_eq_i, ← Preadditive.comp_sum, ← ih, ← Functor.map_comp, ← Functor.map_comp]
      obtain ⟨H⟩ := linear_homotopy_to_retT (n := m + 1) T' fV (fun y => by
        rcases y.2 with hyT' | hgt
        · exact Or.inl hyT'
        · exact Or.inr (by change 0 < y.1.1.1 none; linarith))
      exact integralSingularHomology_homotopy H (m + 1)

theorem wedge_homology_decomp (n r : ℕ) (hn : 2 ≤ n) :
    ∑ i : Fin r,
      (integralSingularHomology n).map (TopCat.ofHom (pinchMap n r i)) ≫
      (integralSingularHomology n).map (TopCat.ofHom (embMap n r i)) =
    𝟙 ((integralSingularHomology n).obj (TopCat.of ↥(RWSet n r))) := by
  let invU : C(↥(RWSet n r), ↥(SW n r Finset.univ)) :=
    ⟨fun y => ⟨y, fun i hi => absurd (Finset.mem_univ i) hi⟩, continuous_id.subtype_mk _⟩
  have hcomp : (inclT n r Finset.univ).comp invU = ContinuousMap.id _ := rfl
  have hsub := wedge_homology_decomp_subset n r hn Finset.univ
  have hpre := congrArg ((integralSingularHomology n).map (TopCat.ofHom invU) ≫ ·) hsub
  rw [← Functor.map_comp, Preadditive.comp_sum] at hpre
  have hlhs : (integralSingularHomology n).map (TopCat.ofHom invU ≫ TopCat.ofHom (inclT n r Finset.univ)) =
      𝟙 ((integralSingularHomology n).obj (TopCat.of ↥(RWSet n r))) := by
    change (integralSingularHomology n).map (𝟙 (TopCat.of ↥(RWSet n r))) = _
    exact CategoryTheory.Functor.map_id _ _
  rw [hlhs] at hpre
  rw [hpre]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

end

end WedgeDecomp

namespace FinalGlue

open CategoryTheory AlgebraicTopology ContinuousMap

theorem main_h1 : Aux361723.Model.Claim1 := by
  intro n r hn j
  dsimp only
  intro g g0 pinch hg0 hpinch hdeg
  let O := Option (Fin (n + 1))
  let V := Option (Fin r × Fin (n + 1))
  let W := Finset.univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ O ∧ ∃ a, x a = 0}
  let RW := {y : V → ℝ | y ∈ stdSimplex ℝ V ∧ ∃ s ∈ W, ∀ v, 0 < y v → v ∈ s}
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  have hRW_eq_W : RW = WedgeDecomp.RWSet n r := by
    ext y; constructor <;> rintro ⟨h1, s, hs, h2⟩ <;>
      exact ⟨h1, s, by simpa [W, WedgeDecomp.WSet] using hs, h2⟩
  have hRW_eq_P : WedgeDecomp.RWSet n r = ScratchPi.RWSet n r := by
    ext y; constructor <;> rintro ⟨h1, s, hs, h2⟩ <;>
      exact ⟨h1, s, by simpa [WedgeDecomp.WSet, ScratchPi.WSet] using hs, h2⟩
  have hRW_eq_P3 : WedgeDecomp.RWSet n r = ScratchPi3.RWSet n r := by
    ext y; constructor <;> rintro ⟨h1, s, hs, h2⟩ <;>
      exact ⟨h1, s, by simpa [WedgeDecomp.WSet, ScratchPi3.WSet] using hs, h2⟩
  let eW : ↥RW ≃ₜ ↥(WedgeDecomp.RWSet n r) := Homeomorph.setCongr hRW_eq_W
  let eP : ↥(WedgeDecomp.RWSet n r) ≃ₜ ↥(ScratchPi.RWSet n r) := Homeomorph.setCongr hRW_eq_P
  let eP3 : ↥(WedgeDecomp.RWSet n r) ≃ₜ ↥(ScratchPi3.RWSet n r) := Homeomorph.setCongr hRW_eq_P3
  let eW_to : C(↥RW, ↥(WedgeDecomp.RWSet n r)) := ⟨eW, eW.continuous⟩
  let eW_inv : C(↥(WedgeDecomp.RWSet n r), ↥RW) := ⟨eW.symm, eW.symm.continuous⟩
  let eP_to : C(↥(WedgeDecomp.RWSet n r), ↥(ScratchPi.RWSet n r)) := ⟨eP, eP.continuous⟩
  let eP_inv : C(↥(ScratchPi.RWSet n r), ↥(WedgeDecomp.RWSet n r)) := ⟨eP.symm, eP.symm.continuous⟩
  let eP3_to : C(↥(WedgeDecomp.RWSet n r), ↥(ScratchPi3.RWSet n r)) := ⟨eP3, eP3.continuous⟩
  let gW : C(↥(WedgeDecomp.BSet n), ↥(WedgeDecomp.RWSet n r)) := eW_to.comp g
  let g0W : C(↥(WedgeDecomp.BSet n), ↥(WedgeDecomp.RWSet n r)) := eW_to.comp g0
  have hg0W_eq : g0W = WedgeDecomp.embMap n r j := by
    ext x v
    exact hg0 x v
  have hpinch_eq_map : ∀ i : Fin r, (pinch i).comp eW_inv = WedgeDecomp.pinchMap n r i := by
    intro i
    ext y a
    exact congrFun (hpinch i (eW.symm y)) a

  obtain ⟨g1P, hg1P_pt, ⟨H_pt_P⟩⟩ := ScratchPi.exists_pointed_homotopy (by omega : 1 ≤ n) (eP_to.comp gW)
  let g1W : C(↥(WedgeDecomp.BSet n), ↥(WedgeDecomp.RWSet n r)) := eP_inv.comp g1P
  have hg1W_pt : g1W (WedgeDecomp.b0 n) = WedgeDecomp.x0 n r := by
    ext v
    have := congrArg (fun z : ↥(ScratchPi.RWSet n r) => z.1 v) hg1P_pt
    exact this
  have hg0W_pt : g0W (WedgeDecomp.b0 n) = WedgeDecomp.x0 n r := by
    rw [hg0W_eq]
    ext v
    rcases v with _ | ⟨i, k⟩
    · rfl
    · change (if i = j then (0 : ℝ) else 0) = 0; simp
  have hH_g_g1 : Nonempty (ContinuousMap.Homotopy gW g1W) :=
    ⟨⟨⟨fun p => eP.symm (H_pt_P p), eP.symm.continuous.comp H_pt_P.continuous⟩,
      fun x => (congrArg eP.symm (H_pt_P.map_zero_left x)).trans (eP.symm_apply_apply (gW x)),
      fun x => congrArg eP.symm (H_pt_P.map_one_left x)⟩⟩

  have hpinch_g1 : ∀ i : Fin r,
      Hn.map (TopCat.ofHom ((WedgeDecomp.pinchMap n r i).comp g1W)) =
      (if i = j then (1 : ℤ) else 0) • 𝟙 (Hn.obj (TopCat.of ↥(WedgeDecomp.BSet n))) := by
    intro i
    obtain ⟨H1⟩ := hH_g_g1
    have hH_comp : ContinuousMap.Homotopy ((WedgeDecomp.pinchMap n r i).comp gW)
        ((WedgeDecomp.pinchMap n r i).comp g1W) :=
      ⟨⟨fun p => WedgeDecomp.pinchMap n r i (H1 p),
        (WedgeDecomp.pinchMap n r i).continuous.comp H1.continuous⟩,
        fun x => congrArg (WedgeDecomp.pinchMap n r i) (H1.map_zero_left x),
        fun x => congrArg (WedgeDecomp.pinchMap n r i) (H1.map_one_left x)⟩
    have heq_hom : Hn.map (TopCat.ofHom ((WedgeDecomp.pinchMap n r i).comp g1W)) =
        Hn.map (TopCat.ofHom ((WedgeDecomp.pinchMap n r i).comp gW)) :=
      (ScratchWedge.integralSingularHomology_homotopy hH_comp n).symm
    rw [heq_hom]
    have hcomp_eq : (WedgeDecomp.pinchMap n r i).comp gW = (pinch i).comp g := by
      rw [← hpinch_eq_map i]
      ext x a
      change (pinch i (eW.symm (eW (g x)))).1 a = (pinch i (g x)).1 a
      rw [eW.symm_apply_apply]
    rw [hcomp_eq]
    exact hdeg i
  have hpinch_g0 : ∀ i : Fin r,
      Hn.map (TopCat.ofHom ((WedgeDecomp.pinchMap n r i).comp g0W)) =
      (if i = j then (1 : ℤ) else 0) • 𝟙 (Hn.obj (TopCat.of ↥(WedgeDecomp.BSet n))) := by
    intro i
    rw [hg0W_eq]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, one_zsmul]
      have hid : (WedgeDecomp.pinchMap n r i).comp (WedgeDecomp.embMap n r i) = ContinuousMap.id _ := by
        ext x a
        cases a with
        | none =>
          change 1 - ∑ k : Fin (n + 1), (if i = i then x.1 (some k) else 0) = x.1 none
          have htot := x.2.1.2
          rw [Fintype.sum_option] at htot
          simp only [↓reduceIte]
          linarith
        | some k =>
          change (if i = i then x.1 (some k) else 0) = x.1 (some k)
          simp
      rw [hid]
      exact CategoryTheory.Functor.map_id _ _
    · rw [if_neg hij, zero_zsmul]
      have hconst : (WedgeDecomp.pinchMap n r i).comp (WedgeDecomp.embMap n r j) =
          ContinuousMap.const _ (WedgeDecomp.b0 n) := by
        ext x a
        cases a with
        | none =>
          change 1 - ∑ k : Fin (n + 1), (if i = j then x.1 (some k) else 0) = 1
          simp [hij]
        | some k =>
          change (if i = j then x.1 (some k) else 0) = 0
          simp [hij]
      rw [hconst]
      exact ScratchWedge.integralSingularHomology_const (WedgeDecomp.b0 n) (by omega)
  have hH_eq : Hn.map (TopCat.ofHom g1W) = Hn.map (TopCat.ofHom g0W) := by
    have hdecomp : ∑ i : Fin r,
        Hn.map (TopCat.ofHom (WedgeDecomp.pinchMap n r i)) ≫
        Hn.map (TopCat.ofHom (WedgeDecomp.embMap n r i)) =
        𝟙 (Hn.obj (TopCat.of ↥(WedgeDecomp.RWSet n r))) :=
      WedgeDecomp.wedge_homology_decomp n r hn
    calc Hn.map (TopCat.ofHom g1W)
        = Hn.map (TopCat.ofHom g1W) ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = Hn.map (TopCat.ofHom g1W) ≫
            ∑ i : Fin r, Hn.map (TopCat.ofHom (WedgeDecomp.pinchMap n r i)) ≫
              Hn.map (TopCat.ofHom (WedgeDecomp.embMap n r i)) := by rw [← hdecomp]
      _ = ∑ i : Fin r, Hn.map (TopCat.ofHom ((WedgeDecomp.pinchMap n r i).comp g1W)) ≫
            Hn.map (TopCat.ofHom (WedgeDecomp.embMap n r i)) := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Category.assoc, ← Functor.map_comp]; rfl
      _ = ∑ i : Fin r, Hn.map (TopCat.ofHom ((WedgeDecomp.pinchMap n r i).comp g0W)) ≫
            Hn.map (TopCat.ofHom (WedgeDecomp.embMap n r i)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hpinch_g1 i, hpinch_g0 i]
      _ = Hn.map (TopCat.ofHom g0W) ≫
            ∑ i : Fin r, Hn.map (TopCat.ofHom (WedgeDecomp.pinchMap n r i)) ≫
              Hn.map (TopCat.ofHom (WedgeDecomp.embMap n r i)) := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          symm
          rw [← Category.assoc, ← Functor.map_comp]; rfl
      _ = Hn.map (TopCat.ofHom g0W) ≫ 𝟙 _ := by rw [hdecomp]
      _ = Hn.map (TopCat.ofHom g0W) := Category.comp_id _

  have hpc : PathConnectedSpace ↥(WedgeDecomp.RWSet n r) := by
    have hpcP := ScratchPi.rw_pathConnected n r (by omega)
    exact eP.symm.surjective.pathConnectedSpace eP.symm.continuous
  have hpi : ∀ k : ℕ, 1 ≤ k → k < n →
      Subsingleton (HomotopyGroup.Pi k ↥(WedgeDecomp.RWSet n r) (WedgeDecomp.x0 n r)) := by
    intro k hk1 hkn
    have hsub3 := ScratchPi3.rw_pi_subsingleton n r hn k hk1 hkn
    have hall : ∀ a : HomotopyGroup.Pi k ↥(WedgeDecomp.RWSet n r) (WedgeDecomp.x0 n r),
        a = ⟦GenLoop.const⟧ := by
      intro a
      refine Quotient.inductionOn a fun f => ?_
      let f3 : GenLoop (Fin k) ↥(ScratchPi3.RWSet n r) (ScratchPi3.x0 n r) :=
        ⟨eP3_to.comp f.1, fun u hu => by
          ext v; exact congrArg (fun z : ↥(WedgeDecomp.RWSet n r) => z.1 v) (f.2 u hu)⟩
      have heq3 : (⟦f3⟧ : HomotopyGroup.Pi k ↥(ScratchPi3.RWSet n r) (ScratchPi3.x0 n r)) =
          ⟦GenLoop.const⟧ := @Subsingleton.elim _ hsub3 _ _
      obtain ⟨H3⟩ := Quotient.exact heq3
      refine Quotient.sound ⟨⟨⟨⟨fun p => eP3.symm (H3 p), eP3.symm.continuous.comp H3.continuous⟩,
        fun u => (congrArg eP3.symm (H3.map_zero_left u)).trans (eP3.symm_apply_apply (f.1 u)),
        fun u => (congrArg eP3.symm (H3.map_one_left u)).trans (by ext v; rfl)⟩,
        fun t u hu => (congrArg eP3.symm (H3.prop' t u hu)).trans (eP3.symm_apply_apply (f.1 u))⟩⟩
    exact ⟨fun a b => (hall a).trans (hall b).symm⟩

  obtain ⟨H_simp, hH0, hH1, hHbd⟩ := ScratchHurewicz.hurewicz_eq_of_homology_eq
    (WedgeDecomp.b0 n) (WedgeDecomp.x0 n r) n hn hpc hpi g1W g0W hg1W_pt hg0W_pt hH_eq
    (ScratchPi2.collapseMap n) (fun t ht => (ScratchPi2.collapseMap_eq_b0_iff t).mpr ht)
  obtain ⟨H_g1_g0⟩ := ScratchPi2.homotopy_of_collapse_homotopy (by omega : 1 ≤ n) H_simp hH0 hH1 hHbd
  obtain ⟨H_g_g1⟩ := hH_g_g1
  let H_tot := H_g_g1.trans H_g1_g0
  exact ⟨⟨⟨fun p => eW.symm (H_tot p), eW.symm.continuous.comp H_tot.continuous⟩,
    fun x => (congrArg eW.symm (H_tot.map_zero_left x)).trans (eW.symm_apply_apply (g x)),
    fun x => (congrArg eW.symm (H_tot.map_one_left x)).trans (eW.symm_apply_apply (g0 x))⟩⟩

end FinalGlue

end OMA.P_mo_361723_R1_H4_R1_H3_R1_H1

private theorem modelOne : Aux361723.Model.Claim1 :=
  OMA.P_mo_361723_R1_H4_R1_H3_R1_H1.FinalGlue.main_h1
end

section
open Finset Sum Function

namespace OMA.P_mo_361723_R1_H4_R1_H3_R1_H2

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

private lemma compactSpace_realization_local {m : ℕ} (S : Finset (Finset (Fin m))) :
    CompactSpace ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} := by
  have heq : {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} =
      stdSimplex ℝ (Fin m) ∩ ⋃ σ ∈ S, ⋂ (u : Fin m) (_ : u ∉ σ), {x : Fin m → ℝ | x u = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx, σ, hσ, hsupp⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hne; exact hu (hsupp u (lt_of_le_of_ne (hx.1 u) (Ne.symm hne)))
    · rintro ⟨hx, σ, hσ, hzero⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hnot; exact (ne_of_gt hu) (hzero u hnot)
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ (Fin m)) ?_
  refine S.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply u) continuous_const

private lemma dist_pi_le_of_coord {m : ℕ} {x y : Fin m → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ w : Fin m, |x w - y w| ≤ D) : dist x y ≤ D := by
  rw [dist_pi_le_iff hD]
  intro w; rw [Real.dist_eq]; exact h w

private lemma coord_diff_le_dist {m : ℕ} {x y : Fin m → ℝ} (w : Fin m) :
    |x w - y w| ≤ dist x y := by
  rw [← Real.dist_eq]; exact dist_le_pi_dist x y w

private lemma barycenter_dist_shrink {m N : ℕ} {pos : Fin N → Fin m → ℝ}
    {σ1 σ2 : Finset (Fin N)} {D : ℝ} (hD : 0 ≤ D)
    (h1ne : σ1.Nonempty) (hsub : σ1 ⊆ σ2) (hcard2 : σ2.card ≤ m)
    (hdiam : ∀ u ∈ σ2, ∀ v ∈ σ2, dist (pos u) (pos v) ≤ D) :
    dist ((σ1.card : ℝ)⁻¹ • ∑ u ∈ σ1, pos u) ((σ2.card : ℝ)⁻¹ • ∑ u ∈ σ2, pos u) ≤
      ((m : ℝ) / ((m : ℝ) + 1)) * D := by
  by_cases heq : σ1 = σ2
  · subst heq; rw [dist_self]; exact mul_nonneg (by positivity) hD
  · have hss : σ1 ⊂ σ2 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
    let p : ℝ := σ1.card
    let q : ℝ := σ2.card
    have hp_pos : 0 < p := Nat.cast_pos.mpr (Finset.card_pos.mpr h1ne)
    have hlt_nat : σ1.card < σ2.card := Finset.card_lt_card hss
    have hq_pos : 0 < q := by dsimp only [q]; exact Nat.cast_pos.mpr (by omega)
    have hqp_pos : 0 < q - p := by
      dsimp only [p, q]; exact sub_pos.mpr (Nat.cast_lt.mpr hlt_nat)
    have hdiff_card : ((σ2 \ σ1).card : ℝ) = q - p := by
      have hnat : (σ2 \ σ1).card + σ1.card = σ2.card := Finset.card_sdiff_add_card_eq_card hsub
      have hcast : ((σ2 \ σ1).card : ℝ) + p = q := by dsimp only [p, q]; exact_mod_cast hnat
      linarith
    have hratio : (q - p) / q ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have h1le_p : (1 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast (Finset.card_pos.mpr h1ne)
      have hq_le_m : q ≤ m := by dsimp only [q]; exact_mod_cast hcard2
      rw [div_le_div_iff₀ hq_pos (by linarith)]
      nlinarith
    refine dist_pi_le_of_coord (mul_nonneg (by positivity) hD) fun w => ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsplit : ∑ u ∈ σ2, pos u w = (∑ u ∈ σ1, pos u w) + ∑ u ∈ σ2 \ σ1, pos u w := by
      rw [← Finset.sum_sdiff hsub, add_comm]
    have hrewrite : p⁻¹ * (∑ u ∈ σ1, pos u w) - q⁻¹ * (∑ u ∈ σ2, pos u w) =
        ((q - p) / q) * ((p * (q - p))⁻¹ * ∑ u ∈ σ1, ∑ v ∈ σ2 \ σ1, (pos u w - pos v w)) := by
      rw [hsplit]
      have hdbl : ∑ u ∈ σ1, ∑ v ∈ σ2 \ σ1, (pos u w - pos v w) =
          (q - p) * (∑ u ∈ σ1, pos u w) - p * (∑ v ∈ σ2 \ σ1, pos v w) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [hdiff_card]
      rw [hdbl]
      field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos, ne_of_gt hqp_pos]
      ring
    rw [hrewrite, abs_mul, abs_of_nonneg (div_nonneg hqp_pos.le hq_pos.le),
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hp_pos.le hqp_pos.le))]
    have hbound : |∑ u ∈ σ1, ∑ v ∈ σ2 \ σ1, (pos u w - pos v w)| ≤ (p * (q - p)) * D := by
      calc |∑ u ∈ σ1, ∑ v ∈ σ2 \ σ1, (pos u w - pos v w)|
          ≤ ∑ u ∈ σ1, |∑ v ∈ σ2 \ σ1, (pos u w - pos v w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ σ1, ∑ v ∈ σ2 \ σ1, |pos u w - pos v w| :=
            Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ σ1, ∑ v ∈ σ2 \ σ1, D :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv =>
              (coord_diff_le_dist w).trans (hdiam u (hsub hu) v (Finset.mem_sdiff.mp hv).1)
        _ = (p * (q - p)) * D := by
            simp only [Finset.sum_const, nsmul_eq_mul, hdiff_card]; ring
    have hstep1 : (p * (q - p))⁻¹ * |∑ u ∈ σ1, ∑ v ∈ σ2 \ σ1, (pos u w - pos v w)| ≤ D := by
      have h1 := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (mul_nonneg hp_pos.le hqp_pos.le))
      rwa [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (ne_of_gt hp_pos) (ne_of_gt hqp_pos)), one_mul] at h1
    exact (mul_le_mul_of_nonneg_left hstep1 (div_nonneg hqp_pos.le hq_pos.le)).trans
      (mul_le_mul_of_nonneg_right hratio hD)

private lemma iterated_barycentric_Q {n r m : ℕ}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → Option (Fin r × Fin (n + 1))) → Prop}
    (hQ : QClosed (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) Q)
    (S : Finset (Finset (Fin m))) (f1 f2 : Fin m → Option (Fin r × Fin (n + 1)))
    (hS1 : IsSimpMap (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) S f1)
    (hS2 : IsSimpMap (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) S f2) :
    let V := Option (Fin r × Fin (n + 1))
    let W : Finset (Finset V) := univ.filter fun s =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    let R := {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
    ∀ k : ℕ, ∃ (N : ℕ) (T : Finset (Finset (Fin N))) (pos : Fin N → Fin m → ℝ) (F1 F2 : Fin N → V),
      IsSimpMap W T F1 ∧ IsSimpMap W T F2 ∧
      (∀ σ ∈ T, σ.card ≤ m) ∧
      (∀ u, pos u ∈ R) ∧
      (∀ σ ∈ T, ∀ u ∈ σ, ∀ v ∈ σ, dist (pos u) (pos v) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ k) ∧
      (∀ σ ∈ T, ∃ τ ∈ S, ∀ u ∈ σ, ∀ w : Fin m, 0 < pos u w → w ∈ τ) ∧
      (∀ u, ∃ w : Fin m, 0 < pos u w ∧ F1 u = f1 w ∧ F2 u = f2 w) ∧
      (Q m S f1 ↔ Q N T F1) ∧ (Q m S f2 ↔ Q N T F2) := by
  classical
  intro V W R k
  have hW_dc := wedgeW_down_closed n r
  induction k with
  | zero =>

    let U : Finset (Fin m) := univ.filter fun u => {u} ∈ S
    let eU := Fintype.equivFin ↥U
    let emb : Fin (Fintype.card ↥U) ↪ Fin m :=
      ⟨fun i => (eU.symm i).1, fun a b h => eU.symm.injective (Subtype.ext h)⟩
    let T0 : Finset (Finset (Fin (Fintype.card ↥U))) :=
      univ.filter fun σ => σ.image emb ∈ S
    let pos0 : Fin (Fintype.card ↥U) → Fin m → ℝ := fun i w => if w = emb i then 1 else 0
    let F10 : Fin (Fintype.card ↥U) → V := f1 ∘ emb
    let F20 : Fin (Fintype.card ↥U) → V := f2 ∘ emb
    have hT0_img : T0.image (image emb) = S := by
      ext σ
      simp only [Finset.mem_image, T0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, hτ, rfl⟩; exact hτ
      · intro hσ
        let τ := univ.filter fun i : Fin (Fintype.card ↥U) => emb i ∈ σ
        have hτeq : τ.image emb = σ := by
          ext u; simp only [Finset.mem_image, τ, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hu
            have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hS1 σ hσ).2.1 {u} (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)⟩
            have hemb_u : emb (eU ⟨u, huU⟩) = u := by
              change (eU.symm (eU ⟨u, huU⟩)).1 = u
              rw [Equiv.symm_apply_apply]
            exact ⟨eU ⟨u, huU⟩, by rw [hemb_u]; exact hu, hemb_u⟩
        exact ⟨τ, hτeq.symm ▸ hσ, hτeq⟩
    have hT0_1 : IsSimpMap W T0 F10 := by
      intro σ hσ
      have hσS : σ.image emb ∈ S := (Finset.mem_filter.mp hσ).2
      refine ⟨Finset.nonempty_of_ne_empty fun h => by
        rw [h, Finset.image_empty] at hσS; exact (hS1 ∅ hσS).1.ne_empty rfl,
        fun τ hτσ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hS1 _ hσS).2.1 (τ.image emb) (Finset.image_subset_image hτσ) (hτ.image _)⟩, ?_⟩
      have := (hS1 _ hσS).2.2; rwa [Finset.image_image] at this
    have hT0_2 : IsSimpMap W T0 F20 := by
      intro σ hσ
      have hσS : σ.image emb ∈ S := (Finset.mem_filter.mp hσ).2
      refine ⟨(hT0_1 σ hσ).1, (hT0_1 σ hσ).2.1, ?_⟩
      have := (hS2 _ hσS).2.2; rwa [Finset.image_image] at this
    refine ⟨Fintype.card ↥U, T0, pos0, F10, F20, hT0_1, hT0_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ _
      calc σ.card = (σ.image emb).card := (Finset.card_image_of_injective σ emb.injective).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := Fintype.card_fin m
    · intro i
      have hiU : emb i ∈ U := (eU.symm i).2
      have hiS : {emb i} ∈ S := (Finset.mem_filter.mp hiU).2
      exact ⟨basis_vec_mem_stdSimplex (emb i), {emb i}, hiS, fun w hw => by
        dsimp only [pos0] at hw; split_ifs at hw with h
        · exact Finset.mem_singleton.mpr h
        · linarith⟩
    · intro σ _ u _ v _
      rw [pow_zero]
      refine dist_pi_le_of_coord zero_le_one fun w => ?_
      dsimp only [pos0]; split_ifs <;> norm_num
    · intro σ hσ
      refine ⟨σ.image emb, (Finset.mem_filter.mp hσ).2, fun u hu w hw => ?_⟩
      dsimp only [pos0] at hw; split_ifs at hw with h
      · exact h ▸ Finset.mem_image_of_mem emb hu
      · linarith
    · intro i
      exact ⟨emb i, by simp [pos0], rfl, rfl⟩
    · have h1 := QType_of_inj hW_dc hQ emb T0 F10 f1 hT0_1 (fun _ => rfl)
      rw [hT0_img] at h1
      exact ((QType_iff_Q hW_dc hQ S f1 hS1).symm.trans h1.symm).trans (QType_iff_Q hW_dc hQ T0 F10 hT0_1)
    · have h2 := QType_of_inj hW_dc hQ emb T0 F20 f2 hT0_2 (fun _ => rfl)
      rw [hT0_img] at h2
      exact ((QType_iff_Q hW_dc hQ S f2 hS2).symm.trans h2.symm).trans (QType_iff_Q hW_dc hQ T0 F20 hT0_2)
  | succ k ih =>
    obtain ⟨N, T, pos, F1, F2, hT1, hT2, hcard_m, hposR, hdiam, hcarrier, hmatch, hQ1, hQ2⟩ := ih
    let Vert := {σ : Finset (Fin N) // σ ∈ T}
    let eV := Fintype.equivFin Vert
    let pick : Vert → Fin N := fun σ => σ.1.min' (hT1 σ.1 σ.2).1
    have hpick : ∀ σ : Vert, pick σ ∈ σ.1 := fun σ => Finset.min'_mem _ _
    let OC := orderComplex (α := Vert)
    let T' : Finset (Finset (Fin (Fintype.card Vert))) := OC.image (image eV)
    let pos' : Fin (Fintype.card Vert) → Fin m → ℝ := fun i =>
      let σ := (eV.symm i).1
      (σ.card : ℝ)⁻¹ • ∑ u ∈ σ, pos u
    let F1' : Fin (Fintype.card Vert) → V := fun i => F1 (pick (eV.symm i))
    let F2' : Fin (Fintype.card Vert) → V := fun i => F2 (pick (eV.symm i))
    have hOC_simp1 : IsSimpMap W OC (fun σ => F1 (pick σ)) := by
      intro s hs
      have hs' := mem_orderComplex.mp hs
      refine ⟨hs'.1, fun t hts ht => mem_orderComplex.mpr ⟨ht, fun a ha b hb => hs'.2 a (hts ha) b (hts hb)⟩, ?_⟩
      obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s (fun x => x.1.card) hs'.1
      refine hW_dc _ (hT1 xmax.1 xmax.2).2.2 _ ?_ (hs'.1.image _)
      intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have hxsub : x.1 ⊆ xmax.1 := by
        rcases hs'.2 x hx xmax hxmax with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
      exact Finset.mem_image_of_mem F1 (hxsub (hpick x))
    have hOC_simp2 : IsSimpMap W OC (fun σ => F2 (pick σ)) := by
      intro s hs
      have hs' := mem_orderComplex.mp hs
      refine ⟨(hOC_simp1 s hs).1, (hOC_simp1 s hs).2.1, ?_⟩
      obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s (fun x => x.1.card) hs'.1
      refine hW_dc _ (hT2 xmax.1 xmax.2).2.2 _ ?_ (hs'.1.image _)
      intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have hxsub : x.1 ⊆ xmax.1 := by
        rcases hs'.2 x hx xmax hxmax with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
      exact Finset.mem_image_of_mem F2 (hxsub (hpick x))
    have hT'1 : IsSimpMap W T' F1' := by
      intro s hs
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨(hOC_simp1 C hC).1.image _, fun t hts ht => ?_, ?_⟩
      · let C0 := t.image eV.symm
        have hC0sub : C0 ⊆ C := fun a ha => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp (hts hi)
          rw [← hbi, Equiv.symm_apply_apply]; exact hb
        refine Finset.mem_image.mpr ⟨C0, (hOC_simp1 C hC).2.1 C0 hC0sub (ht.image _), ?_⟩
        rw [Finset.image_image]; ext i; simp
      · have heq : (C.image eV).image F1' = C.image (fun σ => F1 (pick σ)) := by
          rw [Finset.image_image]; ext v; simp [F1']
        rw [heq]; exact (hOC_simp1 C hC).2.2
    have hT'2 : IsSimpMap W T' F2' := by
      intro s hs
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨(hT'1 _ hs).1, (hT'1 _ hs).2.1, ?_⟩
      have heq : (C.image eV).image F2' = C.image (fun σ => F2 (pick σ)) := by
        rw [Finset.image_image]; ext v; simp [F2']
      rw [heq]; exact (hOC_simp2 C hC).2.2
    refine ⟨Fintype.card Vert, T', pos', F1', F2', hT'1, hT'2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro s hs
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.card_image_of_injective _ eV.injective]
      simp only [OC, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      have hinj : Set.InjOn (fun σ : Vert => σ.1.card) (C : Set Vert) := by
        intro a ha b hb hab
        rcases hC.2 a ha b hb with hle | hge
        · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle hab.ge)
        · exact Subtype.ext (Finset.eq_of_subset_of_card_le hge hab.le).symm
      calc C.card = (C.image fun σ : Vert => σ.1.card).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card fun c hc => by
            obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hc
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hT1 σ.1 σ.2).1, hcard_m σ.1 σ.2⟩
        _ = m := by simp
    ·
      intro i
      let σ := (eV.symm i).1
      have hσT : σ ∈ T := (eV.symm i).2
      have hσne : σ.Nonempty := (hT1 σ hσT).1
      have hσpos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hσne)
      obtain ⟨τ, hτS, hτsupp⟩ := hcarrier σ hσT
      have hstd : pos' i ∈ stdSimplex ℝ (Fin m) := by
        have hconv := convex_stdSimplex ℝ (Fin m)
        have hw_nn : ∀ u ∈ σ, (0 : ℝ) ≤ (σ.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hσpos.le
        have hw_sum : ∑ _u ∈ σ, (σ.card : ℝ)⁻¹ = 1 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hσpos)]
        have heq : pos' i = ∑ u ∈ σ, (σ.card : ℝ)⁻¹ • pos u := by
          dsimp only [pos']; rw [Finset.smul_sum]
        rw [heq]
        exact hconv.sum_mem hw_nn hw_sum fun u _ => (hposR u).1
      refine ⟨hstd, τ, hτS, fun w hw => ?_⟩
      dsimp only [pos'] at hw
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hw
      have hsum_pos : 0 < ∑ u ∈ σ, pos u w := (mul_pos_iff_of_pos_left (inv_pos.mpr hσpos)).mp hw
      have hex : ∃ u ∈ σ, 0 < pos u w := by
        by_contra hall; push Not at hall
        have := Finset.sum_nonpos hall; linarith
      obtain ⟨u, huσ, hupos⟩ := hex
      exact hτsupp u huσ w hupos
    ·
      intro s hs i hi j hj
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hs
      simp only [OC, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hbC, rfl⟩ := Finset.mem_image.mp hj
      have hDnn : (0 : ℝ) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ k := by positivity
      rw [pow_succ']
      have ha_eq : pos' (eV a) = (a.1.card : ℝ)⁻¹ • ∑ u ∈ a.1, pos u := by simp [pos']
      have hb_eq : pos' (eV b) = (b.1.card : ℝ)⁻¹ • ∑ u ∈ b.1, pos u := by simp [pos']
      rw [ha_eq, hb_eq]
      rcases hC.2 a haC b hbC with hle | hge
      · exact barycenter_dist_shrink hDnn (hT1 a.1 a.2).1 hle (hcard_m b.1 b.2) (hdiam b.1 b.2)
      · rw [dist_comm]
        exact barycenter_dist_shrink hDnn (hT1 b.1 b.2).1 hge (hcard_m a.1 a.2) (hdiam a.1 a.2)
    ·
      intro s hs
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hs
      simp only [OC, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image C (fun x => x.1.card) hC.1
      obtain ⟨τ, hτS, hτsupp⟩ := hcarrier xmax.1 xmax.2
      refine ⟨τ, hτS, fun i hi w hw => ?_⟩
      obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp hi
      have hasub : a.1 ⊆ xmax.1 := by
        rcases hC.2 a haC xmax hxmax with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 (hmax a haC)).symm.subset
      have hpos_a : 0 < (a.1.card : ℝ)⁻¹ * ∑ u ∈ a.1, pos u w := by
        simpa [pos', Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using hw
      have hcard_pos : (0 : ℝ) < a.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hT1 a.1 a.2).1)
      have hsum_pos : 0 < ∑ u ∈ a.1, pos u w := (mul_pos_iff_of_pos_left (inv_pos.mpr hcard_pos)).mp hpos_a
      have hex : ∃ u ∈ a.1, 0 < pos u w := by
        by_contra hall; push Not at hall
        have := Finset.sum_nonpos hall; linarith
      obtain ⟨u, hua, hupos⟩ := hex
      exact hτsupp u (hasub hua) w hupos
    ·
      intro i
      let σ := eV.symm i
      obtain ⟨w, hwpos, hwf1, hwf2⟩ := hmatch (pick σ)
      refine ⟨w, ?_, hwf1, hwf2⟩
      dsimp only [pos']
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hcard_pos : (0 : ℝ) < σ.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hT1 σ.1 σ.2).1)
      have hsum_ge : pos (pick σ) w ≤ ∑ u ∈ σ.1, pos u w :=
        Finset.single_le_sum (fun u _ => (hposR u).1.1 w) (hpick σ)
      exact mul_pos (inv_pos.mpr hcard_pos) (lt_of_lt_of_le hwpos hsum_ge)
    ·
      have hb1 := barycentric_subdiv_Q hW_dc hQ T F1 hT1 pick hpick
      have hq1 := QType_iff_Q hW_dc hQ T F1 hT1
      have hq1' := QType_iff_Q hW_dc hQ T' F1' hT'1
      have heq1 : QType Q OC (fun σ => F1 (pick σ)) ↔ QType Q T' F1' :=
        QType_of_inj hW_dc hQ eV.toEmbedding OC (fun σ => F1 (pick σ)) F1' hOC_simp1 (fun σ => by simp [F1'])
      exact hQ1.trans (hq1.symm.trans (hb1.trans (heq1.trans hq1')))
    ·
      have hb2 := barycentric_subdiv_Q hW_dc hQ T F2 hT2 pick hpick
      have hq2 := QType_iff_Q hW_dc hQ T F2 hT2
      have hq2' := QType_iff_Q hW_dc hQ T' F2' hT'2
      have heq2 : QType Q OC (fun σ => F2 (pick σ)) ↔ QType Q T' F2' :=
        QType_of_inj hW_dc hQ eV.toEmbedding OC (fun σ => F2 (pick σ)) F2' hOC_simp2 (fun σ => by simp [F2'])
      exact hQ2.trans (hq2.symm.trans (hb2.trans (heq2.trans hq2')))

private lemma homotopy_approx_Q {n r m : ℕ}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → Option (Fin r × Fin (n + 1))) → Prop}
    (hQ : QClosed (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) Q)
    (S : Finset (Finset (Fin m))) (f1 f2 : Fin m → Option (Fin r × Fin (n + 1)))
    (hS1 : IsSimpMap (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) S f1)
    (hS2 : IsSimpMap (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) S f2)
    (H : C(unitInterval × ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ},
           ↥{y : Option (Fin r × Fin (n + 1)) → ℝ | y ∈ stdSimplex ℝ _ ∧
             ∃ s ∈ (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
               s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1),
             ∀ v, 0 < y v → v ∈ s}))
    (hH0 : ∀ x v, (H (0, x)).1 v = ∑ u with f1 u = v, x.1 u)
    (hH1 : ∀ x v, (H (1, x)).1 v = ∑ u with f2 u = v, x.1 u) :
    Q m S f1 ↔ Q m S f2 := by
  classical
  let V := Option (Fin r × Fin (n + 1))
  let W : Finset (Finset V) := univ.filter fun s =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let R := {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
  have hW_dc := wedgeW_down_closed n r
  haveI : CompactSpace ↥R := compactSpace_realization_local S
  have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let eps : ℝ := (2 * (Fintype.card V : ℝ))⁻¹
  have heps : 0 < eps := inv_pos.mpr (by positivity)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc eps heps

  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδpos
  have hratio_lt1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδpos hratio_lt1
  obtain ⟨N, T, pos, F1, F2, hT1, hT2, _, hposR, hdiam, hcarrier, hmatch, hQ1, hQ2⟩ :=
    iterated_barycentric_Q hQ S f1 f2 hS1 hS2 k

  have hex_large : ∀ y : V → ℝ, y ∈ stdSimplex ℝ V → ∃ v : V, (Fintype.card V : ℝ)⁻¹ ≤ y v := by
    intro y hy
    by_contra hall; push Not at hall
    have hlt : ∑ v : V, y v < ∑ _v : V, (Fintype.card V : ℝ)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => hall v
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hVpos)] at hlt
    linarith [hy.2]
  let tval (i : Fin (M + 2)) : unitInterval :=
    ⟨(i.1 : ℝ) / ((M : ℝ) + 1), div_nonneg (Nat.cast_nonneg _) (by positivity),
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.2)⟩
  let G (i : Fin (M + 2)) (u : Fin N) : V :=
    Classical.choose (hex_large (H (tval i, ⟨pos u, hposR u⟩)).1 (H (tval i, ⟨pos u, hposR u⟩)).2.1)
  have hG_ge : ∀ i u, (Fintype.card V : ℝ)⁻¹ ≤ (H (tval i, ⟨pos u, hposR u⟩)).1 (G i u) := fun i u =>
    Classical.choose_spec (hex_large _ (H (tval i, ⟨pos u, hposR u⟩)).2.1)

  have hG_pos : ∀ i u (p : unitInterval × ↥R), dist (tval i, (⟨pos u, hposR u⟩ : ↥R)) p < δ →
      0 < (H p).1 (G i u) := by
    intro i u p hdist
    have h1 : dist (H (tval i, ⟨pos u, hposR u⟩)) (H p) < eps := hδ hdist
    have h2 : |(H (tval i, ⟨pos u, hposR u⟩)).1 (G i u) - (H p).1 (G i u)| < eps := by
      have hle : dist ((H (tval i, ⟨pos u, hposR u⟩)).1 (G i u)) ((H p).1 (G i u)) ≤
          dist (H (tval i, ⟨pos u, hposR u⟩)) (H p) := dist_le_pi_dist _ _ (G i u)
      rw [← Real.dist_eq]; exact lt_of_le_of_lt hle h1
    have hge := hG_ge i u
    have hhalf : (Fintype.card V : ℝ)⁻¹ - eps = eps := by
      dsimp only [eps]; field_simp [ne_of_gt hVpos]; norm_num
    linarith [(abs_sub_lt_iff.mp h2).1]

  have hbary_dist : ∀ σ ∈ T, ∀ u ∈ σ,
      dist (pos u) ((σ.card : ℝ)⁻¹ • ∑ v ∈ σ, pos v) < δ := by
    intro σ hσ u hu
    have hσne : σ.Nonempty := (hT1 σ hσ).1
    have hσpos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hσne)
    refine lt_of_le_of_lt (dist_pi_le_of_coord (by positivity) fun w => ?_) hk
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have heq : pos u w - (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, pos v w =
        (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, (pos u w - pos v w) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hσpos]
    rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hσpos.le)]
    have hsum_le : |∑ v ∈ σ, (pos u w - pos v w)| ≤ (σ.card : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) ^ k := by
      calc |∑ v ∈ σ, (pos u w - pos v w)|
          ≤ ∑ v ∈ σ, |pos u w - pos v w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ σ, ((m : ℝ) / ((m : ℝ) + 1)) ^ k :=
            Finset.sum_le_sum fun v hv => (coord_diff_le_dist w).trans (hdiam σ hσ u hu v hv)
        _ = (σ.card : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hσpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hσpos), one_mul] at h1

  have hbary_mem : ∀ σ ∈ T, ((σ.card : ℝ)⁻¹ • ∑ v ∈ σ, pos v) ∈ R := by
    intro σ hσ
    have hσpos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hT1 σ hσ).1)
    obtain ⟨τ, hτS, hτsupp⟩ := hcarrier σ hσ
    refine ⟨?_, τ, hτS, fun w hw => ?_⟩
    · have hw_nn : ∀ v ∈ σ, (0 : ℝ) ≤ (σ.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hσpos.le
      have hw_sum : ∑ _v ∈ σ, (σ.card : ℝ)⁻¹ = 1 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hσpos)]
      have heq : (σ.card : ℝ)⁻¹ • ∑ v ∈ σ, pos v = ∑ v ∈ σ, (σ.card : ℝ)⁻¹ • pos v := Finset.smul_sum
      rw [heq]; exact (convex_stdSimplex ℝ (Fin m)).sum_mem hw_nn hw_sum fun v _ => (hposR v).1
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hw
      have hsum_pos : 0 < ∑ v ∈ σ, pos v w := (mul_pos_iff_of_pos_left (inv_pos.mpr hσpos)).mp hw
      have hex : ∃ v ∈ σ, 0 < pos v w := by
        by_contra hall; push Not at hall; have := Finset.sum_nonpos hall; linarith
      obtain ⟨v, hvσ, hvpos⟩ := hex
      exact hτsupp v hvσ w hvpos

  have hG_simp : ∀ i : Fin (M + 2), IsSimpMap W T (G i) := by
    intro i σ hσ
    refine ⟨(hT1 σ hσ).1, (hT1 σ hσ).2.1, ?_⟩
    obtain ⟨u0, hu0⟩ := (hT1 σ hσ).1
    let p : unitInterval × ↥R := (tval i, ⟨pos u0, hposR u0⟩)
    obtain ⟨s, hsW, hsupp⟩ := (H p).2.2
    refine hW_dc s hsW _ ?_ ((hT1 σ hσ).1.image _)
    intro v hv; obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hv
    refine hsupp (G i u) (hG_pos i u p ?_)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact lt_of_le_of_lt (hdiam σ hσ u huσ u0 hu0) hk
  have hG_contig : ∀ i : ℕ, (hi : i < M + 1) →
      ∀ σ ∈ T, σ.image (G ⟨i, by omega⟩) ∪ σ.image (G ⟨i + 1, by omega⟩) ∈ W := by
    intro i hi σ hσ
    obtain ⟨u0, hu0⟩ := (hT1 σ hσ).1
    let p : unitInterval × ↥R := (tval ⟨i + 1, by omega⟩, ⟨pos u0, hposR u0⟩)
    obtain ⟨s, hsW, hsupp⟩ := (H p).2.2
    refine hW_dc s hsW _ ?_ (((hT1 σ hσ).1.image _).mono Finset.subset_union_left)
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp h1
      refine hsupp _ (hG_pos ⟨i, by omega⟩ u p ?_)
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, lt_of_le_of_lt (hdiam σ hσ u huσ u0 hu0) hk⟩
      change |(tval ⟨i, by omega⟩).1 - (tval ⟨i + 1, by omega⟩).1| < δ
      have hdiff : (tval ⟨i, by omega⟩).1 - (tval ⟨i + 1, by omega⟩).1 = -(1 / ((M : ℝ) + 1)) := by
        dsimp only [tval]; push_cast; ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]
      exact hM
    · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp h2
      refine hsupp _ (hG_pos ⟨i + 1, by omega⟩ u p ?_)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact lt_of_le_of_lt (hdiam σ hσ u huσ u0 hu0) hk

  have hF1_G0 : ∀ σ ∈ T, σ.image F1 ∪ σ.image (G ⟨0, by omega⟩) ∈ W := by
    intro σ hσ
    let xσ : ↥R := ⟨(σ.card : ℝ)⁻¹ • ∑ v ∈ σ, pos v, hbary_mem σ hσ⟩
    have ht0 : tval ⟨0, by omega⟩ = 0 := Subtype.ext (by simp [tval])
    obtain ⟨s, hsW, hsupp⟩ := (H (0, xσ)).2.2
    refine hW_dc s hsW _ ?_ (((hT1 σ hσ).1.image _).mono Finset.subset_union_left)
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp h1
      refine hsupp (F1 u) ?_
      rw [hH0 xσ (F1 u)]
      obtain ⟨w, hwpos, hwf1, _⟩ := hmatch u
      have hw_mem : w ∈ univ.filter fun w' => f1 w' = F1 u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwf1.symm⟩
      have hge : xσ.1 w ≤ ∑ w' with f1 w' = F1 u, xσ.1 w' :=
        Finset.single_le_sum (fun w' _ => xσ.2.1.1 w') hw_mem
      have hσpos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hT1 σ hσ).1)
      have hxσ_pos : 0 < xσ.1 w := by
        dsimp only [xσ]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have h1' : pos u w ≤ ∑ v' ∈ σ, pos v' w := Finset.single_le_sum (fun v' _ => (hposR v').1.1 w) huσ
        exact mul_pos (inv_pos.mpr hσpos) (lt_of_lt_of_le hwpos h1')
      linarith
    · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp h2
      refine hsupp _ (hG_pos ⟨0, by omega⟩ u (0, xσ) ?_)
      rw [Prod.dist_eq, ht0, dist_self, max_eq_right dist_nonneg]
      exact hbary_dist σ hσ u huσ

  have hGM_F2 : ∀ σ ∈ T, σ.image (G ⟨M + 1, by omega⟩) ∪ σ.image F2 ∈ W := by
    intro σ hσ
    let xσ : ↥R := ⟨(σ.card : ℝ)⁻¹ • ∑ v ∈ σ, pos v, hbary_mem σ hσ⟩
    have ht1 : tval ⟨M + 1, by omega⟩ = 1 := Subtype.ext (by
      dsimp only [tval]; push_cast; exact div_self (by positivity))
    obtain ⟨s, hsW, hsupp⟩ := (H (1, xσ)).2.2
    refine hW_dc s hsW _ ?_ (((hT1 σ hσ).1.image _).mono Finset.subset_union_left)
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp h1
      refine hsupp _ (hG_pos ⟨M + 1, by omega⟩ u (1, xσ) ?_)
      rw [Prod.dist_eq, ht1, dist_self, max_eq_right dist_nonneg]
      exact hbary_dist σ hσ u huσ
    · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp h2
      refine hsupp (F2 u) ?_
      rw [hH1 xσ (F2 u)]
      obtain ⟨w, hwpos, _, hwf2⟩ := hmatch u
      have hw_mem : w ∈ univ.filter fun w' => f2 w' = F2 u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwf2.symm⟩
      have hge : xσ.1 w ≤ ∑ w' with f2 w' = F2 u, xσ.1 w' :=
        Finset.single_le_sum (fun w' _ => xσ.2.1.1 w') hw_mem
      have hσpos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hT1 σ hσ).1)
      have hxσ_pos : 0 < xσ.1 w := by
        dsimp only [xσ]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have h1' : pos u w ≤ ∑ v' ∈ σ, pos v' w := Finset.single_le_sum (fun v' _ => (hposR v').1.1 w) huσ
        exact mul_pos (inv_pos.mpr hσpos) (lt_of_lt_of_le hwpos h1')
      linarith

  have hchain : ∀ i : ℕ, (hi : i ≤ M + 1) →
      (QType Q T (G ⟨0, by omega⟩) ↔ QType Q T (G ⟨i, by omega⟩)) := by
    intro i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans
        (QType_contiguity hW_dc hQ T (G ⟨i, by omega⟩) (G ⟨i + 1, by omega⟩)
          (hG_simp ⟨i, by omega⟩) (hG_contig i (by omega)))
  have hQT_12 : QType Q T F1 ↔ QType Q T F2 :=
    (QType_contiguity hW_dc hQ T F1 (G ⟨0, by omega⟩) hT1 hF1_G0).trans
      ((hchain (M + 1) le_rfl).trans
        (QType_contiguity hW_dc hQ T (G ⟨M + 1, by omega⟩) F2 (hG_simp ⟨M + 1, by omega⟩) hGM_F2))
  exact hQ1.trans ((QType_iff_Q hW_dc hQ T F1 hT1).symm.trans
    (hQT_12.trans ((QType_iff_Q hW_dc hQ T F2 hT2).trans hQ2.symm)))

private theorem H2_core :
    ∀ n r : ℕ, 2 ≤ n → ∀ j : Fin r,
    let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
    let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
      ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
    let RW := {y : V → ℝ | y ∈ stdSimplex ℝ _ ∧ ∃ s ∈ W, ∀ v, 0 < y v → v ∈ s}
    let S0 : Finset (Finset (Fin (n + 2))) := univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
    let f0 : Fin (n + 2) → V := Fin.cases (motive := fun _ => V) none fun k => some (j, k)
    ∀ m (S : Finset (Finset (Fin m))) (f : Fin m → V),
    let R := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
    (∀ σ ∈ S, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) ∧ σ.image f ∈ W) →
    (∃ (ψ : Fin m → O → ℝ) (hΨ : C(↥R, ↥B)) (g g0 : C(↥B, ↥RW)),
      (∀ σ ∈ S, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a) ∧
      Bijective hΨ ∧
      (∀ x v, (g (hΨ x)).1 v = ∑ u with f u = v, x.1 u) ∧
      (∀ x v, (g0 x).1 v = match v with
        | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0) ∧
      Nonempty (ContinuousMap.Homotopy g g0)) →
    ∀ Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop,
      (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T F1 F2,
        (∀ σ ∈ T, σ.image F1 ∈ W) → (∀ u, F2 (ι u) = F1 u) →
        (Q N1 T F1 ↔ Q N2 (T.image (image ι)) F2)) →
      (∀ {N} T F (σ τ : Finset (Fin N)),
        (∀ a ∈ T, a.Nonempty ∧ (∀ b ⊆ a, b.Nonempty → b ∈ T) ∧ a.image F ∈ W) →
        σ ∈ T → τ ∈ T → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
        (Q N T F ↔ Q N ((T.erase σ).erase τ) F)) →
      Q (n + 2) S0 f0 → Q m S f := by
  classical
  intro n r _ j O V W B RW S0 f0 m S f R hSf hdata Q hQ_emb hQ_col hQ0
  obtain ⟨ψ, hΨ, g, g0, hψ0, hΨeq, hΨbij, hg_eq, hg0_eq, ⟨Hgg0⟩⟩ := hdata
  have hQ : QClosed W Q := ⟨hQ_emb, hQ_col⟩
  have hW_dc := wedgeW_down_closed n r
  let e := equivOptFin n
  let f0_O : O → V := fun | none => none | some k => some (j, k)
  have hf0_e : ∀ i : Fin (n + 2), f0 i = f0_O (e.symm i) := by
    intro i; cases i using Fin.cases <;> rfl
  let f1 : Fin m → V := fun u => f0 (pickIdx {ψ u})
  have hbridge : Q (n + 2) S0 f0 ↔ Q m S f1 :=
    geom_bridge_Q j hQ m S (fun σ hσ => ⟨(hSf σ hσ).1, (hSf σ hσ).2.1⟩) ψ hΨ hψ0 hΨeq hΨbij
  have hQf1 : Q m S f1 := hbridge.mp hQ0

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
  have hfacW : ∀ a0 : O, (univ.erase a0).image f0_O ∈ W := by
    intro a0
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcard_er : (univ.erase a0).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega
    refine ⟨(Finset.card_pos.mp (by omega)).image _, Finset.card_image_le.trans (by omega), fun a b ha hb => ?_⟩
    obtain ⟨o1, _, ho1⟩ := Finset.mem_image.mp ha; obtain ⟨o2, _, ho2⟩ := Finset.mem_image.mp hb
    cases o1 <;> cases o2 <;> simp [f0_O] at ho1 ho2; rw [← ho1, ← ho2]
  have hSf1 : IsSimpMap W S f1 := by
    intro σ hσ
    refine ⟨(hSf σ hσ).1, (hSf σ hσ).2.1, ?_⟩
    obtain ⟨a0, ha0⟩ := hψ0 σ hσ
    refine hW_dc _ (hfacW a0) _ ?_ ((hSf σ hσ).1.image _)
    intro v hv; obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hv
    have huS : {u} ∈ S := (hSf σ hσ).2.1 {u} (Finset.singleton_subset_iff.mpr huσ) (Finset.singleton_nonempty u)
    obtain ⟨y, hy, hypos⟩ := (pickIdx_mem_and_le (Set.singleton_nonempty (ψ u))
      (fun z hz => hz ▸ (hψ_mem_B u huS).1)).1
    rw [Set.mem_singleton_iff.mp hy] at hypos
    have hne : e.symm (pickIdx {ψ u}) ≠ a0 := by intro heq; rw [heq] at hypos; linarith [ha0 u huσ]
    dsimp only [f1]; rw [hf0_e]
    exact Finset.mem_image.mpr ⟨e.symm (pickIdx {ψ u}), Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩

  let realF1_val (x : ↥R) : ↥RW :=
    ⟨fun v => ∑ u with f1 u = v, x.1 u, by
      refine ⟨⟨fun v => Finset.sum_nonneg fun u _ => x.2.1.1 u, ?_⟩, ?_⟩
      · have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := f1) (f := x.1) (fun _ _ => Finset.mem_univ _)
        rw [hpart]; exact x.2.1.2
      · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
        refine ⟨σ.image f1, (hSf1 σ hσ).2.2, fun v hv => ?_⟩
        have hex : ∃ u ∈ univ.filter (fun u => f1 u = v), 0 < x.1 u := by
          by_contra hall; push Not at hall
          have := Finset.sum_nonpos hall; linarith
        obtain ⟨u, hu, hpos⟩ := hex
        exact Finset.mem_image.mpr ⟨u, hsupp u hpos, (Finset.mem_filter.mp hu).2⟩⟩
  let realF1 : C(↥R, ↥RW) :=
    ⟨realF1_val, Continuous.subtype_mk
      (continuous_pi fun v => continuous_finset_sum _ fun u _ =>
        (continuous_apply u).comp continuous_subtype_val)
      (fun x => (realF1_val x).2)⟩
  let Hlin_val (p : unitInterval × ↥R) : ↥RW :=
    ⟨fun v => (1 - (p.1 : ℝ)) * (realF1 p.2).1 v + (p.1 : ℝ) * (g0 (hΨ p.2)).1 v, by
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have h1mt : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
      have hstd : (fun v => (1 - (p.1 : ℝ)) * (realF1 p.2).1 v + (p.1 : ℝ) * (g0 (hΨ p.2)).1 v) ∈ stdSimplex ℝ V :=
        convex_stdSimplex ℝ V (realF1 p.2).2.1 (g0 (hΨ p.2)).2.1 h1mt ht0 (by ring)
      obtain ⟨σ, hσ, hsupp⟩ := p.2.2.2
      obtain ⟨a0, ha0⟩ := hψ0 σ hσ
      refine ⟨hstd, (univ.erase a0).image f0_O, hfacW a0, fun v hv => ?_⟩
      have hor : 0 < (realF1 p.2).1 v ∨ 0 < (g0 (hΨ p.2)).1 v := by
        by_contra hno; push Not at hno
        have h1 : (1 - (p.1 : ℝ)) * (realF1 p.2).1 v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1mt hno.1
        have h2 : (p.1 : ℝ) * (g0 (hΨ p.2)).1 v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hno.2
        linarith
      rcases hor with h1 | h2
      · have hex : ∃ u ∈ univ.filter (fun u => f1 u = v), 0 < p.2.1 u := by
          by_contra hall; push Not at hall
          have hle := Finset.sum_nonpos hall
          change 0 < ∑ u with f1 u = v, p.2.1 u at h1
          linarith
        obtain ⟨u, hu, hupos⟩ := hex
        have huσ : u ∈ σ := hsupp u hupos
        have hfv : f1 u = v := (Finset.mem_filter.mp hu).2
        have huS : {u} ∈ S := (hSf σ hσ).2.1 {u} (Finset.singleton_subset_iff.mpr huσ) (Finset.singleton_nonempty u)
        obtain ⟨y, hy, hypos⟩ := (pickIdx_mem_and_le (Set.singleton_nonempty (ψ u))
          (fun z hz => hz ▸ (hψ_mem_B u huS).1)).1
        rw [Set.mem_singleton_iff.mp hy] at hypos
        have hne : e.symm (pickIdx {ψ u}) ≠ a0 := by intro heq; rw [heq] at hypos; linarith [ha0 u huσ]
        rw [← hfv]; dsimp only [f1]; rw [hf0_e]
        exact Finset.mem_image.mpr ⟨e.symm (pickIdx {ψ u}), Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
      · rw [hg0_eq (hΨ p.2) v] at h2
        have hΨa0 : (hΨ p.2).1 a0 = 0 := by
          rw [hΨeq p.2 a0]
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hu : u ∈ σ
          · rw [ha0 u hu, mul_zero]
          · have hx0 : p.2.1 u = 0 := le_antisymm (le_of_not_gt fun h => hu (hsupp u h)) (p.2.2.1.1 u)
            rw [hx0, zero_mul]
        cases v with
        | none =>
          have hne : (none : O) ≠ a0 := fun heq => by rw [heq] at h2; linarith
          exact Finset.mem_image.mpr ⟨none, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
        | some ik =>
          rcases ik with ⟨i, k⟩
          dsimp only at h2
          by_cases hij : i = j
          · rw [if_pos hij] at h2
            have hne : (some k : O) ≠ a0 := fun heq => by rw [heq] at h2; linarith
            subst hij
            exact Finset.mem_image.mpr ⟨some k, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
          · rw [if_neg hij] at h2; linarith⟩
  let Hlin : ContinuousMap.Homotopy realF1 (g0.comp hΨ) :=
    { toFun := Hlin_val
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun v =>
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (((continuous_apply v).comp continuous_subtype_val).comp (realF1.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (((continuous_apply v).comp continuous_subtype_val).comp ((g0.comp hΨ).continuous.comp continuous_snd))))
        (fun p => (Hlin_val p).2)
      map_zero_left := fun x => by apply Subtype.ext; ext v; simp [Hlin_val]
      map_one_left := fun x => by apply Subtype.ext; ext v; simp [Hlin_val] }
  let Hpre : ContinuousMap.Homotopy (g0.comp hΨ) (g.comp hΨ) :=
    { toFun := fun p => Hgg0.symm (p.1, hΨ p.2)
      continuous_toFun := Hgg0.symm.continuous.comp (continuous_fst.prodMk (hΨ.continuous.comp continuous_snd))
      map_zero_left := fun x => Hgg0.symm.map_zero_left (hΨ x)
      map_one_left := fun x => Hgg0.symm.map_one_left (hΨ x) }
  let Htot : ContinuousMap.Homotopy realF1 (g.comp hΨ) := Hlin.trans Hpre
  have happrox : Q m S f1 ↔ Q m S f :=
    homotopy_approx_Q hQ S f1 f hSf1 hSf Htot.toContinuousMap
      (fun x v => by
        change (Htot (0, x)).1 v = _
        rw [Htot.apply_zero x]; rfl)
      (fun x v => by
        change (Htot (1, x)).1 v = _
        rw [Htot.apply_one x]
        exact hg_eq x v)
  exact happrox.mp hQf1

end GeometricBridgeAndHomotopy

end OMA.P_mo_361723_R1_H4_R1_H3_R1_H2

private theorem modelTwo : Aux361723.Model.Claim2 :=
  OMA.P_mo_361723_R1_H4_R1_H3_R1_H2.H2_core
end

theorem OMA.solution : OMA.R_mo_361723_R2.H2 :=
  Aux361723.Model.assemble modelOne modelTwo
