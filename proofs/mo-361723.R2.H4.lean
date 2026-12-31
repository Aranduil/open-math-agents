import OMAReductions.R_mo_361723_R2
import Mathlib

/- 三个引理的命题取自 @bigdegenenergy 的公开归约 PR 371338（Apache-2.0）。以下证明独立构造。 -/

section
open Finset Sum Function

namespace Aux361723.Trade
open Classical
private def Claim1 : Prop :=
  ∀ (j a r m : ℕ) (X : Finset (Finset (Fin a))) (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → Fin a) (E : Finset (Fin a)),
    (∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X) →
    let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
    let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
    let V := Fin a ⊕ Fin r × Option (Fin m)
    let K := univ.filter fun s : Finset V => s.Nonempty ∧
      (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
        s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
    (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X) →
    (∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
      (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) →
    E.card ≤ j + 1 → (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) →
    (∃ G : C(↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E.image inl},
        ↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E.image inl, x.1 u = 0) → (G x).1 = x.1) →
    ∃ G : C(↥{x : Fin a → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : Fin a → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1

end Aux361723.Trade
end

section
open Finset Sum Function

namespace Aux361723.Trade
open Classical
private def Claim2 : Prop :=
  ∀ (k N : ℕ) (X : Finset (Finset (Fin N))) (E : Finset (Fin N)), 1 ≤ k →
    (∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X) → E.card = k + 2 → E ∉ X →
    (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) →
    (∃ G : C(↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E},
        ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1) →
    ∃ (m : ℕ) (S : Finset (Finset (Fin m))) (f : Fin m → Fin N) (E₀ : Finset (Fin m)) (v : Fin m),
      (∀ s ∈ S, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ S) ∧ E₀ ∈ S ∧ (∀ θ ∈ S, E₀ ⊆ θ → θ = E₀) ∧
      (∀ u ∈ E₀, ∀ w, u ≤ w → w ∈ E₀) ∧ (∀ u ∈ E₀, ∀ w ∈ E₀, f u = f w → u = w) ∧ E₀.image f = E ∧
      (∀ θ ∈ S, θ ≠ E₀ → θ.image f ∈ X) ∧
      (∃ (ψ : Fin m → Option (Fin (k + 1 + 1)) → ℝ)
        (h : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ},
          ↥{x : Option (Fin (k + 1 + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
        (∀ σ ∈ S, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (h x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective h) ∧
      ∀ Q : Finset (Finset (Fin m)) → Prop, Q {{v}} →
        (∀ (C : Finset (Finset (Fin m))) (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → Q ((C.erase σ).erase τ) → Q C) →
        Q (S.erase E₀)

end Aux361723.Trade
end

section
open Finset Sum Function

namespace Aux361723.Trade
open Classical
private def Claim3 : Prop :=
  ∀ (N : ℕ) (X : Finset (Finset (Fin N))) (E : Finset (Fin N)), (∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ} →
    (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) →
    ∃ G : C(↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1

end Aux361723.Trade
end

noncomputable section
open Finset Function Sum Classical
namespace Aux361723.Trade
variable {A B : Type} [Fintype A] [Fintype B]

private def Face (E : Finset A) : Set (A → ℝ) :=
  {x | x ∈ stdSimplex ℝ A ∧ ∀ u, 0 < x u → u ∈ E}

private def Realize (X : Finset (Finset A)) : Set (A → ℝ) :=
  {x | x ∈ stdSimplex ℝ A ∧ ∃ s ∈ X, ∀ u, 0 < x u → u ∈ s}

private lemma compactFace (E : Finset A) : IsCompact (Face E) := by
  have eq : Face E = stdSimplex ℝ A ∩
      ⋂ i : A, ⋂ (_ : i ∉ E), {x : A → ℝ | x i ≤ 0} := by
    ext x
    simp [Face, Set.mem_iInter, ← not_lt]
    grind
  rw [eq]
  exact (isCompact_stdSimplex ℝ A).inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_le (continuous_apply _) continuous_const)

private lemma compactReal (X : Finset (Finset A)) : IsCompact (Realize X) := by
  have eq : Realize X = ⋃ s ∈ X, Face s := by ext x; simp [Face, Realize]
  rw [eq]
  exact X.finite_toSet.isCompact_biUnion fun s _ => compactFace s

private lemma hasPos {x : A → ℝ} (hx : x ∈ stdSimplex ℝ A) : ∃ i, 0 < x i := by
  by_contra! h
  have := Finset.sum_nonpos (s := univ) fun i _ => h i
  rw [hx.2] at this
  exact one_pos.not_ge this

private def supp (x : A → ℝ) := univ.filter fun i => 0 < x i

private lemma mem_supp {x : A → ℝ} {i : A} : i ∈ supp x ↔ 0 < x i := by simp [supp]

private lemma real_of_supp {X : Finset (Finset A)} {x : A → ℝ} (hx : x ∈ stdSimplex ℝ A)
    (h : supp x ∈ X) : x ∈ Realize X := ⟨hx, _, h, fun _ => mem_supp.mpr⟩

private lemma supp_ne {x : A → ℝ} (h : x ∈ stdSimplex ℝ A) : (supp x).Nonempty := by
  obtain ⟨i, hi⟩ := hasPos h
  exact ⟨i, mem_supp.mpr hi⟩

private lemma sum_pos_of_ne {x : A → ℝ} (h : ∀ i, 0 ≤ x i) (hne : x ≠ 0) :
    0 < ∑ i, x i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact (lt_of_le_of_ne (h i) (Ne.symm hi)).trans_le (single_le_sum (fun j _ => h j) (mem_univ i))

private lemma norm_simplex {x : A → ℝ} (h : ∀ i, 0 ≤ x i) (hp : 0 < ∑ i, x i) :
    (fun i => x i / ∑ j, x j) ∈ stdSimplex ℝ A :=
  ⟨fun i => div_nonneg (h i) hp.le, by rw [← sum_div, div_self hp.ne']⟩

private lemma glue {D Y : Type} [TopologicalSpace D] [TopologicalSpace Y]
    (s t : Set D) (hs : IsClosed s) (ht : IsClosed t) (hall : ∀ x, x ∈ s ∨ x ∈ t)
    (f : s → Y) (g : t → Y) (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x (a : x ∈ s) (b : x ∈ t), f ⟨x,a⟩ = g ⟨x,b⟩) :
    ∃ F : C(D,Y), (∀ x : s, F x = f x) ∧ ∀ x : t, F x = g x := by
  let F : D → Y := fun x => if h : x ∈ s then f ⟨x,h⟩ else g ⟨x,(hall x).resolve_left h⟩
  have hF (x : s) : F x = f x := dif_pos x.property
  have hG (x : t) : F x = g x := by
    unfold F
    split
    · exact heq _ _ x.property
    · rfl
  refine ⟨⟨F, ?_⟩, hF, hG⟩
  rw [← continuousOn_univ, ← show s ∪ t = Set.univ from Set.eq_univ_of_forall hall,
    continuousOn_union_iff_of_isClosed hs ht, continuousOn_iff_continuous_domRestrict,
    continuousOn_iff_continuous_domRestrict]
  exact ⟨hf.congr (fun x => (hF x).symm), hg.congr (fun x => (hG x).symm)⟩

-- 在面上减去最小坐标，再归一化到边界。只在剩余质量至少为一半时做除法，另一块取收缩的终点。
private theorem fillCone : Claim3 := by
  intro N X E _ hc hb
  let D := ↥(Face E)
  let Y := ↥(Realize X)
  change ContractibleSpace Y at hc
  obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic Y
  by_cases hn : E.Nonempty
  · let m (x : D) := E.inf' hn x.val
    have cm : Continuous m := Continuous.finset_inf'_apply (f := fun i (x : D) => x.val i)
      hn fun i _ => (continuous_apply _).comp continuous_subtype_val
    let w (x : D) (i : Fin N) := max (x.val i - m x) 0
    have cw (i : Fin N) : Continuous (fun x => w x i) :=
      (((continuous_apply _).comp continuous_subtype_val).sub cm).max continuous_const
    let r (x : D) := ∑ i, w x i
    have cr : Continuous r := continuous_finsetSum _ (fun i _ => cw i)
    have hw (x : D) (i) : w x i ≤ x.val i :=
      max_le (sub_le_self _ (le_inf' hn x.val fun j _ => x.property.1.1 j)) (x.property.1.1 i)
    have hr (x : D) : r x ≤ 1 :=
      (sum_le_sum (fun i _ => hw x i)).trans_eq x.property.1.2
    let s := {x : D | 1/2 ≤ r x}
    let t := {x : D | r x ≤ 1/2}
    have hp (x : s) : 0 < r x := lt_of_lt_of_le (by norm_num) x.property
    let q (x : s) (i : Fin N) := w x i / r x
    have hq (x : s) : q x ∈ Realize X := by
      have hs : q x ∈ stdSimplex ℝ _ := norm_simplex (x := w x) (fun i => le_max_right _ _) (hp x)
      apply real_of_supp hs
      refine hb _ ?_ (supp_ne hs) ?_
      · intro i hi
        have hqi : 0 < q x i := (mem_supp (x := q x) (i := i)).mp hi
        have hwi : 0 < w x i := (div_pos_iff_of_pos_right (hp x)).mp hqi
        exact x.val.property.2 i (hwi.trans_le (hw x i))
      · intro he
        obtain ⟨i, hi, heq⟩ := exists_mem_eq_inf' hn x.val.val
        have hi' := mem_supp.mp (show i ∈ supp (q x) by rw [he]; exact hi)
        simp [q, w, m, heq] at hi'
    let u (x : s) : unitInterval := ⟨2*(1-r x), by
      have := hr x
      have h : 1/2 ≤ r x := x.property
      constructor <;> linarith⟩
    let f (x : s) := H (u x, ⟨_, hq x⟩)
    have cf : Continuous f := by
      apply H.continuous.comp
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
      · exact continuous_const.mul (continuous_const.sub (cr.comp continuous_subtype_val))
      · exact continuous_pi fun i => ((cw i).comp continuous_subtype_val).div
          (cr.comp continuous_subtype_val) (fun x => (hp x).ne')
    obtain ⟨F, hF, _⟩ := glue s t (isClosed_le continuous_const cr) (isClosed_le cr continuous_const)
      (fun x => le_total (1/2) (r x)) f (fun _ => p) cf continuous_const (by
        intro x a b
        have e : u ⟨x,a⟩ = 1 := Subtype.ext (by
          change 2 * (1 - r x) = (1 : ℝ)
          rw [le_antisymm (show r x ≤ 1/2 from b) a]; norm_num)
        dsimp only [f]; rw [e]; exact H.apply_one _)
    refine ⟨F, ?_⟩
    intro x hx
    change D at x
    obtain ⟨i,hi,he⟩ := hx
    have hm : m x = 0 := le_antisymm ((inf'_le _ hi).trans_eq he)
      (le_inf' hn x.val fun j _ => x.property.1.1 j)
    have ew (j) : w x j = x.val j := by simp [w, hm, max_eq_left (x.property.1.1 j)]
    have er : r x = 1 := by simp only [r, ew, x.property.1.2]
    let z : s := ⟨x, by change 1/2 ≤ r x; rw [er]; norm_num⟩
    have eu : u z = 0 := Subtype.ext (by change 2 * (1-r x) = (0:ℝ); rw [er]; ring)
    change (F z).val = x.val
    rw [hF]; dsimp only [f]; rw [eu, H.apply_zero]
    change q z = _
    funext j
    change w x j / r x = _
    rw [ew, er, div_one]
  · refine ⟨ContinuousMap.const D p, fun x hx => ?_⟩
    obtain ⟨u,hu,_⟩ := hx
    exact (hn ⟨u,hu⟩).elim

-- 把闭子集上的非零映射先延拓到欧氏空间。用光滑逼近和维数差选取像外点，再在原闭集附近恢复原映射。
private lemma avoid {I J D : Type} [Fintype I] [Fintype J]
    [TopologicalSpace D] [CompactSpace D] (e : D → I → ℝ)
    (he : Continuous e) (hi : Injective e) (hIJ : Fintype.card I < Fintype.card J)
    (s : Set D) (hs : IsClosed s) (b : C(s, J → ℝ)) (hb : ∀ x, b x ≠ 0) :
    ∃ u : C(D, J → ℝ), (∀ x, u x ≠ 0) ∧ ∀ x : s, u x = b x := by
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  obtain ⟨f,hf⟩ := b.exists_extension' ((he.isClosedEmbedding hi).comp hs.isClosedEmbedding_subtypeVal)
  obtain ⟨δ, hd, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x : s, δ ≤ ‖b x‖ := by
    rcases isEmpty_or_nonempty s with hn | hn
    · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty b.continuous.norm.continuousOn
    exact ⟨_, norm_pos_iff.mpr (hb x), fun y => hx (Set.mem_univ y)⟩
  obtain ⟨g,hg,ha,_⟩ := f.continuous.exists_contDiff_approx 1
    (ε := fun _ => δ/8) continuous_const (fun _ => by positivity)
  have dense := hg.dense_compl_range_of_finrank_lt_finrank (by simpa using hIJ)
  obtain ⟨c,hc,hc'⟩ := dense.exists_dist_lt (0 : J → ℝ) (show 0 < δ/8 by positivity)
  rw [dist_zero_left] at hc'
  let w (x : D) := g (e x) - c
  let a (x : D) := min 1 (max 0 (2 * ‖f (e x)‖ / δ - 1))
  let u (x : D) := w x + a x • (f (e x) - w x)
  have cw : Continuous w := (hg.continuous.comp he).sub continuous_const
  have ca : Continuous a := continuous_const.min (continuous_const.max
    (((continuous_const.mul (f.continuous.comp he).norm).div_const _).sub continuous_const))
  have cu : Continuous u := cw.add (ca.smul ((f.continuous.comp he).sub cw))
  refine ⟨⟨u,cu⟩, ?_, ?_⟩
  · intro x hx
    change w x + a x • (f (e x) - w x) = 0 at hx
    have h0 : 0 ≤ a x := le_min zero_le_one (le_max_left _ _)
    have h1 : a x ≤ 1 := min_le_left _ _
    by_cases hl : 2 * ‖f (e x)‖ ≤ δ
    · have heq : a x = 0 := le_antisymm ((min_le_right _ _).trans (max_le le_rfl
        (sub_nonpos.mpr ((div_le_one hd).mpr hl)))) h0
      rw [heq, zero_smul, add_zero] at hx
      exact hc ⟨e x, sub_eq_zero.mp hx⟩
    · have hlt : ‖f (e x) - w x‖ < δ/4 := by
        rw [← dist_eq_norm]
        apply lt_of_le_of_lt (dist_triangle _ (g (e x)) _)
        rw [dist_comm (f _), show dist (g (e x)) (w x) = ‖c‖ by rw [dist_eq_norm]; simp [w]]
        linarith [ha (e x)]
      have eq : f (e x) = (1 - a x) • (f (e x) - w x) := by
        rw [sub_smul, one_smul, sub_sub, hx, sub_zero]
      have hle : ‖f (e x)‖ ≤ ‖f (e x) - w x‖ := by
        conv_lhs => rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h0)
      linarith
  · intro x
    have heq : f (e x) = b x := congrFun hf x
    have hx : a x = 1 := min_eq_left ((show (1:ℝ) ≤ 2 * ‖f (e x)‖ / δ - 1 by
      rw [le_sub_iff_add_le, le_div_iff₀ hd, heq]; linarith [hδ x]).trans (le_max_right _ _))
    change u x = _
    simp only [u,hx,one_smul,add_sub_cancel,heq]

private def Boundary (J : Type) [Fintype J] : Set (Option J → ℝ) :=
  {x | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}

private def diffs {J : Type} [Fintype J] (x : Boundary J) (j : J) :=
  x.val (some j) - x.val none

private lemma diffs_ne {J : Type} [Fintype J] (x : Boundary J) : diffs x ≠ 0 := by
  intro h
  have hh (i) : x.val i = x.val none := by
    cases i with
    | none => rfl
    | some i => exact sub_eq_zero.mp (congrFun h i)
  obtain ⟨i,hi⟩ := x.property.2
  obtain ⟨j,hj⟩ := hasPos x.property.1
  rw [hh i] at hi
  rw [hh j, hi] at hj
  exact lt_irrefl _ hj

private lemma sphereExt {I J D : Type} [Fintype I] [Fintype J]
    [TopologicalSpace D] [CompactSpace D] (e : D → I → ℝ)
    (he : Continuous e) (hi : Injective e) (hIJ : Fintype.card I < Fintype.card J)
    (s : Set D) (hs : IsClosed s) (b : C(s, ↥(Boundary J))) :
    ∃ u : C(D, ↥(Boundary J)), ∀ x : s, u x = b x := by
  have cb : Continuous (fun x => diffs (b x)) := by
    have c := continuous_subtype_val.comp b.continuous
    exact continuous_pi fun i => ((continuous_apply _).comp c).sub ((continuous_apply _).comp c)
  obtain ⟨u,hu,hb⟩ := avoid e he hi hIJ s hs ⟨_,cb⟩ (fun x => diffs_ne (b x))
  let v (x : D) (i : Option J) := i.elim 0 (u x)
  have cv (i) : Continuous (fun x => v x i) := by
    cases i
    · exact continuous_const
    · exact (continuous_apply _).comp u.continuous
  let m (x : D) := univ.inf' univ_nonempty (v x)
  have cm : Continuous m := Continuous.finset_inf'_apply (f := fun i x => v x i)
    univ_nonempty (fun i _ => cv i)
  let w (x : D) (i : Option J) := v x i - m x
  have cw (i) : Continuous (fun x => w x i) := (cv i).sub cm
  have hw (x i) : 0 ≤ w x i := sub_nonneg.mpr (inf'_le _ (mem_univ _))
  have hp (x) : 0 < ∑ i, w x i := by
    apply sum_pos_of_ne (hw x)
    intro h
    apply hu x
    funext j
    have hn : 0 - m x = 0 := congrFun h none
    have hj : u x j - m x = 0 := congrFun h (some j)
    change u x j = 0
    linarith
  have hq (x) : (fun i => w x i / ∑ j, w x j) ∈ Boundary J := by
    obtain ⟨i, _, h⟩ := exists_mem_eq_inf' univ_nonempty (v x)
    exact ⟨norm_simplex (hw x) (hp x), i, by simp [w, m, h]⟩
  refine ⟨⟨fun x => ⟨_,hq x⟩, Continuous.subtype_mk (continuous_pi fun i =>
    (cw i).div (continuous_finsetSum _ fun j _ => cw j) fun x => (hp x).ne') _⟩, ?_⟩
  intro x
  have hv (i) : v x i = (b x).val i - (b x).val none := by
    cases i with
    | none => exact (sub_self _).symm
    | some i => exact congrFun (hb x) i
  obtain ⟨i,hi'⟩ := (b x).property.2
  have hm : m x = 0 - (b x).val none := by
    apply le_antisymm
    · exact (inf'_le (v x.val) (mem_univ i)).trans_eq (by rw [hv,hi'])
    · apply le_inf'
      intro j _
      rw [hv]
      exact sub_le_sub ((b x).property.1.1 j) le_rfl
  have ew (j) : w x j = (b x).val j := by dsimp only [w]; rw [hv, hm]; ring
  apply Subtype.ext
  change (fun i => w x i / ∑ j, w x j) = _
  simp only [ew, (b x).property.1.2, div_one]

private abbrev Δ (A : Type) [Fintype A] := ↥(stdSimplex ℝ A)

private lemma push_pos (f : A → B) (x : Δ A) (j : B)
    (h : 0 < (stdSimplex.map f x).val j) : ∃ i, f i = j ∧ 0 < x.val i := by
  change 0 < FunOnFinite.linearMap ℝ ℝ f x.val j at h
  rw [FunOnFinite.linearMap_apply_apply] at h
  by_contra! hn
  exact h.not_ge (Finset.sum_nonpos fun i hi => hn i (mem_filter.mp hi).2)

private lemma push_at (f : A → B) (hf : Injective f) (x : Δ A) (i : A) :
    (stdSimplex.map f x).val (f i) = x.val i := by
  change FunOnFinite.linearMap ℝ ℝ f x.val (f i) = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp [hf.eq_iff, Finset.sum_filter]

private lemma restrict_push (g : B → A) (hg : Injective g) (x : Δ A)
    (h : ∀ j, 0 < x.val j → ∃ i, g i = j) :
    ∃ y : Δ B, y.val = x.val ∘ g ∧ stdSimplex.map g y = x := by
  have he : ∑ i, x.val (g i) = 1 := by
    rw [← Finset.sum_image hg.injOn]
    refine Eq.trans (Finset.sum_subset (subset_univ _) ?_) x.property.2
    intro j _ hj
    refine le_antisymm (not_lt.mp fun h' => hj ?_) (x.property.1 j)
    obtain ⟨i,rfl⟩ := h j h'
    exact mem_image_of_mem _ (mem_univ _)
  let y : Δ B := ⟨x.val ∘ g, fun i => x.property.1 _, he⟩
  refine ⟨y,rfl,Subtype.ext (funext fun j => ?_)⟩
  by_cases hj : ∃ i, g i = j
  · obtain ⟨i,rfl⟩ := hj
    exact push_at g hg y i
  · have ez : x.val j = 0 := le_antisymm (not_lt.mp (fun hp => hj (h j hp))) (x.property.1 j)
    rw [ez]
    refine le_antisymm (not_lt.mp fun hp => ?_) ((stdSimplex.map g y).property.1 _)
    obtain ⟨i,hi,_⟩ := push_pos g y j hp
    exact hj ⟨i,hi⟩

private lemma chart_inj [DecidableEq A] {E : Finset A} (b : A) :
    Injective (fun x : Face E => fun i : ↥(E.erase b) => x.val i.val) := by
  intro x y e
  have h (i) (hi : i ≠ b) : x.val i = y.val i := by
    by_cases h : i ∈ E
    · exact congrFun e ⟨_, mem_erase.mpr ⟨hi,h⟩⟩
    · exact le_antisymm ((not_lt.mp (mt (x.property.2 i) h)).trans (y.property.1.1 i))
        ((not_lt.mp (mt (y.property.2 i) h)).trans (x.property.1.1 i))
  have he : ∑ i ∈ univ.erase b, x.val i = ∑ i ∈ univ.erase b, y.val i :=
    Finset.sum_congr rfl (fun i hi => h i (mem_erase.mp hi).1)
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _),
    x.property.1.2, y.property.1.2] at he
  apply Subtype.ext
  funext i
  by_cases hi : i = b
  · subst i; linarith
  exact h i hi

private lemma paste {D Y I : Type} [Fintype I] [TopologicalSpace D] [TopologicalSpace Y]
    (s : Set D) (t : I → Set D) (hs : IsClosed s) (ht : ∀ i, IsClosed (t i))
    (hd : ∀ i j x, x ∈ t i → x ∈ t j → i = j) (hall : ∀ x, x ∈ s ∨ ∃ i, x ∈ t i)
    (f : D → Y) (g : I → D → Y) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (heq : ∀ i x, x ∈ s → x ∈ t i → f x = g i x) :
    ∃ F : C(D,Y), Set.EqOn F f s ∧ ∀ i, Set.EqOn F (g i) (t i) := by
  let F : D → Y := fun x => if h : x ∈ s then f x else g ((hall x).resolve_left h).choose x
  have hF : Set.EqOn F f s := fun _ h => dif_pos h
  have hG (i) : Set.EqOn F (g i) (t i) := by
    intro x hx
    unfold F
    split
    · exact heq i x ‹_› hx
    · rename_i h
      rw [hd _ i x ((hall x).resolve_left h).choose_spec hx]
  refine ⟨⟨F,?_⟩,hF,hG⟩
  have he : s ∪ (⋃ i, t i) = Set.univ :=
    Set.eq_univ_of_forall fun x => (hall x).imp_right Set.mem_iUnion.mpr
  rw [← continuousOn_univ, ← he, continuousOn_union_iff_of_isClosed hs (isClosed_iUnion_of_finite ht)]
  exact ⟨hf.continuousOn.congr hF,
    (locallyFinite_of_finite t).continuousOn_iUnion ht fun i => (hg i).continuousOn.congr (hG i)⟩

-- 把圆盘按锥顶坐标分成底部和各个锥。球面边界的延拓给出每个锥上的替代映射，在交集上与底部投影相同。
private lemma push_real {X : Finset (Finset B)} (p : A → B) (y : Δ A) {s : Finset B}
    (hs : s ∈ X) (h : ∀ u, 0 < y.val u → p u ∈ s) :
    (stdSimplex.map p y).val ∈ Realize X := by
  refine ⟨(stdSimplex.map p y).property,s,hs,fun v hv => ?_⟩
  obtain ⟨u,rfl,hu⟩ := push_pos p y v hv
  exact h u hu

set_option maxHeartbeats 2500000 in
private theorem lower : Claim1 := by
  intro j a r m X S f E hX O B R V K hS
  rintro ⟨ψ, Φ, _, _, bij⟩ hE hb ⟨G,hG⟩
  let D := ↥(Face E)
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (compactFace E)
  by_cases hne : E.Nonempty
  case neg =>
    have h : IsEmpty D := ⟨fun x => by
      obtain ⟨u,hu⟩ := hasPos x.property.1
      exact hne ⟨u,x.property.2 _ hu⟩⟩
    exact ⟨⟨fun x : D => isEmptyElim x, continuous_iff_continuousAt.mpr fun x : D => isEmptyElim x⟩, fun x : D => isEmptyElim x⟩
  obtain ⟨b,hb'⟩ := hne
  let inc : Fin a → V := inl
  let g (i : Fin r) (v : Fin m) : V := inr (i,some v)
  let ap (i : Fin r) : V := inr (i,none)
  let p : V → Fin a := Sum.elim id (fun t => t.2.elim b (f t.1))
  have hi : Injective inc := Sum.inl_injective
  have hg (i) : Injective (g i) := fun _ _ e => Option.some.inj (congrArg Prod.snd (Sum.inr.inj e))
  let emb (x : D) : Δ V := stdSimplex.map inc ⟨_,x.property.1⟩
  have cemb : Continuous emb := (stdSimplex.continuous_map inc).comp
    (Continuous.subtype_mk continuous_subtype_val (fun x : D => x.property.1))
  have memb (x : D) : (emb x).val ∈ Face (E.image inc) := by
    refine ⟨(emb x).property, fun u hu => ?_⟩
    obtain ⟨v,rfl,hv⟩ := push_pos inc ⟨_,x.property.1⟩ u hu
    exact mem_image_of_mem _ (x.property.2 v hv)
  let G' : D → Realize K := fun x => G ⟨_,memb x⟩
  have cG : Continuous G' := G.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp cemb) memb)
  let y (x : D) : Δ V := ⟨_, (G' x).property.1⟩
  have cy : Continuous y := Continuous.subtype_mk (continuous_subtype_val.comp cG) _
  let s : Set D := {x | ∀ i, (y x).val (ap i) = 0}
  have cs : IsClosed s := by
    simp only [s, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      ((continuous_apply _).comp (continuous_subtype_val.comp cy)) continuous_const
  let t (i : Fin r) : Set D := {x | ∃ σ ∈ S i, (y x).val ∈ Face (insert (ap i) (σ.image (g i)))}
  have ct (i) : IsClosed (t i) := by
    have he : t i = ⋃ σ ∈ S i, (fun x => (y x).val) ⁻¹' Face (insert (ap i) (σ.image (g i))) := by
      ext; simp [t]
    rw [he]
    exact (S i).finite_toSet.isClosed_biUnion fun σ _ =>
      (compactFace _).isClosed.preimage (continuous_subtype_val.comp cy)
  have block {x i} (hx : x ∈ t i) {w} (hw : 0 < (y x).val w) :
      ∃ v : Option (Fin m), w = inr (i,v) := by
    obtain ⟨σ,_,hσ⟩ := hx
    rcases mem_insert.mp (hσ.2 w hw) with rfl | hw'
    · exact ⟨none,rfl⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw'
    exact ⟨some v,rfl⟩
  have disj : ∀ i l x, x ∈ t i → x ∈ t l → i = l := by
    intro i l x h₁ h₂
    obtain ⟨w,hw⟩ := hasPos (y x).property
    obtain ⟨v,hv⟩ := block h₁ hw
    obtain ⟨z,hz⟩ := block h₂ hw
    exact congrArg Prod.fst (Sum.inr.inj (hv.symm.trans hz))
  have cover (x) : x ∈ s ∨ ∃ i, x ∈ t i := by
    by_cases h : x ∈ s
    · exact .inl h
    right
    change ¬ ∀ i, (y x).val (ap i) = 0 at h
    obtain ⟨l,hl⟩ := not_forall.mp h
    obtain ⟨θ,hθ,hsub⟩ := (G' x).property.2
    have hmem := hsub (ap l) (lt_of_le_of_ne ((y x).property.1 _) (Ne.symm hl))
    rcases (mem_filter.mp hθ).2.2 with hbase | ⟨i,σ,hσ,hits⟩
    · obtain ⟨w,_,rfl⟩ := mem_image.mp hbase
      simp [ap] at hmem
    rcases hits with hcone | ⟨k,hc⟩
    · exact ⟨i,σ,hσ,(y x).property,fun u hu => hcone (hsub u hu)⟩
    · have := hc hmem
      simp [ap] at this
      obtain ⟨v,_,he⟩ := this
      cases he
  let proj (x : D) := stdSimplex.map p (y x)
  have hproj (x) (hx : x ∈ s) : (proj x).val ∈ Realize X := by
    obtain ⟨θ,hθ,hsub⟩ := (G' x).property.2
    rcases (mem_filter.mp hθ).2.2 with hbase | ⟨i,σ,hσ,hits⟩
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hbase
      apply push_real p (y x) hw
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (hsub u hu)
      exact hv
    apply push_real p (y x) (hS i σ hσ).2.2
    intro u hu
    rcases hits with hcone | ⟨k,hc⟩
    · rcases mem_insert.mp (hcone (hsub u hu)) with rfl | ha
      · exact ((ne_of_gt hu) (hx i)).elim
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem _ hv
    · rcases mem_union.mp (hc (hsub u hu)) with h | h
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem _ (mem_filter.mp hv).1
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem _ (mem_filter.mp hv).1
  have lift (i : Fin r) : ∃ z : C(D, ↥(R i)), ∀ x, x ∈ s → x ∈ t i →
      stdSimplex.map (g i) (⟨(z x).val,(z x).property.1⟩ : Δ (Fin m)) = y x := by
    let A := s ∩ t i
    have hq (x : A) : (y x).val ∘ (g i) ∈ R i ∧
        ∀ z : Δ (Fin m), z.val = (y x).val ∘ (g i) → stdSimplex.map (g i) z = y x := by
      obtain ⟨σ,hσ,hsub⟩ := x.property.2
      have hsup {w} (hw : 0 < (y x).val w) : w ∈ σ.image (g i) :=
        (mem_insert.mp (hsub.2 w hw)).resolve_left fun e =>
          (ne_of_gt hw) (e.symm ▸ x.property.1 i)
      obtain ⟨z,hz,hz'⟩ := restrict_push (g i) (hg i) (y x) fun w hw => by
        obtain ⟨v,_,hv⟩ := mem_image.mp (hsup hw); exact ⟨v,hv⟩
      refine ⟨⟨hz ▸ z.property, σ,hσ,fun v hv => ?_⟩, fun z' h' => ?_⟩
      · obtain ⟨u,hu,e⟩ := mem_image.mp (hsup (w := g i v) hv)
        exact hg i e ▸ hu
      · rw [show z' = z from Subtype.ext (h'.trans hz.symm),hz']
    let q : C(↥A, ↥(R i)) := ⟨fun x => ⟨_, (hq x).1⟩, Continuous.subtype_mk
      (continuous_pi fun v => (continuous_apply _).comp
        ((continuous_subtype_val.comp cy).comp continuous_subtype_val)) _⟩
    let e (x : D) (u : ↥(E.erase b)) := x.val u.val
    have ce : Continuous e := continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val
    have hcard : Fintype.card ↥(E.erase b) < Fintype.card (Fin (j+1)) := by
      rw [Fintype.card_coe, Fintype.card_fin, card_erase_of_mem hb']
      have := card_pos.mpr (show E.Nonempty from ⟨b,hb'⟩)
      omega
    haveI : CompactSpace ↥(R i) := isCompact_iff_compactSpace.mp (compactReal (S i))
    let h : ↥(R i) ≃ₜ ↥B := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (Φ i) (bij i)) (Φ i).continuous
    obtain ⟨u,hu⟩ := sphereExt e ce (chart_inj (E := E) b) hcard A ((cs.inter (ct i))) ((⟨h,h.continuous⟩ : C(↥(R i), ↥B)).comp q)
    refine ⟨(⟨h.symm,h.symm.continuous⟩ : C(↥B, ↥(R i))).comp u,fun x hx ht => ?_⟩
    let z : A := ⟨x,hx,ht⟩
    have eq : ((⟨h.symm,h.symm.continuous⟩ : C(↥B, ↥(R i))).comp u) x = q z :=
      (congrArg h.symm (hu z)).trans (h.symm_apply_apply (q z))
    exact (hq z).2 _ (congrArg Subtype.val eq)
  choose z hz using lift
  let out (i : Fin r) (x : D) := stdSimplex.map (f i) (⟨(z i x).val,(z i x).property.1⟩ : Δ (Fin m))
  have co (i) : Continuous (out i) := (stdSimplex.continuous_map _).comp
    (Continuous.subtype_mk (continuous_subtype_val.comp (z i).continuous) _)
  have ho (i x) : (out i x).val ∈ Realize X := by
    obtain ⟨σ,hσ,hsub⟩ := (z i x).property.2
    exact push_real _ _ (hS i σ hσ).2.2 fun v hv => mem_image_of_mem _ (hsub v hv)
  obtain ⟨F,hF,hT⟩ := paste s t cs ct disj cover proj out ((stdSimplex.continuous_map _).comp cy) co (by
    intro i x hs ht
    unfold proj
    rw [← hz i x hs ht, stdSimplex.map_comp_apply]
    rfl)
  have hf (x) : (F x).val ∈ Realize X := by
    rcases cover x with h | ⟨i,h⟩
    · rw [hF h]; exact hproj x h
    · rw [hT i h]; exact ho i x
  refine ⟨⟨fun x => ⟨_,hf x⟩, Continuous.subtype_mk (continuous_subtype_val.comp F.continuous) _⟩, ?_⟩
  rintro x ⟨v,hv,hev⟩
  change D at x
  have eq : y x = emb x := Subtype.ext (hG ⟨_,memb x⟩
    ⟨inc v,mem_image_of_mem inc hv,(push_at inc hi ⟨_,x.property.1⟩ v).trans hev⟩)
  have hx : x ∈ s := by
    intro i
    rw [eq]
    refine le_antisymm (not_lt.mp fun h => ?_) ((emb x).property.1 _)
    have := (memb x).2 _ h
    simp [inc,ap] at this
  change (F x).val = _
  rw [hF hx]
  unfold proj
  rw [eq]
  exact congrArg Subtype.val ((stdSimplex.map_comp_apply inc p (⟨_,x.property.1⟩ : Δ (Fin a))).trans
    (stdSimplex.map_id_apply _))

-- 复形先用自然数的有限子集表示。二分一条边后，含这条边的初等塌缩分解成两对或三对塌缩。
private abbrev Faces := Finset ℕ → Prop

private def Simple (C : Faces) :=
  ∀ s, C s → s.Nonempty ∧ ∀ t, t ⊆ s → t.Nonempty → C t

private def BoundedBy (C : Faces) (n : ℕ) := ∀ s, C s → ∀ v ∈ s, v < n

private def pair (C : Faces) (s : Finset ℕ) (u : ℕ) : Faces :=
  fun r => C r ∨ r = s ∨ r = insert u s

private inductive Coll : Faces → Prop where
  | point (v : ℕ) : Coll (fun s => s = {v})
  | add {C : Faces} (s : Finset ℕ) (u : ℕ) (hs : s.Nonempty) (hu : u ∉ s)
      (free : ∀ r, C r → ¬ s ⊆ r) (h : Coll C) : Coll (pair C s u)

private def carrier (a b z : ℕ) (s : Finset ℕ) :=
  if z ∈ s then insert a (insert b (s.erase z)) else s

private lemma carr_mem {a b z x : ℕ} {s : Finset ℕ} :
    x ∈ carrier a b z s ↔ (x = a ∨ x = b) ∧ z ∈ s ∨ x ≠ z ∧ x ∈ s := by
  unfold carrier
  split <;> grind [mem_insert,mem_erase]

private lemma carr_mono {a b z : ℕ} {s t : Finset ℕ} (h : s ⊆ t) :
    carrier a b z s ⊆ carrier a b z t := by
  intro x hx
  rw [carr_mem] at hx ⊢
  exact hx.imp (fun p => ⟨p.1,h p.2⟩) fun p => ⟨p.1,h p.2⟩

private def bisect (C : Faces) (a b z : ℕ) : Faces :=
  fun s => C (carrier a b z s) ∧ ¬ (a ∈ s ∧ b ∈ s)

private lemma bisect_symm (C : Faces) (a b z : ℕ) : bisect C a b z = bisect C b a z := by
  funext s
  simp only [bisect,carrier,insert_comm a b,and_comm]

private lemma bisect_simple {C : Faces} (hc : Simple C) (a b z : ℕ) : Simple (bisect C a b z) := by
  intro s h
  obtain ⟨hs,hdown⟩ := hc _ h.1
  constructor
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hs
    simp [carrier] at hs
  intro t ht hn
  refine ⟨hdown _ (carr_mono ht) ?_, fun h' => h.2 ⟨ht h'.1,ht h'.2⟩⟩
  unfold carrier
  split
  · exact insert_nonempty _ _
  · exact hn

private lemma bisect_bound {C : Faces} {z : ℕ} (hc : BoundedBy C z) (a b : ℕ) :
    BoundedBy (bisect C a b z) (z+1) := by
  intro s h u hu
  by_cases he : u = z
  · omega
  exact Nat.lt_succ_of_lt (hc _ h.1 u (carr_mem.mpr (Or.inr ⟨he,hu⟩)))

private lemma carr_fiber {a b z : ℕ} (ha : a ≠ z) (hb : b ≠ z)
    {r s : Finset ℕ} (h : ¬ (a ∈ r ∧ b ∈ r)) (hz : z ∉ s) :
    carrier a b z r = s ↔
      (r = s ∧ ¬(a ∈ s ∧ b ∈ s)) ∨
      (a ∈ s ∧ b ∈ s ∧ (r = insert z ((s.erase a).erase b) ∨
        r = insert a (insert z ((s.erase a).erase b)) ∨ r = insert b (insert z ((s.erase a).erase b)))) := by
  by_cases hzr : z ∈ r
  · simp only [carrier, if_pos hzr]
    constructor
    · rintro rfl
      right
      refine ⟨by simp, by simp, ?_⟩
      by_cases har : a ∈ r
      · right; left; ext i; simp only [mem_insert,mem_erase]; grind
      by_cases hbr : b ∈ r
      · right; right; ext i; simp only [mem_insert,mem_erase]; grind
      left; ext i; simp only [mem_insert,mem_erase]; grind
    · rintro (⟨rfl,_⟩ | ⟨has,hbs,rfl | rfl | rfl⟩)
      · contradiction
      all_goals ext i; simp only [mem_insert,mem_erase]; grind
  · simp only [carrier,if_neg hzr]
    constructor
    · exact fun e => Or.inl ⟨e,e ▸ h⟩
    · rintro (⟨e,_⟩ | ⟨_,_,e | e | e⟩)
      · exact e
      all_goals rw [e] at hzr; simp at hzr

private lemma coll_none {C : Faces} {a b z u : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hu : u ∉ s) (hz : z ∉ s) (uz : u ≠ z)
    (hn : ¬ (a ∈ insert u s ∧ b ∈ insert u s)) (free : ∀ r, C r → ¬ s ⊆ r)
    (ih : Coll (bisect C a b z)) : Coll (bisect (pair C s u) a b z) := by
  have he : bisect (pair C s u) a b z = pair (bisect C a b z) s u := by
    funext r; apply propext
    have he (t : Finset ℕ) (ht : ¬ (a ∈ t ∧ b ∈ t)) (hz' : z ∉ t) :
        carrier a b z r = t ↔ r = t := by
      unfold carrier; split
      · rename_i h
        exact iff_of_false (fun e => ht (e ▸ (by simp : a ∈ insert a (insert b (r.erase z)) ∧ b ∈ insert a (insert b (r.erase z)))))
          (fun e => hz' (e ▸ h))
      · rfl
    simp only [bisect,pair,he _ hn (by simp [hz,Ne.symm uz]),
      he s (fun h => hn ⟨mem_insert_of_mem h.1,mem_insert_of_mem h.2⟩) hz]
    simp only [mem_insert] at hn
    grind
  rw [he]
  refine .add _ _ hs hu (fun r hr h => free _ hr.1 ?_) ih
  exact fun i hi => carr_mem.mpr (Or.inr ⟨fun e => hz (e ▸ hi),h hi⟩)

set_option maxHeartbeats 1000000 in
private lemma coll_both {C : Faces} {a b z u : ℕ} {s : Finset ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hu : u ∉ s) (hz : z ∉ s) (uz : u ≠ z)
    (free : ∀ r, C r → ¬ s ⊆ r) (ih : Coll (bisect C a b z)) :
    Coll (bisect (pair C s u) a b z) := by
  have ua : u ≠ a := by grind
  have ub : u ≠ b := by grind
  have za : z ≠ a := by grind
  have zb : z ≠ b := by grind
  let d := insert z ((s.erase a).erase b)
  have un : u ∉ d := by simp [d,uz,hu]
  have an : a ∉ d := by simp [d, Ne.symm za]
  have bn : b ∉ d := by simp [d, Ne.symm zb]
  have eu : insert z (((insert u s).erase a).erase b) = insert u d := by
    ext i; simp only [d,mem_insert,mem_erase]; grind
  have he : bisect (pair C s u) a b z =
      pair (pair (pair (bisect C a b z) d u) (insert b d) u) (insert a d) u := by
    funext r; apply propext
    by_cases h : a ∈ r ∧ b ∈ r
    · simp only [bisect, pair, h]
      grind
    simp only [bisect,pair,carr_fiber za.symm zb.symm h hz,
      carr_fiber za.symm zb.symm h (show z ∉ insert u s by simp [hz,Ne.symm uz]),
      ha,hb,mem_insert_of_mem ha,mem_insert_of_mem hb,eu]
    simp only [show insert z ((s.erase a).erase b) = d from rfl,
      insert_comm a u,insert_comm b u]
    tauto
  have hf (r) (hr : bisect C a b z r) : ¬d ⊆ r := by
    intro h
    apply free _ hr.1
    intro i hi
    rw [carr_mem]
    have hz' := h (mem_insert_self z _)
    by_cases h' : i = a ∨ i = b
    · exact Or.inl ⟨h', hz'⟩
    exact Or.inr ⟨by grind,h (mem_insert_of_mem (by simp [hi]; grind))⟩
  rw [he]
  apply Coll.add _ _ (insert_nonempty _ _) (by simp [ua,un])
  · intro r hr h
    have hd := (insert_subset_iff.mp h).2
    have hm := (insert_subset_iff.mp h).1
    rcases hr with (hr | rfl | rfl) | rfl | rfl
    · exact hf _ hr hd
    all_goals simp [an,hab,Ne.symm ua] at hm
  apply Coll.add _ _ (insert_nonempty _ _) (by simp [ub,un])
  · intro r hr h
    have hd := (insert_subset_iff.mp h).2
    have hm := (insert_subset_iff.mp h).1
    rcases hr with hr | rfl | rfl
    · exact hf _ hr hd
    all_goals simp [bn,Ne.symm ub] at hm
  exact .add d u (insert_nonempty _ _) un hf ih

set_option maxHeartbeats 1000000 in
private lemma coll_one {C : Faces} {a b z : ℕ} {s : Finset ℕ}
    (ha : a ∉ s) (hb : b ∈ s) (hz : z ∉ s) (az : a ≠ z)
    (free : ∀ r, C r → ¬ s ⊆ r) (ih : Coll (bisect C a b z)) :
    Coll (bisect (pair C s a) a b z) := by
  have bz : b ≠ z := by grind
  have ab : a ≠ b := by grind
  let d := insert z (s.erase b)
  have an : a ∉ d := by simp [d,az,ha]
  have bn : b ∉ d := by simp [d,bz]
  have eu : insert z (((insert a s).erase a).erase b) = d := by simp [d,ha]
  have eb : insert b d = insert z s := by unfold d; rw [insert_comm b z,insert_erase hb]
  have he : bisect (pair C s a) a b z = pair (pair (bisect C a b z) d a) s z := by
    funext r; apply propext
    by_cases h : a ∈ r ∧ b ∈ r
    · simp only [bisect,pair,h]
      grind
    simp only [bisect,pair,carr_fiber az bz h hz,
      carr_fiber az bz h (show z ∉ insert a s by simp [hz,Ne.symm az]),
      ha,hb,mem_insert_self,mem_insert_of_mem hb,eu,eb]
    tauto
  have hf (r) (hr : bisect C a b z r) : ¬d ⊆ r := by
    intro h
    apply free _ hr.1
    intro i hi
    rw [carr_mem]
    by_cases he : i = b
    · exact Or.inl ⟨Or.inr he, h (mem_insert_self z _)⟩
    exact Or.inr ⟨by grind,h (mem_insert_of_mem (mem_erase.mpr ⟨he,hi⟩))⟩
  rw [he]
  apply Coll.add _ _ ⟨b,hb⟩ hz
  · intro r hr h
    have hm := h hb
    rcases hr with hr | rfl | rfl
    · exact free _ hr.1 fun i hi => carr_mem.mpr (Or.inr ⟨by grind,h hi⟩)
    all_goals simp [bn,Ne.symm ab] at hm
  exact .add d a (insert_nonempty _ _) an hf ih

private lemma coll_split {C : Faces} {a b z : ℕ} (hc : Coll C) (bd : BoundedBy C z)
    (ha : a < z) (hb : b < z) (hab : a ≠ b) : Coll (bisect C a b z) := by
  induction hc with
  | point v =>
    have hv := bd _ rfl v (mem_singleton_self _)
    have eq : bisect (fun s => s = {v}) a b z = (fun s => s = {v}) := by
      funext s; apply propext
      simp only [bisect,carrier]
      split
      · rename_i h
        have hn : insert a (insert b (s.erase z)) ≠ {v} := by
          intro he
          have h1 := mem_insert_self a (insert b (s.erase z))
          have h2 : b ∈ insert a (insert b (s.erase z)) := by simp
          rw [he] at h1 h2
          simp at h1 h2; grind
        grind
      · grind
    rw [eq]
    exact Coll.point _
  | @add C s u hs hu free hc ih =>
    have hz : z ∉ s := fun h => (lt_irrefl _) (bd s (Or.inr (Or.inl rfl)) z h)
    have uz : u ≠ z := (bd _ (Or.inr (Or.inr rfl)) u (mem_insert_self _ _)).ne
    have h := ih (fun t ht => bd t (Or.inl ht))
    by_cases he : a ∈ insert u s ∧ b ∈ insert u s
    · simp only [mem_insert] at he
      rcases he with ⟨rfl | ha', rfl | hb'⟩
      · exact (hab rfl).elim
      · exact coll_one hu hb' hz uz free h
      · rw [bisect_symm] at h ⊢
        exact coll_one hu ha' hz uz free h
      · exact coll_both ha' hb' hab hu hz uz free h
    exact coll_none hs hu hz uz he free h

-- 二分后把新顶点的权重平分给两端点。逆变换从两端各取最小权重，因而与几何实现逐点对应。
private def Weigh (n : ℕ) (C : Faces) (x : ℕ → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ (∑ i ∈ range n, x i) = 1 ∧ ∃ s, C s ∧ ∀ i, 0 < x i → i ∈ s

private def evalW (n : ℕ) (p : ℕ → A → ℝ) (x : ℕ → ℝ) (v : A) :=
  ∑ i ∈ range n, x i * p i v

private def Geo (n : ℕ) (C : Faces) (p : ℕ → A → ℝ) :=
  (∀ i < n, p i ∈ stdSimplex ℝ A) ∧
  (∀ s, C s → ∃ j, ∀ i ∈ s, p i j = 0) ∧
  (∀ y : A → ℝ, y ∈ stdSimplex ℝ A → (∃ j, y j = 0) →
    ∃! x, Weigh n C x ∧ evalW n p x = y)

private def halve (n a b : ℕ) (p : ℕ → A → ℝ) :=
  Function.update p n (fun j => (p a j + p b j) / 2)

private def mergeW (n a b : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  if i = n then 0 else x i + (if i = a then x n / 2 else 0) + (if i = b then x n / 2 else 0)

private lemma merge_sum {n a b : ℕ} (ha : a < n) (hb : b < n) (x f : ℕ → ℝ) :
    ∑ i ∈ range n, mergeW n a b x i * f i =
      (∑ i ∈ range n, x i * f i) + x n / 2 * f a + x n / 2 * f b := by
  trans ∑ i ∈ range n, (x i * f i + (if i = a then x n / 2 * f i else 0) +
    (if i = b then x n / 2 * f i else 0))
  · refine sum_congr rfl fun i hi => ?_
    simp [mergeW, (mem_range.mp hi).ne, add_mul, ite_mul]
  · simp [sum_add_distrib,ha,hb]

private lemma merge_total {n a b : ℕ} (ha : a < n) (hb : b < n) (x : ℕ → ℝ) :
    ∑ i ∈ range n, mergeW n a b x i = ∑ i ∈ range (n+1), x i := by
  have h := merge_sum ha hb x (fun _ => 1)
  simp only [mul_one] at h
  rw [h,sum_range_succ]
  ring

private lemma merge_eval {n a b : ℕ} (ha : a < n) (hb : b < n) (p : ℕ → A → ℝ) (x : ℕ → ℝ) :
    evalW n p (mergeW n a b x) = evalW (n+1) (halve n a b p) x := by
  funext j
  unfold evalW
  rw [merge_sum ha hb x (fun i => p i j),sum_range_succ]
  have he : ∑ i ∈ range n, x i * halve n a b p i j = ∑ i ∈ range n, x i * p i j := by
    refine sum_congr rfl fun i hi => ?_
    simp [halve, (mem_range.mp hi).ne]
  rw [he]; simp only [halve,update_self]; ring

private lemma merge_ok {n a b : ℕ} (ha : a < n) (hb : b < n)
    {C : Faces} {x : ℕ → ℝ} (h : Weigh (n+1) (bisect C a b n) x) :
    Weigh n C (mergeW n a b x) := by
  obtain ⟨hn,hs,s,ht,hp⟩ := h
  refine ⟨fun i => ?_, (merge_total ha hb x).trans hs,carrier a b n s,ht.1,fun i hi => ?_⟩
  · have := hn i
    have := hn n
    unfold mergeW; split_ifs <;> positivity
  rw [carr_mem]
  by_cases h1 : i = n
  · simp [mergeW,h1] at hi
  by_cases h2 : 0 < x i
  · exact Or.inr ⟨h1,hp i h2⟩
  left
  unfold mergeW at hi
  rw [if_neg h1] at hi
  constructor
  · by_contra! h
    simp [h.1,h.2,h2] at hi
  · apply hp
    split_ifs at hi <;> linarith

private lemma merge_inj {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    {C : Faces} {x y : ℕ → ℝ} (hx : Weigh (n+1) (bisect C a b n) x)
    (hy : Weigh (n+1) (bisect C a b n) y) (h : mergeW n a b x = mergeW n a b y) : x = y := by
  have recov (w) (hw : Weigh (n+1) (bisect C a b n) w) :
      w n / 2 = min (mergeW n a b w a) (mergeW n a b w b) := by
    obtain ⟨hn,_,s,hs,hp⟩ := hw
    simp [mergeW,ha.ne,hb.ne,hab,Ne.symm hab]
    have hz : w a = 0 ∨ w b = 0 := by
      by_contra! hne
      exact hs.2 ⟨hp a ((hn a).lt_of_ne hne.1.symm),hp b ((hn b).lt_of_ne hne.2.symm)⟩
    rcases hz with h | h <;> rw [h] <;> simp [hn a,hn b]
  have he := recov x hx
  rw [h, ← recov y hy] at he
  funext i
  by_cases hi : i = n
  · rw [hi]; linarith
  have hh := congrFun h i
  simp only [mergeW,if_neg hi,he] at hh
  exact add_right_cancel (add_right_cancel hh)

private lemma merge_surj {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    {C : Faces} (hc : BoundedBy C n) {x : ℕ → ℝ} (hx : Weigh n C x) :
    ∃ y, Weigh (n+1) (bisect C a b n) y ∧ mergeW n a b y = x := by
  obtain ⟨hn,hs,s,ht,hp⟩ := hx
  let t := min (x a) (x b)
  let y (i : ℕ) := if i = n then 2*t else if i = a ∨ i = b then x i - t else x i
  have hxn : x n = 0 := le_antisymm (not_lt.mp fun h => (lt_irrefl _) (hc s ht _ (hp n h))) (hn n)
  have hne : n ∉ s := fun h => (lt_irrefl _) (hc _ ht n h)
  have he : mergeW n a b y = x := by
    funext i
    by_cases h : i = n
    · simp [h,mergeW,hxn]
    simp only [mergeW,if_neg h,y,if_pos rfl]
    by_cases hia : i = a
    · simp [hia,hab]
    by_cases hib : i = b
    · simp [hib,Ne.symm hab]
    simp [hia,hib]
  refine ⟨y,⟨fun i => ?_, ?_, ?_⟩,he⟩
  · have ht0 : 0 ≤ t := le_min (hn _) (hn _)
    simp only [y]
    split
    · positivity
    split
    · rename_i h
      rcases h with rfl | rfl
      · exact sub_nonneg.mpr (min_le_left _ _)
      · exact sub_nonneg.mpr (min_le_right _ _)
    exact hn _
  · rw [← merge_total ha hb,he,hs]
  have hy (i) (hi : i ≠ n) (h : 0 < y i) : i ∈ s := by
    apply hp
    have ht0 : 0 ≤ t := le_min (hn _) (hn _)
    simp only [y,if_neg hi] at h
    split at h <;> linarith
  by_cases h : a ∈ s ∧ b ∈ s
  · obtain ⟨u,hu,heu⟩ : ∃ u, (u = a ∨ u = b) ∧ y u = 0 := by
      rcases le_total (x a) (x b) with hl | hl
      · exact ⟨a,Or.inl rfl,by simp [y,ha.ne,t,min_eq_left hl]⟩
      · exact ⟨b,Or.inr rfl,by simp [y,hb.ne,t,min_eq_right hl]⟩
    have eq : carrier a b n (insert n (s.erase u)) = s := by
      ext i; rw [carr_mem]; simp only [mem_insert,mem_erase]; grind
    refine ⟨insert n (s.erase u),⟨eq.symm ▸ ht,?_⟩,fun i hi => ?_⟩
    · simp only [mem_insert,mem_erase]; grind
    · by_cases hin : i = n
      · exact mem_insert.mpr (Or.inl hin)
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => (ne_of_gt hi) (e.symm ▸ heu),hy _ hin hi⟩)
  · refine ⟨s,⟨by simpa [carrier,hne] using ht,h⟩,fun i hi => hy _ ?_ hi⟩
    intro hin
    subst i
    simp [y,t] at hi
    exact h ⟨hp a hi.1,hp b hi.2⟩

private lemma geo_split {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    {C : Faces} (hc : BoundedBy C n) {p : ℕ → A → ℝ} (h : Geo n C p) :
    Geo (n+1) (bisect C a b n) (halve n a b p) := by
  obtain ⟨hn,hz,hu⟩ := h
  refine ⟨fun i hi => ?_,fun s hs => ?_,fun y hy hm => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
    · simpa [halve, hl.ne] using hn i hl
    rw [halve,update_self]
    exact ⟨fun j => div_nonneg (add_nonneg ((hn a ha).1 j) ((hn b hb).1 j)) (by norm_num),
      by rw [← sum_div,sum_add_distrib,(hn a ha).2,(hn b hb).2]; norm_num⟩
  · obtain ⟨j,hj⟩ := hz _ hs.1
    refine ⟨j,fun i hi => ?_⟩
    by_cases he : i = n
    · subst i
      simp [halve,hj a (carr_mem.mpr (.inl ⟨.inl rfl,hi⟩)),hj b (carr_mem.mpr (.inl ⟨.inr rfl,hi⟩))]
    simp only [halve,update_of_ne he]
    exact hj i (carr_mem.mpr (.inr ⟨he,hi⟩))
  obtain ⟨x,⟨hx,ex⟩,uniq⟩ := hu y hy hm
  obtain ⟨w,hw,ew⟩ := merge_surj ha hb hab hc hx
  refine ⟨w,⟨hw, by rw [← merge_eval ha hb,ew,ex]⟩,?_⟩
  rintro v ⟨hv,ev⟩
  exact merge_inj ha hb hab hv hw ((uniq _ ⟨merge_ok ha hb hv, (merge_eval ha hb p v).trans ev⟩).trans ew.symm)

-- 用编号小于 q 的顶点表示固定的面。圆盘和这个面合起来实现单纯形边界。
private def closeUp (q : ℕ) (C : Faces) : Faces := fun s => C s ∨ s = range q

private structure Disc (q n : ℕ) (C : Faces) (p : ℕ → Option (Fin q) → ℝ) : Prop where
  size : q < n
  bounded : BoundedBy C n
  simple : Simple C
  coll : Coll C
  border : ∀ s : Finset ℕ, s.Nonempty → s ⊆ range q → s ≠ range q → C s
  proper : ∀ s, C s → ¬ range q ⊆ s
  geo : Geo n (closeUp q C) p

private lemma Disc.closeBound {q n C p} (h : Disc q n C p) : BoundedBy (closeUp q C) n := by
  rintro s (hs | rfl) i hi
  · exact h.bounded s hs i hi
  · exact (mem_range.mp hi).trans h.size

private lemma Disc.closeSimple {q n C p} (h : Disc q n C p) (hq : 0 < q) : Simple (closeUp q C) := by
  rintro s (hs | rfl)
  · exact ⟨(h.simple s hs).1, fun t ht hn => .inl ((h.simple s hs).2 t ht hn)⟩
  exact ⟨⟨0,mem_range.mpr hq⟩,fun t ht hn => or_iff_not_imp_right.mpr (h.border _ hn ht)⟩

private lemma Disc.split {q n C p a b} (h : Disc q n C p)
    (ha : a < n) (hb : b < n) (hab : a ≠ b) (haq : q ≤ a) :
    Disc q (n+1) (bisect C a b n) (halve n a b p) := by
  have he (s) (hs : s ⊆ range q) : carrier a b n s = s ∧ ¬ (a ∈ s ∧ b ∈ s) := by
    have hn : n ∉ s := fun hh => (mem_range.mp (hs hh)).not_ge h.size.le
    exact ⟨if_neg hn,fun hh => (mem_range.mp (hs hh.1)).not_ge haq⟩
  refine ⟨Nat.lt_succ_of_lt h.size,bisect_bound h.bounded _ _,bisect_simple h.simple _ _ _,
    coll_split h.coll h.bounded ha hb hab,?_,?_,?_⟩
  · intro s hn hs hne
    exact ⟨(he s hs).1.symm ▸ h.border _ hn hs hne, (he s hs).2⟩
  · intro s hs sub
    exact h.proper _ hs.1 ((he _ Subset.rfl).1 ▸ carr_mono (a := a) (b := b) (z := n) sub)
  · have eq : closeUp q (bisect C a b n) = bisect (closeUp q C) a b n := by
      funext s; apply propext
      constructor
      · rintro (hh | rfl)
        · exact ⟨.inl hh.1,hh.2⟩
        exact ⟨.inr (he _ Subset.rfl).1,(he _ Subset.rfl).2⟩
      · rintro ⟨h1 | h1,h2⟩
        · exact .inl ⟨h1,h2⟩
        right
        by_cases hn : n ∈ s
        · have hu := (carr_mem (x := a) (s := s) (a := a) (b := b) (z := n)).mpr (Or.inl ⟨Or.inl rfl,hn⟩)
          rw [h1] at hu
          exact ((mem_range.mp hu).not_ge haq).elim
        simpa [carrier,hn] using h1
    rw [eq]
    exact geo_split ha hb hab h.closeBound h.geo

private lemma cone_coll (q : ℕ) (C : Faces) (hs : Simple C) (hb : BoundedBy C (q+1))
    (hp : C {q}) (hc : ∀ s, C s → C (insert q s)) : Coll C := by
  classical
  let count (C : Faces) := ((range (q+1)).powerset.filter fun s => C s ∧ q ∉ s)
  suffices aux : ∀ k, ∀ T : Faces, Simple T → BoundedBy T (q+1) → T {q} →
      (∀ s, T s → T (insert q s)) → (count T).card ≤ k → Coll T from
    aux _ C hs hb hp hc le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T hT hbd hpt hct hk
    have mem (s) : s ∈ count T ↔ T s ∧ q ∉ s := by
      simp only [count,mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨fun i hi => mem_range.mpr (hbd _ h.1 i hi),h⟩⟩
    by_cases hne : (count T).Nonempty
    · obtain ⟨s,hs',hmax⟩ := exists_max_image _ Finset.card hne
      obtain ⟨hst,hqs⟩ := (mem s).mp hs'
      have hns := (hT s hst).1
      let U : Faces := fun r => T r ∧ ¬ s ⊆ r
      have heq : T = pair U s q := by
        funext r; apply propext
        constructor
        · intro hr
          by_cases hsr : s ⊆ r
          · right
            have hse : s ⊆ r.erase q := fun i hi => mem_erase.mpr ⟨fun e => hqs (e ▸ hi),hsr hi⟩
            have ht := (hT r hr).2 _ (erase_subset _ _) (hns.mono hse)
            have he := eq_of_subset_of_card_le hse (hmax _ ((mem _).mpr ⟨ht,notMem_erase _ _⟩))
            rw [he]
            by_cases hq : q ∈ r
            · exact .inr (insert_erase hq).symm
            · exact .inl (erase_eq_of_notMem hq).symm
          · exact .inl ⟨hr,hsr⟩
        rintro (h | rfl | rfl)
        · exact h.1
        · exact hst
        exact hct _ hst
      rw [heq]
      apply Coll.add s q hns hqs (fun _ h => h.2)
      refine ih (count U).card ?_ U ?_ (fun r h => hbd r h.1) ?_ ?_ le_rfl
      · apply lt_of_lt_of_le _ hk
        apply card_lt_card
        have hm {V : Faces} {r : Finset ℕ} (h : r ∈ count V) : V r ∧ q ∉ r :=
          (mem_filter.mp h).2
        refine ⟨fun r hr => (mem _).mpr ⟨(hm hr).1.1,(hm hr).2⟩,
          fun h => (hm (h hs')).1.2 Subset.rfl⟩
      · exact fun r hr => ⟨(hT _ hr.1).1,fun t ht hn =>
          ⟨(hT _ hr.1).2 _ ht hn,fun h => hr.2 (h.trans ht)⟩⟩
      · obtain ⟨i,hi⟩ := hns
        exact ⟨hpt,fun h => hqs ((mem_singleton.mp (h hi)) ▸ hi)⟩
      · intro r hr
        exact ⟨hct _ hr.1,fun h => hr.2 fun i hi =>
          (mem_insert.mp (h hi)).resolve_left (fun e => hqs (e ▸ hi))⟩
    have heq : T = (fun s => s = {q}) := by
      funext r; apply propext
      refine ⟨fun hr => ?_,by rintro rfl; exact hpt⟩
      have hv (i) (hi : i ∈ r) : i = q := by
        by_contra h
        exact hne ⟨{i},(mem _).mpr ⟨(hT _ hr).2 _ (singleton_subset_iff.mpr hi) (singleton_nonempty _),
          by simp [Ne.symm h]⟩⟩
      obtain ⟨i,hi⟩ := (hT _ hr).1
      exact Subset.antisymm (fun j hj => mem_singleton.mpr (hv j hj)) (singleton_subset_iff.mpr (hv i hi ▸ hi))
    rw [heq]; exact Coll.point _

private def startD (q : ℕ) : Faces := fun s => s.Nonempty ∧ s ⊆ range (q+1) ∧ ¬range q ⊆ s

private def lab (q i : ℕ) : Option (Fin q) := if h : i < q+1 then finSuccEquivLast ⟨i,h⟩ else none

private def startP (q i : ℕ) : Option (Fin q) → ℝ := Pi.single (lab q i) 1

private lemma eval_start (q) (x : ℕ → ℝ) (i : Fin (q+1)) :
    evalW (q+1) (startP q) x (finSuccEquivLast i) = x i := by
  rw [evalW,← Fin.sum_univ_eq_sum_range]
  have he (k : Fin (q+1)) : lab q k = finSuccEquivLast k := dif_pos k.isLt
  simp [startP,he, Pi.single_apply, Equiv.apply_eq_iff_eq]

private lemma start_geo (q : ℕ) (hq : 0 < q) : Geo (q+1) (closeUp q (startD q)) (startP q) := by
  refine ⟨fun i _ => single_mem_stdSimplex _ _, ?_, ?_⟩
  · rintro s (hs | rfl)
    · obtain ⟨i,hi,hn⟩ := Set.not_subset.mp (show ¬(↑(range q) : Set ℕ) ⊆ s from hs.2.2)
      have hil := mem_range.mp hi
      refine ⟨finSuccEquivLast (⟨i, by omega⟩ : Fin (q+1)),fun k hk => ?_⟩
      have hkl := mem_range.mp (hs.2.1 hk)
      have hne : i ≠ k := by rintro rfl; contradiction
      simp [startP,lab,hkl,Pi.single_apply,hne,Ne.symm hne,Fin.ext_iff]
    · refine ⟨finSuccEquivLast (Fin.last q),fun i hi => ?_⟩
      have hil := mem_range.mp hi
      unfold startP lab
      rw [dif_pos (show i < q+1 by omega)]
      apply Pi.single_eq_of_ne
      exact fun h => hil.ne (congrArg Fin.val (finSuccEquivLast.injective h.symm))
  intro y hy hzero
  let x (i : ℕ) := if i < q+1 then y (lab q i) else 0
  have he (i : Fin (q+1)) : x i = y (finSuccEquivLast i) := by simp only [x,lab,if_pos i.isLt,dif_pos i.isLt]
  have hx (i) : 0 ≤ x i := by unfold x; split; exact hy.1 _; exact le_rfl
  have ht : ∑ i ∈ range (q+1), x i = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [he]
    exact (Equiv.sum_comp finSuccEquivLast y).trans hy.2
  have hp (i) (hi : 0 < x i) : i < q+1 := by by_contra h; rw [show x i = 0 from if_neg h] at hi; exact (lt_irrefl _ hi)
  refine ⟨x,⟨⟨hx,ht,?_⟩,?_⟩,?_⟩
  · obtain ⟨v,hv⟩ := hzero
    obtain ⟨i,rfl⟩ := finSuccEquivLast.surjective v
    have hn : x i = 0 := (he i).trans hv
    by_cases h : i.val = q
    · refine ⟨range q,Or.inr rfl,fun k hk => mem_range.mpr ?_⟩
      have hne : k ≠ i.val := by rintro rfl; exact hk.ne' hn
      have := hp k hk
      omega
    · refine ⟨(range (q+1)).erase i.val,Or.inl ⟨⟨q,mem_erase.mpr ⟨Ne.symm h,mem_range.mpr (by omega)⟩⟩,
        erase_subset _ _,fun hh => notMem_erase _ _ (hh (mem_range.mpr (by omega : i.val < q)))⟩,
        fun k hk => mem_erase.mpr ⟨fun e => hk.ne' (e.symm ▸ hn),mem_range.mpr (hp k hk)⟩⟩
  · funext v
    obtain ⟨i,rfl⟩ := finSuccEquivLast.surjective v
    exact (eval_start _ _ _).trans (he i)
  · rintro w ⟨⟨hw,_,s,hs,hsub⟩,ew⟩
    funext i
    by_cases hi : i < q+1
    · exact (eval_start _ w ⟨i,hi⟩).symm.trans ((congrFun ew _).trans (he ⟨i,hi⟩).symm)
    have hwi : w i = 0 := by
      refine le_antisymm (not_lt.mp fun h => hi ?_) (hw _)
      have hm := hsub _ h
      rcases hs with hs | rfl
      · exact mem_range.mp (hs.2.1 hm)
      exact Nat.lt_succ_of_lt (mem_range.mp hm)
    exact hwi.trans (if_neg hi).symm

private lemma start_disc (q : ℕ) (hq : 0 < q) : Disc q (q+1) (startD q) (startP q) := by
  have hs : Simple (startD q) := fun _ h => ⟨h.1, fun _ ht hn =>
    ⟨hn,ht.trans h.2.1,fun e => h.2.2 (e.trans ht)⟩⟩
  have hb : BoundedBy (startD q) (q+1) := fun _ h _ hi => mem_range.mp (h.2.1 hi)
  refine ⟨by omega,hb,hs,cone_coll q _ hs hb ?_ ?_,?_,fun _ h => h.2.2,start_geo _ hq⟩
  · exact ⟨singleton_nonempty _,singleton_subset_iff.mpr (mem_range.mpr (by omega)),
      fun h => hq.ne (mem_singleton.mp (h (mem_range.mpr hq)))⟩
  · intro s h
    exact ⟨insert_nonempty _ _,insert_subset (mem_range.mpr (by omega)) h.2.1,
      fun e => h.2.2 fun i hi => (mem_insert.mp (e hi)).resolve_left (mem_range.mp hi).ne⟩
  · exact fun s hn hsub he => ⟨hn,hsub.trans (range_mono (by omega)),
      fun h => he (Subset.antisymm hsub h)⟩

-- 先二分从锥顶到原顶点的边，将新点的辅助坐标放在对应的原顶点。随后只二分内部边，保持边界不动。
private def EdgeOn (C : Faces) (a b : ℕ) := ∃ s, C s ∧ a ∈ s ∧ b ∈ s

private lemma old_edge {C : Faces} {a b n u v : ℕ} (hu : u ≠ n) (hv : v ≠ n)
    (h : EdgeOn (bisect C a b n) u v) : EdgeOn C u v := by
  obtain ⟨s, hs, h1,h2⟩ := h
  exact ⟨_,hs.1,carr_mem.mpr (.inr ⟨hu,h1⟩),carr_mem.mpr (.inr ⟨hv,h2⟩)⟩

private lemma no_edge {C : Faces} {a b n : ℕ} : ¬EdgeOn (bisect C a b n) a b := by
  rintro ⟨s, hs, h1,h2⟩
  exact hs.2 ⟨h1,h2⟩

variable {E : Finset A}

private def Rim (q : ℕ) (C : Faces) (v : ℕ → Face E) :=
  ∀ s, C s → (∃ i ∈ s, i < q) → ∃ j ∈ E, ∀ i ∈ s, (v i).val j = 0

private lemma collar [DecidableEq A] (q : ℕ) (hq : 0 < q) (l : ℕ → A) (hl : (range q).image l = E)
    (hin : Set.InjOn l ↑(range q)) :
    ∃ n C p, ∃ (v : ℕ → Face E), Disc q n C p ∧
      (∀ i < q, (v i).val = Pi.single (l i) 1) ∧ Rim q C v := by
  let ok (n : ℕ) (C : Faces) (p : ℕ → Option (Fin q) → ℝ) (v : ℕ → Face E) :=
    Disc q n C p ∧ (∀ i < q, (v i).val = Pi.single (l i) 1) ∧
    ∀ s, C s → ∃ j ∈ E, ∀ i ∈ s, i ≠ q → (v i).val j = 0
  have aux : ∀ k : ℕ, k ≤ q → ∃ n C p v, ok n C p v ∧ ∀ i < k, ¬ EdgeOn C q i := by
    intro k
    induction k with
    | zero =>
      intro _
      let c (i : ℕ) := if i < q then i else 0
      have hc (i) : c i < q := by unfold c; split <;> omega
      have hv (i) : Pi.single (l (c i)) 1 ∈ Face E := by
        refine ⟨single_mem_stdSimplex _ _,fun u hu => ?_⟩
        have he : u = l (c i) := by
          by_contra h
          simp [Pi.single_eq_of_ne h] at hu
        rw [he,← hl]
        exact mem_image_of_mem _ (mem_range.mpr (hc i))
      refine ⟨_,_,_,fun i => ⟨_,hv i⟩,⟨start_disc q hq,fun i hi => ?_,?_⟩,fun i hi => by omega⟩
      · simp [c,hi]
      intro s hs
      obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp (show ¬ (↑(range q) : Set ℕ) ⊆ s from hs.2.2)
      refine ⟨l j,hl ▸ mem_image_of_mem _ hj,fun i hi hne => ?_⟩
      have hi' := mem_range.mp (hs.2.1 hi)
      have hci : c i = i := if_pos (by omega)
      have hneq : l j ≠ l (c i) := by
        rw [hci]
        intro e
        have hji : j = i := hin hj (mem_range.mpr (by omega)) e
        exact hj' (hji.symm ▸ hi)
      exact Pi.single_eq_of_ne (M := fun _ => ℝ) hneq 1
    | succ k ih =>
      intro hk
      obtain ⟨n,C,p,v,⟨h,hv,hr⟩,hold⟩ := ih (by omega)
      have hq' := h.size
      have hkn : k < n := by omega
      let w := Function.update v n (v k)
      refine ⟨_,_,_,w,⟨h.split hq' hkn (by omega) le_rfl,fun i hi => ?_,?_⟩,?_⟩
      · simp [w,show i ≠ n by omega,hv i hi]
      · intro s hs
        obtain ⟨j,hj,hzero⟩ := hr _ hs.1
        refine ⟨j,hj,fun i hi hne => ?_⟩
        by_cases e : i = n
        · subst i
          simpa only [w,update_self] using hzero k (carr_mem.mpr (.inl ⟨.inr rfl,hi⟩)) (by omega)
        simpa only [w,update_of_ne e] using hzero i (carr_mem.mpr (.inr ⟨e,hi⟩)) hne
      · intro i hi he
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact hold _ hlt (old_edge hq'.ne (by omega) he)
        exact no_edge he
  obtain ⟨n,C,p,v,⟨h,hv,hr⟩,hold⟩ := aux q le_rfl
  refine ⟨_,_,_,v,h,hv,?_⟩
  rintro s hs ⟨i,hi,hi'⟩
  obtain ⟨j,hj,hz⟩ := hr s hs
  exact ⟨j,hj,fun k hk => hz k hk fun e => hold i hi' ⟨s,hs,e ▸ hk,hi⟩⟩

private def energy (v w : Face E) := ∑ i, (v.val i - w.val i)^2

private lemma energy_symm (v w : Face E) : energy v w = energy w v :=
  sum_congr rfl fun _ _ => by ring

private def middle (x y : Face E) : Face E :=
  ⟨fun i => (x.val i + y.val i)/2,
    ⟨fun i => div_nonneg (add_nonneg (x.property.1.1 i) (y.property.1.1 i)) (by norm_num),
      by rw [← sum_div, sum_add_distrib,x.property.1.2,y.property.1.2]; norm_num⟩,by
    intro i hi
    by_contra h
    have hx := not_lt.mp (mt (x.property.2 i) h)
    have hy := not_lt.mp (mt (y.property.2 i) h)
    linarith⟩

private lemma mid_bound {x y z : Face E} {r : ℝ} (hx : energy x z ≤ r) (hy : energy y z ≤ r)
    (hxy : r * (4/5) < energy x y) : energy (middle x y) z ≤ r * (4/5) := by
  have he : 4 * energy (middle x y) z + energy x y = 2 * energy x z + 2 * energy y z := by
    simp only [energy, middle, mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith

private def Mesh (q : ℕ) (C : Faces) (v : ℕ → Face E) (r : ℝ) :=
  ∀ i j, q ≤ i → q ≤ j → EdgeOn C i j → energy (v i) (v j) ≤ r

private def longEdges (q n : ℕ) (C : Faces) (v : ℕ → Face E) (r : ℝ) :=
  ((range n) ×ˢ (range n)).filter fun ij => q ≤ ij.1 ∧ q ≤ ij.2 ∧ EdgeOn C ij.1 ij.2 ∧
    r * (4/5) < energy (v ij.1) (v ij.2)

private lemma mem_long {q n C p} (h : Disc q n C p) {v : ℕ → Face E} {r : ℝ} {i j : ℕ} :
    (i,j) ∈ longEdges q n C v r ↔ q ≤ i ∧ q ≤ j ∧ EdgeOn C i j ∧ r * (4/5) < energy (v i) (v j) := by
  refine ⟨fun he => (mem_filter.mp he).2,fun he => mem_filter.mpr ⟨?_,he⟩⟩
  obtain ⟨s,hs,hi,hj⟩ := he.2.2.1
  exact mem_product.mpr ⟨mem_range.mpr (h.bounded s hs i hi),mem_range.mpr (h.bounded s hs j hj)⟩

set_option maxHeartbeats 1400000 in
private lemma refine_mesh {q n C p} (h : Disc q n C p) (v : ℕ → Face E)
    (hv : Rim q C v) {r : ℝ} (hr : 0 < r) (hm : Mesh q C v r) :
    ∃ n' C' p', ∃ (w : ℕ → Face E), Disc q n' C' p' ∧ (∀ i < q, w i = v i) ∧ Rim q C' w ∧ Mesh q C' w (r * (4/5)) := by
  generalize hk : (longEdges q n C v r).card = k
  induction k using Nat.strong_induction_on generalizing n C p v with
  | h k ih =>
    by_cases he : (longEdges q n C v r).Nonempty
    case neg =>
      exact ⟨_,_,_,_,h,fun _ _ => rfl,hv,fun i j hi hj e =>
        not_lt.mp fun hl => he ⟨(i,j),(mem_long h).mpr ⟨hi,hj,e,hl⟩⟩⟩
    obtain ⟨⟨a,b⟩,hab⟩ := he
    obtain ⟨ha,hb,hed,hd⟩ := (mem_long h).mp hab
    obtain ⟨s,hs,hsa,hsb⟩ := hed
    have han := h.bounded _ hs _ hsa
    have hbn := h.bounded _ hs _ hsb
    have hne : a ≠ b := by
      rintro rfl
      simp [energy] at hd
      linarith
    let w := Function.update v n (middle (v a) (v b))
    let C' := bisect C a b n
    have h' := h.split han hbn hne ha
    have hn := h.size
    have hwi (i : ℕ) (hi : i ≠ n) : w i = v i := update_of_ne hi _ _
    have rim : Rim q C' w := by
      rintro t ht ⟨k,hk,hk'⟩
      obtain ⟨l,hl,hz⟩ := hv _ ht.1 ⟨k,carr_mem.mpr (.inr ⟨by omega,hk⟩),hk'⟩
      refine ⟨l,hl,fun i hi => ?_⟩
      by_cases he : i = n
      · subst i
        simp [w, middle,hz a (carr_mem.mpr (.inl ⟨.inl rfl,hi⟩)),hz b (carr_mem.mpr (.inl ⟨.inr rfl,hi⟩))]
      rw [hwi i he]
      exact hz _ (carr_mem.mpr (.inr ⟨he,hi⟩))
    have new (j) (hj : q ≤ j) (e : EdgeOn C' n j) : energy (w n) (w j) ≤ r * (4/5) := by
      by_cases hjn : j = n
      · subst j; simp [energy]; positivity
      obtain ⟨t,ht,h1,h2⟩ := e
      have h3 : j ∈ carrier a b n t := carr_mem.mpr (.inr ⟨hjn,h2⟩)
      rw [hwi j hjn,show w n = _ from update_self ..]
      exact mid_bound (hm a j ha hj ⟨_,ht.1,carr_mem.mpr (.inl ⟨.inl rfl,h1⟩),h3⟩)
        (hm b j hb hj ⟨_,ht.1,carr_mem.mpr (.inl ⟨.inr rfl,h1⟩),h3⟩) hd
    have old {i j} (hi : q ≤ i) (hj : q ≤ j) (e : EdgeOn C' i j)
        (hl : r * (4/5) < energy (w i) (w j)) : i ≠ n ∧ j ≠ n := by
      constructor
      · rintro rfl; exact hl.not_ge (new _ hj e)
      · rintro rfl
        rw [energy_symm] at hl
        obtain ⟨t,ht,h1,h2⟩ := e
        exact hl.not_ge (new _ hi ⟨_,ht,h2,h1⟩)
    have hm' : Mesh q C' w r := by
      intro i j hi hj e
      by_cases hl : r * (4/5) < energy (w i) (w j)
      · obtain ⟨hi',hj'⟩ := old hi hj e hl
        rw [hwi i hi',hwi j hj']
        exact hm _ _ hi hj (old_edge hi' hj' e)
      linarith
    have lt : (longEdges q (n+1) C' w r).card < k := by
      rw [← hk]
      apply card_lt_card
      constructor
      · rintro ⟨i,j⟩ he
        obtain ⟨hi,hj,e,hl⟩ := (mem_long h').mp he
        obtain ⟨hi',hj'⟩ := old hi hj e hl
        rw [hwi i hi',hwi j hj'] at hl
        exact (mem_long h).mpr ⟨hi,hj,old_edge hi' hj' e,hl⟩
      · exact fun hsub => no_edge ((mem_long h').mp (hsub hab)).2.2.1
    obtain ⟨m,D,f,u,hD,hu,hR,hM⟩ := ih _ lt h' w rim hm' rfl
    exact ⟨m,D,f,u,hD,fun i hi => (hu i hi).trans (hwi i (by omega)),hR,hM⟩

-- 若一条边的长度平方大于当前上界的五分之四，二分产生的新边均不超过此阈值。每一轮的长边数严格递减。
private lemma small_mesh {q n C p} (h : Disc q n C p) (v : ℕ → Face E)
    (hv : Rim q C v) {δ : ℝ} (hd : 0 < δ) :
    ∃ n' C' p', ∃ (w : ℕ → Face E), Disc q n' C' p' ∧ (∀ i < q, w i = v i) ∧ Rim q C' w ∧
      ∀ i j, q ≤ i → q ≤ j → EdgeOn C' i j → dist (w i) (w j) < δ := by
  let M := (Fintype.card A : ℝ) + 1
  have hm : 0 < M := by unfold M; positivity
  have aux (k : ℕ) : ∃ n' C' p', ∃ (w : ℕ → Face E), Disc q n' C' p' ∧
      (∀ i < q, w i = v i) ∧ Rim q C' w ∧ Mesh q C' w (M * (4/5)^k) := by
    induction k with
    | zero =>
      refine ⟨_,_,_,v,h,fun _ _ => rfl,hv,fun i j _ _ _ => ?_⟩
      have hl (x : Face E) (l : A) : x.val l ≤ 1 :=
        stdSimplex.le_one (⟨_,x.property.1⟩ : Δ A) l
      refine le_trans (b := ∑ _l : A, (1:ℝ)) (sum_le_sum ?_) ?_
      · intro l _
        have hx := (v i).property.1.1 l
        have hy := (v j).property.1.1 l
        have := hl (v i) l
        have := hl (v j) l
        nlinarith [mul_nonneg (show 0 ≤ 1 - ((v i).val l - (v j).val l) by linarith)
          (show 0 ≤ 1 + ((v i).val l - (v j).val l) by linarith)]
      · simp [M]
    | succ k ih =>
      obtain ⟨m,D,f,w,hD,hw,hr,hm'⟩ := ih
      obtain ⟨n',C',p',w',h',hw',hr',hm''⟩ := refine_mesh hD w hr (by positivity) hm'
      exact ⟨_,_,_,w',h',fun i hi => (hw' i hi).trans (hw i hi),hr',
        by rwa [pow_succ, ← mul_assoc]⟩
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < (δ/2)^2 / M by positivity)
    (show (4:ℝ)/5 < 1 by norm_num)
  obtain ⟨m,D,f,w,hD,hw,hr,hm'⟩ := aux k
  refine ⟨_,_,_,w,hD,hw,hr,fun i j hi hj he => lt_of_le_of_lt ?_ (half_lt_self hd)⟩
  rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
  intro l
  rw [Real.dist_eq]
  apply abs_le_of_sq_le_sq _ (by positivity)
  exact (single_le_sum (f := fun a => ((w i).val a - (w j).val a)^2)
    (fun _ _ => sq_nonneg _) (mem_univ l)).trans
    ((hm' i j hi hj he).trans (by rw [mul_comm]; exact ((lt_div_iff₀ hm).mp hk).le))

private lemma large_coord (x : Δ A) : ∃ j, 1/((Fintype.card A : ℝ)+1) < x.val j := by
  by_contra! h
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [x.property.2,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity)] at hh
  linarith

private lemma labeled_disc [DecidableEq A] {q : ℕ} (hq2 : 1 < q) {X : Finset (Finset A)}
    (hX : ∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X)
    (he : E.card = q) (hb : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X)
    (G : C(↥(Face E), ↥(Realize X))) (hG : ∀ x, (∃ u ∈ E, x.val u = 0) → (G x).val = x.val) :
    ∃ n C p, ∃ (l : ℕ → A), Disc q n C p ∧ Set.InjOn l ↑(range q) ∧
      (range q).image l = E ∧ ∀ s, C s → s.image l ∈ X := by
  have hq : 0 < q := by omega
  let e : Fin q ≃ ↥E := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,he])).symm
  let l (i : ℕ) := if h : i < q then (e ⟨i,h⟩).val else (e ⟨0,hq⟩).val
  have hl (i) (hi : i < q) : l i = (e ⟨i,hi⟩).val := dif_pos hi
  have hin : Set.InjOn l ↑(range q) := by
    intro i hi j hj heq
    rw [hl i (mem_range.mp hi), hl j (mem_range.mp hj)] at heq
    exact congrArg Fin.val (e.injective (Subtype.ext heq))
  have him : (range q).image l = E := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      rw [hl i (mem_range.mp hi)]
      exact Subtype.property _
    · intro hj
      obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      exact mem_image.mpr ⟨i,mem_range.mpr i.isLt,(hl i i.isLt).trans (congrArg Subtype.val hi)⟩
  obtain ⟨n,C,p,v,h,hs,hr⟩ := collar q hq l him hin
  let ε : ℝ := 1/((Fintype.card A : ℝ)+1)
  have heps : 0 < ε := by unfold ε; positivity
  haveI : CompactSpace ↥(Face E) := isCompact_iff_compactSpace.mp (compactFace E)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous G.continuous) ε heps
  obtain ⟨m,D,f,w,hD,hw,hR,hM⟩ := small_mesh h v hr hδ
  choose u hu' using fun i => large_coord (⟨_,(G (w i)).property.1⟩ : Δ A)
  have pos (i) : 0 < (G (w i)).val (u i) := heps.trans (hu' i)
  have heq (i) (hi : i < q) : u i = l i := by
    have hpos := pos i
    have hwi : (w i).val = Pi.single (l i) 1 := by rw [hw i hi,hs i hi]
    have hbd : ∃ j ∈ E, (w i).val j = 0 := by
      by_cases hh : 1 < q
      · obtain ⟨j,hj,hne⟩ := exists_mem_ne (s := E) (by omega) (l i)
        exact ⟨j,hj,by rw [hwi, Pi.single_eq_of_ne hne]⟩
      · exfalso
        omega
    rw [hG _ hbd,hwi] at hpos
    by_contra hne
    simp [Pi.single_eq_of_ne hne] at hpos
  refine ⟨_,_,_,u,hD,?_,?_,?_⟩
  · intro i hi j hj h
    exact hin hi hj (by rwa [← heq i (mem_range.mp hi),← heq j (mem_range.mp hj)])
  · exact (image_congr fun i hi => heq i (mem_range.mp hi)).trans him
  intro s hsf
  have hn := (hD.simple s hsf).1
  by_cases hrim : ∃ i ∈ s, i < q
  · obtain ⟨j,hj,hz⟩ := hR s hsf hrim
    have hit (i) (hi : i ∈ s) : 0 < (w i).val (u i) := by
      rw [← hG (w i) ⟨j,hj,hz i hi⟩]
      exact pos i
    refine hb _ (image_subset_iff.mpr fun i hi => (w i).property.2 _ (hit i hi)) (hn.image _) ?_
    intro he'
    obtain ⟨i,hi,e'⟩ := mem_image.mp (show j ∈ s.image u by rwa [he'])
    exact (hit i hi).ne' (e'.symm ▸ hz i hi)
  push Not at hrim
  obtain ⟨j,hj⟩ := hn
  obtain ⟨t,ht,hsub⟩ := (G (w j)).property.2
  refine (hX t ht).2 _ ?_ ((hD.simple s hsf).1.image _)
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  apply hsub
  have hd := hu (hM i j (hrim i hi) (hrim j hj) ⟨s,hsf,hi,hj⟩)
  rw [Subtype.dist_eq] at hd
  have hh := (dist_pi_lt_iff heps).mp hd (u i)
  rw [Real.dist_eq] at hh
  have hlt : ε < (G (w i)).val (u i) := hu' i
  linarith [(abs_lt.mp hh).2]

-- 用逆序将顶点打包成 Fin n，使固定面成为末段，并把塌缩序列与重心坐标同时搬运过去。
private def idx {n : ℕ} (u : Fin n) : ℕ := u.rev.val

private lemma idx_inj {n : ℕ} : Injective (@idx n) :=
  fun _ _ h => Fin.rev_injective (Fin.ext h)

private lemma indices (n : ℕ) : univ.image (@idx n) = range n := by
  ext i
  rw [mem_range,mem_image]
  exact ⟨by rintro ⟨u,_,rfl⟩; exact u.rev.isLt,
    fun hi => ⟨(⟨i,hi⟩ : Fin n).rev,mem_univ _,by simp [idx]⟩⟩

private lemma idx_mem {n : ℕ} {s : Finset (Fin n)} {i : Fin n} :
    idx i ∈ s.image idx ↔ i ∈ s := by simp [Finset.mem_image,idx_inj.eq_iff]

private lemma idx_face {n : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i < n) :
    ∃ t : Finset (Fin n), t.image idx = s := by
  have h : s ⊆ univ.image (@idx n) := by rw [indices]; exact fun i hi => mem_range.mpr (hs i hi)
  obtain ⟨t,_,ht⟩ := subset_image_iff.mp h
  exact ⟨t,ht⟩

private def packed (n : ℕ) (C : Faces) := univ.filter fun s : Finset (Fin n) => C (s.image idx)

private lemma pack_mem {C : Faces} {n : ℕ} {s : Finset (Fin n)} :
    s ∈ packed n C ↔ C (s.image idx) := by simp [packed]

private lemma pack_simple {C : Faces} {n : ℕ} (hs : Simple C) :
    ∀ s ∈ packed n C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ packed n C := by
  intro s hm
  obtain ⟨h,hd⟩ := hs _ (pack_mem.mp hm)
  exact ⟨h.of_image,fun t ht hn => pack_mem.mpr (hd _ (image_subset_image ht) (hn.image _))⟩

private def Shrinks {n : ℕ} (S : Finset (Finset (Fin n))) (v : Fin n) : Prop :=
  ∀ Q : Finset (Finset (Fin n)) → Prop, Q {{v}} →
    (∀ (C : Finset (Finset (Fin n))) (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → Q ((C.erase σ).erase τ) → Q C) →
    Q S

private lemma pack_coll {n C} (hc : Coll C) (hb : BoundedBy C n) (hs : Simple C) :
    ∃ v : Fin n, Shrinks (packed n C) v := by
  induction hc with
  | point v =>
    have hv := hb _ rfl v (mem_singleton_self v)
    let u := (⟨v,hv⟩ : Fin n).rev
    have hu : idx u = v := by simp [u,idx]
    have eq : packed n (fun s => s = {v}) = {{u}} := by
      ext s
      rw [pack_mem, mem_singleton]
      have h : ({u} : Finset _).image idx = {v} := by simp [hu]
      rw [← h, (image_injective idx_inj).eq_iff]
    rw [eq]
    exact ⟨u,fun _ ht _ => ht⟩
  | @add C s u hn hu free h ih =>
    have hs' : Simple C := by
      intro r hr
      obtain ⟨hnr,hd⟩ := hs r (Or.inl hr)
      refine ⟨hnr,fun t ht hnt => ?_⟩
      rcases hd t ht hnt with h | rfl | rfl
      · exact h
      · exact (free r hr ht).elim
      · exact (free r hr ((subset_insert _ _).trans ht)).elim
    obtain ⟨v,hv⟩ := ih (fun r hr => hb r (.inl hr)) hs'
    obtain ⟨τ,hτ⟩ := idx_face (n := n) (hb s (.inr (.inl rfl)))
    have hu' := hb _ (.inr (.inr rfl)) u (mem_insert_self _ _)
    let w := (⟨u,hu'⟩ : Fin n).rev
    have hw : idx w = u := by simp [idx,w]
    have hwt : w ∉ τ := by
      intro h
      apply hu
      rw [← hτ,← hw]
      exact mem_image_of_mem _ h
    let σ := insert w τ
    have hσ : σ.image idx = insert u s := by simp [σ,hw,hτ]
    have pm (r : Finset (Fin n)) : r ∈ packed n (pair C s u) ↔
        r ∈ packed n C ∨ r = τ ∨ r = σ := by
      rw [pack_mem,pack_mem]
      unfold pair
      rw [← hσ,← hτ, (image_injective idx_inj).eq_iff,(image_injective idx_inj).eq_iff]
    have hnot (r) (hr : r ∈ packed n C) : ¬ τ ⊆ r := by
      intro h
      exact free _ (pack_mem.mp hr) (by rw [← hτ]; exact image_subset_image h)
    have hproper : τ ⊂ σ := ssubset_insert hwt
    have hdiff : (packed n (pair C s u) |>.erase σ).erase τ = packed n C := by
      ext r
      rw [mem_erase,mem_erase,pm]
      constructor
      · tauto
      intro hr
      exact ⟨fun e => hnot r hr (e.symm ▸ Subset.rfl),fun e => hnot r hr (e.symm ▸ hproper.1),Or.inl hr⟩
    refine ⟨v, fun Q hq hstep => hstep _ σ τ (pack_simple hs)
      ((pm _).mpr (.inr (.inr rfl))) ((pm _).mpr (.inr (.inl rfl)))
      hproper (card_insert_of_notMem hwt) ?_ (hdiff.symm ▸ hv Q hq hstep)⟩
    intro r hr hr'
    rcases (pm r).mp hr with hr | rfl | he
    · exact (hnot r hr hr'.1).elim
    · exact (hr'.2 Subset.rfl).elim
    exact he

private def extendW {n : ℕ} (x : Fin n → ℝ) (i : ℕ) :=
  if hi : i < n then x (⟨i,hi⟩ : Fin n).rev else 0

private lemma extend_idx {n : ℕ} (x : Fin n → ℝ) (u : Fin n) :
    extendW x (idx u) = x u := by
  unfold extendW idx
  rw [dif_pos u.rev.isLt]
  change x u.rev.rev = x u
  rw [Fin.rev_rev]

private lemma sum_idx {n : ℕ} (f : ℕ → ℝ) : ∑ u : Fin n, f (idx u) = ∑ i ∈ range n, f i := by
  rw [← indices, sum_image idx_inj.injOn]

private lemma pack_weight {n : ℕ} {C : Faces} (x : Realize (packed n C)) :
    Weigh n C (extendW x.val) := by
  obtain ⟨s,hs,hsub⟩ := x.property.2
  refine ⟨fun i => ?_,?_,_,pack_mem.mp hs, fun i hi => ?_⟩
  · unfold extendW; split
    · exact x.property.1.1 _
    · exact le_rfl
  · rw [← sum_idx]
    simp only [extend_idx,x.property.1.2]
  · unfold extendW at hi
    split at hi
    · rename_i h
      exact mem_image.mpr ⟨_,hsub _ hi,by simp [idx]⟩
    · exact (lt_irrefl _ hi).elim

private lemma pack_geo {q n C p} (h : Disc q n C p) :
    ∃ (ψ : Fin n → Option (Fin q) → ℝ)
      (H : C(↥(Realize (packed n (closeUp q C))), ↥(Boundary (Fin q)))),
      (∀ σ ∈ packed n (closeUp q C), ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧
      (∀ x a, (H x).val a = ∑ u, x.val u * ψ u a) ∧ Bijective H := by
  let S := packed n (closeUp q C)
  let ψ (u : Fin n) := p (idx u)
  have hψ (u) : ψ u ∈ stdSimplex ℝ _ := h.geo.1 _ u.rev.isLt
  have hz (σ) (hσ : σ ∈ S) : ∃ a, ∀ u ∈ σ, ψ u a = 0 := by
    obtain ⟨a,ha⟩ := h.geo.2.1 _ (pack_mem.mp hσ)
    exact ⟨a,fun u hu => ha _ (mem_image_of_mem _ hu)⟩
  let F (x : Realize S) (a) := ∑ u, x.val u * ψ u a
  have mem (x) : F x ∈ Boundary (Fin q) := by
    obtain ⟨σ,hσ,hsub⟩ := x.property.2
    obtain ⟨a,ha⟩ := hz σ hσ
    refine ⟨⟨fun i => sum_nonneg (fun u _ => mul_nonneg (x.property.1.1 u) ((hψ u).1 i)),?_⟩,a,?_⟩
    · unfold F
      rw [sum_comm]
      simp only [← mul_sum,show ∀ u, ∑ i, ψ u i = 1 from fun u => (hψ u).2,mul_one,x.property.1.2]
    · apply sum_eq_zero
      intro u _
      rcases (x.property.1.1 u).eq_or_lt with he | hp
      · rw [← he,zero_mul]
      · rw [ha u (hsub u hp),mul_zero]
  let H : C(↥(Realize S), ↥(Boundary (Fin q))) :=
    ⟨fun x => ⟨_,mem x⟩, Continuous.subtype_mk (continuous_pi fun i =>
      continuous_finsetSum _ fun u _ =>
        ((continuous_apply u).comp continuous_subtype_val).mul continuous_const) _⟩
  have eq (x : Realize S) : evalW n p (extendW x.val) = (H x).val := by
    funext a
    rw [evalW,← sum_idx]
    simp only [extend_idx]
    rfl
  refine ⟨ψ,H,hz,fun _ _ => rfl,?_,?_⟩
  · intro x y e
    have hu := h.geo.2.2 _ (H y).property.1 (H y).property.2
    have hxy := hu.unique (show Weigh n (closeUp q C) (extendW x.val) ∧ _ from
      ⟨pack_weight x,(eq x).trans (congrArg Subtype.val e)⟩) ⟨pack_weight y,eq y⟩
    exact Subtype.ext (funext fun i => (extend_idx x.val i).symm.trans
      ((congrFun hxy (idx i)).trans (extend_idx y.val i)))
  intro y
  obtain ⟨w,⟨⟨hw,ht,s,hs,hsub⟩,ew⟩,_⟩ := h.geo.2.2 _ y.property.1 y.property.2
  obtain ⟨σ,hσ⟩ := idx_face (n := n) (h.closeBound _ hs)
  have hm : (fun u : Fin n => w (idx u)) ∈ Realize S := by
    refine ⟨⟨fun i => hw _,(sum_idx w).trans ht⟩,σ,pack_mem.mpr (hσ.symm ▸ hs),fun i hi => ?_⟩
    have := hsub _ hi
    rw [← hσ] at this
    exact idx_mem.mp this
  refine ⟨⟨_,hm⟩,Subtype.ext (funext fun a => ?_)⟩
  exact (sum_idx (n := n) fun i => w i * p i a).trans (congrFun ew a)

private theorem discApprox : Claim2 := by
  rintro k N X E hk hX he hn hb ⟨G,hG⟩
  let q := k + 1 + 1
  have hq : 1 < q := by unfold q; omega
  obtain ⟨n,C,p,l,h,hin,him,hlab⟩ := labeled_disc hq hX he hb G hG
  obtain ⟨τ,hτ⟩ := idx_face (n := n) (s := range q) (fun i hi => (mem_range.mp hi).trans h.size)
  obtain ⟨v,hv⟩ := pack_coll h.coll h.bounded h.simple
  let S := packed n (closeUp q C)
  have pm (s : Finset (Fin n)) : s ∈ S ↔ C (s.image idx) ∨ s = τ := by
    rw [show S = packed n (closeUp q C) from rfl,pack_mem]
    unfold closeUp
    rw [← hτ,(image_injective idx_inj).eq_iff]
  have hmem (u : Fin n) : u ∈ τ ↔ idx u < q := by
    rw [← mem_range,← hτ,idx_mem]
  refine ⟨n,S,l ∘ idx,τ,v,pack_simple (h.closeSimple (by omega)),(pm _).mpr (.inr rfl),
    ?_,?_,?_,?_,?_,pack_geo h,?_⟩
  · intro s hs ht
    exact ((pm s).mp hs).resolve_left fun h' => h.proper _ h' (by rw [← hτ]; exact image_subset_image ht)
  · intro u hu w huw
    exact (hmem w).mpr (lt_of_le_of_lt (Fin.rev_le_rev.mpr huw) ((hmem u).mp hu))
  · intro u hu w hw heq
    exact idx_inj (hin (mem_range.mpr ((hmem u).mp hu)) (mem_range.mpr ((hmem w).mp hw)) heq)
  · rw [← image_image,hτ,him]
  · intro s hs hne
    rw [← image_image]
    exact hlab _ (((pm _).mp hs).resolve_right hne)
  · have eq : S.erase τ = packed n C := by
      ext s
      rw [mem_erase,pm,pack_mem]
      refine ⟨fun h => h.2.resolve_right h.1, fun hs => ⟨?_, Or.inl hs⟩⟩
      rintro rfl
      exact h.proper _ hs (by rw [hτ])
    rw [eq]
    exact hv

end Aux361723.Trade
end

theorem OMA.solution : OMA.R_mo_361723_R2.H4 :=
  ⟨Aux361723.Trade.lower, Aux361723.Trade.discApprox, Aux361723.Trade.fillCone⟩
